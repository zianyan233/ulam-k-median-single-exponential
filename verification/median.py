#!/usr/bin/env python3
"""Deterministic, exact continuous Ulam k-median for small budgets.

Input via solve(rows,k,budget,n=None) or JSON on stdin with these keys.
A row is a permutation of range(n). Repetitions are allowed. The return
value is either None or a tuple of exactly k distinct centers. In particular
the output can be large for k above the number of input types.
Only Python's standard library is used.
"""
from bisect import bisect_left
from collections import Counter, deque
from itertools import combinations, permutations


def distance(p, q):
    """Number of letters outside a longest increasing subsequence in q-order."""
    pos = {a: i for i, a in enumerate(q)}
    tails = []
    for x in p:
        y = pos[x]
        i = bisect_left(tails, y)
        if i == len(tails):
            tails.append(y)
        else:
            tails[i] = y
    return len(p) - len(tails)


def cost(rows, centers):
    return sum(min(distance(p, q) for q in centers) for p in rows)


def bit(i, x, n):
    return 1 << (n*i+x)


def precedences(rows, n, D):
    arcs = [{} for _ in range(n)]
    for i, p in enumerate(rows):
        seen = []
        for y in p:
            if D & bit(i, y, n):
                for x in seen:
                    arcs[x].setdefault(y, i)
                seen.append(y)
    return arcs


def topological(arcs):
    n = len(arcs)
    degree = [0]*n
    for out in arcs:
        for y in out:
            degree[y] += 1
    queue = deque(x for x in range(n) if not degree[x])
    order = []
    while queue:
        x = queue.popleft()
        order.append(x)
        for y in arcs[x]:
            degree[y] -= 1
            if not degree[y]:
                queue.append(y)
    if len(order) == n:
        return tuple(order)
    return None


def shortest_cycle(arcs):
    """Shortest nonempty directed cycle, omitting the repeated starting vertex."""
    best = None
    for s in range(len(arcs)):
        queue = deque([s])
        parent = {s: None}
        while queue:
            x = queue.popleft()
            if s in arcs[x]:
                path = [x]
                while path[-1] != s:
                    path.append(parent[path[-1]])
                if best is None or len(path) < len(best):
                    best = path[::-1]
                break
            for y in arcs[x]:
                if y not in parent:
                    parent[y] = x
                    queue.append(y)
        if best is not None and len(best) == 2:
            break
    if best is None:
        raise ArithmeticError('expected a directed cycle')
    return best


def one(rows, budget, n, stats):
    """Decide a single-cluster subproblem and produce a median within budget."""
    m = len(rows)
    cols = [sum(bit(i, x, n) for i in range(m)) for x in range(n)]
    stack = [((1 << (m*n))-1, 0)]
    while stack:
        D, F = stack.pop()
        stats['states'] += 1
        lost = m*n - D.bit_count()
        if F & ~D or F.bit_count() > lost or lost > budget:
            raise ArithmeticError('invalid freeze accounting')
        arcs = precedences(rows, n, D)
        order = topological(arcs)
        if order is not None:
            if sum(distance(p, order) for p in rows) > lost:
                raise ArithmeticError('invalid recovered order')
            return order
        if lost == budget:
            continue
        # Every original row, even one with no survivors, stays in m.
        for col in cols:
            available = col & D & ~F
            if available and 2*(col & D).bit_count() <= m:
                z = available & -available
                stack.extend([(D ^ z, F), (D, F | z)])
                stats['freezes'] += 1
                break
        else:
            cycle = shortest_cycle(arcs)
            support = 0
            for x, y in zip(cycle, cycle[1:]+cycle[:1]):
                i = arcs[x][y]
                support |= bit(i, x, n) | bit(i, y, n)
            support &= ~F
            if support & ~D or support.bit_count() > 6:
                raise ArithmeticError('bad blocker')
            if topological(precedences(rows, n, F | support)) is not None:
                raise ArithmeticError('blocker does not certify incompatibility')
            stats['hit_'+str(support.bit_count())] += 1
            while support:
                z = support & -support
                stack.append((D ^ z, F))
                support ^= z
    return None


def enough_orders(n, k):
    available = 1
    for a in range(2, n+1):
        if available >= k:
            break
        available *= a
    return k <= available


def pad(chosen, k, n):
    result = set(chosen)
    if len(result) < k:
        for p in permutations(range(n)):
            result.add(p)
            if len(result) == k:
                break
    if len(result) != k:
        raise ArithmeticError('wrong capacity')
    return tuple(sorted(result))


def solve(rows, k, budget, n=None, stats=None):
    """Small-budget decision with exact-k output. n defaults to 0 for empty input."""
    rows = tuple(tuple(p) for p in rows)
    if n is None:
        n = len(rows[0]) if rows else 0
    if not all(type(a) is int for a in (k, budget, n)) or n < 0:
        raise ValueError('integer k, budget and nonnegative integer n required')
    if any(len(p) != n or any(type(a) is not int for a in p)
           or sorted(p) != list(range(n)) for p in rows):
        raise ValueError('each row must permute range(n)')
    if k < 0 or budget < 0 or (rows and not k) or not enough_orders(n, k):
        return None
    weights = Counter(rows)
    T = tuple(sorted(weights))
    t = len(T)
    if t <= k:
        return pad(T, k, n)
    if t > k + budget:
        return None
    if stats is None:
        stats = Counter()
    d = min(budget, len(rows)*n)
    INF = d+1
    table = {}

    def one_cost(U):
        if U not in table:
            cluster = tuple(p for p in U for _ in range(weights[p]))
            for b in range(len(U)-1, d+1):
                q = one(cluster, b, n, stats)
                if q is not None:
                    table[U] = (b, q)
                    break
            else:
                table[U] = (INF, None)
        return table[U]

    for a in range(t-k, min(d, t)+1):
        for A in combinations(T, a):
            C = tuple(p for p in T if p not in A)
            stats['guesses'] += 1
            base = [weights[p]*min((distance(p, q) for q in C), default=INF)
                    for p in A]
            blocks = [tuple(p for i, p in enumerate(A) if mask >> i & 1)
                      for mask in range(1 << a)]
            dp = [(min(INF, sum(v for i, v in enumerate(base) if mask >> i & 1)), ())
                  for mask in range(1 << a)]
            for _ in range(k-len(C)):
                old, dp = dp, dp.copy()
                for mask in range(1, 1 << a):
                    subset = mask
                    while subset:
                        stats['transitions'] += 1
                        z, picked = old[mask ^ subset]
                        if z < dp[mask][0]:
                            val, q = one_cost(blocks[subset])
                            if z + val < dp[mask][0]:
                                dp[mask] = z + val, picked + (q,)
                        subset = (subset-1) & mask
            if dp[-1][0] <= d:
                q = pad(C + dp[-1][1], k, n)
                if cost(rows, q) > d:
                    raise ArithmeticError('bad recovered centers')
                return q
    return None


if __name__ == '__main__':
    import json
    import sys
    print(json.dumps(solve(**json.load(sys.stdin))))
