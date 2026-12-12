#!/usr/bin/env python3
"""Independent occurrence-branching versus literal LCS. Standard library only.

All n=1..3 multiset profiles with <=5 rows; n=4 with <=4 rows after
fixing the first row to identity and ordering the suffix; n=5 with <=3
rows under the same normalization. This is a regression test, not a proof.
"""
from collections import Counter, deque
from functools import lru_cache
from itertools import combinations_with_replacement, permutations
import json


def require(p):
    if not p:
        raise AssertionError("Ulam audit failed")


def distance(x, y):
    # Standard string LCS; this function is the only external objective.
    r = [0]*(len(y)+1)
    for a in x:
        prev, r = r, [0]
        for j, b in enumerate(y):
            r.append(prev[j]+1 if a == b else max(prev[j+1], r[-1]))
    return len(x)-r[-1]


def bits(s):
    while s:
        bit = s & -s
        yield bit
        s ^= bit


class Tree:
    def __init__(self, rows):
        self.rows = rows
        self.m = len(rows)
        self.n = n = len(rows[0])
        self.L = n*self.m
        self.all = (1 << self.L)-1
        self.column = [sum(1 << (i*n+x) for i in range(self.m)) for x in range(n)]
        self.edges = []
        for i, row in enumerate(rows):
            for j,y in enumerate(row):
                for x in row[:j]:
                    self.edges.append((x, y, (1 << (i*n+x)) | (1 << (i*n+y))))

    def cycle(self, D):
        # BFS from every vertex; return supporting row-occurrences of a shortest cycle.
        g = [dict() for _ in range(self.n)]
        for x, y, mask in self.edges:
            if D & mask == mask:
                g[x][y] = mask
        best, length = None, self.n+1
        for root in range(self.n):
            q = deque([(root,0,0)])
            seen = {root}
            while q:
                x, dist, labels = q.popleft()
                if dist+1 >= length:
                    break
                if root in g[x]:
                    best, length = labels | g[x][root], dist+1
                    break
                for y, mask in g[x].items():
                    if y not in seen:
                        q.append((y,dist+1,labels|mask))
                        seen.add(y)
        return best

    def optimum(self, stats):
        m, n = self.m, self.n
        def quiet_or_light(D,F):
            for col in self.column:
                s = D & col
                require((F & col).bit_count() <= m - s.bit_count())
                if 2*s.bit_count() <= m and s & ~F:
                    u = s & ~F
                    return u & -u
            return 0

        @lru_cache(None)
        def solve(D,F,d):
            stats['states'] += 1
            lost = self.L - D.bit_count()
            require(F & D == F and F.bit_count() <= lost <= d)
            C = self.cycle(D)
            if C is None:
                return True
            if lost == d:
                return False
            z = quiet_or_light(D,F)
            if z:
                stats['binary_nodes'] += 1
                # Evaluate both children, even when the first already succeeds.
                return solve(D,F|z,d) | solve(D^z,F,d)
            U = C & ~F
            require(U.bit_count() <= 6 and self.cycle(F|U) is not None)
            stats['hit_nodes'] += 1
            if U.bit_count() == 6:
                stats['six_way_nodes'] += 1
            if not U:
                stats['entirely_frozen_cycles'] += 1
            return any([solve(D^z,F,d) for z in bits(U)])
        for d in range(self.L+1):
            stats['budget_calls'] += 1
            if solve(self.all,0,d):
                solve.cache_clear()
                return d
        raise AssertionError("failed at all budgets")


def six_required():
    # The quiet majority condition alone does not allow replacing six by five.
    # Each of three legal 2-cycle branches deletes one different occurrence.
    rows = [(0,1,2),(1,2,0),(2,0,1)]
    T = Tree(rows)
    D = T.all
    for row, letter, opposite, witness in [(0,2,1,2),(1,0,1,0),(2,1,2,1)]:
        # chosen letter and opposite induce a directed 2-cycle between these rows
        positions = [row, witness]
        U = sum((1 << (i*3+letter)) + (1 << (i*3+opposite)) for i in positions)
        require(D & U == U and T.cycle(U) == U)
        require(all(2*(D&col).bit_count() > T.m for col in T.column))
        D ^= 1 << (row*3+letter)
    require(D.bit_count() == 6 and all((D & col).bit_count()==2 for col in T.column))
    require(T.cycle(D) == D)
    for b in bits(D):
        require(T.cycle(D ^ b) is None)


def batch(n, max_rows, normalize):
    orders = list(permutations(range(n)))
    ix = range(len(orders))
    dist = [[distance(x,y) for y in orders] for x in orders]
    stats = Counter()
    for m in range(1,max_rows+1):
        for tail in combinations_with_replacement(ix, m-int(normalize)):
            index = (0,)+tail if normalize else tail
            rows = [orders[j] for j in index]
            found = Tree(rows).optimum(stats)
            truth = min(sum(dist[i][s] for i in index) for s in ix)
            require(found==truth)
            stats['profiles'] += 1
            stats['strictly_non_input'] += int(truth < min(
                sum(dist[i][s] for i in index) for s in index))
            stats['repeated_rows'] += int(len(set(index))<len(index))
    return {'alphabet':n,'row_cap':max_rows,'identity_first':normalize,**stats}


if __name__=='__main__':
    six_required()
    suites = [batch(*args) for args in
              [(1,5,False),(2,5,False),(3,5,False),(4,4,True),(5,3,True)]]
    print(json.dumps({'six_required':True, 'suites':suites},indent=2,sort_keys=True))
