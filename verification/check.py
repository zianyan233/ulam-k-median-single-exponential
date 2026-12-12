#!/usr/bin/env python3
"""Raw exhaustive k-center-set comparison; despite that terminology the cost is a sum."""
from collections import Counter
from itertools import combinations, combinations_with_replacement, permutations
from json import dumps
from math import comb
from median import solve


def must(p):
    if not p:
        raise AssertionError('inconsistent verification result')


def literally(p, q):
    for r in range(len(p), -1, -1):
        if set(combinations(p,r)).intersection(combinations(q,r)):
            return len(p)-r
    raise ArithmeticError('empty subsequence missing')


def case(n, m_cap, normalize):
    perms = tuple(permutations(range(n)))
    ix = tuple(range(len(perms)))
    dist = {p:{q:literally(p,q) for q in perms} for p in perms}
    counts, stats = Counter(), Counter()
    for m in range(1, m_cap+1):
        for ids in combinations_with_replacement(ix, m-int(normalize)):
            rows = tuple(perms[i] for i in (((0,) + ids) if normalize else ids))
            t = len(set(rows))
            counts['profiles'] += 1
            for k in range(1, t+1):
                def total(cs):
                    return sum(min(dist[p][q] for q in cs) for p in rows)
                exact = min(total(cs) for cs in combinations(perms, k))
                discrete = min(total(cs) for cs in combinations(set(rows), k))
                counts['tasks'] += 1
                counts['strict_noninput_multicenter'] += int(k > 1 and exact < discrete)
                # The boundary, plus every strictly smaller nonnegative budget when n<=3.
                for d in range(0 if n<=3 else max(0,exact-1), exact+1):
                    counts['decisions'] += 1
                    witness = solve(rows, k, d, stats=stats)
                    must((witness is None) == (d < exact))
                    if witness is not None:
                        must(k==len(witness)==len(set(witness)))
                        must(total(witness)==exact)
            must(solve(rows, 0, m*n) is None)
            must(solve(rows, len(perms)+1, m*n) is None)
    return dict(n=n, m_cap=m_cap, normalize=normalize, counts=dict(counts), search=dict(stats))


def sizes():
    pairs = 0
    for t in range(31):
        for d in range(1,31):
            k = max(t-d,0)
            lhs = sum(comb(t,i) for i in range(d+1))
            must(lhs <= comb(t+d,d))
            must(d**d * lhs <= (4*(k+2*d))**d)
            must(sum(comb(d,i)*2**i for i in range(d+1)) == 3**d)
            pairs += 1
    return pairs


def boundary():
    must(solve([],0,0)==())
    must(solve([],1,0)==((),))
    must(solve([],2,0) is None)
    must(solve([],2,0,2)==((0,1),(1,0)))
    must(solve([()],1,0)==((),))
    must(solve([()],0,0) is None)
    must(solve([()],1,-1) is None)
    must(solve([(0,1)],-2,3) is None)
    must(solve([(1,0)],2,0)==((0,1),(1,0)))
    must(solve([(0,1),(0,1),(1,0)],1,1)==((0,1),))


def balance():
    for sign in (False,True):
        a,b,c,e = True,False,True,False
        must((sign or a or b) and ((not a) or c or e) and
             ((not b) or (not c) or (not e)))
    for h in range(2,202,2):
        s = 3*h
        must((s+2*s+1)==9*h+1 and (5*s//2-h)==13*h//2)


if __name__ == '__main__':
    boundary()
    balance()
    out = [case(n, 5 if n<4 else 4, n>=4) for n in range(1,5)]
    must(any(x['counts']['strict_noninput_multicenter'] for x in out))
    print(dumps(dict(profiles=out, count_checks=sizes(),
                      balance_and_boundary=True), sort_keys=True, indent=2))
