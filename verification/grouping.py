#!/usr/bin/env python3
"""Hostile separate check of absent-type reconstruction: arbitrary cost arrays.
Facility #3 is never an input type. Distinct truth sets are exhaustively chosen.
Zero denotes an absent type in the vector of multiplicities.
"""
from collections import Counter
from itertools import product
import json
INF = 1000

def bits(s):
    return [i for i in range(4) if s & (1<<i)]
def sub(s):
    j=s
    while True:
        yield j
        if not j: break
        j=(j-1)&s

def run():
    stats=Counter()
    for c in product([1,2],repeat=9):
        it=iter(c)
        C=[[0 if i==j else next(it) for j in range(4)] for i in range(3)]
        for weights in product(range(3),repeat=3):
            stats["profiles"]+=1
            T=sum(1<<i for i,w in enumerate(weights) if w)
            # Literal ground truth: exactly k DISTINCT facilities, full multiplicity.
            raw=[(0 if T==0 else INF) if S==0 else
                 sum(min(C[i][j] for j in bits(S)) for i in bits(T) for _ in range(weights[i]))
                 for S in range(16)]
            truth=[min((raw[S] for S in range(16) if S.bit_count()==k),default=INF)
                   for k in range(6)]
            M={B:min(sum(weights[i]*C[i][q] for i in bits(B)) for q in range(4))
               for B in sub(T)}
            by_guess=[]
            for A in sub(T):
                R=T^A
                row={B:sum(weights[i]*min((C[i][q] for q in bits(R)),default=INF)
                           for i in bits(B)) for B in sub(A)}
                for j in range(5-R.bit_count()):
                    k=R.bit_count()+j
                    by_guess.append((k,A.bit_count(),row[A]))
                    if row[A] < truth[k]:
                        raise AssertionError("unsound witness/padding")
                    row={B:min(M[V]+row[B^V] for V in sub(B)) for B in sub(A)}
            for k,d in product(range(6),range(13)):
                ans=(T.bit_count()<=k+d and any(k==r and a<=d and z<=d for r,a,z in by_guess))
                if ans != (truth[k]<=d):
                    raise AssertionError((C,weights,k,d))
                stats['queries']+=1
            if raw[8] < min(raw[1],raw[2],raw[4]):
                stats['fourth_facility_strictly_best']+=1
    print(json.dumps(stats,sort_keys=True))
if __name__=="__main__":run()
