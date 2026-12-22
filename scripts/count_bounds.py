#!/usr/bin/env python3
"""Counting lower bounds for God's number of the n x n x n cube (n=4,5), exact integers.

Method.  Work modulo whole-cube rotation.  Turning layers about one axis gives a commuting
group; modulo turning the whole cube it is Z4^n / diagonal = Z4^(n-1).  Any move sequence can be
regrouped into "syllables": non-trivial elements of one axis group, neighbours on different axes.
If A(x) = sum over non-trivial axis elements of x^cost, the number of canonical sequences of cost
exactly m is at most [x^m] of  1 + 3A/(1-2A).  If the total over m<=d is below the number of
positions, some position needs more than d moves.
"""
from itertools import product
from math import factorial as f
N4 = f(7)*3**6*f(24)**2//f(4)**6
N5 = f(8)*3**7*f(12)*2**10*f(24)**3//f(4)**12
POS = {4:N4, 5:N5}

def moves(n, metric):
    """set of layer vectors in Z4^n allowed as one move"""
    out=set()
    for i in range(n):
        for j in range(i,n):
            if j-i==n-1: continue
            w=j-i+1; outer=(i==0 or j==n-1)
            ok={'SSTM':w==1,'OBTM':outer,'BTM':True}[metric[:-2] if metric.endswith('-q') else metric]
            if ok:
                for t in ((1,3) if metric.endswith('-q') else (1,2,3)):
                    out.add(tuple(t if i<=k<=j else 0 for k in range(n)))
    return out

def axis_poly(n, metric):
    mv=moves(n,metric)
    norm=lambda v: tuple((a-v[0])%4 for a in v)      # quotient by the diagonal
    mv={norm(v) for v in mv}-{(0,)*n}
    dist={(0,)*n:0}; fr=[(0,)*n]; d=0
    while fr:
        d+=1; nx=[]
        for v in fr:
            for m in mv:
                w=norm(tuple((a+b)%4 for a,b in zip(v,m)))
                if w not in dist: dist[w]=d; nx.append(w)
        fr=nx
    assert len(dist)==4**(n-1)
    A=[0]*(max(dist.values())+1)
    for v in dist.values(): A[v]+=1
    A[0]=0
    return A

def spheres(A, upto):
    """S[m]: canonical sequences of cost m.  E = one-axis-ending count: E = A + 2A E, S = 3E... """
    E=[0]*(upto+1)
    for m in range(1,upto+1):
        E[m]=(A[m] if m<len(A) else 0)+2*sum(A[k]*E[m-k] for k in range(1,min(len(A)-1,m-1)+1))
    return [1]+[3*e for e in E[1:]]

def corner_parity_bound(n):
    """Outer-block quarter turns: each move contains exactly one outer layer (n even or odd, frame = DBL corner),
    so it is an odd permutation of the corners.  Length parity = corner parity, and each parity class holds exactly
    half of the positions (a single quarter turn swaps the classes).  Each class must be covered on its own."""
    S=spheres(axis_poly(n,'OBTM-q'),150); worst=0
    for par in (0,1):
        tot=0
        for m in range(par,151,2):
            tot+=S[m]
            if 2*tot>=POS[n]: worst=max(worst,m); break
    return worst

if __name__=="__main__":
    for n in (4,5):
        print(f"\nn={n}: positions = {POS[n]} = {POS[n]:.4e}")
        for metric in ('SSTM','OBTM','BTM','SSTM-q','OBTM-q','BTM-q'):
            A=axis_poly(n,metric); S=spheres(A,150); tot=0
            for m,s in enumerate(S):
                if tot+s>=POS[n]:
                    print(f"  {metric:7s} axis poly {A[1:]}  lower bound {m}   (<= {m-1} moves reach at most {tot/POS[n]:.4f} of positions; <= {m}: {float((tot+s)/POS[n]):.2f}x)")
                    break
                tot+=s
    for n in (4,5): print(f"n={n} OBTM-q with corner parity: lower bound {corner_parity_bound(n)}")
