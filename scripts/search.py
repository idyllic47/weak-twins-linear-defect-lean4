"""Exact three-way position search and constructive checks. Requires numpy and numba."""
from itertools import permutations
from random import Random
from math import factorial
import argparse

import numpy as np
from numba import njit
from blocks import quarter, staircase


@njit
def feasible(p, w, x, y, i=0, a=0, b=0):
    if a == w and b == w:
        return True
    if len(p) - i < 2 * w - a - b:
        return False
    # Assign the first selected position to X by symmetry.
    if a < w and (a == 0 or a >= b or (x[a-1] < p[i]) == (y[a-1] < y[a])):
        x[a] = p[i]
        if feasible(p, w, x, y, i+1, a+1, b):
            return True
    if a and b < w and (b == 0 or b >= a or (y[b-1] < p[i]) == (x[b-1] < x[b])):
        y[b] = p[i]
        if feasible(p, w, x, y, i+1, a, b+1):
            return True
    if len(p) - i > 2 * w - a - b:
        return feasible(p, w, x, y, i+1, a, b)
    return False


def optimum(p):
    p = np.asarray(p, dtype=np.int64)
    x, y = np.empty_like(p), np.empty_like(p)
    return next(w for w in range(len(p)//2, -1, -1) if feasible(p, w, x, y))


def fifth(p):
    lo = hi = ([], [])
    t = 0
    for s in range(0, len(p)-4, 5):
        a,b,c,d,e = sorted(range(s,s+5), key=p.__getitem__)
        if p[b] >= t:
            pairs = [(b,c),(d,e)]
        elif p[d] < t:
            pairs = [(a,b),(c,d)]
        else:
            pairs = [(a,b),(d,e)]
        paths = []
        for i,j in pairs:
            assert (p[i] < t) == (p[j] < t)
            x,y = hi if p[i] < t else lo
            paths.append((x+[i], y+[j]))
        lo,hi = paths
        t = p[pairs[1][0]]
    x,y = lo
    assert len(x) == len(y) == len(p)//5 and set(x).isdisjoint(y)
    assert x == sorted(set(x)) and y == sorted(set(y))
    assert all((p[a]<p[b]) == (p[c]<p[d]) for a,b,c,d in zip(x,x[1:],y,y[1:]))
    return len(x)


def exhaustive(n):
    best, arg = n, ()
    for p in permutations(range(n)):
        if n <= 9:
            fifth(p)
            bucket_candidate(p)
            quarter(np.asarray(p, dtype=np.int64))
        # The minimum is determined by testing for a strict improvement.
        v = np.asarray(p, dtype=np.int64)
        if best > n//2 or not feasible(v, best, np.empty_like(v), np.empty_like(v)):
            best, arg = optimum(p), p
    print(n, factorial(n), best, arg, flush=True)


def bucket_candidate(p):
    """Recursively use disjoint value intervals. Keep only checked joins."""
    def build(indices):
        if len(indices) < 2:
            return [], []
        if len(indices) == 2:
            return indices[:1], indices[1:]
        vals = sorted(p[i] for i in indices)
        cut = vals[len(vals)//2]
        runs = []
        for i in indices:
            side = p[i] < cut
            if not runs or side != runs[-1][0]:
                runs.append((side, []))
            runs[-1][1].append(i)
        reps = [run[0] for _,run in runs]
        # Two contiguous even-length alternating segments have equal phase.
        m = 2*(len(reps)//4)
        best = reps[:m], reps[m:2*m]
        joined = [], []
        previous = None
        for side,run in runs:
            x,y = build(run)
            if x and side != previous:
                joined[0].extend(x)
                joined[1].extend(y)
                previous = side
            if len(x)>len(best[0]):
                best = x,y
        return max((best,joined,([indices[0]],[indices[1]])),key=lambda xy:len(xy[0]))
    x,y = build(list(range(len(p))))
    assert x == sorted(set(x)) and y == sorted(set(y)) and set(x).isdisjoint(y)
    assert len(x)==len(y)
    assert all((p[a]<p[b])==(p[c]<p[d]) for a,b,c,d in zip(x,x[1:],y,y[1:]))
    return len(x)


def layered_witness(n):
    p = staircase(n)
    runs = []
    for i,v in enumerate(p):
        if not i or v<p[i-1]:
            runs.append([])
        runs[-1].append(i)
    x = [a for run in runs for a in run[:2*(len(run)//2):2]]
    y = [a for run in runs for a in run[1::2]]
    assert len(x)==len(y) and set(x).isdisjoint(y)
    assert all((p[a]<p[b])==(p[c]<p[d]) for a,b,c,d in zip(x,x[1:],y,y[1:]))
    # padded_upper gives the matching upper bound for this particular input.
    from math import isqrt
    assert len(x)==(n-(isqrt(n)-1))//2
    return len(x)


def search():
    rng = Random(1708)
    for n in range(8,31):
        p = staircase(n)
        best = optimum(p)
        for _ in range(64):
            q = p.copy()
            i,j = rng.sample(range(n),2)
            q[i],q[j] = q[j],q[i]
            fifth(q)
            quarter(np.asarray(q, dtype=np.int64))
            w = optimum(q)
            if w <= best:
                best,p = w,q
        print("local",n,best,p,flush=True)
    for n in (50,100,250,500):
        for _ in range(100):
            q = rng.sample(range(n),n)
            fifth(q)
            quarter(np.asarray(q, dtype=np.int64))
        for q in (staircase(n),list(range(n)),list(range(n))[::-1],list(range(1,n))+[0],
                  [i for k in range(n//2) for i in (k,n-1-k)]):
            fifth(q)
            quarter(np.asarray(q, dtype=np.int64))
        print("witness checks",n,105,"layered optimum",layered_witness(n))
        p = staircase(n)
        score = bucket_candidate(p)
        for _ in range(128):
            q = p.copy()
            i,j = rng.sample(range(n),2)
            q[i],q[j] = q[j],q[i]
            fifth(q)
            quarter(np.asarray(q,dtype=np.int64))
            value = bucket_candidate(q)
            if value <= score:
                p,score = q,value
        print("bucket search",n,score,"quarter guarantee",n//4)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--max-n",type=int,default=10)
    parser.add_argument("--search",action="store_true")
    args = parser.parse_args()
    if args.search:
        search()
    else:
        for n in range(1,args.max_n+1):
            exhaustive(n)
