"""Eight-position construction, local certificate replay, and layered examples."""
from collections import deque
from itertools import combinations, permutations
from math import isqrt
from pathlib import Path
import re

import numpy as np
from numba import njit


def make_patterns():
    pairs = list(combinations(range(8), 2))
    return np.array([(a,b,c,d) for (a,b),(c,d) in combinations(pairs, 2)
                     if len({a,b,c,d}) == 4], dtype=np.int64)


PATTERNS = make_patterns()


@njit
def quarter(p):
    """Return increasing position lists. Track back from the leftmost block."""
    n = len(p)
    blocks, rem = divmod(n, 8)
    records = np.zeros((blocks, 2, 5), dtype=np.int64)
    t = 0
    for block in range(blocks-1, -1, -1):
        s = rem + 8*block
        smallest_upper, largest_lower = n, -1
        for a,b,c,d in PATTERNS:
            a,b,c,d = s+a,s+b,s+c,s+d
            if (p[a]<p[b]) != (p[c]<p[d]) or (p[b]<t) != (p[d]<t):
                continue
            # Heads below t can connect to the high suffix (state 1).
            state = int(p[b]<t)
            upper,lower = max(p[a],p[c]),min(p[a],p[c])
            if upper < smallest_upper:
                smallest_upper = upper
                records[block,0,:] = (a,b,c,d,state)
            if lower > largest_lower:
                largest_lower = lower
                records[block,1,:] = (a,b,c,d,state)
        assert smallest_upper < largest_lower
        t = largest_lower
    x,y = np.empty(n//4,np.int64),np.empty(n//4,np.int64)
    used,state = 0,0
    if rem >= 4:
        for i,j in ((0,1),(1,2),(0,2)):
            if (p[i]<t) == (p[j]<t):
                x[0],y[0],used,state = i,j,1,int(p[i]<t)
                break
    for block in range(blocks):
        a,b,c,d,state = records[block,state]
        x[used],x[used+1],y[used],y[used+1] = a,b,c,d
        used += 2
    assert used == n//4
    mask = np.zeros(n,np.bool_)
    for i in range(used):
        a,c = x[i],y[i]
        assert 0 <= a < n and 0 <= c < n and a != c and not mask[a] and not mask[c]
        mask[a] = mask[c] = True
        if i:
            assert x[i-1] < a and y[i-1] < c
            assert (p[x[i-1]] < p[a]) == (p[y[i-1]] < p[c])
    return x,y


def staircase(n):
    if not n:
        return []
    k = isqrt(n)-1
    return list(range(k*k,n)) + [v for j in reversed(range(k)) for v in range(j*j,(j+1)**2)]


def forced_walks(t,u):
    edges = [7*a+b for a in range(7) for b in range(7) if a!=b]
    adj = {e:[] for e in edges}
    for e in edges:
        a,b = divmod(e,7)
        for f in edges:
            d,c = divmod(f,7)
            if (len({a,b,c,d}) == 4 and (a<b)==(c<d)
                    and (a<u)==(c<u) and (b<t)==(d<t)):
                adj[e].append(f)

    def path(a,b):
        queue, seen = deque([[a]]), {a}
        while queue:
            p = queue.popleft()
            for v in adj[p[-1]]:
                if v not in seen:
                    if v == b:
                        return p[1:]+[v]
                    seen.add(v)
                    queue.append(p+[v])

    candidates = []
    for e in edges:
        a,b = divmod(e,7)
        rev = 7*b+a
        f,g = path(e,rev),path(rev,e)
        if f and g:
            candidates.append((e,f,g))
    return min(candidates,key=lambda row:len(row[1])+len(row[2]))


if __name__ == "__main__":
    lean = Path(__file__).resolve().parents[1] / "WeakTwins/Core.lean"
    src = lean.read_text(encoding="utf-8")
    total = 0
    rows = []
    for t in range(8):
        for u in range(8):
            e,p,q = forced_walks(t,u)
            rows.append(f"⟨{e}, {p}, {q}⟩".replace(", ",","))
            total += len(p)+len(q)
    cert = src.split("private def walks : List Walks := [",1)[1].split("private def MatchRanks",1)[0]
    assert "".join(rows) == re.sub(r"[\s,]+(?=⟨)|\s","",cert).removesuffix("]").strip()
    print("Lean certificate rows",len(rows),"implication steps",total)
    for n in range(1,31):
        p = np.array(staircase(n),np.int64)
        quarter(p)
    for n in (7,8):
        bad = None
        for p in permutations(range(n)):
            pairs = [(min(p[a],p[c]),max(p[a],p[c]),min(p[b],p[d]),max(p[b],p[d]))
                     for a,b,c,d in PATTERNS if max(a,b,c,d)<n and (p[a]<p[b])==(p[c]<p[d])]
            for t in range(n+1):
                ok = [(a,b) for a,b,c,d in pairs if d<t or t<=c]
                if not ok or min(b for a,b in ok) >= max(a for a,b in ok):
                    bad = (p,t)
                    break
            if bad:
                break
        print("two-step transfer",n,"first failure",bad)
        assert (bad is None) == (n==8)
