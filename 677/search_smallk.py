"""Collisions M(n,k) = M(m,k), n < m <= N, for 3 <= k <= KMAX (exact integers, dict of values).
Writes every collision (including m < n+k) to search_smallk.log as it goes."""
import sys, time
from math import lcm
N = int(sys.argv[1]); KMAX = int(sys.argv[2])
out = open("search_smallk.log", "a")
t0 = time.time()
for k in range(3, KMAX + 1):
    seen = {}; hits = []
    for n in range(N + 1):
        v = lcm(*range(n + 1, n + k + 1))
        if v in seen: hits.append((seen[v], n))
        else: seen[v] = n
    line = f"k={k} N={N}: collisions {hits}  ({time.time()-t0:.0f}s)"
    print(line); out.write(line + "\n"); out.flush()
