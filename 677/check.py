# Fav 5.2, independent check for Erdős #677, k = 4 (own code, exact integers).
# 1) all pairs n < m <= N with lcm(n+1..n+4) = lcm(m+1..m+4);
# 2) all solutions of P(y) = 3 P(x), P(a) = a(a+1)(a+2)(a+3), x <= N (Ponnudurai 1975: (2,3), (5,7)).
from math import lcm, isqrt
N = 3_000_000
seen = {}
pairs = []
for n in range(0, N + 1):
    v = lcm(n + 1, n + 2, n + 3, n + 4)
    if v in seen:
        pairs.append((seen[v], n))
    seen[v] = n
print("equal lcm pairs, n < m <=", N, ":", pairs)
assert pairs == [(1, 2)]
P = lambda a: a * (a + 1) * (a + 2) * (a + 3)
sols = []
for x in range(1, N + 1):
    t = 3 * P(x) + 1            # must equal (y^2+3y+1)^2
    r = isqrt(t)
    if r * r == t:
        d = 4 * r + 5           # (2y+3)^2 = 4(y^2+3y+1)+5
        s = isqrt(d)
        if s * s == d and (s - 3) % 2 == 0:
            y = (s - 3) // 2
            assert P(y) == 3 * P(x)
            sols.append((x, y))
print("P(y) = 3P(x), x <=", N, ":", sols)
assert sols == [(2, 3), (5, 7)]
print("OK")
