"""Independent exact checks for the k=4 case of Erdos #677 (standard Python 3).
1) brute force: all pairs n < m <= NMAX with lcm(n+1..n+4) = lcm(m+1..m+4), via a dict of values;
2) the lcm formula M(n,4) = P/6 or P/2 for n < 10^5;
3) the Pell orbit: every positive solution of Y^2-3X^2=-2 with X <= 10^6 lies on the orbit;
4) the Cohn identity X_{j+2r} ≡ -X_j (mod A_r) for r <= 16, j <= 40."""
from math import lcm, isqrt
import sys
NMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 2_000_000
seen = {}; pairs = []
for n in range(NMAX + 1):
    v = lcm(n + 1, n + 2, n + 3, n + 4)
    if v in seen: pairs.append((seen[v], n))
    else: seen[v] = n
print("pairs n<m<=%d with M(n,4)=M(m,4):" % NMAX, pairs)
for n in range(10**5):
    a = n + 1; P = a*(a+1)*(a+2)*(a+3)
    assert lcm(a, a+1, a+2, a+3) == (P // 6 if a % 3 == 0 else P // 2)
orbit = set(); Y, X = 1, 1
while X <= 10**6:
    orbit.add((Y, X)); Y, X = 2*Y + 3*X, Y + 2*X
for X in range(1, 10**6 + 1):
    Y2 = 3*X*X - 2; Y = isqrt(Y2)
    if Y*Y == Y2: assert (Y, X) in orbit, (Y, X)
print("Pell orbit complete for X <= 10^6:", len(orbit), "points")
def XY(j):
    Y, X = 1, 1
    for _ in range(j): Y, X = 2*Y + 3*X, Y + 2*X
    return X, Y
A, B = 1, 0
for r in range(1, 17):
    A, B = 2*A + 3*B, A + 2*B
    for j in range(41):
        (x1, y1), (x2, y2) = XY(j), XY(j + 2*r)
        assert (x1 + x2) % A == 0 and (y1 + y2) % A == 0
print("Cohn identity checked for r <= 16, j <= 40")
