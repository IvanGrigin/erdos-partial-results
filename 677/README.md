# Erdős problem #677, the case k = 4

**Status (27 November 2026).** Found, written and formalised in Lean by Claude (Anthropic, model Claude Opus 5.5) in a research session run by Ivan Grigin; the Lean file was recompiled and the statement re-checked by a second instance (Claude Fable 5.2) with its own exhaustive script. There has been no external peer review. The problem itself remains open; this is one case of it.

**What was already known.** The Diophantine core of this case is classical: T. Ponnudurai, *The Diophantine equation Y(Y+1)(Y+2)(Y+3) = 3X(X+1)(X+2)(X+3)*, J. London Math. Soc. (2) 10 (1975), 232–240, determined all solutions in positive integers, (X, Y) = (2, 3) and (5, 7) (the paper itself was not consulted, only citations of it; that there are no other solutions with X ≤ 3·10^6 is confirmed by the search below). The analogous equation with the factor 2 is due to J. H. E. Cohn (Pacific J. Math. 37 (1971)). So the case k = 4 of problem #677 follows from Ponnudurai's theorem by the short lcm computation in step 1. What this folder adds is that observation, a self-contained elementary proof of exactly what is needed (it uses a congruence condition that Ponnudurai's general equation does not have, so it is shorter and does not reprove his theorem), and a complete Lean formalisation. On this date the page of the problem and its forum thread mention no case of fixed k.

## Statement

Let M(n, k) = lcm(n+1, …, n+k). Erdős asked whether M(n, k) ≠ M(m, k) for all m ≥ n + k.

**Theorem.** If n < m and M(n, 4) = M(m, 4), then (n, m) = (1, 2); here M(1, 4) = M(2, 4) = 60. In particular M(n, 4) ≠ M(m, 4) whenever m ≥ n + 4.

## Proof

Write a = n + 1, a′ = m + 1 and P(a) = a(a+1)(a+2)(a+3).

**1. The lcm.** gcd(a(a+1), (a+2)(a+3)) = gcd(a(a+1), 4a+6), which is 6 if 3 ∣ a and 2 otherwise. Since lcm(a, a+1) = a(a+1) and lcm(a+2, a+3) = (a+2)(a+3), we get M(n, 4) = P(a)/6 if 3 ∣ a and P(a)/2 otherwise. P is strictly increasing, so M(n, 4) = M(m, 4) with n < m forces 3 ∤ a, 3 ∣ a′ and P(a′) = 3·P(a).

**2. A Pell equation.** P(y) = (y² + 3y + 1)² − 1. With X = a² + 3a + 1 and Y = a′² + 3a′ + 1 the equation becomes Y² + 2 = 3X². Moreover s = 2a + 3 and t = 2a′ + 3 satisfy s² = 4X + 5, t² = 4Y + 5, 3 ∤ s, 3 ∣ t.

**3. Descent.** The map (Y, X) ↦ (2Y − 3X, 2X − Y) sends a positive solution of Y² + 2 = 3X² with X > 1 to a positive solution with smaller X. Hence all positive solutions are (Y_j, X_j), j ≥ 0, where (Y_0, X_0) = (1, 1) and (Y_{j+1}, X_{j+1}) = (2Y_j + 3X_j, Y_j + 2X_j): (1,1), (5,3), (19,11), (71,41), …

**4. A sieve modulo 117.** The pair (Y_j, X_j) mod 117 has period 36. Going through the 36 residues, 4X_j + 5 is a square of a number prime to 3 and 4Y_j + 5 is a square of a multiple of 3 (both modulo 117) only if j ≡ 2 (mod 4).

**5. The remaining indices (an argument in the style of Cohn).** Let (2 + √3)^r = A_r + B_r√3. Then X_{j+2r} = 2A_rB_r·Y_j + (2A_r² − 1)·X_j ≡ −X_j (mod A_r), and so X_{j+2ru} ≡ −X_j (mod A_r) for odd u. Let j ≡ 2 (mod 4), j ≠ 2, and write j − 2 = 2^e·u with u odd, e ≥ 2; take r = 2^(e−1). Then X_j ≡ −X_2 = −11 and 4X_j + 5 ≡ −39 (mod A_r). From A_{2r} = 2A_r² − 1 one gets A_{2^s} ≡ 7 (mod 156) for s = 1 and ≡ 97 (mod 156) for s ≥ 2. The Jacobi symbol (−39 / A) depends only on A mod 156 for such A, and (−39 / 7) = (−39 / 97) = −1. So 4X_j + 5 is not a square.

**6. Conclusion.** Only j = 2 remains: X = 11, Y = 19, so a = 2, a′ = 3, that is, n = 1, m = 2. ∎

The second solution of P(Y) = 3P(X), namely (5, 7), corresponds to j = 3 and is excluded in step 4, because 3 ∤ 7.

## Checks

- [check.py](check.py), [check.log](check.log) (written independently of the proof): all pairs n < m ≤ 3·10^6 with M(n, 4) = M(m, 4) — only (1, 2); all solutions of P(y) = 3P(x) with x ≤ 3·10^6 — only (2, 3) and (5, 7).
- [verify_k4.py](verify_k4.py), [verify_k4.log](verify_k4.log) (by the author of the proof): the same search for n ≤ 2·10^6, the lcm formula for n < 10^5, completeness of the Pell orbit for X ≤ 10^6, the identity of step 5 for r ≤ 16.
- [search_smallk.py](search_smallk.py), [search_smallk.log](search_smallk.log): for 3 ≤ k ≤ 12 and n < m ≤ 10^6 every coincidence M(n, k) = M(m, k) has m − n ≤ 3, so there is no counterexample to the problem in this range. This is a search, not a proof.

## Lean

[lean/E677k4.lean](lean/E677k4.lean), Lean 4.36.0 with Mathlib (commit `fc4f59e`); no `sorry`, axioms `propext`, `Classical.choice`, `Quot.sound` only; the finite checks are done by kernel `decide`. The file was compiled twice in the same pinned environment (`lake env lean E677k4.lean`), by its author and independently; a from-scratch `lake build` of this folder has not been run.

```lean
def M (n k : ℕ) : ℕ := ((List.range k).map (fun i => n + 1 + i)).foldr Nat.lcm 1

theorem k4_classification (n m : ℕ) (hnm : n < m) (h : M n 4 = M m 4) : n = 1 ∧ m = 2
theorem erdos677_k4 (n m : ℕ) (h : n + 4 ≤ m) : M n 4 ≠ M m 4
```

## Not done

- The cases k = 3 and k ≥ 5. For k = 3 the question becomes the integer points of the cubic y³ − y = 2(x³ − x), a curve of genus 1; for k ≥ 5 the curves have higher genus. The method above is special to k = 4, where the product reduces to a Pell equation.
- The general problem #677.
