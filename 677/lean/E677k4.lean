import Mathlib

/-!
# Erdős Problem #677, the case `k = 4`

`M(n, k) = lcm(n+1, …, n+k)`.  Erdős asked whether `M(n, k) ≠ M(m, k)` for all `m ≥ n + k`.

Proved here in full (`erdos677_k4`): for `k = 4` the answer is yes.  More precisely
(`k4_classification`): if `n < m` and `M(n,4) = M(m,4)`, then `(n, m) = (1, 2)`
(`M(1,4) = M(2,4) = 60`).

Route: `M(n,4)·c = a(a+1)(a+2)(a+3)` with `a = n+1`, `c = 6` if `3 ∣ a` and `c = 2` otherwise
(`M4`); equality forces `Y² + 2 = 3X²` with `X = a²+3a+1`, `Y = a'²+3a'+1` and `3 ∤ a`, `3 ∣ a'`;
by descent `(Y, X)` lies on the orbit of `(1,1)` under `(Y,X) ↦ (2Y+3X, Y+2X)` (`descent`);
a check modulo 117 gives `j ≡ 2 (mod 4)` (`check117`); for `j ≠ 2` a Cohn-type argument with the
Jacobi symbol `(−39 / A_{2^s}) = −1`, where `(2+√3)^r = A_r + B_r√3`, shows that `4X_j + 5`
is not a square.
-/

namespace E677k4

/-- `M(n, k) = lcm(n+1, …, n+k)`. -/
def M (n k : ℕ) : ℕ := ((List.range k).map (fun i => n + 1 + i)).foldr Nat.lcm 1

def P (a : ℕ) : ℕ := a * (a + 1) * (a + 2) * (a + 3)

/-! ### The lcm of four consecutive numbers -/

theorem gcd_four (a : ℕ) :
    Nat.gcd (a * (a + 1)) ((a + 2) * (a + 3)) = if 3 ∣ a then 6 else 2 := by
  have h1 : (a + 2) * (a + 3) = (4 * a + 6) + a * (a + 1) := by ring
  rw [h1, Nat.gcd_add_self_right]
  obtain ⟨w, hw⟩ : ∃ w, a * (a + 1) = 2 * w := by
    rcases Nat.even_mul_succ_self a with ⟨w, hw⟩; exact ⟨w, by omega⟩
  have h2 : 4 * a + 6 = 2 * (2 * a + 3) := by ring
  rw [hw, h2, Nat.gcd_mul_left]
  have hodd : Nat.Coprime 2 (2 * a + 3) :=
    (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega)
  have h3 : Nat.gcd w (2 * a + 3) = Nat.gcd (a * (a + 1)) (2 * a + 3) := by
    rw [hw, Nat.Coprime.gcd_mul_left_cancel w hodd]
  have hcop : Nat.Coprime a (a + 1) := by simp
  have h4 : Nat.gcd (a * (a + 1)) (2 * a + 3) = Nat.gcd 3 a := by
    rw [Nat.gcd_comm, Nat.Coprime.gcd_mul _ hcop]
    have e1 : Nat.gcd (2 * a + 3) a = Nat.gcd 3 a := by
      rw [show 2 * a + 3 = 3 + a * 2 by ring, Nat.gcd_comm, Nat.gcd_add_mul_left_right,
        Nat.gcd_comm]
    have e2 : Nat.gcd (2 * a + 3) (a + 1) = 1 := by
      rw [show 2 * a + 3 = 1 + (a + 1) * 2 by ring, Nat.gcd_comm, Nat.gcd_add_mul_left_right]
      simp
    rw [e1, e2, mul_one]
  rw [h3, h4]
  split_ifs with h
  · rw [Nat.gcd_eq_left h]
  · rw [(Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr h]

theorem M4 (n : ℕ) : M n 4 * (if 3 ∣ n + 1 then 6 else 2) = P (n + 1) := by
  have hM : M n 4 = Nat.lcm ((n + 1) * (n + 2)) ((n + 3) * (n + 4)) := by
    simp only [M, List.range_succ, List.range_zero, List.nil_append, List.map_append,
      List.map_cons, List.map_nil, List.cons_append, List.foldr_cons, List.foldr_nil,
      Nat.lcm_one_right, add_zero]
    have c1 : Nat.Coprime (n + 1) (n + 1 + 1) := by simp
    have c2 : Nat.Coprime (n + 1 + 2) (n + 1 + 3) := by
      rw [show n + 1 + 3 = n + 1 + 2 + 1 by ring]; simp
    rw [← Nat.lcm_assoc, ← Nat.lcm_assoc, Nat.lcm_assoc (Nat.lcm _ _), Nat.Coprime.lcm_eq_mul c1,
      Nat.Coprime.lcm_eq_mul c2]
  have g := gcd_four (n + 1)
  rw [show n + 1 + 1 = n + 2 by ring, show n + 1 + 2 = n + 3 by ring,
    show n + 1 + 3 = n + 4 by ring] at g
  rw [hM, ← g, mul_comm, Nat.gcd_mul_lcm, P]
  ring

theorem P_strictMono : StrictMono P := by
  intro a b h
  unfold P
  have := Nat.mul_lt_mul'' (Nat.mul_lt_mul'' (Nat.mul_lt_mul'' h (Nat.add_lt_add_right h 1))
    (Nat.add_lt_add_right h 2)) (Nat.add_lt_add_right h 3)
  exact this

/-! ### The Pell orbit -/

/-- `(Y_j, X_j)`: `(1,1)`, then `(Y, X) ↦ (2Y + 3X, Y + 2X)`. -/
def YX : ℕ → ℕ × ℕ
  | 0 => (1, 1)
  | j + 1 => (2 * (YX j).1 + 3 * (YX j).2, (YX j).1 + 2 * (YX j).2)

theorem descent : ∀ X Y : ℕ, Y ^ 2 + 2 = 3 * X ^ 2 → ∃ j, YX j = (Y, X) := by
  intro X
  induction X using Nat.strong_induction_on with
  | _ X ih =>
    intro Y h
    rcases Nat.lt_or_ge X 2 with hX | hX
    · interval_cases X
      · omega
      · have : Y = 1 := by nlinarith
        exact ⟨0, by simp [YX, this]⟩
    · have hY1 : Y < 2 * X := by nlinarith
      have hY2 : 3 * X ≤ 2 * Y := by nlinarith
      have hXY : X < Y := by nlinarith
      obtain ⟨j, hj⟩ := ih (2 * X - Y) (by omega) (2 * Y - 3 * X) (by
        zify [hY1.le, hY2]
        have : (Y : ℤ) ^ 2 + 2 = 3 * X ^ 2 := by exact_mod_cast h
        linear_combination this)
      refine ⟨j + 1, ?_⟩
      simp only [YX, hj, Prod.mk.injEq]
      omega

/-! ### `(2 + √3)^r = A_r + B_r √3` and the shift identity -/

def AB : ℕ → ℕ × ℕ
  | 0 => (1, 0)
  | r + 1 => (2 * (AB r).1 + 3 * (AB r).2, (AB r).1 + 2 * (AB r).2)

theorem shift (j r : ℕ) :
    YX (j + r) = ((AB r).1 * (YX j).1 + 3 * (AB r).2 * (YX j).2,
      (AB r).2 * (YX j).1 + (AB r).1 * (YX j).2) := by
  induction r with
  | zero => simp [AB]
  | succ r ih =>
    rw [← add_assoc, YX, ih]
    simp only [AB, Prod.mk.injEq]
    constructor <;> ring

theorem AB_add (r s : ℕ) :
    AB (r + s) = ((AB r).1 * (AB s).1 + 3 * (AB r).2 * (AB s).2,
      (AB r).1 * (AB s).2 + (AB r).2 * (AB s).1) := by
  induction s with
  | zero => simp [AB]
  | succ s ih =>
    rw [← add_assoc, AB, ih]
    simp only [AB, Prod.mk.injEq]
    constructor <;> ring

theorem AB_norm (r : ℕ) : (AB r).1 ^ 2 = 3 * (AB r).2 ^ 2 + 1 := by
  induction r with
  | zero => simp [AB]
  | succ r ih => simp only [AB]; nlinarith [ih]

/-- `X_{j + 2r} ≡ −X_j (mod A_r)`. -/
theorem cohn_shift (j r : ℕ) :
    ((AB r).1 : ℤ) ∣ ((YX (j + 2 * r)).2 : ℤ) + (YX j).2 := by
  rw [shift, two_mul, AB_add]
  simp only
  have hn := AB_norm r
  refine ⟨2 * (AB r).2 * (YX j).1 + 2 * (AB r).1 * (YX j).2, ?_⟩
  push_cast
  have hn' : ((AB r).1 : ℤ) ^ 2 = 3 * ((AB r).2 : ℤ) ^ 2 + 1 := by exact_mod_cast hn
  linear_combination (-(YX j).2 : ℤ) * hn'

theorem cohn_odd (j r u : ℕ) (hu : Odd u) :
    ((AB r).1 : ℤ) ∣ ((YX (j + 2 * r * u)).2 : ℤ) + (YX j).2 := by
  obtain ⟨v, rfl⟩ := hu
  induction v with
  | zero => simpa using cohn_shift j r
  | succ v ih =>
    have h1 := cohn_shift (j + 2 * r * (2 * v + 1)) r
    have h2 := cohn_shift (j + 2 * r * (2 * v + 1) + 2 * r) r
    rw [show j + 2 * r * (2 * v + 1) + 2 * r + 2 * r = j + 2 * r * (2 * (v + 1) + 1) by ring]
      at h2
    have e := dvd_sub (dvd_add ih h2) h1
    convert e using 1
    ring

/-! ### `A_{2^s} mod 156` and the Jacobi symbol -/

theorem A_double (r : ℕ) : (AB (2 * r)).1 = 2 * (AB r).1 ^ 2 - 1 := by
  rw [two_mul, AB_add]
  have h := AB_norm r
  simp only
  have h1 : 1 ≤ 2 * (AB r).1 ^ 2 := by nlinarith
  zify [h1]
  have h' : ((AB r).1 : ℤ) ^ 2 = 3 * ((AB r).2 : ℤ) ^ 2 + 1 := by exact_mod_cast h
  linear_combination -h'

theorem step156 (x : ℕ) (hx : 1 ≤ x) (h : x % 156 = 7 ∨ x % 156 = 97) :
    (2 * x ^ 2 - 1) % 156 = 97 := by
  have h0 : 1 ≤ 2 * x ^ 2 := by nlinarith
  have e1 : (2 * x ^ 2 - 1) % 156 = (2 * x ^ 2 % 156 + 155) % 156 := by omega
  have e2 : 2 * x ^ 2 % 156 = (2 * ((x % 156) ^ 2 % 156)) % 156 := by
    rw [Nat.mul_mod, Nat.pow_mod]
  rw [e1, e2]
  rcases h with h | h <;> rw [h] <;> norm_num

theorem A_pow_two_mod (s : ℕ) (hs : 1 ≤ s) :
    (AB (2 ^ s)).1 % 156 = 7 ∨ (AB (2 ^ s)).1 % 156 = 97 := by
  induction s, hs using Nat.le_induction with
  | base => left; decide
  | succ s hs ih =>
    rw [pow_succ, mul_comm, A_double]
    have hpos : 1 ≤ (AB (2 ^ s)).1 := by
      have := AB_norm (2 ^ s); nlinarith
    exact Or.inr (step156 _ hpos ih)

theorem jac (s : ℕ) (hs : 1 ≤ s) : jacobiSym (-39) (AB (2 ^ s)).1 = -1 := by
  have hodd : Odd (AB (2 ^ s)).1 := by
    rcases A_pow_two_mod s hs with h | h <;> exact Nat.odd_iff.mpr (by omega)
  rw [jacobiSym.mod_right _ hodd]
  rcases A_pow_two_mod s hs with h | h
  · rw [show (4 * (-39 : ℤ).natAbs) = 156 by norm_num, h]; norm_num
  · rw [show (4 * (-39 : ℤ).natAbs) = 156 by norm_num, h]; norm_num

/-! ### The check modulo 117 -/

def YXm : ℕ → ℕ × ℕ
  | 0 => (1, 1)
  | j + 1 => ((2 * (YXm j).1 + 3 * (YXm j).2) % 117, ((YXm j).1 + 2 * (YXm j).2) % 117)

theorem YXm_eq (j : ℕ) : YXm j = ((YX j).1 % 117, (YX j).2 % 117) := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [YXm, YX, ih, Prod.mk.injEq]; constructor <;> omega

def okS (v : ℕ) : Bool := (List.range 117).any fun s => s % 3 != 0 && s * s % 117 == v
def okT (v : ℕ) : Bool := (List.range 117).any fun t => t % 3 == 0 && t * t % 117 == v

theorem check117 : (List.range 36).all (fun c => c % 4 == 2 ||
    !(okS ((4 * (YXm c).2 + 5) % 117) && okT ((4 * (YXm c).1 + 5) % 117))) = true := by
  decide

theorem period36 (j : ℕ) : YXm (j + 36) = YXm j := by
  rw [YXm_eq, YXm_eq, shift]
  have hA : (AB 36).1 % 117 = 1 := by decide
  have hB : (AB 36).2 % 117 = 0 := by decide
  simp only [Prod.mk.injEq]
  constructor
  · rw [Nat.add_mod, Nat.mul_mod, hA, Nat.mul_mod (3 * _), Nat.mul_mod 3, hB]; simp
  · rw [Nat.add_mod, Nat.mul_mod, hB, Nat.mul_mod (AB 36).1, hA]; simp

theorem YXm_mod (j : ℕ) : YXm j = YXm (j % 36) := by
  conv_lhs => rw [← Nat.mod_add_div j 36]
  generalize j % 36 = c
  induction j / 36 with
  | zero => rfl
  | succ q ih => rw [show c + 36 * (q + 1) = c + 36 * q + 36 by ring, period36, ih]

theorem j_mod4 (j s t : ℕ) (hs : s ^ 2 = 4 * (YX j).2 + 5) (hs3 : ¬ 3 ∣ s)
    (ht : t ^ 2 = 4 * (YX j).1 + 5) (ht3 : 3 ∣ t) : j % 4 = 2 := by
  have hc := check117
  rw [List.all_eq_true] at hc
  have := hc (j % 36) (List.mem_range.mpr (Nat.mod_lt _ (by norm_num)))
  have hm := YXm_mod j
  rw [YXm_eq] at hm
  have h1 : okS ((4 * (YXm (j % 36)).2 + 5) % 117) = true := by
    rw [← hm]
    simp only [okS, List.any_eq_true, List.mem_range, Bool.and_eq_true, bne_iff_ne, ne_eq,
      beq_iff_eq]
    refine ⟨s % 117, Nat.mod_lt _ (by norm_num), by omega, ?_⟩
    rw [← Nat.mul_mod, ← sq, hs]
    omega
  have h2 : okT ((4 * (YXm (j % 36)).1 + 5) % 117) = true := by
    rw [← hm]
    simp only [okT, List.any_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq]
    refine ⟨t % 117, Nat.mod_lt _ (by norm_num), by omega, ?_⟩
    rw [← Nat.mul_mod, ← sq, ht]
    omega
  rw [h1, h2] at this
  simp at this
  omega

/-! ### Main theorem -/

theorem not_square (j : ℕ) (hj : j % 4 = 2) (hj2 : j ≠ 2) (s : ℕ)
    (hs : s ^ 2 = 4 * (YX j).2 + 5) : False := by
  obtain ⟨e, u, hu, he⟩ := Nat.exists_eq_two_pow_mul_odd (show j - 2 ≠ 0 by omega)
  have he2 : 2 ≤ e := by
    by_contra h
    interval_cases e
    · simp at he; obtain ⟨v, rfl⟩ := hu; omega
    · obtain ⟨v, rfl⟩ := hu; omega
  set r := 2 ^ (e - 1)
  have hjr : j = 2 + 2 * r * u := by
    have : 2 * r = 2 ^ e := by
      simp only [r]; rw [← pow_succ']; congr 1; omega
    rw [this]; omega
  have hd := cohn_odd 2 r u hu
  rw [← hjr] at hd
  have h11 : (YX 2).2 = 11 := by decide
  rw [h11] at hd
  have hJ := jac (e - 1) (by omega)
  apply ZMod.nonsquare_of_jacobiSym_eq_neg_one hJ
  refine ⟨(s : ZMod (AB (2 ^ (e - 1))).1), ?_⟩
  have hz : (((YX j).2 : ℤ) : ZMod (AB r).1) = ((-11 : ℤ) : ZMod (AB r).1) := by
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
    have := dvd_neg.mpr hd
    convert this using 1; push_cast; ring
  have : ((s : ℤ) : ZMod (AB r).1) ^ 2 = (((4 * (YX j).2 + 5 : ℕ) : ℤ) : ZMod (AB r).1) := by
    rw [← hs]; push_cast; ring
  push_cast at this hz
  rw [hz] at this
  simp only [r] at this
  push_cast
  rw [← sq, this]
  norm_num

/-- **Classification.** `M(n,4) = M(m,4)` with `n < m` only for `(n, m) = (1, 2)`. -/
theorem k4_classification (n m : ℕ) (hnm : n < m) (h : M n 4 = M m 4) : n = 1 ∧ m = 2 := by
  have hn := M4 n
  have hm := M4 m
  generalize ha : n + 1 = a at hn
  generalize ha' : m + 1 = a' at hm
  have haa : a < a' := by omega
  have hP := P_strictMono haa
  have key : ¬ 3 ∣ a ∧ 3 ∣ a' ∧ P a' = 3 * P a := by
    by_cases h1 : 3 ∣ a <;> by_cases h2 : 3 ∣ a' <;> simp only [h1, h2, if_true, if_false] at hn hm
    · omega
    · omega
    · exact ⟨h1, h2, by omega⟩
    · omega
  obtain ⟨h3a, h3a', hPP⟩ := key
  obtain ⟨X, hXd⟩ : ∃ X, X = a ^ 2 + 3 * a + 1 := ⟨_, rfl⟩
  obtain ⟨Y, hYd⟩ : ∃ Y, Y = a' ^ 2 + 3 * a' + 1 := ⟨_, rfl⟩
  have hX : X ^ 2 = P a + 1 := by rw [hXd, P]; ring
  have hY : Y ^ 2 = P a' + 1 := by rw [hYd, P]; ring
  have hpell : Y ^ 2 + 2 = 3 * X ^ 2 := by omega
  obtain ⟨j, hj⟩ := descent X Y hpell
  have hsX : (2 * a + 3) ^ 2 = 4 * (YX j).2 + 5 := by rw [hj, hXd]; ring
  have htY : (2 * a' + 3) ^ 2 = 4 * (YX j).1 + 5 := by rw [hj, hYd]; ring
  have hj4 := j_mod4 j (2 * a + 3) (2 * a' + 3) hsX (by omega) htY (by omega)
  by_cases hj2 : j = 2
  · subst hj2
    have e : YX 2 = (19, 11) := by decide
    rw [e, Prod.mk.injEq] at hj
    obtain ⟨hY19, hX11⟩ := hj
    have hx : a ^ 2 + 3 * a + 1 = 11 := by rw [← hXd, hX11]
    have hy : a' ^ 2 + 3 * a' + 1 = 19 := by rw [← hYd, hY19]
    have h2 : a = 2 := by
      have : a ≤ 3 := by nlinarith
      interval_cases a <;> first | rfl | (norm_num at hx)
    have h3 : a' = 3 := by
      have : a' ≤ 4 := by nlinarith
      interval_cases a' <;> first | rfl | (norm_num at hy)
    omega
  · exact (not_square j hj4 hj2 (2 * a + 3) hsX).elim

/-- **Erdős #677 for `k = 4`.** -/
theorem erdos677_k4 (n m : ℕ) (h : n + 4 ≤ m) : M n 4 ≠ M m 4 := by
  intro hM
  have := k4_classification n m (by omega) hM
  omega

theorem example_1_2 : M 1 4 = M 2 4 := by decide

end E677k4

#print axioms E677k4.erdos677_k4
#print axioms E677k4.k4_classification
