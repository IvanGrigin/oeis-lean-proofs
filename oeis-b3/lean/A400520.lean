import Mathlib

/-!
# OEIS A400520: a(n) > 0

For every `n ≥ 1` there is `k ≥ 1` such that `n * k` is both a square and a triangular number.
-/

namespace A400520

/-- The pairs `(t_j, s_j)` with `t_j ^ 2 - 8 * s_j ^ 2 = 1`. -/
def p : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | j + 1 => (3 * (p j).1 + 8 * (p j).2, (p j).1 + 3 * (p j).2)

theorem pell (j : ℕ) : (p j).1 ^ 2 - 8 * (p j).2 ^ 2 = 1 := by
  induction j with
  | zero => simp [p]
  | succ j ih => simp only [p]; linear_combination ih

theorem pos (j : ℕ) : 1 ≤ (p j).1 ∧ (j : ℤ) ≤ (p j).2 := by
  induction j with
  | zero => simp [p]
  | succ j ih =>
    obtain ⟨h1, h2⟩ := ih
    have h0 : (0 : ℤ) ≤ (j : ℤ) := Int.natCast_nonneg j
    simp only [p]
    push_cast
    constructor <;> linarith

/-- One step of the recurrence, as a permutation of pairs modulo `n`. -/
def F (n : ℕ) : Equiv.Perm (ZMod n × ZMod n) where
  toFun x := (3 * x.1 + 8 * x.2, x.1 + 3 * x.2)
  invFun x := (3 * x.1 - 8 * x.2, -x.1 + 3 * x.2)
  left_inv := fun ⟨a, b⟩ => by
    simp only [Prod.mk.injEq]
    constructor <;> ring
  right_inv := fun ⟨a, b⟩ => by
    simp only [Prod.mk.injEq]
    constructor <;> ring

theorem F_apply (n : ℕ) (x : ZMod n × ZMod n) :
    F n x = (3 * x.1 + 8 * x.2, x.1 + 3 * x.2) := rfl

theorem cast_p (n j : ℕ) :
    (((p j).1 : ZMod n), ((p j).2 : ZMod n)) = (F n)^[j] (1, 0) := by
  induction j with
  | zero => simp [p]
  | succ j ih =>
    rw [Function.iterate_succ_apply', ← ih, F_apply]
    simp only [p]
    push_cast
    rfl

/-- **A400520.** For every `n ≥ 1` some positive multiple `n * k` is a square and a
triangular number (`2 * (n * k) = y * (y + 1)`). -/
theorem main (n : ℕ) (hn : 0 < n) :
    ∃ k y : ℕ, 0 < k ∧ IsSquare (n * k) ∧ 2 * (n * k) = y * (y + 1) := by
  have : NeZero n := ⟨hn.ne'⟩
  have hr0 : 0 < orderOf (F n) := orderOf_pos (F n)
  have hpow : (F n)^[orderOf (F n)] (1, 0) = (1, 0) := by
    rw [Equiv.Perm.iterate_eq_pow, pow_orderOf_eq_one]
    rfl
  have h := cast_p n (orderOf (F n))
  rw [hpow] at h
  have hs : (((p (orderOf (F n))).2 : ℤ) : ZMod n) = 0 := (Prod.ext_iff.mp h).2
  have hdvd : (n : ℤ) ∣ (p (orderOf (F n))).2 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hs
  obtain ⟨h1, h2⟩ := pos (orderOf (F n))
  have hpell := pell (orderOf (F n))
  generalize (p (orderOf (F n))).1 = t at h1 hpell
  generalize (p (orderOf (F n))).2 = s at hdvd h2 hpell
  have hr1 : (1 : ℤ) ≤ (orderOf (F n) : ℤ) := by exact_mod_cast hr0
  have hs1 : 1 ≤ s := le_trans hr1 h2
  obtain ⟨q, rfl⟩ := hdvd
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  have hq0 : 0 < q := by
    by_contra hq
    rw [not_lt] at hq
    have := mul_nonpos_of_nonneg_of_nonpos hn'.le hq
    linarith
  -- `t` is odd
  obtain ⟨m, hm | hm⟩ := Int.even_or_odd' t
  · exfalso
    have h2A : 2 * (2 * m ^ 2 - 4 * ((n : ℤ) * q) ^ 2) = 1 := by
      rw [hm] at hpell
      linear_combination hpell
    omega
  · have hm0 : 0 ≤ m := by omega
    have hmm : m * (m + 1) = 2 * ((n : ℤ) * q) ^ 2 := by
      rw [hm] at hpell
      have h4 : 4 * (m * (m + 1)) = 4 * (2 * ((n : ℤ) * q) ^ 2) := by
        linear_combination hpell
      linarith
    lift q to ℕ using hq0.le
    lift m to ℕ using hm0
    refine ⟨n * q ^ 2, m, ?_, ⟨n * q, by ring⟩, ?_⟩
    · have : 0 < q := by exact_mod_cast hq0
      positivity
    · have : ((2 * (n * (n * q ^ 2)) : ℕ) : ℤ) = ((m * (m + 1) : ℕ) : ℤ) := by
        push_cast
        linear_combination -hmm
      exact_mod_cast this

end A400520

#print axioms A400520.main
