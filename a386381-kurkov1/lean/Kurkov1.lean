import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! The convolution in §1 of PROOF.md, with arbitrary integer weights. -/
namespace Kurkov

def coeff (n j : ℕ) : ℤ := (j.factorial : ℤ) * (n.choose j : ℤ)^2

def Convolution (E b : ℕ → ℤ) : Prop :=
  ∀ n, b (n+1) = ∑ j ∈ Finset.range (n+1), coeff n j * E j * b (n-j)

/-- The falling factorial is polynomial even across the boundary j > n. -/
private theorem coeff_period (d n j : ℕ) :
    coeff (d+n) j ≡ coeff n j [ZMOD (d : ℤ)] := by
  have h : ((d+n).descFactorial j : ZMod d) = (n.descFactorial j : ZMod d) := by
    simp [← descPochhammer_eval_eq_descFactorial (ZMod d)]
  simp only [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul] at h
  apply (ZMod.intCast_eq_intCast_iff _ _ _).mp
  simp only [coeff, Int.cast_mul, Int.cast_natCast, Int.cast_pow]
  -- Multiply the difference of the two falling factorials by the sum
  -- of the binomial coefficients. No cancellation in ZMod is required.
  linear_combination (↑((d+n).choose j) + ↑(n.choose j) : ZMod d) * h

theorem block (E b : ℕ → ℤ) (h0 : b 0 = 1) (rec : Convolution E b)
    (d : ℕ) (_hd : 1 ≤ d) (n : ℕ) : b (d+n) ≡ b d * b n [ZMOD (d : ℤ)] := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp [h0]
    | succ n =>
      rw [← Nat.add_assoc, rec (d+n), rec n, Finset.mul_sum]
      let term := fun j => b d * (coeff n j * E j * b (n-j))
      have extend : (∑ j ∈ Finset.range (n+1), term j) =
          ∑ j ∈ Finset.range (d+n+1), term j := by
        apply Finset.sum_subset (Finset.range_mono (by omega))
        intro j _ hj
        have lt : n < j := by simpa using hj
        simp [term, coeff, Nat.choose_eq_zero_of_lt lt]
      change _ ≡ ∑ j ∈ Finset.range (n+1), term j [ZMOD (d : ℤ)]
      rw [extend]
      apply Int.ModEq.sum
      intro j _
      have hc := (coeff_period d n j).mul_right (E j)
      by_cases hj : j ≤ n
      · have hs := ih (n-j) (by omega)
        rw [show d+n-j = d+(n-j) by omega]
        simpa [term, mul_left_comm, mul_comm, mul_assoc] using hc.mul hs
      · have hz := hc.mul_right (b (d+n-j))
        simpa [term, coeff, Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hj)] using hz

theorem dvd_shift (E b : ℕ → ℤ) (h0 : b 0 = 1) (rec : Convolution E b)
    (d : ℕ) (hd : 1 ≤ d) (k m : ℕ) (hk : (d : ℤ) ∣ b k) :
    (d : ℤ) ∣ b (k+m*d) := by
  induction m with
  | zero => simpa using hk
  | succ m ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc, Nat.add_comm (k+m*d)]
    apply Int.modEq_zero_iff_dvd.mp
    apply (block E b h0 rec d hd (k+m*d)).trans
    exact Int.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right ih _)

end Kurkov

#print axioms Kurkov.block
#print axioms Kurkov.dvd_shift
