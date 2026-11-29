import Mathlib

/-!
# OEIS A381005, A381006, A381007

Pythagorean triangles `a = 2^(4n) + 2^(2n+1)`, `b = 2^(4n) - 2^(4n-2) - 2^(2n) - 1`,
`c = 2^(4n) + 2^(4n-2) + 2^(2n) + 1` (`n ≥ 1`): A381005 = `b` (short legs), A381006 = `a` (long legs),
A381007 = `c` (hypotenuses).  Conjecture of the entries: these triangles are primitive.

The entries already contain the proof (Chai Wah Wu): Euclid's formula with `x = 2^(2n)`,
`y = 2^(2n-1) + 1`, coprime and of opposite parity.  Here we only formalize it.
-/

namespace A381005

/-- Long leg (A381006), short leg (A381005), hypotenuse (A381007), as integers. -/
def la (n : ℕ) : ℤ := 2 ^ (4 * n) + 2 ^ (2 * n + 1)
def sb (n : ℕ) : ℤ := 2 ^ (4 * n) - 2 ^ (4 * n - 2) - 2 ^ (2 * n) - 1
def hc (n : ℕ) : ℤ := 2 ^ (4 * n) + 2 ^ (4 * n - 2) + 2 ^ (2 * n) + 1

theorem euclid (m : ℕ) :
    la (m + 1) = 2 * (2 ^ (2 * m + 2)) * (2 ^ (2 * m + 1) + 1) ∧
    sb (m + 1) = (2 ^ (2 * m + 2)) ^ 2 - (2 ^ (2 * m + 1) + 1) ^ 2 ∧
    hc (m + 1) = (2 ^ (2 * m + 2)) ^ 2 + (2 ^ (2 * m + 1) + 1) ^ 2 := by
  simp only [la, sb, hc, show 4 * (m + 1) - 2 = 4 * m + 2 by omega, show 4 * (m + 1) = 4 * m + 4 by ring,
    show 4 * m + 4 - 2 = 4 * m + 2 by omega,
    show 2 * (m + 1) + 1 = 2 * m + 3 by ring, show 2 * (m + 1) = 2 * m + 2 by ring]
  refine ⟨?_, ?_, ?_⟩ <;> ring

/-- **Conjecture of A381005–A381007**: the triangles are Pythagorean and primitive (`n ≥ 1`). -/
theorem primitive (m : ℕ) :
    sb (m + 1) ^ 2 + la (m + 1) ^ 2 = hc (m + 1) ^ 2 ∧ Int.gcd (sb (m + 1)) (la (m + 1)) = 1 := by
  obtain ⟨h1, h2, h3⟩ := euclid m
  set x : ℤ := 2 ^ (2 * m + 2) with hx
  set y : ℤ := 2 ^ (2 * m + 1) + 1 with hy
  refine ⟨by rw [h1, h2, h3]; ring, ?_⟩
  have hy2 : IsCoprime y 2 := by
    rw [hy, show (2 : ℤ) ^ (2 * m + 1) + 1 = 1 + 2 ^ (2 * m) * 2 by ring]
    exact isCoprime_one_left.add_mul_right_left _
  have hyx : IsCoprime y x := by rw [hx]; exact hy2.pow_right
  have hxy : IsCoprime x y := hyx.symm
  have c2 : IsCoprime (x ^ 2 - y ^ 2) 2 := by
    rw [show x ^ 2 - y ^ 2 = -(y ^ 2) + (2 ^ (4 * m + 3)) * 2 by rw [hx]; ring]
    exact (hy2.pow_left.neg_left).add_mul_right_left _
  have cx : IsCoprime (x ^ 2 - y ^ 2) x := by
    rw [show x ^ 2 - y ^ 2 = -(y ^ 2) + x * x by ring]
    exact (hyx.pow_left.neg_left).add_mul_right_left x
  have cy : IsCoprime (x ^ 2 - y ^ 2) y := by
    rw [show x ^ 2 - y ^ 2 = x ^ 2 + (-y) * y by ring]
    exact (hxy.pow_left).add_mul_right_left (-y)
  rw [h2, h1, ← Int.isCoprime_iff_gcd_eq_one]
  exact (c2.mul_right cx).mul_right cy

end A381005

#print axioms A381005.primitive
