import Mathlib

/-!
# OEIS A390871

Numbers `k ≥ 1` such that `k^2 - r^2 = 2^m - 1` for some `0 ≤ m ≤ k` and `0 ≤ r < k`.
Empirical observation of the entry: for `k ≥ 4`, `k ≡ 0 (mod 4)`.

The entry already contains the proof (R. Israel, Dec 01 2025): for `m ≥ 3`, `2^m - 1 ≡ 7 (mod 8)`,
and `k^2 - r^2 ≡ 7 (mod 8)` forces `k ≡ 0 (mod 4)`.  Here we only formalize it (also handling
`m ≤ 2`, which needs `k ≤ 2`).
-/

namespace A390871

def IsTerm (k : ℕ) : Prop := 1 ≤ k ∧ ∃ m ≤ k, ∃ r < k, k ^ 2 - r ^ 2 = 2 ^ m - 1

theorem four_dvd {k : ℕ} (hk : IsTerm k) (h4 : 4 ≤ k) : 4 ∣ k := by
  obtain ⟨_, m, -, r, hr, he⟩ := hk
  have hrk : r ^ 2 < k ^ 2 := Nat.pow_lt_pow_left hr (by norm_num)
  have h1 : k ^ 2 + 1 = r ^ 2 + 2 ^ m := by
    have := Nat.one_le_two_pow (n := m); omega
  -- m ≥ 3, since k^2 - r^2 ≥ k + r ≥ 4
  have hm : 3 ≤ m := by
    by_contra hm
    have hle : 2 ^ m ≤ 4 := by
      calc 2 ^ m ≤ 2 ^ 2 := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ = 4 := by norm_num
    nlinarith
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hm
  have h8 : (k ^ 2 + 1) % 8 = r ^ 2 % 8 := by
    rw [h1, pow_add]; norm_num [Nat.add_mul_mod_self_left, Nat.mul_mod_right]
  have hk8 : k ^ 2 % 8 = (k % 8) ^ 2 % 8 := Nat.pow_mod k 2 8
  have hr8 : r ^ 2 % 8 = (r % 8) ^ 2 % 8 := Nat.pow_mod r 2 8
  have hk' : k % 8 < 8 := Nat.mod_lt _ (by norm_num)
  have hr' : r % 8 < 8 := Nat.mod_lt _ (by norm_num)
  rw [Nat.add_mod, hk8, hr8] at h8
  have : k % 8 = 0 ∨ k % 8 = 4 := by
    interval_cases (k % 8) <;> interval_cases (r % 8) <;> simp_all
  omega

end A390871

#print axioms A390871.four_dvd
