import Mathlib

/-!
# OEIS A400216, A400217, A400218 (Boerdijk–Coxeter helix, P. Kagey 2026)

The helix starts with the regular tetrahedron
v₀ = (−1,−1,−1), v₁ = (−1,1,1), v₂ = (1,−1,1), v₃ = (1,1,−1)
(this order is the one matching the data), and each further vertex is the reflection of
the vertex four steps back through the plane of the last three:
v_{n+4} = refl(v_n; v_{n+1}, v_{n+2}, v_{n+3})   (consecutive tetrahedra share a face).
The entries list the coordinates scaled by 1 for n ≤ 3 and by 3^(n−3) otherwise.

Proved here: the three conjectured generating functions
* x: (54x⁶ − 84x⁵ − 66x⁴ + 23x³ + 9x² + x − 1)/((3x − 1)²(9x² + 4x + 1)),
* y: (−54x⁶ + 84x⁵ − 90x⁴ + 15x³ + 3x² + 3x − 1)/((3x − 1)²(9x² + 4x + 1)),
* z: (18x⁵ + 26x⁴ − 24x³ − 5x² + 1)/(27x³ + 3x² − x − 1),
stated as `denominator * Σ a(n) xⁿ = numerator` in ℚ⟦x⟧.

Method: the helix is the orbit of the rotation-plus-translation
S(p) = A p + (2/3,2/3,2/3), A ∈ SO(3), because reflections commute with isometries.
-/

namespace A400216

abbrev V3 := ℚ × ℚ × ℚ

def sub (p q : V3) : V3 := (p.1 - q.1, p.2.1 - q.2.1, p.2.2 - q.2.2)
def dot (p q : V3) : ℚ := p.1 * q.1 + p.2.1 * q.2.1 + p.2.2 * q.2.2
def cross (p q : V3) : V3 :=
  (p.2.1 * q.2.2 - p.2.2 * q.2.1, p.2.2 * q.1 - p.1 * q.2.2, p.1 * q.2.1 - p.2.1 * q.1)

/-- Normal vector of the plane through `a, b, c`. -/
def nrm (a b c : V3) : V3 := cross (sub b a) (sub c a)

/-- Reflection of `p` through the plane through `a, b, c`. -/
def refl (p a b c : V3) : V3 :=
  let n := nrm a b c
  let t := 2 * dot (sub p a) n / dot n n
  (p.1 - t * n.1, p.2.1 - t * n.2.1, p.2.2 - t * n.2.2)

/-- The vertices of the helix. -/
def v : ℕ → V3
  | 0 => (-1, -1, -1)
  | 1 => (-1, 1, 1)
  | 2 => (1, -1, 1)
  | 3 => (1, 1, -1)
  | n + 4 => refl (v n) (v (n + 1)) (v (n + 2)) (v (n + 3))

/-- The scale factor of the entries. -/
def sc (n : ℕ) : ℚ := if n ≤ 3 then 1 else 3 ^ (n - 3)

/-- A400216, A400217, A400218. -/
def ax (n : ℕ) : ℚ := (v n).1 * sc n
def ay (n : ℕ) : ℚ := (v n).2.1 * sc n
def az (n : ℕ) : ℚ := (v n).2.2 * sc n

/-! ### The screw motion -/

/-- Linear part `A`. -/
def L (p : V3) : V3 :=
  (2/3 * p.1 + 2/3 * p.2.1 + 1/3 * p.2.2,
   2/3 * p.1 - 1/3 * p.2.1 - 2/3 * p.2.2,
   -1/3 * p.1 + 2/3 * p.2.1 - 2/3 * p.2.2)

def S (p : V3) : V3 := ((L p).1 + 2/3, (L p).2.1 + 2/3, (L p).2.2 + 2/3)

lemma S_sub (p a : V3) : sub (S p) (S a) = L (sub p a) := by
  simp only [sub, S, L, Prod.mk.injEq]; refine ⟨?_, ?_, ?_⟩ <;> ring

lemma cross_L (p q : V3) : cross (L p) (L q) = L (cross p q) := by
  simp only [cross, L, Prod.mk.injEq]; refine ⟨?_, ?_, ?_⟩ <;> ring

lemma dot_L (p q : V3) : dot (L p) (L q) = dot p q := by
  simp only [dot, L]; ring

/-- Reflections commute with the screw motion. -/
lemma S_refl (p a b c : V3) : S (refl p a b c) = refl (S p) (S a) (S b) (S c) := by
  have hn : nrm (S a) (S b) (S c) = L (nrm a b c) := by
    simp only [nrm, S_sub, cross_L]
  have hd : dot (sub (S p) (S a)) (L (nrm a b c)) = dot (sub p a) (nrm a b c) := by
    rw [S_sub, dot_L]
  simp only [refl]
  rw [hn, hd, dot_L]
  set n := nrm a b c
  set t := 2 * dot (sub p a) n / dot n n
  simp only [S, L, Prod.mk.injEq]; refine ⟨?_, ?_, ?_⟩ <;> ring

lemma v_succ_all (n : ℕ) :
    v (n + 1) = S (v n) ∧ v (n + 2) = S (v (n + 1)) ∧ v (n + 3) = S (v (n + 2)) ∧
      v (n + 4) = S (v (n + 3)) := by
  induction n with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp only [v, S, L, refl, nrm, cross, sub, dot, Prod.mk.injEq] <;> norm_num
  | succ n ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    refine ⟨h2, h3, h4, ?_⟩
    show refl (v (n + 1)) (v (n + 2)) (v (n + 3)) (v (n + 4)) = S (v (n + 4))
    have e : S (v (n + 4)) = refl (S (v n)) (S (v (n + 1))) (S (v (n + 2))) (S (v (n + 3))) :=
      S_refl (v n) (v (n + 1)) (v (n + 2)) (v (n + 3))
    rw [e, ← h1, ← h2, ← h3, ← h4]

lemma v_succ (n : ℕ) : v (n + 1) = S (v n) := (v_succ_all n).1

/-- The characteristic relation `S⁴ = (2/3)(S³ + S² + S) − 1` (char. polynomial (t−1)²(t²+4t/3+1)). -/
lemma v_rec (n : ℕ) :
    v (n + 4) = ((2/3) * ((v (n+3)).1 + (v (n+2)).1 + (v (n+1)).1) - (v n).1,
                 (2/3) * ((v (n+3)).2.1 + (v (n+2)).2.1 + (v (n+1)).2.1) - (v n).2.1,
                 (2/3) * ((v (n+3)).2.2 + (v (n+2)).2.2 + (v (n+1)).2.2) - (v n).2.2) := by
  rw [v_succ (n + 3), v_succ (n + 2), v_succ (n + 1), v_succ n]
  simp only [S, L, Prod.mk.injEq]; refine ⟨?_, ?_, ?_⟩ <;> ring

/-- The `z`-coordinate obeys a shorter relation, `S³ = −(1/3)S² + (1/3)S + 1` on `z`. -/
lemma vz_rec (n : ℕ) :
    (v (n + 3)).2.2 = -(1/3) * (v (n + 2)).2.2 + (1/3) * (v (n + 1)).2.2 + (v n).2.2 := by
  rw [v_succ (n + 2), v_succ (n + 1), v_succ n]
  simp only [S, L]; ring

/-! ### Values and scaled recurrences -/

lemma v4 : v 4 = (5/3, 5/3, 5/3) := by
  rw [v_succ 3]; simp only [v, S, L, Prod.mk.injEq]; norm_num
lemma v5 : v 5 = (31/9, 1/9, 1/9) := by
  rw [v_succ 4, v4]; simp only [S, L, Prod.mk.injEq]; norm_num
lemma v6 : v 6 = (83/27, 77/27, -13/27) := by
  rw [v_succ 5, v5]; simp only [S, L, Prod.mk.injEq]; norm_num

lemma sc_big (m : ℕ) : sc (m + 3) = 3 ^ m := by
  unfold sc
  rcases Nat.eq_zero_or_pos m with rfl | h
  · simp
  · simp only [show ¬ (m + 3 ≤ 3) by omega, ↓reduceIte, show m + 3 - 3 = m by omega]

lemma ax_rec (m : ℕ) :
    ax (m + 7) = 2 * ax (m + 6) + 6 * ax (m + 5) + 18 * ax (m + 4) - 81 * ax (m + 3) := by
  have h := congrArg Prod.fst (v_rec (m + 3))
  simp only [ax]
  rw [show m + 7 = (m + 4) + 3 by ring, show m + 6 = (m + 3) + 3 by ring,
    show m + 5 = (m + 2) + 3 by ring, show m + 4 = (m + 1) + 3 by ring,
    sc_big, sc_big, sc_big, sc_big, sc_big]
  rw [show m + 4 + 3 = m + 3 + 4 by ring, show m + 3 + 3 = m + 3 + 3 by ring] at *
  rw [show (m + 1) + 3 = m + 3 + 1 by ring, show (m + 2) + 3 = m + 3 + 2 by ring,
    show (m + 4) + 3 = m + 3 + 4 by ring]
  rw [h]
  ring

lemma ay_rec (m : ℕ) :
    ay (m + 7) = 2 * ay (m + 6) + 6 * ay (m + 5) + 18 * ay (m + 4) - 81 * ay (m + 3) := by
  have h := congrArg (fun p : V3 => p.2.1) (v_rec (m + 3))
  simp only at h
  simp only [ay]
  rw [show m + 7 = (m + 4) + 3 by ring, show m + 6 = (m + 3) + 3 by ring,
    show m + 5 = (m + 2) + 3 by ring, show m + 4 = (m + 1) + 3 by ring,
    sc_big, sc_big, sc_big, sc_big, sc_big]
  rw [show (m + 1) + 3 = m + 3 + 1 by ring, show (m + 2) + 3 = m + 3 + 2 by ring,
    show (m + 4) + 3 = m + 3 + 4 by ring]
  rw [h]
  ring

lemma az_rec (m : ℕ) :
    az (m + 6) = - az (m + 5) + 3 * az (m + 4) + 27 * az (m + 3) := by
  have h := vz_rec (m + 3)
  simp only [az]
  rw [show m + 6 = (m + 3) + 3 by ring, show m + 5 = (m + 2) + 3 by ring,
    show m + 4 = (m + 1) + 3 by ring, sc_big, sc_big, sc_big, sc_big]
  rw [show (m + 1) + 3 = m + 3 + 1 by ring, show (m + 2) + 3 = m + 3 + 2 by ring]
  rw [h]
  ring

/-! ### Generating functions -/

section gf
open PowerSeries

lemma ax_small : ax 0 = -1 ∧ ax 1 = -1 ∧ ax 2 = 1 ∧ ax 3 = 1 ∧ ax 4 = 5 ∧ ax 5 = 31 ∧
    ax 6 = 83 := by
  refine ⟨by simp [ax, sc, v], by simp [ax, sc, v], by simp [ax, sc, v], by simp [ax, sc, v],
    ?_, ?_, ?_⟩
  · rw [ax, v4]; norm_num [sc]
  · rw [ax, v5]; norm_num [sc]
  · rw [ax, v6]; norm_num [sc]

lemma ay_small : ay 0 = -1 ∧ ay 1 = 1 ∧ ay 2 = -1 ∧ ay 3 = 1 ∧ ay 4 = 5 ∧ ay 5 = 1 ∧
    ay 6 = 77 := by
  refine ⟨by simp [ay, sc, v], by simp [ay, sc, v], by simp [ay, sc, v], by simp [ay, sc, v],
    ?_, ?_, ?_⟩
  · rw [ay, v4]; norm_num [sc]
  · rw [ay, v5]; norm_num [sc]
  · rw [ay, v6]; norm_num [sc]

lemma az_small : az 0 = -1 ∧ az 1 = 1 ∧ az 2 = 1 ∧ az 3 = -1 ∧ az 4 = 5 ∧ az 5 = 1 := by
  refine ⟨by simp [az, sc, v], by simp [az, sc, v], by simp [az, sc, v], by simp [az, sc, v],
    ?_, ?_⟩
  · rw [az, v4]; norm_num [sc]
  · rw [az, v5]; norm_num [sc]

/-- **A400216**: g.f. (54x⁶ − 84x⁵ − 66x⁴ + 23x³ + 9x² + x − 1)/((3x − 1)²(9x² + 4x + 1)). -/
theorem oeis_A400216_gf :
    ((3 * X - 1) ^ 2 * (9 * X ^ 2 + 4 * X + 1) : ℚ⟦X⟧) * PowerSeries.mk ax =
      54 * X ^ 6 - 84 * X ^ 5 - 66 * X ^ 4 + 23 * X ^ 3 + 9 * X ^ 2 + X - 1 := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := ax_small
  set A : ℚ⟦X⟧ := PowerSeries.mk ax with hA
  have e1 : ((3 * X - 1) ^ 2 * (9 * X ^ 2 + 4 * X + 1) : ℚ⟦X⟧) * A =
      A - (2 : ℚ) • (X ^ 1 * A) - (6 : ℚ) • (X ^ 2 * A) - (18 : ℚ) • (X ^ 3 * A) +
        (81 : ℚ) • (X ^ 4 * A) := by
    simp only [PowerSeries.smul_eq_C_mul, map_ofNat]; ring
  have e2 : (54 * X ^ 6 - 84 * X ^ 5 - 66 * X ^ 4 + 23 * X ^ 3 + 9 * X ^ 2 + X - 1 : ℚ⟦X⟧) =
      (54 : ℚ) • X ^ 6 - (84 : ℚ) • X ^ 5 - (66 : ℚ) • X ^ 4 + (23 : ℚ) • X ^ 3 +
        (9 : ℚ) • X ^ 2 + X ^ 1 - X ^ 0 := by
    simp only [PowerSeries.smul_eq_C_mul, map_ofNat]; ring
  rw [e1, e2]
  ext n
  simp only [hA, map_sub, map_add, PowerSeries.coeff_smul, PowerSeries.coeff_X_pow_mul',
    PowerSeries.coeff_mk, PowerSeries.coeff_X_pow, smul_eq_mul]
  match n with
  | 0 => simp [h0]
  | 1 => simp [h0, h1]; norm_num
  | 2 => simp [h0, h1, h2]; norm_num
  | 3 => simp [h0, h1, h2, h3]; norm_num
  | 4 => simp [h0, h1, h2, h3, h4]; norm_num
  | 5 => simp [h1, h2, h3, h4, h5]; norm_num
  | 6 => simp [h2, h3, h4, h5, h6]; norm_num
  | m + 7 =>
    have hr := ax_rec m
    simp [show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega,
      show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega]
    linear_combination hr

/-- **A400217**: g.f. (−54x⁶ + 84x⁵ − 90x⁴ + 15x³ + 3x² + 3x − 1)/((3x − 1)²(9x² + 4x + 1)). -/
theorem oeis_A400217_gf :
    ((3 * X - 1) ^ 2 * (9 * X ^ 2 + 4 * X + 1) : ℚ⟦X⟧) * PowerSeries.mk ay =
      -54 * X ^ 6 + 84 * X ^ 5 - 90 * X ^ 4 + 15 * X ^ 3 + 3 * X ^ 2 + 3 * X - 1 := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := ay_small
  set A : ℚ⟦X⟧ := PowerSeries.mk ay with hA
  have e1 : ((3 * X - 1) ^ 2 * (9 * X ^ 2 + 4 * X + 1) : ℚ⟦X⟧) * A =
      A - (2 : ℚ) • (X ^ 1 * A) - (6 : ℚ) • (X ^ 2 * A) - (18 : ℚ) • (X ^ 3 * A) +
        (81 : ℚ) • (X ^ 4 * A) := by
    simp only [PowerSeries.smul_eq_C_mul, map_ofNat]; ring
  have e2 : (-54 * X ^ 6 + 84 * X ^ 5 - 90 * X ^ 4 + 15 * X ^ 3 + 3 * X ^ 2 + 3 * X - 1 : ℚ⟦X⟧) =
      (84 : ℚ) • X ^ 5 - (54 : ℚ) • X ^ 6 - (90 : ℚ) • X ^ 4 + (15 : ℚ) • X ^ 3 +
        (3 : ℚ) • X ^ 2 + (3 : ℚ) • X ^ 1 - X ^ 0 := by
    simp only [PowerSeries.smul_eq_C_mul, map_ofNat]; ring
  rw [e1, e2]
  ext n
  simp only [hA, map_sub, map_add, PowerSeries.coeff_smul, PowerSeries.coeff_X_pow_mul',
    PowerSeries.coeff_mk, PowerSeries.coeff_X_pow, smul_eq_mul]
  match n with
  | 0 => simp [h0]
  | 1 => simp [h0, h1]; norm_num
  | 2 => simp [h0, h1, h2]; norm_num
  | 3 => simp [h0, h1, h2, h3]; norm_num
  | 4 => simp [h0, h1, h2, h3, h4]; norm_num
  | 5 => simp [h1, h2, h3, h4, h5]; norm_num
  | 6 => simp [h2, h3, h4, h5, h6]; norm_num
  | m + 7 =>
    have hr := ay_rec m
    simp [show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega,
      show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega]
    linear_combination hr

/-- **A400218**: g.f. (18x⁵ + 26x⁴ − 24x³ − 5x² + 1)/(27x³ + 3x² − x − 1). -/
theorem oeis_A400218_gf :
    ((27 * X ^ 3 + 3 * X ^ 2 - X - 1) : ℚ⟦X⟧) * PowerSeries.mk az =
      18 * X ^ 5 + 26 * X ^ 4 - 24 * X ^ 3 - 5 * X ^ 2 + 1 := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := az_small
  set A : ℚ⟦X⟧ := PowerSeries.mk az with hA
  have e1 : ((27 * X ^ 3 + 3 * X ^ 2 - X - 1) : ℚ⟦X⟧) * A =
      (27 : ℚ) • (X ^ 3 * A) + (3 : ℚ) • (X ^ 2 * A) - X ^ 1 * A - A := by
    simp only [PowerSeries.smul_eq_C_mul, map_ofNat]; ring
  have e2 : (18 * X ^ 5 + 26 * X ^ 4 - 24 * X ^ 3 - 5 * X ^ 2 + 1 : ℚ⟦X⟧) =
      (18 : ℚ) • X ^ 5 + (26 : ℚ) • X ^ 4 - (24 : ℚ) • X ^ 3 - (5 : ℚ) • X ^ 2 + X ^ 0 := by
    simp only [PowerSeries.smul_eq_C_mul, map_ofNat]; ring
  rw [e1, e2]
  ext n
  simp only [hA, map_sub, map_add, PowerSeries.coeff_smul, PowerSeries.coeff_X_pow_mul',
    PowerSeries.coeff_mk, PowerSeries.coeff_X_pow, smul_eq_mul]
  match n with
  | 0 => simp [h0]
  | 1 => simp [h0, h1]
  | 2 => simp [h0, h1, h2]; norm_num
  | 3 => simp [h0, h1, h2, h3]; norm_num
  | 4 => simp [h1, h2, h3, h4]; norm_num
  | 5 => simp [h2, h3, h4, h5]; norm_num
  | m + 6 =>
    have hr := az_rec m
    simp [show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega,
      show m + 6 - 3 = m + 3 by omega]
    linear_combination -hr

/-- Sanity check: the first terms of A400216 (−1, −1, 1, 1, 5, 31, 83). -/
example : (ax 4, ax 5, ax 6) = (5, 31, 83) := by
  obtain ⟨-, -, -, -, h4, h5, h6⟩ := ax_small; rw [h4, h5, h6]

end gf

end A400216

#print axioms A400216.oeis_A400216_gf
#print axioms A400216.oeis_A400217_gf
#print axioms A400216.oeis_A400218_gf
