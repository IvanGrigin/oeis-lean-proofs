import Mathlib

/-!
# OEIS A381737

Orders `k` of (physicists') Hermite polynomials `H_k` whose maximal coefficient in absolute value
appears twice.  Conjecture 1 of the entry: `a(n) = 2n(n+2) + (n+1)(-1)^(n+1)`.

`H_0 = 1`, `H_1 = 2x`, `H_{n+2} = 2x H_{n+1} - 2(n+1) H_n` (so `H_8 = 256x^8 - … - 13440x^2 + 1680`).

Proof: `|[x^j] H_{j+2m}| = A(j,m) = (j+2m)! 2^j / (j! m!)`; along a parity class the ratio of
consecutive magnitudes is `j(j-1)/(4(m+1))`, strictly decreasing, so the maximum is attained twice
iff some ratio equals `1`, i.e. iff `(j+1)(j+2) = 2(k-j)` with `k ≡ j (mod 2)`; this forces
`j ≡ 2, 3 (mod 4)` and `k = j + (j+1)(j+2)/2`.
-/

open Finset Polynomial

open scoped Nat

namespace A381737

/-- Physicists' Hermite polynomials. -/
noncomputable def H : ℕ → ℤ[X]
  | 0 => 1
  | 1 => C 2 * X
  | n + 2 => C 2 * X * H (n + 1) - C (2 * ((n : ℤ) + 1)) * H n

/-- Magnitudes `A(j,m) = (j+2m)! 2^j / (j! m!)`. -/
def A (j m : ℕ) : ℕ := (j + 2 * m).choose j * (2 * m).descFactorial m * 2 ^ j

theorem A_rat (j m : ℕ) : (A j m : ℚ) = (j + 2 * m)! * 2 ^ j / (j ! * m !) := by
  have h1 := Nat.choose_mul_factorial_mul_factorial (show j ≤ j + 2 * m by omega)
  have h2 := Nat.factorial_mul_descFactorial (show m ≤ 2 * m by omega)
  rw [show j + 2 * m - j = 2 * m by omega] at h1
  rw [show 2 * m - m = m by omega] at h2
  have hj : (j ! : ℚ) ≠ 0 := by positivity
  have hm : (m ! : ℚ) ≠ 0 := by positivity
  have h1' : ((j + 2 * m).choose j : ℚ) * j ! * (2 * m)! = (j + 2 * m)! := by exact_mod_cast h1
  have h2' : (m ! : ℚ) * (2 * m).descFactorial m = (2 * m)! := by exact_mod_cast h2
  rw [A]; push_cast
  field_simp
  rw [← h1', ← h2']; ring

theorem A_pos (j m : ℕ) : 0 < A j m := by
  have := A_rat j m
  have : (0 : ℚ) < A j m := by rw [this]; positivity
  exact_mod_cast this

theorem A_zero_right (j : ℕ) : A (j + 1) 0 = 2 * A j 0 := by simp [A, pow_succ]; ring

theorem A_zero_left (M : ℕ) : A 0 (M + 1) = 2 * (2 * M + 1) * A 0 M := by
  have h := A_rat 0 (M + 1)
  have h' := A_rat 0 M
  have : (A 0 (M + 1) : ℚ) = 2 * (2 * M + 1) * A 0 M := by
    rw [h, h', show 0 + 2 * (M + 1) = (2 * M + 1) + 1 by ring, Nat.factorial_succ, Nat.factorial_succ (2 * M),
      Nat.factorial_succ M]
    push_cast; field_simp; ring
  exact_mod_cast this

theorem A_succ (j M : ℕ) : A (j + 1) (M + 1) = 2 * A j (M + 1) + 2 * (j + 2 * M + 2) * A (j + 1) M := by
  have : (A (j + 1) (M + 1) : ℚ) = 2 * A j (M + 1) + 2 * (j + 2 * M + 2) * A (j + 1) M := by
    rw [A_rat, A_rat, A_rat]
    rw [show j + 1 + 2 * (M + 1) = (j + 2 * M + 2) + 1 by ring, show j + 2 * (M + 1) = j + 2 * M + 2 by ring,
      show j + 1 + 2 * M = j + 2 * M + 1 by ring, Nat.factorial_succ (j + 2 * M + 2),
      show j + 2 * M + 2 = (j + 2 * M + 1) + 1 by ring, Nat.factorial_succ (j + 2 * M + 1),
      Nat.factorial_succ j, Nat.factorial_succ M]
    push_cast; field_simp; ring
  exact_mod_cast this

theorem coeff_H_zero (n : ℕ) : (H (n + 2)).coeff 0 = -(2 * ((n : ℤ) + 1)) * (H n).coeff 0 := by
  rw [H, coeff_sub, mul_assoc, coeff_C_mul, coeff_X_mul_zero, coeff_C_mul]; ring

theorem coeff_H_succ (n j : ℕ) :
    (H (n + 2)).coeff (j + 1) = 2 * (H (n + 1)).coeff j - 2 * ((n : ℤ) + 1) * (H n).coeff (j + 1) := by
  rw [H, coeff_sub, mul_assoc, coeff_C_mul, coeff_X_mul, coeff_C_mul]

theorem coeff_H_gt : ∀ n j, n < j → (H n).coeff j = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro j hj
    match n, ih, hj with
    | 0, _, hj => simp [H, coeff_one]; omega
    | 1, _, hj => simp [H, coeff_C_mul, coeff_X]; omega
    | n + 2, ih, hj =>
      obtain ⟨j', rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (show j ≠ 0 by omega)
      rw [coeff_H_succ, ih (n + 1) (by omega) j' (by omega), ih n (by omega) (j' + 1) (by omega)]; ring

theorem coeff_H_odd : ∀ m j, (H (j + 2 * m + 1)).coeff j = 0 := by
  intro m
  induction m with
  | zero =>
    intro j
    induction j with
    | zero => simp [H, coeff_C_mul, coeff_X]
    | succ j ih =>
      rw [show j + 1 + 2 * 0 + 1 = j + 2 by ring, coeff_H_succ, coeff_H_gt j (j + 1) (by omega)]
      rw [show j + 2 * 0 + 1 = j + 1 by ring] at ih
      rw [ih]; ring
  | succ m ihm =>
    intro j
    induction j with
    | zero =>
      rw [show 0 + 2 * (m + 1) + 1 = (2 * m + 1) + 2 by ring, coeff_H_zero]
      have := ihm 0; rw [show 0 + 2 * m + 1 = 2 * m + 1 by ring] at this
      rw [this]; ring
    | succ j ih =>
      rw [show j + 1 + 2 * (m + 1) + 1 = (j + 2 * m + 2) + 2 by ring, coeff_H_succ]
      have h1 : (H (j + 2 * m + 2 + 1)).coeff j = 0 := by
        have := ih; rwa [show j + 2 * (m + 1) + 1 = j + 2 * m + 2 + 1 by ring] at this
      have h2 : (H (j + 2 * m + 2)).coeff (j + 1) = 0 := by
        have := ihm (j + 1); rwa [show j + 1 + 2 * m + 1 = j + 2 * m + 2 by ring] at this
      rw [h1, h2]; ring

theorem coeff_H_main : ∀ m j, (H (j + 2 * m)).coeff j = (-1) ^ m * (A j m : ℤ) := by
  intro m
  induction m with
  | zero =>
    intro j
    induction j with
    | zero => simp [H, A]
    | succ j ih =>
      rcases j with _ | j
      · simp [H, A, coeff_C_mul, coeff_X]
      · rw [show j + 1 + 1 + 2 * 0 = j + 2 by ring, coeff_H_succ, coeff_H_gt j (j + 1 + 1) (by omega)]
        rw [show j + 1 + 2 * 0 = j + 1 by ring] at ih
        rw [ih]; simp [A, pow_succ]; ring
  | succ m ihm =>
    intro j
    induction j with
    | zero =>
      rw [show 0 + 2 * (m + 1) = 2 * m + 2 by ring, coeff_H_zero]
      have := ihm 0; rw [show 0 + 2 * m = 2 * m by ring] at this
      rw [this, A_zero_left]; push_cast; ring
    | succ j ih =>
      rw [show j + 1 + 2 * (m + 1) = (j + 2 * m + 1) + 2 by ring, coeff_H_succ]
      have h1 : (H (j + 2 * m + 1 + 1)).coeff j = (-1) ^ (m + 1) * (A j (m + 1) : ℤ) := by
        have := ih; rwa [show j + 2 * (m + 1) = j + 2 * m + 1 + 1 by ring] at this
      have h2 : (H (j + 2 * m + 1)).coeff (j + 1) = (-1) ^ m * (A (j + 1) m : ℤ) := by
        have := ihm (j + 1); rwa [show j + 1 + 2 * m = j + 2 * m + 1 by ring] at this
      rw [h1, h2, A_succ]; push_cast; ring

/-! ## A unimodality lemma -/

section Uni
variable (u d e : ℕ → ℕ) (L : ℕ)

theorem inc_chain (h : ∀ m, m < L → u m < u (m + 1)) : ∀ a b, a < b → b ≤ L → u a < u b := by
  intro a b hab hb
  induction b with
  | zero => omega
  | succ b ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.1 hab with h' | rfl
    · exact (ih h' (by omega)).trans (h b (by omega))
    · exact h a (by omega)

theorem dec_chain (lo : ℕ) (h : ∀ m, lo ≤ m → m < L → u (m + 1) < u m) :
    ∀ a b, lo ≤ a → a < b → b ≤ L → u b < u a := by
  intro a b ha hab hb
  induction b with
  | zero => omega
  | succ b ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.1 hab with h' | rfl
    · exact (h b (by omega) (by omega)).trans (ih h' (by omega))
    · exact h a ha (by omega)

theorem uni (hpos : ∀ m ≤ L, 0 < u m) (hd : ∀ m, 0 < d m)
    (hrat : ∀ m < L, u (m + 1) * d m = u m * e m)
    (hmono : ∀ m, m + 1 < L → (e (m + 1) : ℤ) - d (m + 1) < e m - d m) :
    ((range (L + 1)).filter (fun m => u m = (range (L + 1)).sup u)).card = 2 ↔ ∃ m < L, e m = d m := by
  -- sign facts
  have up : ∀ m < L, d m < e m → u m < u (m + 1) := by
    intro m hm h
    have := hrat m hm; have := hpos m (by omega)
    by_contra hc; push_neg at hc
    have : u (m + 1) * d m < u m * e m := by
      calc u (m + 1) * d m ≤ u m * d m := Nat.mul_le_mul_right _ hc
        _ < u m * e m := Nat.mul_lt_mul_of_pos_left h (by omega)
    omega
  have down : ∀ m < L, e m < d m → u (m + 1) < u m := by
    intro m hm h
    have h1 := hrat m hm; have := hpos m (by omega); have := hpos (m + 1) (by omega)
    by_contra hc; push_neg at hc
    have : u m * e m < u (m + 1) * d m := by
      calc u m * e m < u m * d m := Nat.mul_lt_mul_of_pos_left h (by omega)
        _ ≤ u (m + 1) * d m := Nat.mul_le_mul_right _ hc
    omega
  have anti : ∀ a b, a < b → b < L → (e b : ℤ) - d b < e a - d a := by
    intro a b hab hb
    induction b with
    | zero => omega
    | succ b ih =>
      rcases Nat.lt_succ_iff_lt_or_eq.1 hab with h' | rfl
      · exact (hmono b (by omega)).trans (ih h' (by omega))
      · exact hmono a (by omega)
  set Mu := (range (L + 1)).sup u with hMu
  have le_Mu : ∀ m ≤ L, u m ≤ Mu := fun m hm => le_sup (f := u) (by simp; omega)
  constructor
  · intro hcard
    by_contra hno
    push_neg at hno
    apply absurd hcard
    have : ((range (L + 1)).filter (fun m => u m = Mu)).card ≤ 1 := by
      apply card_le_one.2
      have key : ∀ m1 m2, m1 < m2 → m2 < L + 1 → u m1 = Mu → u m2 = Mu → False := by
        intro m1 m2 hlt hm2 h1 h2
        rcases lt_trichotomy (e m1) (d m1) with hl | he | hg
        · have hneg : ∀ m, m1 ≤ m → m < L → u (m + 1) < u m := by
            intro m hm1 hmL
            apply down m hmL
            rcases hm1.lt_or_eq with hlt' | rfl
            · have := anti m1 m hlt' hmL; omega
            · exact hl
          have := dec_chain u L m1 hneg m1 m2 le_rfl hlt (by omega)
          omega
        · exact hno m1 (by omega) he
        · have := up m1 (by omega) hg
          have := le_Mu (m1 + 1) (by omega)
          omega
      intro m1 h1 m2 h2
      simp only [mem_filter, mem_range] at h1 h2
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · exact key m1 m2 hlt h2.1 h1.2 h2.2
      · exact key m2 m1 hlt h1.1 h2.2 h1.2
    omega
  · rintro ⟨m0, hm0, he0⟩
    have heq : u (m0 + 1) = u m0 := by
      have := hrat m0 hm0; rw [he0] at this
      exact Nat.eq_of_mul_eq_mul_right (hd m0) this
    have hinc : ∀ m, m < m0 → u m < u (m + 1) := by
      intro m hm; apply up m (by omega)
      have := anti m m0 hm hm0; omega
    have hdec : ∀ m, m0 + 1 ≤ m → m < L → u (m + 1) < u m := by
      intro m hm hmL; apply down m hmL
      have := anti m0 m (by omega) hmL; omega
    have hlt1 : ∀ m < m0, u m < u m0 := fun m hm => inc_chain u m0 hinc m m0 hm le_rfl
    have hlt2 : ∀ m, m0 + 1 < m → m ≤ L → u m < u (m0 + 1) :=
      fun m hm hmL => dec_chain u L (m0 + 1) hdec (m0 + 1) m le_rfl hm hmL
    have hMu' : Mu = u m0 := by
      apply le_antisymm
      · apply Finset.sup_le
        intro m hm; simp only [mem_range] at hm
        rcases lt_trichotomy m m0 with h | rfl | h
        · exact (hlt1 m h).le
        · exact le_rfl
        · rcases (show m = m0 + 1 ∨ m0 + 1 < m by omega) with rfl | h'
          · omega
          · have := hlt2 m h' (by omega); omega
      · exact le_Mu m0 (by omega)
    have : (range (L + 1)).filter (fun m => u m = Mu) = {m0, m0 + 1} := by
      ext m
      simp only [mem_filter, mem_range, mem_insert, mem_singleton, hMu']
      constructor
      · rintro ⟨hm, hum⟩
        rcases lt_trichotomy m m0 with h | rfl | h
        · have := hlt1 m h; omega
        · exact Or.inl rfl
        · rcases (show m = m0 + 1 ∨ m0 + 1 < m by omega) with rfl | h'
          · exact Or.inr rfl
          · have := hlt2 m h' (by omega); omega
      · rintro (rfl | rfl)
        · exact ⟨by omega, rfl⟩
        · exact ⟨by omega, heq⟩
    rw [this, card_insert_of_notMem (by simp), card_singleton]

end Uni

/-! ## The entry -/

theorem A_ratio (j m : ℕ) : A j (m + 1) * (4 * (m + 1)) = A (j + 2) m * ((j + 2) * (j + 1)) := by
  have : (A j (m + 1) : ℚ) * (4 * (m + 1)) = A (j + 2) m * ((j + 2) * (j + 1)) := by
    rw [A_rat, A_rat, show j + 2 * (m + 1) = j + 2 + 2 * m by ring,
      show j + 2 = (j + 1) + 1 by ring, Nat.factorial_succ (j + 1), Nat.factorial_succ j, Nat.factorial_succ m]
    push_cast; field_simp; ring
  exact_mod_cast this

/-- `|[x^j] H_k|`. -/
noncomputable def w (k j : ℕ) : ℕ := ((H k).coeff j).natAbs

/-- `k` is a term: the maximal `|coefficient|` of `H_k` is attained exactly twice. -/
def IsTerm (k : ℕ) : Prop :=
  ((range (k + 1)).filter (fun j => w k j = (range (k + 1)).sup (w k))).card = 2

/-- The entry (offset 1). -/
noncomputable def a (n : ℕ) : ℕ := Nat.nth IsTerm (n - 1)

theorem w_main {k m : ℕ} (hm : 2 * m ≤ k) : w k (k - 2 * m) = A (k - 2 * m) m := by
  have := coeff_H_main m (k - 2 * m)
  rw [show k - 2 * m + 2 * m = k by omega] at this
  rw [w, this, Int.natAbs_mul, Int.natAbs_pow]
  simp

theorem w_zero {k j : ℕ} (h : ¬ (j ≤ k ∧ (k - j) % 2 = 0)) : w k j = 0 := by
  rw [w, Int.natAbs_eq_zero]
  by_cases hj : j ≤ k
  · have hodd : (k - j) % 2 = 1 := by omega
    have := coeff_H_odd ((k - j) / 2) j
    rwa [show j + 2 * ((k - j) / 2) + 1 = k by omega] at this
  · exact coeff_H_gt k j (by omega)

theorem isTerm_iff (k : ℕ) : IsTerm k ↔ ∃ m < k / 2, (k - 2 * m) * (k - 2 * m - 1) = 4 * (m + 1) := by
  set L := k / 2
  set u : ℕ → ℕ := fun m => A (k - 2 * m) m with hu
  have hpos : ∀ m ≤ L, 0 < u m := fun m _ => A_pos _ _
  have hMx : (range (k + 1)).sup (w k) = (range (L + 1)).sup u := by
    apply le_antisymm
    · apply Finset.sup_le
      intro j hj
      by_cases h : j ≤ k ∧ (k - j) % 2 = 0
      · have hj' : j = k - 2 * ((k - j) / 2) := by omega
        rw [hj', w_main (by omega)]
        exact le_sup (f := u) (by simp; omega)
      · rw [w_zero h]; exact Nat.zero_le _
    · apply Finset.sup_le
      intro m hm; simp only [mem_range] at hm
      rw [hu]; simp only
      rw [← w_main (by omega)]
      exact le_sup (f := w k) (by simp)
  have hMpos : 0 < (range (L + 1)).sup u :=
    lt_of_lt_of_le (hpos 0 (by omega)) (le_sup (f := u) (by simp))
  have hfil : (range (k + 1)).filter (fun j => w k j = (range (k + 1)).sup (w k)) =
      ((range (L + 1)).filter (fun m => u m = (range (L + 1)).sup u)).image (fun m => k - 2 * m) := by
    ext j
    simp only [mem_filter, mem_range, mem_image, hMx]
    constructor
    · rintro ⟨hj, hw⟩
      by_cases h : j ≤ k ∧ (k - j) % 2 = 0
      · obtain ⟨m, hm, hjm⟩ : ∃ m, 2 * m ≤ k ∧ j = k - 2 * m := ⟨(k - j) / 2, by omega, by omega⟩
        subst hjm
        refine ⟨m, ⟨by omega, ?_⟩, rfl⟩
        rw [← hw, w_main hm]
      · rw [w_zero h] at hw; omega
    · rintro ⟨m, ⟨hm, hum⟩, rfl⟩
      refine ⟨by omega, ?_⟩
      rw [w_main (by omega)]; exact hum
  have hinj : Set.InjOn (fun m => k - 2 * m) ((range (L + 1)).filter (fun m => u m = (range (L + 1)).sup u)) := by
    intro x hx y hy hxy
    simp only [coe_filter, mem_range, Set.mem_setOf_eq] at hx hy
    simp only at hxy; omega
  rw [IsTerm, hfil, card_image_of_injOn hinj]
  apply uni u (fun m => 4 * (m + 1)) (fun m => (k - 2 * m) * (k - 2 * m - 1)) L hpos (fun m => by omega)
  · intro m hm
    show A (k - 2 * (m + 1)) (m + 1) * (4 * (m + 1)) = A (k - 2 * m) m * ((k - 2 * m) * (k - 2 * m - 1))
    have := A_ratio (k - 2 * m - 2) m
    rw [show k - 2 * m - 2 + 2 = k - 2 * m by omega, show k - 2 * m - 2 + 1 = k - 2 * m - 1 by omega] at this
    rw [show k - 2 * (m + 1) = k - 2 * m - 2 by omega, this]
  · intro m hm
    obtain ⟨t, ht⟩ : ∃ t, k = 2 * m + 4 + t := ⟨k - 2 * m - 4, by omega⟩
    show (((k - 2 * (m + 1)) * (k - 2 * (m + 1) - 1) : ℕ) : ℤ) - ((4 * (m + 1 + 1) : ℕ) : ℤ) <
      (((k - 2 * m) * (k - 2 * m - 1) : ℕ) : ℤ) - ((4 * (m + 1) : ℕ) : ℤ)
    rw [show k - 2 * (m + 1) = t + 2 by omega, show t + 2 - 1 = t + 1 by omega,
      show k - 2 * m = t + 4 by omega, show t + 4 - 1 = t + 3 by omega]
    push_cast; nlinarith

/-- Enumeration of the terms. -/
def g (i : ℕ) : ℕ := if i % 2 = 0 then 8 * (i / 2) ^ 2 + 18 * (i / 2) + 8 else 8 * (i / 2) ^ 2 + 22 * (i / 2) + 13

theorem isTerm_iff_g (k : ℕ) : IsTerm k ↔ ∃ i, g i = k := by
  rw [isTerm_iff]
  constructor
  · rintro ⟨m, hm, he⟩
    -- j = k - 2m - 2 satisfies (j+1)(j+2) = 4(m+1) = 2(k - j)
    obtain ⟨j, hj⟩ : ∃ j, k = j + 2 * m + 2 := ⟨k - 2 * m - 2, by omega⟩
    rw [show k - 2 * m = j + 2 by omega, show j + 2 - 1 = j + 1 by omega] at he
    have h4 : (j + 1) * (j + 2) % 4 = 0 := by rw [mul_comm]; omega
    have hj4 : j % 4 = 2 ∨ j % 4 = 3 := by
      have : (j + 1) * (j + 2) % 4 = ((j % 4 + 1) * (j % 4 + 2)) % 4 := by
        simp [Nat.mul_mod, Nat.add_mod]
      have hlt : j % 4 < 4 := Nat.mod_lt _ (by norm_num)
      interval_cases h : j % 4 <;> simp_all
    obtain ⟨t, rt⟩ : ∃ t, j = 4 * t + j % 4 := ⟨j / 4, by omega⟩
    rcases hj4 with h | h
    · refine ⟨2 * t, ?_⟩
      simp only [g, show 2 * t % 2 = 0 by omega, if_true, show 2 * t / 2 = t by omega]
      rw [h] at rt; subst rt
      nlinarith
    · refine ⟨2 * t + 1, ?_⟩
      simp only [g, show (2 * t + 1) % 2 = 1 by omega, show (2 * t + 1) / 2 = t by omega]
      simp only [one_ne_zero, if_false]
      rw [h] at rt; subst rt
      nlinarith
  · rintro ⟨i, rfl⟩
    obtain ⟨t, rfl | rfl⟩ : ∃ t, i = 2 * t ∨ i = 2 * t + 1 := ⟨i / 2, by omega⟩
    · simp only [g, show 2 * t % 2 = 0 by omega, if_true, show 2 * t / 2 = t by omega]
      refine ⟨4 * t ^ 2 + 7 * t + 2, ?_, ?_⟩
      · rw [show 8 * t ^ 2 + 18 * t + 8 = 2 * (4 * t ^ 2 + 9 * t + 4) by ring,
          Nat.mul_div_cancel_left _ (by norm_num)]; nlinarith
      · rw [show 8 * t ^ 2 + 18 * t + 8 - 2 * (4 * t ^ 2 + 7 * t + 2) = 4 * t + 4 by
          rw [Nat.sub_eq_iff_eq_add (by nlinarith)]; ring]
        rw [show 4 * t + 4 - 1 = 4 * t + 3 by omega]; ring
    · simp only [g, show (2 * t + 1) % 2 = 1 by omega, show (2 * t + 1) / 2 = t by omega, one_ne_zero, if_false]
      refine ⟨4 * t ^ 2 + 9 * t + 4, ?_, ?_⟩
      · rw [show 8 * t ^ 2 + 22 * t + 13 = 2 * (4 * t ^ 2 + 11 * t + 6) + 1 by ring]
        rw [show (2 * (4 * t ^ 2 + 11 * t + 6) + 1) / 2 = 4 * t ^ 2 + 11 * t + 6 by omega]; nlinarith
      · rw [show 8 * t ^ 2 + 22 * t + 13 - 2 * (4 * t ^ 2 + 9 * t + 4) = 4 * t + 5 by
          rw [Nat.sub_eq_iff_eq_add (by nlinarith)]; ring]
        rw [show 4 * t + 5 - 1 = 4 * t + 4 by omega]; ring

theorem g_strictMono : StrictMono g := by
  apply strictMono_nat_of_lt_succ
  intro i
  obtain ⟨t, rfl | rfl⟩ : ∃ t, i = 2 * t ∨ i = 2 * t + 1 := ⟨i / 2, by omega⟩
  · simp only [g, show 2 * t % 2 = 0 by omega, show (2 * t + 1) % 2 = 1 by omega, if_true,
      show 2 * t / 2 = t by omega, show (2 * t + 1) / 2 = t by omega, one_ne_zero, if_false]
    nlinarith
  · simp only [g, show (2 * t + 1) % 2 = 1 by omega, show (2 * t + 1 + 1) % 2 = 0 by omega, if_true,
      show (2 * t + 1) / 2 = t by omega, show (2 * t + 1 + 1) / 2 = t + 1 by omega, one_ne_zero, if_false]
    nlinarith

theorem nth_eq (i : ℕ) : Nat.nth IsTerm i = g i := by
  have hinf : (Set.ofPred IsTerm).Infinite :=
    Set.infinite_of_injective_forall_mem g_strictMono.injective (fun i => (isTerm_iff_g _).2 ⟨i, rfl⟩)
  have := Nat.nth_comp_of_strictMono (p := IsTerm) (n := i) g_strictMono
    (fun k hk => by obtain ⟨j, rfl⟩ := (isTerm_iff_g k).1 hk; exact ⟨j, rfl⟩)
    (fun hf => absurd hf hinf)
  rw [← this, Nat.nth_of_forall (fun n' _ => (isTerm_iff_g _).2 ⟨n', rfl⟩)]

/-- **Conjecture 1 of A381737**: `a(n) = 2n(n+2) + (n+1)(-1)^(n+1)` for `n ≥ 1`. -/
theorem conj (n : ℕ) (hn : 1 ≤ n) : (a n : ℤ) = 2 * n * (n + 2) + (n + 1) * (-1) ^ (n + 1) := by
  rw [a, nth_eq]
  obtain ⟨t, rfl | rfl⟩ : ∃ t, n = 2 * t + 1 ∨ n = 2 * t + 2 := ⟨(n - 1) / 2, by omega⟩
  · simp only [g, show 2 * t + 1 - 1 = 2 * t by omega, show 2 * t % 2 = 0 by omega, if_true,
      show 2 * t / 2 = t by omega]
    rw [show 2 * t + 1 + 1 = 2 * (t + 1) by ring, pow_mul]
    push_cast; ring
  · simp only [g, show 2 * t + 2 - 1 = 2 * t + 1 by omega, show (2 * t + 1) % 2 = 1 by omega,
      show (2 * t + 1) / 2 = t by omega, one_ne_zero, if_false]
    rw [show 2 * t + 2 + 1 = 2 * (t + 1) + 1 by ring, pow_succ (-1 : ℤ) (2 * (t + 1)), pow_mul]
    push_cast; ring

example : (List.range 6).map g = [8, 13, 34, 43, 76, 89] := by decide

end A381737

#print axioms A381737.conj
