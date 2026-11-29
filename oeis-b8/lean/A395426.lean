import Mathlib

/-!
# OEIS A395426

`T(n,k)` = number of distinct `n × k` Braille patterns up to translations.  A pattern is a set of
dots in the grid `G = [0,n) × [0,k) ⊆ ℤ²`; two patterns are equivalent if one is a translate of the
other.  Conjecture of the entry:
`T(n,k) = 2^(nk) - 2^(n(k-1)) - 2^((n-1)k) + 2^((n-1)(k-1)) + 1`.

Proof: translate each pattern so that its minimal row and column are 0.  The normalized patterns are
the empty one and those meeting both row 0 and column 0; count them by inclusion–exclusion.
-/

open Finset

namespace A395426

def G (n k : ℕ) : Finset (ℤ × ℤ) := Ico (0 : ℤ) n ×ˢ Ico (0 : ℤ) k

def shift (v : ℤ × ℤ) (S : Finset (ℤ × ℤ)) : Finset (ℤ × ℤ) := S.image (· + v)

/-- Translation equivalence of patterns in the grid. -/
def Rel (n k : ℕ) (S S' : {S : Finset (ℤ × ℤ) // S ⊆ G n k}) : Prop := ∃ v, S'.1 = shift v S.1

/-- **The entry**: the number of patterns up to translation. -/
noncomputable def T (n k : ℕ) : ℕ := Nat.card (Quot (Rel n k))

/-! ## Normal form -/

theorem shift_shift (u v : ℤ × ℤ) (S : Finset (ℤ × ℤ)) : shift u (shift v S) = shift (v + u) S := by
  simp only [shift, image_image]; congr 1; funext x; simp [add_assoc]

theorem shift_zero (S : Finset (ℤ × ℤ)) : shift 0 S = S := by simp [shift]

theorem shift_nonempty {v : ℤ × ℤ} {S : Finset (ℤ × ℤ)} : (shift v S).Nonempty ↔ S.Nonempty := by
  simp only [shift, image_nonempty]

theorem mem_shift {v p : ℤ × ℤ} {S : Finset (ℤ × ℤ)} : p ∈ shift v S ↔ p - v ∈ S := by
  simp only [shift, mem_image]
  constructor
  · rintro ⟨q, hq, rfl⟩; simpa using hq
  · intro h; exact ⟨p - v, h, by simp⟩

open Classical in
noncomputable def lo (S : Finset (ℤ × ℤ)) : ℤ × ℤ :=
  if h : S.Nonempty then ((S.image Prod.fst).min' (h.image _), (S.image Prod.snd).min' (h.image _))
  else 0

theorem lo_spec {S : Finset (ℤ × ℤ)} (h : S.Nonempty) :
    ((∃ p ∈ S, p.1 = (lo S).1) ∧ ∀ p ∈ S, (lo S).1 ≤ p.1) ∧
    ((∃ p ∈ S, p.2 = (lo S).2) ∧ ∀ p ∈ S, (lo S).2 ≤ p.2) := by
  simp only [lo, dif_pos h]
  refine ⟨⟨?_, fun p hp => min'_le _ _ (mem_image_of_mem _ hp)⟩,
    ⟨?_, fun p hp => min'_le _ _ (mem_image_of_mem _ hp)⟩⟩
  · obtain ⟨p, hp, he⟩ := mem_image.1 (min'_mem (S.image Prod.fst) (h.image _)); exact ⟨p, hp, he⟩
  · obtain ⟨p, hp, he⟩ := mem_image.1 (min'_mem (S.image Prod.snd) (h.image _)); exact ⟨p, hp, he⟩

theorem lo_eq {S : Finset (ℤ × ℤ)} (h : S.Nonempty) (m : ℤ × ℤ)
    (h1 : ∃ p ∈ S, p.1 = m.1) (h2 : ∀ p ∈ S, m.1 ≤ p.1)
    (h3 : ∃ p ∈ S, p.2 = m.2) (h4 : ∀ p ∈ S, m.2 ≤ p.2) : lo S = m := by
  obtain ⟨⟨⟨p, hp, hp1⟩, hl1⟩, ⟨q, hq, hq2⟩, hl2⟩ := lo_spec h
  obtain ⟨p', hp', hp'1⟩ := h1
  obtain ⟨q', hq', hq'2⟩ := h3
  have e1 := hl1 p' hp'
  have e2 := h2 p hp
  have e3 := hl2 q' hq'
  have e4 := h4 q hq
  ext <;> omega

theorem lo_shift {S : Finset (ℤ × ℤ)} (h : S.Nonempty) (v : ℤ × ℤ) : lo (shift v S) = lo S + v := by
  obtain ⟨⟨⟨p, hp, hp1⟩, hl1⟩, ⟨q, hq, hq2⟩, hl2⟩ := lo_spec h
  apply lo_eq (shift_nonempty.2 h)
  · exact ⟨p + v, mem_shift.2 (by simpa using hp), by simp [hp1]⟩
  · intro x hx; have := hl1 _ (mem_shift.1 hx); simp at this ⊢; omega
  · exact ⟨q + v, mem_shift.2 (by simpa using hq), by simp [hq2]⟩
  · intro x hx; have := hl2 _ (mem_shift.1 hx); simp at this ⊢; omega

noncomputable def norm (S : Finset (ℤ × ℤ)) : Finset (ℤ × ℤ) := shift (-lo S) S

theorem norm_shift (v : ℤ × ℤ) (S : Finset (ℤ × ℤ)) : norm (shift v S) = norm S := by
  rcases S.eq_empty_or_nonempty with rfl | h
  · simp [norm, shift]
  · rw [norm, norm, lo_shift h, shift_shift]; congr 1; abel

theorem shift_norm (S : Finset (ℤ × ℤ)) : shift (lo S) (norm S) = S := by
  rw [norm, shift_shift, neg_add_cancel, shift_zero]

theorem rel_iff {n k : ℕ} (S S' : {S : Finset (ℤ × ℤ) // S ⊆ G n k}) :
    Rel n k S S' ↔ norm S.1 = norm S'.1 := by
  constructor
  · rintro ⟨v, hv⟩; rw [hv, norm_shift]
  · intro h
    refine ⟨-lo S.1 + lo S'.1, ?_⟩
    rw [← shift_shift, ← norm, h, shift_norm]

/-! ## The normalized patterns -/

open Classical in
noncomputable def N (n k : ℕ) : Finset (Finset (ℤ × ℤ)) :=
  (G n k).powerset.filter (fun S => S = ∅ ∨ ((∃ p ∈ S, p.1 = 0) ∧ (∃ p ∈ S, p.2 = 0)))

theorem mem_G {n k : ℕ} {p : ℤ × ℤ} : p ∈ G n k ↔ 0 ≤ p.1 ∧ p.1 < n ∧ 0 ≤ p.2 ∧ p.2 < k := by
  simp [G, and_assoc]

theorem norm_mem {n k : ℕ} {S : Finset (ℤ × ℤ)} (hS : S ⊆ G n k) : norm S ∈ N n k := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | h
  · simp [N, norm, shift]
  obtain ⟨⟨⟨p, hp, hp1⟩, hl1⟩, ⟨q, hq, hq2⟩, hl2⟩ := lo_spec h
  have hp' := mem_G.1 (hS hp)
  have hq' := mem_G.1 (hS hq)
  simp only [N, mem_filter, mem_powerset]
  refine ⟨fun x hx => ?_, Or.inr ⟨⟨p - lo S, ?_, by simp [hp1]⟩, ⟨q - lo S, ?_, by simp [hq2]⟩⟩⟩
  · rw [norm, mem_shift] at hx
    simp only [sub_neg_eq_add] at hx
    have hx' := mem_G.1 (hS hx)
    have e1 := hl1 _ hx
    have e2 := hl2 _ hx
    simp only [Prod.fst_add, Prod.snd_add] at hx' e1 e2
    rw [mem_G]; omega
  · rw [norm, mem_shift]; simpa using hp
  · rw [norm, mem_shift]; simpa using hq

theorem norm_of_mem {n k : ℕ} {S : Finset (ℤ × ℤ)} (hS : S ∈ N n k) : norm S = S := by
  classical
  simp only [N, mem_filter, mem_powerset] at hS
  obtain ⟨hG, rfl | ⟨⟨p, hp, hp1⟩, ⟨q, hq, hq2⟩⟩⟩ := hS
  · simp [norm, shift]
  · have h : S.Nonempty := ⟨p, hp⟩
    have hlo : lo S = 0 := lo_eq h 0 ⟨p, hp, hp1⟩ (fun x hx => (mem_G.1 (hG hx)).1)
      ⟨q, hq, hq2⟩ (fun x hx => (mem_G.1 (hG hx)).2.2.1)
    rw [norm, hlo, neg_zero, shift_zero]

theorem T_eq_card (n k : ℕ) : T n k = (N n k).card := by
  classical
  let f : Quot (Rel n k) → N n k :=
    Quot.lift (fun S => ⟨norm S.1, norm_mem S.2⟩) (fun a b h => Subtype.ext ((rel_iff a b).1 h))
  have hf : Function.Bijective f := by
    constructor
    · intro x y hxy
      induction x using Quot.ind
      induction y using Quot.ind
      exact Quot.sound ((rel_iff _ _).2 (congrArg Subtype.val hxy))
    · rintro ⟨S, hS⟩
      have hG : S ⊆ G n k := (mem_powerset.1 (mem_filter.1 hS).1)
      exact ⟨Quot.mk _ ⟨S, hG⟩, Subtype.ext (norm_of_mem hS)⟩
  rw [T, Nat.card_congr (Equiv.ofBijective f hf), Nat.card_eq_fintype_card, Fintype.card_coe]

/-! ## Counting -/

theorem filter_forall (n k : ℕ) (q : ℤ × ℤ → Prop) [DecidablePred q] :
    (G n k).powerset.filter (fun S => ∀ p ∈ S, q p) = ((G n k).filter q).powerset := by
  ext S
  simp only [mem_filter, mem_powerset]
  constructor
  · rintro ⟨h1, h2⟩ x hx; exact mem_filter.2 ⟨h1 hx, h2 x hx⟩
  · intro h; exact ⟨fun x hx => (mem_filter.1 (h hx)).1, fun x hx => (mem_filter.1 (h hx)).2⟩

theorem card_Gf1 (n k : ℕ) (hn : 1 ≤ n) : ((G n k).filter (fun p => p.1 ≠ 0)).card = (n - 1) * k := by
  have : (G n k).filter (fun p => p.1 ≠ 0) = Ico (1 : ℤ) n ×ˢ Ico (0 : ℤ) k := by
    ext ⟨a, b⟩; simp [G]; omega
  rw [this, card_product, Int.card_Ico, Int.card_Ico,
    show ((n : ℤ) - 1).toNat = n - 1 by omega, show ((k : ℤ) - 0).toNat = k by omega]

theorem card_Gf2 (n k : ℕ) (hk : 1 ≤ k) : ((G n k).filter (fun p => p.2 ≠ 0)).card = n * (k - 1) := by
  have : (G n k).filter (fun p => p.2 ≠ 0) = Ico (0 : ℤ) n ×ˢ Ico (1 : ℤ) k := by
    ext ⟨a, b⟩; simp [G]; omega
  rw [this, card_product, Int.card_Ico, Int.card_Ico,
    show ((n : ℤ) - 0).toNat = n by omega, show ((k : ℤ) - 1).toNat = k - 1 by omega]

theorem card_Gf12 (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) :
    ((G n k).filter (fun p => p.1 ≠ 0 ∧ p.2 ≠ 0)).card = (n - 1) * (k - 1) := by
  have : (G n k).filter (fun p => p.1 ≠ 0 ∧ p.2 ≠ 0) = Ico (1 : ℤ) n ×ˢ Ico (1 : ℤ) k := by
    ext ⟨a, b⟩; simp [G]; omega
  rw [this, card_product, Int.card_Ico, Int.card_Ico,
    show ((n : ℤ) - 1).toNat = n - 1 by omega, show ((k : ℤ) - 1).toNat = k - 1 by omega]

theorem card_G (n k : ℕ) : (G n k).card = n * k := by
  rw [G, card_product, Int.card_Ico, Int.card_Ico]; simp

/-- Pattern meets row 0. -/
def A (S : Finset (ℤ × ℤ)) : Prop := ∃ p ∈ S, p.1 = 0
/-- Pattern meets column 0. -/
def B (S : Finset (ℤ × ℤ)) : Prop := ∃ p ∈ S, p.2 = 0

open Classical in
theorem card_AB (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) :
    (((G n k).powerset.filter (fun S => A S ∧ B S)).card : ℤ) =
      2 ^ (n * k) - 2 ^ ((n - 1) * k) - 2 ^ (n * (k - 1)) + 2 ^ ((n - 1) * (k - 1)) := by
  have hnA : (G n k).powerset.filter (fun S => ¬ A S) = ((G n k).filter (fun p => p.1 ≠ 0)).powerset := by
    rw [← filter_forall]; apply filter_congr; intro S _; simp only [A, not_exists, not_and, ne_eq]
  have hnB : (G n k).powerset.filter (fun S => ¬ B S) = ((G n k).filter (fun p => p.2 ≠ 0)).powerset := by
    rw [← filter_forall]; apply filter_congr; intro S _; simp only [B, not_exists, not_and, ne_eq]
  have hnAB : (G n k).powerset.filter (fun S => ¬ A S ∧ ¬ B S) =
      ((G n k).filter (fun p => p.1 ≠ 0 ∧ p.2 ≠ 0)).powerset := by
    rw [← filter_forall]; apply filter_congr; intro S _; simp only [A, B, not_exists, not_and, ne_eq]
    constructor
    · rintro ⟨h1, h2⟩ p hp; exact ⟨h1 p hp, h2 p hp⟩
    · intro h; exact ⟨fun p hp => (h p hp).1, fun p hp => (h p hp).2⟩
  have h1 := card_filter_add_card_filter_not (s := (G n k).powerset) (fun S => A S ∧ B S)
  have h2 : (G n k).powerset.filter (fun S => ¬ (A S ∧ B S)) =
      (G n k).powerset.filter (fun S => ¬ A S) ∪ (G n k).powerset.filter (fun S => ¬ B S) := by
    rw [← filter_or]; apply filter_congr; intro S _; tauto
  have h3 : (G n k).powerset.filter (fun S => ¬ A S) ∩ (G n k).powerset.filter (fun S => ¬ B S) =
      (G n k).powerset.filter (fun S => ¬ A S ∧ ¬ B S) := by rw [← filter_and]
  have h4 := card_union_add_card_inter ((G n k).powerset.filter (fun S => ¬ A S))
    ((G n k).powerset.filter (fun S => ¬ B S))
  rw [← h2, h3, hnA, hnB, hnAB, card_powerset, card_powerset, card_powerset, card_Gf1 n k hn,
    card_Gf2 n k hk, card_Gf12 n k hn hk] at h4
  rw [card_powerset, card_G] at h1
  have e1 : ((((G n k).powerset.filter (fun S => A S ∧ B S)).card : ℕ) : ℤ) +
      (((G n k).powerset.filter (fun S => ¬ (A S ∧ B S))).card : ℤ) = 2 ^ (n * k) := by
    exact_mod_cast h1
  have e2 : (((G n k).powerset.filter (fun S => ¬ (A S ∧ B S))).card : ℤ) + 2 ^ ((n - 1) * (k - 1)) =
      2 ^ ((n - 1) * k) + 2 ^ (n * (k - 1)) := by exact_mod_cast h4
  linarith

/-- **Conjecture of A395426.** -/
theorem T_formula (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) :
    (T n k : ℤ) = 2 ^ (n * k) - 2 ^ (n * (k - 1)) - 2 ^ ((n - 1) * k) + 2 ^ ((n - 1) * (k - 1)) + 1 := by
  classical
  have hN : N n k = insert ∅ ((G n k).powerset.filter (fun S => A S ∧ B S)) := by
    ext S; rw [N, mem_filter, mem_insert, mem_filter]; simp only [A, B]
    constructor
    · rintro ⟨h1, rfl | h2⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨h1, h2⟩
    · rintro (rfl | ⟨h1, h2⟩)
      · exact ⟨empty_mem_powerset _, Or.inl rfl⟩
      · exact ⟨h1, Or.inr h2⟩
  have hnot : ∅ ∉ (G n k).powerset.filter (fun S => A S ∧ B S) := by
    rw [mem_filter]; rintro ⟨_, ⟨p, hp, _⟩, _⟩; simp at hp
  rw [T_eq_card, hN, card_insert_of_notMem hnot]
  push_cast
  rw [card_AB n k hn hk]; ring

end A395426

#print axioms A395426.T_formula
