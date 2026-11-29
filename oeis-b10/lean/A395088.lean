import Mathlib

/-!
# OEIS A395088

Fixed point of the morphism `0 → 011, 1 → 0`: `a = 0,1,1,0,0,0,1,1,0,1,1,0,…`.
Conjecture of the entry: let `c(n)` be the length of the `n`-th run of 0's; then `c(1) = 1` and
`c(n) = 3 - 2 a(n-2)` for `n > 1`.

Formalization: `W 0 = [0]`, `W (m+1) = (W m).flatMap φ`; each `W m` is a prefix of `W (m+1)` and
`a n` is the `n`-th letter of `W n`.  Runs of 0's are described literally: `s` starts a run iff
`a s = 0` and (`s = 0` or `a (s-1) = 1`); the `n`-th run starts at the `n`-th such `s`, and its
length is the least `L` with `a (s + L) ≠ 0`.

Proof: every letter `a t` of the fixed point produces one block `φ(a t)` starting at
`P t = t + 2·#{u < t : a u = 0}`; the zeros of `a` are exactly the `P t`, the runs start at `P 0`
and at `P (P j + 1)`, and the `(j+2)`-nd run has length `P (j+1) - P j = 3 - 2 a j`.
-/

open Finset

namespace A395088

def φ (x : ℕ) : List ℕ := if x = 0 then [0, 1, 1] else [0]

def W : ℕ → List ℕ
  | 0 => [0]
  | m + 1 => (W m).flatMap φ

theorem flatMap_prefix {l₁ l₂ : List ℕ} (h : l₁ <+: l₂) : l₁.flatMap φ <+: l₂.flatMap φ := by
  obtain ⟨t, rfl⟩ := h
  rw [List.flatMap_append]; exact List.prefix_append _ _

theorem W_prefix_succ (m : ℕ) : W m <+: W (m + 1) := by
  induction m with
  | zero => exact ⟨[1, 1], rfl⟩
  | succ m ih => exact flatMap_prefix ih

theorem W_prefix {m m' : ℕ} (h : m ≤ m') : W m <+: W m' := by
  induction h with
  | refl => exact List.prefix_refl _
  | step _ ih => exact ih.trans (W_prefix_succ _)

theorem W_head (m : ℕ) : ∃ t, W m = 0 :: t := by
  induction m with
  | zero => exact ⟨[], rfl⟩
  | succ m ih =>
    obtain ⟨t, ht⟩ := ih
    exact ⟨1 :: 1 :: t.flatMap φ, by simp [W, ht, φ]⟩

theorem W_le_one (m : ℕ) : ∀ x ∈ W m, x ≤ 1 := by
  induction m with
  | zero => simp [W]
  | succ m ih =>
    intro x hx
    simp only [W, List.mem_flatMap] at hx
    obtain ⟨y, _, hy⟩ := hx
    unfold φ at hy; split_ifs at hy <;> simp at hy <;> omega

theorem len_flatMap (l : List ℕ) : (l.flatMap φ).length = l.length + 2 * l.count 0 := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.flatMap_cons, List.length_append, ih, List.count_cons]
    by_cases h : x = 0 <;> simp [φ, h] <;> ring

theorem len_W (m : ℕ) : m + 1 ≤ (W m).length := by
  induction m with
  | zero => simp [W]
  | succ m ih =>
    rw [W, len_flatMap]
    obtain ⟨t, ht⟩ := W_head m
    have : 1 ≤ (W m).count 0 := by rw [ht]; simp
    omega

/-- The first letters agree with the entry's data. -/
example : (W 6).take 12 = [0, 1, 1, 0, 0, 0, 1, 1, 0, 1, 1, 0] := by decide

/-- The fixed point. -/
def a (n : ℕ) : ℕ := (W n).getD n 0

theorem W_get {m i : ℕ} (h : i < (W m).length) : (W m)[i] = a i := by
  have hi : i < (W i).length := lt_of_lt_of_le (Nat.lt_succ_self i) (len_W i)
  rw [a, List.getD_eq_getElem _ _ hi]
  rcases le_total m i with hmi | hmi
  · exact ((W_prefix hmi).getElem h).symm ▸ rfl
  · exact (W_prefix hmi).getElem hi ▸ rfl

theorem a_le_one (n : ℕ) : a n ≤ 1 := by
  have hi : n < (W n).length := lt_of_lt_of_le (Nat.lt_succ_self n) (len_W n)
  rw [a, List.getD_eq_getElem _ _ hi]
  exact W_le_one n _ (List.getElem_mem hi)

/-- Start of the block produced by the letter `a t`. -/
def P (t : ℕ) : ℕ := t + 2 * ((range t).filter (fun u => a u = 0)).card

theorem P_succ (t : ℕ) : P (t + 1) = P t + (if a t = 0 then 3 else 1) := by
  simp only [P, range_add_one, filter_insert]
  split_ifs with h
  · rw [card_insert_of_notMem (by simp)]; ring
  · ring

theorem P_strictMono : StrictMono P := strictMono_nat_of_lt_succ (fun t => by rw [P_succ]; split_ifs <;> omega)

theorem le_P (t : ℕ) : t ≤ P t := by simp [P]

theorem len_take_flatMap {m t : ℕ} (ht : t ≤ (W m).length) :
    ((W m).take t |>.flatMap φ).length = P t := by
  induction t with
  | zero => simp [P]
  | succ t ih =>
    have ht' : t < (W m).length := by omega
    rw [List.take_succ_eq_append_getElem ht', List.flatMap_append, List.length_append, ih (by omega),
      P_succ, W_get ht']
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    unfold φ; split_ifs <;> simp

/-- The block structure of the fixed point. -/
theorem block (t j : ℕ) (hj : j < (φ (a t)).length) : a (P t + j) = (φ (a t))[j] := by
  set m := P t + t + 3 with hm
  have ht : t < (W m).length := lt_of_lt_of_le (by omega) (len_W m)
  have hsplit : W m = (W m).take t ++ [(W m)[t]] ++ (W m).drop (t + 1) := by
    simp [List.take_append_drop]
  have hW : W (m + 1) = ((W m).take t).flatMap φ ++ φ (a t) ++ ((W m).drop (t + 1)).flatMap φ := by
    conv_lhs => rw [W, hsplit]
    rw [List.flatMap_append, List.flatMap_append, W_get ht]
    simp
  have hlen : P t + j < (W (m + 1)).length := by
    have := len_W (m + 1)
    have : (φ (a t)).length ≤ 3 := by unfold φ; split_ifs <;> simp
    omega
  rw [← W_get hlen]
  simp only [hW]
  rw [List.getElem_append_left (by simp [len_take_flatMap ht.le]; omega),
    List.getElem_append_right (by simp [len_take_flatMap ht.le])]
  simp [len_take_flatMap ht.le]

theorem a_P (t : ℕ) : a (P t) = 0 := by
  have := block t 0 (by unfold φ; split_ifs <;> simp)
  rw [add_zero] at this; rw [this]; unfold φ; split_ifs <;> simp

theorem a_P1 {t : ℕ} (h : a t = 0) : a (P t + 1) = 1 ∧ a (P t + 2) = 1 := by
  have h1 := block t 1 (by simp [φ, h])
  have h2 := block t 2 (by simp [φ, h])
  simp only [φ, h, if_true] at h1 h2
  exact ⟨h1, h2⟩

theorem P_zero : P 0 = 0 := by simp [P]

theorem between (p : ℕ) : ∃ t, P t ≤ p ∧ p < P (t + 1) := by
  classical
  have h : ∃ t, p < P (t + 1) := ⟨p, lt_of_lt_of_le (Nat.lt_succ_self p) (le_P _)⟩
  refine ⟨Nat.find h, ?_, Nat.find_spec h⟩
  rcases Nat.eq_zero_or_pos (Nat.find h) with h0 | h0
  · rw [h0, P_zero]; omega
  · have := Nat.find_min h (show Nat.find h - 1 < Nat.find h by omega)
    rw [show Nat.find h - 1 + 1 = Nat.find h by omega] at this
    omega

theorem eq_one_of_ne {n : ℕ} (h : a n ≠ 0) : a n = 1 := by have := a_le_one n; omega

theorem zero_iff (p : ℕ) : a p = 0 ↔ ∃ t, P t = p := by
  constructor
  · intro hp
    obtain ⟨t, h1, h2⟩ := between p
    rcases h1.lt_or_eq with hlt | heq
    · exfalso
      rw [P_succ] at h2
      split_ifs at h2 with hat
      · obtain ⟨e1, e2⟩ := a_P1 hat
        rcases (show p = P t + 1 ∨ p = P t + 2 by omega) with rfl | rfl <;> omega
      · omega
    · exact ⟨t, heq⟩
  · rintro ⟨t, rfl⟩; exact a_P t

/-- `s` starts a run of 0's. -/
def R (s : ℕ) : Prop := a s = 0 ∧ (s = 0 ∨ a (s - 1) = 1)

/-- The run starts, enumerated. -/
def g : ℕ → ℕ
  | 0 => 0
  | j + 1 => P (P j + 1)

theorem R_iff (s : ℕ) : R s ↔ ∃ j, g j = s := by
  constructor
  · rintro ⟨hs, hs'⟩
    obtain ⟨t, rfl⟩ := (zero_iff s).1 hs
    rcases t with _ | t
    · exact ⟨0, by simp [g, P_zero]⟩
    · rcases hs' with h0 | h1
      · have := le_P (t + 1); omega
      · rw [P_succ] at h1
        split_ifs at h1 with hat
        · obtain ⟨j, rfl⟩ := (zero_iff t).1 hat
          exact ⟨j + 1, rfl⟩
        · rw [show P t + 1 - 1 = P t by omega, a_P] at h1; omega
  · rintro ⟨j, rfl⟩
    rcases j with _ | j
    · exact ⟨by show a 0 = 0; simpa [P_zero] using a_P 0, Or.inl rfl⟩
    · refine ⟨a_P _, Or.inr ?_⟩
      simp only [g]
      rw [P_succ, if_pos (a_P j), show P (P j) + 3 - 1 = P (P j) + 2 by omega]
      exact (a_P1 (a_P j)).2

theorem g_strictMono : StrictMono g := by
  apply strictMono_nat_of_lt_succ
  intro j
  rcases j with _ | j
  · simp only [g]; have := le_P (P 0 + 1); omega
  · simp only [g]
    exact P_strictMono (by have := P_strictMono (show j < j + 1 by omega); omega)

theorem R_infinite : (Set.ofPred R).Infinite :=
  Set.infinite_of_injective_forall_mem g_strictMono.injective (fun j => (R_iff _).2 ⟨j, rfl⟩)

theorem nth_R (k : ℕ) : Nat.nth R k = g k := by
  have := Nat.nth_comp_of_strictMono (p := R) (n := k) g_strictMono
    (fun s hs => by obtain ⟨j, rfl⟩ := (R_iff s).1 hs; exact ⟨j, rfl⟩)
    (fun hf => absurd hf R_infinite)
  rw [← this, Nat.nth_of_forall (fun n' _ => (R_iff _).2 ⟨n', rfl⟩)]

theorem exists_one (s : ℕ) : ∃ L, a (s + L) ≠ 0 := by
  refine ⟨P (P s) + 1 - s, ?_⟩
  have h1 := le_P s
  have h2 := le_P (P s)
  rw [show s + (P (P s) + 1 - s) = P (P s) + 1 by omega, (a_P1 (a_P s)).1]; omega

/-- Start of the `n`-th run of 0's (`n ≥ 1`). -/
noncomputable def runStart (n : ℕ) : ℕ := Nat.nth R (n - 1)

/-- Length of the `n`-th run of 0's. -/
noncomputable def c (n : ℕ) : ℕ := Nat.find (exists_one (runStart n))

theorem not_P_between {j u : ℕ} (h1 : P j < u) (h2 : u < P (j + 1)) : a u = 1 := by
  apply eq_one_of_ne
  intro h
  obtain ⟨t, rfl⟩ := (zero_iff u).1 h
  have := P_strictMono.lt_iff_lt.1 h1
  have := P_strictMono.lt_iff_lt.1 h2
  omega

/-- **Conjecture of A395088**: `c(1) = 1` and `c(n) = 3 - 2 a(n-2)` for `n > 1`. -/
theorem conj : c 1 = 1 ∧ ∀ n, 2 ≤ n → c n = 3 - 2 * a (n - 2) := by
  classical
  constructor
  · rw [c, Nat.find_eq_iff]
    simp only [runStart, Nat.sub_self, nth_R, g, zero_add]
    refine ⟨?_, fun L hL => ?_⟩
    · have := (a_P1 (show a 0 = 0 by simpa [P_zero] using a_P 0)).1
      rw [P_zero, zero_add] at this; omega
    · have : L = 0 := by omega
      subst this; simpa [P_zero] using a_P 0
  · intro n hn
    obtain ⟨j, rfl⟩ : ∃ j, n = j + 2 := ⟨n - 2, by omega⟩
    simp only [Nat.add_sub_cancel]
    have hs : runStart (j + 2) = P (P j + 1) := by
      simp only [runStart, show j + 2 - 1 = j + 1 by omega, nth_R, g]
    set D := P (j + 1) - P j with hD
    have hD' : D = 3 - 2 * a j := by
      rw [hD, P_succ]; have := a_le_one j
      split_ifs with h <;> omega
    have hDpos : 1 ≤ D := by rw [hD']; have := a_le_one j; omega
    -- inside the run the positions are block starts
    have key : ∀ L, L < D → P (P j + 1) + L = P (P j + 1 + L) := by
      intro L
      induction L with
      | zero => intro _; rfl
      | succ L ih =>
        intro hL
        rw [← add_assoc, ih (by omega), show P j + 1 + (L + 1) = (P j + 1 + L) + 1 by ring, P_succ,
          if_neg]
        rw [not_P_between (j := j) (by omega) (by omega)]; omega
    rw [c, Nat.find_eq_iff, hs, ← hD']
    refine ⟨?_, fun L hL => ?_⟩
    · have := key (D - 1) (by omega)
      rw [show P (P j + 1) + D = P (P j + 1) + (D - 1) + 1 by omega, this,
        show P j + 1 + (D - 1) = P (j + 1) by omega, (a_P1 (a_P (j + 1))).1]
      omega
    · rw [key L hL, a_P]; simp

end A395088

#print axioms A395088.conj
