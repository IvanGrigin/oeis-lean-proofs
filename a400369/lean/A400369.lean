import Mathlib

/-!
# OEIS A400369 in Lean: a(k) ≤ a(n) + 1 for all 1 ≤ k < n — full statement

`a400369 n` (namespace `A400369G`) is the least `m` such that some `G : SimpleGraph (Fin m)`
has exactly `n` triangles, counted as `(G.cliqueFinset 3).card` — the definition of A400369.

**Main theorem** `A400369S.main`: for all `1 ≤ k < n`, `a400369 k ≤ a400369 n + 1`
(the conjecture recorded in the entry). No `sorry`, no new axioms.

Route (`../PROOF.md`):
* `A400369G.prop_large` (from the earlier file): for `a ≥ 61` and `C(a,3) ≤ k < C(a+1,3)`
  the graph `fam a b c t = K_a + v + w` realises `k` triangles, by the covering lemma `cover_nat`.
* New here, the range `3 ≤ a ≤ 60` (`A400369S.hsmall`):
  - `checkAll_true` (kernel `decide`): for every `r < C(a,2)` other than six exceptional
    pairs `(a, r)` = (9,32), (10,44), (11,52), (15,103), (19,161), (21,203), the checker finds
    `(b, c, t)` with `c ≤ b ≤ a`, `b + c ≤ a + t`, `t ≤ c`, `r = C(b,2) + C(c,2) + t`
    (`okr_sound` extracts them);
  - the six exceptional cases are explicit graphs `K_{a+2}` minus a few edges (from
    `../verify.py`); their triangle counts `C(a,3) + r` are checked by kernel `decide`
    through `card_cliques_gen`, which identifies `cliqueFinset 3` with a decidable filter of
    3-subsets of `range (a+2)`.
* `A400369G.main_of_small` with `hsmall` discharged gives `main`.
-/

namespace A400369

/-- `T2 b = b (b - 1) / 2 = C(b, 2)` on integers. -/
def T2 (b : ℤ) : ℤ := b * (b - 1) / 2

theorem two_T2 (b : ℤ) : 2 * T2 b = b * (b - 1) := by
  unfold T2
  exact Int.mul_ediv_cancel' (Int.even_mul_pred_self b).two_dvd

theorem T2_succ (b : ℤ) : T2 (b + 1) = T2 b + b := by
  have h1 := two_T2 (b + 1); have h2 := two_T2 b
  have : 2 * T2 (b + 1) = 2 * (T2 b + b) := by rw [h1, mul_add, h2]; ring
  linarith

/-- A chain of intervals `[L k, H k]`, `k = 0..m`, in which each interval starts at most one
after the end of the previous one, covers `[L 0, H m]`. -/
theorem chain (L H : ℕ → ℤ) (m : ℕ) (hc : ∀ k < m, L (k + 1) ≤ H k + 1) (r : ℤ)
    (h0 : L 0 ≤ r) (hm : r ≤ H m) : ∃ k ≤ m, L k ≤ r ∧ r ≤ H k := by
  induction m with
  | zero => exact ⟨0, le_rfl, h0, hm⟩
  | succ m ih =>
    by_cases h : L (m + 1) ≤ r
    · exact ⟨m + 1, le_rfl, h, hm⟩
    · push_neg at h
      have := hc m (by omega)
      obtain ⟨k, hk, h1, h2⟩ := ih (fun k hk => hc k (by omega)) (by linarith)
      exact ⟨k, by omega, h1, h2⟩

/-- The target property. -/
def Good (a r : ℤ) : Prop :=
  ∃ b c t : ℤ, 0 ≤ c ∧ c ≤ b ∧ b ≤ a ∧ 0 ≤ t ∧ b + c ≤ a + t ∧ t ≤ c ∧ r = T2 b + T2 c + t

/-- Step A: `0 ≤ r ≤ ⌊a/2⌋²`. -/
theorem stepA (a r : ℤ) (ha : 0 ≤ a) (hr0 : 0 ≤ r) (hr : r ≤ (a / 2) * (a / 2)) : Good a r := by
  set h := a / 2 with hh
  have hh0 : 0 ≤ h := by omega
  have h2a : 2 * h ≤ a := by omega
  -- outer chain over b = 0..h with intervals [T2 b, b^2]
  obtain ⟨kb, hkb, hb1, hb2⟩ := chain (fun k => T2 k) (fun k => (k : ℤ) * k) h.toNat
    (fun k _ => by
      have := T2_succ (k : ℤ); have h2 := two_T2 (k : ℤ)
      push_cast; nlinarith [sq_nonneg ((k : ℤ) - 1)])
    r (by simp [T2]; exact hr0) (by rw [Int.toNat_of_nonneg hh0]; exact hr)
  set b : ℤ := (kb : ℤ) with hbdef
  have hbh : b ≤ h := by omega
  -- inner chain over c = 0..b with intervals [T2 b + T2 c, T2 b + T2 (c+1)]
  obtain ⟨kc, hkc, hc1, hc2⟩ := chain (fun k => T2 b + T2 k) (fun k => T2 b + T2 ((k : ℤ) + 1))
    kb (fun k _ => by push_cast; linarith) r (by simpa [T2] using hb1)
    (by
      have := T2_succ b; have h2 := two_T2 b
      show r ≤ T2 b + T2 (b + 1)
      rw [this]; nlinarith)
  set c : ℤ := (kc : ℤ) with hcdef
  have hcb : c ≤ b := by omega
  have hs := T2_succ c
  refine ⟨b, c, r - T2 b - T2 c, by omega, hcb, by omega, by linarith, by linarith, ?_, by ring⟩
  linarith

/-- Floor data of the second step. -/
def cmax (u : ℤ) : ℤ := u / 2
def cmin (a u : ℤ) : ℤ := (2 * u - a + 2) / 3 - 1
def lo (a u c : ℤ) : ℤ := T2 (u - c) + T2 c + (u - a)
def hi (u c : ℤ) : ℤ := T2 (u - c) + T2 c + c

/-- Contiguity inside one chain: `c → c - 1` for `3 c ≥ 2 u - a`. -/
theorem contig_c (a u c : ℤ) (h : 2 * u - a ≤ 3 * c) : lo a u (c - 1) ≤ hi u c + 1 := by
  unfold lo hi
  have e1 := T2_succ (u - c); have e2 := T2_succ (c - 1)
  have : u - (c - 1) = u - c + 1 := by ring
  rw [this, e1]
  have : c = c - 1 + 1 := by ring
  rw [this, e2]
  ring_nf; ring_nf at h; linarith

/-- Contiguity between consecutive chains (inequality (*) of `PROOF.md`). -/
theorem contig_u (a u : ℤ) (ha : 61 ≤ a) (hu : a ≤ u) (hU : u * u < 2 * a * a - 2 * a - 3) :
    lo a (u + 1) (cmax (u + 1)) ≤ hi u (cmin a u) + 1 := by
  unfold lo hi cmax cmin
  set q := (u + 1) / 2 with hq
  set m := (2 * u - a + 2) / 3 - 1 with hm
  have hq1 : 2 * q ≤ u + 1 ∧ u + 1 < 2 * q + 2 := by omega
  have hm1 : 3 * (m + 1) ≤ 2 * u - a + 2 ∧ 2 * u - a + 2 < 3 * (m + 1) + 3 := by omega
  have h17 : 12 * u ≤ 17 * a := by nlinarith
  have hw : 2 * a - u - 1 ≤ 3 * (u - 2 * m - 1) := by omega
  have hpos : 0 ≤ 2 * a - u - 1 := by omega
  have k1 : 36 * (u - a) + 9 ≤ (2 * a - u - 1) * (2 * a - u - 1) := by nlinarith
  have k2 : (2 * a - u - 1) * (2 * a - u - 1) ≤ 9 * ((u - 2 * m - 1) * (u - 2 * m - 1)) := by
    nlinarith
  have key : 4 * (u - a) + 1 ≤ (u - 2 * m - 1) * (u - 2 * m - 1) := by nlinarith
  have t1 := two_T2 (u + 1 - q); have t2 := two_T2 q
  have t3 := two_T2 (u - m); have t4 := two_T2 m
  have e0 : 0 ≤ u + 1 - 2 * q := by omega
  have e1 : 0 ≤ 1 - (u + 1 - 2 * q) := by omega
  nlinarith [mul_nonneg e0 e1]

theorem stepB (a r : ℤ) (ha : 61 ≤ a) (hr0 : (a / 2) * (a / 2) < r) (hr : 2 * r < a * (a - 1)) :
    Good a r := by
  -- the last chain index U: least u ≥ a with u^2 ≥ 2a^2 - 2a - 3
  have hex : ∃ k : ℕ, 2 * a * a - 2 * a - 3 ≤ (a + k) * (a + k) :=
    ⟨a.toNat, by rw [Int.toNat_of_nonneg (by omega)]; nlinarith⟩
  classical
  set K := Nat.find hex with hK
  have hKspec : 2 * a * a - 2 * a - 3 ≤ (a + K) * (a + K) := Nat.find_spec hex
  have hKmin : ∀ k < K, (a + k) * (a + k) < 2 * a * a - 2 * a - 3 := by
    intro k hk; have := Nat.find_min hex hk; push_neg at this; exact this
  have hKpos : 0 < K := by
    by_contra h0; push_neg at h0
    have : K = 0 := by omega
    rw [this] at hKspec; push_cast at hKspec; nlinarith
  -- U ≤ 2a - 3
  have hUle : a + K ≤ 2 * a - 3 := by
    have := hKmin (K - 1) (by omega)
    have hc : ((K - 1 : ℕ) : ℤ) = K - 1 := by omega
    rw [hc] at this
    nlinarith
  -- outer chain over u = a + k
  set S : ℕ → ℤ := fun k => lo a (a + k) (cmax (a + k))
  set E : ℕ → ℤ := fun k => hi (a + k) (cmin a (a + k))
  have hS0 : S 0 ≤ r := by
    simp only [S, lo, cmax]
    push_cast
    have t1 := two_T2 (a + 0 - (a + 0) / 2); have t2 := two_T2 ((a + 0) / 2)
    simp only [add_zero, sub_self] at *
    rcases (show a = 2 * (a / 2) ∨ a = 2 * (a / 2) + 1 by omega) with h | h
    · have : a - a / 2 = a / 2 := by omega
      rw [this] at t1 ⊢; nlinarith
    · have : a - a / 2 = a / 2 + 1 := by omega
      rw [this] at t1 ⊢; nlinarith
  have hEK : r ≤ E K := by
    simp only [E, hi, cmin]
    set m := (2 * (a + K) - a + 2) / 3 - 1
    have t1 := two_T2 (a + K - m); have t2 := two_T2 m
    nlinarith [sq_nonneg (a + K - 2 * m - 1)]
  obtain ⟨k, hk, hk1, hk2⟩ := chain S E K (fun k hk => by
      simp only [S, E]
      have := contig_u a (a + k) ha (by omega) (hKmin k hk)
      push_cast
      have e : a + ((k : ℤ) + 1) = a + k + 1 := by ring
      rw [e]; exact this) r hS0 hEK
  set u : ℤ := a + k with hu
  have hua : a ≤ u := by omega
  have hu2 : u ≤ 2 * a - 3 := by
    have : (k : ℤ) ≤ K := by exact_mod_cast hk
    omega
  -- inner chain over c = cmax u - j
  set M := (cmax u - cmin a u).toNat
  have hcm : cmin a u ≤ cmax u := by unfold cmin cmax; omega
  have hM : (M : ℤ) = cmax u - cmin a u := Int.toNat_of_nonneg (by omega)
  obtain ⟨j, hj, hj1, hj2⟩ := chain (fun j => lo a u (cmax u - j)) (fun j => hi u (cmax u - j)) M
    (fun j hj => by
      have := contig_c a u (cmax u - j) (by unfold cmin at hM; unfold cmax at hM ⊢; omega)
      push_cast
      have e : cmax u - ((j : ℤ) + 1) = cmax u - j - 1 := by ring
      rw [e]; exact this)
    r (by simpa using hk1) (by rw [hM]; simpa using hk2)
  set c : ℤ := cmax u - j with hc
  have hcmin : cmin a u ≤ c := by omega
  have hcmax : c ≤ cmax u := by omega
  have hc1 : u - a ≤ c := by unfold cmin at hcmin; omega
  have hc2 : 2 * c ≤ u := by unfold cmax at hcmax; omega
  refine ⟨u - c, c, r - T2 (u - c) - T2 c, by omega, by omega, by omega, ?_, ?_, ?_, by ring⟩
  · simp only [lo] at hj1; linarith
  · simp only [lo] at hj1; linarith
  · simp only [hi] at hj2; linarith

theorem cover (a r : ℤ) (ha : 61 ≤ a) (hr0 : 0 ≤ r) (hr : 2 * r < a * (a - 1)) : Good a r := by
  by_cases h : r ≤ (a / 2) * (a / 2)
  · exact stepA a r (by omega) hr0 h
  · exact stepB a r ha (by push_neg at h; exact h) hr

theorem T2_nat (b : ℕ) : T2 b = (b.choose 2 : ℤ) := by
  have h := two_T2 b
  have h2 : 2 * b.choose 2 = b * (b - 1) := by
    rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self b).two_dvd
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp [T2]
  · have h3 : (2 * (b.choose 2 : ℤ)) = (b : ℤ) * ((b : ℤ) - 1) := by
      have := congrArg (fun x : ℕ => (x : ℤ)) h2
      push_cast [Nat.cast_sub hb] at this; linarith
    linarith

/-- **Covering lemma for `a ≥ 61`.** Every `0 ≤ r < C(a,2)` is `C(b,2) + C(c,2) + t` with
`c ≤ b ≤ a` and `max(0, b + c - a) ≤ t ≤ c`. -/
theorem cover_nat (a r : ℕ) (ha : 61 ≤ a) (hr : r < a.choose 2) :
    ∃ b c t : ℕ, c ≤ b ∧ b ≤ a ∧ b + c ≤ a + t ∧ t ≤ c ∧
      r = b.choose 2 + c.choose 2 + t := by
  have hr' : 2 * (r : ℤ) < a * (a - 1) := by
    have := T2_nat a; have h2 := two_T2 a
    have : (r : ℤ) < a.choose 2 := by exact_mod_cast hr
    linarith
  obtain ⟨b, c, t, hc0, hcb, hba, ht0, hbc, htc, hrr⟩ := cover a r (by exact_mod_cast ha)
    (by positivity) hr'
  refine ⟨b.toNat, c.toNat, t.toNat, by omega, by omega, by omega, by omega, ?_⟩
  have hb := T2_nat b.toNat; have hc := T2_nat c.toNat
  rw [Int.toNat_of_nonneg (by omega)] at hb hc
  have : (r : ℤ) = ((b.toNat.choose 2 + c.toNat.choose 2 + t.toNat : ℕ) : ℤ) := by
    push_cast; rw [← hb, ← hc, Int.toNat_of_nonneg ht0]; exact hrr
  exact_mod_cast this

end A400369

/-! ## The graph family `K_a + v + w` and the definition of A400369 -/

namespace A400369G

open Finset Classical

/-- Edge pattern on vertex labels `0..a+1`: `K_a` on `0..a-1`, `v = a` joined to `0..b-1`,
`w = a+1` joined to the window `[b-t, b-t+c)`, and `v ~ w`. -/
def E (a b c t i j : ℕ) : Prop :=
  (i < a ∧ j < a) ∨ (i = a ∧ j < b) ∨ (i = a + 1 ∧ b - t ≤ j ∧ j < b - t + c) ∨ (i = a ∧ j = a + 1)

def Rel (a b c t i j : ℕ) : Prop := i ≠ j ∧ (E a b c t i j ∨ E a b c t j i)

/-- The graph `K_a + v + w` on `Fin (a + 2)`. -/
def fam (a b c t : ℕ) : SimpleGraph (Fin (a + 2)) :=
  SimpleGraph.fromRel (fun x y : Fin (a + 2) => E a b c t x.val y.val)

theorem fam_adj (a b c t : ℕ) (x y : Fin (a + 2)) :
    (fam a b c t).Adj x y ↔ Rel a b c t x.val y.val := by
  rw [fam, SimpleGraph.fromRel_adj, Rel]
  exact ⟨fun h => ⟨fun e => h.1 (Fin.ext e), h.2⟩, fun h => ⟨fun e => h.1 (by rw [e]), h.2⟩⟩

/-- 3-subsets of `{0, …, a+1}` that are cliques of the pattern. -/
noncomputable def Q (a b c t : ℕ) : Finset (Finset ℕ) :=
  (powersetCard 3 (range (a + 2))).filter (fun S => ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Rel a b c t i j)

theorem card_split {α : Type*} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter (fun x => ¬ p x)).card = s.card := by
  have h := card_union_of_disjoint (disjoint_filter.mpr fun x _ h1 h2 => h2 h1 :
    Disjoint (s.filter p) (s.filter (fun x => ¬ p x)))
  rw [← h]; congr 1; ext x; simp only [mem_union, mem_filter]; tauto

theorem map_preimage (m : ℕ) (S : Finset ℕ) (hS : S ⊆ range m) :
    (univ.filter (fun x : Fin m => x.val ∈ S)).map Fin.valEmbedding = S := by
  ext i
  simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply]
  constructor
  · rintro ⟨x, hx, rfl⟩; exact hx
  · intro hi; exact ⟨⟨i, mem_range.mp (hS hi)⟩, hi, rfl⟩

theorem card_cliques (a b c t : ℕ) :
    ((fam a b c t).cliqueFinset 3).card = (Q a b c t).card := by
  apply card_nbij' (fun s => s.map Fin.valEmbedding) (fun S => univ.filter (fun x => x.val ∈ S))
  · intro s hs
    simp only [coe_filter, mem_coe, SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.isNClique_iff,
      SimpleGraph.isClique_iff, Set.Pairwise] at hs ⊢
    simp only [Q, mem_filter, mem_powersetCard, card_map]
    refine ⟨⟨fun i hi => ?_, hs.2⟩, ?_⟩
    · obtain ⟨x, _, rfl⟩ := mem_map.mp hi; exact mem_range.mpr x.isLt
    · intro i hi j hj hij
      obtain ⟨x, hx, rfl⟩ := mem_map.mp hi
      obtain ⟨y, hy, rfl⟩ := mem_map.mp hj
      exact (fam_adj a b c t x y).mp (hs.1 hx hy (fun h => hij (by rw [h])))
  · intro S hS
    simp only [Q, coe_filter, mem_coe, mem_filter, mem_powersetCard] at hS
    simp only [coe_filter, mem_coe, SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.isNClique_iff,
      SimpleGraph.isClique_iff, Set.Pairwise]
    refine ⟨fun x hx y hy hxy => ?_, ?_⟩
    · simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hx hy
      exact (fam_adj a b c t x y).mpr (hS.2 _ hx _ hy (fun h => hxy (Fin.ext h)))
    · rw [← card_map Fin.valEmbedding, map_preimage _ S hS.1.1, hS.1.2]
  · intro s _
    ext x; simp only [mem_filter, mem_univ, true_and, mem_map, Fin.valEmbedding_apply]
    constructor
    · rintro ⟨y, hy, hxy⟩; rwa [← Fin.ext hxy]
    · intro hx; exact ⟨x, hx, rfl⟩
  · intro S hS
    simp only [Q, coe_filter, mem_coe, mem_filter, mem_powersetCard] at hS
    exact map_preimage _ S hS.1.1

set_option maxHeartbeats 1000000 in
theorem p00 (a b c t : ℕ) (hcb : c ≤ b) (hba : b ≤ a) (hbc : b + c ≤ a + t) (htc : t ≤ c) :
    (Q a b c t).filter (fun S => ¬ a ∈ S ∧ ¬ a + 1 ∈ S) = powersetCard 3 (range a) := by
  ext S
  simp only [Q, mem_filter, mem_powersetCard]
  constructor
  · rintro ⟨⟨⟨hsub, hc⟩, _⟩, ha, ha1⟩
    refine ⟨fun x hx => ?_, hc⟩
    have := mem_range.mp (hsub hx)
    have h1 : x ≠ a := fun h => ha (h ▸ hx)
    have h2 : x ≠ a + 1 := fun h => ha1 (h ▸ hx)
    exact mem_range.mpr (by omega)
  · rintro ⟨hsub, hc⟩
    refine ⟨⟨⟨fun x hx => mem_range.mpr (by have := mem_range.mp (hsub hx); omega), hc⟩, ?_⟩,
      fun h => by have := mem_range.mp (hsub h); omega,
      fun h => by have := mem_range.mp (hsub h); omega⟩
    intro i hi j hj hij
    have := mem_range.mp (hsub hi); have := mem_range.mp (hsub hj)
    exact ⟨hij, Or.inl (Or.inl ⟨by omega, by omega⟩)⟩

set_option maxHeartbeats 1000000 in
theorem p10 (a b c t : ℕ) (hcb : c ≤ b) (hba : b ≤ a) (hbc : b + c ≤ a + t) (htc : t ≤ c) :
    ((Q a b c t).filter (fun S => a ∈ S ∧ ¬ a + 1 ∈ S)).card = b.choose 2 := by
  have hcb2 : b.choose 2 = (powersetCard 2 (range b)).card := by
    rw [card_powersetCard, card_range]
  rw [hcb2]
  apply card_nbij' (fun S => S.erase a) (fun T => insert a T)
  · intro S hS
    simp only [Q, coe_filter, mem_coe, mem_filter, mem_powersetCard] at hS ⊢
    obtain ⟨⟨⟨hsub, hc⟩, hcl⟩, ha, ha1⟩ := hS
    refine ⟨fun x hx => ?_, by rw [card_erase_of_mem ha, hc]⟩
    obtain ⟨hxa, hx⟩ := mem_erase.mp hx
    have h2 : x ≠ a + 1 := fun h => ha1 (h ▸ hx)
    have hr := mem_range.mp (hsub hx)
    have := hcl a ha x hx (Ne.symm hxa)
    simp only [Rel, E] at this
    exact mem_range.mpr (by omega)
  · intro T hT
    simp only [mem_coe, mem_powersetCard] at hT
    simp only [Q, coe_filter, mem_coe, mem_filter, mem_powersetCard]
    obtain ⟨hsub, hc⟩ := hT
    have haT : a ∉ T := fun h => by have := mem_range.mp (hsub h); omega
    refine ⟨⟨⟨fun x hx => ?_, by rw [card_insert_of_notMem haT, hc]⟩, ?_⟩,
      mem_insert_self _ _, fun h => ?_⟩
    · rcases mem_insert.mp hx with rfl | hx
      · exact mem_range.mpr (by omega)
      · exact mem_range.mpr (by have := mem_range.mp (hsub hx); omega)
    · intro i hi j hj hij
      refine ⟨hij, ?_⟩
      simp only [E]
      have hi' : i = a ∨ i < b := by
        rcases mem_insert.mp hi with h | h
        · exact Or.inl h
        · exact Or.inr (mem_range.mp (hsub h))
      have hj' : j = a ∨ j < b := by
        rcases mem_insert.mp hj with h | h
        · exact Or.inl h
        · exact Or.inr (mem_range.mp (hsub h))
      omega
    · rcases mem_insert.mp h with h | h
      · omega
      · have := mem_range.mp (hsub h); omega
  · intro S hS
    simp only [coe_filter, mem_coe, mem_filter] at hS
    exact insert_erase hS.2.1
  · intro T hT
    simp only [mem_coe, mem_powersetCard] at hT
    exact erase_insert (fun h => by have := mem_range.mp (hT.1 h); omega)

set_option maxHeartbeats 1000000 in
theorem p01 (a b c t : ℕ) (hcb : c ≤ b) (hba : b ≤ a) (hbc : b + c ≤ a + t) (htc : t ≤ c) :
    ((Q a b c t).filter (fun S => ¬ a ∈ S ∧ a + 1 ∈ S)).card = c.choose 2 := by
  have hW : (Ico (b - t) (b - t + c)).card = c := by rw [Nat.card_Ico]; omega
  have hcc2 : c.choose 2 = (powersetCard 2 (Ico (b - t) (b - t + c))).card := by
    rw [card_powersetCard, hW]
  rw [hcc2]
  apply card_nbij' (fun S => S.erase (a + 1)) (fun T => insert (a + 1) T)
  · intro S hS
    simp only [Q, coe_filter, mem_coe, mem_filter, mem_powersetCard] at hS ⊢
    obtain ⟨⟨⟨hsub, hc⟩, hcl⟩, ha, ha1⟩ := hS
    refine ⟨fun x hx => ?_, by rw [card_erase_of_mem ha1, hc]⟩
    obtain ⟨hxa, hx⟩ := mem_erase.mp hx
    have h2 : x ≠ a := fun h => ha (h ▸ hx)
    have hr := mem_range.mp (hsub hx)
    have := hcl (a + 1) ha1 x hx (Ne.symm hxa)
    simp only [Rel, E] at this
    exact mem_Ico.mpr (by omega)
  · intro T hT
    simp only [mem_coe, mem_powersetCard] at hT
    simp only [Q, coe_filter, mem_coe, mem_filter, mem_powersetCard]
    obtain ⟨hsub, hc⟩ := hT
    have haT : a + 1 ∉ T := fun h => by have := mem_Ico.mp (hsub h); omega
    refine ⟨⟨⟨fun x hx => ?_, by rw [card_insert_of_notMem haT, hc]⟩, ?_⟩,
      fun h => ?_, mem_insert_self _ _⟩
    · rcases mem_insert.mp hx with rfl | hx
      · exact mem_range.mpr (by omega)
      · exact mem_range.mpr (by have := mem_Ico.mp (hsub hx); omega)
    · intro i hi j hj hij
      refine ⟨hij, ?_⟩
      simp only [E]
      have hi' : i = a + 1 ∨ (b - t ≤ i ∧ i < b - t + c) := by
        rcases mem_insert.mp hi with h | h
        · exact Or.inl h
        · exact Or.inr (mem_Ico.mp (hsub h))
      have hj' : j = a + 1 ∨ (b - t ≤ j ∧ j < b - t + c) := by
        rcases mem_insert.mp hj with h | h
        · exact Or.inl h
        · exact Or.inr (mem_Ico.mp (hsub h))
      omega
    · rcases mem_insert.mp h with h | h
      · omega
      · have := mem_Ico.mp (hsub h); omega
  · intro S hS
    simp only [coe_filter, mem_coe, mem_filter] at hS
    exact insert_erase hS.2.2
  · intro T hT
    simp only [mem_coe, mem_powersetCard] at hT
    exact erase_insert (fun h => by have := mem_Ico.mp (hT.1 h); omega)

set_option maxHeartbeats 1000000 in
theorem p11 (a b c t : ℕ) (hcb : c ≤ b) (hba : b ≤ a) (hbc : b + c ≤ a + t) (htc : t ≤ c) :
    ((Q a b c t).filter (fun S => a ∈ S ∧ a + 1 ∈ S)).card = t := by
  have hI : (Ico (b - t) b).card = t := by rw [Nat.card_Ico]; omega
  refine Eq.trans ?_ hI
  symm
  apply card_nbij' (fun x => insert a (insert (a + 1) {x}))
    (fun S => ((S.erase a).erase (a + 1)).sum id)
  · intro x hx
    simp only [coe_Ico, Set.mem_Ico] at hx
    simp only [Q, coe_filter, mem_coe, mem_filter, mem_powersetCard]
    refine ⟨⟨⟨fun y hy => ?_, ?_⟩, ?_⟩, mem_insert_self _ _,
      mem_insert_of_mem (mem_insert_self _ _)⟩
    · simp only [mem_insert, mem_singleton] at hy
      exact mem_range.mpr (by omega)
    · rw [card_insert_of_notMem (by simp only [mem_insert, mem_singleton]; omega),
        card_insert_of_notMem (by simp only [mem_singleton]; omega), card_singleton]
    · intro i hi j hj hij
      refine ⟨hij, ?_⟩
      simp only [mem_insert, mem_singleton] at hi hj
      simp only [E]
      omega
  · intro S hS
    simp only [Q, coe_filter, mem_coe, mem_filter, mem_powersetCard] at hS
    obtain ⟨⟨⟨hsub, hc⟩, hcl⟩, ha, ha1⟩ := hS
    have hc1 : ((S.erase a).erase (a + 1)).card = 1 := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨by omega, ha1⟩), card_erase_of_mem ha, hc]
    obtain ⟨x, hx⟩ := card_eq_one.mp hc1
    show ((S.erase a).erase (a + 1)).sum id ∈ (↑(Ico (b - t) b) : Set ℕ)
    rw [hx, sum_singleton]
    have hxS : x ∈ (S.erase a).erase (a + 1) := by rw [hx]; exact mem_singleton_self x
    obtain ⟨hx1, hx2⟩ := mem_erase.mp hxS
    obtain ⟨hx3, hx4⟩ := mem_erase.mp hx2
    have e1 := hcl a ha x hx4 (Ne.symm hx3)
    have e2 := hcl (a + 1) ha1 x hx4 (Ne.symm hx1)
    have hr := mem_range.mp (hsub hx4)
    simp only [Rel, E] at e1 e2
    simp only [coe_Ico, Set.mem_Ico, id]
    omega
  · intro x hx
    simp only [coe_Ico, Set.mem_Ico] at hx
    dsimp only
    rw [erase_insert (by simp only [mem_insert, mem_singleton]; omega),
      erase_insert (by simp only [mem_singleton]; omega), sum_singleton, id]
  · intro S hS
    simp only [Q, coe_filter, mem_coe, mem_filter, mem_powersetCard] at hS
    obtain ⟨⟨⟨_, hc⟩, _⟩, ha, ha1⟩ := hS
    have hc1 : ((S.erase a).erase (a + 1)).card = 1 := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨by omega, ha1⟩), card_erase_of_mem ha, hc]
    obtain ⟨x, hx⟩ := card_eq_one.mp hc1
    dsimp only
    rw [hx, sum_singleton, id, ← hx, insert_erase (mem_erase.mpr ⟨by omega, ha1⟩), insert_erase ha]

theorem card_Q (a b c t : ℕ) (hcb : c ≤ b) (hba : b ≤ a) (hbc : b + c ≤ a + t) (htc : t ≤ c) :
    (Q a b c t).card = a.choose 3 + b.choose 2 + c.choose 2 + t := by
  have s1 := card_split (Q a b c t) (fun S => a ∈ S)
  have s2 := card_split ((Q a b c t).filter (fun S => a ∈ S)) (fun S => a + 1 ∈ S)
  have s3 := card_split ((Q a b c t).filter (fun S => ¬ a ∈ S)) (fun S => a + 1 ∈ S)
  rw [filter_filter] at s2 s3
  rw [filter_filter] at s2 s3
  have q10 := p10 a b c t hcb hba hbc htc
  have q01 := p01 a b c t hcb hba hbc htc
  have q11 := p11 a b c t hcb hba hbc htc
  rw [p00 a b c t hcb hba hbc htc, card_powersetCard, card_range] at s3
  omega

theorem fam_card (a b c t : ℕ) (hcb : c ≤ b) (hba : b ≤ a) (hbc : b + c ≤ a + t) (htc : t ≤ c) :
    ((fam a b c t).cliqueFinset 3).card = a.choose 3 + b.choose 2 + c.choose 2 + t := by
  rw [card_cliques, card_Q a b c t hcb hba hbc htc]

/-- **Unconditional part.** For `a ≥ 61` and `C(a,3) ≤ k < C(a+1,3)` there is a graph on
`Fin (a + 2)` with exactly `k` triangles (3-cliques). -/
theorem prop_large (a k : ℕ) (ha : 61 ≤ a) (hk1 : a.choose 3 ≤ k) (hk2 : k < (a + 1).choose 3) :
    ∃ G : SimpleGraph (Fin (a + 2)), (G.cliqueFinset 3).card = k := by
  have hsucc : (a + 1).choose 3 = a.choose 2 + a.choose 3 := Nat.choose_succ_succ' a 2
  obtain ⟨b, c, t, hcb, hba, hbc, htc, hr⟩ := A400369.cover_nat a (k - a.choose 3) ha (by omega)
  exact ⟨fam a b c t, by rw [fam_card a b c t hcb hba hbc htc]; omega⟩

/-- **A400369(n)**: least number of vertices of a simple graph with exactly `n` triangles. -/
noncomputable def a400369 (n : ℕ) : ℕ :=
  sInf {m | ∃ G : SimpleGraph (Fin m), (G.cliqueFinset 3).card = n}

theorem lt_choose3 (k : ℕ) : k < (k + 3).choose 3 := by
  induction k with
  | zero => decide
  | succ k ih =>
    have h : (k + 3 + 1).choose 3 = (k + 3).choose 2 + (k + 3).choose 3 :=
      Nat.choose_succ_succ' (k + 3) 2
    have hp : 0 < (k + 3).choose 2 := Nat.choose_pos (by omega)
    rw [show k + 1 + 3 = k + 3 + 1 by ring, h]; omega

theorem cascade (k : ℕ) (hk : 1 ≤ k) : ∃ a, 3 ≤ a ∧ a.choose 3 ≤ k ∧ k < (a + 1).choose 3 := by
  set a := Nat.findGreatest (fun a => a.choose 3 ≤ k) (k + 3)
  have h3 : 3 ≤ a := Nat.le_findGreatest (P := fun a => a.choose 3 ≤ k) (by omega) (by simpa using hk)
  have hs : a.choose 3 ≤ k := Nat.findGreatest_spec (P := fun a => a.choose 3 ≤ k) (by omega : 3 ≤ k + 3)
    (by simpa using hk)
  refine ⟨a, h3, hs, ?_⟩
  by_cases h : a + 1 ≤ k + 3
  · have := Nat.findGreatest_is_greatest (P := fun a => a.choose 3 ≤ k) (Nat.lt_succ_self a) h
    push_neg at this; exact this
  · have ha : a = k + 3 := le_antisymm (Nat.findGreatest_le _) (by omega)
    have := lt_choose3 k
    rw [← ha] at this; omega

/-- **Reduction.** If every `C(a,3) ≤ k < C(a+1,3)` with `3 ≤ a ≤ 60` is realized on `a + 2`
vertices (checked by computer in `../verify.py`, not in Lean), then `a(k) ≤ a(n) + 1` for all
`1 ≤ k < n`. -/
theorem main_of_small
    (hsmall : ∀ a k, 3 ≤ a → a ≤ 60 → a.choose 3 ≤ k → k < (a + 1).choose 3 →
      ∃ G : SimpleGraph (Fin (a + 2)), (G.cliqueFinset 3).card = k)
    (k n : ℕ) (hk : 1 ≤ k) (hkn : k < n) : a400369 k ≤ a400369 n + 1 := by
  have prop : ∀ a k, 3 ≤ a → a.choose 3 ≤ k → k < (a + 1).choose 3 →
      ∃ G : SimpleGraph (Fin (a + 2)), (G.cliqueFinset 3).card = k := by
    intro a k h3 h1 h2
    by_cases ha : a ≤ 60
    · exact hsmall a k h3 ha h1 h2
    · exact prop_large a k (by omega) h1 h2
  obtain ⟨an, hn3, hn1, hn2⟩ := cascade n (by omega)
  have hne : {m | ∃ G : SimpleGraph (Fin m), (G.cliqueFinset 3).card = n}.Nonempty :=
    ⟨an + 2, prop an n hn3 hn1 hn2⟩
  obtain ⟨G, hG⟩ := Nat.sInf_mem hne
  set m := a400369 n
  have hnm : n ≤ m.choose 3 := by
    have := SimpleGraph.card_cliqueFinset_le (G := G) (n := 3)
    rw [Fintype.card_fin] at this; rw [← hG]; exact this
  obtain ⟨ak, hk3, hk1, hk2⟩ := cascade k hk
  have hak : ak < m := by
    by_contra h; push_neg at h
    have := Nat.choose_le_choose 3 h; omega
  have := Nat.sInf_le (s := {m | ∃ G : SimpleGraph (Fin m), (G.cliqueFinset 3).card = k})
    (prop ak k hk3 hk1 hk2)
  show a400369 k ≤ m + 1
  unfold a400369; omega

end A400369G


namespace A400369S

open Finset

def C2 (x : ℕ) : ℕ := x * (x - 1) / 2

theorem C2_eq (x : ℕ) : C2 x = x.choose 2 := by rw [C2, Nat.choose_two_right]

/-- Largest `c ≤ fuel` with `C(c,2) ≤ rp` (or `0`). -/
def cfind (rp : ℕ) : ℕ → ℕ
  | 0 => 0
  | f + 1 => if C2 (f + 1) ≤ rp then f + 1 else cfind rp f

def okc (a b rp c : ℕ) : Bool :=
  decide (C2 c ≤ rp ∧ rp - C2 c ≤ c ∧ c ≤ b ∧ b + c ≤ a + (rp - C2 c))

def okb (a r b : ℕ) : Bool :=
  decide (C2 b ≤ r) &&
    (okc a b (r - C2 b) (cfind (r - C2 b) b) || okc a b (r - C2 b) (cfind (r - C2 b) b - 1))

def okr (a r : ℕ) : Bool := (List.range (a + 1)).reverse.any (okb a r)

def exc : List (ℕ × ℕ) := [(9, 32), (10, 44), (11, 52), (15, 103), (19, 161), (21, 203)]

def checkAll : Bool :=
  (List.range 61).all fun a =>
    decide (a < 3) || (List.range (C2 a)).all fun r => decide ((a, r) ∈ exc) || okr a r

theorem checkAll_true : checkAll = true := by decide +kernel

theorem okc_sound (a b rp c : ℕ) (h : okc a b rp c = true) :
    ∃ t, c ≤ b ∧ b + c ≤ a + t ∧ t ≤ c ∧ rp = C2 c + t := by
  simp only [okc, decide_eq_true_eq] at h
  exact ⟨rp - C2 c, h.2.2.1, h.2.2.2, h.2.1, by omega⟩

theorem okr_sound (a r : ℕ) (h : okr a r = true) :
    ∃ b c t : ℕ, c ≤ b ∧ b ≤ a ∧ b + c ≤ a + t ∧ t ≤ c ∧
      r = b.choose 2 + c.choose 2 + t := by
  simp only [okr, List.any_eq_true, List.mem_reverse, List.mem_range] at h
  obtain ⟨b, hb, hok⟩ := h
  simp only [okb, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hok
  obtain ⟨hb2, hc⟩ := hok
  rcases hc with hc | hc
  · obtain ⟨t, h1, h2, h3, h4⟩ := okc_sound _ _ _ _ hc
    refine ⟨b, _, t, h1, by omega, h2, h3, ?_⟩
    rw [← C2_eq, ← C2_eq]; omega
  · obtain ⟨t, h1, h2, h3, h4⟩ := okc_sound _ _ _ _ hc
    refine ⟨b, _, t, h1, by omega, h2, h3, ?_⟩
    rw [← C2_eq, ← C2_eq]; omega

/-! ### Graphs given by missing edges, and their triangle counts -/

def E' (M : List (ℕ × ℕ)) (i j : ℕ) : Prop := (i, j) ∉ M ∧ (j, i) ∉ M

def Rel' (M : List (ℕ × ℕ)) (i j : ℕ) : Prop := i ≠ j ∧ (E' M i j ∨ E' M j i)

instance (M : List (ℕ × ℕ)) (i j : ℕ) : Decidable (Rel' M i j) := by
  unfold Rel' E'; infer_instance

/-- `K_m` minus the edges of `M`. -/
def gM (m : ℕ) (M : List (ℕ × ℕ)) : SimpleGraph (Fin m) :=
  SimpleGraph.fromRel (fun x y : Fin m => E' M x.val y.val)

theorem gM_adj (m : ℕ) (M : List (ℕ × ℕ)) (x y : Fin m) :
    (gM m M).Adj x y ↔ Rel' M x.val y.val := by
  rw [gM, SimpleGraph.fromRel_adj, Rel']
  exact ⟨fun h => ⟨fun e => h.1 (Fin.ext e), h.2⟩, fun h => ⟨fun e => h.1 (by rw [e]), h.2⟩⟩

def Q' (m : ℕ) (M : List (ℕ × ℕ)) : Finset (Finset ℕ) :=
  (powersetCard 3 (range m)).filter (fun S => ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Rel' M i j)

theorem map_preimage' (m : ℕ) (S : Finset ℕ) (hS : S ⊆ range m) :
    (univ.filter (fun x : Fin m => x.val ∈ S)).map Fin.valEmbedding = S := by
  ext i
  simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply]
  constructor
  · rintro ⟨x, hx, rfl⟩; exact hx
  · intro hi; exact ⟨⟨i, mem_range.mp (hS hi)⟩, hi, rfl⟩

theorem card_cliques_gen (m : ℕ) (M : List (ℕ × ℕ)) [DecidableRel (gM m M).Adj] :
    ((gM m M).cliqueFinset 3).card = (Q' m M).card := by
  classical
  apply card_nbij' (fun s => s.map Fin.valEmbedding) (fun S => univ.filter (fun x => x.val ∈ S))
  · intro s hs
    simp only [coe_filter, mem_coe, SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.isNClique_iff,
      SimpleGraph.isClique_iff, Set.Pairwise] at hs ⊢
    simp only [Q', mem_filter, mem_powersetCard, card_map]
    refine ⟨⟨fun i hi => ?_, hs.2⟩, ?_⟩
    · obtain ⟨x, _, rfl⟩ := mem_map.mp hi; exact mem_range.mpr x.isLt
    · intro i hi j hj hij
      obtain ⟨x, hx, rfl⟩ := mem_map.mp hi
      obtain ⟨y, hy, rfl⟩ := mem_map.mp hj
      exact (gM_adj m M x y).mp (hs.1 hx hy (fun h => hij (by rw [h])))
  · intro S hS
    simp only [Q', coe_filter, mem_coe, mem_filter, mem_powersetCard] at hS
    simp only [coe_filter, mem_coe, SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.isNClique_iff,
      SimpleGraph.isClique_iff, Set.Pairwise]
    refine ⟨fun x hx y hy hxy => ?_, ?_⟩
    · simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hx hy
      exact (gM_adj m M x y).mpr (hS.2 _ hx _ hy (fun h => hxy (Fin.ext h)))
    · rw [← card_map Fin.valEmbedding, map_preimage' _ S hS.1.1, hS.1.2]
  · intro s _
    ext x; simp only [mem_filter, mem_univ, true_and, mem_map, Fin.valEmbedding_apply]
    constructor
    · rintro ⟨y, hy, hxy⟩; rwa [← Fin.ext hxy]
    · intro hx; exact ⟨x, hx, rfl⟩
  · intro S hS
    simp only [Q', coe_filter, mem_coe, mem_filter, mem_powersetCard] at hS
    exact map_preimage' _ S hS.1.1

def M9 : List (ℕ × ℕ) := [(0, 9), (0, 10), (1, 9), (4, 7), (6, 9), (8, 10)]
def M10 : List (ℕ × ℕ) := [(0, 2), (0, 3), (0, 9), (3, 9), (4, 7), (10, 11)]
def M11 : List (ℕ × ℕ) := [(0, 4), (0, 8), (1, 3), (4, 6), (5, 8), (7, 8), (8, 9)]
def M15 : List (ℕ × ℕ) :=
  [(1, 12), (2, 10), (2, 11), (3, 11), (5, 9), (6, 10), (6, 12), (10, 11), (11, 12)]
def M19 : List (ℕ × ℕ) :=
  [(1, 9), (2, 11), (2, 13), (2, 17), (3, 4), (3, 10), (4, 8), (7, 15), (9, 17), (10, 20),
    (12, 20)]
def M21 : List (ℕ × ℕ) :=
  [(1, 20), (2, 10), (5, 7), (6, 12), (7, 8), (7, 17), (7, 18), (7, 21), (9, 18), (9, 22),
    (12, 14), (14, 19)]

theorem q9 : (Q' 11 M9).card = 84 + 32 := by decide +kernel
theorem q10 : (Q' 12 M10).card = 120 + 44 := by decide +kernel
theorem q11 : (Q' 13 M11).card = 165 + 52 := by decide +kernel
theorem q15 : (Q' 17 M15).card = 455 + 103 := by decide +kernel
theorem q19 : (Q' 21 M19).card = 969 + 161 := by decide +kernel
theorem q21 : (Q' 23 M21).card = 1330 + 203 := by decide +kernel

theorem exc_graph (a r : ℕ) (h : (a, r) ∈ exc) :
    ∃ G : SimpleGraph (Fin (a + 2)), ∃ _ : DecidableRel G.Adj,
      (G.cliqueFinset 3).card = a.choose 3 + r := by
  classical
  simp only [exc, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨gM 11 M9, inferInstance, by rw [card_cliques_gen, q9]; rfl⟩
  · exact ⟨gM 12 M10, inferInstance, by rw [card_cliques_gen, q10]; rfl⟩
  · exact ⟨gM 13 M11, inferInstance, by rw [card_cliques_gen, q11]; rfl⟩
  · exact ⟨gM 17 M15, inferInstance, by rw [card_cliques_gen, q15]; rfl⟩
  · exact ⟨gM 21 M19, inferInstance, by rw [card_cliques_gen, q19]; rfl⟩
  · exact ⟨gM 23 M21, inferInstance, by rw [card_cliques_gen, q21]; rfl⟩

open Classical in
/-- **The range `3 ≤ a ≤ 60`.** -/
theorem hsmall (a k : ℕ) (h3 : 3 ≤ a) (h60 : a ≤ 60) (hk1 : a.choose 3 ≤ k)
    (hk2 : k < (a + 1).choose 3) :
    ∃ G : SimpleGraph (Fin (a + 2)), (G.cliqueFinset 3).card = k := by
  have hsucc : (a + 1).choose 3 = a.choose 2 + a.choose 3 := Nat.choose_succ_succ' a 2
  set r := k - a.choose 3 with hr
  have hrlt : r < C2 a := by rw [C2_eq]; omega
  have hc := checkAll_true
  simp only [checkAll, List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq] at hc
  rcases (hc a (by omega)) with h | h
  · omega
  rcases h r hrlt with he | hok
  · obtain ⟨G, inst, hG⟩ := exc_graph a r he
    refine ⟨G, ?_⟩
    convert hG using 3
    omega
  · obtain ⟨b, c, t, hcb, hba, hbc, htc, hrr⟩ := okr_sound a r hok
    exact ⟨A400369G.fam a b c t, by rw [A400369G.fam_card a b c t hcb hba hbc htc]; omega⟩

/-- **A400369: `a(k) ≤ a(n) + 1` for all `1 ≤ k < n`.** -/
theorem main (k n : ℕ) (hk : 1 ≤ k) (hkn : k < n) :
    A400369G.a400369 k ≤ A400369G.a400369 n + 1 :=
  A400369G.main_of_small (fun a k h3 h60 h1 h2 => hsmall a k h3 h60 h1 h2) k n hk hkn

end A400369S

#print axioms A400369S.main
#print axioms A400369S.checkAll_true
