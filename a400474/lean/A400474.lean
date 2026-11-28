import Mathlib

/-!
# OEIS A400474, combinatorial core (Lemmas 2–5 and the final formula of `../PROOF.md`)

A400474(n) is the maximum, over triangles `ABC`, of the number of interior points `P` whose
angles `APB, BPC, CPA` are pairwise distinct integer multiples of `π/n`.

**Not formalized:** Lemma 1 of `PROOF.md` (the bijection between interior points and
angle triples, proved there with invariance of domain).  By that lemma A400474(n) is the
maximum of `N n p q r` below over the feasible integer parts `(p, q, r)` of the angles.

**Formalized here (`main`):** for every `n ≥ 3`,
* every feasible `(p, q, r)` satisfies `3 * N n p q r ≤ n^2 - 4 n + c n`, and
* some feasible `(p, q, r)` attains equality,

where `N n p q r` is the number of ordered triples `(u, v, w)` of pairwise distinct positive
integers with `u + v + w = n`, `u ≤ n-1-p`, `v ≤ n-1-q`, `w ≤ n-1-r`, and the feasible
triples are those with `p+q+r = n-2` or `n-1` (all `≥ 0`) or `p+q+r = n` (all `≥ 1`) —
exactly the floors of three positive reals with sum `n`.
-/

namespace A400474

open Finset

/-- Ordered triples of pairwise distinct positive integers with sum `n`. -/
def D (n : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (Icc 1 n ×ˢ Icc 1 n ×ˢ Icc 1 n).filter
    (fun x => x.1 + x.2.1 + x.2.2 = n ∧ x.1 ≠ x.2.1 ∧ x.1 ≠ x.2.2 ∧ x.2.1 ≠ x.2.2)

/-- The triples counted for integer parts `(p, q, r)`. -/
def N (n p q r : ℕ) : ℕ :=
  ((D n).filter (fun x => x.1 + p + 1 ≤ n ∧ x.2.1 + q + 1 ≤ n ∧ x.2.2 + r + 1 ≤ n)).card

/-- Integer parts of three positive reals with sum `n`. -/
def Feasible (n p q r : ℕ) : Prop :=
  p + q + r + 2 = n ∨ p + q + r + 1 = n ∨ (p + q + r = n ∧ 1 ≤ p ∧ 1 ≤ q ∧ 1 ≤ r)

/-- `c = 6, -3, 4, 3, 0, -5` for `n ≡ 0, …, 5 (mod 6)`. -/
def c (n : ℕ) : ℤ :=
  if n % 6 = 0 then 6 else if n % 6 = 1 then -3 else if n % 6 = 2 then 4
  else if n % 6 = 3 then 3 else if n % 6 = 4 then 0 else -5

/-! ## Excluded sets -/

def E1 (n p : ℕ) : ℕ := ((D n).filter (fun x => n ≤ x.1 + p)).card
def E2 (n p : ℕ) : ℕ := ((D n).filter (fun x => n ≤ x.2.1 + p)).card
def E3 (n p : ℕ) : ℕ := ((D n).filter (fun x => n ≤ x.2.2 + p)).card

/-- `E0 x = Σ_{k ≤ x} (k - 1 - [k even])`, the main term. -/
def E0 : ℕ → ℕ
  | 0 => 0
  | x + 1 => E0 x + (x - (if (x + 1) % 2 = 0 then 1 else 0))

theorem two_E0 (x : ℕ) : 2 * (E0 x : ℤ) = (x : ℤ) * x - 2 * x + (x : ℤ) % 2 := by
  induction x with
  | zero => simp [E0]
  | succ x ih =>
    simp only [E0]
    split_ifs with h
    · have hx : 1 ≤ x := by omega
      push_cast [Nat.cast_sub hx]
      have : ((x : ℤ) + 1) * (x + 1) = x * x + 2 * x + 1 := by ring
      omega
    · push_cast
      have : ((x : ℤ) + 1) * (x + 1) = x * x + 2 * x + 1 := by ring
      omega

/-- Exact value of `E1`: main term, minus 2 for each `k ≤ p` with `2k ≥ n+1`,
plus 2 if `k = 2n/3 ≤ p`. -/
def F (n p : ℕ) : ℤ :=
  E0 p - 2 * max 0 ((p : ℤ) - (n / 2 : ℕ)) + (if 3 ∣ n ∧ 2 * n ≤ 3 * p then 2 else 0)

/-- Second coordinates for fixed first coordinate `u`. -/
def V (n u : ℕ) : Finset ℕ :=
  (Icc 1 n).filter (fun v => u + v + 1 ≤ n ∧ v ≠ u ∧ n - u - v ≠ u ∧ n - u - v ≠ v)

theorem fiber (n u : ℕ) (hu : 1 ≤ u) : ((D n).filter (fun x => x.1 = u)).card = (V n u).card := by
  apply Finset.card_nbij' (fun x => x.2.1) (fun v => (u, v, n - u - v))
  · rintro ⟨a, b, e⟩ hx
    simp [D, V] at hx ⊢
    omega
  · intro v hv
    simp [D, V] at hv ⊢
    omega
  · rintro ⟨a, b, e⟩ hx
    simp only [mem_coe, mem_filter, D, mem_product, mem_Icc] at hx
    obtain ⟨⟨_, hs, _⟩, hau⟩ := hx
    subst hau
    show (a, b, n - a - b) = (a, b, e)
    rw [show n - a - b = e by omega]
  · intro v _
    rfl

theorem card_split {α : Type*} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter (fun a => ¬ p a)).card = s.card := by
  classical
  have h := card_union_of_disjoint (disjoint_filter.mpr fun x _ h1 h2 => h2 h1 :
    Disjoint (s.filter p) (s.filter (fun a => ¬ p a)))
  rw [← h]
  congr 1
  ext x
  simp only [mem_union, mem_filter]
  tauto

/-- The count `g` for fixed `u = n - k`. -/
theorem V_card (n u : ℕ) (hu : 1 ≤ u) (hun : u + 1 ≤ n) :
    ((V n u).card : ℤ) = ((n - u : ℕ) : ℤ) - 1 - (if (n - u) % 2 = 0 then 1 else 0)
      - (if n + 1 ≤ 2 * (n - u) then 2 else 0) + (if 3 * u = n then 2 else 0) := by
  have hbase : ((Icc 1 n).filter (fun v => u + v + 1 ≤ n)) = Icc 1 (n - u - 1) := by
    ext v; simp only [mem_filter, mem_Icc]; omega
  have hV : V n u = ((Icc 1 n).filter (fun v => u + v + 1 ≤ n)).filter
      (fun v => v ≠ u ∧ n - u - v ≠ u ∧ n - u - v ≠ v) := by
    ext v; simp only [V, mem_filter]; tauto
  have hsplit := card_split ((Icc 1 n).filter (fun v => u + v + 1 ≤ n))
      (fun v => v ≠ u ∧ n - u - v ≠ u ∧ n - u - v ≠ v)
  rw [hbase, Nat.card_Icc] at hsplit
  rw [hV, hbase]
  set B := (Icc 1 (n - u - 1)).filter (fun v => ¬ (v ≠ u ∧ n - u - v ≠ u ∧ n - u - v ≠ v))
  have hB : (B.card : ℤ) = (if (n - u) % 2 = 0 then 1 else 0)
      + (if n + 1 ≤ 2 * (n - u) then 2 else 0) - (if 3 * u = n then 2 else 0) := by
    by_cases h3 : 3 * u = n
    · have : B = {u} := by
        ext v; simp only [B, mem_filter, mem_Icc, mem_singleton]; omega
      rw [this, card_singleton]
      split_ifs <;> omega
    · by_cases he : (n - u) % 2 = 0 <;> by_cases hb : n + 1 ≤ 2 * (n - u) <;>
        simp only [he, hb, h3, ite_true, ite_false]
      · have : B = {(n - u) / 2, u, n - 2 * u} := by
          ext v; simp only [B, mem_filter, mem_Icc, mem_insert, mem_singleton]; omega
        rw [this, card_insert_of_notMem (by simp only [mem_insert, mem_singleton]; omega),
          card_pair (by omega)]
        norm_num
      · have : B = {(n - u) / 2} := by
          ext v; simp only [B, mem_filter, mem_Icc, mem_singleton]; omega
        rw [this, card_singleton]; norm_num
      · have : B = {u, n - 2 * u} := by
          ext v; simp only [B, mem_filter, mem_Icc, mem_insert, mem_singleton]; omega
        rw [this, card_pair (by omega)]; norm_num
      · have : B = ∅ := by
          ext v; simp only [B, mem_filter, mem_Icc, notMem_empty, iff_false]; omega
        rw [this, card_empty]; norm_num
  have : ((n - u - 1 + 1 - 1 : ℕ) : ℤ) = ((n - u : ℕ) : ℤ) - 1 := by omega
  omega

/-! ## `E1` by induction on `p` -/

theorem E1_zero (n : ℕ) : E1 n 0 = 0 := by
  rw [E1, card_eq_zero, filter_eq_empty_iff]
  rintro ⟨a, b, e⟩ hx
  simp only [D, mem_filter, mem_product, mem_Icc] at hx
  omega

theorem E1_succ (n p : ℕ) (hp : p + 2 ≤ n) :
    E1 n (p + 1) = E1 n p + (V n (n - (p + 1))).card := by
  rw [E1, E1, ← fiber n _ (by omega)]
  rw [← card_union_of_disjoint]
  · congr 1
    ext ⟨a, b, e⟩
    simp only [mem_filter, mem_union]
    constructor
    · rintro ⟨hx, h⟩
      by_cases h' : n ≤ a + p
      · exact Or.inl ⟨hx, h'⟩
      · exact Or.inr ⟨hx, by omega⟩
    · rintro (⟨hx, h⟩ | ⟨hx, h⟩) <;> exact ⟨hx, by omega⟩
  · rw [disjoint_filter]
    intro x _ h1 h2
    omega

theorem E1_eq (n p : ℕ) (hn : 3 ≤ n) (hp : p + 1 ≤ n) : (E1 n p : ℤ) = F n p := by
  induction p with
  | zero => simp [E1_zero, F, E0]; omega
  | succ p ih =>
    rw [E1_succ n p (by omega)]
    push_cast
    rw [ih (by omega), V_card n _ (by omega) (by omega)]
    simp only [F, E0]
    have hk : n - (n - (p + 1)) = p + 1 := by omega
    rw [hk]
    split_ifs <;> push_cast <;> omega

/-! ## Symmetry and the decomposition -/

theorem E2_eq (n p : ℕ) : E2 n p = E1 n p := by
  apply Finset.card_nbij' (fun x => (x.2.1, x.1, x.2.2)) (fun x => (x.2.1, x.1, x.2.2))
  · rintro ⟨a, b, e⟩ hx
    simp only [D, mem_coe, mem_filter, mem_product, mem_Icc] at hx ⊢
    omega
  · rintro ⟨a, b, e⟩ hx
    simp only [D, mem_coe, mem_filter, mem_product, mem_Icc] at hx ⊢
    omega
  · rintro ⟨a, b, e⟩ _; rfl
  · rintro ⟨a, b, e⟩ _; rfl

theorem E3_eq (n p : ℕ) : E3 n p = E1 n p := by
  apply Finset.card_nbij' (fun x => (x.2.2, x.2.1, x.1)) (fun x => (x.2.2, x.2.1, x.1))
  · rintro ⟨a, b, e⟩ hx
    simp only [D, mem_coe, mem_filter, mem_product, mem_Icc] at hx ⊢
    omega
  · rintro ⟨a, b, e⟩ hx
    simp only [D, mem_coe, mem_filter, mem_product, mem_Icc] at hx ⊢
    omega
  · rintro ⟨a, b, e⟩ _; rfl
  · rintro ⟨a, b, e⟩ _; rfl

theorem decomp (n p q r : ℕ) (h1 : p + q + 1 ≤ n) (h2 : p + r + 1 ≤ n) (h3 : q + r + 1 ≤ n) :
    N n p q r + E1 n p + E2 n q + E3 n r = (D n).card := by
  have s1 := card_split (D n) (fun x => n ≤ x.1 + p)
  have s2 := card_split ((D n).filter (fun x => ¬ n ≤ x.1 + p)) (fun x => n ≤ x.2.1 + q)
  have s3 := card_split (((D n).filter (fun x => ¬ n ≤ x.1 + p)).filter
    (fun x => ¬ n ≤ x.2.1 + q)) (fun x => n ≤ x.2.2 + r)
  have e2 : ((D n).filter (fun x => ¬ n ≤ x.1 + p)).filter (fun x => n ≤ x.2.1 + q) =
      (D n).filter (fun x => n ≤ x.2.1 + q) := by
    ext ⟨a, b, e⟩
    simp only [D, mem_filter, mem_product, mem_Icc]
    constructor <;> intro h <;> omega
  have e3 : (((D n).filter (fun x => ¬ n ≤ x.1 + p)).filter (fun x => ¬ n ≤ x.2.1 + q)).filter
      (fun x => n ≤ x.2.2 + r) = (D n).filter (fun x => n ≤ x.2.2 + r) := by
    ext ⟨a, b, e⟩
    simp only [D, mem_filter, mem_product, mem_Icc]
    constructor <;> intro h <;> omega
  have e4 : (((D n).filter (fun x => ¬ n ≤ x.1 + p)).filter (fun x => ¬ n ≤ x.2.1 + q)).filter
      (fun x => ¬ n ≤ x.2.2 + r) =
      (D n).filter (fun x => x.1 + p + 1 ≤ n ∧ x.2.1 + q + 1 ≤ n ∧ x.2.2 + r + 1 ≤ n) := by
    ext ⟨a, b, e⟩
    simp only [D, mem_filter, mem_product, mem_Icc]
    constructor <;> intro h <;> omega
  rw [e2] at s2
  rw [e3, e4] at s3
  simp only [N, E1, E2, E3]
  omega

theorem D_card (n : ℕ) (hn : 1 ≤ n) : (D n).card = E1 n (n - 1) := by
  rw [E1, filter_true_of_mem]
  rintro ⟨a, b, e⟩ hx
  simp only [D, mem_filter, mem_product, mem_Icc] at hx
  omega

/-! ## Arithmetic -/

/-- Balanced value `(3-ρ) E0 t + ρ E0 (t+1)` with `n - 2 = 3 t + ρ`. -/
def Bal (n : ℕ) : ℤ := (3 - ((n - 2) % 3 : ℕ)) * (E0 ((n - 2) / 3) : ℤ)
  + ((n - 2) % 3 : ℕ) * (E0 ((n - 2) / 3 + 1) : ℤ)

theorem sq_facts (d : ℤ) : 0 ≤ d * d - d ∧ ((0 ≤ d ∧ d ≤ 1) ∨ 2 ≤ d * d - d) := by
  rcases le_or_gt d (-1) with h | h
  · exact ⟨by nlinarith, Or.inr (by nlinarith)⟩
  · rcases le_or_gt d 1 with h' | h'
    · exact ⟨by nlinarith, Or.inl ⟨by omega, h'⟩⟩
    · exact ⟨by nlinarith, Or.inr (by nlinarith)⟩

/-- Parity bookkeeping behind the discrete convexity of `E0`. -/
theorem sq_cases (d : ℤ) : d = 0 ∨ d = 1 ∨ 2 ≤ d * d - d := by
  rcases le_or_gt d (-1) with h | h
  · right; right; nlinarith
  · rcases le_or_gt d 1 with h' | h'
    · omega
    · right; right; nlinarith

theorem phi (T d1 d2 d3 : ℤ) (ρ : ℕ) (hρ : ρ < 3) (hsum : d1 + d2 + d3 = ρ) :
    (3 - (ρ : ℤ)) * (T % 2) + ρ * ((T + 1) % 2) ≤
      (d1 * d1 - d1) + (d2 * d2 - d2) + (d3 * d3 - d3)
        + (T + d1) % 2 + (T + d2) % 2 + (T + d3) % 2 := by
  have g1 := (sq_facts d1).1; have g2 := (sq_facts d2).1; have g3 := (sq_facts d3).1
  have hT : T % 2 = 0 ∨ T % 2 = 1 := by omega
  rcases sq_cases d1 with rfl | rfl | h1 <;> rcases sq_cases d2 with rfl | rfl | h2 <;>
    rcases sq_cases d3 with rfl | rfl | h3 <;> rcases hT with hT | hT <;>
    interval_cases ρ <;> omega

/-- Discrete convexity of `E0`: the balanced triple minimizes `E0 p + E0 q + E0 r`. -/
theorem convex (n p q r : ℕ) (hn : 3 ≤ n) (hs : p + q + r + 2 = n) :
    Bal n ≤ E0 p + E0 q + E0 r := by
  have hp := two_E0 p; have hq := two_E0 q; have hr := two_E0 r
  obtain ⟨t, ρ, hdec, hρ3, ht, hρ⟩ : ∃ t ρ : ℕ, n - 2 = 3 * t + ρ ∧ ρ < 3 ∧
      (n - 2) / 3 = t ∧ (n - 2) % 3 = ρ := ⟨(n - 2) / 3, (n - 2) % 3, by omega, by omega, rfl, rfl⟩
  have htt := two_E0 t; have ht1 := two_E0 (t + 1)
  simp only [Bal, ht, hρ]
  obtain ⟨d1, hd1⟩ : ∃ d : ℤ, (p : ℤ) = t + d := ⟨p - t, by ring⟩
  obtain ⟨d2, hd2⟩ : ∃ d : ℤ, (q : ℤ) = t + d := ⟨q - t, by ring⟩
  obtain ⟨d3, hd3⟩ : ∃ d : ℤ, (r : ℤ) = t + d := ⟨r - t, by ring⟩
  have hsum : d1 + d2 + d3 = ρ := by omega
  rw [hd1] at hp; rw [hd2] at hq; rw [hd3] at hr
  push_cast at ht1
  have key : ((t : ℤ) + d1) * (t + d1) + (t + d2) * (t + d2) + (t + d3) * (t + d3)
      = 3 * ((t : ℤ) * t) + 2 * t * ρ + (d1 * d1 + d2 * d2 + d3 * d3) := by
    linear_combination (2 * (t : ℤ)) * hsum
  have ht1' : ((t : ℤ) + 1) * (t + 1) = t * t + 2 * t + 1 := by ring
  have ph := phi t d1 d2 d3 ρ hρ3 hsum
  interval_cases ρ <;> simp only [Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero] at * <;> linarith

theorem big_arith (P Q R H T A B C X Y : ℤ) (ρ : ℕ) (hρ : ρ < 3)
    (hS : P + Q + R = 3 * T + ρ) (hT : 2 ≤ T) (hP : H + 1 ≤ P) (hH : 3 * T + ρ + 1 ≤ 2 * H)
    (hQ : 0 ≤ Q) (hR : 0 ≤ R)
    (hA : P * P - 2 * P ≤ 2 * A) (hB : Q * Q - 2 * Q ≤ 2 * B) (hC : R * R - 2 * R ≤ 2 * C)
    (hX : 2 * X ≤ T * T - 2 * T + 1) (hY : 2 * Y ≤ T * T) :
    (3 - (ρ : ℤ)) * X + ρ * Y ≤ A - 2 * (P - H) + B + C := by
  have h1 : (0 : ℤ) ≤ (P - H - 1) * (3 * (P + H + 1) - 2 * (3 * T + ρ) - 8) :=
    mul_nonneg (by linarith) (by linarith)
  have h2 : (0 : ℤ) ≤ (2 * H - 3 * T - ρ - 1) * (6 * H - 3 * T - ρ + 15) :=
    mul_nonneg (by linarith) (by linarith)
  have h3 : (0 : ℤ) ≤ (T - 2) * T := mul_nonneg (by linarith) (by linarith)
  have h4 := sq_nonneg (Q - R)
  interval_cases ρ <;> simp only [Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero] at * <;> nlinarith

/-- The large-coordinate case of Lemma 5, `n ≥ 9`. -/
theorem big (n p q r : ℕ) (hn : 9 ≤ n) (hs : p + q + r + 2 = n) (hp : n / 2 < p) :
    Bal n ≤ (E0 p : ℤ) - 2 * ((p : ℤ) - (n / 2 : ℕ)) + E0 q + E0 r := by
  have hp2 := two_E0 p; have hq2 := two_E0 q; have hr2 := two_E0 r
  obtain ⟨t, ρ, hdec, hρ3, ht, hρ⟩ : ∃ t ρ : ℕ, n - 2 = 3 * t + ρ ∧ ρ < 3 ∧
      (n - 2) / 3 = t ∧ (n - 2) % 3 = ρ := ⟨(n - 2) / 3, (n - 2) % 3, by omega, by omega, rfl, rfl⟩
  have htt := two_E0 t; have ht1 := two_E0 (t + 1)
  push_cast at ht1
  simp only [Bal, ht, hρ]
  apply big_arith p q r (n / 2 : ℕ) t (E0 p) (E0 q) (E0 r) (E0 t) (E0 (t + 1)) ρ hρ3
  · omega
  · omega
  · omega
  · omega
  · positivity
  · positivity
  · omega
  · omega
  · omega
  · omega
  · have : ((t : ℤ) + 1) * (t + 1) = t * t + 2 * t + 1 := by ring
    omega

theorem small (n : ℕ) (h1 : 3 ≤ n) (h2 : n ≤ 8) :
    ∀ p ≤ n, ∀ q ≤ n, p + q + 2 ≤ n → Bal n ≤ F n p + F n q + F n (n - 2 - p - q) := by
  interval_cases n <;> decide

theorem F_ge (n p : ℕ) : (E0 p : ℤ) - 2 * max 0 ((p : ℤ) - (n / 2 : ℕ)) ≤ F n p := by
  simp only [F]; split_ifs <;> omega

theorem F_small (n p : ℕ) (hn : 1 ≤ n) (hp : 2 * p ≤ n) : F n p = E0 p := by
  simp only [F]; split_ifs with h
  · omega
  · have : max 0 ((p : ℤ) - (n / 2 : ℕ)) = 0 := by omega
    rw [this]; ring

set_option maxHeartbeats 1000000 in
/-- Lemma 5: for `p + q + r = n - 2` the excluded sets have total size at least `Bal n`. -/
theorem lower (n p q r : ℕ) (hn : 3 ≤ n) (hs : p + q + r + 2 = n) :
    Bal n ≤ F n p + F n q + F n r := by
  by_cases hsmall : n ≤ 8
  · have := small n hn hsmall p (by omega) q (by omega) (by omega)
    have hr : n - 2 - p - q = r := by omega
    rwa [hr] at this
  · push_neg at hsmall
    have gp := F_ge n p; have gq := F_ge n q; have gr := F_ge n r
    by_cases hA : p ≤ n / 2 ∧ q ≤ n / 2 ∧ r ≤ n / 2
    · have cv := convex n p q r hn hs
      have : max 0 ((p : ℤ) - (n / 2 : ℕ)) = 0 := by omega
      have : max 0 ((q : ℤ) - (n / 2 : ℕ)) = 0 := by omega
      have : max 0 ((r : ℤ) - (n / 2 : ℕ)) = 0 := by omega
      linarith
    · -- exactly one coordinate exceeds n/2
      rcases (show n / 2 < p ∨ n / 2 < q ∨ n / 2 < r by omega) with h | h | h
      · have b := big n p q r (by omega) hs h
        have : max 0 ((q : ℤ) - (n / 2 : ℕ)) = 0 := by omega
        have : max 0 ((r : ℤ) - (n / 2 : ℕ)) = 0 := by omega
        have : max 0 ((p : ℤ) - (n / 2 : ℕ)) = (p : ℤ) - (n / 2 : ℕ) := by omega
        linarith
      · have b := big n q p r (by omega) (by omega) h
        have : max 0 ((p : ℤ) - (n / 2 : ℕ)) = 0 := by omega
        have : max 0 ((r : ℤ) - (n / 2 : ℕ)) = 0 := by omega
        have : max 0 ((q : ℤ) - (n / 2 : ℕ)) = (q : ℤ) - (n / 2 : ℕ) := by omega
        linarith
      · have b := big n r q p (by omega) (by omega) h
        have : max 0 ((p : ℤ) - (n / 2 : ℕ)) = 0 := by omega
        have : max 0 ((q : ℤ) - (n / 2 : ℕ)) = 0 := by omega
        have : max 0 ((r : ℤ) - (n / 2 : ℕ)) = (r : ℤ) - (n / 2 : ℕ) := by omega
        linarith

set_option maxHeartbeats 1000000 in
/-- The closed form `3 (T(n) - Bal n) = n^2 - 4n + c n`. -/
theorem closed (n : ℕ) (hn : 3 ≤ n) : 3 * (F n (n - 1) - Bal n) = (n : ℤ) ^ 2 - 4 * n + c n := by
  have hT := two_E0 (n - 1)
  obtain ⟨t, ρ, hdec, hρ3, ht, hρ⟩ : ∃ t ρ : ℕ, n - 2 = 3 * t + ρ ∧ ρ < 3 ∧
      (n - 2) / 3 = t ∧ (n - 2) % 3 = ρ := ⟨(n - 2) / 3, (n - 2) % 3, by omega, by omega, rfl, rfl⟩
  have htt := two_E0 t; have ht1 := two_E0 (t + 1)
  simp only [Bal, F, ht, hρ]
  have hn1 : ((n - 1 : ℕ) : ℤ) = n - 1 := by omega
  rw [hn1] at hT
  push_cast at ht1
  have hnt : (n : ℤ) = 3 * t + ρ + 2 := by omega
  have hsq1 : ((n : ℤ) - 1) * (n - 1) = 9 * ((t : ℤ) * t) + 6 * t * ((ρ : ℤ) + 1) + ((ρ : ℤ) + 1) ^ 2 := by
    rw [hnt]; ring
  have hsq : (n : ℤ) ^ 2 = 9 * ((t : ℤ) * t) + 6 * t * ((ρ : ℤ) + 2) + ((ρ : ℤ) + 2) ^ 2 := by
    rw [hnt]; ring
  have ht1' : ((t : ℤ) + 1) * (t + 1) = t * t + 2 * t + 1 := by ring
  have hmax : max 0 ((n - 1 : ℕ) - (n / 2 : ℕ) : ℤ) = ((n - 1 : ℕ) : ℤ) - (n / 2 : ℕ) := by omega
  rw [hmax, hn1]
  have hdiv : (3 ∣ n ∧ 2 * n ≤ 3 * (n - 1)) ↔ ρ = 1 := by omega
  simp only [hdiv]
  have hh : (2 * (n / 2 : ℕ) : ℤ) = n - (n % 2 : ℕ) := by omega
  have e6 : n % 6 = (3 * (t % 2) + ρ + 2) % 6 := by omega
  have e2 : n % 2 = (t % 2 + ρ) % 2 := by omega
  have q1 : ((n : ℤ) - 1) % 2 = 1 - ((n % 2 : ℕ) : ℤ) := by omega
  have q2 : ((t : ℤ) + 1) % 2 = 1 - ((t % 2 : ℕ) : ℤ) := by omega
  have q3 : (t : ℤ) % 2 = ((t % 2 : ℕ) : ℤ) := by omega
  rw [q1] at hT; rw [q2] at ht1; rw [q3] at htt
  unfold c
  have he : t % 2 = 0 ∨ t % 2 = 1 := by omega
  rcases he with he | he <;> interval_cases ρ <;> rw [he] at e6 e2 htt ht1 <;> norm_num at e6 e2 <;>
    rw [e2] at hT hh <;> simp only [e6] <;> norm_num at hT hh htt ht1 hsq1 hsq ⊢ <;> linarith

/-- **Main theorem (combinatorial core of A400474).** -/
theorem main (n : ℕ) (hn : 3 ≤ n) :
    (∀ p q r, Feasible n p q r → 3 * (N n p q r : ℤ) ≤ (n : ℤ) ^ 2 - 4 * n + c n) ∧
    ∃ p q r, Feasible n p q r ∧ 3 * (N n p q r : ℤ) = (n : ℤ) ^ 2 - 4 * n + c n := by
  have hT : ((D n).card : ℤ) = F n (n - 1) := by
    rw [D_card n (by omega)]; exact E1_eq n (n - 1) hn (by omega)
  constructor
  · intro p q r hf
    -- shrink to integer parts with sum n - 2
    obtain ⟨p', q', r', hp', hq', hr', hs'⟩ : ∃ p' q' r', p' ≤ p ∧ q' ≤ q ∧ r' ≤ r ∧
        p' + q' + r' + 2 = n := by
      unfold Feasible at hf
      refine ⟨min p (n - 2), min q (n - 2 - min p (n - 2)),
        n - 2 - min p (n - 2) - min q (n - 2 - min p (n - 2)), ?_, ?_, ?_, ?_⟩ <;> omega
    have hmono : N n p q r ≤ N n p' q' r' := by
      apply card_le_card
      apply monotone_filter_right
      intro x _ h
      omega
    have hd := decomp n p' q' r' (by omega) (by omega) (by omega)
    rw [E2_eq, E3_eq] at hd
    have l := lower n p' q' r' hn hs'
    rw [← E1_eq n p' hn (by omega), ← E1_eq n q' hn (by omega), ← E1_eq n r' hn (by omega)] at l
    have cl := closed n hn
    have : (N n p q r : ℤ) ≤ N n p' q' r' := by exact_mod_cast hmono
    have hd' : (N n p' q' r' : ℤ) + E1 n p' + E1 n q' + E1 n r' = (D n).card := by
      exact_mod_cast hd
    linarith
  · obtain ⟨t, ρ, hdec, hρ3, ht, hρ⟩ : ∃ t ρ : ℕ, n - 2 = 3 * t + ρ ∧ ρ < 3 ∧
        (n - 2) / 3 = t ∧ (n - 2) % 3 = ρ := ⟨(n - 2) / 3, (n - 2) % 3, by omega, by omega, rfl, rfl⟩
    have cl := closed n hn
    simp only [Bal, ht, hρ] at cl
    have att : ∀ p q r, p + q + r + 2 = n → 2 * p ≤ n → 2 * q ≤ n → 2 * r ≤ n →
        (N n p q r : ℤ) = F n (n - 1) - (E0 p + E0 q + E0 r) := by
      intro p q r hs hp hq hr
      have hd := decomp n p q r (by omega) (by omega) (by omega)
      rw [E2_eq, E3_eq] at hd
      have hd' : (N n p q r : ℤ) + E1 n p + E1 n q + E1 n r = (D n).card := by exact_mod_cast hd
      rw [E1_eq n p hn (by omega), E1_eq n q hn (by omega), E1_eq n r hn (by omega),
        F_small n p (by omega) hp, F_small n q (by omega) hq, F_small n r (by omega) hr, hT] at hd'
      linarith
    interval_cases ρ
    · refine ⟨t, t, t, Or.inl (by omega), ?_⟩
      rw [att t t t (by omega) (by omega) (by omega) (by omega)]
      push_cast at cl; linarith
    · refine ⟨t, t, t + 1, Or.inl (by omega), ?_⟩
      rw [att t t (t + 1) (by omega) (by omega) (by omega) (by omega)]
      push_cast at cl; linarith
    · refine ⟨t, t + 1, t + 1, Or.inl (by omega), ?_⟩
      rw [att t (t + 1) (t + 1) (by omega) (by omega) (by omega) (by omega)]
      push_cast at cl; linarith

end A400474

#print axioms A400474.main


/-!
# A400474, Lemma 1 without topology (Opus C)

Points of the plane are complex numbers.  For an interior point `P = λA + μB + νC`
(`λ, μ, ν > 0`, `λ + μ + ν = 1`) of a positively oriented triangle (`S = cr (B-A) (C-A) > 0`):

* `cot ∠BPC = dt (B-P) (C-P) / cr (B-P) (C-P)` and `cr (B-P) (C-P) = λ S`;
* the identity `λ S (cot A - cot ∠BPC) = a²μν + b²νλ + c²λμ` (`key`), whose right side is
  positive;
* hence `∠BPC > A`, `∠BPC < π`, the three angles at `P` sum to `2π`, the angles determine
  `P`, and every admissible triple of angles is attained (explicit barycentric weights
  `∝ 1 / (cot A - cot x)`).
-/

open Complex

namespace A400474G

/-- Cross product and dot product in `ℂ = ℝ²`. -/
def cr (u v : ℂ) : ℝ := u.re * v.im - u.im * v.re
def dt (u v : ℂ) : ℝ := u.re * v.re + u.im * v.im

theorem ne_zero_of_cr {u v : ℂ} (h : 0 < cr u v) : u ≠ 0 ∧ v ≠ 0 := by
  constructor <;> rintro rfl <;> simp [cr] at h

theorem div_re' (u v : ℂ) : (v / u).re = dt u v / Complex.normSq u := by
  simp [Complex.div_re, dt]; ring

theorem div_im' (u v : ℂ) : (v / u).im = cr u v / Complex.normSq u := by
  simp [Complex.div_im, cr]; ring

theorem arg_mem {w : ℂ} (h : 0 < w.im) : 0 < arg w ∧ arg w < Real.pi := by
  have hw : w ≠ 0 := by rintro rfl; simp at h
  have hs : 0 < Real.sin (arg w) := by
    rw [sin_arg]; exact div_pos h (norm_pos_iff.2 hw)
  have h1 := neg_pi_lt_arg w
  have h2 := arg_le_pi w
  constructor
  · by_contra hc; push_neg at hc
    have := Real.sin_nonpos_of_nonpos_of_neg_pi_le hc h1.le
    linarith
  · rcases h2.lt_or_eq with h2 | h2
    · exact h2
    · rw [h2, Real.sin_pi] at hs; exact absurd hs (lt_irrefl _)

/-- The unoriented angle from `u` to `v` when the turn is positive. -/
theorem angle_arg {u v : ℂ} (h : 0 < cr u v) :
    InnerProductGeometry.angle u v = arg (v / u) := by
  obtain ⟨hu, hv⟩ := ne_zero_of_cr h
  have hpos : 0 < (v / u).im := by
    rw [div_im']; exact div_pos h (Complex.normSq_pos.2 hu)
  rw [Complex.angle_eq_abs_arg hu hv, show u / v = (v / u)⁻¹ by rw [inv_div], Complex.arg_inv]
  have hne : arg (v / u) ≠ Real.pi := fun e => by
    have := (Complex.arg_eq_pi_iff.1 e).2; linarith
  rw [if_neg hne, abs_neg, abs_of_pos (arg_mem hpos).1]

theorem angle_mem {u v : ℂ} (h : 0 < cr u v) :
    0 < InnerProductGeometry.angle u v ∧ InnerProductGeometry.angle u v < Real.pi := by
  rw [angle_arg h]
  obtain ⟨hu, _⟩ := ne_zero_of_cr h
  exact arg_mem (by rw [div_im']; exact div_pos h (Complex.normSq_pos.2 hu))

theorem cot_angle {u v : ℂ} (h : 0 < cr u v) :
    Real.cot (InnerProductGeometry.angle u v) = dt u v / cr u v := by
  obtain ⟨hu, _⟩ := ne_zero_of_cr h
  have hpos : 0 < (v / u).im := by
    rw [div_im']; exact div_pos h (Complex.normSq_pos.2 hu)
  have hw : v / u ≠ 0 := by rintro e; rw [e] at hpos; simp at hpos
  rw [angle_arg h, Real.cot_eq_cos_div_sin, cos_arg hw, sin_arg, div_re', div_im']
  have h1 : (0 : ℝ) < ‖v / u‖ := norm_pos_iff.2 hw
  have h2 : 0 < Complex.normSq u := Complex.normSq_pos.2 hu
  field_simp

/-- `cot` is strictly decreasing on `(0, π)`. -/
theorem cot_lt_cot {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < Real.pi) :
    Real.cot b < Real.cot a := by
  have hsa : 0 < Real.sin a := Real.sin_pos_of_pos_of_lt_pi ha (by linarith)
  have hsb : 0 < Real.sin b := Real.sin_pos_of_pos_of_lt_pi (by linarith) hb
  have hsd : 0 < Real.sin (b - a) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  rw [Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, div_lt_div_iff₀ hsb hsa]
  rw [Real.sin_sub] at hsd
  linarith

theorem cot_inj {a b : ℝ} (ha : 0 < a) (ha' : a < Real.pi) (hb : 0 < b) (hb' : b < Real.pi)
    (h : Real.cot a = Real.cot b) : a = b := by
  rcases lt_trichotomy a b with hab | hab | hab
  · exact absurd h (cot_lt_cot ha hab hb').ne'
  · exact hab
  · exact absurd h (cot_lt_cot hb hab ha').ne

/-! ## The triangle and its interior -/

/-- Barycentric point. -/
def bary (A B C : ℂ) (l m k : ℝ) : ℂ := (l : ℂ) * A + (m : ℂ) * B + (k : ℂ) * C

theorem cr_bary (A B C : ℂ) (l m k : ℝ) (hs : l + m + k = 1) :
    cr (B - bary A B C l m k) (C - bary A B C l m k) = l * cr (B - A) (C - A) := by
  have : l = 1 - m - k := by linarith
  subst this
  simp only [cr, bary, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- **The key identity.** -/
theorem key (A B C : ℂ) (l m k : ℝ) (hs : l + m + k = 1) :
    cr (B - bary A B C l m k) (C - bary A B C l m k) * dt (B - A) (C - A) -
      cr (B - A) (C - A) * dt (B - bary A B C l m k) (C - bary A B C l m k) =
    cr (B - A) (C - A) * (Complex.normSq (C - B) * m * k + Complex.normSq (A - C) * k * l +
      Complex.normSq (B - A) * l * m) := by
  have : l = 1 - m - k := by linarith
  subst this
  simp only [cr, dt, bary, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.normSq_apply]
  ring

theorem bary_rot (A B C : ℂ) (l m k : ℝ) : bary B C A m k l = bary A B C l m k := by
  simp only [bary]; ring

theorem cr_rot (A B C : ℂ) : cr (C - B) (A - B) = cr (B - A) (C - A) := by
  simp only [cr, Complex.sub_re, Complex.sub_im]; ring

theorem normSq_pos_of_cr {A B C : ℂ} (hS : 0 < cr (B - A) (C - A)) :
    0 < Complex.normSq (C - B) := by
  have : C - B ≠ 0 := by
    intro h; have : C = B := sub_eq_zero.1 h; subst this
    simp [cr] at hS; nlinarith [hS]
  exact Complex.normSq_pos.2 this

section Tri
variable {A B C : ℂ} (hS : 0 < cr (B - A) (C - A))

/-- The weighted sum `a²μν + b²νλ + c²λμ`. -/
def Kf (A B C : ℂ) (l m k : ℝ) : ℝ :=
  Complex.normSq (C - B) * m * k + Complex.normSq (A - C) * k * l + Complex.normSq (B - A) * l * m

include hS

theorem cot_A : Real.cot (InnerProductGeometry.angle (B - A) (C - A)) =
    dt (B - A) (C - A) / cr (B - A) (C - A) := cot_angle hS

/-- `cot A - cot ∠BPC = K / (λ S)`. -/
theorem dcot (l m k : ℝ) (hl : 0 < l) (hs : l + m + k = 1) :
    Real.cot (InnerProductGeometry.angle (B - A) (C - A)) -
      Real.cot (InnerProductGeometry.angle (B - bary A B C l m k) (C - bary A B C l m k)) =
    Kf A B C l m k / (l * cr (B - A) (C - A)) := by
  have hP : 0 < cr (B - bary A B C l m k) (C - bary A B C l m k) := by
    rw [cr_bary A B C l m k hs]; exact mul_pos hl hS
  rw [cot_angle hS, cot_angle hP, cr_bary A B C l m k hs]
  have hk := key A B C l m k hs
  rw [cr_bary A B C l m k hs] at hk
  have h2 : l * dt (B - A) (C - A) - dt (B - bary A B C l m k) (C - bary A B C l m k) =
      Kf A B C l m k := by
    apply mul_left_cancel₀ hS.ne'
    unfold Kf; linear_combination hk
  rw [← h2]
  field_simp
  try ring

theorem Kf_pos (l m k : ℝ) (hl : 0 < l) (hm : 0 < m) (hk : 0 < k) : 0 < Kf A B C l m k := by
  have h1 := normSq_pos_of_cr hS
  have h2 : 0 < Complex.normSq (A - C) :=
    normSq_pos_of_cr (A := B) (B := C) (C := A) (by rw [cr_rot A B C]; exact hS)
  have h3 : 0 < Complex.normSq (B - A) :=
    normSq_pos_of_cr (A := C) (B := A) (C := B) (by rw [cr_rot B C A, cr_rot A B C]; exact hS)
  unfold Kf; positivity

end Tri

theorem lt_of_cot_lt {a b : ℝ} (ha : 0 < a) (ha' : a < Real.pi) (hb : 0 < b) (hb' : b < Real.pi)
    (h : Real.cot a < Real.cot b) : b < a := by
  by_contra hc; push_neg at hc
  rcases hc.lt_or_eq with hc | hc
  · have := cot_lt_cot ha hc hb'
    linarith
  · subst hc; exact lt_irrefl _ h

section Tri2
variable {A B C : ℂ} (hS : 0 < cr (B - A) (C - A)) {l m k : ℝ} (hl : 0 < l) (hm : 0 < m)
  (hk : 0 < k) (hs : l + m + k = 1)
include hS hl hm hk hs

theorem hS2 : 0 < cr (C - B) (A - B) := by rw [cr_rot]; exact hS
theorem hS3 : 0 < cr (A - C) (B - C) := by rw [cr_rot B C A, cr_rot A B C]; exact hS

theorem Kf_rot : Kf B C A m k l = Kf A B C l m k := by unfold Kf; ring

/-- The three angles at an interior point and the inequalities of `𝒯`. -/
theorem phi_mem :
    let P := bary A B C l m k
    InnerProductGeometry.angle (B - A) (C - A) < InnerProductGeometry.angle (B - P) (C - P) ∧
    InnerProductGeometry.angle (B - P) (C - P) < Real.pi := by
  intro P
  have hP : 0 < cr (B - P) (C - P) := by
    show 0 < cr (B - bary A B C l m k) (C - bary A B C l m k)
    rw [cr_bary A B C l m k hs]; exact mul_pos hl hS
  have hA := angle_mem hS
  have hθ := angle_mem hP
  refine ⟨?_, hθ.2⟩
  have hd := dcot hS l m k hl hs
  have hK := Kf_pos hS l m k hl hm hk
  have : Real.cot (InnerProductGeometry.angle (B - P) (C - P)) <
      Real.cot (InnerProductGeometry.angle (B - A) (C - A)) := by
    have : 0 < Kf A B C l m k / (l * cr (B - A) (C - A)) := div_pos hK (mul_pos hl hS)
    show _ < _; linarith
  exact lt_of_cot_lt hθ.1 hθ.2 hA.1 hA.2 this

theorem angle_sum :
    let P := bary A B C l m k
    InnerProductGeometry.angle (B - P) (C - P) + InnerProductGeometry.angle (C - P) (A - P) +
      InnerProductGeometry.angle (A - P) (B - P) = 2 * Real.pi := by
  intro P
  have h1 : 0 < cr (B - P) (C - P) := by
    show 0 < cr (B - bary A B C l m k) (C - bary A B C l m k)
    rw [cr_bary A B C l m k hs]; exact mul_pos hl hS
  have h2 : 0 < cr (C - P) (A - P) := by
    show 0 < cr (C - bary A B C l m k) (A - bary A B C l m k)
    rw [← bary_rot, cr_bary B C A m k l (by linarith)]; exact mul_pos hm (hS2 hS hl hm hk hs)
  have h3 : 0 < cr (A - P) (B - P) := by
    show 0 < cr (A - bary A B C l m k) (B - bary A B C l m k)
    rw [← bary_rot, ← bary_rot, cr_bary C A B k l m (by linarith)]
    exact mul_pos hk (hS3 hS hl hm hk hs)
  rw [angle_arg h1, angle_arg h2, angle_arg h3]
  obtain ⟨hb, hc⟩ := ne_zero_of_cr h1
  obtain ⟨_, ha⟩ := ne_zero_of_cr h2
  have hw1 : (C - P) / (B - P) ≠ 0 := div_ne_zero hc hb
  have hw2 : (A - P) / (C - P) ≠ 0 := div_ne_zero ha hc
  have hw3 : (B - P) / (A - P) ≠ 0 := div_ne_zero hb ha
  have hprod : (C - P) / (B - P) * ((A - P) / (C - P)) * ((B - P) / (A - P)) = 1 := by
    field_simp
  have hang : ((arg ((C - P) / (B - P)) + arg ((A - P) / (C - P)) + arg ((B - P) / (A - P)) : ℝ) :
      Real.Angle) = 0 := by
    rw [Real.Angle.coe_add, Real.Angle.coe_add, ← arg_mul_coe_angle hw1 hw2,
      ← arg_mul_coe_angle (mul_ne_zero hw1 hw2) hw3, hprod, arg_one, Real.Angle.coe_zero]
  obtain ⟨N, hN⟩ := Real.Angle.coe_eq_zero_iff.1 hang
  rw [zsmul_eq_mul] at hN
  have a1 := arg_mem (show 0 < ((C - P) / (B - P)).im by
    rw [div_im']; exact div_pos h1 (Complex.normSq_pos.2 hb))
  have a2 := arg_mem (show 0 < ((A - P) / (C - P)).im by
    rw [div_im']; exact div_pos h2 (Complex.normSq_pos.2 hc))
  have a3 := arg_mem (show 0 < ((B - P) / (A - P)).im by
    rw [div_im']; exact div_pos h3 (Complex.normSq_pos.2 ha))
  have hpi := Real.pi_pos
  have hN0 : (0 : ℝ) < N := by nlinarith
  have hN2 : (N : ℝ) < 2 := by nlinarith
  have hN1 : N = 1 := by
    have : (0 : ℤ) < N := by exact_mod_cast hN0
    have : N < 2 := by exact_mod_cast hN2
    omega
  rw [← hN, hN1]; push_cast; ring

end Tri2

/-! ## The three cotangent relations, injectivity and surjectivity -/

section Tri3
variable {A B C : ℂ} (hS : 0 < cr (B - A) (C - A))
include hS

/-- `d₁ = cot A − cot ∠BPC`, etc.; `λ d₁ = μ d₂ = ν d₃ = K / S`. -/
theorem rel (l m k : ℝ) (hl : 0 < l) (hm : 0 < m) (hk : 0 < k) (hs : l + m + k = 1) :
    let P := bary A B C l m k
    l * (Real.cot (InnerProductGeometry.angle (B - A) (C - A)) -
        Real.cot (InnerProductGeometry.angle (B - P) (C - P))) = Kf A B C l m k / cr (B - A) (C - A) ∧
    m * (Real.cot (InnerProductGeometry.angle (C - B) (A - B)) -
        Real.cot (InnerProductGeometry.angle (C - P) (A - P))) = Kf A B C l m k / cr (B - A) (C - A) ∧
    k * (Real.cot (InnerProductGeometry.angle (A - C) (B - C)) -
        Real.cot (InnerProductGeometry.angle (A - P) (B - P))) = Kf A B C l m k / cr (B - A) (C - A) := by
  intro P
  have hS2' := hS2 hS hl hm hk hs
  have hS3' := hS3 hS hl hm hk hs
  have d1 := dcot hS l m k hl hs
  have d2 := dcot hS2' m k l hm (by linarith)
  have d3 := dcot hS3' k l m hk (by linarith)
  rw [bary_rot] at d2
  rw [bary_rot, bary_rot] at d3
  rw [Kf_rot hS hl hm hk hs, cr_rot] at d2
  rw [show Kf C A B k l m = Kf A B C l m k by unfold Kf; ring, cr_rot B C A, cr_rot A B C] at d3
  refine ⟨?_, ?_, ?_⟩
  · show l * (_ - Real.cot (InnerProductGeometry.angle (B - bary A B C l m k) _)) = _
    rw [d1]; field_simp
  · show m * (_ - Real.cot (InnerProductGeometry.angle (C - bary A B C l m k) _)) = _
    rw [d2]; field_simp
  · show k * (_ - Real.cot (InnerProductGeometry.angle (A - bary A B C l m k) _)) = _
    rw [d3]; field_simp

/-- **Injectivity:** the three angles at an interior point determine its weights. -/
theorem weights_unique (l m k l' m' k' : ℝ) (hl : 0 < l) (hm : 0 < m) (hk : 0 < k)
    (hs : l + m + k = 1) (hl' : 0 < l') (hm' : 0 < m') (hk' : 0 < k') (hs' : l' + m' + k' = 1)
    (h1 : InnerProductGeometry.angle (B - bary A B C l m k) (C - bary A B C l m k) =
      InnerProductGeometry.angle (B - bary A B C l' m' k') (C - bary A B C l' m' k'))
    (h2 : InnerProductGeometry.angle (C - bary A B C l m k) (A - bary A B C l m k) =
      InnerProductGeometry.angle (C - bary A B C l' m' k') (A - bary A B C l' m' k'))
    (h3 : InnerProductGeometry.angle (A - bary A B C l m k) (B - bary A B C l m k) =
      InnerProductGeometry.angle (A - bary A B C l' m' k') (B - bary A B C l' m' k')) :
    l = l' ∧ m = m' ∧ k = k' := by
  obtain ⟨r1, r2, r3⟩ := rel hS l m k hl hm hk hs
  obtain ⟨r1', r2', r3'⟩ := rel hS l' m' k' hl' hm' hk' hs'
  try simp only at r1 r2 r3 r1' r2' r3'
  rw [← h1] at r1'; rw [← h2] at r2'; rw [← h3] at r3'
  set d1 := Real.cot (InnerProductGeometry.angle (B - A) (C - A)) -
    Real.cot (InnerProductGeometry.angle (B - bary A B C l m k) (C - bary A B C l m k))
  set d2 := Real.cot (InnerProductGeometry.angle (C - B) (A - B)) -
    Real.cot (InnerProductGeometry.angle (C - bary A B C l m k) (A - bary A B C l m k))
  set d3 := Real.cot (InnerProductGeometry.angle (A - C) (B - C)) -
    Real.cot (InnerProductGeometry.angle (A - bary A B C l m k) (B - bary A B C l m k))
  set c := Kf A B C l m k / cr (B - A) (C - A)
  set c' := Kf A B C l' m' k' / cr (B - A) (C - A)
  have hc : 0 < c := div_pos (Kf_pos hS l m k hl hm hk) hS
  have hd1 : 0 < d1 := by have := mul_pos hl (show (0:ℝ) < 1 by norm_num); nlinarith [r1]
  have hd1' : d1 ≠ 0 := by
    intro h; rw [h, mul_zero] at r1; linarith
  have hd2' : d2 ≠ 0 := by
    intro h; rw [h, mul_zero] at r2; linarith
  have hd3' : d3 ≠ 0 := by
    intro h; rw [h, mul_zero] at r3; linarith
  have el : l = c / d1 := by field_simp; linarith
  have em : m = c / d2 := by field_simp; linarith
  have ek : k = c / d3 := by field_simp; linarith
  have el' : l' = c' / d1 := by field_simp; linarith
  have em' : m' = c' / d2 := by field_simp; linarith
  have ek' : k' = c' / d3 := by field_simp; linarith
  have hsum : c * (1 / d1 + 1 / d2 + 1 / d3) = c' * (1 / d1 + 1 / d2 + 1 / d3) := by
    have e1 : c * (1 / d1 + 1 / d2 + 1 / d3) = l + m + k := by rw [el, em, ek]; ring
    have e2 : c' * (1 / d1 + 1 / d2 + 1 / d3) = l' + m' + k' := by rw [el', em', ek']; ring
    rw [e1, e2, hs, hs']
  have hne : (1 / d1 + 1 / d2 + 1 / d3) ≠ 0 := by
    intro h; rw [h, mul_zero] at hsum
    have : c * (1 / d1 + 1 / d2 + 1 / d3) = l + m + k := by rw [el, em, ek]; ring
    rw [h, mul_zero, hs] at this; norm_num at this
  have hcc : c = c' := mul_right_cancel₀ hne hsum
  refine ⟨?_, ?_, ?_⟩
  · rw [el, el', hcc]
  · rw [em, em', hcc]
  · rw [ek, ek', hcc]

/-- **Surjectivity:** the explicit point with weights `∝ 1 / (cot A − cot x)`. -/
theorem surj (x y z : ℝ)
    (hx : InnerProductGeometry.angle (B - A) (C - A) < x) (hx' : x < Real.pi)
    (hy : InnerProductGeometry.angle (C - B) (A - B) < y) (hy' : y < Real.pi)
    (hz : InnerProductGeometry.angle (A - C) (B - C) < z) (hz' : z < Real.pi)
    (hsum : x + y + z = 2 * Real.pi) :
    ∃ l m k : ℝ, 0 < l ∧ 0 < m ∧ 0 < k ∧ l + m + k = 1 ∧
      InnerProductGeometry.angle (B - bary A B C l m k) (C - bary A B C l m k) = x ∧
      InnerProductGeometry.angle (C - bary A B C l m k) (A - bary A B C l m k) = y ∧
      InnerProductGeometry.angle (A - bary A B C l m k) (B - bary A B C l m k) = z := by
  have hS2' : 0 < cr (C - B) (A - B) := by rw [cr_rot]; exact hS
  have hS3' : 0 < cr (A - C) (B - C) := by rw [cr_rot B C A, cr_rot A B C]; exact hS
  have hA := angle_mem hS
  have hB := angle_mem hS2'
  have hC := angle_mem hS3'
  obtain ⟨d1, hd1e⟩ : ∃ d, d = Real.cot (InnerProductGeometry.angle (B - A) (C - A)) - Real.cot x :=
    ⟨_, rfl⟩
  obtain ⟨d2, hd2e⟩ : ∃ d, d = Real.cot (InnerProductGeometry.angle (C - B) (A - B)) - Real.cot y :=
    ⟨_, rfl⟩
  obtain ⟨d3, hd3e⟩ : ∃ d, d = Real.cot (InnerProductGeometry.angle (A - C) (B - C)) - Real.cot z :=
    ⟨_, rfl⟩
  have hd1 : 0 < d1 := by have := cot_lt_cot hA.1 hx hx'; rw [hd1e]; linarith
  have hd2 : 0 < d2 := by have := cot_lt_cot hB.1 hy hy'; rw [hd2e]; linarith
  have hd3 : 0 < d3 := by have := cot_lt_cot hC.1 hz hz'; rw [hd3e]; linarith
  obtain ⟨sg, hsge⟩ : ∃ s : ℝ, s = 1 / d1 + 1 / d2 + 1 / d3 := ⟨_, rfl⟩
  have hsg : 0 < sg := by rw [hsge]; positivity
  obtain ⟨l, hle⟩ : ∃ t : ℝ, t = (1 / d1) / sg := ⟨_, rfl⟩
  obtain ⟨m, hme⟩ : ∃ t : ℝ, t = (1 / d2) / sg := ⟨_, rfl⟩
  obtain ⟨k, hke⟩ : ∃ t : ℝ, t = (1 / d3) / sg := ⟨_, rfl⟩
  have hl : 0 < l := by rw [hle]; positivity
  have hm : 0 < m := by rw [hme]; positivity
  have hk : 0 < k := by rw [hke]; positivity
  have hs : l + m + k = 1 := by
    rw [hle, hme, hke, ← add_div, ← add_div, ← hsge, div_self hsg.ne']
  have hl1 : l * d1 * sg = 1 := by rw [hle]; field_simp
  have hm1 : m * d2 * sg = 1 := by rw [hme]; field_simp
  have hk1 : k * d3 * sg = 1 := by rw [hke]; field_simp
  refine ⟨l, m, k, hl, hm, hk, hs, ?_⟩
  obtain ⟨r1, r2, r3⟩ := rel hS l m k hl hm hk hs
  try simp only at r1 r2 r3
  have hsumP := angle_sum hS hl hm hk hs
  try simp only at hsumP
  have h1P : 0 < cr (B - bary A B C l m k) (C - bary A B C l m k) := by
    rw [cr_bary A B C l m k hs]; exact mul_pos hl hS
  have h2P : 0 < cr (C - bary A B C l m k) (A - bary A B C l m k) := by
    rw [← bary_rot, cr_bary B C A m k l (by linarith)]; exact mul_pos hm hS2'
  have h3P : 0 < cr (A - bary A B C l m k) (B - bary A B C l m k) := by
    rw [← bary_rot, ← bary_rot, cr_bary C A B k l m (by linarith)]; exact mul_pos hk hS3'
  have a1 := angle_mem h1P
  have a2 := angle_mem h2P
  have a3 := angle_mem h3P
  set c := Kf A B C l m k / cr (B - A) (C - A)
  have e1 := r1
  have e2 := r2
  have e3 := r3
  have hx0 : 0 < x := lt_trans hA.1 hx
  have hy0 : 0 < y := lt_trans hB.1 hy
  have hz0 : 0 < z := lt_trans hC.1 hz
  -- `cot ∠ = cot (vertex) − κ d` with `κ = c · sg`
  have f1 : Real.cot (InnerProductGeometry.angle (B - A) (C - A)) -
      Real.cot (InnerProductGeometry.angle (B - bary A B C l m k) (C - bary A B C l m k)) =
      c * sg * d1 := by
    linear_combination (d1 * sg) * e1 -
      (Real.cot (InnerProductGeometry.angle (B - A) (C - A)) -
        Real.cot (InnerProductGeometry.angle (B - bary A B C l m k) (C - bary A B C l m k))) * hl1
  have f2 : Real.cot (InnerProductGeometry.angle (C - B) (A - B)) -
      Real.cot (InnerProductGeometry.angle (C - bary A B C l m k) (A - bary A B C l m k)) =
      c * sg * d2 := by
    linear_combination (d2 * sg) * e2 -
      (Real.cot (InnerProductGeometry.angle (C - B) (A - B)) -
        Real.cot (InnerProductGeometry.angle (C - bary A B C l m k) (A - bary A B C l m k))) * hm1
  have f3 : Real.cot (InnerProductGeometry.angle (A - C) (B - C)) -
      Real.cot (InnerProductGeometry.angle (A - bary A B C l m k) (B - bary A B C l m k)) =
      c * sg * d3 := by
    linear_combination (d3 * sg) * e3 -
      (Real.cot (InnerProductGeometry.angle (A - C) (B - C)) -
        Real.cot (InnerProductGeometry.angle (A - bary A B C l m k) (B - bary A B C l m k))) * hk1
  rcases lt_trichotomy (c * sg) 1 with hκ | hκ | hκ
  · exfalso
    have g1 := mul_pos (sub_pos.2 hκ) hd1
    have g2 := mul_pos (sub_pos.2 hκ) hd2
    have g3 := mul_pos (sub_pos.2 hκ) hd3
    have t1 := lt_of_cot_lt hx0 hx' a1.1 a1.2 (by linarith)
    have t2 := lt_of_cot_lt hy0 hy' a2.1 a2.2 (by linarith)
    have t3 := lt_of_cot_lt hz0 hz' a3.1 a3.2 (by linarith)
    linarith
  · rw [hκ, one_mul] at f1 f2 f3
    refine ⟨?_, ?_, ?_⟩
    · exact cot_inj a1.1 a1.2 hx0 hx' (by linarith)
    · exact cot_inj a2.1 a2.2 hy0 hy' (by linarith)
    · exact cot_inj a3.1 a3.2 hz0 hz' (by linarith)
  · exfalso
    have g1 := mul_pos (sub_pos.2 hκ) hd1
    have g2 := mul_pos (sub_pos.2 hκ) hd2
    have g3 := mul_pos (sub_pos.2 hκ) hd3
    have t1 := lt_of_cot_lt a1.1 a1.2 hx0 hx' (by linarith)
    have t2 := lt_of_cot_lt a2.1 a2.2 hy0 hy' (by linarith)
    have t3 := lt_of_cot_lt a3.1 a3.2 hz0 hz' (by linarith)
    linarith

end Tri3

end A400474G

/-! # Bridge: A400474 as defined (points inside real triangles) -/

namespace A400474F

open A400474G

/-- Points strictly inside the triangle `ABC`: positive barycentric combinations. -/
def Interior (A B C : ℂ) : Set ℂ :=
  {P | ∃ l m k : ℝ, 0 < l ∧ 0 < m ∧ 0 < k ∧ l + m + k = 1 ∧ P = bary A B C l m k}

/-- The points counted by A400474 for the triangle `ABC`: interior points `P` such that
`∠APB`, `∠BPC`, `∠CPA` are pairwise distinct integer multiples of `π/n`. -/
def Pts (n : ℕ) (A B C : ℂ) : Set ℂ :=
  {P | P ∈ Interior A B C ∧ ∃ i j k : ℕ, i ≠ j ∧ j ≠ k ∧ i ≠ k ∧
    EuclideanGeometry.angle A P B = i * Real.pi / n ∧
    EuclideanGeometry.angle B P C = j * Real.pi / n ∧
    EuclideanGeometry.angle C P A = k * Real.pi / n}

theorem eangle (X P Y : ℂ) :
    EuclideanGeometry.angle X P Y = InnerProductGeometry.angle (X - P) (Y - P) := rfl

section Count
variable {n : ℕ} (hn : 3 ≤ n) {A B C : ℂ} (hS : 0 < cr (B - A) (C - A))
include hn hS

/-- The triple `(u, v, w)` gives the angles `((n − u)π/n, (n − v)π/n, (n − w)π/n)`. -/
theorem exists_pt (p q r : ℕ) (hp : ⌊InnerProductGeometry.angle (B - A) (C - A) * n / Real.pi⌋₊ = p)
    (hq : ⌊InnerProductGeometry.angle (C - B) (A - B) * n / Real.pi⌋₊ = q)
    (hr : ⌊InnerProductGeometry.angle (A - C) (B - C) * n / Real.pi⌋₊ = r) (t : ℕ × ℕ × ℕ)
    (ht : t ∈ (A400474.D n).filter (fun x => x.1 + p + 1 ≤ n ∧ x.2.1 + q + 1 ≤ n ∧
      x.2.2 + r + 1 ≤ n)) :
    ∃ P ∈ Interior A B C,
      InnerProductGeometry.angle (B - P) (C - P) = ((n : ℝ) - t.1) * Real.pi / n ∧
      InnerProductGeometry.angle (C - P) (A - P) = ((n : ℝ) - t.2.1) * Real.pi / n ∧
      InnerProductGeometry.angle (A - P) (B - P) = ((n : ℝ) - t.2.2) * Real.pi / n := by
  obtain ⟨u, v, w⟩ := t
  simp only [A400474.D, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at ht
  obtain ⟨⟨⟨⟨hu1, hun⟩, ⟨hv1, hvn⟩, ⟨hw1, hwn⟩⟩, hsum, -, -, -⟩, hpu, hqv, hrw⟩ := ht
  have hS2 : 0 < cr (C - B) (A - B) := by rw [cr_rot]; exact hS
  have hS3 : 0 < cr (A - C) (B - C) := by rw [cr_rot B C A, cr_rot A B C]; exact hS
  have hpi := Real.pi_pos
  have hnr : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  -- `θ < (n - u) π / n` from the floor condition
  have key : ∀ θ : ℝ, 0 ≤ θ → ∀ u : ℕ, ⌊θ * n / Real.pi⌋₊ + u + 1 ≤ n →
      θ < ((n : ℝ) - u) * Real.pi / n := by
    intro θ hθ u hu
    have h1 := Nat.lt_floor_add_one (θ * n / Real.pi)
    have h2 : ((⌊θ * n / Real.pi⌋₊ : ℕ) : ℝ) + 1 ≤ (n : ℝ) - u := by
      have : ⌊θ * n / Real.pi⌋₊ + 1 ≤ n - u := by omega
      have h3 : ((⌊θ * n / Real.pi⌋₊ + 1 : ℕ) : ℝ) ≤ ((n - u : ℕ) : ℝ) := by exact_mod_cast this
      push_cast [show u ≤ n by omega] at h3; linarith
    rw [lt_div_iff₀ hnr]
    have : θ * n / Real.pi < (n : ℝ) - u := by linarith
    rw [div_lt_iff₀ hpi] at this; linarith
  have hA := (angle_mem hS).1.le
  have hB := (angle_mem hS2).1.le
  have hC := (angle_mem hS3).1.le
  have lt_pi : ∀ u : ℕ, 1 ≤ u → ((n : ℝ) - u) * Real.pi / n < Real.pi := by
    intro u hu
    have : (1 : ℝ) ≤ u := by exact_mod_cast hu
    rw [div_lt_iff₀ hnr]; nlinarith
  obtain ⟨l, m, k, hl, hm, hk, hs, e1, e2, e3⟩ := surj hS _ _ _
    (key _ hA u (by rw [hp]; omega)) (lt_pi u hu1) (key _ hB v (by rw [hq]; omega)) (lt_pi v hv1)
    (key _ hC w (by rw [hr]; omega)) (lt_pi w hw1)
    (by
      have : ((u : ℝ) + v + w) = n := by exact_mod_cast hsum
      field_simp; linarith)
  exact ⟨bary A B C l m k, ⟨l, m, k, hl, hm, hk, hs, rfl⟩, e1, e2, e3⟩

/-- **Lemma 1 + Lemma 2:** for a positively oriented triangle the counted points are in
bijection with the triples of `A400474.N` for the integer parts of the angles. -/
theorem count_pos :
    (Pts n A B C).ncard = A400474.N n ⌊InnerProductGeometry.angle (B - A) (C - A) * n / Real.pi⌋₊
      ⌊InnerProductGeometry.angle (C - B) (A - B) * n / Real.pi⌋₊
      ⌊InnerProductGeometry.angle (A - C) (B - C) * n / Real.pi⌋₊ := by
  obtain ⟨p, hp⟩ : ∃ p, ⌊InnerProductGeometry.angle (B - A) (C - A) * n / Real.pi⌋₊ = p := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, ⌊InnerProductGeometry.angle (C - B) (A - B) * n / Real.pi⌋₊ = q := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, ⌊InnerProductGeometry.angle (A - C) (B - C) * n / Real.pi⌋₊ = r := ⟨_, rfl⟩
  rw [hp, hq, hr]
  have hS2 : 0 < cr (C - B) (A - B) := by rw [cr_rot]; exact hS
  have hS3 : 0 < cr (A - C) (B - C) := by rw [cr_rot B C A, cr_rot A B C]; exact hS
  have hpi := Real.pi_pos
  have hnr : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  unfold A400474.N
  rw [← Set.ncard_coe_finset]
  symm
  refine Set.ncard_congr (fun t ht => Classical.choose (exists_pt hn hS p q r hp hq hr t ht)) ?_ ?_ ?_
  · -- the chosen point is counted
    intro t ht
    obtain ⟨hP, e1, e2, e3⟩ := Classical.choose_spec (exists_pt hn hS p q r hp hq hr t ht)
    obtain ⟨u, v, w⟩ := t
    have ht' := ht
    simp only [Finset.coe_filter, Set.mem_setOf_eq, A400474.D, Finset.mem_filter,
      Finset.mem_product, Finset.mem_Icc] at ht'
    obtain ⟨⟨⟨⟨hu1, hun⟩, ⟨hv1, hvn⟩, ⟨hw1, hwn⟩⟩, hsum, huv, huw, hvw⟩, -, -, -⟩ := ht'
    refine ⟨hP, n - w, n - u, n - v, by omega, by omega, by omega, ?_, ?_, ?_⟩
    · rw [eangle, e3]; push_cast [hwn]; ring
    · rw [eangle, e1]; push_cast [hun]; ring
    · rw [eangle, e2]; push_cast [hvn]; ring
  · -- injectivity
    intro t t' ht ht' heq
    obtain ⟨-, e1, e2, e3⟩ := Classical.choose_spec (exists_pt hn hS p q r hp hq hr t ht)
    obtain ⟨-, e1', e2', e3'⟩ := Classical.choose_spec (exists_pt hn hS p q r hp hq hr t' ht')
    try simp only at heq
    rw [heq] at e1 e2 e3
    have f : ∀ a b : ℕ, ((n : ℝ) - a) * Real.pi / n = ((n : ℝ) - b) * Real.pi / n → a = b := by
      intro a b h
      field_simp at h
      have : (a : ℝ) = b := by nlinarith
      exact_mod_cast this
    obtain ⟨u, v, w⟩ := t
    obtain ⟨u', v', w'⟩ := t'
    have := f _ _ (e1.symm.trans e1')
    have := f _ _ (e2.symm.trans e2')
    have := f _ _ (e3.symm.trans e3')
    simp_all
  · -- surjectivity
    intro P hP
    obtain ⟨⟨l, m, k, hl, hm, hk, hs, rfl⟩, i, j, k', hij, hjk, hik, ea, eb, ec⟩ := hP
    rw [eangle] at ea eb ec
    have pm1 := phi_mem hS hl hm hk hs
    have pm2 := phi_mem hS2 hm hk hl (by linarith)
    have pm3 := phi_mem hS3 hk hl hm (by linarith)
    rw [bary_rot] at pm2
    rw [show bary C A B k l m = bary A B C l m k by simp only [bary]; ring] at pm3
    have hsum := angle_sum hS hl hm hk hs
    try simp only at pm1 pm2 pm3 hsum
    rw [eb] at pm1; rw [ec] at pm2; rw [ea] at pm3
    rw [ea, eb, ec] at hsum
    -- integer facts
    have hj : j < n := by
      have := pm1.2; rw [div_lt_iff₀ hnr] at this
      have : (j : ℝ) < n :=
        lt_of_mul_lt_mul_right (show (j : ℝ) * Real.pi < n * Real.pi by linarith only [this]) hpi.le
      exact_mod_cast this
    have hk2 : k' < n := by
      have := pm2.2; rw [div_lt_iff₀ hnr] at this
      have : (k' : ℝ) < n :=
        lt_of_mul_lt_mul_right (show (k' : ℝ) * Real.pi < n * Real.pi by linarith only [this]) hpi.le
      exact_mod_cast this
    have hi : i < n := by
      have := pm3.2; rw [div_lt_iff₀ hnr] at this
      have : (i : ℝ) < n :=
        lt_of_mul_lt_mul_right (show (i : ℝ) * Real.pi < n * Real.pi by linarith only [this]) hpi.le
      exact_mod_cast this
    have hs3 : i + j + k' = 2 * n := by
      have e : (j : ℝ) * Real.pi / n + k' * Real.pi / n + i * Real.pi / n =
          ((j : ℝ) + k' + i) * Real.pi / n := by ring
      rw [e, div_eq_iff hnr.ne'] at hsum
      have : ((j : ℝ) + k' + i) = 2 * n :=
        mul_right_cancel₀ hpi.ne' (by linarith only [hsum])
      have : ((i + j + k' : ℕ) : ℝ) = ((2 * n : ℕ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    have fl : ∀ (θ : ℝ) (a : ℕ), 0 ≤ θ → θ < a * Real.pi / n → ⌊θ * n / Real.pi⌋₊ < a := by
      intro θ a hθ h
      rw [Nat.floor_lt (by positivity)]
      rw [lt_div_iff₀ hnr] at h
      rw [div_lt_iff₀ hpi]; linarith only [h]
    have fp := fl _ j (angle_mem hS).1.le pm1.1
    have fq := fl _ k' (angle_mem hS2).1.le pm2.1
    have fr := fl _ i (angle_mem hS3).1.le pm3.1
    have hmem : (n - j, n - k', n - i) ∈ (A400474.D n).filter (fun x => x.1 + p + 1 ≤ n ∧
        x.2.1 + q + 1 ≤ n ∧ x.2.2 + r + 1 ≤ n) := by
      rw [hp] at fp; rw [hq] at fq; rw [hr] at fr
      clear ea eb ec pm1 pm2 pm3 hsum
      simp only [A400474.D, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      omega
    refine ⟨(n - j, n - k', n - i), hmem, ?_⟩
    obtain ⟨⟨l', m', k'', hl', hm', hk', hs', hQ⟩, e1, e2, e3⟩ :=
      Classical.choose_spec (exists_pt hn hS p q r hp hq hr _ hmem)
    simp only at hQ e1 e2 e3 ⊢
    rw [hQ] at e1 e2 e3 ⊢
    have c1 : ((n : ℝ) - ((n - j : ℕ) : ℝ)) = j := by push_cast [hj.le]; ring
    have c2 : ((n : ℝ) - ((n - k' : ℕ) : ℝ)) = k' := by push_cast [hk2.le]; ring
    have c3 : ((n : ℝ) - ((n - i : ℕ) : ℝ)) = i := by push_cast [hi.le]; ring
    rw [c1] at e1; rw [c2] at e2; rw [c3] at e3
    obtain ⟨w1, w2, w3⟩ := weights_unique hS l' m' k'' l m k hl' hm' hk' hs' hl hm hk hs
      (e1.trans eb.symm) (e2.trans ec.symm) (e3.trans ea.symm)
    rw [w1, w2, w3]

end Count

end A400474F

namespace A400474F

open A400474G

theorem tri_sum {A B C : ℂ} (hS : 0 < cr (B - A) (C - A)) :
    InnerProductGeometry.angle (B - A) (C - A) + InnerProductGeometry.angle (C - B) (A - B) +
      InnerProductGeometry.angle (A - C) (B - C) = Real.pi := by
  have hBA : B ≠ A := by
    rintro rfl; simp [cr] at hS
  have h := EuclideanGeometry.angle_add_angle_add_angle_eq_pi C hBA
  rw [eangle, eangle, eangle] at h
  rw [InnerProductGeometry.angle_comm (A - B), InnerProductGeometry.angle_comm (B - C),
    InnerProductGeometry.angle_comm (C - A)] at h
  linarith

/-- Integer parts of three positive reals with sum `n` are feasible. -/
theorem floors_feasible (n : ℕ) (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hs : a + b + c = n) : A400474.Feasible n ⌊a⌋₊ ⌊b⌋₊ ⌊c⌋₊ := by
  have a1 := Nat.floor_le ha.le
  have a2 := Nat.lt_floor_add_one a
  have b1 := Nat.floor_le hb.le
  have b2 := Nat.lt_floor_add_one b
  have c1 := Nat.floor_le hc.le
  have c2 := Nat.lt_floor_add_one c
  have h1 : ⌊a⌋₊ + ⌊b⌋₊ + ⌊c⌋₊ ≤ n := by
    have : ((⌊a⌋₊ + ⌊b⌋₊ + ⌊c⌋₊ : ℕ) : ℝ) ≤ n := by push_cast; linarith
    exact_mod_cast this
  have h2 : n < ⌊a⌋₊ + ⌊b⌋₊ + ⌊c⌋₊ + 3 := by
    have : (n : ℝ) < ((⌊a⌋₊ + ⌊b⌋₊ + ⌊c⌋₊ + 3 : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  unfold A400474.Feasible
  by_cases he : ⌊a⌋₊ + ⌊b⌋₊ + ⌊c⌋₊ = n
  · right; right
    have hr : ((⌊a⌋₊ + ⌊b⌋₊ + ⌊c⌋₊ : ℕ) : ℝ) = n := by exact_mod_cast he
    push_cast at hr
    have ea : (⌊a⌋₊ : ℝ) = a := by linarith
    have eb : (⌊b⌋₊ : ℝ) = b := by linarith
    have ec : (⌊c⌋₊ : ℝ) = c := by linarith
    refine ⟨he, ?_, ?_, ?_⟩
    · have : (0 : ℝ) < ⌊a⌋₊ := by linarith
      exact_mod_cast this
    · have : (0 : ℝ) < ⌊b⌋₊ := by linarith
      exact_mod_cast this
    · have : (0 : ℝ) < ⌊c⌋₊ := by linarith
      exact_mod_cast this
  · omega

theorem interior_swap (A B C : ℂ) : Interior A B C = Interior A C B := by
  ext P
  simp only [Interior, Set.mem_setOf_eq]
  constructor
  · rintro ⟨l, m, k, hl, hm, hk, hs, rfl⟩
    exact ⟨l, k, m, hl, hk, hm, by linarith, by simp only [bary]; ring⟩
  · rintro ⟨l, m, k, hl, hm, hk, hs, rfl⟩
    exact ⟨l, k, m, hl, hk, hm, by linarith, by simp only [bary]; ring⟩

theorem pts_swap (n : ℕ) (A B C : ℂ) : Pts n A B C = Pts n A C B := by
  ext P
  simp only [Pts, Set.mem_setOf_eq, interior_swap A B C]
  constructor
  · rintro ⟨hP, i, j, k, hij, hjk, hik, e1, e2, e3⟩
    refine ⟨hP, k, j, i, fun h => hjk h.symm, fun h => hij h.symm, fun h => hik h.symm, ?_, ?_, ?_⟩
    · rw [EuclideanGeometry.angle_comm]; exact e3
    · rw [EuclideanGeometry.angle_comm]; exact e2
    · rw [EuclideanGeometry.angle_comm]; exact e1
  · rintro ⟨hP, i, j, k, hij, hjk, hik, e1, e2, e3⟩
    refine ⟨hP, k, j, i, fun h => hjk h.symm, fun h => hij h.symm, fun h => hik h.symm, ?_, ?_, ?_⟩
    · rw [EuclideanGeometry.angle_comm]; exact e3
    · rw [EuclideanGeometry.angle_comm]; exact e2
    · rw [EuclideanGeometry.angle_comm]; exact e1

theorem cot_add_pos {α β : ℝ} (ha : 0 < α) (hb : 0 < β) (hab : α + β < Real.pi) :
    0 < Real.cot α + Real.cot β := by
  have sa : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi ha (by linarith)
  have sb : 0 < Real.sin β := Real.sin_pos_of_pos_of_lt_pi hb (by linarith)
  have sab : 0 < Real.sin (α + β) := Real.sin_pos_of_pos_of_lt_pi (by linarith) hab
  rw [Real.sin_add] at sab
  rw [Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, div_add_div _ _ sa.ne' sb.ne']
  apply div_pos _ (mul_pos sa sb)
  linarith

/-- A triangle with prescribed angles `α, β` at `A = 0`, `B = 1`. -/
theorem realize_angles {α β : ℝ} (ha : 0 < α) (hb : 0 < β) (hab : α + β < Real.pi) :
    ∃ C : ℂ, 0 < cr (1 - 0) (C - 0) ∧ InnerProductGeometry.angle (1 - 0) (C - 0) = α ∧
      InnerProductGeometry.angle (C - 1) (0 - 1) = β := by
  have hpos := cot_add_pos ha hb hab
  set Y := 1 / (Real.cot α + Real.cot β) with hY
  have hYp : 0 < Y := by positivity
  refine ⟨⟨Y * Real.cot α, Y⟩, ?_, ?_, ?_⟩
  · simp [cr, hYp]
  · have h1 : 0 < cr (1 - 0) (⟨Y * Real.cot α, Y⟩ - 0) := by simp [cr, hYp]
    have := angle_mem h1
    apply cot_inj this.1 this.2 ha (by linarith)
    rw [cot_angle h1]
    simp [dt, cr]; field_simp
  · have h1 : 0 < cr (⟨Y * Real.cot α, Y⟩ - 1) (0 - 1) := by simp [cr, hYp]
    have := angle_mem h1
    apply cot_inj this.1 this.2 hb (by linarith)
    rw [cot_angle h1]
    simp only [dt, cr, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
      Complex.zero_re, Complex.zero_im]
    rw [hY]
    field_simp
    ring

/-- Every feasible triple of integer parts is realised by a positively oriented triangle. -/
theorem realize (n : ℕ) (hn : 3 ≤ n) (p q r : ℕ) (hf : A400474.Feasible n p q r) :
    ∃ A B C : ℂ, 0 < cr (B - A) (C - A) ∧
      ⌊InnerProductGeometry.angle (B - A) (C - A) * n / Real.pi⌋₊ = p ∧
      ⌊InnerProductGeometry.angle (C - B) (A - B) * n / Real.pi⌋₊ = q ∧
      ⌊InnerProductGeometry.angle (A - C) (B - C) * n / Real.pi⌋₊ = r := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hpi := Real.pi_pos
  -- angles in units of `π/n`, with the required integer parts
  obtain ⟨a, b, c, ha, hb, hc, hs, fa, fb, fc⟩ : ∃ a b c : ℝ, 0 < a ∧ 0 < b ∧ 0 < c ∧
      a + b + c = n ∧ ⌊a⌋₊ = p ∧ ⌊b⌋₊ = q ∧ ⌊c⌋₊ = r := by
    unfold A400474.Feasible at hf
    rcases hf with h | h | ⟨h, hp, hq, hr⟩
    · refine ⟨p + 2 / 3, q + 2 / 3, r + 2 / 3, by positivity, by positivity, by positivity, ?_,
        ?_, ?_, ?_⟩
      · have : ((p + q + r + 2 : ℕ) : ℝ) = n := by exact_mod_cast h
        push_cast at this; linarith
      all_goals rw [Nat.floor_eq_iff (by positivity)]; constructor <;> linarith
    · refine ⟨p + 1 / 3, q + 1 / 3, r + 1 / 3, by positivity, by positivity, by positivity, ?_,
        ?_, ?_, ?_⟩
      · have : ((p + q + r + 1 : ℕ) : ℝ) = n := by exact_mod_cast h
        push_cast at this; linarith
      all_goals rw [Nat.floor_eq_iff (by positivity)]; constructor <;> linarith
    · refine ⟨p, q, r, by exact_mod_cast hp, by exact_mod_cast hq, by exact_mod_cast hr, ?_,
        by simp, by simp, by simp⟩
      exact_mod_cast h
  have hα : 0 < a * Real.pi / n := by positivity
  have hβ : 0 < b * Real.pi / n := by positivity
  have hαβ : a * Real.pi / n + b * Real.pi / n < Real.pi := by
    rw [← add_div, div_lt_iff₀ hnr]; nlinarith
  obtain ⟨C, hS, e1, e2⟩ := realize_angles hα hβ hαβ
  refine ⟨0, 1, C, hS, ?_, ?_, ?_⟩
  · rw [e1, show a * Real.pi / n * n / Real.pi = a by field_simp, fa]
  · rw [e2, show b * Real.pi / n * n / Real.pi = b by field_simp, fb]
  · have hsum := tri_sum hS
    rw [e1, e2] at hsum
    have e3 : InnerProductGeometry.angle (0 - C) (1 - C) = c * Real.pi / n := by
      have h' : InnerProductGeometry.angle (0 - C) (1 - C) =
          Real.pi - a * Real.pi / n - b * Real.pi / n := by linarith
      rw [h', show c = n - a - b by linarith]
      field_simp
      try ring
    rw [e3, show c * Real.pi / n * n / Real.pi = c by field_simp, fc]

/-- **A400474 (as defined).**  For `n ≥ 3`: every triangle has at most `(n² − 4n + c_n)/3`
interior points whose angles `∠APB, ∠BPC, ∠CPA` are pairwise distinct integer multiples of
`π/n`, and some triangle has exactly that many. -/
theorem a400474 (n : ℕ) (hn : 3 ≤ n) :
    (∀ A B C : ℂ, cr (B - A) (C - A) ≠ 0 →
      3 * ((Pts n A B C).ncard : ℤ) ≤ (n : ℤ) ^ 2 - 4 * n + A400474.c n) ∧
    ∃ A B C : ℂ, cr (B - A) (C - A) ≠ 0 ∧
      3 * ((Pts n A B C).ncard : ℤ) = (n : ℤ) ^ 2 - 4 * n + A400474.c n := by
  obtain ⟨up, lo⟩ := A400474.main n hn
  have hnr : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hpi := Real.pi_pos
  have pos_case : ∀ A B C : ℂ, 0 < cr (B - A) (C - A) →
      3 * ((Pts n A B C).ncard : ℤ) ≤ (n : ℤ) ^ 2 - 4 * n + A400474.c n := by
    intro A B C hS
    rw [count_pos hn hS]
    apply up
    have hS2 : 0 < cr (C - B) (A - B) := by rw [cr_rot]; exact hS
    have hS3 : 0 < cr (A - C) (B - C) := by rw [cr_rot B C A, cr_rot A B C]; exact hS
    apply floors_feasible n _ _ _ (by have := (angle_mem hS).1; positivity)
      (by have := (angle_mem hS2).1; positivity) (by have := (angle_mem hS3).1; positivity)
    have := tri_sum hS
    field_simp
    nlinarith
  refine ⟨fun A B C h => ?_, ?_⟩
  · rcases lt_or_gt_of_ne h with h | h
    · rw [pts_swap]
      apply pos_case
      have : cr (C - A) (B - A) = -cr (B - A) (C - A) := by simp only [cr]; ring
      rw [this]; linarith
    · exact pos_case A B C h
  · obtain ⟨p, q, r, hf, heq⟩ := lo
    obtain ⟨A, B, C, hS, hp, hq, hr⟩ := realize n hn p q r hf
    refine ⟨A, B, C, hS.ne', ?_⟩
    rw [count_pos hn hS, hp, hq, hr, heq]

end A400474F

namespace A400474F

/-- **A400474(n)** as defined: the maximum over triangles (non-collinear `A, B, C`, i.e. nonzero
signed area `cr (B - A) (C - A)`) of the number of counted interior points. -/
noncomputable def a (n : ℕ) : ℕ :=
  sSup {m : ℕ | ∃ A B C : ℂ, A400474G.cr (B - A) (C - A) ≠ 0 ∧ (Pts n A B C).ncard = m}

/-- **Theorem.** For all `n ≥ 3`, `3 · A400474(n) = n² − 4n + c_n`. -/
theorem a_eq (n : ℕ) (hn : 3 ≤ n) : 3 * (a n : ℤ) = (n : ℤ) ^ 2 - 4 * n + A400474.c n := by
  obtain ⟨up, A, B, C, hS, heq⟩ := a400474 n hn
  have hg : IsGreatest {m : ℕ | ∃ A B C : ℂ, A400474G.cr (B - A) (C - A) ≠ 0 ∧
      (Pts n A B C).ncard = m} (Pts n A B C).ncard := by
    refine ⟨⟨A, B, C, hS, rfl⟩, ?_⟩
    rintro m ⟨A', B', C', hS', rfl⟩
    have := up A' B' C' hS'
    have : ((Pts n A' B' C').ncard : ℤ) ≤ (Pts n A B C).ncard := by linarith
    exact_mod_cast this
  rw [a, hg.csSup_eq, heq]

end A400474F

#print axioms A400474F.a400474
#print axioms A400474F.a_eq
