/-
OEIS A399022 (R. Sigrist): "Triangle T(n, k), n >= 0, k = 0..n, read by rows; the n-th row
lists the earliest starting offsets of the n+1 distinct subwords of length n in the infinite
Fibonacci word (A003849)."  Formula (empirical): T(n, n) + n = A344953(n) for n > 0.
A344953 (C. Kimberling): "Positions of words in A341258 that end with 1", where A341258 is the
s-induced ordering of all 01-words for s = A000201 (s(i) = floor(i·φ)), t = A001950 its
complement: w(1) = 0, w(t(1)) = 1, w(n) = 0 w(s'(n)) if n is in s and w(n) = 1 w(t'(n)) if n is
in t, where s'(n) (t'(n)) is the number of s(i) (t(i)) that are <= n-1.

Proof: Opus A, research/A399022/opus-a/PROOF.md.  Formalization: Opus C.
Part II (the Fibonacci word, `last_first_occurrence`) is Opus A's file
research/A399022/opus-a/lean/A399022.lean, copied verbatim (local files cannot be imported).
Part I (A344953) and Part III (row length n + 1) are new here.

Definitions, as in the entries:
* Fibonacci word `f` = fixed point of 0 ↦ 01, 1 ↦ 0 (Opus A's `s k = Φ^[k] [0]`).
  `FirstOcc n i`: the length-n factor at offset i does not start at an earlier offset, i.e. i is
  the earliest starting offset of its subword.  Row n of A399022 lists exactly these offsets in
  increasing order, so T(n, k) = `Nat.nth (FirstOcc n) k` (`T`).
* `sφ i = ⌊i·φ⌋₊` (A000201); `inS m` : m is a term of A000201; t = A001950 is by definition the
  complement, so "n is in t" is `¬ inS n` (n ≥ 1) and t'(n) = #{1 ≤ m ≤ n-1 : ¬ inS m}.
  `s' n`, `t' n` count with `range n`; this loses nothing since s(i) ≥ i.
* `w n` : the words of A341258 by the recursion above (w 0 is unused).
* `A344953 n = Nat.nth (fun m => 1 ≤ m ∧ (w m).getLast? = some 1) (n - 1)` (offset 1).

Main results:
* `oeis_A344953` : for 2 ≤ j, F(j) ≤ n < F(j+1): A344953(n) = n + F(j+1) - 1   (Part I).
* `last_first_occurrence` (Opus A): the largest earliest offset for length n is F(j+1) - 1.
* `row_card` : for every n, row n has exactly n + 1 entries (#{i | FirstOcc n i} = n + 1)
  (Part III: lower bound by Morse–Hedlund, using that first occurrences are unbounded by
  `attained`; upper bound by Lemmas B3–B4 of PROOF.md, via the period lemma `per`).
* `T n k = Nat.nth (FirstOcc n) k` (the k-th entry of row n, k = 0..n), and
  `oeis_A399022_T` : T(n, n) + n = A344953(n) for every n ≥ 1 — the formula of the entry.
* `oeis_A399022` : the same with T(n, n) read as the largest entry of row n.
-/
import Mathlib

open Finset

namespace A399022

def phi (x : ℕ) : List ℕ := if x = 0 then [0, 1] else [0]

def Φ (l : List ℕ) : List ℕ := l.flatMap phi

def s (k : ℕ) : List ℕ := Φ^[k] [0]

theorem Φ_append (a b : List ℕ) : Φ (a ++ b) = Φ a ++ Φ b := by simp [Φ, List.flatMap_append]

theorem Φiter_append (k : ℕ) : ∀ a b : List ℕ, Φ^[k] (a ++ b) = Φ^[k] a ++ Φ^[k] b := by
  induction k with
  | zero => intro a b; rfl
  | succ k ih => intro a b; simp only [Function.iterate_succ_apply, Φ_append, ih]

theorem s_add_two (k : ℕ) : s (k + 2) = s (k + 1) ++ s k := by
  have h0 : Φ [0] = [0] ++ [1] := rfl
  have h1 : Φ [1] = [0] := rfl
  show Φ^[k + 2] [0] = Φ^[k + 1] [0] ++ Φ^[k] [0]
  rw [Function.iterate_succ_apply, h0, Φiter_append, Function.iterate_succ_apply Φ k [1], h1]

theorem len_s (k : ℕ) : (s k).length = Nat.fib (k + 2) ∧ (s (k + 1)).length = Nat.fib (k + 3) := by
  induction k with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    rw [s_add_two, List.length_append, ih.1, ih.2, Nat.fib_add_two (n := k + 2)]
    ring

theorem prefix_succ (k : ℕ) : s k <+: s (k + 1) := by
  rcases k with _ | k
  · exact ⟨[1], rfl⟩
  · rw [s_add_two]; exact List.prefix_append _ _

theorem prefix_le {k k' : ℕ} (h : k ≤ k') : s k <+: s k' := by
  induction k', h using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ k' _ ih => exact ih.trans (prefix_succ k')

theorem getD_prefix {l₁ l₂ : List ℕ} (h : l₁ <+: l₂) {i : ℕ} (hi : i < l₁.length) :
    l₁.getD i 0 = l₂.getD i 0 := by
  obtain ⟨t, rfl⟩ := h
  rw [List.getD_append _ _ _ _ hi]

theorem lt_fib (i : ℕ) : i < Nat.fib (i + 2) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have h1 : 0 < Nat.fib (i + 1) := Nat.fib_pos.mpr (by omega)
    have e : Nat.fib (i + 3) = Nat.fib (i + 1) + Nat.fib (i + 2) := Nat.fib_add_two
    show i + 1 < Nat.fib (i + 3)
    omega

/-- The Fibonacci word. -/
def f (i : ℕ) : ℕ := (s i).getD i 0

theorem f_eq (i k : ℕ) (h : i < Nat.fib (k + 2)) : f i = (s k).getD i 0 := by
  unfold f
  rcases le_total i k with hik | hki
  · exact getD_prefix (prefix_le hik) (by rw [(len_s i).1]; exact lt_fib i)
  · exact (getD_prefix (prefix_le hki) (by rw [(len_s k).1]; exact h)).symm

/-- f(F(k+3) + i) = f(i) for i < F(k+2), from s(k+2) = s(k+1) ++ s(k). -/
theorem R (k i : ℕ) (h : i < Nat.fib (k + 2)) : f (Nat.fib (k + 3) + i) = f i := by
  have hfib : Nat.fib (k + 2 + 2) = Nat.fib (k + 2) + Nat.fib (k + 3) := Nat.fib_add_two
  rw [f_eq _ (k + 2) (by omega), s_add_two,
    List.getD_append_right _ _ _ _ (by rw [(len_s k).2]; omega), (len_s k).2,
    Nat.add_sub_cancel_left, ← f_eq i k h]

/-- The prefix of length F(k+4) − 2 has period F(k+2). -/
theorem per (k : ℕ) : ∀ i, i + Nat.fib (k + 2) + 3 ≤ Nat.fib (k + 4) → f (i + Nat.fib (k + 2)) = f i := by
  induction k with
  | zero =>
    intro i hi
    have h4 : Nat.fib (0 + 4) = 3 := by decide
    have h2 : Nat.fib (0 + 2) = 1 := by decide
    omega
  | succ k ih =>
    intro i hi
    have hi' : i + Nat.fib (k + 3) + 3 ≤ Nat.fib (k + 5) := hi
    have e4 : Nat.fib (k + 4) = Nat.fib (k + 2) + Nat.fib (k + 3) := Nat.fib_add_two
    have e5 : Nat.fib (k + 5) = Nat.fib (k + 3) + Nat.fib (k + 4) := Nat.fib_add_two
    show f (i + Nat.fib (k + 3)) = f i
    by_cases hi2 : i < Nat.fib (k + 2)
    · rw [add_comm]; exact R k i hi2
    · have hR : f (Nat.fib (k + 4) + (i - Nat.fib (k + 2))) = f (i - Nat.fib (k + 2)) :=
        R (k + 1) _ (by show i - Nat.fib (k + 2) < Nat.fib (k + 3); omega)
      have hP : f (i - Nat.fib (k + 2) + Nat.fib (k + 2)) = f (i - Nat.fib (k + 2)) := ih _ (by omega)
      rw [show i + Nat.fib (k + 3) = Nat.fib (k + 4) + (i - Nat.fib (k + 2)) by omega, hR, ← hP,
        show i - Nat.fib (k + 2) + Nat.fib (k + 2) = i by omega]

/-- The last letter of the prefix of length F(m+2) alternates. -/
theorem last (m : ℕ) : f (Nat.fib (m + 2) - 1) = m % 2 ∧ f (Nat.fib (m + 3) - 1) = (m + 1) % 2 := by
  induction m with
  | zero => exact ⟨rfl, rfl⟩
  | succ m ih =>
    refine ⟨ih.2, ?_⟩
    show f (Nat.fib (m + 4) - 1) = (m + 2) % 2
    have e : Nat.fib (m + 4) = Nat.fib (m + 2) + Nat.fib (m + 3) := Nat.fib_add_two
    have hp : 0 < Nat.fib (m + 2) := Nat.fib_pos.mpr (by omega)
    rw [show Nat.fib (m + 4) - 1 = Nat.fib (m + 3) + (Nat.fib (m + 2) - 1) by omega,
      R m _ (by omega), ih.1]
    omega

/-- The length-n factor at i does not start at any earlier position. -/
def FirstOcc (n i : ℕ) : Prop := ∀ i' < i, ∃ t < n, f (i' + t) ≠ f (i + t)

theorem fib_bracket (i : ℕ) (hi : 1 ≤ i) : ∃ k, 2 ≤ k ∧ Nat.fib k ≤ i ∧ i < Nat.fib (k + 1) := by
  classical
  have hex : ∃ K, i < Nat.fib K := ⟨i + 2, lt_fib i⟩
  set K := Nat.find hex with hK
  have hKs : i < Nat.fib K := Nat.find_spec hex
  have hK3 : 3 ≤ K := by
    by_contra hc
    have h1 : Nat.fib K ≤ Nat.fib 2 := Nat.fib_mono (by omega)
    have h2 : Nat.fib 2 = 1 := by decide
    omega
  refine ⟨K - 1, by omega, ?_, by rw [show K - 1 + 1 = K by omega]; exact hKs⟩
  have := Nat.find_min hex (show K - 1 < K by omega)
  omega

/-- Upper half: no first occurrence starts after F(j+1) − 1. -/
theorem upper (j n i : ℕ) (hj : 2 ≤ j) (hn : n < Nat.fib (j + 1)) (hi : Nat.fib (j + 1) ≤ i) :
    ¬ FirstOcc n i := by
  have hpos : 1 ≤ Nat.fib (j + 1) := Nat.fib_pos.mpr (by omega)
  obtain ⟨k, hk2, hk1, hk⟩ := fib_bracket i (by omega)
  have hjk : j + 1 ≤ k := by
    by_contra hc
    have := Nat.fib_mono (show k + 1 ≤ j + 1 by omega)
    omega
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
  have hmono := Nat.fib_mono hjk
  have e := Nat.fib_add_two (n := k' + 2)
  have hF : 1 ≤ Nat.fib (k' + 2) := Nat.fib_pos.mpr (by omega)
  rw [show k' + 2 + 2 = k' + 4 from rfl, show k' + 2 + 1 = k' + 3 from rfl] at *
  intro hfo
  obtain ⟨t, ht, hne⟩ := hfo (i - Nat.fib (k' + 2)) (by omega)
  apply hne
  rw [← per k' (i - Nat.fib (k' + 2) + t) (by omega)]
  congr 1
  omega

/-- Attained: the factor at F(j+1) − 1 is a first occurrence. -/
theorem attained (j n : ℕ) (hj : 2 ≤ j) (h1 : Nat.fib j ≤ n) (h2 : n < Nat.fib (j + 1)) :
    FirstOcc n (Nat.fib (j + 1) - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 2 := ⟨j - 2, by omega⟩
  set L := Nat.fib (k + 2) with hL
  have hLpos : 1 ≤ L := Nat.fib_pos.mpr (by omega)
  have e3 := Nat.fib_add_two (n := k + 2)
  rw [show k + 2 + 2 = k + 4 from rfl] at e3
  rw [show k + 2 + 1 = k + 3 from rfl] at *
  set p := Nat.fib (k + 3) - 1 with hp
  intro i hi
  by_contra hall
  push_neg at hall
  -- window sums of length L
  let W : ℕ → ℕ := fun x => ∑ t ∈ range L, f (x + t)
  obtain ⟨L', hL'⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
  have hstep : ∀ x, W (x + 1) + f x = W x + f (x + L) := by
    intro x
    have hA : W (x + 1) = ∑ t ∈ range L', f (x + 1 + t) + f (x + 1 + L') := by
      simp only [W, hL']; rw [sum_range_succ]
    have hB : W x = ∑ t ∈ range L', f (x + (t + 1)) + f (x + 0) := by
      simp only [W, hL']; rw [sum_range_succ']
    have hC : ∀ t ∈ range L', f (x + 1 + t) = f (x + (t + 1)) := by
      intro t _; congr 1; omega
    rw [hA, hB, sum_congr rfl hC, show x + 1 + L' = x + L by omega, show x + 0 = x by omega]
    ring
  have hconst : ∀ x, x ≤ i → W x = W 0 := by
    intro x
    induction x with
    | zero => intro _; rfl
    | succ x ih =>
      intro hx
      have hper := per k x (by omega)
      have := hstep x
      rw [hper] at this
      have := ih (by omega)
      omega
  have hWi : W i = W p := by
    simp only [W]
    apply sum_congr rfl
    intro t ht
    exact hall t (by simp at ht; omega)
  -- W p and W 0
  have hWp : W p = f p + ∑ t ∈ range L', f t := by
    simp only [W, hL', sum_range_succ']
    rw [add_comm, show p + 0 = p by omega]
    congr 1
    apply sum_congr rfl
    intro t ht
    rw [show p + (t + 1) = Nat.fib (k + 3) + t by omega]
    exact R k t (by simp at ht; omega)
  have hW0 : W 0 = ∑ t ∈ range L', f t + f L' := by
    simp only [W, hL', sum_range_succ, zero_add]
  have hfp : f p = f L' := by
    have := hconst i le_rfl
    omega
  have hl := last k
  have hl1 : f (L - 1) = k % 2 := hl.1
  have hl2 : f p = (k + 1) % 2 := hl.2
  rw [hL', Nat.add_sub_cancel] at hl1
  omega

/-- T(n,n) = F(j+1) − 1: the largest first-occurrence position of a length-n subword. -/
theorem last_first_occurrence (j n : ℕ) (hj : 2 ≤ j) (h1 : Nat.fib j ≤ n) (h2 : n < Nat.fib (j + 1)) :
    FirstOcc n (Nat.fib (j + 1) - 1) ∧ ∀ i, FirstOcc n i → i ≤ Nat.fib (j + 1) - 1 := by
  refine ⟨attained j n hj h1 h2, fun i hi => ?_⟩
  by_contra hc
  exact upper j n i hj h2 (by omega) hi


/-! ## Part I: the closed form of A344953 -/

section PartI

open Real Classical

/-- A000201: s(i) = ⌊i·φ⌋. -/
noncomputable def sφ (i : ℕ) : ℕ := ⌊(i : ℝ) * goldenRatio⌋₊

/-- `m` is a term s(i), i ≥ 1, of A000201. -/
def inS (m : ℕ) : Prop := ∃ i, 1 ≤ i ∧ sφ i = m

/-- s'(n) = #{i ≥ 1 : s(i) ≤ n - 1} (all such i are < n because s(i) ≥ i, `le_sφ`). -/
noncomputable def s' (n : ℕ) : ℕ := ((range n).filter fun i => 1 ≤ i ∧ sφ i ≤ n - 1).card

/-- t'(n) = #{i ≥ 1 : t(i) ≤ n - 1} for t = A001950, the complement of A000201 in the positive
integers: the number of positive integers ≤ n - 1 that are not terms of A000201. -/
noncomputable def t' (n : ℕ) : ℕ := ((range n).filter fun m => 1 ≤ m ∧ ¬ inS m).card

theorem s'_lt (n : ℕ) (hn : 1 ≤ n) : s' n < n := by
  unfold s'
  calc _ ≤ (Ico 1 n).card := card_le_card (fun x hx => by
          simp only [mem_filter, mem_range] at hx; simp only [mem_Ico]; omega)
    _ < n := by simp; omega

theorem t'_lt (n : ℕ) (hn : 1 ≤ n) : t' n < n := by
  unfold t'
  calc _ ≤ (Ico 1 n).card := card_le_card (fun x hx => by
          simp only [mem_filter, mem_range] at hx; simp only [mem_Ico]; omega)
    _ < n := by simp; omega

/-- The words w(n) of A341258: w(1) = 0, w(t(1)) = w(2) = 1 (`two_not_inS`), and for n ≥ 3
w(n) = 0 w(s'(n)) if n is in s, w(n) = 1 w(t'(n)) if n is in t. -/
noncomputable def w (n : ℕ) : List ℕ :=
  if h : n ≤ 1 then [0] else if n = 2 then [1] else
    if inS n then 0 :: w (s' n) else 1 :: w (t' n)
termination_by n
decreasing_by
  · exact s'_lt n (by omega)
  · exact t'_lt n (by omega)

/-- A344953(n), n ≥ 1: the n-th position whose word ends with 1. -/
noncomputable def A344953 (n : ℕ) : ℕ :=
  Nat.nth (fun m => 1 ≤ m ∧ (w m).getLast? = some 1) (n - 1)

theorem w_ne_nil (n : ℕ) : w n ≠ [] := by
  rw [w]; split_ifs <;> simp

theorem w_ge3 (n : ℕ) (hn : 3 ≤ n) :
    w n = if inS n then 0 :: w (s' n) else 1 :: w (t' n) := by
  rw [w, dif_neg (by omega), if_neg (by omega)]

theorem getLast?_cons' (x : ℕ) (l : List ℕ) (hl : l ≠ []) : (x :: l).getLast? = l.getLast? := by
  cases l with
  | nil => exact absurd rfl hl
  | cons y l => exact List.getLast?_cons_cons

/-! ### Real-number facts -/

theorem sqrt5_bounds : (2.22 : ℝ) < √5 ∧ √5 < 2.24 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

theorem psi_bounds : -0.62 < goldenConj ∧ goldenConj < -0.61 := by
  have h := sqrt5_bounds
  have e : goldenConj = (1 - √5) / 2 := rfl
  rw [e]; constructor <;> linarith [h.1, h.2]

theorem abs_psi_pow_le (m j : ℕ) (h : j ≤ m) : |goldenConj ^ m| ≤ |goldenConj| ^ j := by
  rw [abs_pow]
  have hb := psi_bounds
  exact pow_le_pow_of_le_one (abs_nonneg _) (by rw [abs_le]; constructor <;> linarith) h

theorem abs_psi : |goldenConj| = -goldenConj := abs_of_neg goldenConj_neg

theorem psi_pow_le_one (m : ℕ) : goldenConj ^ m ≤ 1 :=
  le_trans (le_abs_self _) (by simpa using abs_psi_pow_le m 0 (by omega))

theorem psi_le_psi_pow (m : ℕ) (hm : 1 ≤ m) : goldenConj ≤ goldenConj ^ m := by
  have h1 := neg_abs_le (goldenConj ^ m)
  have h2 := abs_psi_pow_le m 1 hm
  rw [pow_one, abs_psi] at h2
  linarith

theorem psi_cube : goldenConj ^ 3 = 2 * goldenConj + 1 := by
  linear_combination (goldenConj + 1) * goldenConj_sq

theorem fib_mul_phi (m : ℕ) :
    (Nat.fib m : ℝ) * goldenRatio = Nat.fib (m + 1) - goldenConj ^ m := by
  linear_combination -(fib_succ_sub_goldenRatio_mul_fib m)

/-! ### The four inequalities of Lemma A1 -/

theorem ineq1 (k : ℕ) : Nat.fib (k + 4) ≤ sφ (Nat.fib (k + 3)) + 1 := by
  have h1 : (Nat.fib (k + 3) : ℝ) * goldenRatio < (sφ (Nat.fib (k + 3)) : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have e := fib_mul_phi (k + 3)
  rw [show k + 3 + 1 = k + 4 from rfl] at e
  have h2 := psi_pow_le_one (k + 3)
  have h3 : (Nat.fib (k + 4) : ℝ) < (sφ (Nat.fib (k + 3)) : ℝ) + 2 := by linarith
  have h4 : Nat.fib (k + 4) < sφ (Nat.fib (k + 3)) + 2 := by exact_mod_cast h3
  omega

theorem ineq2 (k : ℕ) (hk : 1 ≤ k) :
    sφ (Nat.fib (k + 3) + Nat.fib k - 1) + 2 ≤ Nat.fib (k + 4) + Nat.fib (k + 1) := by
  have hF : 1 ≤ Nat.fib k := Nat.fib_pos.2 (by omega)
  have hx : ((Nat.fib (k + 3) + Nat.fib k - 1 : ℕ) : ℝ) = Nat.fib (k + 3) + Nat.fib k - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have h1 : (sφ (Nat.fib (k + 3) + Nat.fib k - 1) : ℝ) ≤
      ((Nat.fib (k + 3) + Nat.fib k - 1 : ℕ) : ℝ) * goldenRatio :=
    Nat.floor_le (by positivity)
  rw [hx] at h1
  have e3 := fib_mul_phi (k + 3)
  rw [show k + 3 + 1 = k + 4 from rfl] at e3
  have e0 := fib_mul_phi k
  have hx2 : ((Nat.fib (k + 3) : ℝ) + Nat.fib k - 1) * goldenRatio =
      Nat.fib (k + 4) + Nat.fib (k + 1) - 1 - goldenConj ^ k * (2 * goldenConj + 2) +
        goldenConj := by
    linear_combination e3 + e0 - goldenConj ^ k * psi_cube + one_sub_goldenConj
  have hb := psi_bounds
  have hp := psi_le_psi_pow k hk
  have hm : goldenConj * (2 * goldenConj + 2) ≤ goldenConj ^ k * (2 * goldenConj + 2) :=
    mul_le_mul_of_nonneg_right hp (by linarith)
  have hq : 0 < goldenConj * (2 * goldenConj + 1) := mul_pos_of_neg_of_neg (by linarith) (by linarith)
  have h3 : (sφ (Nat.fib (k + 3) + Nat.fib k - 1) : ℝ) + 1 <
      (Nat.fib (k + 4) : ℝ) + Nat.fib (k + 1) := by nlinarith
  have h4 : sφ (Nat.fib (k + 3) + Nat.fib k - 1) + 1 < Nat.fib (k + 4) + Nat.fib (k + 1) := by
    exact_mod_cast h3
  omega

theorem ineq3 (k : ℕ) :
    Nat.fib (k + 4) + Nat.fib (k + 1) ≤ sφ (Nat.fib (k + 3) + Nat.fib k) + 1 := by
  have h1 : ((Nat.fib (k + 3) + Nat.fib k : ℕ) : ℝ) * goldenRatio <
      (sφ (Nat.fib (k + 3) + Nat.fib k) : ℝ) + 1 := Nat.lt_floor_add_one _
  push_cast at h1
  have e3 := fib_mul_phi (k + 3)
  rw [show k + 3 + 1 = k + 4 from rfl] at e3
  have e0 := fib_mul_phi k
  have hx2 : ((Nat.fib (k + 3) : ℝ) + Nat.fib k) * goldenRatio =
      Nat.fib (k + 4) + Nat.fib (k + 1) - goldenConj ^ k * (2 * goldenConj + 2) := by
    linear_combination e3 + e0 - goldenConj ^ k * psi_cube
  have hb := psi_bounds
  have hp := psi_pow_le_one k
  have hm : goldenConj ^ k * (2 * goldenConj + 2) ≤ 1 * (2 * goldenConj + 2) :=
    mul_le_mul_of_nonneg_right hp (by linarith)
  have h3 : (Nat.fib (k + 4) : ℝ) + Nat.fib (k + 1) < (sφ (Nat.fib (k + 3) + Nat.fib k) : ℝ) + 2 := by
    nlinarith
  have h4 : Nat.fib (k + 4) + Nat.fib (k + 1) < sφ (Nat.fib (k + 3) + Nat.fib k) + 2 := by
    exact_mod_cast h3
  omega

theorem ineq4 (k : ℕ) : sφ (Nat.fib (k + 4) - 1) + 2 ≤ Nat.fib (k + 5) := by
  have hF : 1 ≤ Nat.fib (k + 4) := Nat.fib_pos.2 (by omega)
  have hx : ((Nat.fib (k + 4) - 1 : ℕ) : ℝ) = Nat.fib (k + 4) - 1 := by
    rw [Nat.cast_sub hF]; push_cast; ring
  have h1 : (sφ (Nat.fib (k + 4) - 1) : ℝ) ≤ ((Nat.fib (k + 4) - 1 : ℕ) : ℝ) * goldenRatio :=
    Nat.floor_le (by positivity)
  rw [hx] at h1
  have e4 := fib_mul_phi (k + 4)
  rw [show k + 4 + 1 = k + 5 from rfl] at e4
  have hb := psi_bounds
  have h2 := neg_abs_le (goldenConj ^ (k + 4))
  have h3 := abs_psi_pow_le (k + 4) 2 (by omega)
  rw [abs_psi] at h3
  have hsq : (-goldenConj) ^ 2 + goldenConj < 0 := by
    have e : (-goldenConj) ^ 2 + goldenConj = goldenConj * (goldenConj + 1) := by ring
    rw [e]; exact mul_neg_of_neg_of_pos (by linarith) (by linarith)
  have hx2 : ((Nat.fib (k + 4) : ℝ) - 1) * goldenRatio =
      Nat.fib (k + 5) - 1 - goldenConj ^ (k + 4) + goldenConj := by
    linear_combination e4 + one_sub_goldenConj
  have h5 : (sφ (Nat.fib (k + 4) - 1) : ℝ) + 1 < Nat.fib (k + 5) := by linarith
  have h6 : sφ (Nat.fib (k + 4) - 1) + 1 < Nat.fib (k + 5) := by exact_mod_cast h5
  omega

/-! ### Basic properties of s -/

theorem sφ_mono : Monotone sφ := fun a b h =>
  Nat.floor_mono (mul_le_mul_of_nonneg_right (by exact_mod_cast h) goldenRatio_pos.le)

theorem sφ_succ (i : ℕ) : sφ i + 1 ≤ sφ (i + 1) := by
  unfold sφ
  rw [← Nat.floor_add_one (by positivity)]
  apply Nat.floor_mono
  push_cast
  nlinarith [one_lt_goldenRatio]

theorem sφ_strictMono : StrictMono sφ := strictMono_nat_of_lt_succ (fun i => sφ_succ i)

theorem le_sφ (i : ℕ) : i ≤ sφ i := by
  induction i with
  | zero => simp
  | succ i ih => have := sφ_succ i; omega

theorem sφ_one : sφ 1 = 1 := by
  unfold sφ
  rw [Nat.floor_eq_iff (by positivity)]
  constructor
  · simpa using one_lt_goldenRatio.le
  · norm_num; exact goldenRatio_lt_two

theorem tφ_strictMono : StrictMono (fun i => sφ i + i) := fun a b h => by
  have := sφ_strictMono h; simp only; omega

/-! ### Beatty's theorem for φ (Rayleigh, from Mathlib) -/

theorem holder : goldenRatio.HolderConjugate (goldenRatio ^ 2) := by
  rw [Real.holderConjugate_iff_eq_conjExponent one_lt_goldenRatio]
  have h1 : goldenRatio - 1 ≠ 0 := sub_ne_zero.2 one_lt_goldenRatio.ne'
  rw [eq_div_iff h1]
  linear_combination goldenRatio * goldenRatio_sq

theorem floor_cast (i : ℕ) : ⌊((i : ℤ) : ℝ) * goldenRatio⌋ = (sφ i : ℤ) := by
  rw [Int.cast_natCast, sφ, Int.natCast_floor_eq_floor (by positivity)]

theorem floor_cast_sq (i : ℕ) : ⌊((i : ℤ) : ℝ) * goldenRatio ^ 2⌋ = (sφ i : ℤ) + i := by
  rw [goldenRatio_sq, Int.cast_natCast, show (i : ℝ) * (goldenRatio + 1) = i * goldenRatio + i by ring,
    Int.floor_add_natCast, ← floor_cast, Int.cast_natCast]

theorem memS (n : ℕ) : ((n : ℤ) ∈ {beattySeq goldenRatio k | k > 0}) ↔ inS n := by
  simp only [Set.mem_setOf_eq, beattySeq]
  constructor
  · rintro ⟨k, hk, hkn⟩
    lift k to ℕ using hk.le
    rw [floor_cast] at hkn
    exact ⟨k, by omega, by exact_mod_cast hkn⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, by omega, floor_cast i⟩

theorem memT (n : ℕ) : ((n : ℤ) ∈ {beattySeq (goldenRatio ^ 2) k | k > 0}) ↔
    ∃ i, 1 ≤ i ∧ sφ i + i = n := by
  simp only [Set.mem_setOf_eq, beattySeq]
  constructor
  · rintro ⟨k, hk, hkn⟩
    lift k to ℕ using hk.le
    rw [floor_cast_sq] at hkn
    exact ⟨k, by omega, by exact_mod_cast hkn⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, by omega, by rw [floor_cast_sq]; push_cast; ring⟩

/-- Every n ≥ 1 is in exactly one of s = A000201 and {s(i) + i} (so t(i) = s(i) + i). -/
theorem beatty (n : ℕ) (hn : 1 ≤ n) :
    (inS n ∧ ¬ ∃ i, 1 ≤ i ∧ sφ i + i = n) ∨ ((∃ i, 1 ≤ i ∧ sφ i + i = n) ∧ ¬ inS n) := by
  have h := Irrational.beattySeq_symmDiff_beattySeq_pos holder goldenRatio_irrational
  have hn' : (n : ℤ) ∈ {n : ℤ | 0 < n} := by simp only [Set.mem_setOf_eq]; omega
  rw [← h, Set.mem_symmDiff, memS, memT] at hn'
  exact hn'

theorem two_not_inS : ¬ inS 2 ∧ inS 1 := by
  refine ⟨?_, ⟨1, le_rfl, sφ_one⟩⟩
  rcases beatty 2 (by norm_num) with ⟨-, h⟩ | ⟨-, h⟩
  · exact absurd ⟨1, le_rfl, by rw [sφ_one]⟩ h
  · exact h

theorem s'_spec (i : ℕ) (hi : 1 ≤ i) : s' (sφ i) = i - 1 := by
  unfold s'
  have h1 := le_sφ i
  have : (range (sφ i)).filter (fun i' => 1 ≤ i' ∧ sφ i' ≤ sφ i - 1) = Ico 1 i := by
    ext x
    simp only [mem_filter, mem_range, mem_Ico]
    constructor
    · rintro ⟨-, hx1, hx2⟩
      refine ⟨hx1, ?_⟩
      by_contra hc
      have := sφ_mono (show i ≤ x by omega)
      have := le_sφ 1
      have := sφ_mono (show 1 ≤ i from hi)
      omega
    · rintro ⟨hx1, hx2⟩
      have := sφ_strictMono hx2
      omega
  rw [this, Nat.card_Ico]

theorem t'_spec (i : ℕ) (hi : 1 ≤ i) : t' (sφ i + i) = i - 1 := by
  unfold t'
  have : (range (sφ i + i)).filter (fun m => 1 ≤ m ∧ ¬ inS m) =
      (Ico 1 i).image (fun j => sφ j + j) := by
    ext m
    simp only [mem_filter, mem_range, mem_image, mem_Ico]
    constructor
    · rintro ⟨hm, hm1, hS⟩
      rcases beatty m hm1 with ⟨h, -⟩ | ⟨⟨j, hj, rfl⟩, -⟩
      · exact absurd h hS
      · refine ⟨j, ⟨hj, ?_⟩, rfl⟩
        by_contra hc
        have := tφ_strictMono.monotone (show i ≤ j by omega)
        try simp only at this
        omega
    · rintro ⟨j, ⟨hj1, hj2⟩, rfl⟩
      have := tφ_strictMono hj2
      try simp only at this
      refine ⟨this, by omega, ?_⟩
      rcases beatty (sφ j + j) (by omega) with ⟨-, h⟩ | ⟨-, h⟩
      · exact absurd ⟨j, hj1, rfl⟩ h
      · exact h
  rw [this, card_image_of_injective _ tφ_strictMono.injective, Nat.card_Ico]

/-! ### Blocks and gaps (Lemma A1) -/

/-- m ∈ B_k = [F(k+3) - 1, F(k+3) + F(k) - 2]. -/
def Bk (k m : ℕ) : Prop := Nat.fib (k + 3) ≤ m + 1 ∧ m + 2 ≤ Nat.fib (k + 3) + Nat.fib k

/-- m ∈ G_k = [F(k+3) + F(k) - 1, F(k+4) - 2]. -/
def Gk (k m : ℕ) : Prop := Nat.fib (k + 3) + Nat.fib k ≤ m + 1 ∧ m + 2 ≤ Nat.fib (k + 4)

def inB (m : ℕ) : Prop := ∃ k, Bk k m

def inG (m : ℕ) : Prop := ∃ k, Gk k m

theorem A1_B (k m : ℕ) (h : Bk k m) :
    Bk (k + 1) (sφ (m + 1)) ∧ Bk (k + 2) (sφ (m + 1) + (m + 1)) := by
  obtain ⟨h1, h2⟩ := h
  have hk : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · have : Nat.fib (0 + 3) = 2 := by decide
      simp only [Nat.fib_zero] at h2
      omega
    · exact hk
  have l1 := ineq1 k
  have l2 := ineq2 k hk
  have m1 : sφ (Nat.fib (k + 3)) ≤ sφ (m + 1) := sφ_mono h1
  have m2 : sφ (m + 1) ≤ sφ (Nat.fib (k + 3) + Nat.fib k - 1) := sφ_mono (by omega)
  have e5 : Nat.fib (k + 5) = Nat.fib (k + 3) + Nat.fib (k + 4) := Nat.fib_add_two
  have e2 : Nat.fib (k + 2) = Nat.fib k + Nat.fib (k + 1) := Nat.fib_add_two
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · show Nat.fib (k + 4) ≤ _; omega
  · show _ ≤ Nat.fib (k + 4) + Nat.fib (k + 1); omega
  · show Nat.fib (k + 5) ≤ _; omega
  · show _ ≤ Nat.fib (k + 5) + Nat.fib (k + 2); omega

theorem A1_G (k m : ℕ) (h : Gk k m) :
    Gk (k + 1) (sφ (m + 1)) ∧ Gk (k + 2) (sφ (m + 1) + (m + 1)) := by
  obtain ⟨h1, h2⟩ := h
  have l3 := ineq3 k
  have l4 := ineq4 k
  have m1 : sφ (Nat.fib (k + 3) + Nat.fib k) ≤ sφ (m + 1) := sφ_mono h1
  have m2 : sφ (m + 1) ≤ sφ (Nat.fib (k + 4) - 1) := sφ_mono (by omega)
  have e5 : Nat.fib (k + 5) = Nat.fib (k + 3) + Nat.fib (k + 4) := Nat.fib_add_two
  have e6 : Nat.fib (k + 6) = Nat.fib (k + 4) + Nat.fib (k + 5) := Nat.fib_add_two
  have e2 : Nat.fib (k + 2) = Nat.fib k + Nat.fib (k + 1) := Nat.fib_add_two
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · show Nat.fib (k + 4) + Nat.fib (k + 1) ≤ _; omega
  · show _ ≤ Nat.fib (k + 5); omega
  · show Nat.fib (k + 5) + Nat.fib (k + 2) ≤ _; omega
  · show _ ≤ Nat.fib (k + 6); omega

/-! ### Blocks and gaps partition the positive integers -/

theorem bracket (m : ℕ) (hm : 1 ≤ m) :
    ∃ k, Nat.fib (k + 3) ≤ m + 1 ∧ m + 2 ≤ Nat.fib (k + 4) := by
  obtain ⟨K, hK, h1, h2⟩ := fib_bracket (m + 1) (by omega)
  have hK3 : 3 ≤ K := by
    by_contra hc
    have : K = 2 := by omega
    subst this
    have : Nat.fib (2 + 1) = 2 := by decide
    omega
  obtain ⟨k, rfl⟩ : ∃ k, K = k + 3 := ⟨K - 3, by omega⟩
  exact ⟨k, h1, by rw [show k + 3 + 1 = k + 4 from rfl] at h2; omega⟩

theorem bracket_unique (k k' m : ℕ) (h1 : Nat.fib (k + 3) ≤ m + 1) (h2 : m + 2 ≤ Nat.fib (k + 4))
    (h1' : Nat.fib (k' + 3) ≤ m + 1) (h2' : m + 2 ≤ Nat.fib (k' + 4)) : k = k' := by
  rcases lt_trichotomy k k' with h | h | h
  · have := Nat.fib_mono (show k + 4 ≤ k' + 3 by omega); omega
  · exact h
  · have := Nat.fib_mono (show k' + 4 ≤ k + 3 by omega); omega

theorem Bk_bracket (k m : ℕ) (h : Bk k m) : Nat.fib (k + 3) ≤ m + 1 ∧ m + 2 ≤ Nat.fib (k + 4) := by
  have e4 : Nat.fib (k + 4) = Nat.fib (k + 2) + Nat.fib (k + 3) := Nat.fib_add_two
  have := Nat.fib_mono (show k ≤ k + 2 by omega)
  exact ⟨h.1, by have := h.2; omega⟩

theorem Gk_bracket (k m : ℕ) (h : Gk k m) : Nat.fib (k + 3) ≤ m + 1 ∧ m + 2 ≤ Nat.fib (k + 4) :=
  ⟨by have := h.1; omega, h.2⟩

theorem disjoint_BG (m : ℕ) (hB : inB m) (hG : inG m) : False := by
  obtain ⟨k, hk⟩ := hB
  obtain ⟨k', hk'⟩ := hG
  have hb := Bk_bracket k m hk
  have hg := Gk_bracket k' m hk'
  have := bracket_unique k k' m hb.1 hb.2 hg.1 hg.2
  subst this
  have := hk.2; have := hk'.1; omega

theorem cover (m : ℕ) (hm : 1 ≤ m) : inB m ∨ inG m := by
  obtain ⟨k, h1, h2⟩ := bracket m hm
  by_cases h : m + 2 ≤ Nat.fib (k + 3) + Nat.fib k
  · exact Or.inl ⟨k, h1, h⟩
  · exact Or.inr ⟨k, by omega, h2⟩

theorem inB_pos (m : ℕ) (h : inB m) : 1 ≤ m := by
  obtain ⟨k, h1, -⟩ := h
  have := Nat.fib_mono (show 3 ≤ k + 3 by omega)
  have : Nat.fib 3 = 2 := by decide
  omega

/-! ### Lemma A2: the words ending in 1 are exactly the blocks -/

theorem A2 (n : ℕ) (hn : 1 ≤ n) : (w n).getLast? = some 1 ↔ inB n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  rcases (show n = 1 ∨ n = 2 ∨ 3 ≤ n by omega) with rfl | rfl | h3
  · rw [w, dif_pos le_rfl]
    simp only [List.getLast?_singleton, Option.some.injEq, zero_ne_one, false_iff]
    intro hB
    exact disjoint_BG 1 hB ⟨0, by decide, by decide⟩
  · rw [w, dif_neg (by norm_num), if_pos rfl]
    simp only [List.getLast?_singleton, true_iff]
    exact ⟨1, by decide, by decide⟩
  · rw [w_ge3 n h3]
    rcases beatty n (by omega) with ⟨⟨i, hi, rfl⟩, -⟩ | ⟨⟨i, hi, rfl⟩, hnS⟩
    · have hi2 : 2 ≤ i := by
        by_contra hc
        have : i = 1 := by omega
        subst this; rw [sφ_one] at h3; omega
      rw [if_pos ⟨i, hi, rfl⟩, getLast?_cons' _ _ (w_ne_nil _), s'_spec i hi]
      obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
      rw [show m + 1 - 1 = m by omega]
      have hm : 1 ≤ m := by omega
      have hlt : m < sφ (m + 1) := by have := le_sφ (m + 1); omega
      rw [ih m hlt hm]
      constructor
      · rintro ⟨k, hk⟩; exact ⟨k + 1, (A1_B k m hk).1⟩
      · intro hB
        rcases cover m hm with h | ⟨k, hk⟩
        · exact h
        · exact (disjoint_BG _ hB ⟨k + 1, (A1_G k m hk).1⟩).elim
    · have hi2 : 2 ≤ i := by
        by_contra hc
        have : i = 1 := by omega
        subst this; rw [sφ_one] at h3; omega
      rw [if_neg hnS, getLast?_cons' _ _ (w_ne_nil _), t'_spec i hi]
      obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
      rw [show m + 1 - 1 = m by omega]
      have hm : 1 ≤ m := by omega
      have hlt : m < sφ (m + 1) + (m + 1) := by omega
      rw [ih m hlt hm]
      constructor
      · rintro ⟨k, hk⟩; exact ⟨k + 2, (A1_B k m hk).2⟩
      · intro hB
        rcases cover m hm with h | ⟨k, hk⟩
        · exact h
        · exact (disjoint_BG _ hB ⟨k + 2, (A1_G k m hk).2⟩).elim

/-! ### Counting the blocks -/

theorem inB_iff_in_bracket (k y : ℕ) (h1 : Nat.fib (k + 3) ≤ y + 1) (h2 : y + 2 ≤ Nat.fib (k + 4)) :
    inB y ↔ y + 2 ≤ Nat.fib (k + 3) + Nat.fib k := by
  constructor
  · rintro ⟨k', hk'⟩
    have hb := Bk_bracket k' y hk'
    have := bracket_unique k k' y h1 h2 hb.1 hb.2
    subst this
    exact hk'.2
  · intro h; exact ⟨k, h1, h⟩

theorem count_inner (k d : ℕ) (hd : d ≤ Nat.fib (k + 2)) :
    Nat.count (fun x => inB (Nat.fib (k + 3) - 1 + x)) d = min d (Nat.fib k) := by
  rw [Nat.count_eq_card_filter_range]
  have hF3 : 1 ≤ Nat.fib (k + 3) := Nat.fib_pos.2 (by omega)
  have e4 : Nat.fib (k + 4) = Nat.fib (k + 2) + Nat.fib (k + 3) := Nat.fib_add_two
  have : (range d).filter (fun x => inB (Nat.fib (k + 3) - 1 + x)) = range (min d (Nat.fib k)) := by
    ext x
    simp only [mem_filter, mem_range]
    constructor
    · rintro ⟨hx, hB⟩
      rw [inB_iff_in_bracket k _ (by omega) (by omega)] at hB
      omega
    · intro hx
      refine ⟨by omega, ?_⟩
      rw [inB_iff_in_bracket k _ (by omega) (by omega)]
      omega
  rw [this, card_range]

theorem not_inB_zero : ¬ inB 0 := fun h => by have := inB_pos 0 h; omega

theorem count_base (k : ℕ) : Nat.count inB (Nat.fib (k + 3) - 1) + 1 = Nat.fib (k + 1) := by
  induction k with
  | zero =>
    have : Nat.fib (0 + 3) - 1 = 1 := by decide
    rw [this, Nat.count_succ, Nat.count_zero, if_neg not_inB_zero]
    simp
  | succ k ih =>
    have e4 : Nat.fib (k + 4) = Nat.fib (k + 2) + Nat.fib (k + 3) := Nat.fib_add_two
    have e2 : Nat.fib (k + 2) = Nat.fib k + Nat.fib (k + 1) := Nat.fib_add_two
    have hF3 : 1 ≤ Nat.fib (k + 3) := Nat.fib_pos.2 (by omega)
    have hmono := Nat.fib_mono (show k ≤ k + 2 by omega)
    rw [show k + 1 + 3 = k + 4 from rfl,
      show Nat.fib (k + 4) - 1 = (Nat.fib (k + 3) - 1) + Nat.fib (k + 2) by omega,
      Nat.count_add, count_inner k _ le_rfl, show k + 1 + 1 = k + 2 from rfl]
    have : min (Nat.fib (k + 2)) (Nat.fib k) = Nat.fib k := by omega
    omega

theorem count_at (k d : ℕ) (hd : d ≤ Nat.fib k) :
    Nat.count inB (Nat.fib (k + 3) - 1 + d) + 1 = Nat.fib (k + 1) + d := by
  have hmono := Nat.fib_mono (show k ≤ k + 2 by omega)
  rw [Nat.count_add, count_inner k d (by omega)]
  have := count_base k
  have : min d (Nat.fib k) = d := by omega
  omega

theorem pred_eq : (fun m => 1 ≤ m ∧ (w m).getLast? = some 1) = inB := by
  funext m
  apply propext
  constructor
  · rintro ⟨hm, h⟩; exact (A2 m hm).1 h
  · intro h; exact ⟨inB_pos m h, (A2 m (inB_pos m h)).2 h⟩

/-- **A344953** in closed form: for 2 ≤ j and F(j) ≤ n < F(j+1), A344953(n) = n + F(j+1) - 1. -/
theorem oeis_A344953 (n j : ℕ) (hj : 2 ≤ j) (h1 : Nat.fib j ≤ n) (h2 : n < Nat.fib (j + 1)) :
    A344953 n = n + Nat.fib (j + 1) - 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  rw [show k + 1 + 1 = k + 2 from rfl] at h2 ⊢
  have hk : 1 ≤ k := by omega
  have e3 : Nat.fib (k + 3) = Nat.fib (k + 1) + Nat.fib (k + 2) := Nat.fib_add_two
  have e2 : Nat.fib (k + 2) = Nat.fib k + Nat.fib (k + 1) := Nat.fib_add_two
  have hF3 : 1 ≤ Nat.fib (k + 3) := Nat.fib_pos.2 (by omega)
  have hd : n - Nat.fib (k + 1) ≤ Nat.fib k := by omega
  have hc := count_at k (n - Nat.fib (k + 1)) hd
  have hB : inB (Nat.fib (k + 3) - 1 + (n - Nat.fib (k + 1))) := ⟨k, by omega, by omega⟩
  have hnth := Nat.nth_count hB
  rw [A344953, pred_eq,
    show n - 1 = Nat.count inB (Nat.fib (k + 3) - 1 + (n - Nat.fib (k + 1))) by omega, hnth]
  omega

end PartI

/-- **OEIS A399022**, formula: for every n ≥ 1 the earliest starting offsets of the distinct
length-n subwords of the Fibonacci word have a largest element t (the last entry T(n, n) of
row n), and t + n = A344953(n). -/
theorem oeis_A399022 (n : ℕ) (hn : 1 ≤ n) :
    ∃ t, IsGreatest {i | FirstOcc n i} t ∧ t + n = A344953 n := by
  obtain ⟨j, hj, h1, h2⟩ := fib_bracket n hn
  have hT := last_first_occurrence j n hj h1 h2
  refine ⟨Nat.fib (j + 1) - 1, ⟨hT.1, fun i hi => hT.2 i hi⟩, ?_⟩
  rw [oeis_A344953 n j hj h1 h2]
  have : 1 ≤ Nat.fib (j + 1) := Nat.fib_pos.2 (by omega)
  omega

/-! ## Part III: row n has exactly n + 1 entries, so T(n, n) is its last entry -/

section PartIII

open Classical

/-- The length-n subwords at a and b coincide. -/
def Same (n a b : ℕ) : Prop := ∀ t < n, f (a + t) = f (b + t)

theorem Same_symm {n a b : ℕ} (h : Same n a b) : Same n b a := fun t ht => (h t ht).symm

theorem Same_trans {n a b c : ℕ} (h1 : Same n a b) (h2 : Same n b c) : Same n a c :=
  fun t ht => (h1 t ht).trans (h2 t ht)

theorem Same_mono {n a b : ℕ} (h : Same (n + 1) a b) : Same n a b := fun t ht => h t (by omega)

theorem firstOcc_iff (n i : ℕ) : FirstOcc n i ↔ ∀ i' < i, ¬ Same n i' i := by
  constructor
  · intro h i' hi' hs
    obtain ⟨t, ht, hne⟩ := h i' hi'
    exact hne (hs t ht)
  · intro h i' hi'
    by_contra hc
    exact h i' hi' (fun t ht => by
      by_contra hne
      exact hc ⟨t, ht, hne⟩)

/-- The earliest offset of the length-n subword at a. -/
noncomputable def fo (n a : ℕ) : ℕ := Nat.find (⟨a, fun _ _ => rfl⟩ : ∃ i, Same n i a)

theorem fo_same (n a : ℕ) : Same n (fo n a) a := Nat.find_spec (⟨a, fun _ _ => rfl⟩ : ∃ i, Same n i a)

theorem fo_min (n a i : ℕ) (h : Same n i a) : fo n a ≤ i := Nat.find_min' _ h

theorem fo_le (n a : ℕ) : fo n a ≤ a := fo_min n a a (fun _ _ => rfl)

theorem fo_first (n a : ℕ) : FirstOcc n (fo n a) := by
  rw [firstOcc_iff]
  intro i' hi' hs
  have := fo_min n a i' (Same_trans hs (fo_same n a))
  omega

theorem fo_congr (n a b : ℕ) (h : Same n a b) : fo n a = fo n b :=
  le_antisymm (fo_min n a _ (Same_trans (fo_same n b) (Same_symm h)))
    (fo_min n b _ (Same_trans (fo_same n a) h))

theorem fo_of_first (n i : ℕ) (h : FirstOcc n i) : fo n i = i := by
  rcases (fo_le n i).lt_or_eq with hlt | heq
  · exact absurd (fo_same n i) ((firstOcc_iff n i).1 h _ hlt)
  · exact heq

theorem FO_zero : {i | FirstOcc 0 i} = {0} := by
  ext i
  simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
  constructor
  · intro h
    by_contra hi
    obtain ⟨t, ht, -⟩ := h 0 (by omega)
    omega
  · rintro rfl i' hi'; omega

theorem FO_bounded (n : ℕ) : ∃ M, ∀ i, FirstOcc n i → i ≤ M := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨0, fun i hi => ?_⟩
    have : i ∈ ({0} : Set ℕ) := FO_zero ▸ hi
    simp at this; omega
  · obtain ⟨j, hj, h1, h2⟩ := fib_bracket n hn
    exact ⟨_, (last_first_occurrence j n hj h1 h2).2⟩

theorem FO_finite (n : ℕ) : {i | FirstOcc n i}.Finite := by
  obtain ⟨M, hM⟩ := FO_bounded n
  exact (Set.finite_Iic M).subset (fun i hi => hM i hi)

theorem fib_strict (K : ℕ) (hK : 2 ≤ K) : Nat.fib K < Nat.fib (K + 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, K = k + 2 := ⟨K - 2, by omega⟩
  have e := Nat.fib_add_two (n := k + 1)
  have : 0 < Nat.fib (k + 1) := Nat.fib_pos.2 (by omega)
  rw [show k + 2 + 1 = k + 1 + 2 from rfl, e, show k + 1 + 1 = k + 2 from rfl]
  omega

/-- Every length has a right special subword (Morse–Hedlund), because first occurrences are
unbounded (`attained`). -/
theorem right_special (n : ℕ) : ∃ a b, Same n a b ∧ f (a + n) ≠ f (b + n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨0, 1, fun t ht => absurd ht (Nat.not_lt_zero _), by decide⟩
  · by_contra hcon
    have H : ∀ a b, Same n a b → f (a + n) = f (b + n) := by
      intro a b hs
      by_contra hne
      exact hcon ⟨a, b, hs, hne⟩
    obtain ⟨Mx, hMx⟩ := FO_bounded n
    have hy : fo n (Mx + 1) < Mx + 1 := by
      rcases (fo_le n (Mx + 1)).lt_or_eq with h | h
      · exact h
      · have := hMx _ (fo_first n (Mx + 1)); omega
    have hshift : ∀ k, Same n (fo n (Mx + 1) + k) (Mx + 1 + k) := by
      intro k
      induction k with
      | zero => simpa using fo_same n (Mx + 1)
      | succ k ih =>
        intro t ht
        by_cases htn : t + 1 < n
        · have := ih (t + 1) htn
          rw [show fo n (Mx + 1) + (k + 1) + t = fo n (Mx + 1) + k + (t + 1) by ring,
            show Mx + 1 + (k + 1) + t = Mx + 1 + k + (t + 1) by ring]
          exact this
        · have := H _ _ ih
          rw [show fo n (Mx + 1) + (k + 1) + t = fo n (Mx + 1) + k + n by omega,
            show Mx + 1 + (k + 1) + t = Mx + 1 + k + n by omega]
          exact this
    have hper : ∀ x, Mx + 1 ≤ x → f (x - (Mx + 1 - fo n (Mx + 1))) = f x := by
      intro x hx
      have := hshift (x - (Mx + 1)) 0 hn
      rw [add_zero, add_zero, show fo n (Mx + 1) + (x - (Mx + 1)) = x - (Mx + 1 - fo n (Mx + 1)) by omega,
        show Mx + 1 + (x - (Mx + 1)) = x by omega] at this
      exact this
    have hK := attained (Mx + 3) (Nat.fib (Mx + 3)) (by omega) le_rfl (fib_strict _ (by omega))
    have hp : Mx + 1 < Nat.fib (Mx + 3 + 1) - 1 := by
      have := lt_fib (Mx + 2)
      rw [show Mx + 2 + 2 = Mx + 3 + 1 by omega] at this
      omega
    apply (firstOcc_iff _ _).1 hK (Nat.fib (Mx + 3 + 1) - 1 - (Mx + 1 - fo n (Mx + 1))) (by omega)
    intro t _
    have := hper (Nat.fib (Mx + 3 + 1) - 1 + t) (by omega)
    rw [show Nat.fib (Mx + 3 + 1) - 1 + t - (Mx + 1 - fo n (Mx + 1)) =
      Nat.fib (Mx + 3 + 1) - 1 - (Mx + 1 - fo n (Mx + 1)) + t by omega] at this
    exact this

theorem card_step (n : ℕ) : {i | FirstOcc n i}.ncard + 1 ≤ {i | FirstOcc (n + 1) i}.ncard := by
  obtain ⟨a, b, hs, hne⟩ := right_special n
  have hA : FirstOcc (n + 1) (fo (n + 1) a) := fo_first _ _
  have hB : FirstOcc (n + 1) (fo (n + 1) b) := fo_first _ _
  have hAB : fo (n + 1) a ≠ fo (n + 1) b := by
    intro h
    apply hne
    have h1 := fo_same (n + 1) a
    have h2 := fo_same (n + 1) b
    rw [← h] at h2
    exact Same_trans (Same_symm h1) h2 n (by omega)
  have himg : fo n '' ({i | FirstOcc (n + 1) i} \ {fo (n + 1) a}) = {i | FirstOcc n i} := by
    ext x
    simp only [Set.mem_image, Set.mem_diff, Set.mem_setOf_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, -, rfl⟩; exact fo_first n i
    · intro hx
      have ex : fo n (fo (n + 1) x) = x := by
        rw [fo_congr n _ x (Same_mono (fo_same (n + 1) x)), fo_of_first n x hx]
      by_cases hxA : fo (n + 1) x = fo (n + 1) a
      · refine ⟨fo (n + 1) b, ⟨hB, fun h => hAB h.symm⟩, ?_⟩
        have e1 : fo n (fo (n + 1) b) = fo n (fo (n + 1) a) :=
          fo_congr n _ _ (Same_trans (Same_mono (fo_same (n + 1) b))
            (Same_trans (Same_symm hs) (Same_symm (Same_mono (fo_same (n + 1) a)))))
        rw [e1, ← hxA, ex]
      · exact ⟨fo (n + 1) x, ⟨fo_first _ _, hxA⟩, ex⟩
  have hfin := FO_finite (n + 1)
  have hfin' : ({i | FirstOcc (n + 1) i} \ {fo (n + 1) a}).Finite := hfin.subset Set.diff_subset
  have hle := Set.ncard_image_le (f := fo n) (hs := hfin')
  rw [himg, Set.ncard_sdiff_singleton_of_mem hA] at hle
  have hpos : 0 < {i | FirstOcc (n + 1) i}.ncard := (Set.ncard_pos hfin).2 ⟨_, hA⟩
  omega

/-- Lower bound p(n) ≥ n + 1. -/
theorem card_lower (n : ℕ) : n + 1 ≤ {i | FirstOcc n i}.ncard := by
  induction n with
  | zero => rw [FO_zero, Set.ncard_singleton]
  | succ n ih => have := card_step n; omega

/-! ### Upper bound p(n) ≤ n + 1 (Lemmas B3, B4) -/

theorem exists_fib_gt (e : ℕ) : ∃ k, e + 2 < Nat.fib (k + 1) :=
  ⟨e + 3, by have := lt_fib (e + 2); rw [show e + 2 + 2 = e + 3 + 1 by omega] at this; exact this⟩

/-- m(e): the m ≥ 3 with F(m) ≤ e + 2 < F(m+1), i.e. e ∈ [F(m) - 2, F(m+1) - 3]. -/
noncomputable def mF (e : ℕ) : ℕ := Nat.find (exists_fib_gt e)

theorem mF_spec (e : ℕ) : 3 ≤ mF e ∧ Nat.fib (mF e) ≤ e + 2 ∧ e + 2 < Nat.fib (mF e + 1) := by
  have h1 : e + 2 < Nat.fib (mF e + 1) := Nat.find_spec (exists_fib_gt e)
  have h3 : 3 ≤ mF e := by
    by_contra hc
    have := Nat.fib_mono (show mF e + 1 ≤ 3 by omega)
    have : Nat.fib 3 = 2 := by decide
    omega
  refine ⟨h3, ?_, h1⟩
  have := Nat.find_min (exists_fib_gt e) (show mF e - 1 < mF e by omega)
  rw [show mF e - 1 + 1 = mF e by omega] at this
  omega

theorem mF_unique (e m : ℕ) (hm : 2 ≤ m) (h1 : Nat.fib m ≤ e + 2) (h2 : e + 2 < Nat.fib (m + 1)) :
    mF e = m := by
  obtain ⟨h3, h4, h5⟩ := mF_spec e
  rcases lt_trichotomy (mF e) m with h | h | h
  · have := Nat.fib_mono (show mF e + 1 ≤ m by omega); omega
  · exact h
  · have := Nat.fib_mono (show m + 1 ≤ mF e by omega); omega

/-- g(e) = e + 1 - F(m(e) - 1) ≤ L(e) (Lemma B3). -/
noncomputable def gF (e : ℕ) : ℕ := e + 1 - Nat.fib (mF e - 1)

theorem gF_facts (e : ℕ) : ∃ k, mF e = k + 3 ∧ Nat.fib (k + 3) ≤ e + 2 ∧ e + 2 < Nat.fib (k + 4) ∧
    gF e = e + 1 - Nat.fib (k + 2) := by
  obtain ⟨h3, h4, h5⟩ := mF_spec e
  obtain ⟨k, hk⟩ : ∃ k, mF e = k + 3 := ⟨mF e - 3, by omega⟩
  refine ⟨k, hk, by rw [← hk]; exact h4, by rw [show k + 4 = mF e + 1 by omega]; exact h5, ?_⟩
  rw [gF, hk, show k + 3 - 1 = k + 2 from rfl]

theorem not_firstF (n i : ℕ) (hn : 1 ≤ n) (hg : n ≤ gF (i + n - 1)) : ¬ FirstOcc n i := by
  obtain ⟨k, -, h4, h5, hgf⟩ := gF_facts (i + n - 1)
  have hc : 1 ≤ Nat.fib (k + 2) := Nat.fib_pos.2 (by omega)
  rw [hgf] at hg
  intro hfo
  obtain ⟨t, ht, hne⟩ := hfo (i - Nat.fib (k + 2)) (by omega)
  apply hne
  rw [← per k (i - Nat.fib (k + 2) + t) (by omega)]
  congr 1
  omega

theorem gF_le (e : ℕ) : gF e ≤ e := by
  obtain ⟨k, -, -, -, hgf⟩ := gF_facts e
  have : 1 ≤ Nat.fib (k + 2) := Nat.fib_pos.2 (by omega)
  omega

theorem gF_lt_imp (n e : ℕ) (h : gF e < n) : e < 5 * n := by
  obtain ⟨k, -, h4, h5, hgf⟩ := gF_facts e
  have e4 : Nat.fib (k + 4) = Nat.fib (k + 2) + Nat.fib (k + 3) := Nat.fib_add_two
  have e3 : Nat.fib (k + 3) = Nat.fib (k + 1) + Nat.fib (k + 2) := Nat.fib_add_two
  have e2 : Nat.fib (k + 2) = Nat.fib k + Nat.fib (k + 1) := Nat.fib_add_two
  have hm : Nat.fib k ≤ Nat.fib (k + 1) := Nat.fib_mono (by omega)
  omega

/-- Ends e ≥ n - 1 with g(e) < n. -/
noncomputable def DF (n : ℕ) : Finset ℕ := (range (5 * n)).filter (fun e => n - 1 ≤ e ∧ gF e < n)

noncomputable def MF (v : ℕ) : Finset ℕ := (range (5 * (v + 1))).filter (fun e => gF e = v)

theorem MF_card (v : ℕ) : (MF v).card = 2 := by
  obtain ⟨J, hJ, h1, h2⟩ := fib_bracket (v + 1) (by omega)
  obtain ⟨J', rfl⟩ : ∃ J', J = J' + 2 := ⟨J - 2, by omega⟩
  have e3 : Nat.fib (J' + 3) = Nat.fib (J' + 1) + Nat.fib (J' + 2) := Nat.fib_add_two
  have e4 : Nat.fib (J' + 4) = Nat.fib (J' + 2) + Nat.fib (J' + 3) := Nat.fib_add_two
  have e5 : Nat.fib (J' + 5) = Nat.fib (J' + 3) + Nat.fib (J' + 4) := Nat.fib_add_two
  have hp : 1 ≤ Nat.fib (J' + 1) := Nat.fib_pos.2 (by omega)
  have hp2 : 1 ≤ Nat.fib (J' + 2) := Nat.fib_pos.2 (by omega)
  have hm12 : Nat.fib (J' + 1) ≤ Nat.fib (J' + 2) := Nat.fib_mono (by omega)
  rw [show J' + 2 + 1 = J' + 3 from rfl] at h2
  have hset : MF v = {v + Nat.fib (J' + 2) - 1, v + Nat.fib (J' + 3) - 1} := by
    ext e
    simp only [MF, mem_filter, mem_range, mem_insert, mem_singleton]
    constructor
    · rintro ⟨-, hg⟩
      obtain ⟨k, -, h4, h5, hgf⟩ := gF_facts e
      rw [hgf] at hg
      have ek3 : Nat.fib (k + 3) = Nat.fib (k + 1) + Nat.fib (k + 2) := Nat.fib_add_two
      have ek4 : Nat.fib (k + 4) = Nat.fib (k + 2) + Nat.fib (k + 3) := Nat.fib_add_two
      have hk1 : k + 1 ≤ J' + 2 := by
        by_contra hc
        have := Nat.fib_mono (show J' + 3 ≤ k + 1 by omega); omega
      have hk2 : J' + 2 < k + 3 := by
        by_contra hc
        have := Nat.fib_mono (show k + 3 ≤ J' + 2 by omega); omega
      have hk0 : 1 ≤ Nat.fib (k + 1) := Nat.fib_pos.2 (by omega)
      rcases (show k = J' + 1 ∨ k = J' by omega) with hk | hk
      · have : Nat.fib (k + 2) = Nat.fib (J' + 3) := by rw [hk]
        right; omega
      · have : Nat.fib (k + 2) = Nat.fib (J' + 2) := by rw [hk]
        left; omega
    · rintro (rfl | rfl)
      · have hm : mF (v + Nat.fib (J' + 2) - 1) = J' + 3 := mF_unique _ _ (by omega) (by omega)
          (by rw [show J' + 3 + 1 = J' + 4 from rfl]; omega)
        have hg : gF (v + Nat.fib (J' + 2) - 1) = v := by
          rw [gF, hm, show J' + 3 - 1 = J' + 2 from rfl]; omega
        exact ⟨by have := gF_lt_imp (v + 1) (v + Nat.fib (J' + 2) - 1) (by omega); omega, hg⟩
      · have hm : mF (v + Nat.fib (J' + 3) - 1) = J' + 4 := mF_unique _ _ (by omega) (by omega)
          (by rw [show J' + 4 + 1 = J' + 5 from rfl]; omega)
        have hg : gF (v + Nat.fib (J' + 3) - 1) = v := by
          rw [gF, hm, show J' + 4 - 1 = J' + 3 from rfl]; omega
        exact ⟨by have := gF_lt_imp (v + 1) (v + Nat.fib (J' + 3) - 1) (by omega); omega, hg⟩
  rw [hset, card_pair (by omega)]

theorem DF_succ (n : ℕ) (hn : 1 ≤ n) : (DF (n + 1)).card + 1 = (DF n).card + (MF n).card := by
  have hmem : n - 1 ∈ DF n := by
    simp only [DF, mem_filter, mem_range]; have := gF_le (n - 1); omega
  have hset : DF (n + 1) = (DF n).erase (n - 1) ∪ MF n := by
    ext e
    simp only [DF, MF, mem_union, mem_erase, mem_filter, mem_range]
    have hge := gF_le e
    constructor
    · rintro ⟨h1, h2, h3⟩
      by_cases hv : gF e = n
      · right; exact ⟨by omega, hv⟩
      · left; have := gF_lt_imp n e (by omega); omega
    · rintro (⟨h1, h2, h3, h4⟩ | ⟨h1, h2⟩)
      · omega
      · omega
  have hdisj : Disjoint ((DF n).erase (n - 1)) (MF n) := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    simp only [DF, MF, mem_erase, mem_filter, mem_range] at h1 h2
    omega
  rw [hset, card_union_of_disjoint hdisj, card_erase_of_mem hmem]
  have : 0 < (DF n).card := card_pos.2 ⟨_, hmem⟩
  omega

theorem DF_card (n : ℕ) (hn : 1 ≤ n) : (DF n).card = n + 1 := by
  induction n, hn using Nat.le_induction with
  | base =>
    have : DF 1 = MF 0 := by
      ext e; simp only [DF, MF, mem_filter, mem_range]; omega
    rw [this, MF_card]
  | succ n hn ih =>
    have := DF_succ n hn
    rw [MF_card] at this
    omega

theorem card_upper (n : ℕ) (hn : 1 ≤ n) : {i | FirstOcc n i}.ncard ≤ n + 1 := by
  have hsub : {i | FirstOcc n i} ⊆ ↑((DF n).image (fun e => e + 1 - n)) := by
    intro i hi
    have hg : gF (i + n - 1) < n := by
      by_contra hc
      exact not_firstF n i hn (by omega) hi
    simp only [coe_image, Set.mem_image, mem_coe, DF, mem_filter, mem_range]
    exact ⟨i + n - 1, ⟨gF_lt_imp n _ hg, by omega, hg⟩, by omega⟩
  calc {i | FirstOcc n i}.ncard ≤ (↑((DF n).image (fun e => e + 1 - n)) : Set ℕ).ncard :=
        Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ = ((DF n).image (fun e => e + 1 - n)).card := Set.ncard_coe_finset _
    _ ≤ (DF n).card := card_image_le
    _ = n + 1 := DF_card n hn

/-- Row n of A399022 has exactly n + 1 entries. -/
theorem row_card (n : ℕ) : {i | FirstOcc n i}.ncard = n + 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [FO_zero, Set.ncard_singleton]
  · exact le_antisymm (card_upper n hn) (card_lower n)

/-- A399022: T(n, k), k = 0..n, the k-th earliest starting offset (in increasing order). -/
noncomputable def T (n k : ℕ) : ℕ := Nat.nth (FirstOcc n) k

theorem T_diag (j n : ℕ) (hj : 2 ≤ j) (h1 : Nat.fib j ≤ n) (h2 : n < Nat.fib (j + 1)) :
    T n n = Nat.fib (j + 1) - 1 := by
  have hT := last_first_occurrence j n hj h1 h2
  have hc : Nat.count (FirstOcc n) (Nat.fib (j + 1) - 1) = n := by
    rw [Nat.count_eq_card_filter_range]
    have hs : (↑((range (Nat.fib (j + 1) - 1)).filter (FirstOcc n)) : Set ℕ) =
        {i | FirstOcc n i} \ {Nat.fib (j + 1) - 1} := by
      ext x
      simp only [coe_filter, mem_range, Set.mem_setOf_eq, Set.mem_diff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h2, by omega⟩
      · rintro ⟨h1, h2⟩; exact ⟨lt_of_le_of_ne (hT.2 x h1) h2, h1⟩
    rw [← Set.ncard_coe_finset, hs, Set.ncard_sdiff_singleton_of_mem hT.1,
      row_card]
    omega
  have := Nat.nth_count hT.1
  rw [hc] at this
  rw [T]; exact this

/-- **OEIS A399022**, formula, with T from the definition of the entry:
T(n, n) + n = A344953(n) for every n ≥ 1. -/
theorem oeis_A399022_T (n : ℕ) (hn : 1 ≤ n) : T n n + n = A344953 n := by
  obtain ⟨j, hj, h1, h2⟩ := fib_bracket n hn
  rw [T_diag j n hj h1 h2, oeis_A344953 n j hj h1 h2]
  have : 1 ≤ Nat.fib (j + 1) := Nat.fib_pos.2 (by omega)
  omega

end PartIII

end A399022

#print axioms A399022.last_first_occurrence
#print axioms A399022.oeis_A344953
#print axioms A399022.oeis_A399022
#print axioms A399022.row_card
#print axioms A399022.oeis_A399022_T
