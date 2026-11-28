/-
OEIS A399466 (R. Sigrist): "Irregular triangle T(n, k), n >= 0, k = 1..A005942(n), read by rows;
the n-th row lists the earliest starting offsets of the A005942(n) distinct subwords of length n
in the Thue-Morse sequence (A010060)."  Formula (empirical):
  T(n, A005942(n)) + n - 1 = A004759(n-2) for any n > 2.

Proof: Opus A, research/A399466/opus-a/PROOF.md.  Formalization: Opus C.

Definitions, as in the entries:
* A010060: A_0 = 0, A_{k+1} = A_k B_k with B_k the complement of A_k (`TA`); t(i) is the i-th
  term (`tm`).
* `fac n i` : the length-n subword at offset i; `FirstOcc n i` : i is the earliest starting
  offset of its subword.  Row n lists these offsets increasingly, k = 1, 2, ..., so
  T(n, k) = `Nat.nth (FirstOcc n) (k - 1)`.
* A005942: its name is the recurrence a(2n) = a(n) + a(n+1), a(2n+1) = 2a(n+1) (n >= 2), with
  the initial terms 1, 2, 4, 6 of its data (`A005942`).
* A004759: "Binary expansion starts 111" (offset 1): `A004759 k = Nat.nth starts111 (k - 1)`,
  `starts111 m` : the first three binary digits of m are 1 1 1 (`Nat.digits`).

The subword complexity of the Thue-Morse word (S. Brlek, Discrete Appl. Math. 24 (1989);
A. de Luca, S. Varricchio, Theoret. Comput. Sci. 63 (1989)) -- that row n has A005942(n) entries,
as the definition of A399466 presupposes -- is PROVED here for n >= 3 (`tm_complexity`), not
imported: the upper bound by Lemma 1 + Lemma 2 of PROOF.md (`complexity_le`), the lower bound
by exhibiting 4 (resp. 2) explicit right special subwords of each length n in (2q, 3q]
(resp. (3q, 4q]), q = 2^b (`step_big`, `card_step_gen`).  The predicates `TMComplexity`,
`TMComplexityLower` and the conditional theorems are kept; `tm_complexity_lower` discharges them.

Main results:
* `oeis_A399466_full (n) (3 ≤ n) :
     Nat.nth (FirstOcc n) (A005942 n - 1) + n - 1 = A004759 (n - 2)`     (no hypothesis);
* `tm_complexity (n) (3 ≤ n) : (Set.range (fac n)).ncard = A005942 n`;
* `upper_unconditional`, `complexity_le`, `A004759_eq` (A004759(k) = k + 6·2^M for
  2^M ≤ k < 2^(M+1), from the definition);
* `oeis_A399466_of_lower`, `oeis_A399466` : the earlier conditional forms.
-/
import Mathlib

open Finset Classical

namespace A399466

/-! ## 1. The Thue–Morse word (A010060) -/

/-- A_k, the first 2^k terms: A_0 = 0, A_{k+1} = A_k B_k, B_k = complement of A_k. -/
def TA : ℕ → List ℕ
  | 0 => [0]
  | k + 1 => TA k ++ (TA k).map (fun x => 1 - x)

theorem TA_length (k : ℕ) : (TA k).length = 2 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [TA, List.length_append, List.length_map, ih, pow_succ]; ring

theorem TA_le_one (k : ℕ) : ∀ x ∈ TA k, x ≤ 1 := by
  induction k with
  | zero => simp [TA]
  | succ k ih =>
    intro x hx
    rw [TA, List.mem_append, List.mem_map] at hx
    rcases hx with hx | ⟨y, -, rfl⟩
    · exact ih x hx
    · omega

theorem TA_prefix_le {k k' : ℕ} (h : k ≤ k') : TA k <+: TA k' := by
  induction k', h using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ k' _ ih => exact ih.trans (List.prefix_append _ _)

theorem getD_prefix {l₁ l₂ : List ℕ} (h : l₁ <+: l₂) {i : ℕ} (hi : i < l₁.length) :
    l₁.getD i 0 = l₂.getD i 0 := by
  obtain ⟨t, rfl⟩ := h
  rw [List.getD_append _ _ _ _ hi]

/-- The Thue–Morse sequence: t(i) is the i-th term of any A_k with 2^k > i (`tm_eq`). -/
def tm (i : ℕ) : ℕ := (TA (i + 1)).getD i 0

theorem lt_two_pow' (i : ℕ) : i < 2 ^ i := by
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ]; omega

theorem tm_eq (i k : ℕ) (h : i < 2 ^ k) : tm i = (TA k).getD i 0 := by
  have hi : i < 2 ^ (i + 1) := by have := lt_two_pow' (i + 1); omega
  unfold tm
  rcases le_total (i + 1) k with hik | hki
  · exact getD_prefix (TA_prefix_le hik) (by rw [TA_length]; exact hi)
  · exact (getD_prefix (TA_prefix_le hki) (by rw [TA_length]; exact h)).symm

theorem tm_le_one (i : ℕ) : tm i ≤ 1 := by
  unfold tm
  by_cases h : i < (TA (i + 1)).length
  · rw [List.getD_eq_getElem _ _ h]; exact TA_le_one _ _ (List.getElem_mem h)
  · rw [List.getD_eq_default _ _ (by omega)]; omega

theorem tm_add_pow (k i : ℕ) (h : i < 2 ^ k) : tm (2 ^ k + i) = 1 - tm i := by
  have hl : i < (TA k).length := by rw [TA_length]; exact h
  rw [tm_eq (2 ^ k + i) (k + 1) (by rw [pow_succ]; omega), tm_eq i k h,
    show TA (k + 1) = TA k ++ (TA k).map (fun x => 1 - x) from rfl,
    List.getD_append_right _ _ _ _ (by rw [TA_length]; omega), TA_length,
    Nat.add_sub_cancel_left, List.getD_eq_getElem _ _ (by simpa using hl), List.getElem_map,
    List.getD_eq_getElem _ _ hl]

theorem tm_zero : tm 0 = 0 := by rw [tm_eq 0 0 (by norm_num)]; rfl

/-- Block structure: t(b·2^a + i) = t(b) + t(i) mod 2 for i < 2^a. -/
theorem tm_block (a b i : ℕ) (hi : i < 2 ^ a) : tm (b * 2 ^ a + i) = (tm b + tm i) % 2 := by
  induction b using Nat.strong_induction_on with
  | _ b ih =>
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · have := tm_le_one i
    rw [zero_mul, zero_add, tm_zero, zero_add, Nat.mod_eq_of_lt (by omega)]
  · obtain ⟨K, h1, h2⟩ : ∃ K, 2 ^ K ≤ b ∧ b < 2 ^ (K + 1) :=
      ⟨Nat.log 2 b, Nat.pow_log_le_self 2 hb.ne', Nat.lt_pow_succ_log_self (by norm_num) b⟩
    obtain ⟨b', rfl⟩ : ∃ b', b = 2 ^ K + b' := ⟨b - 2 ^ K, by omega⟩
    have hb' : b' < 2 ^ K := by rw [pow_succ] at h2; omega
    have e1 : (2 ^ K + b') * 2 ^ a + i = 2 ^ (K + a) + (b' * 2 ^ a + i) := by rw [pow_add]; ring
    have hlt : b' * 2 ^ a + i < 2 ^ (K + a) := by
      rw [pow_add]
      calc b' * 2 ^ a + i < b' * 2 ^ a + 2 ^ a := by omega
        _ = (b' + 1) * 2 ^ a := by ring
        _ ≤ 2 ^ K * 2 ^ a := Nat.mul_le_mul_right _ (by omega)
    rw [e1, tm_add_pow _ _ hlt, ih b' (by omega), tm_add_pow _ _ hb']
    have := tm_le_one b'; have := tm_le_one i
    omega

/-- The first 16 terms. -/
def tmL : List ℕ := [0, 1, 1, 0, 1, 0, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0]

theorem tm_small (i : ℕ) (hi : i < 16) : tm i = tmL.getD i 0 := by
  rw [tm_eq i 4 (by norm_num; omega)]
  have : TA 4 = tmL := by decide
  rw [this]

/-- Equal block patterns give equal factors. -/
theorem occ (b C S J : ℕ) (hCS : ∀ j < J, tm (C + j) = tm (S + j)) (x : ℕ)
    (hx : x < J * 2 ^ b) : tm (C * 2 ^ b + x) = tm (S * 2 ^ b + x) := by
  have hq : 0 < 2 ^ b := Nat.two_pow_pos b
  obtain ⟨j, r, hr, rfl⟩ : ∃ j r, r < 2 ^ b ∧ x = j * 2 ^ b + r :=
    ⟨x / 2 ^ b, x % 2 ^ b, Nat.mod_lt _ hq, (Nat.div_add_mod' x _).symm⟩
  have hj : j < J := by
    by_contra hc
    have : J * 2 ^ b ≤ j * 2 ^ b := Nat.mul_le_mul_right _ (by omega)
    omega
  rw [show C * 2 ^ b + (j * 2 ^ b + r) = (C + j) * 2 ^ b + r by ring,
    show S * 2 ^ b + (j * 2 ^ b + r) = (S + j) * 2 ^ b + r by ring,
    tm_block _ _ _ hr, tm_block _ _ _ hr, hCS j hj]

theorem piece (b C S J : ℕ) (hC : C + J ≤ 16) (hS : S + J ≤ 16)
    (hchk : ∀ j < J, tmL.getD (C + j) 0 = tmL.getD (S + j) 0) (x : ℕ) (hx : x < J * 2 ^ b) :
    tm (C * 2 ^ b + x) = tm (S * 2 ^ b + x) :=
  occ b C S J (fun j hj => by rw [tm_small _ (by omega), tm_small _ (by omega)]; exact hchk j hj) x hx

/-! ## 2. Subwords and earliest offsets -/

/-- The length-n subword at offset i. -/
def fac (n i : ℕ) : Fin n → Fin 2 := fun x => ⟨tm (i + x), Nat.lt_succ_of_le (tm_le_one _)⟩

/-- i is the earliest starting offset of its subword of length n. -/
def FirstOcc (n i : ℕ) : Prop := ∀ i' < i, fac n i' ≠ fac n i

/-- The earliest offsets are in bijection with the distinct subwords. -/
theorem firstOcc_ncard (n : ℕ) : {i | FirstOcc n i}.ncard = (Set.range (fac n)).ncard := by
  have himg : fac n '' {i | FirstOcc n i} = Set.range (fac n) := by
    ext u
    simp only [Set.mem_image, Set.mem_setOf_eq, Set.mem_range]
    constructor
    · rintro ⟨i, -, rfl⟩; exact ⟨i, rfl⟩
    · rintro ⟨i, rfl⟩
      have hex : ∃ j, fac n j = fac n i := ⟨i, rfl⟩
      exact ⟨Nat.find hex, fun i' hi' h => Nat.find_min hex hi' (h.trans (Nat.find_spec hex)),
        Nat.find_spec hex⟩
  rw [← himg, Set.InjOn.ncard_image]
  intro i hi j hj hij
  rcases lt_trichotomy i j with h | h | h
  · exact absurd hij (hj i h)
  · exact h
  · exact absurd hij.symm (hi j h)

/-! ## 3. A005942 and the imported complexity theorem -/

/-- A005942: a(0..3) = 1, 2, 4, 6; a(2n) = a(n) + a(n+1), a(2n+1) = 2a(n+1) for n ≥ 2. -/
def A005942 : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | 2 => 4
  | 3 => 6
  | n + 4 => if (n + 4) % 2 = 0 then A005942 ((n + 4) / 2) + A005942 ((n + 4) / 2 + 1)
      else 2 * A005942 ((n + 4) / 2 + 1)
decreasing_by all_goals omega

/-- **Imported (not formalized):** the Thue–Morse word has A005942(n) distinct subwords of
length n (Brlek 1989; de Luca–Varricchio 1989). -/
def TMComplexity : Prop := ∀ n, (Set.range (fac n)).ncard = A005942 n

theorem A_two : A005942 2 = 4 := by rw [A005942]
theorem A_three : A005942 3 = 6 := by rw [A005942]

theorem A_even (m : ℕ) (hm : 2 ≤ m) : A005942 (2 * m) = A005942 m + A005942 (m + 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  rw [show 2 * (k + 2) = 2 * k + 4 by ring, A005942, if_pos (by omega),
    show (2 * k + 4) / 2 = k + 2 by omega]

theorem A_odd (m : ℕ) (hm : 2 ≤ m) : A005942 (2 * m + 1) = 2 * A005942 (m + 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  rw [show 2 * (k + 2) + 1 = (2 * k + 1) + 4 by ring, A005942, if_neg (by omega),
    show (2 * k + 1 + 4) / 2 = k + 2 by omega]

/-- The differences of A005942 (Opus A's "Consequence"): for 2q < n ≤ 4q, q = 2^b,
a(n+1) - a(n) = 4 if n ≤ 3q and 2 otherwise. -/
theorem A_diff (b n : ℕ) (h1 : 2 * 2 ^ b < n) (h2 : n ≤ 4 * 2 ^ b) :
    A005942 (n + 1) = A005942 n + (if n ≤ 3 * 2 ^ b then 4 else 2) := by
  induction b generalizing n with
  | zero =>
    have a4 : A005942 4 = 10 := by rw [show 4 = 2 * 2 by rfl, A_even 2 le_rfl, A_two, A_three]
    have a5 : A005942 5 = 12 := by rw [show 5 = 2 * 2 + 1 by rfl, A_odd 2 le_rfl, A_three]
    simp only [pow_zero, mul_one] at h1 h2 ⊢
    rcases (show n = 3 ∨ n = 4 by omega) with rfl | rfl
    · rw [a4, A_three]; rfl
    · rw [a5, a4]; rfl
  | succ b ih =>
    rw [pow_succ] at h1 h2 ⊢
    have hq := Nat.two_pow_pos b
    rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · rw [A_odd m (by omega), A_even m (by omega)]
      have ih' := ih m (by omega) (by omega)
      split_ifs at ih' ⊢ <;> omega
    · rw [show 2 * m + 1 + 1 = 2 * (m + 1) by ring, A_even (m + 1) (by omega), A_odd m (by omega)]
      have ih' := ih (m + 1) (by omega) (by omega)
      split_ifs at ih' ⊢ <;> omega

/-! ## 4. The lower bound for L: explicit earlier occurrences -/

/-- The scale of e ≥ 8: q = 2^b with 8q ≤ e < 16q (h = 2q in PROOF.md). -/
def qq (e : ℕ) : ℕ := 2 ^ (Nat.log 2 e - 3)

theorem pow3 (b : ℕ) : 2 ^ (b + 3) = 8 * 2 ^ b := by rw [pow_add]; ring

theorem qq_eq (e b : ℕ) (h1 : 8 * 2 ^ b ≤ e) (h2 : e < 16 * 2 ^ b) : qq e = 2 ^ b := by
  have : Nat.log 2 e = b + 3 := Nat.log_eq_of_pow_le_of_lt_pow (by rw [pow3]; omega)
    (by rw [show b + 3 + 1 = b + 4 from rfl, pow_add]; norm_num; omega)
  rw [qq, this, Nat.add_sub_cancel]

theorem exist_scale (e : ℕ) (he : 8 ≤ e) : ∃ b, 8 * 2 ^ b ≤ e ∧ e < 16 * 2 ^ b := by
  have hL : 3 ≤ Nat.log 2 e := Nat.le_log_of_pow_le (by norm_num) (by norm_num; omega)
  have h1 := Nat.pow_log_le_self 2 (show e ≠ 0 by omega)
  have h2 := Nat.lt_pow_succ_log_self (show 1 < 2 by norm_num) e
  obtain ⟨b, hb⟩ : ∃ b, Nat.log 2 e = b + 3 := ⟨Nat.log 2 e - 3, by omega⟩
  rw [hb] at h1 h2
  rw [pow3] at h1
  rw [Nat.succ_eq_add_one, show b + 3 + 1 = b + 4 from rfl, pow_add] at h2
  norm_num at h2
  exact ⟨b, h1, by omega⟩

theorem two_pow_lt (b b' : ℕ) (h : b < b') : 2 * 2 ^ b ≤ 2 ^ b' := by
  calc 2 * 2 ^ b = 2 ^ (b + 1) := by ring
    _ ≤ 2 ^ b' := Nat.pow_le_pow_right (by norm_num) h

def cL : List ℕ := [1, 2, 2, 3, 3, 4, 6, 6]
def sL : List ℕ := [0, 0, 1, 0, 0, 2, 0, 0]

/-- c(e): the suffix t[c(e)..e] of t[0..e] occurs earlier, at s(e) (`occ_all`). -/
def cpos (e : ℕ) : ℕ :=
  if e < 8 then cL.getD e 0 else
  if e < 10 * qq e then 6 * qq e else if e < 12 * qq e then 8 * qq e else
  if e < 13 * qq e then 10 * qq e else if e < 14 * qq e then 11 * qq e else 12 * qq e

def spos (e : ℕ) : ℕ :=
  if e < 8 then sL.getD e 0 else
  if e < 10 * qq e then 0 else if e < 12 * qq e then 4 * qq e else
  if e < 13 * qq e then 3 * qq e else if e < 14 * qq e then 2 * qq e else 0

/-- g(e) = e + 1 - c(e) ≤ L(e) (Lemma 1 of PROOF.md). -/
def g (e : ℕ) : ℕ := e + 1 - cpos e

theorem cpos_big (e b : ℕ) (h1 : 8 * 2 ^ b ≤ e) (h2 : e < 16 * 2 ^ b) :
    cpos e = if e < 10 * 2 ^ b then 6 * 2 ^ b else if e < 12 * 2 ^ b then 8 * 2 ^ b else
      if e < 13 * 2 ^ b then 10 * 2 ^ b else if e < 14 * 2 ^ b then 11 * 2 ^ b
      else 12 * 2 ^ b := by
  have := Nat.two_pow_pos b
  rw [cpos, if_neg (by omega), qq_eq e b h1 h2]

theorem spos_big (e b : ℕ) (h1 : 8 * 2 ^ b ≤ e) (h2 : e < 16 * 2 ^ b) :
    spos e = if e < 10 * 2 ^ b then 0 else if e < 12 * 2 ^ b then 4 * 2 ^ b else
      if e < 13 * 2 ^ b then 3 * 2 ^ b else if e < 14 * 2 ^ b then 2 * 2 ^ b else 0 := by
  have := Nat.two_pow_pos b
  rw [spos, if_neg (by omega), qq_eq e b h1 h2]

theorem small_facts :
    (∀ e < 8, sL.getD e 0 < cL.getD e 0) ∧ (∀ e < 8, e ≤ cL.getD e 0 + 1) ∧
    (∀ e < 8, sL.getD e 0 ≤ 2) ∧ (∀ e < 8, 1 ≤ cL.getD e 0) ∧
    (∀ e < 8, e + 1 - cL.getD e 0 ≤ 2) ∧
    (∀ e < 8, ∀ x < 2, cL.getD e 0 + x ≤ e →
      tmL.getD (cL.getD e 0 + x) 0 = tmL.getD (sL.getD e 0 + x) 0) := by decide

/-- Lemma 1: t[c(e)..e] = t[s(e)..s(e)+e-c(e)] and s(e) < c(e). -/
theorem occ_all (e : ℕ) :
    spos e < cpos e ∧ ∀ x, cpos e + x ≤ e → tm (cpos e + x) = tm (spos e + x) := by
  obtain ⟨f1, f2, f3, -, -, f6⟩ := small_facts
  by_cases he : e < 8
  · have hc : cpos e = cL.getD e 0 := by rw [cpos, if_pos he]
    have hs : spos e = sL.getD e 0 := by rw [spos, if_pos he]
    rw [hc, hs]
    refine ⟨f1 e he, fun x hx => ?_⟩
    have h2 := f2 e he
    have h3 := f3 e he
    rw [tm_small _ (by omega), tm_small _ (by omega)]
    exact f6 e he x (by omega) hx
  · obtain ⟨b, h1, h2⟩ := exist_scale e (by omega)
    have hq := Nat.two_pow_pos b
    rw [cpos_big e b h1 h2, spos_big e b h1 h2]
    split_ifs with c1 c2 c3 c4
    · refine ⟨by omega, fun x hx => ?_⟩
      have := piece b 6 0 4 (by norm_num) (by norm_num) (by decide) x (by omega)
      rwa [zero_mul] at this
    · exact ⟨by omega, fun x hx => piece b 8 4 4 (by norm_num) (by norm_num) (by decide) x (by omega)⟩
    · exact ⟨by omega, fun x hx => piece b 10 3 3 (by norm_num) (by norm_num) (by decide) x (by omega)⟩
    · exact ⟨by omega, fun x hx => piece b 11 2 3 (by norm_num) (by norm_num) (by decide) x (by omega)⟩
    · refine ⟨by omega, fun x hx => ?_⟩
      have := piece b 12 0 4 (by norm_num) (by norm_num) (by decide) x (by omega)
      rwa [zero_mul] at this

/-- If g(e) ≥ n for the end e = i+n-1, the subword at i occurs earlier. -/
theorem not_first (n i : ℕ) (hn : 1 ≤ n) (hg : n ≤ g (i + n - 1)) : ¬ FirstOcc n i := by
  intro hfo
  obtain ⟨hsc, hocc⟩ := occ_all (i + n - 1)
  have hc : cpos (i + n - 1) ≤ i := by unfold g at hg; omega
  refine hfo (spos (i + n - 1) + (i - cpos (i + n - 1))) (by omega) ?_
  funext x
  apply Fin.ext
  simp only [fac]
  have := hocc (i - cpos (i + n - 1) + x) (by have := x.2; omega)
  rw [show cpos (i + n - 1) + (i - cpos (i + n - 1) + x) = i + x by omega] at this
  rw [this]; congr 1; omega

/-! ## 5. Values of g -/

theorem g_le (e : ℕ) : g e ≤ e := by
  obtain ⟨-, -, -, f4, -, -⟩ := small_facts
  unfold g
  by_cases he : e < 8
  · rw [cpos, if_pos he]; have := f4 e he; omega
  · obtain ⟨b, h1, h2⟩ := exist_scale e (by omega)
    have hq := Nat.two_pow_pos b
    rw [cpos_big e b h1 h2]; split_ifs <;> omega

theorem g_small (e : ℕ) (he : e < 8) : g e ≤ 2 := by
  obtain ⟨-, -, -, -, f5, -⟩ := small_facts
  unfold g; rw [cpos, if_pos he]; exact f5 e he

theorem g_big (e b : ℕ) (h1 : 8 * 2 ^ b ≤ e) (h2 : e < 16 * 2 ^ b) :
    2 * 2 ^ b + 1 ≤ g e ∧ g e ≤ 4 * 2 ^ b ∧ (14 * 2 ^ b ≤ e → g e = e + 1 - 12 * 2 ^ b) := by
  have hq := Nat.two_pow_pos b
  unfold g
  rw [cpos_big e b h1 h2]
  refine ⟨?_, ?_, ?_⟩ <;> split_ifs <;> omega

theorem g_lt_imp (n e : ℕ) (hn : 1 ≤ n) (h : g e < n) : e < 8 * n := by
  by_cases he : e < 8
  · omega
  · obtain ⟨b, h1, h2⟩ := exist_scale e (by omega)
    have := (g_big e b h1 h2).1
    omega

theorem scale_unique (e b b' : ℕ) (h1 : 8 * 2 ^ b ≤ e) (h2 : e < 16 * 2 ^ b)
    (h1' : 8 * 2 ^ b' ≤ e) (h2' : e < 16 * 2 ^ b') : b = b' := by
  rcases lt_trichotomy b b' with h | h | h
  · have := two_pow_lt b b' h; omega
  · exact h
  · have := two_pow_lt b' b h; omega

/-! ## 6. Counting (Lemma 2) -/

/-- Ends e ≥ n - 1 with g(e) < n (they are all < 8n by `g_lt_imp`). -/
def Ce (n : ℕ) : Finset ℕ := (range (8 * n)).filter (fun e => n - 1 ≤ e ∧ g e < n)

/-- The e with g(e) = v. -/
def Mv (v : ℕ) : Finset ℕ := (range (8 * (v + 1))).filter (fun e => g e = v)

theorem Ce_succ (n : ℕ) (hn : 1 ≤ n) : (Ce (n + 1)).card + 1 = (Ce n).card + (Mv n).card := by
  have hmem : n - 1 ∈ Ce n := by
    simp only [Ce, mem_filter, mem_range]; have := g_le (n - 1); omega
  have hset : Ce (n + 1) = (Ce n).erase (n - 1) ∪ Mv n := by
    ext e
    simp only [Ce, Mv, mem_union, mem_erase, mem_filter, mem_range]
    have hge := g_le e
    constructor
    · rintro ⟨h1, h2, h3⟩
      by_cases hv : g e = n
      · right; exact ⟨by omega, hv⟩
      · left; have := g_lt_imp n e hn (by omega); omega
    · rintro (⟨h1, h2, h3, h4⟩ | ⟨h1, h2⟩)
      · omega
      · omega
  have hdisj : Disjoint ((Ce n).erase (n - 1)) (Mv n) := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    simp only [Ce, Mv, mem_erase, mem_filter, mem_range] at h1 h2
    omega
  rw [hset, card_union_of_disjoint hdisj, card_erase_of_mem hmem]
  have : 0 < (Ce n).card := card_pos.2 ⟨_, hmem⟩
  omega

theorem Mv_card (v b : ℕ) (h1 : 2 * 2 ^ b < v) (h2 : v ≤ 4 * 2 ^ b) :
    (Mv v).card = if v ≤ 3 * 2 ^ b then 5 else 3 := by
  have hq := Nat.two_pow_pos b
  have hinj : Function.Injective (fun C => C * 2 ^ b + v - 1) := by
    intro x y h
    simp only at h
    have : x * 2 ^ b = y * 2 ^ b := by omega
    exact Nat.eq_of_mul_eq_mul_right hq this
  have key : ∀ e, e ∈ Mv v ↔ (e = 6 * 2 ^ b + v - 1 ∨ e = 8 * 2 ^ b + v - 1 ∨
      e = 12 * 2 ^ b + v - 1 ∨ (v ≤ 3 * 2 ^ b ∧ (e = 10 * 2 ^ b + v - 1 ∨ e = 11 * 2 ^ b + v - 1))) := by
    intro e
    simp only [Mv, mem_filter, mem_range]
    constructor
    · rintro ⟨he, hg⟩
      have h8 : 8 ≤ e := by
        by_contra hc; have := g_small e (by omega); omega
      obtain ⟨b', hb1, hb2⟩ := exist_scale e h8
      have hgb := g_big e b' hb1 hb2
      have hbb : b' = b := by
        rcases lt_trichotomy b' b with h | h | h
        · have := two_pow_lt b' b h; omega
        · exact h
        · have := two_pow_lt b b' h; omega
      subst hbb
      unfold g at hg
      rw [cpos_big e b' hb1 hb2] at hg
      split_ifs at hg <;> omega
    · intro h
      have hb1 : 8 * 2 ^ b ≤ e := by omega
      have hb2 : e < 16 * 2 ^ b := by omega
      refine ⟨by omega, ?_⟩
      unfold g
      rw [cpos_big e b hb1 hb2]
      split_ifs <;> omega
  split_ifs with hv
  · have : Mv v = ({6, 8, 10, 11, 12} : Finset ℕ).image (fun C => C * 2 ^ b + v - 1) := by
      ext e; rw [key e]; simp only [mem_image, mem_insert, mem_singleton]
      constructor
      · rintro (h | h | h | ⟨-, h | h⟩) <;> subst h <;> simp
      · rintro ⟨C, hC, rfl⟩
        rcases hC with rfl | rfl | rfl | rfl | rfl <;> simp [hv]
    rw [this, card_image_of_injective _ hinj]; rfl
  · have : Mv v = ({6, 8, 12} : Finset ℕ).image (fun C => C * 2 ^ b + v - 1) := by
      ext e; rw [key e]; simp only [mem_image, mem_insert, mem_singleton]
      constructor
      · rintro (h | h | h | ⟨h', -⟩)
        · subst h; simp
        · subst h; simp
        · subst h; simp
        · exact absurd h' hv
      · rintro ⟨C, hC, rfl⟩
        rcases hC with rfl | rfl | rfl <;> simp
    rw [this, card_image_of_injective _ hinj]; rfl

theorem Ce_three : (Ce 3).card = 6 := by
  have : Ce 3 = Ico 2 8 := by
    ext e
    simp only [Ce, mem_filter, mem_range, mem_Ico]
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨by omega, ?_⟩
      by_contra hc
      obtain ⟨b, hb1, hb2⟩ := exist_scale e (by omega)
      have := (g_big e b hb1 hb2).1
      have := Nat.two_pow_pos b
      omega
    · rintro ⟨h1, h2⟩
      have := g_small e h2
      omega
  rw [this]; rfl

theorem dyadic (n : ℕ) (hn : 3 ≤ n) : ∃ b, 2 * 2 ^ b < n ∧ n ≤ 4 * 2 ^ b := by
  have hL : 1 ≤ Nat.log 2 (n - 1) := Nat.le_log_of_pow_le (by norm_num) (by norm_num; omega)
  have h1 := Nat.pow_log_le_self 2 (show n - 1 ≠ 0 by omega)
  have h2 := Nat.lt_pow_succ_log_self (show 1 < 2 by norm_num) (n - 1)
  obtain ⟨b, hb⟩ : ∃ b, Nat.log 2 (n - 1) = b + 1 := ⟨Nat.log 2 (n - 1) - 1, by omega⟩
  rw [hb] at h1 h2
  rw [Nat.succ_eq_add_one, pow_succ, pow_succ] at h2
  rw [pow_succ] at h1
  exact ⟨b, by omega, by omega⟩

/-- Lemma 2: #{e ≥ n - 1 : g(e) < n} = A005942(n) for n ≥ 3. -/
theorem Ce_eq (n : ℕ) (hn : 3 ≤ n) : (Ce n).card = A005942 n := by
  induction n, hn using Nat.le_induction with
  | base => rw [Ce_three, A_three]
  | succ n hn ih =>
    obtain ⟨b, hb1, hb2⟩ := dyadic n hn
    have h1 := Ce_succ n (by omega)
    rw [Mv_card n b hb1 hb2] at h1
    rw [A_diff b n hb1 hb2]
    split_ifs at h1 ⊢ <;> omega

/-! ## 7. A004759 -/

/-- "Binary expansion starts 111". -/
def starts111 (m : ℕ) : Prop := ((Nat.digits 2 m).reverse.take 3) = [1, 1, 1]

/-- A004759 (offset 1). -/
noncomputable def A004759 (k : ℕ) : ℕ := Nat.nth starts111 (k - 1)

theorem starts111_small (m : ℕ) (hm : m < 8) : starts111 m ↔ m = 7 := by
  interval_cases m <;> simp [starts111, Nat.digits_def']

theorem starts111_div (m : ℕ) (hm : 8 ≤ m) : starts111 m ↔ starts111 (m / 2) := by
  unfold starts111
  rw [Nat.digits_def' (by norm_num) (by omega), List.reverse_cons, List.take_append_of_le_length]
  rw [List.length_reverse]
  by_contra hc
  have h := (Nat.digits_length_le_iff (b := 2) (k := 2) (by norm_num) (m / 2)).1 (by omega)
  have h4 : (2 : ℕ) ^ 2 = 4 := by norm_num
  rw [h4] at h
  omega

theorem starts111_iff (m : ℕ) : starts111 m ↔ ∃ M, 7 * 2 ^ M ≤ m ∧ m < 8 * 2 ^ M := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  by_cases hm : m < 8
  · rw [starts111_small m hm]
    constructor
    · rintro rfl; exact ⟨0, by norm_num, by norm_num⟩
    · rintro ⟨M, h1, h2⟩
      rcases Nat.eq_zero_or_pos M with rfl | hM
      · simp at h1 h2; omega
      · have := two_pow_lt 0 M hM; simp at this; omega
  · rw [starts111_div m (by omega), ih (m / 2) (by omega)]
    constructor
    · rintro ⟨M, h1, h2⟩
      exact ⟨M + 1, by rw [pow_succ]; omega, by rw [pow_succ]; omega⟩
    · rintro ⟨M, h1, h2⟩
      rcases Nat.eq_zero_or_pos M with rfl | hM
      · simp at h1 h2; omega
      · obtain ⟨M', rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
        rw [pow_succ] at h1 h2
        exact ⟨M', by omega, by omega⟩

theorem starts_in (M x : ℕ) (hx : x < 7 * 2 ^ M) : starts111 (7 * 2 ^ M + x) ↔ x < 2 ^ M := by
  rw [starts111_iff]
  constructor
  · rintro ⟨M', h1, h2⟩
    rcases lt_trichotomy M' M with h | h | h
    · have := two_pow_lt M' M h; omega
    · subst h; omega
    · have := two_pow_lt M M' h; omega
  · intro h; exact ⟨M, by omega, by omega⟩

theorem count_inner (M d : ℕ) (hd : d ≤ 7 * 2 ^ M) :
    Nat.count (fun x => starts111 (7 * 2 ^ M + x)) d = min d (2 ^ M) := by
  rw [Nat.count_eq_card_filter_range]
  have : (range d).filter (fun x => starts111 (7 * 2 ^ M + x)) = range (min d (2 ^ M)) := by
    ext x
    simp only [mem_filter, mem_range]
    constructor
    · rintro ⟨hx, h⟩; rw [starts_in M x (by omega)] at h; omega
    · intro hx; exact ⟨by omega, (starts_in M x (by omega)).2 (by omega)⟩
  rw [this, card_range]

theorem count_base (M : ℕ) : Nat.count starts111 (7 * 2 ^ M) + 1 = 2 ^ M := by
  induction M with
  | zero =>
    rw [Nat.count_eq_card_filter_range]
    have : (range (7 * 2 ^ 0)).filter starts111 = ∅ := by
      ext x
      simp only [mem_filter, mem_range, Finset.notMem_empty, iff_false, not_and]
      intro hx h
      rw [starts111_small x (by omega)] at h
      omega
    rw [this]; rfl
  | succ M ih =>
    rw [show 7 * 2 ^ (M + 1) = 7 * 2 ^ M + 7 * 2 ^ M by ring, Nat.count_add,
      count_inner M _ le_rfl, pow_succ]
    have : min (7 * 2 ^ M) (2 ^ M) = 2 ^ M := by omega
    omega

/-- A004759(k) = k + 6·2^⌊log₂ k⌋, from the definition. -/
theorem A004759_eq (k M : ℕ) (h1 : 2 ^ M ≤ k) (h2 : k < 2 ^ (M + 1)) :
    A004759 k = k + 6 * 2 ^ M := by
  rw [pow_succ] at h2
  have hS : starts111 (7 * 2 ^ M + (k - 2 ^ M)) := (starts_in M _ (by omega)).2 (by omega)
  have hc : Nat.count starts111 (7 * 2 ^ M + (k - 2 ^ M)) = k - 1 := by
    rw [Nat.count_add, count_inner M _ (by omega)]
    have := count_base M
    have : min (k - 2 ^ M) (2 ^ M) = k - 2 ^ M := by omega
    omega
  rw [A004759, ← hc, Nat.nth_count hS]
  omega

/-! ## 8. The formula -/

/-- Start offsets i whose end e = i + n - 1 has g(e) < n. -/
def Cs (n : ℕ) : Finset ℕ := (Ce n).image (fun e => e + 1 - n)

theorem Cs_card (n : ℕ) (hn : 1 ≤ n) : (Cs n).card = (Ce n).card := by
  apply card_image_of_injOn
  intro a ha b hb h
  simp only [Ce, coe_filter, Set.mem_setOf_eq, mem_range] at ha hb
  simp only at h
  omega

theorem mem_Cs (n i : ℕ) (hn : 1 ≤ n) : i ∈ Cs n ↔ g (i + n - 1) < n := by
  simp only [Cs, Ce, mem_image, mem_filter, mem_range]
  constructor
  · rintro ⟨e, ⟨h1, h2, h3⟩, rfl⟩
    rw [show e + 1 - n + n - 1 = e by omega]; exact h3
  · intro h
    exact ⟨i + n - 1, ⟨g_lt_imp n _ hn h, by omega, h⟩, by omega⟩

theorem FO_subset (n i : ℕ) (hn : 1 ≤ n) (h : FirstOcc n i) : i ∈ Cs n := by
  rw [mem_Cs n i hn]
  by_contra hc
  exact not_first n i hn (by omega) h

/-- Everything with g(e) < n ends at most at E = n - 2 + 6H, H = 2^M ≤ n - 2 < 2^(M+1). -/
theorem upper_g (n M : ℕ) (h1 : 2 ^ M ≤ n - 2) (h2 : n - 2 < 2 ^ (M + 1)) (hn : 3 ≤ n) (e : ℕ)
    (he : g e < n) : e ≤ n - 2 + 6 * 2 ^ M := by
  by_contra hc
  have hH := Nat.two_pow_pos M
  obtain ⟨b', hb1, hb2⟩ := exist_scale e (by omega)
  have hgb := g_big e b' hb1 hb2
  rw [pow_succ] at h2
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp at h1 h2; omega
  · obtain ⟨q, rfl⟩ : ∃ q, M = q + 1 := ⟨M - 1, by omega⟩
    rw [pow_succ] at h1 h2 hc
    have hq := Nat.two_pow_pos q
    by_cases hlt : e < 16 * 2 ^ q
    · have := scale_unique e b' q hb1 hb2 (by omega) hlt
      subst this
      have := hgb.2.2 (by omega)
      omega
    · have hbq : q < b' := by
        by_contra hc'
        have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (show b' ≤ q by omega)
        omega
      have := two_pow_lt q b' hbq
      omega

theorem attained_g (n M : ℕ) (h1 : 2 ^ M ≤ n - 2) (h2 : n - 2 < 2 ^ (M + 1)) (hn : 3 ≤ n) :
    g (n - 2 + 6 * 2 ^ M) < n := by
  rw [pow_succ] at h2
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp at h1 h2
    have : n = 3 := by omega
    subst this
    have := g_small 7 (by norm_num)
    simpa using (show g 7 < 3 by omega)
  · obtain ⟨q, rfl⟩ : ∃ q, M = q + 1 := ⟨M - 1, by omega⟩
    rw [pow_succ] at h1 h2 ⊢
    have hq := Nat.two_pow_pos q
    have hgb := g_big (n - 2 + 6 * (2 ^ q * 2)) q (by omega) (by omega)
    have := hgb.2.2 (by omega)
    omega

theorem log_bracket (k : ℕ) (hk : 1 ≤ k) : ∃ M, 2 ^ M ≤ k ∧ k < 2 ^ (M + 1) :=
  ⟨Nat.log 2 k, Nat.pow_log_le_self 2 (by omega), Nat.lt_pow_succ_log_self (by norm_num) k⟩

/-- Unconditionally: no subword of length n first occurs after A004759(n-2) - n + 1. -/
theorem upper_unconditional (n : ℕ) (hn : 3 ≤ n) (i : ℕ) (h : FirstOcc n i) :
    i + n - 1 ≤ A004759 (n - 2) := by
  obtain ⟨M, h1, h2⟩ := log_bracket (n - 2) (by omega)
  have hg := (mem_Cs n i (by omega)).1 (FO_subset n i (by omega) h)
  have := upper_g n M h1 h2 hn _ hg
  rw [A004759_eq (n - 2) M h1 h2]
  omega

/-- Unconditionally: at most A005942(n) distinct subwords of length n (n ≥ 3). -/
theorem complexity_le (n : ℕ) (hn : 3 ≤ n) : (Set.range (fac n)).ncard ≤ A005942 n := by
  rw [← firstOcc_ncard]
  calc {i | FirstOcc n i}.ncard ≤ (↑(Cs n) : Set ℕ).ncard :=
        Set.ncard_le_ncard (fun i hi => FO_subset n i (by omega) hi) (Finset.finite_toSet _)
    _ = A005942 n := by rw [Set.ncard_coe_finset, Cs_card n (by omega), Ce_eq n hn]

/-- The only imported input actually used: at least A005942(n) distinct subwords (n ≥ 3). -/
def TMComplexityLower : Prop := ∀ n, 3 ≤ n → A005942 n ≤ (Set.range (fac n)).ncard

theorem lower_of_complexity (hC : TMComplexity) : TMComplexityLower := fun n _ => (hC n).ge

/-- Under the lower bound, the Thue–Morse complexity is exactly A005942(n) for n ≥ 3. -/
theorem complexity_eq (hC : TMComplexityLower) (n : ℕ) (hn : 3 ≤ n) :
    (Set.range (fac n)).ncard = A005942 n := le_antisymm (complexity_le n hn) (hC n hn)

/-- **OEIS A399466**, formula, conditional on the lower half of the imported complexity theorem:
T(n, A005942(n)) + n - 1 = A004759(n-2) for every n ≥ 3. -/
theorem oeis_A399466_of_lower (hC : TMComplexityLower) (n : ℕ) (hn : 3 ≤ n) :
    Nat.nth (FirstOcc n) (A005942 n - 1) + n - 1 = A004759 (n - 2) := by
  obtain ⟨M, h1, h2⟩ := log_bracket (n - 2) (by omega)
  have hH := Nat.two_pow_pos M
  set i0 := 6 * 2 ^ M - 1 with hi0
  have hFO : {i | FirstOcc n i} = ↑(Cs n) := by
    apply Set.eq_of_subset_of_ncard_le (fun i hi => FO_subset n i (by omega) hi)
    rw [Set.ncard_coe_finset, Cs_card n (by omega), Ce_eq n hn, firstOcc_ncard]
    exact hC n hn
  have hmem : ∀ i, FirstOcc n i ↔ i ∈ Cs n := fun i => by
    rw [← Finset.mem_coe, ← hFO]; rfl
  have hup : ∀ i ∈ Cs n, i ≤ i0 := by
    intro i hi
    have := upper_g n M h1 h2 hn _ ((mem_Cs n i (by omega)).1 hi)
    omega
  have hi0m : i0 ∈ Cs n := by
    rw [mem_Cs n i0 (by omega), show i0 + n - 1 = n - 2 + 6 * 2 ^ M by omega]
    exact attained_g n M h1 h2 hn
  have hcount : Nat.count (FirstOcc n) i0 = A005942 n - 1 := by
    rw [Nat.count_eq_card_filter_range]
    have : (range i0).filter (FirstOcc n) = (Cs n).erase i0 := by
      ext x
      simp only [mem_filter, mem_range, mem_erase, hmem]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨lt_of_le_of_ne (hup x h2) h1, h2⟩
    rw [this, card_erase_of_mem hi0m, Cs_card n (by omega), Ce_eq n hn]
  rw [← hcount, Nat.nth_count ((hmem i0).2 hi0m), A004759_eq (n - 2) M h1 h2]
  omega

/-- **OEIS A399466**, formula, conditional on the imported complexity theorem `TMComplexity`. -/
theorem oeis_A399466 (hC : TMComplexity) (n : ℕ) (hn : 3 ≤ n) :
    Nat.nth (FirstOcc n) (A005942 n - 1) + n - 1 = A004759 (n - 2) :=
  oeis_A399466_of_lower (lower_of_complexity hC) n hn

/-! ## 9. The lower bound p(n) ≥ A005942(n): right special subwords (no hypothesis) -/

theorem fac_eq_iff (n a b : ℕ) : fac n a = fac n b ↔ ∀ t < n, tm (a + t) = tm (b + t) := by
  constructor
  · intro h t ht
    have := congrArg (fun u => (u ⟨t, ht⟩ : ℕ)) h
    simpa [fac] using this
  · intro h
    funext x
    apply Fin.ext
    simp only [fac]
    exact h x x.2

theorem fac_restrict {n a b : ℕ} (h : fac (n + 1) a = fac (n + 1) b) : fac n a = fac n b :=
  (fac_eq_iff n a b).2 (fun t ht => (fac_eq_iff (n + 1) a b).1 h t (by omega))

/-- The earliest offset of the length-n subword at a. -/
noncomputable def fo (n a : ℕ) : ℕ := Nat.find (⟨a, rfl⟩ : ∃ i, fac n i = fac n a)

theorem fo_spec (n a : ℕ) : fac n (fo n a) = fac n a :=
  Nat.find_spec (⟨a, rfl⟩ : ∃ i, fac n i = fac n a)

theorem fo_min (n a i : ℕ) (h : fac n i = fac n a) : fo n a ≤ i := Nat.find_min' _ h

theorem fo_first (n a : ℕ) : FirstOcc n (fo n a) := by
  intro i' hi' h
  have := fo_min n a i' (h.trans (fo_spec n a))
  omega

theorem fo_congr (n a b : ℕ) (h : fac n a = fac n b) : fo n a = fo n b :=
  le_antisymm (fo_min n a _ ((fo_spec n b).trans h.symm)) (fo_min n b _ ((fo_spec n a).trans h))

theorem fo_of_first (n i : ℕ) (h : FirstOcc n i) : fo n i = i := by
  rcases (fo_min n i i rfl).lt_or_eq with hlt | heq
  · exact absurd (fo_spec n i) (h _ hlt)
  · exact heq

theorem FO_finite (n : ℕ) (hn : 1 ≤ n) : {i | FirstOcc n i}.Finite :=
  (Cs n).finite_toSet.subset (fun i hi => FO_subset n i hn hi)

/-- Each right special subword of length n adds one to p(n+1) - p(n): `S` lists pairs (a, b)
with the same length-n subword followed by different letters, with pairwise different
subwords. -/
theorem card_step_gen (n : ℕ) (S : Finset (ℕ × ℕ))
    (hS : ∀ p ∈ S, fac n p.1 = fac n p.2 ∧ tm (p.1 + n) ≠ tm (p.2 + n))
    (hd : ∀ p ∈ S, ∀ p' ∈ S, p ≠ p' → fac n p.1 ≠ fac n p'.1) :
    {i | FirstOcc n i}.ncard + S.card ≤ {i | FirstOcc (n + 1) i}.ncard := by
  have hfin := FO_finite (n + 1) (by omega)
  have key : ∀ p ∈ S, ∀ y, fo (n + 1) y = fo (n + 1) p.1 → fac n y = fac n p.1 := by
    intro p _ y h
    have := congrArg (fac (n + 1)) h
    rw [fo_spec, fo_spec] at this
    exact fac_restrict this
  have hinj : Set.InjOn (fun p : ℕ × ℕ => fo (n + 1) p.1) S := by
    intro p hp p' hp' h
    by_contra hne
    exact hd p hp p' hp' hne (key p' hp' p.1 h)
  have hAcard : (S.image (fun p => fo (n + 1) p.1)).card = S.card := card_image_of_injOn hinj
  have hAsub : (↑(S.image (fun p => fo (n + 1) p.1)) : Set ℕ) ⊆ {i | FirstOcc (n + 1) i} := by
    intro x hx
    rw [coe_image] at hx
    obtain ⟨p, -, rfl⟩ := hx
    exact fo_first _ _
  have himg : fo n '' ({i | FirstOcc (n + 1) i} \ ↑(S.image (fun p => fo (n + 1) p.1))) =
      {i | FirstOcc n i} := by
    ext x
    simp only [Set.mem_image, Set.mem_diff, Set.mem_setOf_eq, mem_coe]
    constructor
    · rintro ⟨i, -, rfl⟩; exact fo_first n i
    · intro hx
      have ex : fo n (fo (n + 1) x) = x := by
        rw [fo_congr n _ x (fac_restrict (fo_spec (n + 1) x)), fo_of_first n x hx]
      by_cases hy : fo (n + 1) x ∈ S.image (fun p => fo (n + 1) p.1)
      · obtain ⟨p, hp, hpx⟩ := mem_image.1 hy
        refine ⟨fo (n + 1) p.2, ⟨fo_first _ _, ?_⟩, ?_⟩
        · intro hz
          obtain ⟨p', hp', hz'⟩ := mem_image.1 hz
          have h1 : fac n p'.1 = fac n p.1 :=
            ((key p' hp' p.2 hz'.symm).symm).trans (hS p hp).1.symm
          have hpp : p' = p := by
            by_contra hne
            exact hd p' hp' p hp hne h1
          subst hpp
          have := congrArg (fac (n + 1)) hz'
          rw [fo_spec, fo_spec] at this
          exact (hS p' hp').2 ((fac_eq_iff _ _ _).1 this n (by omega))
        · calc fo n (fo (n + 1) p.2) = fo n p.2 := fo_congr n _ _ (fac_restrict (fo_spec (n + 1) p.2))
            _ = fo n p.1 := fo_congr n _ _ (hS p hp).1.symm
            _ = fo n (fo (n + 1) p.1) := (fo_congr n _ _ (fac_restrict (fo_spec (n + 1) p.1))).symm
            _ = x := by rw [hpx, ex]
      · exact ⟨fo (n + 1) x, ⟨fo_first _ _, hy⟩, ex⟩
  have hfin' : ({i | FirstOcc (n + 1) i} \ ↑(S.image (fun p => fo (n + 1) p.1))).Finite :=
    hfin.subset Set.diff_subset
  have hle := Set.ncard_image_le (f := fo n) (hs := hfin')
  rw [himg, Set.ncard_sdiff hAsub (Finset.finite_toSet _), Set.ncard_coe_finset, hAcard] at hle
  have hle2 := Set.ncard_le_ncard hAsub hfin
  rw [Set.ncard_coe_finset, hAcard] at hle2
  omega

/-! ### Explicit right special subwords -/

theorem small_same (n a b : ℕ) (ha : a + n ≤ 16) (hb : b + n ≤ 16)
    (h : ∀ t < n, tmL.getD (a + t) 0 = tmL.getD (b + t) 0) : fac n a = fac n b :=
  (fac_eq_iff n a b).2 (fun t ht => by
    rw [tm_small _ (by omega), tm_small _ (by omega)]; exact h t ht)

theorem small_ne (a b : ℕ) (ha : a < 16) (hb : b < 16) (h : tmL.getD a 0 ≠ tmL.getD b 0) :
    tm a ≠ tm b := by
  rw [tm_small _ ha, tm_small _ hb]; exact h

/-- A pair of block-aligned occurrences: the length-n subwords ending just before P·q and
P'·q coincide and are followed by different letters. -/
theorem special (n b C S J P P' : ℕ) (hP : C + J = P) (hP' : S + J = P') (hn : n ≤ J * 2 ^ b)
    (h16 : P < 16) (h16' : P' < 16)
    (hchk : ∀ j < J, tmL.getD (C + j) 0 = tmL.getD (S + j) 0)
    (hnext : tmL.getD P 0 ≠ tmL.getD P' 0) :
    fac n (P * 2 ^ b - n) = fac n (P' * 2 ^ b - n) ∧
      tm (P * 2 ^ b - n + n) ≠ tm (P' * 2 ^ b - n + n) := by
  have hq := Nat.two_pow_pos b
  constructor
  · apply (fac_eq_iff _ _ _).2
    intro t ht
    have := piece b C S J (by omega) (by omega) hchk (J * 2 ^ b - n + t) (by omega)
    rw [show P * 2 ^ b - n + t = C * 2 ^ b + (J * 2 ^ b - n + t) by
        rw [← hP, add_mul]; omega,
      show P' * 2 ^ b - n + t = S * 2 ^ b + (J * 2 ^ b - n + t) by
        rw [← hP', add_mul]; omega]
    exact this
  · have hPn : n ≤ P * 2 ^ b := by rw [← hP, add_mul]; omega
    have hPn' : n ≤ P' * 2 ^ b := by rw [← hP', add_mul]; omega
    rw [Nat.sub_add_cancel hPn, Nat.sub_add_cancel hPn',
      show P * 2 ^ b = P * 2 ^ b + 0 from rfl, show P' * 2 ^ b = P' * 2 ^ b + 0 from rfl,
      tm_block _ _ _ hq, tm_block _ _ _ hq, tm_zero, add_zero, add_zero,
      Nat.mod_eq_of_lt (by have := tm_le_one P; omega),
      Nat.mod_eq_of_lt (by have := tm_le_one P'; omega)]
    exact small_ne P P' h16 h16' hnext

/-- Two block-aligned subwords that differ at a block end. -/
theorem differ (n b a a' t B B' : ℕ) (ht : t < n) (ha : a + t = B * 2 ^ b + (2 ^ b - 1))
    (ha' : a' + t = B' * 2 ^ b + (2 ^ b - 1)) (hB : B < 16) (hB' : B' < 16)
    (h : tmL.getD B 0 ≠ tmL.getD B' 0) : fac n a ≠ fac n a' := by
  intro hf
  have e := (fac_eq_iff n a a').1 hf t ht
  have hq := Nat.two_pow_pos b
  rw [ha, ha', tm_block _ _ _ (by omega), tm_block _ _ _ (by omega)] at e
  have h1 := small_ne B B' hB hB' h
  have := tm_le_one B; have := tm_le_one B'; have := tm_le_one (2 ^ b - 1)
  omega

theorem step_big (b n : ℕ) (h1 : 2 * 2 ^ b < n) (h2 : n ≤ 4 * 2 ^ b) :
    {i | FirstOcc n i}.ncard + (if n ≤ 3 * 2 ^ b then 4 else 2) ≤
      {i | FirstOcc (n + 1) i}.ncard := by
  have hq := Nat.two_pow_pos b
  have sA := special n b 6 0 4 10 4 rfl rfl (by omega) (by norm_num) (by norm_num) (by decide) (by decide)
  have sB := special n b 8 4 4 12 8 rfl rfl (by omega) (by norm_num) (by norm_num) (by decide) (by decide)
  -- last-letter and second-test differences
  have dAB := differ n b (10 * 2 ^ b - n) (12 * 2 ^ b - n) (n - 1) 9 11 (by omega) (by
    rw [show 9 * 2 ^ b = 10 * 2 ^ b - 2 ^ b by omega]; omega) (by omega) (by norm_num) (by norm_num) (by decide)
  split_ifs with h3
  · have sC := special n b 2 11 3 5 14 rfl rfl (by omega) (by norm_num) (by norm_num) (by decide) (by decide)
    have sD := special n b 3 10 3 6 13 rfl rfl (by omega) (by norm_num) (by norm_num) (by decide) (by decide)
    have dAC := differ n b (10 * 2 ^ b - n) (5 * 2 ^ b - n) (n - 1) 9 4 (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by decide)
    have dAD := differ n b (10 * 2 ^ b - n) (6 * 2 ^ b - n) (n - 1 - 2 * 2 ^ b) 7 3 (by omega) (by omega)
      (by omega) (by norm_num) (by norm_num) (by decide)
    have dBC := differ n b (12 * 2 ^ b - n) (5 * 2 ^ b - n) (n - 1 - 2 * 2 ^ b) 9 2 (by omega) (by omega)
      (by omega) (by norm_num) (by norm_num) (by decide)
    have dBD := differ n b (12 * 2 ^ b - n) (6 * 2 ^ b - n) (n - 1) 11 5 (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by decide)
    have dCD := differ n b (5 * 2 ^ b - n) (6 * 2 ^ b - n) (n - 1) 4 5 (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by decide)
    have hc := card_step_gen n {(10 * 2 ^ b - n, 4 * 2 ^ b - n), (12 * 2 ^ b - n, 8 * 2 ^ b - n),
        (5 * 2 ^ b - n, 14 * 2 ^ b - n), (6 * 2 ^ b - n, 13 * 2 ^ b - n)} (by
      simp only [mem_insert, mem_singleton]
      rintro p (rfl | rfl | rfl | rfl)
      · exact sA
      · exact sB
      · exact sC
      · exact sD) (by
      simp only [mem_insert, mem_singleton]
      rintro p (rfl | rfl | rfl | rfl) p' (rfl | rfl | rfl | rfl) hne <;>
        first
        | exact absurd rfl hne
        | exact dAB | exact dAC | exact dAD | exact dBC | exact dBD | exact dCD
        | exact fun h => dAB h.symm | exact fun h => dAC h.symm | exact fun h => dAD h.symm
        | exact fun h => dBC h.symm | exact fun h => dBD h.symm | exact fun h => dCD h.symm)
    rw [card_insert_of_notMem (by simp only [mem_insert, mem_singleton, Prod.mk.injEq]; omega),
      card_insert_of_notMem (by simp only [mem_insert, mem_singleton, Prod.mk.injEq]; omega),
      card_insert_of_notMem (by simp only [mem_singleton, Prod.mk.injEq]; omega),
      card_singleton] at hc
    exact hc
  · have hc := card_step_gen n {(10 * 2 ^ b - n, 4 * 2 ^ b - n), (12 * 2 ^ b - n, 8 * 2 ^ b - n)} (by
      simp only [mem_insert, mem_singleton]
      rintro p (rfl | rfl)
      · exact sA
      · exact sB) (by
      simp only [mem_insert, mem_singleton]
      rintro p (rfl | rfl) p' (rfl | rfl) hne <;>
        first
        | exact absurd rfl hne
        | exact dAB
        | exact fun h => dAB h.symm)
    rw [card_insert_of_notMem (by simp only [mem_singleton, Prod.mk.injEq]; omega),
      card_singleton] at hc
    exact hc

theorem FO_zero : {i | FirstOcc 0 i} = {0} := by
  ext i
  simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
  constructor
  · intro h
    by_contra hi
    exact h 0 (by omega) (funext fun x => x.elim0)
  · rintro rfl i' hi'; omega

theorem FO_three : 6 ≤ {i | FirstOcc 3 i}.ncard := by
  have s0 := card_step_gen 0 {(0, 1)} (by
      simp only [mem_singleton]
      rintro p rfl
      exact ⟨small_same 0 0 1 (by norm_num) (by norm_num) (by decide),
        small_ne _ _ (by norm_num) (by norm_num) (by decide)⟩)
    (by simp only [mem_singleton]; rintro p rfl p' rfl hne; exact absurd rfl hne)
  have s1 := card_step_gen 1 {(0, 5), (1, 2)} (by
      simp only [mem_insert, mem_singleton]
      rintro p (rfl | rfl)
      · exact ⟨small_same 1 0 5 (by norm_num) (by norm_num) (by decide),
          small_ne _ _ (by norm_num) (by norm_num) (by decide)⟩
      · exact ⟨small_same 1 1 2 (by norm_num) (by norm_num) (by decide),
          small_ne _ _ (by norm_num) (by norm_num) (by decide)⟩)
    (by
      have d : fac 1 0 ≠ fac 1 1 := fun h => small_ne 0 1 (by norm_num) (by norm_num) (by decide)
        ((fac_eq_iff 1 0 1).1 h 0 (by norm_num))
      simp only [mem_insert, mem_singleton]
      rintro p (rfl | rfl) p' (rfl | rfl) hne <;>
        first | exact absurd rfl hne | exact d | exact fun h => d h.symm)
  have s2 := card_step_gen 2 {(0, 3), (2, 4)} (by
      simp only [mem_insert, mem_singleton]
      rintro p (rfl | rfl)
      · exact ⟨small_same 2 0 3 (by norm_num) (by norm_num) (by decide),
          small_ne _ _ (by norm_num) (by norm_num) (by decide)⟩
      · exact ⟨small_same 2 2 4 (by norm_num) (by norm_num) (by decide),
          small_ne _ _ (by norm_num) (by norm_num) (by decide)⟩)
    (by
      have d : fac 2 0 ≠ fac 2 2 := fun h => small_ne 0 2 (by norm_num) (by norm_num) (by decide)
        ((fac_eq_iff 2 0 2).1 h 0 (by norm_num))
      simp only [mem_insert, mem_singleton]
      rintro p (rfl | rfl) p' (rfl | rfl) hne <;>
        first | exact absurd rfl hne | exact d | exact fun h => d h.symm)
  rw [FO_zero, Set.ncard_singleton, card_singleton] at s0
  rw [card_insert_of_notMem (by simp), card_singleton] at s1 s2
  simp only [Nat.reduceAdd] at s0 s1 s2
  omega

/-- **The complexity lower bound**, proved: at least A005942(n) distinct subwords, n ≥ 3. -/
theorem fo_lower (n : ℕ) (hn : 3 ≤ n) : A005942 n ≤ {i | FirstOcc n i}.ncard := by
  induction n, hn using Nat.le_induction with
  | base => rw [A_three]; exact FO_three
  | succ n hn ih =>
    obtain ⟨b, hb1, hb2⟩ := dyadic n hn
    have := step_big b n hb1 hb2
    rw [A_diff b n hb1 hb2]
    split_ifs at this ⊢ <;> omega

theorem tm_complexity_lower : TMComplexityLower := fun n hn => by
  rw [← firstOcc_ncard]; exact fo_lower n hn

/-- The Thue–Morse word has exactly A005942(n) distinct subwords of length n, n ≥ 3. -/
theorem tm_complexity (n : ℕ) (hn : 3 ≤ n) : (Set.range (fac n)).ncard = A005942 n :=
  complexity_eq tm_complexity_lower n hn

/-- **OEIS A399466**, formula, unconditionally: T(n, A005942(n)) + n - 1 = A004759(n-2)
for every n ≥ 3. -/
theorem oeis_A399466_full (n : ℕ) (hn : 3 ≤ n) :
    Nat.nth (FirstOcc n) (A005942 n - 1) + n - 1 = A004759 (n - 2) :=
  oeis_A399466_of_lower tm_complexity_lower n hn


end A399466

#print axioms A399466.upper_unconditional
#print axioms A399466.A004759_eq
#print axioms A399466.complexity_le
#print axioms A399466.oeis_A399466_of_lower
#print axioms A399466.oeis_A399466
#print axioms A399466.tm_complexity
#print axioms A399466.oeis_A399466_full
