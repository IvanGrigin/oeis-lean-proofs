import Mathlib

/-!
# OEIS A386705

`a(n)` = sum of the `2^(n-1)` even positive integers having bit length `2n` and in which, when
written in binary, each run of 0's is of exactly the same length as the run of 1's immediately
before it.  Empirical (entry): `a(n) = 12 a(n-1) - 36 a(n-2) + 32 a(n-3)`.

We prove `18·a(n) = 7·8^n - (3n+7)·2^n` and the recurrence.

Formalization of the definition: the binary word of `v` (most significant digit first) is
`(Nat.digits 2 v).reverse`.  Its runs are described by run-length decoding `dec rs 1`
(`rs` = positive run lengths, alternating digits, starting with the leading 1).  The condition
"each run of 0's has the length of the run of 1's before it" reads `rs[2i+1] = rs[2i]`.
-/

open Finset

namespace A386705

/-- Run-length decoding, most significant digit first: `dec [r₁, r₂, …] b = b^{r₁} (1-b)^{r₂} ⋯`. -/
def dec : List ℕ → ℕ → List ℕ
  | [], _ => []
  | r :: rs, b => List.replicate r b ++ dec rs (1 - b)

/-- The entry's condition on a binary word `w` (most significant digit first). -/
def RunCond (w : List ℕ) : Prop :=
  ∃ rs : List ℕ, (∀ r ∈ rs, 0 < r) ∧ w = dec rs 1 ∧
    ∀ i, ∀ h : 2 * i + 1 < rs.length, rs[2 * i + 1] = rs[2 * i]

/-- `v` is one of the integers summed in `a(n)`. -/
def IsTerm (n v : ℕ) : Prop :=
  0 < v ∧ v % 2 = 0 ∧ (Nat.digits 2 v).length = 2 * n ∧ RunCond (Nat.digits 2 v).reverse

open Classical in
/-- The entry: the sum (every such `v` has `2n` binary digits, hence `v < 4^n`). -/
noncomputable def a (n : ℕ) : ℕ := ∑ v ∈ (range (4 ^ n)).filter (IsTerm n), v

/-! ## Words built from blocks `1^k 0^k` -/

def dbl : List ℕ → List ℕ
  | [] => []
  | k :: ks => k :: k :: dbl ks

theorem dec_length (rs : List ℕ) (b : ℕ) : (dec rs b).length = rs.sum := by
  induction rs generalizing b with
  | nil => rfl
  | cons r rs ih => simp [dec, ih]

theorem dbl_sum (ks : List ℕ) : (dbl ks).sum = 2 * ks.sum := by
  induction ks with
  | nil => rfl
  | cons k ks ih => simp [dbl, ih]; ring

theorem dec_mem (rs : List ℕ) (b : ℕ) (hb : b ≤ 1) : ∀ x ∈ dec rs b, x ≤ 1 := by
  induction rs generalizing b with
  | nil => simp [dec]
  | cons r rs ih =>
    intro x hx
    simp only [dec, List.mem_append, List.mem_replicate] at hx
    rcases hx with ⟨_, rfl⟩ | hx
    · exact hb
    · exact ih (1 - b) (by omega) x hx

/-- Uniqueness of run-length decoding with positive lengths. -/
theorem dec_inj : ∀ (rs rs' : List ℕ) (b : ℕ), b ≤ 1 → (∀ r ∈ rs, 0 < r) → (∀ r ∈ rs', 0 < r) →
    dec rs b = dec rs' b → rs = rs' := by
  intro rs
  induction rs with
  | nil =>
    intro rs' b _ _ h' he
    cases rs' with
    | nil => rfl
    | cons r' rs' =>
      have := h' r' (by simp)
      have hl := congrArg List.length he
      simp [dec, dec_length] at hl; omega
  | cons r rs ih =>
    intro rs' b hb h h' he
    cases rs' with
    | nil =>
      have := h r (by simp)
      have hl := congrArg List.length he
      simp [dec, dec_length] at hl; omega
    | cons r' rs' =>
      have hr := h r (by simp)
      have hr' := h' r' (by simp)
      -- head of `dec rs (1-b)` is `1-b` unless empty
      have head : ∀ (ts : List ℕ), (∀ t ∈ ts, 0 < t) → ∀ c, ∀ x ∈ (dec ts c).head?, x = c := by
        intro ts hts c x hx
        cases ts with
        | nil => simp [dec] at hx
        | cons t ts =>
          have := hts t (by simp)
          obtain ⟨t', rfl⟩ := Nat.exists_eq_add_one_of_ne_zero this.ne'
          simp [dec, List.replicate_succ] at hx; exact hx.symm
      have key : ∀ (p q : ℕ) (X Y : List ℕ), p ≤ q → List.replicate p b ++ X = List.replicate q b ++ Y →
          (∀ x ∈ X.head?, x = 1 - b) → p = q ∧ X = Y := by
        intro p q X Y hpq hXY hX
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hpq
        rw [List.replicate_add, List.append_assoc] at hXY
        have hX' := List.append_cancel_left hXY
        cases d with
        | zero => simpa using hX'
        | succ d =>
          exfalso
          rw [hX'] at hX
          have := hX b (by simp [List.replicate_succ])
          omega
      simp only [dec] at he
      have hX := head rs (fun t ht => h t (by simp [ht])) (1 - b)
      have hY := head rs' (fun t ht => h' t (by simp [ht])) (1 - b)
      rcases le_total r r' with hle | hle
      · obtain ⟨rfl, hrest⟩ := key r r' _ _ hle he hX
        rw [ih rs' (1 - b) (by omega) (fun t ht => h t (by simp [ht]))
          (fun t ht => h' t (by simp [ht])) hrest]
      · obtain ⟨rfl, hrest⟩ := key r' r _ _ hle he.symm hY
        rw [ih rs' (1 - b) (by omega) (fun t ht => h t (by simp [ht]))
          (fun t ht => h' t (by simp [ht])) hrest.symm]

theorem dec_getLast : ∀ (rs : List ℕ) (b : ℕ), b ≤ 1 → (∀ r ∈ rs, 0 < r) → rs ≠ [] →
    (dec rs b).getLast? = some (if rs.length % 2 = 1 then b else 1 - b) := by
  intro rs
  induction rs with
  | nil => intro _ _ _ h; exact absurd rfl h
  | cons r rs ih =>
    intro b hb h _
    have hr := h r (by simp)
    by_cases hrs : rs = []
    · subst hrs
      obtain ⟨r', rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hr.ne'
      simp [dec, List.getLast?_replicate]
    · have := ih (1 - b) (by omega) (fun t ht => h t (by simp [ht])) hrs
      have hne : dec rs (1 - b) ≠ [] := by
        intro he; rw [he] at this; simp at this
      simp only [dec, List.getLast?_append, this, Option.some_or, List.length_cons]
      congr 1
      split_ifs <;> omega

theorem pairs_dbl : ∀ (m : ℕ) (rs : List ℕ), rs.length = 2 * m →
    (∀ i, ∀ h : 2 * i + 1 < rs.length, rs[2 * i + 1] = rs[2 * i]) → ∃ ks, rs = dbl ks := by
  intro m
  induction m with
  | zero => intro rs h _; exact ⟨[], by simp at h; simp [h, dbl]⟩
  | succ m ih =>
    intro rs hl hp
    match rs, hl, hp with
    | r0 :: r1 :: rest, hl, hp =>
      have h01 : r1 = r0 := hp 0 (by simp)
      obtain ⟨ks, hks⟩ := ih rest (by simp at hl; omega) (fun i h => by
        have := hp (i + 1) (by simp; omega)
        simpa [show 2 * (i + 1) + 1 = 2 * i + 1 + 2 by ring, show 2 * (i + 1) = 2 * i + 2 by ring]
          using this)
      exact ⟨r0 :: ks, by rw [h01, hks]; rfl⟩

theorem dbl_pairs (ks : List ℕ) : ∀ i, ∀ h : 2 * i + 1 < (dbl ks).length,
    (dbl ks)[2 * i + 1] = (dbl ks)[2 * i] := by
  induction ks with
  | nil => intro i h; simp [dbl] at h
  | cons k ks ih =>
    intro i h
    cases i with
    | zero => rfl
    | succ i =>
      have := ih i (by simp [dbl] at h ⊢; omega)
      simpa [dbl, show 2 * (i + 1) + 1 = 2 * i + 1 + 2 by ring, show 2 * (i + 1) = 2 * i + 2 by ring]
        using this

theorem dbl_length (ks : List ℕ) : (dbl ks).length = 2 * ks.length := by
  induction ks with
  | nil => rfl
  | cons k ks ih => simp [dbl, ih]; ring

theorem dbl_pos (ks : List ℕ) : (∀ r ∈ dbl ks, 0 < r) ↔ ∀ k ∈ ks, 0 < k := by
  induction ks with
  | nil => simp [dbl]
  | cons k ks ih => simp [dbl, ih]

theorem dbl_inj : ∀ ks ks' : List ℕ, dbl ks = dbl ks' → ks = ks' := by
  intro ks
  induction ks with
  | nil => intro ks' h; cases ks' <;> simp_all [dbl]
  | cons k ks ih =>
    intro ks' h
    cases ks' with
    | nil => simp [dbl] at h
    | cons k' ks' =>
      simp only [dbl, List.cons.injEq] at h
      rw [h.1, ih ks' h.2.2]

/-- Compositions of `n` as lists. -/
def C (n : ℕ) : Finset (List ℕ) := (univ : Finset (Composition n)).image Composition.blocks

theorem mem_C {n : ℕ} {ks : List ℕ} : ks ∈ C n ↔ (∀ k ∈ ks, 0 < k) ∧ ks.sum = n := by
  simp only [C, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨c, rfl⟩; exact ⟨fun k hk => c.blocks_pos hk, c.blocks_sum⟩
  · rintro ⟨h1, h2⟩; exact ⟨⟨ks, fun hk => h1 _ hk, h2⟩, rfl⟩

/-- Value of the word `1^{k₁}0^{k₁}⋯1^{kₛ}0^{kₛ}`. -/
def valB (ks : List ℕ) : ℕ := Nat.ofDigits 2 (dec (dbl ks) 1).reverse

theorem digits_valB {ks : List ℕ} (hks : ∀ k ∈ ks, 0 < k) (hne : ks ≠ []) :
    Nat.digits 2 (valB ks) = (dec (dbl ks) 1).reverse := by
  apply Nat.digits_ofDigits 2 (by norm_num)
  · intro x hx
    rw [List.mem_reverse] at hx
    have := dec_mem _ 1 le_rfl x hx; omega
  · intro h
    obtain ⟨k, ks', rfl⟩ := List.exists_cons_of_ne_nil hne
    have hk := hks k (by simp)
    obtain ⟨k', rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hk.ne'
    simp [dbl, dec, List.replicate_succ]

theorem last_dec_dbl {ks : List ℕ} (hks : ∀ k ∈ ks, 0 < k) (hne : ks ≠ []) :
    (dec (dbl ks) 1).getLast? = some 0 := by
  rw [dec_getLast _ 1 le_rfl ((dbl_pos ks).2 hks) (by
    obtain ⟨k, ks', rfl⟩ := List.exists_cons_of_ne_nil hne; simp [dbl]), dbl_length]
  simp

theorem isTerm_iff {n v : ℕ} (hn : 0 < n) : IsTerm n v ↔ ∃ ks ∈ C n, valB ks = v := by
  constructor
  · rintro ⟨hv, hev, hlen, rs, hpos, hw, hp⟩
    have hdig := Nat.digits_def' (b := 2) (by norm_num) hv
    have hw0 : (dec rs 1).getLast? = some 0 := by
      rw [← hw, hdig, List.getLast?_reverse]; simp [hev]
    have hrs : rs ≠ [] := by rintro rfl; simp [dec] at hw0
    have hlast := dec_getLast rs 1 le_rfl hpos hrs
    rw [hw0] at hlast
    have heven : rs.length % 2 = 0 := by
      by_contra hc; rw [if_pos (by omega)] at hlast; simp at hlast
    obtain ⟨ks, rfl⟩ := pairs_dbl (rs.length / 2) rs (by omega) hp
    have hks := (dbl_pos ks).1 hpos
    refine ⟨ks, mem_C.2 ⟨hks, ?_⟩, ?_⟩
    · have := congrArg List.length hw
      rw [List.length_reverse, hlen, dec_length, dbl_sum] at this; omega
    · rw [valB, ← hw, List.reverse_reverse, Nat.ofDigits_digits]
  · rintro ⟨ks, hks, rfl⟩
    obtain ⟨hpos, hsum⟩ := mem_C.1 hks
    have hne : ks ≠ [] := by rintro rfl; simp at hsum; omega
    have hd := digits_valB hpos hne
    have hlast := last_dec_dbl hpos hne
    refine ⟨?_, ?_, ?_, dbl ks, (dbl_pos ks).2 hpos, by rw [hd, List.reverse_reverse], dbl_pairs ks⟩
    · rw [Nat.pos_iff_ne_zero]; intro h0
      rw [h0, Nat.digits_zero] at hd
      have := congrArg List.reverse hd
      simp at this; rw [this] at hlast; simp at hlast
    · have h2 : (dec (dbl ks) 1).reverse.head? = some 0 := by rw [List.head?_reverse, hlast]
      obtain ⟨L, hL⟩ : ∃ L, (dec (dbl ks) 1).reverse = 0 :: L := by
        cases h : (dec (dbl ks) 1).reverse with
        | nil => rw [h] at h2; simp at h2
        | cons x L => rw [h] at h2; simp at h2; exact ⟨L, by rw [h2]⟩
      rw [valB, hL, Nat.ofDigits_cons]; omega
    · rw [hd, List.length_reverse, dec_length, dbl_sum, hsum]

open Classical in
theorem terms_eq {n : ℕ} (hn : 0 < n) : (range (4 ^ n)).filter (IsTerm n) = (C n).image valB := by
  ext v
  simp only [mem_filter, mem_range, mem_image]
  rw [← isTerm_iff hn]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    have := Nat.lt_base_pow_length_digits (b := 2) (m := v) (by norm_num)
    rw [h.2.2.1, pow_mul] at this; simpa using this

theorem valB_injOn {n : ℕ} (hn : 0 < n) : Set.InjOn valB (C n) := by
  intro ks hks ks' hks' he
  obtain ⟨hp, hs⟩ := mem_C.1 hks
  obtain ⟨hp', hs'⟩ := mem_C.1 hks'
  have hne : ks ≠ [] := by rintro rfl; simp at hs; omega
  have hne' : ks' ≠ [] := by rintro rfl; simp at hs'; omega
  have hd := congrArg (Nat.digits 2) he
  rw [digits_valB hp hne, digits_valB hp' hne', List.reverse_inj] at hd
  exact dbl_inj _ _ (dec_inj _ _ 1 le_rfl ((dbl_pos ks).2 hp) ((dbl_pos ks').2 hp') hd)

theorem a_eq_sum {n : ℕ} (hn : 0 < n) : a n = ∑ ks ∈ C n, valB ks := by
  classical
  rw [a, terms_eq hn, sum_image (valB_injOn hn)]


theorem ofDigits_replicate_one (k : ℕ) : Nat.ofDigits 2 (List.replicate k 1) + 1 = 2 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ, Nat.ofDigits_cons, pow_succ]; omega

theorem ofDigits_replicate_zero (k : ℕ) : Nat.ofDigits 2 (List.replicate k 0) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ, Nat.ofDigits_cons, ih]

theorem valB_cons (k : ℕ) (ks : List ℕ) :
    valB (k :: ks) = valB ks + 4 ^ ks.sum * (2 ^ k * (2 ^ k - 1)) := by
  have h1 := ofDigits_replicate_one k
  simp only [valB, dbl, dec, show 1 - 1 = 0 from rfl, show 1 - 0 = 1 from rfl, List.reverse_append,
    List.reverse_replicate, List.append_assoc, Nat.ofDigits_append, ofDigits_replicate_zero,
    List.length_reverse, dec_length, dbl_sum, List.length_replicate, zero_add]
  rw [pow_mul]; norm_num
  omega

theorem C_zero : C 0 = {[]} := by
  ext ks; rw [mem_C, mem_singleton]
  constructor
  · rintro ⟨hp, hs⟩
    cases ks with
    | nil => rfl
    | cons k ks => have := hp k (by simp); simp at hs; omega
  · rintro rfl; simp

theorem C_succ {n : ℕ} (hn : 0 < n) :
    C n = (range n).biUnion (fun j => (C j).image (fun ks => (n - j) :: ks)) := by
  ext ks
  simp only [mem_biUnion, mem_range, mem_image, mem_C]
  constructor
  · rintro ⟨hp, hs⟩
    cases ks with
    | nil => simp at hs; omega
    | cons k ks =>
      have hk := hp k (by simp)
      simp at hs
      exact ⟨ks.sum, by omega, ks, ⟨fun t ht => hp t (by simp [ht]), rfl⟩, by congr 1; omega⟩
  · rintro ⟨j, hj, ks', ⟨hp, hs⟩, rfl⟩
    refine ⟨?_, by simp; omega⟩
    intro t ht
    simp at ht
    rcases ht with rfl | ht
    · omega
    · exact hp t ht

theorem card_C (n : ℕ) : (C n).card = 2 ^ (n - 1) := by
  rw [C, card_image_of_injective _ (fun c c' h => Composition.ext h), card_univ, composition_card]

/-- `S n = ∑ valB` over compositions. -/
def S (n : ℕ) : ℕ := ∑ ks ∈ C n, valB ks

theorem S_rec {n : ℕ} (hn : 0 < n) :
    S n = ∑ j ∈ range n, (S j + 2 ^ (j - 1) * (4 ^ j * (2 ^ (n - j) * (2 ^ (n - j) - 1)))) := by
  rw [S, C_succ hn, sum_biUnion]
  · apply sum_congr rfl
    intro j hj
    rw [sum_image (fun _ _ _ _ h => List.cons_injective h)]
    simp only [valB_cons, sum_add_distrib, S]
    congr 1
    rw [sum_congr rfl (fun ks hks => by rw [(mem_C.1 hks).2]), sum_const, card_C, smul_eq_mul]
  · intro j hj j' hj' hjj'
    have hj1 : j < n := by simpa using hj
    have hj2 : j' < n := by simpa using hj'
    rw [Function.onFun, Finset.disjoint_left]
    intro ks h1 h2
    simp only [mem_image] at h1 h2
    obtain ⟨_, _, rfl⟩ := h1
    obtain ⟨_, _, h⟩ := h2
    have := (List.cons.inj h).1
    omega

theorem term_cast {j n : ℕ} (hj : j < n) :
    ((4 ^ j * (2 ^ (n - j) * (2 ^ (n - j) - 1)) : ℕ) : ℚ) = 4 ^ n - 2 ^ (n + j) := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_lt hj
  rw [show j + t + 1 - j = t + 1 by omega]
  have : 1 ≤ 2 ^ (t + 1) := Nat.one_le_two_pow
  push_cast [Nat.cast_sub this]
  rw [show (4 : ℚ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul]
  rw [show 2 * (j + t + 1) = 2 * j + (t + 1) + (t + 1) by ring,
    show j + t + 1 + j = 2 * j + (t + 1) by ring]
  simp only [pow_add]; ring

theorem geom2 (m : ℕ) : ∑ j ∈ range m, (2 : ℚ) ^ j = 2 ^ m - 1 := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ, ih, pow_succ]; ring

theorem geom4 (m : ℕ) : ∑ j ∈ range m, (4 : ℚ) ^ j = (4 ^ m - 1) / 3 := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ, ih, pow_succ]; ring

/-- Closed form, rational version. -/
noncomputable def cl (n : ℕ) : ℚ := (7 * 8 ^ n - (3 * n + 7) * 2 ^ n) / 18

theorem sum_cl (n : ℕ) : ∑ j ∈ range n, cl j = (8 ^ n - (3 * n + 1) * 2 ^ n) / 18 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih, cl]; push_cast; rw [pow_succ, pow_succ]; ring

theorem h4 (k : ℕ) : (4 : ℚ) ^ k = 2 ^ k * 2 ^ k := by
  rw [← mul_pow]; norm_num

theorem h8 (k : ℕ) : (8 : ℚ) ^ k = 2 ^ k * 2 ^ k * 2 ^ k := by
  rw [← mul_pow, ← mul_pow]; norm_num

theorem sumP (m : ℕ) : ∑ j ∈ range (m + 1), (2 : ℚ) ^ (j - 1) = 2 ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ, ih, Nat.add_sub_cancel, pow_succ]; ring

theorem sumQ (m : ℕ) : ∑ j ∈ range (m + 1), (2 : ℚ) ^ (j - 1) * 2 ^ j = (4 ^ (m + 1) + 2) / 6 := by
  induction m with
  | zero => simp; norm_num
  | succ m ih =>
    rw [sum_range_succ, ih, Nat.add_sub_cancel]
    simp only [h4, pow_succ]; ring

theorem S_eq (n : ℕ) : (S n : ℚ) = cl n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [S, C_zero, valB, dbl, dec, cl]
    · rw [S_rec hn, Nat.cast_sum]
      rw [sum_congr rfl (fun j hj => by rw [Nat.cast_add, Nat.cast_mul, term_cast (mem_range.1 hj),
        ih j (mem_range.1 hj), Nat.cast_pow, Nat.cast_ofNat])]
      rw [sum_add_distrib, sum_cl]
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hn.ne'
      have hsplit : ∑ j ∈ range (m + 1), (2 : ℚ) ^ (j - 1) * (4 ^ (m + 1) - 2 ^ (m + 1 + j)) =
          4 ^ (m + 1) * ∑ j ∈ range (m + 1), (2 : ℚ) ^ (j - 1) -
            2 ^ (m + 1) * ∑ j ∈ range (m + 1), (2 : ℚ) ^ (j - 1) * 2 ^ j := by
        rw [mul_sum, mul_sum, ← sum_sub_distrib]
        apply sum_congr rfl
        intro j _
        rw [pow_add]; ring
      rw [hsplit, sumP, sumQ, cl]
      push_cast
      simp only [h4, h8, pow_succ]; ring

/-! ## Main results -/

/-- **Closed form**: `18·a(n) + (3n+7)·2^n = 7·8^n` for `n ≥ 1`. -/
theorem a_closed {n : ℕ} (hn : 1 ≤ n) : 18 * a n + (3 * n + 7) * 2 ^ n = 7 * 8 ^ n := by
  have h := S_eq n
  rw [cl] at h
  rw [a_eq_sum (by omega), ← S]
  have : (18 * S n + (3 * n + 7) * 2 ^ n : ℚ) = 7 * 8 ^ n := by rw [h]; ring
  exact_mod_cast this

theorem a_one : a 1 = 2 := by have := a_closed (n := 1) le_rfl; omega
theorem a_two : a 2 = 22 := by have := a_closed (n := 2) (by norm_num); omega
theorem a_three : a 3 = 192 := by have := a_closed (n := 3) (by norm_num); omega

/-- **The entry's empirical recurrence** `a(n) = 12 a(n-1) - 36 a(n-2) + 32 a(n-3)` (`n ≥ 4`). -/
theorem a_rec (n : ℕ) (hn : 4 ≤ n) :
    (a n : ℤ) = 12 * a (n - 1) - 36 * a (n - 2) + 32 * a (n - 3) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  have h0 := a_closed (n := 4 + m) (by omega)
  have h1 := a_closed (n := 4 + m - 1) (by omega)
  have h2 := a_closed (n := 4 + m - 2) (by omega)
  have h3 := a_closed (n := 4 + m - 3) (by omega)
  rw [show 4 + m - 1 = m + 3 by omega] at h1 ⊢
  rw [show 4 + m - 2 = m + 2 by omega] at h2 ⊢
  rw [show 4 + m - 3 = m + 1 by omega] at h3 ⊢
  have e0 : (18 * a (4 + m) : ℤ) = 7 * 8 ^ (4 + m) - (3 * (4 + m) + 7) * 2 ^ (4 + m) := by
    have := congrArg (fun x : ℕ => (x : ℤ)) h0; push_cast at this; linarith
  have e1 : (18 * a (m + 3) : ℤ) = 7 * 8 ^ (m + 3) - (3 * (m + 3) + 7) * 2 ^ (m + 3) := by
    have := congrArg (fun x : ℕ => (x : ℤ)) h1; push_cast at this; linarith
  have e2 : (18 * a (m + 2) : ℤ) = 7 * 8 ^ (m + 2) - (3 * (m + 2) + 7) * 2 ^ (m + 2) := by
    have := congrArg (fun x : ℕ => (x : ℤ)) h2; push_cast at this; linarith
  have e3 : (18 * a (m + 1) : ℤ) = 7 * 8 ^ (m + 1) - (3 * (m + 1) + 7) * 2 ^ (m + 1) := by
    have := congrArg (fun x : ℕ => (x : ℤ)) h3; push_cast at this; linarith
  have key : (18 : ℤ) * a (4 + m) = 18 * (12 * a (m + 3) - 36 * a (m + 2) + 32 * a (m + 1)) := by
    linear_combination e0 - 12 * e1 + 36 * e2 - 32 * e3
  exact mul_left_cancel₀ (by norm_num) key

open Classical in
/-- There are exactly `2^(n-1)` such integers (as the entry's name says). -/
theorem card_terms {n : ℕ} (hn : 0 < n) : ((range (4 ^ n)).filter (IsTerm n)).card = 2 ^ (n - 1) := by
  rw [terms_eq hn, card_image_of_injOn (valB_injOn hn), card_C]

end A386705

#print axioms A386705.a_closed
#print axioms A386705.a_rec
#print axioms A386705.card_terms
