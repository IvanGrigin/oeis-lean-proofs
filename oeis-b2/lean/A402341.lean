/-
The exponent of 2 in the central coefficient of (1 + x + ⋯ + x^(2^m - 1))^(2N)
equals the binary digit sum of (2^m - 1) N.   (OEIS A402341 is the case m = 4.)

Throughout, m = r + 1.  The main statement is `central_valuation`.
-/
import Mathlib

open Polynomial Finset

namespace A402341

/-! ### Binary digit sums and the exponent of 2 -/

/-- Binary digit sum. -/
def s (n : ℕ) : ℕ := (Nat.digits 2 n).sum

theorem s_le (n : ℕ) : s n ≤ n := Nat.digit_sum_le 2 n

theorem s_two_mul (k : ℕ) : s (2 * k) = s k := by
  rcases Nat.eq_zero_or_pos k with h | h
  · subst h; rfl
  · unfold s
    rw [Nat.digits_def' (by norm_num) (by omega)]
    simp

theorem s_pow_two (a : ℕ) : s (2 ^ a) = 1 := by
  induction a with
  | zero => simp [s]
  | succ a ih => rw [pow_succ, mul_comm, s_two_mul, ih]

theorem mult_factorial (n : ℕ) : multiplicity 2 n.factorial = n - s n := by
  have h := Nat.Prime.sub_one_mul_multiplicity_factorial (n := n) Nat.prime_two
  simpa [s] using h

theorem mult_mul {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    multiplicity 2 (a * b) = multiplicity 2 a + multiplicity 2 b :=
  multiplicity_mul Nat.prime_two.prime
    (Nat.finiteMultiplicity_iff.mpr ⟨by norm_num, Nat.mul_pos ha hb⟩)

/-- Subadditivity of the binary digit sum. -/
theorem s_add_le (a b : ℕ) : s (a + b) ≤ s a + s b := by
  have h := Nat.add_choose_mul_factorial_mul_factorial a b
  have h1 : multiplicity 2 (a + b).factorial =
      multiplicity 2 ((a + b).choose b) + multiplicity 2 a.factorial + multiplicity 2 b.factorial := by
    rw [← h, mult_mul (Nat.mul_pos (Nat.choose_pos (Nat.le_add_left b a)) a.factorial_pos)
      b.factorial_pos, mult_mul (Nat.choose_pos (Nat.le_add_left b a)) a.factorial_pos]
  rw [mult_factorial, mult_factorial, mult_factorial] at h1
  have := s_le a
  have := s_le b
  have := s_le (a + b)
  omega

/-- Kummer's theorem for central binomial coefficients. -/
theorem kummer (k : ℕ) : multiplicity 2 ((2 * k).choose k) = s k := by
  have h := Nat.add_choose_mul_factorial_mul_factorial k k
  have h1 : multiplicity 2 (k + k).factorial =
      multiplicity 2 ((k + k).choose k) + multiplicity 2 k.factorial + multiplicity 2 k.factorial := by
    rw [← h, mult_mul (Nat.mul_pos (Nat.choose_pos (Nat.le_add_right k k)) k.factorial_pos)
      k.factorial_pos, mult_mul (Nat.choose_pos (Nat.le_add_right k k)) k.factorial_pos]
  rw [mult_factorial, mult_factorial, ← two_mul, s_two_mul] at h1
  have := s_le k
  omega

theorem kummer_dvd (k : ℕ) : (2 : ℤ) ^ s k ∣ (((2 * k).choose k : ℕ) : ℤ) := by
  have h : 2 ^ s k ∣ (2 * k).choose k := by
    rw [← kummer k]; exact pow_multiplicity_dvd 2 _
  exact_mod_cast h

theorem kummer_not_dvd (k : ℕ) : ¬ (2 : ℤ) ^ (s k + 1) ∣ (((2 * k).choose k : ℕ) : ℤ) := by
  intro h
  have h' : 2 ^ (s k + 1) ∣ (2 * k).choose k := by exact_mod_cast h
  have hfin : FiniteMultiplicity 2 ((2 * k).choose k) :=
    Nat.finiteMultiplicity_iff.mpr ⟨by norm_num, Nat.choose_pos (by omega)⟩
  have := hfin.pow_dvd_iff_le_multiplicity.mp h'
  rw [kummer] at this
  omega

/-! ### The class `I` of polynomials with `2^(s j + 1) ∣ coeff j` and zero constant term -/

def InI (p : ℤ[X]) : Prop := p.coeff 0 = 0 ∧ ∀ j, (2 : ℤ) ^ (s j + 1) ∣ p.coeff j

theorem InI.zero : InI 0 := ⟨by simp, fun j => by simp⟩

theorem InI.add {p q : ℤ[X]} (hp : InI p) (hq : InI q) : InI (p + q) :=
  ⟨by rw [coeff_add, hp.1, hq.1, add_zero],
    fun j => by rw [coeff_add]; exact dvd_add (hp.2 j) (hq.2 j)⟩

theorem InI.smul {p : ℤ[X]} (c : ℤ) (hp : InI p) : InI (C c * p) :=
  ⟨by rw [coeff_C_mul, hp.1, mul_zero],
    fun j => by rw [coeff_C_mul]; exact Dvd.dvd.mul_left (hp.2 j) c⟩

theorem InI.mul {p q : ℤ[X]} (hp : InI p) (hq : InI q) : InI (p * q) := by
  refine ⟨by rw [mul_coeff_zero, hp.1, zero_mul], fun j => ?_⟩
  rw [coeff_mul]
  refine Finset.dvd_sum fun x hx => ?_
  have hx' : x.1 + x.2 = j := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  have h1 : (2 : ℤ) ^ (s x.1 + 1) * 2 ^ (s x.2 + 1) ∣ p.coeff x.1 * q.coeff x.2 :=
    mul_dvd_mul (hp.2 _) (hq.2 _)
  refine dvd_trans ?_ h1
  rw [← pow_add]
  apply pow_dvd_pow
  have := s_add_le x.1 x.2
  rw [hx'] at this
  omega

theorem InI.monomial {c : ℤ} {n : ℕ} (hn : 1 ≤ n) (hc : (2 : ℤ) ^ (s n + 1) ∣ c) :
    InI (C c * X ^ n) := by
  refine ⟨by
    rw [coeff_C_mul_X_pow]
    split_ifs with h
    · omega
    · rfl, fun j => ?_⟩
  rw [coeff_C_mul_X_pow]
  split_ifs with h
  · subst h; exact hc
  · exact dvd_zero _

theorem InI.shift {i : ℤ[X]} (hi : InI i) (a : ℕ) (c : ℤ) (hc : (4 : ℤ) ∣ c) :
    InI (C c * X ^ (2 ^ a) * i) := by
  have hT : 1 ≤ 2 ^ a := Nat.one_le_two_pow
  refine ⟨?_, fun j => ?_⟩
  · rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul']
    split_ifs with h
    · omega
    · simp
  · rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul']
    split_ifs with h
    · obtain ⟨c', rfl⟩ := hc
      have h1 := hi.2 (j - 2 ^ a)
      have h2 : s j ≤ s (j - 2 ^ a) + 1 := by
        have := s_add_le (j - 2 ^ a) (2 ^ a)
        rw [Nat.sub_add_cancel h, s_pow_two] at this
        exact this
      have h3 : (2 : ℤ) ^ (s j + 1) ∣ 4 * (2 : ℤ) ^ (s (j - 2 ^ a) + 1) := by
        have e : (4 : ℤ) * 2 ^ (s (j - 2 ^ a) + 1) = 2 ^ (s (j - 2 ^ a) + 3) := by ring
        rw [e]
        exact pow_dvd_pow _ (by omega)
      have h4 : (4 : ℤ) * 2 ^ (s (j - 2 ^ a) + 1) ∣ 4 * c' * i.coeff (j - 2 ^ a) := by
        rw [mul_assoc 4 c', mul_comm c', ← mul_assoc]
        exact Dvd.dvd.mul_right (mul_dvd_mul (dvd_refl 4) h1) c'
      exact dvd_trans h3 h4
    · simp

theorem InI.one_add_mul {p q : ℤ[X]} (hp : InI (p - 1)) (hq : InI (q - 1)) : InI (p * q - 1) := by
  have e : p * q - 1 = (p - 1) + (q - 1) + (p - 1) * (q - 1) := by ring
  rw [e]
  exact (hp.add hq).add (hp.mul hq)

theorem InI.one_add_pow {p : ℤ[X]} (hp : InI (p - 1)) : ∀ n : ℕ, InI (p ^ n - 1)
  | 0 => by simpa using InI.zero
  | n + 1 => by rw [pow_succ]; exact (InI.one_add_pow hp n).one_add_mul hp

theorem InI.one_add_prod (f : ℕ → ℤ[X]) (h : ∀ k, InI (f k - 1)) :
    ∀ r : ℕ, InI (∏ k ∈ range r, f k - 1)
  | 0 => by simpa using InI.zero
  | r + 1 => by rw [Finset.prod_range_succ]; exact (InI.one_add_prod f h r).one_add_mul (h r)

/-! ### The polynomials `ell k` -/

/-- `ell 0 = 1`, `ell (k+1) = (ell k)^2 - 2 w^(2^k)`; so `ell 1 = 1 - 2w`. -/
noncomputable def ell : ℕ → ℤ[X]
  | 0 => 1
  | k + 1 => ell k ^ 2 - C 2 * X ^ (2 ^ k)

theorem ell_form (k : ℕ) : ∃ (i : ℤ[X]) (ε : ℤ), InI i ∧ ε ^ 2 = 1 ∧
    ell (k + 1) = 1 + i + C (2 * ε) * X ^ (2 ^ k) := by
  induction k with
  | zero =>
    refine ⟨0, -1, InI.zero, by norm_num, ?_⟩
    simp only [ell, pow_zero, pow_one, C_mul, map_ofNat, C_neg, C_1]
    ring
  | succ k ih =>
    obtain ⟨i, ε, hi, hε, h⟩ := ih
    refine ⟨C 2 * i + i * i + C (4 * ε) * X ^ (2 ^ k) + C (4 * ε) * X ^ (2 ^ k) * i, 1, ?_,
      by norm_num, ?_⟩
    · exact (((hi.smul 2).add (hi.mul hi)).add
        (InI.monomial Nat.one_le_two_pow (by rw [s_pow_two]; exact ⟨ε, by ring⟩))).add
        (hi.shift k (4 * ε) ⟨ε, rfl⟩)
    · have hc : (C ε : ℤ[X]) * C ε = 1 := by rw [← C_mul, ← pow_two, hε, C_1]
      have e2 : (X : ℤ[X]) ^ (2 ^ (k + 1)) = X ^ (2 ^ k) * X ^ (2 ^ k) := by
        rw [← pow_add]; congr 1; ring
      rw [ell, h, e2]
      simp only [C_mul, map_ofNat, mul_one]
      linear_combination (4 * X ^ (2 ^ k) * X ^ (2 ^ k)) * hc

theorem ell_sq (k : ℕ) : InI (ell (k + 1) ^ 2 - 1) := by
  obtain ⟨i, ε, hi, hε, h⟩ := ell_form (k + 1)
  have e : ell (k + 1) ^ 2 - 1 = i + C (2 * ε + 2) * X ^ (2 ^ (k + 1)) := by
    have h' := h
    rw [ell] at h'
    simp only [C_add, C_mul, map_ofNat] at h' ⊢
    linear_combination h'
  rw [e]
  refine hi.add (InI.monomial Nat.one_le_two_pow ?_)
  rw [s_pow_two]
  have hfac : (ε - 1) * (ε + 1) = 0 := by linear_combination hε
  rcases mul_eq_zero.mp hfac with h1 | h1
  · have hε1 : ε = 1 := by linarith
    exact ⟨1, by rw [hε1]; norm_num⟩
  · have hε1 : ε = -1 := by linarith
    exact ⟨0, by rw [hε1]; norm_num⟩

theorem ell_natDegree (k : ℕ) : 2 * (ell k).natDegree ≤ 2 ^ k := by
  induction k with
  | zero => simp [ell]
  | succ k ih =>
    rw [ell]
    have h1 : (ell k ^ 2).natDegree ≤ 2 * (ell k).natDegree := natDegree_pow_le
    have h2 : (C (2 : ℤ) * X ^ (2 ^ k)).natDegree ≤ 2 ^ k := natDegree_C_mul_X_pow_le _ _
    have h3 := natDegree_sub_le (ell k ^ 2) (C (2 : ℤ) * X ^ (2 ^ k))
    have h4 : (2 : ℕ) ^ (k + 1) = 2 * 2 ^ k := by ring
    have h5 := max_le (h1.trans ih) h2
    omega

/-- `G r = ell 1 ⋯ ell r`. -/
noncomputable def G (r : ℕ) : ℤ[X] := ∏ k ∈ range r, ell (k + 1)

theorem G_pow (r N : ℕ) : InI (G r ^ (2 * N) - 1) := by
  rw [pow_mul, G, ← Finset.prod_pow]
  exact InI.one_add_pow (InI.one_add_prod _ (fun k => ell_sq k) r) N

theorem G_natDegree (r : ℕ) : 2 * (G r).natDegree + 2 ≤ 2 ^ (r + 1) := by
  induction r with
  | zero => simp [G]
  | succ r ih =>
    have h1 : (G (r + 1)).natDegree ≤ (G r).natDegree + (ell (r + 1)).natDegree := by
      rw [G, Finset.prod_range_succ]; exact natDegree_mul_le
    have h2 := ell_natDegree (r + 1)
    have h3 : (2 : ℕ) ^ (r + 1 + 1) = 2 * 2 ^ (r + 1) := by ring
    omega

/-! ### Passing to `x` through the field of fractions -/

abbrev K := FractionRing ℤ[X]

noncomputable def ι : ℤ[X] →+* K := algebraMap ℤ[X] K

theorem ι_inj : Function.Injective ι := IsFractionRing.injective ℤ[X] K

noncomputable def a : K := ι (1 + X)

noncomputable def t : K := ι X / a ^ 2

noncomputable def φ : ℤ[X] →+* K := eval₂RingHom (algebraMap ℤ K) t

theorem a_ne : a ≠ 0 := by
  unfold a
  rw [Ne, map_eq_zero_iff ι ι_inj]
  intro h
  have := congrArg (fun p : ℤ[X] => p.coeff 0) h
  simp at this

theorem t_pow (n : ℕ) : t ^ n * a ^ (2 * n) = ι X ^ n := by
  unfold t
  rw [div_pow, ← pow_mul, div_mul_cancel₀ _ (pow_ne_zero _ a_ne)]

theorem φ_X : φ X = t := by simp [φ]

theorem φ_C (c : ℤ) : φ (C c) = algebraMap ℤ K c := by simp [φ]

theorem ell_eval (k : ℕ) : φ (ell k) * a ^ (2 ^ k) = ι (1 + X ^ (2 ^ k)) := by
  induction k with
  | zero => simp [ell, a]
  | succ k ih =>
    have e : (2 : ℕ) ^ (k + 1) = 2 * 2 ^ k := by ring
    have h1 := t_pow (2 ^ k)
    have h2 : (1 + X ^ (2 ^ (k + 1)) : ℤ[X]) = (1 + X ^ (2 ^ k)) ^ 2 - 2 * X ^ (2 ^ k) := by
      rw [e, pow_mul']; ring
    rw [h2, map_sub, map_pow, map_mul, map_pow, ← ih, ← h1, ell, map_sub, map_pow, map_mul,
      map_pow, φ_X, φ_C, e]
    simp only [map_ofNat]
    ring

theorem prod_eval (r : ℕ) :
    ι (∏ i ∈ range (r + 1), (1 + X ^ (2 ^ i) : ℤ[X])) = φ (G r) * a ^ (2 ^ (r + 1) - 1) := by
  induction r with
  | zero => simp [G, a]
  | succ r ih =>
    have hG : G (r + 1) = G r * ell (r + 1) := by
      unfold G
      rw [Finset.prod_range_succ]
    rw [Finset.prod_range_succ, map_mul, ih, ← ell_eval (r + 1), hG, map_mul]
    have h1 : (1 : ℕ) ≤ 2 ^ (r + 1) := Nat.one_le_two_pow
    have e : 2 ^ (r + 1 + 1) - 1 = (2 ^ (r + 1) - 1) + 2 ^ (r + 1) := by
      have : (2 : ℕ) ^ (r + 1 + 1) = 2 * 2 ^ (r + 1) := by ring
      omega
    rw [e, pow_add]
    ring

theorem hom_eval (F : ℤ[X]) (M : ℕ) (hF : F.natDegree ≤ M) :
    φ F * a ^ (2 * M) =
      ι (∑ j ∈ range (M + 1), C (F.coeff j) * X ^ j * (1 + X) ^ (2 * (M - j))) := by
  unfold φ
  rw [coe_eval₂RingHom, eval₂_eq_sum_range' _ (Nat.lt_succ_of_le hF), Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjM : j ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have h1 := t_pow j
  have e : 2 * M = 2 * j + 2 * (M - j) := by omega
  have hC : ι (C (F.coeff j)) = algebraMap ℤ K (F.coeff j) := by simp [ι]
  rw [e, pow_add, map_mul, map_mul, map_pow, map_pow, hC, ← h1]
  unfold a
  ring

theorem coeff_hom (e : ℕ → ℤ) (M : ℕ) :
    (∑ j ∈ range (M + 1), C (e j) * X ^ j * (1 + X) ^ (2 * (M - j)) : ℤ[X]).coeff M =
      ∑ j ∈ range (M + 1), e j * (((2 * (M - j)).choose (M - j) : ℕ) : ℤ) := by
  rw [finsetSum_coeff]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjM : j ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul']
  simp only [hjM, ↓reduceIte]
  rw [coeff_one_add_X_pow]

/-! ### The theorem -/

/-- **Main theorem.** Let `M = (2^(r+1) - 1) N` and let `c` be the coefficient of `x^M` in
`((1 + x)(1 + x^2)(1 + x^4) ⋯ (1 + x^(2^r)))^(2N)`.  Then `2^(s M)` divides `c` and `2^(s M + 1)`
does not: the exponent of `2` in `c` is the binary digit sum of `M`. -/
theorem central_valuation_prod (r N : ℕ) :
    (2 : ℤ) ^ s ((2 ^ (r + 1) - 1) * N) ∣
        ((∏ i ∈ range (r + 1), (1 + X ^ (2 ^ i) : ℤ[X])) ^ (2 * N)).coeff ((2 ^ (r + 1) - 1) * N) ∧
      ¬ (2 : ℤ) ^ (s ((2 ^ (r + 1) - 1) * N) + 1) ∣
        ((∏ i ∈ range (r + 1), (1 + X ^ (2 ^ i) : ℤ[X])) ^ (2 * N)).coeff ((2 ^ (r + 1) - 1) * N) := by
  obtain ⟨M, hM⟩ : ∃ M, M = (2 ^ (r + 1) - 1) * N := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, E = G r ^ (2 * N) := ⟨_, rfl⟩
  rw [← hM]
  have hI : InI (E - 1) := by rw [hE]; exact G_pow r N
  have hdeg : E.natDegree ≤ M := by
    have h1 : E.natDegree ≤ 2 * N * (G r).natDegree := by rw [hE]; exact natDegree_pow_le
    have h2 := G_natDegree r
    have h3 : 2 * (G r).natDegree ≤ 2 ^ (r + 1) - 1 := by omega
    calc E.natDegree ≤ 2 * N * (G r).natDegree := h1
      _ = (2 * (G r).natDegree) * N := by ring
      _ ≤ (2 ^ (r + 1) - 1) * N := Nat.mul_le_mul_right N h3
      _ = M := hM.symm
  have hpoly : (∏ i ∈ range (r + 1), (1 + X ^ (2 ^ i) : ℤ[X])) ^ (2 * N) =
      ∑ j ∈ range (M + 1), C (E.coeff j) * X ^ j * (1 + X) ^ (2 * (M - j)) := by
    apply ι_inj
    rw [← hom_eval E M hdeg, map_pow, prod_eval, mul_pow, hE, map_pow, ← pow_mul, hM]
    congr 2
    ring
  rw [hpoly, coeff_hom, Finset.sum_range_succ']
  have h0 : E.coeff 0 = 1 := by
    have := hI.1
    rw [coeff_sub, coeff_one] at this
    simp only [↓reduceIte] at this
    linarith
  have hrest : (2 : ℤ) ^ (s M + 1) ∣
      ∑ j ∈ range M, E.coeff (j + 1) * (((2 * (M - (j + 1))).choose (M - (j + 1)) : ℕ) : ℤ) := by
    refine Finset.dvd_sum fun j hj => ?_
    have hjM : j + 1 ≤ M := Finset.mem_range.mp hj
    have h1 : (2 : ℤ) ^ (s (j + 1) + 1) ∣ E.coeff (j + 1) := by
      have := hI.2 (j + 1)
      rw [coeff_sub, coeff_one] at this
      simpa using this
    have h2 := kummer_dvd (M - (j + 1))
    have h3 : s M ≤ s (j + 1) + s (M - (j + 1)) := by
      have := s_add_le (j + 1) (M - (j + 1))
      rwa [Nat.add_sub_cancel' hjM] at this
    have h4 : (2 : ℤ) ^ (s (j + 1) + 1 + s (M - (j + 1))) ∣
        E.coeff (j + 1) * (((2 * (M - (j + 1))).choose (M - (j + 1)) : ℕ) : ℤ) := by
      rw [pow_add]; exact mul_dvd_mul h1 h2
    exact dvd_trans (pow_dvd_pow 2 (by omega)) h4
  simp only [Nat.sub_zero, h0, one_mul]
  constructor
  · exact dvd_add (dvd_trans (pow_dvd_pow 2 (Nat.le_succ _)) hrest) (kummer_dvd M)
  · intro h
    exact kummer_not_dvd M ((dvd_add_right hrest).mp h)

/-- `1 + x + ⋯ + x^(2^(r+1) - 1) = (1 + x)(1 + x^2) ⋯ (1 + x^(2^r))`. -/
theorem geom_prod (r : ℕ) :
    (∑ i ∈ range (2 ^ (r + 1)), (X : ℤ[X]) ^ i) = ∏ i ∈ range (r + 1), (1 + X ^ (2 ^ i)) := by
  induction r with
  | zero => simp [Finset.sum_range_succ]
  | succ r ih =>
    have e : (2 : ℕ) ^ (r + 1 + 1) = 2 ^ (r + 1) + 2 ^ (r + 1) := by ring
    rw [Finset.prod_range_succ, ← ih, e, Finset.sum_range_add]
    simp only [pow_add]
    rw [← Finset.mul_sum]
    ring

/-- **A402341 and its generalisation.** For `q = 2^(r+1)` and `M = (q - 1) N`, the exponent of `2`
in the coefficient of `x^M` in `(1 + x + ⋯ + x^(q-1))^(2N)` is the binary digit sum of `M`. -/
theorem central_valuation (r N : ℕ) :
    (2 : ℤ) ^ s ((2 ^ (r + 1) - 1) * N) ∣
        ((∑ i ∈ range (2 ^ (r + 1)), (X : ℤ[X]) ^ i) ^ (2 * N)).coeff ((2 ^ (r + 1) - 1) * N) ∧
      ¬ (2 : ℤ) ^ (s ((2 ^ (r + 1) - 1) * N) + 1) ∣
        ((∑ i ∈ range (2 ^ (r + 1)), (X : ℤ[X]) ^ i) ^ (2 * N)).coeff ((2 ^ (r + 1) - 1) * N) := by
  rw [geom_prod]
  exact central_valuation_prod r N

/-- **OEIS A402341**: the case `q = 16`, for the exponent `n = 2N`. -/
theorem oeis_A402341 (N : ℕ) :
    (2 : ℤ) ^ s (15 * N) ∣ ((∑ i ∈ range 16, (X : ℤ[X]) ^ i) ^ (2 * N)).coeff (15 * N) ∧
      ¬ (2 : ℤ) ^ (s (15 * N) + 1) ∣ ((∑ i ∈ range 16, (X : ℤ[X]) ^ i) ^ (2 * N)).coeff (15 * N) :=
  central_valuation 3 N

end A402341

#print axioms A402341.central_valuation
#print axioms A402341.oeis_A402341
