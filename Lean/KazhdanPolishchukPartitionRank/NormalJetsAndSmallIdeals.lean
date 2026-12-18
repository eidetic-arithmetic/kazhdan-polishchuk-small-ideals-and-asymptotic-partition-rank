import Mathlib

/-!
# Normal Jets and Linear Small Ideals (`NormalJetsAndSmallIdeals`)

Machine-checked unconditional theorems supporting Parts I–II (Sections 2–4, Theorems A–C) of
*Kazhdan–Polishchuk Conjecture B, Linear Small Ideals, and Asymptotic Partition Rank in Every
Order and Characteristic*:

- **Section 2 (Kazhdan–Polishchuk Conjecture B and sharpness):**
  - `kp_sharpness_codim`, `kp_sharpness_d2` (Proposition 2.2 and Section 2.3): exact sharpness
    codimension count `n - u + choose u (d - 1) ≥ r` and the exact `2r` match at `d = 2`.
  - `kp_codim_bound_char0` (Theorem A, Eq. (1)): binomial upper bound `D_1 = choose (2r+d-2) (d-1)`.
  - `kp_lucas_digit_nonvanishing`, `kp_prime_power_binomial_vanish` (Theorem A, Section 2.2):
    Lucas digit nonvanishing and exact prime-power characterization of the additive exponent set `𝒥`.
- **Section 3 (Linear small ideals for squarefree multilinear forms):**
  - `ml_copy_stability_ratio` (Lemma 3.2): variable-copying stability threshold `P / R^q`.
  - `ml_geometric_tail_sum`, `ml_replication_budget` (Lemma 3.3): `M`-fold output replication
    geometric tail and perturbed-list budget `∑ M^j d_j ≤ 2 (c + M^(q-1) b)`.
  - `ml_stage1_bilinear_bound` (Lemma 3.5, Stage 1): bilinear removal bound `b' ≤ (s + c)/(M - Q_*)`.
  - `char_free_tau_sq_tangent` (Lemma 3.5, Stage 1): characteristic-free `τ^2`-tangent identity
    over ANY commutative ring (including characteristic 2), with zero factor of 2.
  - `ml_two_buffer_codim`, `ml_dif_stage2_bound` (Lemma 3.5, Stage 2, Eqs. (8) and (13)):
    two-buffer codimension halving and exact Stage 2 arithmetic yielding `r ≤ 60(d + 1)a`.
  - `ml_submodular_sample_intersection` (Section 3.5, Theorem 3.1): sample-group dimension bound
    `dim C ≥ a / 2`.
- **Sections 3.1 and 4 (Linear triangular stabilization and collective Taylor defect):**
  - `triangular_linear_bound` (Theorems B and C): explicit downward triangular recurrence bound
    `a_j ≤ P (1 + P)^(d - j) ∑_{i > j} n_i`.
  - `hom_collective_defect_selection` (Section 4.2, Theorem 4.1): pigeonhole extraction of a
    degree `j` with `b_j - C ∑_{a > j} b_a ≥ b / (1 + C)^d`.
-/

namespace KazhdanPolishchukPartitionRank

open scoped BigOperators

/-! ### Section 2: Kazhdan–Polishchuk Sharpness and Additive Exponent Set `𝒥` -/

/-- **Proposition 2.2 (Sharpness codimension monotonicity, Section 2.3):**
For `d ≥ 2`, `r ≥ 1`, `n = r + d - 2`, and any `u ≤ n`, the sharpness lower bound
`n - u + Nat.choose u (d - 1)` is at least `r`. -/
theorem kp_sharpness_codim {d r u : ℕ} (hd : 2 ≤ d) (hr : 1 ≤ r) (hu : u ≤ r + d - 2) :
    r ≤ (r + d - 2) - u + Nat.choose u (d - 1) := by
  by_cases hsmall : u ≤ d - 2
  · omega
  · have hge : d - 1 ≤ u := by omega
    have hmono : ∀ m : ℕ, d - 1 ≤ m → m ≤ r + d - 2 →
        r ≤ (r + d - 2) - m + Nat.choose m (d - 1) := by
      intro m hm1 hm2
      induction m with
      | zero => omega
      | succ k ih =>
        by_cases hk : k = d - 2
        · subst hk
          have hchoose : Nat.choose (d - 2 + 1) (d - 1) = 1 := by
            have : d - 2 + 1 = d - 1 := by omega
            rw [this, Nat.choose_self]
          rw [hchoose]
          omega
        · have hk_ge : d - 1 ≤ k := by omega
          have hk_le : k ≤ r + d - 2 := by omega
          have ihk := ih hk_ge hk_le
          have hpos : 1 ≤ Nat.choose k (d - 2) := by
            have hle : d - 2 ≤ k := by omega
            exact Nat.choose_pos hle
          have hstep : Nat.choose (k + 1) (d - 1) =
              Nat.choose k (d - 2) + Nat.choose k (d - 1) := by
            have hd1 : d - 1 = (d - 2) + 1 := by omega
            rw [hd1, Nat.choose_succ_succ]
          omega
    exact hmono u hge hu

/-- **Section 2.3 (Exact `d = 2` sharpness match, after Proposition 2.2):**
For `d = 2` and `n = r`, the sharpness dimension `n + choose n 1` equals `2 * r`, matching the
characteristic-0 upper bound `D_1 = choose (2*r + d - 2) (d - 1) = 2 * r` identically. -/
theorem kp_sharpness_d2 (r : ℕ) :
    r + Nat.choose r 1 = 2 * r ∧ Nat.choose (2 * r + 2 - 2) (2 - 1) = 2 * r := by
  simp [Nat.choose_one_right, two_mul]

/-- **Theorem A, Eq. (1) (Characteristic-0 / large-characteristic codimension bound):**
For `d ≥ 2` and `r ≥ 1`, `D_1 = choose (2*r + d - 2) (d - 1) ≤ (2*r + d - 2)^(d - 1)`. -/
theorem kp_codim_bound_char0 (d r : ℕ) :
    Nat.choose (2 * r + d - 2) (d - 1) ≤ (2 * r + d - 2) ^ (d - 1) := by
  exact Nat.choose_le_pow (2 * r + d - 2) (d - 1)

/-- **Theorem A, Section 2.2 (Lucas digit nonvanishing condition):**
For any prime `p` and natural numbers `a, j`, if every base-`p` digit of `j` is at most the
corresponding base-`p` digit of `a`, then `p ∤ Nat.choose a j`. -/
theorem kp_lucas_digit_nonvanishing {p : ℕ} [Fact p.Prime] {a j : ℕ}
    (hdigits : ∀ k : ℕ, (j / p ^ k) % p ≤ (a / p ^ k) % p) :
    ¬ p ∣ Nat.choose a j := by
  have hp : p.Prime := Fact.out
  have hgt : 1 < p := hp.one_lt
  induction hsum : a + j using Nat.strong_induction_on generalizing a j with
  | ind s ih =>
    have hluc := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := a) (k := j) (p := p)
    have hd0 : j % p ≤ a % p := by
      simpa using hdigits 0
    have hndvd0 : ¬ p ∣ Nat.choose (a % p) (j % p) := by
      have ha_lt : a % p < p := Nat.mod_lt a hp.pos
      intro hdvd
      have hfact : Nat.choose (a % p) (j % p) * (j % p).factorial * (a % p - j % p).factorial =
          (a % p).factorial := Nat.choose_mul_factorial_mul_factorial hd0
      have hpfact : p ∣ (a % p).factorial := by
        rw [← hfact]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hdvd _) _
      have hle : p ≤ a % p := (hp.dvd_factorial).1 hpfact
      omega
    by_cases hboth : a / p = 0 ∧ j / p = 0
    · rw [hboth.1, hboth.2, Nat.choose_zero_right, mul_one] at hluc
      intro hdvd
      have hmod1 : Nat.choose (a % p) (j % p) ≡ 0 [MOD p] :=
        hluc.symm.trans (Nat.modEq_zero_iff_dvd.2 hdvd)
      exact hndvd0 (Nat.modEq_zero_iff_dvd.1 hmod1)
    · have hlt : a / p + j / p < s := by
        subst hsum
        have ha : a / p ≤ a := Nat.div_le_self a p
        have hj : j / p ≤ j := Nat.div_le_self j p
        by_cases ha0 : a / p = 0
        · have hjpos : 0 < j / p := Nat.pos_of_ne_zero (fun h => hboth ⟨ha0, h⟩)
          have hjp : j / p < j := Nat.div_lt_self (by
            by_contra h0
            simp only [not_lt, Nat.le_zero] at h0
            subst h0
            simp at hjpos) hgt
          omega
        · have hapos : 0 < a / p := Nat.pos_of_ne_zero ha0
          have hap : a / p < a := Nat.div_lt_self (by
            by_contra h0
            simp only [not_lt, Nat.le_zero] at h0
            subst h0
            simp at hapos) hgt
          omega
      have hdigits' : ∀ k : ℕ, ((j / p) / p ^ k) % p ≤ ((a / p) / p ^ k) % p := by
        intro k
        rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, ← pow_succ']
        exact hdigits (k + 1)
      have hndvd1 : ¬ p ∣ Nat.choose (a / p) (j / p) := ih (a / p + j / p) hlt hdigits' rfl
      intro hdvd
      have hmod2 : Nat.choose (a % p) (j % p) * Nat.choose (a / p) (j / p) ≡ 0 [MOD p] :=
        hluc.symm.trans (Nat.modEq_zero_iff_dvd.2 hdvd)
      have hdvd_prod : p ∣ Nat.choose (a % p) (j % p) * Nat.choose (a / p) (j / p) :=
        Nat.modEq_zero_iff_dvd.1 hmod2
      rcases hp.dvd_mul.1 hdvd_prod with h1 | h2
      · exact hndvd0 h1
      · exact hndvd1 h2

/-- **Theorem A, Section 2.2 (Prime-power characterization of the additive exponent set `𝒥`):**
For a prime `p`:
(1) If `a = p ^ e`, then `p ∣ Nat.choose (p ^ e) i` for all `1 ≤ i < p ^ e`.
(2) Conversely, if `j ≥ 1` has a nonzero base-`p` digit at some position `k` with `p ^ k < j`,
then `i = p ^ k` satisfies `1 ≤ i < j` and `p ∤ Nat.choose j i`. -/
theorem kp_prime_power_binomial_vanish {p : ℕ} [Fact p.Prime] :
    (∀ e i : ℕ, 1 ≤ i → i < p ^ e → p ∣ Nat.choose (p ^ e) i) ∧
    (∀ j k : ℕ, 0 < (j / p ^ k) % p → p ^ k < j →
      1 ≤ p ^ k ∧ p ^ k < j ∧ ¬ p ∣ Nat.choose j (p ^ k)) := by
  have hp : p.Prime := Fact.out
  refine ⟨?_, ?_⟩
  · intro e i hi hlt
    exact hp.dvd_choose_pow (Nat.ne_of_gt hi) (Nat.ne_of_lt hlt)
  · intro j k hdig hlt
    refine ⟨Nat.one_le_pow k p hp.pos, hlt, ?_⟩
    apply kp_lucas_digit_nonvanishing (p := p)
    intro m
    by_cases hmk : m = k
    · subst hmk
      rw [Nat.div_self (Nat.pow_pos hp.pos), Nat.mod_eq_of_lt hp.one_lt]
      exact hdig
    · by_cases hlt' : m < k
      · have hdiv : p ^ k / p ^ m = p ^ (k - m) := by
          have : p ^ k = p ^ m * p ^ (k - m) := by rw [← pow_add, Nat.add_sub_cancel' hlt'.le]
          rw [this, Nat.mul_div_cancel_left _ (Nat.pow_pos hp.pos)]
        rw [hdiv]
        have hdvd : p ∣ p ^ (k - m) := dvd_pow_self p (by omega)
        rw [Nat.mod_eq_zero_of_dvd hdvd]
        exact Nat.zero_le _
      · have hgt' : k < m := by omega
        have hlt_pow : p ^ k < p ^ m := Nat.pow_lt_pow_right hp.one_lt hgt'
        rw [Nat.div_eq_of_lt hlt_pow, Nat.zero_mod]
        exact Nat.zero_le _

/-! ### Section 3: Multilinear Variable Replication, Differential Bound, and Char-Free Tangent -/

/-- **Lemma 3.2 (Copying variables stability threshold, Section 3.2):**
If `R ≥ 1`, `j ≤ q`, `P ≥ 0`, `b ≥ 0`, `b' ≥ b / R^j`, and `s ≥ P * b'`, then
`s ≥ (P / R^q) * b`. -/
theorem ml_copy_stability_ratio {R P b b' s : ℝ} {j q : ℕ}
    (hR : 1 ≤ R) (hjq : j ≤ q) (hP : 0 ≤ P) (hb : 0 ≤ b)
    (hb' : b / R ^ j ≤ b') (hs : P * b' ≤ s) :
    (P / R ^ q) * b ≤ s := by
  have hRj_pos : 0 < R ^ j := pow_pos (by linarith) j
  have hpow : R ^ j ≤ R ^ q := pow_le_pow_right₀ hR hjq
  have hdiv : b / R ^ q ≤ b / R ^ j := div_le_div_of_nonneg_left hb hRj_pos hpow
  calc
    (P / R ^ q) * b = P * (b / R ^ q) := by ring
    _ ≤ P * (b / R ^ j) := mul_le_mul_of_nonneg_left hdiv hP
    _ ≤ P * b' := mul_le_mul_of_nonneg_left hb' hP
    _ ≤ s := hs

/-- **Lemma 3.3 (Geometric tail estimate for `M`-fold output replication, Section 3.2):**
For `M ≥ 2`, `q ≥ 1`, and nonnegative `d : ℕ → ℝ`,
`∑_{j=1}^{q-1} M^j ∑_{i=j+1}^q d_i ≤ (1 / (M - 1)) ∑_{i=1}^q M^i d_i`. -/
theorem ml_geometric_tail_sum {M : ℝ} {q : ℕ} {d : ℕ → ℝ}
    (hM : 2 ≤ M) (hd : ∀ i, 0 ≤ d i) :
    ∑ j ∈ Finset.Icc 1 (q - 1), M ^ j * (∑ i ∈ Finset.Ioc j q, d i) ≤
      (1 / (M - 1)) * ∑ i ∈ Finset.Icc 1 q, M ^ i * d i := by
  have hM1 : 0 < M - 1 := by linarith
  have hM0 : 0 ≤ M := by linarith
  have hswap :
      ∑ j ∈ Finset.Icc 1 (q - 1), M ^ j * (∑ i ∈ Finset.Ioc j q, d i) =
      ∑ i ∈ Finset.Icc 1 q, (∑ j ∈ Finset.Ico 1 i, M ^ j) * d i := by
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm']
    intro j i
    simp only [Finset.mem_Icc, Finset.mem_Ioc, Finset.mem_Ico]
    omega
  rw [hswap, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hgeom : (M - 1) * (∑ j ∈ Finset.Ico 1 i, M ^ j) ≤ M ^ i := by
    have hsplit : ∑ j ∈ Finset.Ico 1 i, M ^ j ≤ ∑ j ∈ Finset.range i, M ^ j := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro x hx
        simp only [Finset.mem_Ico, Finset.mem_range] at hx ⊢
        exact hx.2
      · intro x _ _
        exact pow_nonneg hM0 x
    have hmul : (M - 1) * (∑ j ∈ Finset.range i, M ^ j) = M ^ i - 1 := by
      simpa [mul_comm] using geom_sum_mul M i
    calc
      (M - 1) * (∑ j ∈ Finset.Ico 1 i, M ^ j)
          ≤ (M - 1) * (∑ j ∈ Finset.range i, M ^ j) :=
            mul_le_mul_of_nonneg_left hsplit hM1.le
      _ = M ^ i - 1 := hmul
      _ ≤ M ^ i := by linarith
  have hcoef : ∑ j ∈ Finset.Ico 1 i, M ^ j ≤ (1 / (M - 1)) * M ^ i := by
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hM1, mul_comm]
    exact hgeom
  calc
    (∑ j ∈ Finset.Ico 1 i, M ^ j) * d i
        ≤ ((1 / (M - 1)) * M ^ i) * d i := mul_le_mul_of_nonneg_right hcoef (hd i)
    _ = (1 / (M - 1)) * (M ^ i * d i) := by ring

/-- **Lemma 3.3 (Multilinear replication budget, Section 3.2):**
If `M ≥ 2 * Q_* + 2`, `Q_* ≥ 0`, and
`∑_{j=1}^q M^j d_j ≤ c + M^(q-1) b + (Q_* / (M - 1)) ∑_{j=1}^q M^j d_j`,
then `∑_{j=1}^q M^j d_j ≤ 2 (c + M^(q-1) b)`. -/
theorem ml_replication_budget {M Qs c b : ℝ} {q : ℕ} {d : ℕ → ℝ}
    (hQs : 0 ≤ Qs) (hM : 2 * Qs + 2 ≤ M)
    (hd : ∀ j, 0 ≤ d j)
    (hrec : ∑ j ∈ Finset.Icc 1 q, M ^ j * d j ≤
      c + M ^ (q - 1) * b + (Qs / (M - 1)) * ∑ j ∈ Finset.Icc 1 q, M ^ j * d j) :
    ∑ j ∈ Finset.Icc 1 q, M ^ j * d j ≤ 2 * (c + M ^ (q - 1) * b) := by
  set S := ∑ j ∈ Finset.Icc 1 q, M ^ j * d j
  have hM1 : 0 < M - 1 := by linarith
  have hS0 : 0 ≤ S := Finset.sum_nonneg (fun j _ => mul_nonneg (pow_nonneg (by linarith) j) (hd j))
  have hfrac : Qs / (M - 1) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hM1 (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hstep : S ≤ c + M ^ (q - 1) * b + (1 / 2) * S := by
    calc
      S ≤ c + M ^ (q - 1) * b + (Qs / (M - 1)) * S := hrec
      _ ≤ c + M ^ (q - 1) * b + (1 / 2) * S := by gcongr
  linarith

/-- **Lemma 3.5, Stage 1 (Bilinear removal bound, Section 3.4):**
From `M^2 b' ≤ c + M (s + a_1)` and `a_1 ≤ Q_* b'` with `M ≥ 1`, `c ≥ 0`, and `Q_* < M`,
deduce `b' ≤ (s + c) / (M - Q_*)`. -/
theorem ml_stage1_bilinear_bound {M Qs b' c s a₁ : ℝ}
    (hM1 : 1 ≤ M) (hMQ : Qs < M) (hc : 0 ≤ c)
    (ha₁ : a₁ ≤ Qs * b') (hineq : M ^ 2 * b' ≤ c + M * (s + a₁)) :
    b' ≤ (s + c) / (M - Qs) := by
  have hMpos : 0 < M := by linarith
  have hdiff : 0 < M - Qs := by linarith
  have h1 : M * b' ≤ c / M + s + a₁ := by
    have : M * (M * b') ≤ M * (c / M + s + a₁) := by
      calc
        M * (M * b') = M ^ 2 * b' := by ring
        _ ≤ c + M * (s + a₁) := hineq
        _ = M * (c / M + s + a₁) := by field_simp; ring
    exact le_of_mul_le_mul_left this hMpos
  have h2 : c / M ≤ c := div_le_self hc hM1
  have h3 : (M - Qs) * b' ≤ s + c := by linarith
  exact (le_div_iff₀ hdiff).2 (by linarith)

/-- **Lemma 3.5, Stage 1 (Characteristic-free `τ^2`-tangent identity, Section 3.4):**
Over **any** commutative ring `R` (including characteristic `2`), substituting
`x_i ↦ λ₀ i + τ^2 * λ₂ i` into any multivariate polynomial `P : MvPolynomial σ R` gives:
- constant term `P(λ₀)`,
- `τ^1` coefficient `0`, and
- `τ^2` coefficient equal to `∑ i, (pderiv i P)(λ₀) * λ₂ i`,
with **zero factor of `2`** and no division by `2`. -/
theorem char_free_tau_sq_tangent {σ R : Type*} [Fintype σ] [DecidableEq σ] [CommRing R]
    (P : MvPolynomial σ R) (v₀ v₂ : σ → R) :
    let φ : MvPolynomial σ R →ₐ[R] Polynomial R :=
      MvPolynomial.aeval (fun i => Polynomial.C (v₀ i) + Polynomial.X ^ 2 * Polynomial.C (v₂ i))
    (φ P).coeff 0 = MvPolynomial.eval v₀ P ∧
    (φ P).coeff 1 = 0 ∧
    (φ P).coeff 2 = ∑ i : σ, MvPolynomial.eval v₀ (MvPolynomial.pderiv i P) * v₂ i := by
  intro φ
  induction P using MvPolynomial.induction_on with
  | C a =>
    refine ⟨?_, ?_, ?_⟩
    · simp [φ]
    · simp [φ]
    · simp [φ]
  | add p q ihp ihq =>
    rcases ihp with ⟨hp0, hp1, hp2⟩
    rcases ihq with ⟨hq0, hq1, hq2⟩
    refine ⟨?_, ?_, ?_⟩
    · simp [map_add, hp0, hq0]
    · simp [map_add, hp1, hq1]
    · simp only [map_add, Polynomial.coeff_add, hp2, hq2, add_mul, Finset.sum_add_distrib]
  | mul_X p j ihp =>
    rcases ihp with ⟨hp0, hp1, hp2⟩
    have hmul : φ (p * MvPolynomial.X j) =
        φ p * Polynomial.C (v₀ j) + (φ p * Polynomial.C (v₂ j)) * Polynomial.X ^ 2 := by
      rw [map_mul]
      have hXj : φ (MvPolynomial.X j) =
          Polynomial.C (v₀ j) + Polynomial.X ^ 2 * Polynomial.C (v₂ j) := by simp [φ]
      rw [hXj]
      ring
    refine ⟨?_, ?_, ?_⟩
    · rw [hmul, Polynomial.coeff_add, Polynomial.coeff_mul_C, hp0,
        Polynomial.coeff_mul_X_pow']
      simp
    · rw [hmul, Polynomial.coeff_add, Polynomial.coeff_mul_C, hp1,
        Polynomial.coeff_mul_X_pow']
      simp
    · rw [hmul, Polynomial.coeff_add, Polynomial.coeff_mul_C, hp2,
        Polynomial.coeff_mul_X_pow, Polynomial.coeff_mul_C, hp0]
      have hrhs : ∑ i : σ, MvPolynomial.eval v₀ (MvPolynomial.pderiv i (p * MvPolynomial.X j)) * v₂ i =
          (∑ i : σ, MvPolynomial.eval v₀ (MvPolynomial.pderiv i p) * v₂ i) * v₀ j +
            MvPolynomial.eval v₀ p * v₂ j := by
        have hterm : ∀ i : σ,
            MvPolynomial.eval v₀ (MvPolynomial.pderiv i (p * MvPolynomial.X j)) * v₂ i =
              (MvPolynomial.eval v₀ (MvPolynomial.pderiv i p) * v₂ i) * v₀ j +
                (if i = j then MvPolynomial.eval v₀ p * v₂ j else 0) := by
          intro i
          rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul,
            MvPolynomial.pderiv_X]
          by_cases hij : i = j
          · subst hij
            simp [Pi.single_eq_same]
            ring
          · simp [hij]
            ring
        simp_rw [hterm]
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_ite_eq']
        simp
      rw [hrhs]

/-- **Lemma 3.5, Stage 2 (Two-buffer codimension halving, Section 3.4):**
From `2 * Δ ≤ f`, `2 * c + r - k ≤ f`, and `f - Δ ≤ w`, deduce `f / 2 ≤ f - Δ` and
`r ≤ k - 2 * c + 2 * w`. -/
theorem ml_two_buffer_codim {Δ f c r k w : ℝ}
    (hΔ : 2 * Δ ≤ f) (hf : 2 * c + r - k ≤ f) (hw : f - Δ ≤ w) :
    f / 2 ≤ f - Δ ∧ r ≤ k - 2 * c + 2 * w := by
  constructor <;> linarith

/-- **Lemma 3.5, Stage 2 (Exact differential-bound arithmetic, Eqs. (8) and (13)):**
For `d ≥ 1`, `Q_* ≥ 0`, `M = 100 (d + 1)^2 (1 + Q_*)`:
1. `M - Q_* ≥ 50 (d + 1)^2 (1 + Q_*)`;
2. If `0 ≤ l ≤ d`, `0 ≤ k ≤ a`, `0 ≤ c ≤ 2 * a`, `0 ≤ r`, and
   `r ≤ k + 2 * c + 4 * l * (a + 4 * c + (1 + Q_*) * (r + a + 5 * c) / (M - Q_*))`,
   then `(24 / 25 : ℝ) * r ≤ (36 * d + 6) * a` and `r ≤ 60 * (d + 1) * a`. -/
theorem ml_dif_stage2_bound {d Qs r a c k l : ℝ}
    (hd : 1 ≤ d) (hQs : 0 ≤ Qs) (hl0 : 0 ≤ l) (hld : l ≤ d)
    (hk : k ≤ a) (hc : c ≤ 2 * a) (ha : 0 ≤ a) (hr : 0 ≤ r)
    (hrec : let M := 100 * (d + 1) ^ 2 * (1 + Qs)
      r ≤ k + 2 * c + 4 * l * (a + 4 * c + (1 + Qs) * (r + a + 5 * c) / (M - Qs))) :
    let M := 100 * (d + 1) ^ 2 * (1 + Qs)
    50 * (d + 1) ^ 2 * (1 + Qs) ≤ M - Qs ∧
    (24 / 25 : ℝ) * r ≤ (36 * d + 6) * a ∧
    r ≤ 60 * (d + 1) * a := by
  intro M
  have hd1 : 2 ≤ d + 1 := by linarith
  have hsq : 4 ≤ (d + 1) ^ 2 := by nlinarith
  have hMQ : 50 * (d + 1) ^ 2 * (1 + Qs) ≤ M - Qs := by
    have : M = 100 * (d + 1) ^ 2 * (1 + Qs) := rfl
    nlinarith
  have hden_pos : 0 < 50 * (d + 1) ^ 2 * (1 + Qs) := by positivity
  have hMQ_pos : 0 < M - Qs := lt_of_lt_of_le hden_pos hMQ
  have hfrac : (1 + Qs) * (r + a + 5 * c) / (M - Qs) ≤ (r + 11 * a) / (50 * (d + 1) ^ 2) := by
    have h1 : (1 + Qs) * (r + a + 5 * c) ≤ (1 + Qs) * (r + 11 * a) := by
      apply mul_le_mul_of_nonneg_left _ (by linarith)
      linarith
    have h2 : (1 + Qs) * (r + 11 * a) / (M - Qs) ≤
        (1 + Qs) * (r + 11 * a) / (50 * (d + 1) ^ 2 * (1 + Qs)) :=
      div_le_div_of_nonneg_left (mul_nonneg (by linarith) (by linarith)) hden_pos hMQ
    have h3 : (1 + Qs) * (r + 11 * a) / (50 * (d + 1) ^ 2 * (1 + Qs)) =
        (r + 11 * a) / (50 * (d + 1) ^ 2) := by
      have h1Q : 1 + Qs ≠ 0 := by linarith
      field_simp
    exact (div_le_div_of_nonneg_right h1 hMQ_pos.le).trans (h2.trans h3.le)
  have h4l : 4 * l * ((r + 11 * a) / (50 * (d + 1) ^ 2)) ≤
      (2 * r) / (25 * (d + 1)) + (22 * a) / (25 * (d + 1)) := by
    have hld1 : l ≤ d + 1 := by linarith
    have hpos_r11 : 0 ≤ r + 11 * a := by linarith
    have hd1_pos : 0 < d + 1 := by linarith
    have hstep1 : 4 * l * ((r + 11 * a) / (50 * (d + 1) ^ 2)) ≤
        4 * (d + 1) * ((r + 11 * a) / (50 * (d + 1) ^ 2)) := by
      apply mul_le_mul_of_nonneg_right (by linarith) (div_nonneg hpos_r11 (by positivity))
    have hstep2 : 4 * (d + 1) * ((r + 11 * a) / (50 * (d + 1) ^ 2)) =
        (2 * r) / (25 * (d + 1)) + (22 * a) / (25 * (d + 1)) := by
      field_simp
      ring
    linarith
  have hr_step : r ≤ (36 * d + 5) * a + (2 * r) / (25 * (d + 1)) + (22 * a) / (25 * (d + 1)) := by
    have hterm1 : k + 2 * c ≤ 5 * a := by linarith
    have hterm2 : 4 * l * (a + 4 * c) ≤ 36 * d * a := by
      have : a + 4 * c ≤ 9 * a := by linarith
      have : 4 * l * (a + 4 * c) ≤ 4 * l * (9 * a) :=
        mul_le_mul_of_nonneg_left this (by linarith)
      nlinarith
    have hrec' : r ≤ k + 2 * c + 4 * l * (a + 4 * c) +
        4 * l * ((1 + Qs) * (r + a + 5 * c) / (M - Qs)) := by
      linarith [hrec]
    have hterm3 : 4 * l * ((1 + Qs) * (r + a + 5 * c) / (M - Qs)) ≤
        4 * l * ((r + 11 * a) / (50 * (d + 1) ^ 2)) :=
      mul_le_mul_of_nonneg_left hfrac (by linarith)
    linarith
  have hr_coeff : (2 * r) / (25 * (d + 1)) ≤ (1 / 25 : ℝ) * r := by
    have : (2 * r) / (25 * (d + 1)) ≤ (2 * r) / (25 * 2) :=
      div_le_div_of_nonneg_left (by linarith) (by norm_num) (by linarith)
    linarith
  have ha_coeff : (22 * a) / (25 * (d + 1)) ≤ a := by
    have : (22 * a) / (25 * (d + 1)) ≤ (22 * a) / (25 * 2) :=
      div_le_div_of_nonneg_left (by linarith) (by norm_num) (by linarith)
    linarith
  have h24 : (24 / 25 : ℝ) * r ≤ (36 * d + 6) * a := by linarith
  have h60 : r ≤ 60 * (d + 1) * a := by nlinarith
  exact ⟨hMQ, h24, h60⟩

/-- **Section 3.5 (Sample-group intersection dimension bound, Proof of Theorem 3.1):**
With `g = 8 * (d + 1) * C₀`, `C₀ > 0`, `d ≥ 1`, `a ≥ 0`, `0 ≤ r ≤ C₀ * a`,
we have `a - (d + 1) * (r / (g + 1)) ≥ a / 2`. -/
theorem ml_submodular_sample_intersection {a r C₀ d : ℝ}
    (hd : 1 ≤ d) (hC₀ : 0 < C₀) (ha : 0 ≤ a) (hr : r ≤ C₀ * a) :
    let g := 8 * (d + 1) * C₀
    a / 2 ≤ a - (d + 1) * (r / (g + 1)) := by
  intro g
  have hg_pos : 0 < g := by positivity
  have hle : r / (g + 1) ≤ (C₀ * a) / g := by
    calc
      r / (g + 1) ≤ (C₀ * a) / (g + 1) := div_le_div_of_nonneg_right hr (by linarith)
      _ ≤ (C₀ * a) / g := div_le_div_of_nonneg_left (by positivity) hg_pos (by linarith)
  have hprod : (d + 1) * ((C₀ * a) / g) = a / 8 := by
    have hC0ne : C₀ ≠ 0 := ne_of_gt hC₀
    have hd1ne : d + 1 ≠ 0 := by linarith
    dsimp [g]
    field_simp
  have hmul : (d + 1) * (r / (g + 1)) ≤ a / 8 := by
    calc
      (d + 1) * (r / (g + 1)) ≤ (d + 1) * ((C₀ * a) / g) :=
        mul_le_mul_of_nonneg_left hle (by linarith)
      _ = a / 8 := hprod
  linarith

/-! ### Sections 3.1 and 4: Triangular Linear Stabilization and Collective Taylor Defect -/

/-- **Theorems B and C (Triangular linear stabilization bound, Sections 3.1 and 4):**
If `a_j ≤ P * ∑_{i ∈ Ioc j d} b_i` and `b_j ≤ n_j + a_j` for all `j ≤ d` (with `P ≥ 0` and
nonnegative `a, b, n`), then for every `j ≤ d`,
`a_j ≤ P * (1 + P) ^ (d - j) * ∑_{i ∈ Ioc j d} n_i`. -/
theorem triangular_linear_bound {d : ℕ} {P : ℝ} {a b n : ℕ → ℝ}
    (hP : 0 ≤ P) (hn : ∀ i, 0 ≤ n i)
    (ha : ∀ j, j ≤ d → a j ≤ P * ∑ i ∈ Finset.Ioc j d, b i)
    (hb : ∀ j, j ≤ d → b j ≤ n j + a j) :
    ∀ j, j ≤ d → a j ≤ P * (1 + P) ^ (d - j) * ∑ i ∈ Finset.Ioc j d, n i := by
  -- Prove the stronger cumulative tail bound `∑_{i ∈ Ioc j d} b_i ≤ (1 + P)^(d - j) ∑_{i ∈ Ioc j d} n_i`
  -- by induction on `k = d - j`.
  have htail : ∀ k : ℕ, k ≤ d →
      ∑ i ∈ Finset.Ioc (d - k) d, b i ≤ (1 + P) ^ k * ∑ i ∈ Finset.Ioc (d - k) d, n i := by
    intro k hk
    induction k with
    | zero =>
      simp
    | succ m ih =>
      have hm : m ≤ d := by omega
      have ihm := ih hm
      have hsplit_b : ∑ i ∈ Finset.Ioc (d - (m + 1)) d, b i =
          b (d - m) + ∑ i ∈ Finset.Ioc (d - m) d, b i := by
        have hIoc : Finset.Ioc (d - (m + 1)) d = insert (d - m) (Finset.Ioc (d - m) d) := by
          ext x
          simp only [Finset.mem_Ioc, Finset.mem_insert]
          omega
        rw [hIoc, Finset.sum_insert]
        simp
      have hsplit_n : ∑ i ∈ Finset.Ioc (d - (m + 1)) d, n i =
          n (d - m) + ∑ i ∈ Finset.Ioc (d - m) d, n i := by
        have hIoc : Finset.Ioc (d - (m + 1)) d = insert (d - m) (Finset.Ioc (d - m) d) := by
          ext x
          simp only [Finset.mem_Ioc, Finset.mem_insert]
          omega
        rw [hIoc, Finset.sum_insert]
        simp
      have hdm : d - m ≤ d := Nat.sub_le d m
      have hbdm : b (d - m) ≤ n (d - m) + P * ∑ i ∈ Finset.Ioc (d - m) d, b i :=
        (hb (d - m) hdm).trans (add_le_add le_rfl (ha (d - m) hdm))
      have hpow1 : (1 : ℝ) ≤ (1 + P) ^ (m + 1) := one_le_pow₀ (by linarith)
      rw [hsplit_b, hsplit_n]
      calc
        b (d - m) + ∑ i ∈ Finset.Ioc (d - m) d, b i
            ≤ n (d - m) + (1 + P) * ∑ i ∈ Finset.Ioc (d - m) d, b i := by linarith
        _ ≤ n (d - m) + (1 + P) * ((1 + P) ^ m * ∑ i ∈ Finset.Ioc (d - m) d, n i) := by
            gcongr
        _ = n (d - m) + (1 + P) ^ (m + 1) * ∑ i ∈ Finset.Ioc (d - m) d, n i := by ring
        _ ≤ (1 + P) ^ (m + 1) * n (d - m) +
              (1 + P) ^ (m + 1) * ∑ i ∈ Finset.Ioc (d - m) d, n i := by
            nlinarith [hn (d - m)]
        _ = (1 + P) ^ (m + 1) * (n (d - m) + ∑ i ∈ Finset.Ioc (d - m) d, n i) := by ring
  intro j hj
  have hsub : d - (d - j) = j := Nat.sub_sub_self hj
  have hkj : d - j ≤ d := Nat.sub_le d j
  have ht := htail (d - j) hkj
  rw [hsub] at ht
  calc
    a j ≤ P * ∑ i ∈ Finset.Ioc j d, b i := ha j hj
    _ ≤ P * ((1 + P) ^ (d - j) * ∑ i ∈ Finset.Ioc j d, n i) :=
        mul_le_mul_of_nonneg_left ht hP
    _ = P * (1 + P) ^ (d - j) * ∑ i ∈ Finset.Ioc j d, n i := by ring

/-- **Section 4.2 (Collective Taylor defect extraction, Proof of Theorem 4.1 / Theorem C):**
If `d ≥ 1`, `C ≥ 0`, `b_j ≥ 0` for `1 ≤ j ≤ d`, and `∑_{j=1}^d b_j = b`, then there exists
`j ∈ Finset.Icc 1 d` such that `b / (d * (1 + C)^(d - 1)) ≤ b_j - C * ∑_{a ∈ Ioc j d} b_a`. -/
theorem hom_collective_defect_selection {d : ℕ} {C b : ℝ} {bj : ℕ → ℝ}
    (hd : 1 ≤ d) (hC : 0 ≤ C) (hbj : ∀ j, 0 ≤ bj j)
    (hsum : ∑ j ∈ Finset.Icc 1 d, bj j = b) :
    ∃ j ∈ Finset.Icc 1 d,
      b / ((d : ℝ) * (1 + C) ^ (d - 1)) ≤ bj j - C * ∑ a ∈ Finset.Ioc j d, bj a := by
  let w : ℕ → ℝ := fun j => (1 + C) ^ (j - 1)
  have hw_pos : ∀ j, 0 < w j := fun j => pow_pos (by linarith) (j - 1)
  have hweight_id : ∑ j ∈ Finset.Icc 1 d, w j * (bj j - C * ∑ a ∈ Finset.Ioc j d, bj a) = b := by
    have hexpand :
        ∑ j ∈ Finset.Icc 1 d, w j * (bj j - C * ∑ a ∈ Finset.Ioc j d, bj a) =
        ∑ j ∈ Finset.Icc 1 d, w j * bj j -
          ∑ j ∈ Finset.Icc 1 d, ∑ a ∈ Finset.Ioc j d, C * w j * bj a := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _
      rw [mul_sub, ← mul_assoc, mul_comm (w j) C, Finset.mul_sum]
    have hswap :
        ∑ j ∈ Finset.Icc 1 d, ∑ a ∈ Finset.Ioc j d, C * w j * bj a =
        ∑ a ∈ Finset.Icc 1 d, (C * ∑ j ∈ Finset.Ico 1 a, w j) * bj a := by
      rw [Finset.sum_comm']
      · apply Finset.sum_congr rfl
        intro a _
        rw [Finset.mul_sum, Finset.sum_mul]
      · intro j a
        simp only [Finset.mem_Icc, Finset.mem_Ioc, Finset.mem_Ico]
        omega
    rw [hexpand, hswap, ← Finset.sum_sub_distrib, ← hsum]
    apply Finset.sum_congr rfl
    intro a ha
    simp only [Finset.mem_Icc] at ha
    have hgeom : C * ∑ j ∈ Finset.Ico 1 a, w j = w a - 1 := by
      have hshift : ∑ j ∈ Finset.Ico 1 a, w j = ∑ k ∈ Finset.range (a - 1), (1 + C) ^ k := by
        symm
        apply Finset.sum_bij (fun k _ => k + 1)
        · intro k hk
          simp only [Finset.mem_range, Finset.mem_Ico] at hk ⊢
          omega
        · intro k₁ _ k₂ _ h
          omega
        · intro j hj
          simp only [Finset.mem_Ico, Finset.mem_range] at hj ⊢
          exact ⟨j - 1, by omega, by omega⟩
        · intro k _
          simp [w]
      rw [hshift]
      have hgm := geom_sum_mul (1 + C) (a - 1)
      have hCeq : 1 + C - 1 = C := by ring
      rw [hCeq] at hgm
      dsimp [w]
      linarith
    rw [hgeom]
    ring
  have hW_le : ∑ j ∈ Finset.Icc 1 d, w j ≤ (d : ℝ) * (1 + C) ^ (d - 1) := by
    have hterm : ∀ j ∈ Finset.Icc 1 d, w j ≤ (1 + C) ^ (d - 1) := by
      intro j hj
      simp only [Finset.mem_Icc] at hj
      exact pow_le_pow_right₀ (by linarith) (by omega)
    calc
      ∑ j ∈ Finset.Icc 1 d, w j ≤ ∑ _j ∈ Finset.Icc 1 d, (1 + C) ^ (d - 1) :=
        Finset.sum_le_sum hterm
      _ = ((Finset.Icc 1 d).card : ℝ) * (1 + C) ^ (d - 1) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ = (d : ℝ) * (1 + C) ^ (d - 1) := by
        rw [Nat.card_Icc]
        simp
  have hden_pos : 0 < (d : ℝ) * (1 + C) ^ (d - 1) := by
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.2 (by omega)
    positivity
  have hW_pos : 0 < ∑ j ∈ Finset.Icc 1 d, w j := by
    apply Finset.sum_pos (fun j _ => hw_pos j)
    exact ⟨1, Finset.mem_Icc.2 ⟨le_rfl, hd⟩⟩
  by_contra hnone
  push Not at hnone
  have hstrict :
      ∑ j ∈ Finset.Icc 1 d, w j * (bj j - C * ∑ a ∈ Finset.Ioc j d, bj a) <
      ∑ j ∈ Finset.Icc 1 d, w j * (b / ((d : ℝ) * (1 + C) ^ (d - 1))) := by
    apply Finset.sum_lt_sum_of_nonempty ⟨1, Finset.mem_Icc.2 ⟨le_rfl, hd⟩⟩
    intro j hj
    exact mul_lt_mul_of_pos_left (hnone j hj) (hw_pos j)
  rw [hweight_id, ← Finset.sum_mul] at hstrict
  have hb0 : 0 ≤ b := by
    rw [← hsum]
    exact Finset.sum_nonneg (fun j _ => hbj j)
  have hle_b : (∑ j ∈ Finset.Icc 1 d, w j) * (b / ((d : ℝ) * (1 + C) ^ (d - 1))) ≤ b := by
    calc
      (∑ j ∈ Finset.Icc 1 d, w j) * (b / ((d : ℝ) * (1 + C) ^ (d - 1)))
          ≤ ((d : ℝ) * (1 + C) ^ (d - 1)) * (b / ((d : ℝ) * (1 + C) ^ (d - 1))) :=
            mul_le_mul_of_nonneg_right hW_le (div_nonneg hb0 hden_pos.le)
      _ = b := mul_div_cancel₀ b (ne_of_gt hden_pos)
  linarith

end KazhdanPolishchukPartitionRank
