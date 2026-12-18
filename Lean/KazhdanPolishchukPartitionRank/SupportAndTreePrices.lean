import Mathlib

/-!
# Strassen Support Functionals, Imperfect-Field Separation, and Laminar Tree Prices (`SupportAndTreePrices`)

Machine-checked unconditional theorems supporting Part III (Sections 5–6, Theorems D and E) of
*Kazhdan–Polishchuk Conjecture B, Linear Small Ideals, and Asymptotic Partition Rank in Every
Order and Characteristic*:

- **Section 5 (Shannon entropy, relative entropy, canonical slices, and Theorem D):**
  - `shannonEntropy_nonneg`, `shannonEntropy_le_log_card`,
    `shannonEntropy_lt_log_card_of_ne_uniform`, `shannonEntropy_concave`: complete theory of
    discrete Shannon entropy `H(p) = ∑ x ∈ s, Real.negMulLog (p x)`, including strict concavity
    and strict suboptimality of non-uniform distributions.
  - `kl_cost_upper_bound` (Sections 5.3–5.4, Eqs. (21) and (23)): dual relative-entropy cost bound.
  - `canonical_slice_flag_bound` (Lemma 5.3): canonical invariant slice dimension bound `≤ d^3 D_i`.
  - `direct_sum_entropy_max` (Sections 5.3 and 6.4): exact binary-mixing entropy maximum
    `max_{u ∈ [0,1]} (H(u, 1-u) + u L₁ + (1-u) L₂) = log (exp L₁ + exp L₂)`.
  - `imperfect_field_expected_sum`, `imperfect_field_strict_gap`,
    `imperfect_field_boundary_attains_log_p` (**Theorem D(iii), Section 5.4**): complete
    machine-checked proof that on `S_p = {(i, j, k) ∈ (Fin p)^3 : i + j + k = p - 1}` (`p ≥ 2`),
    every strictly positive weight vector `θ` has weighted marginal entropy strictly `< log p`,
    while boundary weights `(1/2, 1/2, 0)` attain `log p` identically.
- **Section 6 (Flagged tensor products, laminar tree functionals, and Theorem E):**
  - `flag_semistability_weight_identity` (Lemma 6.1, Eqs. (24) and (25)): summation-by-parts
    identities for suffix exterior weights and block multidegrees.
  - `dual_pivot_union_bound` (Lemma 6.4): vertex union bound `∑ m_i ≤ k - 1`.
  - `tree_potential_sum_consistency` (Lemma 6.5, Eqs. (29)–(30)): tree edge-vertex potential sum.
  - `dual_order_adjacent_swap_weak` (Lemma 6.7): adjacent-inversion probability comparison and
    weak monotonicity of pivot mass across opposite-priority edge orders.
  - `tree_certificate_cut_sum` (Proposition 6.8): global subspace-cut difference sum `≥ 1`.
  - `spectral_point_superadd_submul` (Theorems D(i), E(ii), and F(iii) / Corollary 9.4):
    polarizing additivity + squaring multiplicativity to full multiplicativity, and
    superadditivity / supermultiplicativity of `inf` over spectral points.
  - `tree_direct_sum_shift` (Section 6.4, Theorem E(ii)): integer-shift normalization for
    direct-sum tree certificates.
-/

namespace KazhdanPolishchukPartitionRank

open scoped BigOperators

/-! ### Discrete Shannon Entropy and Dual Cost Formulation -/

/-- Discrete Shannon entropy `H(p) = -∑_{x ∈ s} p(x) log p(x)` using natural logarithms and the
continuous convention `0 log 0 = 0` (`Real.negMulLog`). -/
noncomputable def shannonEntropy {α : Type*} (p : α → ℝ) (s : Finset α) : ℝ :=
  ∑ x ∈ s, Real.negMulLog (p x)

/-- **Section 1.1 & Section 5 (Nonnegativity of Shannon entropy):**
For any probability distribution `p` on a finite set `s`, `0 ≤ H(p)`. -/
theorem shannonEntropy_nonneg {α : Type*} {p : α → ℝ} {s : Finset α}
    (hp0 : ∀ x ∈ s, 0 ≤ p x) (hsum : ∑ x ∈ s, p x = 1) :
    0 ≤ shannonEntropy p s := by
  unfold shannonEntropy
  apply Finset.sum_nonneg
  intro x hx
  have hle1 : p x ≤ 1 := by
    rw [← hsum]
    exact Finset.single_le_sum hp0 hx
  exact Real.negMulLog_nonneg (hp0 x hx) hle1

/-- **Section 5 (Shannon entropy upper bound `H(p) ≤ log |s|`):**
For any probability distribution `p` on a nonempty finite set `s`, `H(p) ≤ Real.log s.card`. -/
theorem shannonEntropy_le_log_card {α : Type*} {p : α → ℝ} {s : Finset α}
    (hs : s.Nonempty) (hp0 : ∀ x ∈ s, 0 ≤ p x) (hsum : ∑ x ∈ s, p x = 1) :
    shannonEntropy p s ≤ Real.log s.card := by
  have hcard_pos : (0 : ℝ) < s.card := Nat.cast_pos.2 hs.card_pos
  have hterm : ∀ x ∈ s, Real.negMulLog (p x) - p x * Real.log s.card ≤ (1 / (s.card : ℝ)) - p x := by
    intro x hx
    by_cases hpx : p x = 0
    · simp only [hpx, Real.negMulLog_zero, zero_mul, sub_zero]
      positivity
    · have hpx_pos : 0 < p x := lt_of_le_of_ne (hp0 x hx) (Ne.symm hpx)
      have hratio_pos : 0 < (1 / (s.card : ℝ)) / p x := by positivity
      have hlog := Real.log_le_sub_one_of_pos hratio_pos
      have hlog_eq : Real.log ((1 / (s.card : ℝ)) / p x) = -Real.log s.card - Real.log (p x) := by
        rw [Real.log_div (by positivity) (ne_of_gt hpx_pos), one_div, Real.log_inv]
      rw [hlog_eq] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog hpx_pos.le
      have hsimp : p x * ((1 / (s.card : ℝ)) / p x - 1) = (1 / (s.card : ℝ)) - p x := by
        field_simp
      rw [hsimp] at hmul
      unfold Real.negMulLog
      linarith
  have hsum_ineq :
      ∑ x ∈ s, (Real.negMulLog (p x) - p x * Real.log s.card) ≤
        ∑ x ∈ s, ((1 / (s.card : ℝ)) - p x) :=
    Finset.sum_le_sum hterm
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, one_mul,
    Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hsum] at hsum_ineq
  have hcancel : (s.card : ℝ) * (1 / (s.card : ℝ)) = 1 := by
    field_simp
  rw [hcancel] at hsum_ineq
  unfold shannonEntropy
  linarith

/-- **Section 5.4 (Strict Shannon entropy upper bound for non-uniform distributions):**
If `p` is a probability distribution on a nonempty finite set `s` and `p x₀ ≠ 1 / s.card` for
some `x₀ ∈ s`, then `H(p) < Real.log s.card`. -/
theorem shannonEntropy_lt_log_card_of_ne_uniform {α : Type*} {p : α → ℝ} {s : Finset α}
    (hs : s.Nonempty) (hp0 : ∀ x ∈ s, 0 ≤ p x) (hsum : ∑ x ∈ s, p x = 1)
    {x₀ : α} (hx₀ : x₀ ∈ s) (hne : p x₀ ≠ 1 / (s.card : ℝ)) :
    shannonEntropy p s < Real.log s.card := by
  have hcard_pos : (0 : ℝ) < s.card := Nat.cast_pos.2 hs.card_pos
  have hterm : ∀ x ∈ s, Real.negMulLog (p x) - p x * Real.log s.card ≤ (1 / (s.card : ℝ)) - p x := by
    intro x hx
    by_cases hpx : p x = 0
    · simp only [hpx, Real.negMulLog_zero, zero_mul, sub_zero]
      positivity
    · have hpx_pos : 0 < p x := lt_of_le_of_ne (hp0 x hx) (Ne.symm hpx)
      have hratio_pos : 0 < (1 / (s.card : ℝ)) / p x := by positivity
      have hlog := Real.log_le_sub_one_of_pos hratio_pos
      have hlog_eq : Real.log ((1 / (s.card : ℝ)) / p x) = -Real.log s.card - Real.log (p x) := by
        rw [Real.log_div (by positivity) (ne_of_gt hpx_pos), one_div, Real.log_inv]
      rw [hlog_eq] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog hpx_pos.le
      have hsimp : p x * ((1 / (s.card : ℝ)) / p x - 1) = (1 / (s.card : ℝ)) - p x := by
        field_simp
      rw [hsimp] at hmul
      unfold Real.negMulLog
      linarith
  have hstrict₀ : Real.negMulLog (p x₀) - p x₀ * Real.log s.card < (1 / (s.card : ℝ)) - p x₀ := by
    by_cases hpx : p x₀ = 0
    · simp only [hpx, Real.negMulLog_zero, zero_mul, sub_zero]
      positivity
    · have hpx_pos : 0 < p x₀ := lt_of_le_of_ne (hp0 x₀ hx₀) (Ne.symm hpx)
      have hratio_pos : 0 < (1 / (s.card : ℝ)) / p x₀ := by positivity
      have hratio_ne : (1 / (s.card : ℝ)) / p x₀ ≠ 1 := by
        intro heq
        apply hne
        have : 1 / (s.card : ℝ) = p x₀ := by
          have := (div_eq_one_iff_eq (ne_of_gt hpx_pos)).1 heq
          exact this
        exact this.symm
      have hlog := Real.log_lt_sub_one_of_pos hratio_pos hratio_ne
      have hlog_eq : Real.log ((1 / (s.card : ℝ)) / p x₀) = -Real.log s.card - Real.log (p x₀) := by
        rw [Real.log_div (by positivity) (ne_of_gt hpx_pos), one_div, Real.log_inv]
      rw [hlog_eq] at hlog
      have hmul := mul_lt_mul_of_pos_left hlog hpx_pos
      have hsimp : p x₀ * ((1 / (s.card : ℝ)) / p x₀ - 1) = (1 / (s.card : ℝ)) - p x₀ := by
        field_simp
      rw [hsimp] at hmul
      unfold Real.negMulLog
      linarith
  have hsum_strict :
      ∑ x ∈ s, (Real.negMulLog (p x) - p x * Real.log s.card) <
        ∑ x ∈ s, ((1 / (s.card : ℝ)) - p x) :=
    Finset.sum_lt_sum hterm ⟨x₀, hx₀, hstrict₀⟩
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, one_mul,
    Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hsum] at hsum_strict
  have hcancel : (s.card : ℝ) * (1 / (s.card : ℝ)) = 1 := by field_simp
  rw [hcancel] at hsum_strict
  unfold shannonEntropy
  linarith

/-- **Section 5 & Section 9.3 (Concavity of discrete Shannon entropy):**
For nonnegative `p, q` on `s` and `t ∈ [0, 1]`,
`t * H(p) + (1 - t) * H(q) ≤ H(t p + (1 - t) q)`. -/
theorem shannonEntropy_concave {α : Type*} {p q : α → ℝ} {s : Finset α} {t : ℝ}
    (hp0 : ∀ x ∈ s, 0 ≤ p x) (hq0 : ∀ x ∈ s, 0 ≤ q x) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    t * shannonEntropy p s + (1 - t) * shannonEntropy q s ≤
      shannonEntropy (fun x => t * p x + (1 - t) * q x) s := by
  unfold shannonEntropy
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x hx
  have hconv := Real.concaveOn_negMulLog.2 (Set.mem_Ici.2 (hp0 x hx)) (Set.mem_Ici.2 (hq0 x hx))
    ht0 (sub_nonneg.2 ht1) (by ring)
  simpa [smul_eq_mul] using hconv

/-- **Sections 5.3–5.4, Eqs. (21) and (23) (Dual relative-entropy cost upper bound):**
For any probability distribution `p` on a nonempty finite set `s`, any cost function `c : α → ℝ`,
and `θ > 0`, with partition sum `Z = ∑_{x ∈ s} exp (-c x / θ)`, we have
`θ * H(p) ≤ ∑_{x ∈ s} p x * c x + θ * log Z`. -/
theorem kl_cost_upper_bound {α : Type*} {p c : α → ℝ} {s : Finset α} {θ : ℝ}
    (hs : s.Nonempty) (hθ : 0 < θ) (hp0 : ∀ x ∈ s, 0 ≤ p x) (hsum : ∑ x ∈ s, p x = 1) :
    θ * shannonEntropy p s ≤
      (∑ x ∈ s, p x * c x) + θ * Real.log (∑ x ∈ s, Real.exp (-c x / θ)) := by
  set Z := ∑ x ∈ s, Real.exp (-c x / θ)
  have hZ_pos : 0 < Z := Finset.sum_pos (fun x _ => Real.exp_pos _) hs
  have hterm : ∀ x ∈ s,
      Real.negMulLog (p x) - p x * (c x / θ) - p x * Real.log Z ≤
        Real.exp (-c x / θ) / Z - p x := by
    intro x hx
    by_cases hpx : p x = 0
    · simp only [hpx, Real.negMulLog_zero, zero_mul, sub_zero]
      exact div_nonneg (Real.exp_pos _).le hZ_pos.le
    · have hpx_pos : 0 < p x := lt_of_le_of_ne (hp0 x hx) (Ne.symm hpx)
      have hq_pos : 0 < Real.exp (-c x / θ) / Z := div_pos (Real.exp_pos _) hZ_pos
      have hlog := Real.log_le_sub_one_of_pos (div_pos hq_pos hpx_pos)
      rw [Real.log_div (ne_of_gt hq_pos) (ne_of_gt hpx_pos),
        Real.log_div (ne_of_gt (Real.exp_pos _)) (ne_of_gt hZ_pos),
        Real.log_exp] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog hpx_pos.le
      have hsimp : p x * ((Real.exp (-c x / θ) / Z) / p x - 1) = Real.exp (-c x / θ) / Z - p x := by
        field_simp
      rw [hsimp] at hmul
      unfold Real.negMulLog
      have hneg : p x * (-c x / θ) = -(p x * (c x / θ)) := by ring
      linarith
  have hsum_ineq := Finset.sum_le_sum hterm
  have hZ_sum : ∑ x ∈ s, Real.exp (-c x / θ) / Z = 1 := by
    rw [← Finset.sum_div]
    exact div_self (ne_of_gt hZ_pos)
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, one_mul,
    Finset.sum_sub_distrib, hZ_sum, hsum, sub_self] at hsum_ineq
  have hscaled : θ * (shannonEntropy p s - ∑ x ∈ s, p x * (c x / θ) - Real.log Z) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hθ.le hsum_ineq
  have hmul_sum : θ * ∑ x ∈ s, p x * (c x / θ) = ∑ x ∈ s, p x * c x := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    have hθne : θ ≠ 0 := ne_of_gt hθ
    field_simp
  linarith

/-- **Lemma 5.3 (Canonical invariant slice flag bound, Section 5.2):**
Given `d ≥ 1`, positive thresholds `D_i > 0`, and weights `α i x ∈ [0, 1]` satisfying
`∑ i : Fin d, (D i)⁻¹ * ∑ x : Fin (n i), (α i x)^2 ≤ d`, the threshold subspaces
`U i = {x | 1 / d ≤ α i x}` satisfy:
1. `(U i).card ≤ d^3 * D i` for every leg `i`, and
2. every tuple `x` with `∑ i, α i (x i) ≥ 1` has at least one leg `i` with `1 / d ≤ α i (x i)`. -/
theorem canonical_slice_flag_bound {d : ℕ} (hd : 1 ≤ d) {n : Fin d → ℕ}
    {D : Fin d → ℝ} {α : (i : Fin d) → Fin (n i) → ℝ}
    (hD : ∀ i, 0 < D i)
    (hobj : ∑ i : Fin d, (D i)⁻¹ * ∑ x : Fin (n i), (α i x) ^ 2 ≤ (d : ℝ)) :
    (∀ i : Fin d,
      ((Finset.univ.filter (fun x : Fin (n i) => (1 : ℝ) / d ≤ α i x)).card : ℝ) ≤
        (d : ℝ) ^ 3 * D i) ∧
    (∀ x : (i : Fin d) → Fin (n i), 1 ≤ ∑ i : Fin d, α i (x i) →
      ∃ i : Fin d, (1 : ℝ) / d ≤ α i (x i)) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.2 (by omega)
  constructor
  · intro i
    set Ui := Finset.univ.filter (fun x : Fin (n i) => (1 : ℝ) / d ≤ α i x)
    have hterm_nonneg : ∀ j : Fin d, 0 ≤ (D j)⁻¹ * ∑ x : Fin (n j), (α j x) ^ 2 := fun j =>
      mul_nonneg (inv_nonneg.2 (hD j).le) (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
    have hsingle : (D i)⁻¹ * ∑ x : Fin (n i), (α i x) ^ 2 ≤ (d : ℝ) :=
      (Finset.single_le_sum (fun j _ => hterm_nonneg j) (Finset.mem_univ i)).trans hobj
    have hsub : ∑ x ∈ Ui, ((1 : ℝ) / d) ^ 2 ≤ ∑ x : Fin (n i), (α i x) ^ 2 := by
      calc
        ∑ x ∈ Ui, ((1 : ℝ) / d) ^ 2
            ≤ ∑ x ∈ Ui, (α i x) ^ 2 := by
              apply Finset.sum_le_sum
              intro x hx
              have hx' : (1 : ℝ) / d ≤ α i x := (Finset.mem_filter.1 hx).2
              nlinarith [div_nonneg zero_le_one hd_pos.le]
        _ ≤ ∑ x : Fin (n i), (α i x) ^ 2 := by
              apply Finset.sum_le_univ_sum_of_nonneg
              intro x
              exact sq_nonneg _
    rw [Finset.sum_const, nsmul_eq_mul] at hsub
    have hbound : (D i)⁻¹ * ((Ui.card : ℝ) * ((1 : ℝ) / d) ^ 2) ≤ (d : ℝ) :=
      (mul_le_mul_of_nonneg_left hsub (inv_nonneg.2 (hD i).le)).trans hsingle
    have hmult := mul_le_mul_of_nonneg_left hbound (mul_nonneg (hD i).le (sq_nonneg (d : ℝ)))
    have hDne : D i ≠ 0 := ne_of_gt (hD i)
    have hdne : (d : ℝ) ≠ 0 := ne_of_gt hd_pos
    have hlhs : (D i * (d : ℝ) ^ 2) * ((D i)⁻¹ * ((Ui.card : ℝ) * ((1 : ℝ) / d) ^ 2)) =
        (Ui.card : ℝ) := by
      field_simp
    have hrhs : (D i * (d : ℝ) ^ 2) * (d : ℝ) = (d : ℝ) ^ 3 * D i := by ring
    linarith
  · intro x hsum
    by_contra hnone
    push Not at hnone
    have hlt : ∑ i : Fin d, α i (x i) < ∑ _i : Fin d, ((1 : ℝ) / d) := by
      have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
      exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => hnone i)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one_div_cancel (ne_of_gt hd_pos)] at hlt
    linarith

/-- **Sections 5.3 and 6.4 (Exact binary-mixing entropy maximum for direct sums):**
For any `L₁, L₂ : ℝ` and `u ∈ [0, 1]`,
`H(u, 1 - u) + u L₁ + (1 - u) L₂ ≤ log (exp L₁ + exp L₂)`,
with equality attained at `u = exp L₁ / (exp L₁ + exp L₂)`. -/
theorem direct_sum_entropy_max (L₁ L₂ : ℝ) :
    (∀ u : ℝ, 0 ≤ u → u ≤ 1 →
      Real.negMulLog u + Real.negMulLog (1 - u) + u * L₁ + (1 - u) * L₂ ≤
        Real.log (Real.exp L₁ + Real.exp L₂)) ∧
    (let u := Real.exp L₁ / (Real.exp L₁ + Real.exp L₂)
     0 ≤ u ∧ u ≤ 1 ∧
     Real.negMulLog u + Real.negMulLog (1 - u) + u * L₁ + (1 - u) * L₂ =
       Real.log (Real.exp L₁ + Real.exp L₂)) := by
  set E₁ := Real.exp L₁
  set E₂ := Real.exp L₂
  have hE₁ : 0 < E₁ := Real.exp_pos L₁
  have hE₂ : 0 < E₂ := Real.exp_pos L₂
  have hS : 0 < E₁ + E₂ := add_pos hE₁ hE₂
  constructor
  · intro u hu0 hu1
    let p : Bool → ℝ := fun b => if b then u else 1 - u
    let c : Bool → ℝ := fun b => if b then -L₁ else -L₂
    have hp0 : ∀ b ∈ (Finset.univ : Finset Bool), 0 ≤ p b := by
      intro b _
      cases b <;> dsimp [p] <;> linarith
    have hsum : ∑ b : Bool, p b = 1 := by
      simp [p]
    have hkl := kl_cost_upper_bound (s := (Finset.univ : Finset Bool)) Finset.univ_nonempty
      zero_lt_one hp0 hsum (c := c)
    simp only [shannonEntropy, Fintype.sum_bool, p, c, one_mul, neg_neg, div_one,
      ite_true, Bool.false_eq_true, ite_false] at hkl
    linarith
  · dsimp only
    set u := E₁ / (E₁ + E₂)
    have hu0 : 0 ≤ u := div_nonneg hE₁.le hS.le
    have hu1 : u ≤ 1 := (div_le_one hS).2 (by linarith)
    have h1u : 1 - u = E₂ / (E₁ + E₂) := by
      dsimp [u]
      field_simp
      ring
    refine ⟨hu0, hu1, ?_⟩
    unfold Real.negMulLog
    rw [h1u]
    have hlog1 : Real.log u = L₁ - Real.log (E₁ + E₂) := by
      dsimp [u]
      rw [Real.log_div (ne_of_gt hE₁) (ne_of_gt hS), Real.log_exp]
    have hlog2 : Real.log (E₂ / (E₁ + E₂)) = L₂ - Real.log (E₁ + E₂) := by
      rw [Real.log_div (ne_of_gt hE₂) (ne_of_gt hS), Real.log_exp]
    rw [hlog1, hlog2]
    have hsum_u : u + E₂ / (E₁ + E₂) = 1 := by linarith
    calc
      -u * (L₁ - Real.log (E₁ + E₂)) + -(E₂ / (E₁ + E₂)) * (L₂ - Real.log (E₁ + E₂)) +
          u * L₁ + E₂ / (E₁ + E₂) * L₂
          = (u + E₂ / (E₁ + E₂)) * Real.log (E₁ + E₂) := by ring
      _ = Real.log (E₁ + E₂) := by rw [hsum_u, one_mul]

/-! ### Section 5.4: Full Machine-Checked Imperfect-Field Separation (Theorem D(iii)) -/

/-- Support of the purely inseparable trilinear form `T(x, y, z) = ℓ(xyz)` over `E = K[α]`
(`α^p = b ∈ K \ K^p`) after extending scalars to `E`:
`S_p = {(i, j, k) ∈ (Fin p)^3 : i + j + k = p - 1}`. -/
def insepSupport (p : ℕ) : Finset (Fin p × Fin p × Fin p) :=
  Finset.univ.filter (fun t => t.1.1 + t.2.1.1 + t.2.2.1 = p - 1)

/-- First marginal of a distribution `μ` on `(Fin p)^3`. -/
def marg1 {p : ℕ} (μ : Fin p × Fin p × Fin p → ℝ) (i : Fin p) : ℝ :=
  ∑ j : Fin p, ∑ k : Fin p, μ (i, j, k)

/-- Second marginal of a distribution `μ` on `(Fin p)^3`. -/
def marg2 {p : ℕ} (μ : Fin p × Fin p × Fin p → ℝ) (j : Fin p) : ℝ :=
  ∑ i : Fin p, ∑ k : Fin p, μ (i, j, k)

/-- Third marginal of a distribution `μ` on `(Fin p)^3`. -/
def marg3 {p : ℕ} (μ : Fin p × Fin p × Fin p → ℝ) (k : Fin p) : ℝ :=
  ∑ i : Fin p, ∑ j : Fin p, μ (i, j, k)

/-- **Theorem D(iii), Section 5.4 (Expected index sum and impossibility of uniform marginals):**
For `p ≥ 2` and any probability distribution `μ` supported on `insepSupport p`,
1. the three marginals `p₁, p₂, p₃` are probability distributions on `Fin p`;
2. `∑ i, p₁ i * i + ∑ j, p₂ j * j + ∑ k, p₃ k * k = p - 1`; and
3. not all three marginals can be uniform (`1 / p`) simultaneously (since `3 (p - 1) / 2 ≠ p - 1`). -/
theorem imperfect_field_expected_sum {p : ℕ} (hp : 2 ≤ p)
    (μ : Fin p × Fin p × Fin p → ℝ)
    (hsupp : ∀ t, t ∉ insepSupport p → μ t = 0)
    (hsum : ∑ t ∈ insepSupport p, μ t = 1) :
    (∑ i : Fin p, marg1 μ i = 1) ∧
    (∑ j : Fin p, marg2 μ j = 1) ∧
    (∑ k : Fin p, marg3 μ k = 1) ∧
    ((∑ i : Fin p, marg1 μ i * (i.1 : ℝ)) +
     (∑ j : Fin p, marg2 μ j * (j.1 : ℝ)) +
     (∑ k : Fin p, marg3 μ k * (k.1 : ℝ)) = ((p - 1 : ℕ) : ℝ)) ∧
    ¬ ((∀ i : Fin p, marg1 μ i = 1 / (p : ℝ)) ∧
       (∀ j : Fin p, marg2 μ j = 1 / (p : ℝ)) ∧
       (∀ k : Fin p, marg3 μ k = 1 / (p : ℝ))) := by
  have hsum_univ : ∑ t : Fin p × Fin p × Fin p, μ t = 1 := by
    rw [← hsum]
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro t _ ht
    exact hsupp t ht
  have hm1 : ∑ i : Fin p, marg1 μ i = 1 := by
    rw [← hsum_univ]
    simp only [marg1, Fintype.sum_prod_type]
  have hm2 : ∑ j : Fin p, marg2 μ j = 1 := by
    rw [← hsum_univ]
    simp only [marg2, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
  have hm3 : ∑ k : Fin p, marg3 μ k = 1 := by
    rw [← hsum_univ]
    simp only [marg3, Fintype.sum_prod_type]
    calc
      ∑ k : Fin p, ∑ i : Fin p, ∑ j : Fin p, μ (i, j, k)
          = ∑ i : Fin p, ∑ k : Fin p, ∑ j : Fin p, μ (i, j, k) := Finset.sum_comm
      _ = ∑ i : Fin p, ∑ j : Fin p, ∑ k : Fin p, μ (i, j, k) := by
          apply Finset.sum_congr rfl
          intro i _
          exact Finset.sum_comm
  have hexp :
      (∑ i : Fin p, marg1 μ i * (i.1 : ℝ)) +
      (∑ j : Fin p, marg2 μ j * (j.1 : ℝ)) +
      (∑ k : Fin p, marg3 μ k * (k.1 : ℝ)) = ((p - 1 : ℕ) : ℝ) := by
    have h1 : ∑ i : Fin p, marg1 μ i * (i.1 : ℝ) =
        ∑ t : Fin p × Fin p × Fin p, μ t * (t.1.1 : ℝ) := by
      simp only [marg1, Finset.sum_mul, Fintype.sum_prod_type]
    have h2 : ∑ j : Fin p, marg2 μ j * (j.1 : ℝ) =
        ∑ t : Fin p × Fin p × Fin p, μ t * (t.2.1.1 : ℝ) := by
      simp only [marg2, Finset.sum_mul, Fintype.sum_prod_type]
      rw [Finset.sum_comm]
    have h3 : ∑ k : Fin p, marg3 μ k * (k.1 : ℝ) =
        ∑ t : Fin p × Fin p × Fin p, μ t * (t.2.2.1 : ℝ) := by
      simp only [marg3, Finset.sum_mul, Fintype.sum_prod_type]
      calc
        ∑ k : Fin p, ∑ i : Fin p, ∑ j : Fin p, μ (i, j, k) * (k.1 : ℝ)
            = ∑ i : Fin p, ∑ k : Fin p, ∑ j : Fin p, μ (i, j, k) * (k.1 : ℝ) := Finset.sum_comm
        _ = ∑ i : Fin p, ∑ j : Fin p, ∑ k : Fin p, μ (i, j, k) * (k.1 : ℝ) := by
            apply Finset.sum_congr rfl
            intro i _
            exact Finset.sum_comm
    rw [h1, h2, h3, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    have hcol : ∑ t : Fin p × Fin p × Fin p,
        (μ t * (t.1.1 : ℝ) + μ t * (t.2.1.1 : ℝ) + μ t * (t.2.2.1 : ℝ)) =
        ∑ t ∈ insepSupport p, μ t * ((p - 1 : ℕ) : ℝ) := by
      symm
      rw [← Finset.sum_subset (Finset.subset_univ _) (fun t _ ht => by simp [hsupp t ht])]
      apply Finset.sum_congr rfl
      intro t _
      by_cases ht : t ∈ insepSupport p
      · have hEq : t.1.1 + t.2.1.1 + t.2.2.1 = p - 1 := (Finset.mem_filter.1 ht).2
        have hcast : (t.1.1 : ℝ) + (t.2.1.1 : ℝ) + (t.2.2.1 : ℝ) = ((p - 1 : ℕ) : ℝ) := by
          exact_mod_cast hEq
        rw [← hcast]
        ring
      · simp [hsupp t ht]
    rw [hcol, ← Finset.sum_mul, hsum, one_mul]
  refine ⟨hm1, hm2, hm3, hexp, ?_⟩
  rintro ⟨hu1, hu2, hu3⟩
  have hunif_sum : ∑ i : Fin p, (1 / (p : ℝ)) * (i.1 : ℝ) = ((p - 1 : ℕ) : ℝ) / 2 := by
    rw [← Finset.mul_sum]
    have hnat : 2 * ∑ i : Fin p, i.1 = p * (p - 1) := by
      rw [Fin.sum_univ_eq_sum_range (fun k => k) p]
      have := Finset.sum_range_id_mul_two p
      linarith
    have hreal : (2 : ℝ) * ∑ i : Fin p, (i.1 : ℝ) = (p : ℝ) * ((p - 1 : ℕ) : ℝ) := by
      exact_mod_cast hnat
    have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    field_simp
    linarith
  have h1' : ∑ i : Fin p, marg1 μ i * (i.1 : ℝ) = ((p - 1 : ℕ) : ℝ) / 2 := by
    simp_rw [hu1]; exact hunif_sum
  have h2' : ∑ j : Fin p, marg2 μ j * (j.1 : ℝ) = ((p - 1 : ℕ) : ℝ) / 2 := by
    simp_rw [hu2]; exact hunif_sum
  have h3' : ∑ k : Fin p, marg3 μ k * (k.1 : ℝ) = ((p - 1 : ℕ) : ℝ) / 2 := by
    simp_rw [hu3]; exact hunif_sum
  rw [h1', h2', h3'] at hexp
  have hp1_pos : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
  linarith

/-- **Theorem D(iii), Section 5.4 (Strict imperfect-field entropy gap for strictly positive weights):**
For every `p ≥ 2`, every strictly positive probability weight vector `(θ₁, θ₂, θ₃)` (`θ_i > 0`,
`θ₁ + θ₂ + θ₃ = 1`), and every probability distribution `μ` supported on
`insepSupport p = {(i, j, k) ∈ (Fin p)^3 : i + j + k = p - 1}`, the weighted marginal entropy is
strictly less than `Real.log p`, and `min H(p₁) (min H(p₂) H(p₃)) < Real.log p`. -/
theorem imperfect_field_strict_gap {p : ℕ} (hp : 2 ≤ p)
    {θ₁ θ₂ θ₃ : ℝ} (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) (hθ₃ : 0 < θ₃) (hθsum : θ₁ + θ₂ + θ₃ = 1)
    (μ : Fin p × Fin p × Fin p → ℝ)
    (hμ0 : ∀ t, 0 ≤ μ t)
    (hsupp : ∀ t, t ∉ insepSupport p → μ t = 0)
    (hsum : ∑ t ∈ insepSupport p, μ t = 1) :
    θ₁ * shannonEntropy (marg1 μ) Finset.univ +
    θ₂ * shannonEntropy (marg2 μ) Finset.univ +
    θ₃ * shannonEntropy (marg3 μ) Finset.univ < Real.log p ∧
    min (shannonEntropy (marg1 μ) Finset.univ)
      (min (shannonEntropy (marg2 μ) Finset.univ) (shannonEntropy (marg3 μ) Finset.univ)) <
      Real.log p := by
  have : Nonempty (Fin p) := ⟨⟨0, by omega⟩⟩
  have hcard : (Finset.univ : Finset (Fin p)).card = p := by simp
  have hprops := imperfect_field_expected_sum hp μ hsupp hsum
  rcases hprops with ⟨hm1, hm2, hm3, _, hnot_unif⟩
  have hm1_nn : ∀ i ∈ (Finset.univ : Finset (Fin p)), 0 ≤ marg1 μ i := fun i _ =>
    Finset.sum_nonneg (fun j _ => Finset.sum_nonneg (fun k _ => hμ0 (i, j, k)))
  have hm2_nn : ∀ j ∈ (Finset.univ : Finset (Fin p)), 0 ≤ marg2 μ j := fun j _ =>
    Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun k _ => hμ0 (i, j, k)))
  have hm3_nn : ∀ k ∈ (Finset.univ : Finset (Fin p)), 0 ≤ marg3 μ k := fun k _ =>
    Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => hμ0 (i, j, k)))
  have hle1 : shannonEntropy (marg1 μ) Finset.univ ≤ Real.log p := by
    simpa [hcard] using shannonEntropy_le_log_card Finset.univ_nonempty hm1_nn hm1
  have hle2 : shannonEntropy (marg2 μ) Finset.univ ≤ Real.log p := by
    simpa [hcard] using shannonEntropy_le_log_card Finset.univ_nonempty hm2_nn hm2
  have hle3 : shannonEntropy (marg3 μ) Finset.univ ≤ Real.log p := by
    simpa [hcard] using shannonEntropy_le_log_card Finset.univ_nonempty hm3_nn hm3
  have hone_strict :
      shannonEntropy (marg1 μ) Finset.univ < Real.log p ∨
      shannonEntropy (marg2 μ) Finset.univ < Real.log p ∨
      shannonEntropy (marg3 μ) Finset.univ < Real.log p := by
    by_contra h
    push Not at h
    apply hnot_unif
    refine ⟨?_, ?_, ?_⟩
    · intro i
      by_contra hne
      have hlt := shannonEntropy_lt_log_card_of_ne_uniform Finset.univ_nonempty hm1_nn hm1
        (Finset.mem_univ i) (by simpa [hcard] using hne)
      rw [hcard] at hlt
      linarith [h.1]
    · intro j
      by_contra hne
      have hlt := shannonEntropy_lt_log_card_of_ne_uniform Finset.univ_nonempty hm2_nn hm2
        (Finset.mem_univ j) (by simpa [hcard] using hne)
      rw [hcard] at hlt
      linarith [h.2.1]
    · intro k
      by_contra hne
      have hlt := shannonEntropy_lt_log_card_of_ne_uniform Finset.univ_nonempty hm3_nn hm3
        (Finset.mem_univ k) (by simpa [hcard] using hne)
      rw [hcard] at hlt
      linarith [h.2.2]
  constructor
  · have htarget : θ₁ * Real.log p + θ₂ * Real.log p + θ₃ * Real.log p = Real.log p := by
      calc
        θ₁ * Real.log p + θ₂ * Real.log p + θ₃ * Real.log p
            = (θ₁ + θ₂ + θ₃) * Real.log p := by ring
        _ = Real.log p := by rw [hθsum, one_mul]
    rw [← htarget]
    rcases hone_strict with h1 | h2 | h3
    · have ha := mul_lt_mul_of_pos_left h1 hθ₁
      have hb := mul_le_mul_of_nonneg_left hle2 hθ₂.le
      have hc := mul_le_mul_of_nonneg_left hle3 hθ₃.le
      linarith
    · have ha := mul_le_mul_of_nonneg_left hle1 hθ₁.le
      have hb := mul_lt_mul_of_pos_left h2 hθ₂
      have hc := mul_le_mul_of_nonneg_left hle3 hθ₃.le
      linarith
    · have ha := mul_le_mul_of_nonneg_left hle1 hθ₁.le
      have hb := mul_le_mul_of_nonneg_left hle2 hθ₂.le
      have hc := mul_lt_mul_of_pos_left h3 hθ₃
      linarith
  · rcases hone_strict with h1 | h2 | h3
    · exact lt_of_le_of_lt (min_le_left _ _) h1
    · exact lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) h2
    · exact lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _)) h3

/-- **Theorem D(iii), Section 5.4 (Boundary weights `(1/2, 1/2, 0)` attain `log p`):**
Proves that strict positivity `θ_i > 0` in Theorem D(iii) is essential: for every `p ≥ 2`, the
uniform distribution `μ` on `{(i, p - 1 - i, 0) : i ∈ Fin p} ⊆ insepSupport p` attains
`(1 / 2) * H(p₁) + (1 / 2) * H(p₂) + 0 * H(p₃) = Real.log p`. -/
theorem imperfect_field_boundary_attains_log_p {p : ℕ} (hp : 2 ≤ p) :
    ∃ μ : Fin p × Fin p × Fin p → ℝ,
      (∀ t, 0 ≤ μ t) ∧
      (∀ t, t ∉ insepSupport p → μ t = 0) ∧
      (∑ t ∈ insepSupport p, μ t = 1) ∧
      (1 / 2 : ℝ) * shannonEntropy (marg1 μ) Finset.univ +
      (1 / 2 : ℝ) * shannonEntropy (marg2 μ) Finset.univ +
      (0 : ℝ) * shannonEntropy (marg3 μ) Finset.univ = Real.log p := by
  let μ : Fin p × Fin p × Fin p → ℝ :=
    fun t => if t.1.1 + t.2.1.1 = p - 1 ∧ t.2.2.1 = 0 then 1 / (p : ℝ) else 0
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.2 (by omega)
  have hμ0 : ∀ t, 0 ≤ μ t := by
    intro t
    dsimp [μ]
    split_ifs <;> positivity
  have hsupp : ∀ t, t ∉ insepSupport p → μ t = 0 := by
    intro t ht
    dsimp [μ]
    refine ite_eq_right_iff.2 (fun h => ?_)
    exfalso
    apply ht
    simp only [insepSupport, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  have hm1_val : ∀ i : Fin p, marg1 μ i = 1 / (p : ℝ) := by
    intro i
    unfold marg1
    let j₀ : Fin p := ⟨p - 1 - i.1, by omega⟩
    let k₀ : Fin p := ⟨0, by omega⟩
    rw [Finset.sum_eq_single j₀]
    · rw [Finset.sum_eq_single k₀]
      · dsimp [μ, j₀, k₀]
        exact ite_eq_left_iff.2 (fun h => absurd ⟨by omega, rfl⟩ h)
      · intro k _ hk
        dsimp [μ]
        exact ite_eq_right_iff.2 (fun h => absurd (Fin.ext h.2) hk)
      · intro hk; exact absurd (Finset.mem_univ k₀) hk
    · intro j _ hj
      apply Finset.sum_eq_zero
      intro k _
      dsimp [μ]
      exact ite_eq_right_iff.2 (fun h => absurd (Fin.ext (by dsimp [j₀]; omega)) hj)
    · intro hj; exact absurd (Finset.mem_univ j₀) hj
  have hm2_val : ∀ j : Fin p, marg2 μ j = 1 / (p : ℝ) := by
    intro j
    unfold marg2
    let i₀ : Fin p := ⟨p - 1 - j.1, by omega⟩
    let k₀ : Fin p := ⟨0, by omega⟩
    rw [Finset.sum_eq_single i₀]
    · rw [Finset.sum_eq_single k₀]
      · dsimp [μ, i₀, k₀]
        exact ite_eq_left_iff.2 (fun h => absurd ⟨by omega, rfl⟩ h)
      · intro k _ hk
        dsimp [μ]
        exact ite_eq_right_iff.2 (fun h => absurd (Fin.ext h.2) hk)
      · intro hk; exact absurd (Finset.mem_univ k₀) hk
    · intro i _ hi
      apply Finset.sum_eq_zero
      intro k _
      dsimp [μ]
      exact ite_eq_right_iff.2 (fun h => absurd (Fin.ext (by dsimp [i₀]; omega)) hi)
    · intro hi; exact absurd (Finset.mem_univ i₀) hi
  have hsum : ∑ t ∈ insepSupport p, μ t = 1 := by
    rw [Finset.sum_subset (Finset.subset_univ _) (fun t _ ht => hsupp t ht)]
    have : ∑ t : Fin p × Fin p × Fin p, μ t = ∑ i : Fin p, marg1 μ i := by
      simp only [marg1, Fintype.sum_prod_type]
    rw [this]
    simp_rw [hm1_val]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one_div_cancel (ne_of_gt hp_pos)]
  have hent_unif : ∀ q : Fin p → ℝ, (∀ i, q i = 1 / (p : ℝ)) →
      shannonEntropy q Finset.univ = Real.log p := by
    intro q hq
    unfold shannonEntropy
    simp_rw [hq]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    unfold Real.negMulLog
    rw [one_div, Real.log_inv]
    have hp_ne : (p : ℝ) ≠ 0 := ne_of_gt hp_pos
    field_simp
  refine ⟨μ, hμ0, hsupp, hsum, ?_⟩
  rw [hent_unif _ hm1_val, hent_unif _ hm2_val]
  ring

/-! ### Section 6: Flagged Tensor Products and Laminar Tree Functionals (Theorem E) -/

/-- **Lemma 6.1, Eqs. (24) and (25) (Summation-by-parts identities for suffix exterior weights):**
For any `n ≥ 1` and real sequences `p, γ : ℕ → ℝ`:
1. `∑_{j=0}^{n-1} p j * γ j + ∑_{j=0}^{n-2} (p j - p (j + 1)) * ∑_{k=j+1}^{n-1} γ k = p 0 * ∑_{j=0}^{n-1} γ j`;
2. `n * p 0 - ∑_{j=0}^{n-2} (n - 1 - j) * (p j - p (j + 1)) = ∑_{j=0}^{n-1} p j`. -/
theorem flag_semistability_weight_identity {n : ℕ} (hn : 1 ≤ n) (p γ : ℕ → ℝ) :
    ((∑ j ∈ Finset.range n, p j * γ j) +
      ∑ j ∈ Finset.range (n - 1), (p j - p (j + 1)) * (∑ k ∈ Finset.Ico (j + 1) n, γ k) =
      p 0 * ∑ j ∈ Finset.range n, γ j) ∧
    ((n : ℝ) * p 0 -
      ∑ j ∈ Finset.range (n - 1), ((n - 1 - j : ℕ) : ℝ) * (p j - p (j + 1)) =
      ∑ j ∈ Finset.range n, p j) := by
  have hmain : ∀ f : ℕ → ℝ,
      (∑ j ∈ Finset.range n, p j * f j) +
        ∑ j ∈ Finset.range (n - 1), (p j - p (j + 1)) * (∑ k ∈ Finset.Ico (j + 1) n, f k) =
      p 0 * ∑ j ∈ Finset.range n, f j := by
    intro f
    have hswap :
        ∑ j ∈ Finset.range (n - 1), (p j - p (j + 1)) * (∑ k ∈ Finset.Ico (j + 1) n, f k) =
        ∑ k ∈ Finset.range n, (∑ j ∈ Finset.range k, (p j - p (j + 1))) * f k := by
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm']
      intro j k
      simp only [Finset.mem_range, Finset.mem_Ico]
      omega
    have htele : ∀ k : ℕ, ∑ j ∈ Finset.range k, (p j - p (j + 1)) = p 0 - p k := by
      intro k
      induction k with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, ih]
        ring
    rw [hswap, ← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [htele k]
    ring
  refine ⟨hmain γ, ?_⟩
  have h1 := hmain (fun _ => (1 : ℝ))
  simp only [mul_one, Finset.sum_const, Finset.card_range, Nat.card_Ico, nsmul_eq_mul] at h1
  have hsub : ∀ j ∈ Finset.range (n - 1), ((n - (j + 1) : ℕ) : ℝ) = ((n - 1 - j : ℕ) : ℝ) := by
    intro j _
    congr 1
    omega
  have hsum_eq :
      ∑ j ∈ Finset.range (n - 1), (p j - p (j + 1)) * ((n - (j + 1) : ℕ) : ℝ) =
      ∑ j ∈ Finset.range (n - 1), ((n - 1 - j : ℕ) : ℝ) * (p j - p (j + 1)) := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [hsub j hj, mul_comm]
  rw [hsum_eq] at h1
  linarith

/-- **Lemma 6.4 (Dual pivot-mass union bound at a vertex, Section 6.2):**
If `∑_{i ∈ s} (1 - m i) ≥ 1`, then `∑_{i ∈ s} m i ≤ s.card - 1`. -/
theorem dual_pivot_union_bound {ι : Type*} {s : Finset ι} {m : ι → ℝ}
    (hunion : 1 ≤ ∑ i ∈ s, (1 - m i)) :
    ∑ i ∈ s, m i ≤ (s.card : ℝ) - 1 := by
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one] at hunion
  linarith

/-- **Lemma 6.5, Eqs. (29)–(30) (Tree potential edge-vertex consistency, Section 6.3):**
On a tree with `|V| = |E| + 1`, if `λ_u e + λ_v e = L + ℓ e` on every edge `e ∈ E`,
and summing all incident vertex potentials over all `v ∈ V` equals `∑_{e ∈ E} (λ_u e + λ_v e)`
and is bounded above by `|V| * L`, then `∑_{e ∈ E} ℓ e ≤ L`. -/
theorem tree_potential_sum_consistency {E : Type*} {sE : Finset E}
    {lamU lamV ℓ : E → ℝ} {L : ℝ} {nV : ℕ}
    (htree : nV = sE.card + 1)
    (hedge : ∀ e ∈ sE, lamU e + lamV e = L + ℓ e)
    (hvert : ∑ e ∈ sE, (lamU e + lamV e) ≤ (nV : ℝ) * L) :
    ∑ e ∈ sE, ℓ e ≤ L := by
  have hsum : ∑ e ∈ sE, (lamU e + lamV e) = (sE.card : ℝ) * L + ∑ e ∈ sE, ℓ e := by
    calc
      ∑ e ∈ sE, (lamU e + lamV e) = ∑ e ∈ sE, (L + ℓ e) := Finset.sum_congr rfl hedge
      _ = ∑ _e ∈ sE, L + ∑ e ∈ sE, ℓ e := Finset.sum_add_distrib
      _ = (sE.card : ℝ) * L + ∑ e ∈ sE, ℓ e := by rw [Finset.sum_const, nsmul_eq_mul]
  have hcast : (nV : ℝ) = (sE.card : ℝ) + 1 := by exact_mod_cast htree
  rw [hsum, hcast] at hvert
  linarith

/-- **Lemma 6.7 (Adjacent-inversion probability comparison and weak monotonicity of pivot mass):**
For an edge `e = uv` with `w > 0` and additive potentials satisfying `Λu z + Λv z = NL + ℓ z`
and `P z = exp (-ℓ z / w)`:
1. Every adjacent inversion `(x, y)` converting priority for `Λu` to priority for `Λv`
   (namely `Λv x ≤ Λv y` and `Λu x ≤ Λu y`) satisfies `P y ≤ P x`;
2. Whenever exchanging two adjacent positions `(x, y)` can only replace pivot `y` by pivot `x`
   (i.e. pivot indicators satisfy `b'_x + b'_y = b_x + b_y` and `b_x ≤ b'_x`), swapping to put
   the weakly larger probability `P x ≥ P y` first weakly increases total pivot mass:
   `b_x * P x + b_y * P y ≤ b'_x * P x + b'_y * P y`. -/
theorem dual_order_adjacent_swap_weak {α : Type*} {Λu Λv ℓ : α → ℝ} {NL w : ℝ} (hw : 0 < w)
    (hsum : ∀ z, Λu z + Λv z = NL + ℓ z)
    {x y : α} (hv : Λv x ≤ Λv y) (hu : Λu x ≤ Λu y) :
    Real.exp (-ℓ y / w) ≤ Real.exp (-ℓ x / w) ∧
    (∀ bx by_ bx' by' : ℝ, bx' + by' = bx + by_ → bx ≤ bx' →
      bx * Real.exp (-ℓ x / w) + by_ * Real.exp (-ℓ y / w) ≤
        bx' * Real.exp (-ℓ x / w) + by' * Real.exp (-ℓ y / w)) := by
  have hℓ : ℓ x ≤ ℓ y := by
    have hx := hsum x
    have hy := hsum y
    linarith
  have hP : Real.exp (-ℓ y / w) ≤ Real.exp (-ℓ x / w) := by
    apply Real.exp_le_exp.2
    exact div_le_div_of_nonneg_right (by linarith) hw.le
  refine ⟨hP, ?_⟩
  intro bx by_ bx' by' htot hle
  have hdiff : by' - by_ = -(bx' - bx) := by linarith
  have hident :
      (bx' * Real.exp (-ℓ x / w) + by' * Real.exp (-ℓ y / w)) -
      (bx * Real.exp (-ℓ x / w) + by_ * Real.exp (-ℓ y / w)) =
      (bx' - bx) * (Real.exp (-ℓ x / w) - Real.exp (-ℓ y / w)) := by
    rw [show by' = bx + by_ - bx' by linarith]
    ring
  have hnonneg : 0 ≤ (bx' - bx) * (Real.exp (-ℓ x / w) - Real.exp (-ℓ y / w)) :=
    mul_nonneg (by linarith) (by linarith)
  linarith

/-- **Proposition 6.8 (Global subspace-cut mass difference bound, Section 6.3):**
From `∑_{e ∈ sE} (M_v e + M_uX e) ≤ |sE| - 1` and `∑_{e ∈ sE} (M_v e + M_uY e) ≥ |sE|`,
deduce `1 ≤ ∑_{e ∈ sE} (M_uY e - M_uX e)`. -/
theorem tree_certificate_cut_sum {E : Type*} {sE : Finset E}
    {Mv MuX MuY : E → ℝ}
    (hvert : ∑ e ∈ sE, (Mv e + MuX e) ≤ (sE.card : ℝ) - 1)
    (hedge : (sE.card : ℝ) ≤ ∑ e ∈ sE, (Mv e + MuY e)) :
    1 ≤ ∑ e ∈ sE, (MuY e - MuX e) := by
  have hsub : ∑ e ∈ sE, (MuY e - MuX e) =
      (∑ e ∈ sE, (Mv e + MuY e)) - (∑ e ∈ sE, (Mv e + MuX e)) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro e _
    ring
  linarith

/-- **Theorems D(i), E(ii), and F(iii) / Corollary 9.4 (Spectral-point polarization,
superadditivity, and supermultiplicativity):**
1. If a functional `F` is additive on direct sums and satisfies `F((X ⊕ Y)^2) = F(X ⊕ Y)^2`,
   `F(X^2) = F(X)^2`, `F(Y^2) = F(Y)^2`, and `F((X ⊕ Y)^2) = F(X^2) + 2 F(X ⊗ Y) + F(Y^2)`,
   then `F(X ⊗ Y) = F(X) * F(Y)`.
2. For any nonempty family `{F_α}` of nonnegative functionals that are additive under `⊕` and
   multiplicative under `⊗`, their pointwise infimum `α(T) = ⨅ i, F i T` is superadditive
   (`α(X) + α(Y) ≤ α(X ⊕ Y)`) and supermultiplicative (`α(X) * α(Y) ≤ α(X ⊗ Y)`). -/
theorem spectral_point_superadd_submul :
    (∀ FX FY FXY FX2 FY2 FXY2 : ℝ,
      FXY2 = (FX + FY) ^ 2 →
      FX2 = FX ^ 2 →
      FY2 = FY ^ 2 →
      FXY2 = FX2 + 2 * FXY + FY2 →
      FXY = FX * FY) ∧
    (∀ {ι : Type*} [Nonempty ι] (FX FY Fsum Fprod : ι → ℝ),
      (∀ i, 0 ≤ FX i) → (∀ i, 0 ≤ FY i) →
      (∀ i, Fsum i = FX i + FY i) →
      (∀ i, Fprod i = FX i * FY i) →
      (⨅ i, FX i) + (⨅ i, FY i) ≤ (⨅ i, Fsum i) ∧
      (⨅ i, FX i) * (⨅ i, FY i) ≤ (⨅ i, Fprod i)) := by
  constructor
  · intro FX FY FXY FX2 FY2 FXY2 h1 h2 h3 h4
    linarith
  · intro ι _ FX FY Fsum Fprod hFX hFY hadd hmul
    have hbddX : BddBelow (Set.range FX) := ⟨0, by rintro _ ⟨i, rfl⟩; exact hFX i⟩
    have hbddY : BddBelow (Set.range FY) := ⟨0, by rintro _ ⟨i, rfl⟩; exact hFY i⟩
    have hinfX_nn : 0 ≤ ⨅ i, FX i := Real.iInf_nonneg hFX
    have hinfY_nn : 0 ≤ ⨅ i, FY i := Real.iInf_nonneg hFY
    constructor
    · apply le_ciInf
      intro i
      rw [hadd i]
      exact add_le_add (ciInf_le hbddX i) (ciInf_le hbddY i)
    · apply le_ciInf
      intro i
      rw [hmul i]
      exact mul_le_mul (ciInf_le hbddX i) (ciInf_le hbddY i) hinfY_nn (hFX i)

/-- **Theorem E(ii), Section 6.4 (Integer-shift normalization for direct-sum tree certificates):**
Given target character difference `Δ : ℤ` and two finite forbidden sets `F₁, F₂ : Finset ℤ` on two
incident edges at a vertex of degree `≥ 2`, there exist integer shifts `c₁, c₂ : ℤ` with
`c₁ + c₂ = Δ` such that `c₁ ∉ F₁` and `c₂ ∉ F₂`. -/
theorem tree_direct_sum_shift (Δ : ℤ) (F₁ F₂ : Finset ℤ) :
    ∃ c₁ c₂ : ℤ, c₁ + c₂ = Δ ∧ c₁ ∉ F₁ ∧ c₂ ∉ F₂ := by
  let bad : Finset ℤ := F₁ ∪ F₂.image (fun y => Δ - y)
  have hinf : (Set.univ \ (bad : Set ℤ)).Nonempty := by
    have hfin : (bad : Set ℤ).Finite := Finset.finite_toSet bad
    exact (Set.infinite_univ.sdiff hfin).nonempty
  rcases hinf with ⟨c₁, _, hc₁_not⟩
  refine ⟨c₁, Δ - c₁, by ring, ?_, ?_⟩
  · intro h1
    apply hc₁_not
    exact Finset.mem_coe.2 (Finset.mem_union_left _ h1)
  · intro h2
    apply hc₁_not
    refine Finset.mem_coe.2 (Finset.mem_union_right _ ?_)
    refine Finset.mem_image.2 ⟨Δ - c₁, h2, by ring⟩

end KazhdanPolishchukPartitionRank
