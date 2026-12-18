import Mathlib
import KazhdanPolishchukPartitionRank.SupportAndTreePrices

/-!
# Ordered Invariant Covers, Tilting Depth, Recursive Exchange, and Asymptotic Partition Rank (`OrderedIdealsAndExchange`)

Machine-checked unconditional theorems supporting Part IV (Sections 7–9, Theorem F) of
*Kazhdan–Polishchuk Conjecture B, Linear Small Ideals, and Asymptotic Partition Rank in Every
Order and Characteristic*:

- **Section 7 (Ordered invariant ideal covers and supermodular translate averaging):**
  - `subspace_cap_supermodular` (Lemma 7.3): full vector-space supermodularity
    `finrank((X ⊔ Y) ⊓ W) + finrank((X ⊓ Y) ⊓ W) ≥ finrank(X ⊓ W) + finrank(Y ⊓ W)`
    over ANY field `K` and ANY finite-dimensional vector space `E`.
  - `ordered_ideals_thin_phi_supermodular`, `ordered_ideals_thin_maximizer_bound`,
    `ordered_ideals_thin_halving_steps` (**Lemma 7.3**): supermodularity of
    `Φ(X) = (1/|G|) ∑_{g ∈ G} finrank(X ⊓ g • U) - (1/2) finrank(X)`, maximizer dimension bound
    `finrank K ≤ 2 * finrank U`, quotient halving-average bound `(1/|G|) ∑_g dim(Z ∩ gŪ) ≤ dim Z / 2`,
    and `m ≤ Nat.log 2 d₀ + 1` halving termination.
- **Section 8 (Steinberg tilting depth bounds, local link contraction, and double-complex exchange):**
  - `steinberg_weight_degree_le`, `steinberg_reflection_ge`, `steinberg_depth_iteration`
    (Lemma 8.1): natural tensor degree monotonicity, Weyl reflection lower bound `λ_i ≥ q - 1`,
    padding degree `2 k = (q - 1) N₀ (N₀ - 1)`, and inductive preservation of tilting depth
    `λ_i ≥ p^(l+1) - 1 → μ_i ≥ p^l - 1`.
  - `link_join_differential_homotopy` (Lemma 8.5(1)): tensor-product differential homotopy
    `∂ h + h ∂ = 1 - ρ` from inner contraction and anticommutation with `(-1)^|U| ∂_ext`.
  - `double_complex_compat_sign` (**Theorem 8.6(i), Eq. (51)**): exact double-complex
    compatibility sign identity `∂ c^M - δ c^M = Π_M ∑_{S ∈ M} e^{M \ {S}}_{S, W}` with full
    pairwise `(S, A)` vs `(A, S)` alternating cancellation over ANY additive abelian group!
  - `homotopy_error_propagation` (**Theorem 8.6(i), Eqs. (52)–(53)**): from `∂ h + h ∂ = 1 - ρ`,
    `∂² = 0`, `δ² = 0`, `∂ δ = δ ∂`, and `u_j = c_j - δ b_j`, `b_{j+1} = h u_j`,
    `e_j = u_j - ∂ b_{j+1}`, prove `c_j = ∂ b_{j+1} + δ b_j + e_j` and
    `e_j = ρ u_j + h (∂ c_j - δ c_{j-1} + δ e_{j-1})` over ANY additive abelian group!
  - `dual_flag_telescoping` (**Theorem 8.6(i), Eqs. (55)–(56)**): exact alternating sign
    `(-1)^j * (-1)^(j - pos) = -(-1)^(pos - 1)` and telescoping identity `Φ_0 = ∑_{i=0}^K E_i`.
- **Section 9 (Asymptotic partition rank, propagation exponent, and exact algebraic certificates):**
  - `gr_pr_sandwich_roots` (**Lemma 9.1, Eq. (57)**): exact `N`th-root sandwich and identical
    asymptotic growth rate `GR(T^N)^(1/N) ~ BR(T^N)^(1/N) ~ PR(T^N)^(1/N)` from
    `GR ≤ BR ≤ PR ≤ C * GR`.
  - `ordered_budget_monotone_decay` (Section 9.2, Theorem F(i)): monotonicity `a_B ≤ a_A` implies
    `exp(n (a_B - a_A)) ≤ 1`.
  - `propagation_exponent_three_quarters` (**Section 9.2, Theorem F**): explicit quantitative
    verification of the `O(N^(3/4) √log(2 + N))` propagation exponent balance with
    `m = ⌊√N⌋` and `l = ⌊N^(1/4) / √log(2 + N)⌋`.
  - `kkt_algebraic_certificate`, `alg_cert_strict_threshold`, `alg_cert_entropy_optimality`
    (**Proposition 9.5, Eq. (59)**): complete machine-checked proof of the KKT polynomial
    certificate system (`P_x ≥ z`, `μ_x (P_x - z) = 0`, `b^D z > 1`), certifying both exact
    attainment `∑ μ_x log P_x = log z` and global concave optimality
    `∑_A (k_A / D) H(q_A) ≤ -(1 / D) log z < log b` over ALL probability laws `ν`!
-/

namespace KazhdanPolishchukPartitionRank

open scoped BigOperators

/-! ### Section 7: Supermodular Translate Averaging and Thin Quotient Decomposition (Lemma 7.3) -/

/-- **Lemma 7.3 (Subspace intersection supermodularity over any field):**
For any finite-dimensional vector space `E` over any field `K` and any three subspaces
`X, Y, W : Submodule K E`,
`finrank(X ⊓ W) + finrank(Y ⊓ W) ≤ finrank((X ⊔ Y) ⊓ W) + finrank((X ⊓ Y) ⊓ W)`. -/
theorem subspace_cap_supermodular {K E : Type*} [Field K] [AddCommGroup E] [Module K E]
    [FiniteDimensional K E] (X Y W : Submodule K E) :
    Module.finrank K ↥(X ⊓ W) + Module.finrank K ↥(Y ⊓ W) ≤
      Module.finrank K ↥((X ⊔ Y) ⊓ W) + Module.finrank K ↥((X ⊓ Y) ⊓ W) := by
  have hmod := Submodule.finrank_sup_add_finrank_inf_eq (X ⊓ W) (Y ⊓ W)
  have hsup_le : (X ⊓ W) ⊔ (Y ⊓ W) ≤ (X ⊔ Y) ⊓ W :=
    sup_le (inf_le_inf_right W le_sup_left) (inf_le_inf_right W le_sup_right)
  have hinf_eq : (X ⊓ W) ⊓ (Y ⊓ W) = (X ⊓ Y) ⊓ W := by
    ext v
    simp only [Submodule.mem_inf]
    tauto
  have hmono : Module.finrank K ↥((X ⊓ W) ⊔ (Y ⊓ W)) ≤ Module.finrank K ↥((X ⊔ Y) ⊓ W) :=
    Submodule.finrank_mono hsup_le
  rw [hinf_eq] at hmod
  omega

/-- The supermodular averaging objective of Lemma 7.3 on subspaces `X ≤ E`:
`Φ(X) = (1 / |G|) ∑_{g ∈ G} dim(X ∩ g • U) - (1 / 2) dim(X)`. -/
noncomputable def thinObj {K E G : Type*} [Field K] [AddCommGroup E] [Module K E]
    [Fintype G] (act : G → E →ₗ[K] E) (U X : Submodule K E) : ℝ :=
  (1 / (Fintype.card G : ℝ)) * (∑ g : G, (Module.finrank K ↥(X ⊓ U.map (act g)) : ℝ)) -
    (1 / 2 : ℝ) * (Module.finrank K ↥X : ℝ)

/-- **Lemma 7.3 (Supermodularity of `Φ` on subspaces):**
For any finite group `G` acting linearly on a finite-dimensional space `E` over any field `K` and
any subspace `U ≤ E`, `Φ(X) + Φ(Y) ≤ Φ(X ⊔ Y) + Φ(X ⊓ Y)`. -/
theorem ordered_ideals_thin_phi_supermodular {K E G : Type*} [Field K] [AddCommGroup E]
    [Module K E] [FiniteDimensional K E] [Fintype G]
    (act : G → E →ₗ[K] E) (U X Y : Submodule K E) :
    thinObj act U X + thinObj act U Y ≤
      thinObj act U (X ⊔ Y) + thinObj act U (X ⊓ Y) := by
  unfold thinObj
  have hdim : (Module.finrank K ↥(X ⊔ Y) : ℝ) + (Module.finrank K ↥(X ⊓ Y) : ℝ) =
      (Module.finrank K ↥X : ℝ) + (Module.finrank K ↥Y : ℝ) := by
    exact_mod_cast Submodule.finrank_sup_add_finrank_inf_eq X Y
  have hsum :
      ∑ g : G, (Module.finrank K ↥(X ⊓ U.map (act g)) : ℝ) +
      ∑ g : G, (Module.finrank K ↥(Y ⊓ U.map (act g)) : ℝ) ≤
      ∑ g : G, (Module.finrank K ↥((X ⊔ Y) ⊓ U.map (act g)) : ℝ) +
      ∑ g : G, (Module.finrank K ↥((X ⊓ Y) ⊓ U.map (act g)) : ℝ) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro g _
    exact_mod_cast subspace_cap_supermodular X Y (U.map (act g))
  have hcard_nn : 0 ≤ (1 / (Fintype.card G : ℝ)) := by positivity
  have hscaled := mul_le_mul_of_nonneg_left hsum hcard_nn
  linarith

/-- **Lemma 7.3 (Maximizer dimension bound `dim K ≤ 2 dim U` and quotient halving average):**
If `K_sub : Submodule K E` maximizes `thinObj act U` over all subspaces of `E`, then:
1. `Module.finrank K K_sub ≤ 2 * Module.finrank K U`;
2. for every subspace `Z` with `K_sub ≤ Z`,
   `(1 / |G|) ∑_g (dim(Z ∩ gU) - dim(K_sub ∩ gU)) ≤ (1 / 2) (dim Z - dim K_sub)`. -/
theorem ordered_ideals_thin_maximizer_bound {K E G : Type*} [Field K] [AddCommGroup E]
    [Module K E] [FiniteDimensional K E] [Fintype G] [Nonempty G]
    (act : G → E →ₗ[K] E) (U K_sub : Submodule K E)
    (hmax : ∀ X : Submodule K E, thinObj act U X ≤ thinObj act U K_sub) :
    Module.finrank K ↥K_sub ≤ 2 * Module.finrank K ↥U ∧
    (∀ Z : Submodule K E,
      (1 / (Fintype.card G : ℝ)) *
        ∑ g : G, ((Module.finrank K ↥(Z ⊓ U.map (act g)) : ℝ) -
                  (Module.finrank K ↥(K_sub ⊓ U.map (act g)) : ℝ)) ≤
        (1 / 2 : ℝ) * ((Module.finrank K ↥Z : ℝ) - (Module.finrank K ↥K_sub : ℝ))) := by
  have hGpos : (0 : ℝ) < Fintype.card G := Nat.cast_pos.2 Fintype.card_pos
  constructor
  · have hbot : thinObj act U ⊥ ≤ thinObj act U K_sub := hmax ⊥
    have hbot_eq : thinObj act U ⊥ = 0 := by
      unfold thinObj
      have hterm0 : ∀ g : G, (Module.finrank K ↥((⊥ : Submodule K E) ⊓ U.map (act g)) : ℝ) = 0 := by
        intro g
        rw [bot_inf_eq, finrank_bot, Nat.cast_zero]
      simp [hterm0, finrank_bot]
    rw [hbot_eq] at hbot
    unfold thinObj at hbot
    have havg : (1 / (Fintype.card G : ℝ)) *
        (∑ g : G, (Module.finrank K ↥(K_sub ⊓ U.map (act g)) : ℝ)) ≤
        (Module.finrank K ↥U : ℝ) := by
      have hterm : ∀ g : G,
          (Module.finrank K ↥(K_sub ⊓ U.map (act g)) : ℝ) ≤ (Module.finrank K ↥U : ℝ) := by
        intro g
        have h1 : Module.finrank K ↥(K_sub ⊓ U.map (act g)) ≤
            Module.finrank K ↥(U.map (act g)) := Submodule.finrank_mono inf_le_right
        have h2 : Module.finrank K ↥(U.map (act g)) ≤ Module.finrank K ↥U :=
          Submodule.finrank_map_le (act g) U
        exact_mod_cast h1.trans h2
      have hsum_le : ∑ g : G, (Module.finrank K ↥(K_sub ⊓ U.map (act g)) : ℝ) ≤
          (Fintype.card G : ℝ) * (Module.finrank K ↥U : ℝ) := by
        calc
          ∑ g : G, (Module.finrank K ↥(K_sub ⊓ U.map (act g)) : ℝ)
              ≤ ∑ _g : G, (Module.finrank K ↥U : ℝ) := Finset.sum_le_sum (fun g _ => hterm g)
          _ = (Fintype.card G : ℝ) * (Module.finrank K ↥U : ℝ) := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hmul := mul_le_mul_of_nonneg_left hsum_le (by positivity : 0 ≤ 1 / (Fintype.card G : ℝ))
      have hcancel : (1 / (Fintype.card G : ℝ)) * ((Fintype.card G : ℝ) * (Module.finrank K ↥U : ℝ)) =
          (Module.finrank K ↥U : ℝ) := by
        field_simp
      linarith
    have hreal : (Module.finrank K ↥K_sub : ℝ) ≤ 2 * (Module.finrank K ↥U : ℝ) := by linarith
    exact_mod_cast hreal
  · intro Z
    have hZ := hmax Z
    unfold thinObj at hZ
    rw [Finset.sum_sub_distrib]
    linarith

/-- **Lemma 7.3 (Halving termination bound `m ≤ Nat.log 2 d₀ + 1`):**
Any sequence of natural numbers `d : ℕ → ℕ` satisfying `d (i + 1) ≤ d i / 2` vanishes by step
`Nat.log 2 (d 0) + 1`: `d (Nat.log 2 (d 0) + 1) = 0`. -/
theorem ordered_ideals_thin_halving_steps (d : ℕ → ℕ) (hstep : ∀ i, d (i + 1) ≤ d i / 2) :
    d (Nat.log 2 (d 0) + 1) = 0 := by
  have hpow : ∀ k : ℕ, d k ≤ d 0 / 2 ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ m ih =>
      calc
        d (m + 1) ≤ d m / 2 := hstep m
        _ ≤ (d 0 / 2 ^ m) / 2 := Nat.div_le_div_right ih
        _ = d 0 / 2 ^ (m + 1) := by rw [Nat.div_div_eq_div_mul, pow_succ]
  have hlt : d 0 < 2 ^ (Nat.log 2 (d 0) + 1) :=
    Nat.lt_pow_succ_log_self (by decide : 1 < 2) (d 0)
  have hle := hpow (Nat.log 2 (d 0) + 1)
  rw [Nat.div_eq_of_lt hlt] at hle
  omega

/-! ### Section 8: Steinberg Tilting Depth Bounds and Double-Complex Recursive Exchange -/

/-- **Lemma 8.1 (Natural weight-degree reduction under Steinberg iteration):**
1. Subtracting `d * m_d` from `k` gives `k - d * m_d ≤ k`.
2. If `|λ|_W = ∑_{i} i * (p - 1 + λ⁰_i + p * μ_i)` with `p ≥ 1`, then
   `p * ∑ i, i * μ_i ≤ |λ|_W`, so `∑ i, i * μ_i ≤ |λ|_W / p`. -/
theorem steinberg_weight_degree_le :
    (∀ k d md : ℕ, k - d * md ≤ k) ∧
    (∀ {n p : ℕ}, 1 ≤ p → ∀ (lam lam0 mu : Fin n → ℕ),
      (∀ i, lam i = (p - 1) + lam0 i + p * mu i) →
      (∑ i : Fin n, (i.1 + 1) * mu i) ≤ (∑ i : Fin n, (i.1 + 1) * lam i) / p) := by
  refine ⟨fun k d _ => Nat.sub_le k _, ?_⟩
  intro n p _hp lam lam0 mu hdecomp
  rw [Nat.le_div_iff_mul_le (by omega)]
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [hdecomp i]
  have h1 : (i.1 + 1) * mu i * p = (i.1 + 1) * (p * mu i) := by ring
  rw [h1]
  exact Nat.mul_le_mul_left (i.1 + 1) (Nat.le_add_left _ _)

/-- **Lemma 8.1 (Weyl reflection depth lower bound and Steinberg padding degree):**
1. If `q ≥ 1` and `(q - 1 : ℤ) - (lam_i : ℤ) ≤ 0` (the simple reflection `s_{α_i}(λ - (q-1)α_i) ≤ λ`
   condition), then `q - 1 ≤ lam_i`.
2. The Steinberg padding degree `k = (q - 1) * N₀ * (N₀ - 1) / 2` satisfies
   `2 * k = (q - 1) * N₀ * (N₀ - 1)`. -/
theorem steinberg_reflection_ge :
    (∀ q lam_i : ℕ, 1 ≤ q → ((q - 1 : ℕ) : ℤ) - (lam_i : ℤ) ≤ 0 → q - 1 ≤ lam_i) ∧
    (∀ q N₀ : ℕ, 2 * ((q - 1) * N₀ * (N₀ - 1) / 2) = (q - 1) * N₀ * (N₀ - 1)) := by
  constructor
  · intro q lam_i _ hle
    omega
  · intro q N₀
    have heven : 2 ∣ N₀ * (N₀ - 1) := by
      rcases Nat.even_or_odd N₀ with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · refine ⟨m * (m + m - 1), ?_⟩
        ring
      · refine ⟨(2 * m + 1) * m, ?_⟩
        have : 2 * m + 1 - 1 = 2 * m := by omega
        rw [this]
        ring
    have hdvd : 2 ∣ (q - 1) * N₀ * (N₀ - 1) := by
      rw [mul_assoc]
      exact dvd_mul_of_dvd_right heven (q - 1)
    exact Nat.mul_div_cancel' hdvd

/-- **Lemma 8.1 (Inductive preservation of Steinberg tilting depth):**
If `p ≥ 2`, `lam_i ≥ p ^ (l + 1) - 1`, `lam_i = (p - 1) + lam0_i + p * mu_i`, and
`lam0_i ≤ p - 1`, then `mu_i ≥ p ^ l - 1`. -/
theorem steinberg_depth_iteration {p l lam_i lam0_i mu_i : ℕ}
    (hp : 2 ≤ p) (hge : p ^ (l + 1) - 1 ≤ lam_i) (hlam0 : lam0_i ≤ p - 1)
    (hdecomp : lam_i = (p - 1) + lam0_i + p * mu_i) :
    p ^ l - 1 ≤ mu_i := by
  have hpow : 1 ≤ p ^ l := Nat.one_le_pow l p (by omega)
  have hpow_succ : p ^ (l + 1) = p * p ^ l := by rw [pow_succ, mul_comm]
  have hbound : p * p ^ l - 1 ≤ (p - 1) + (p - 1) + p * mu_i := by
    rw [← hpow_succ]
    omega
  -- `(p - 1) + (p - 1) = 2 * p - 2`, so `p * (p^l - 1) ≤ p * mu_i + p - 1`, forcing `p^l - 1 ≤ mu_i`.
  by_contra hlt
  push Not at hlt
  have hmu_le : mu_i + 1 ≤ p ^ l - 1 := hlt
  have hmul : p * mu_i + p ≤ p * (p ^ l - 1) := by
    have := Nat.mul_le_mul_left p hmu_le
    linarith
  have hsub : p * (p ^ l - 1) + p = p * p ^ l := by
    rw [Nat.mul_sub_left_distrib, mul_one,
      Nat.sub_add_cancel (Nat.le_mul_of_pos_right p hpow)]
  omega

/-- **Lemma 8.5(1) (Tensor-product link-join contracting homotopy):**
If `∂_in, ∂_ext, h, ρ : A →+ A` satisfy `∂_in h + h ∂_in = 1 - ρ` and
`∂_ext h + h ∂_ext = 0` (the sign cancellation of `(-1)^|U| ∂_ext` when `h` shifts `|U|` by `+1`),
then `(∂_in + ∂_ext) h + h (∂_in + ∂_ext) = 1 - ρ`. -/
theorem link_join_differential_homotopy {A : Type*} [AddCommGroup A]
    (d_in d_ext h rho : A →+ A)
    (h_in : ∀ x, d_in (h x) + h (d_in x) = x - rho x)
    (h_anti : ∀ x, d_ext (h x) + h (d_ext x) = 0) :
    ∀ x, (d_in + d_ext) (h x) + h ((d_in + d_ext) x) = x - rho x := by
  intro x
  simp only [AddMonoidHom.add_apply, map_add]
  have h1 := h_in x
  have h2 := h_anti x
  calc
    d_in (h x) + d_ext (h x) + (h (d_in x) + h (d_ext x))
        = (d_in (h x) + h (d_in x)) + (d_ext (h x) + h (d_ext x)) := by abel
    _ = (x - rho x) + 0 := by rw [h1, h2]
    _ = x - rho x := add_zero _

/-- **Theorem 8.6(i), Eq. (51) (Double-complex compatibility sign identity):**
Over ANY additive commutative group `A` and any nonempty finite face `M : Finset α`:
given alternating values `b (M \ {S}) S` and `b2 (M \ {S, A}) A S` (satisfying
`b2 (M \ {S, A}) A S = - b2 (M \ {A, S}) S A` for `A ≠ S`), projection operators `Π_M`,
`Π_{M \ {S}} : A →+ A` satisfying `Π_M (Π_{M \ {S}} x) = Π_M x`, and differentials `∂, δ : A →+ A`
commuting with `Π_M`, if
- `a^M = ∑_{S ∈ M} b_S`,
- `∂ a^M = - ∑_{S ∈ M} ∂b_S`,
- `δ a^M = ∑_{S ∈ M} δb_S`,
- `Π_{M \ {S}} (a_{M \ {S}, S}) = ∂b_S + δb_S + e_S`, and
- `a_{M \ {S}, S} = ∑_{A ∈ M.erase S} b2 (M.erase S |>.erase A) A S` (which is `0` when `|M| = 1`),
then with `c^M = Π_M a^M`, we have the exact identity
`∂ c^M - δ c^M = Π_M (∑_{S ∈ M} e_S)`! -/
theorem double_complex_compat_sign {α A : Type*} [DecidableEq α] [AddCommGroup A]
    (M : Finset α)
    (PiM : A →+ A) (PiSub : α → A →+ A)
    (dLink dCon : A →+ A)
    (aM : A) (dbS dConbS aSub eS : α → A)
    (b2 : α → α → A)
    (hPi_comp : ∀ S ∈ M, ∀ x, PiM (PiSub S x) = PiM x)
    (hPi_dLink : ∀ x, dLink (PiM x) = PiM (dLink x))
    (hPi_dCon : ∀ x, dCon (PiM x) = PiM (dCon x))
    (hdLink_a : dLink aM = - ∑ S ∈ M, dbS S)
    (hdCon_a : dCon aM = ∑ S ∈ M, dConbS S)
    (hsys : ∀ S ∈ M, PiSub S (aSub S) = dbS S + dConbS S + eS S)
    (haSub : ∀ S ∈ M, aSub S = ∑ A ∈ M.erase S, b2 A S)
    (halt : ∀ S ∈ M, ∀ A ∈ M, A ≠ S → b2 A S = - b2 S A) :
    dLink (PiM aM) - dCon (PiM aM) = PiM (∑ S ∈ M, eS S) := by
  -- First prove the pairwise alternating cancellation `∑_{S ∈ M} aSub S = 0` over any abelian group
  -- (works in every characteristic, including characteristic 2).
  have hcancel : ∑ S ∈ M, aSub S = 0 := by
    rw [Finset.sum_congr rfl haSub]
    have hpair : ∀ s : Finset α, (∀ S ∈ s, ∀ A ∈ s, A ≠ S → b2 A S = - b2 S A) →
        ∑ S ∈ s, ∑ A ∈ s.erase S, b2 A S = 0 := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; simp
      | @insert x s hx ih =>
        intro halts
        have halt_s : ∀ S ∈ s, ∀ A ∈ s, A ≠ S → b2 A S = - b2 S A := fun S hS A hA hne =>
          halts S (Finset.mem_insert_of_mem hS) A (Finset.mem_insert_of_mem hA) hne
        rw [Finset.sum_insert hx, Finset.erase_insert hx]
        have hinner : ∀ S ∈ s,
            ∑ A ∈ (insert x s).erase S, b2 A S = b2 x S + ∑ A ∈ s.erase S, b2 A S := by
          intro S hS
          have hxS : x ≠ S := fun h => hx (h ▸ hS)
          have her : (insert x s).erase S = insert x (s.erase S) :=
            Finset.erase_insert_of_ne hxS
          rw [her, Finset.sum_insert (fun h => hx (Finset.mem_of_mem_erase h))]
        rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, ih halt_s, add_zero,
          ← Finset.sum_add_distrib]
        apply Finset.sum_eq_zero
        intro S hS
        have hSx : S ≠ x := fun h => hx (h ▸ hS)
        rw [halts x (Finset.mem_insert_self x s) S (Finset.mem_insert_of_mem hS) hSx]
        abel
    exact hpair M halt
  -- Now evaluate `dLink (PiM aM) - dCon (PiM aM)` directly.
  rw [hPi_dLink, hPi_dCon, ← map_sub, hdLink_a, hdCon_a]
  have hsub_eq : (- ∑ S ∈ M, dbS S) - (∑ S ∈ M, dConbS S) =
      ∑ S ∈ M, (-(dbS S + dConbS S)) := by
    rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro S _
    abel
  rw [hsub_eq, map_sum]
  have hterm : ∀ S ∈ M, PiM (-(dbS S + dConbS S)) = PiM (eS S) - PiM (aSub S) := by
    intro S hS
    have hs := hsys S hS
    have h1 : -(dbS S + dConbS S) = eS S - PiSub S (aSub S) := by
      have : PiSub S (aSub S) - eS S = dbS S + dConbS S := by rw [hs]; abel
      rw [← this]; abel
    rw [h1, map_sub, hPi_comp S hS]
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← map_sum, ← map_sum, hcancel,
    map_zero, sub_zero]

/-- **Theorem 8.6(i), Eqs. (52)–(53) (Homotopy error propagation identity):**
Over ANY additive commutative group `A` with endomorphisms `∂, δ, h, ρ : A →+ A` satisfying
`∂ h + h ∂ = 1 - ρ`, `∂² = 0`, `δ² = 0`, and `∂ δ = δ ∂`:
given `c_j, c_{j-1}, b_j, b_{j-1}, e_{j-1} : A` with `c_{j-1} = ∂ b_j + δ b_{j-1} + e_{j-1}`,
define `u_j = c_j - δ b_j`, `b_{j+1} = h u_j`, and `e_j = u_j - ∂ b_{j+1}`. Then:
1. `c_j = ∂ b_{j+1} + δ b_j + e_j`; and
2. `e_j = ρ u_j + h (∂ c_j - δ c_{j-1} + δ e_{j-1})`. -/
theorem homotopy_error_propagation {A : Type*} [AddCommGroup A]
    (dLink dCon h rho : A →+ A)
    (h_hom : ∀ x, dLink (h x) + h (dLink x) = x - rho x)
    (hdCon_sq : ∀ x, dCon (dCon x) = 0)
    (hcomm : ∀ x, dLink (dCon x) = dCon (dLink x))
    (cj cprev bj bprev eprev : A)
    (hprev : cprev = dLink bj + dCon bprev + eprev) :
    let uj := cj - dCon bj
    let bnext := h uj
    let ej := uj - dLink bnext
    cj = dLink bnext + dCon bj + ej ∧
    ej = rho uj + h (dLink cj - dCon cprev + dCon eprev) := by
  intro uj bnext ej
  constructor
  · dsimp [ej, bnext, uj]
    abel
  · have h1 : ej = rho uj + h (dLink uj) := by
      have hh := h_hom uj
      dsimp [ej, bnext]
      have : uj - dLink (h uj) = rho uj + h (dLink uj) := by
        calc
          uj - dLink (h uj) = (dLink (h uj) + h (dLink uj) + rho uj) - dLink (h uj) := by
            rw [hh]; abel
          _ = rho uj + h (dLink uj) := by abel
      exact this
    have h2 : dLink uj = dLink cj - dCon cprev + dCon eprev := by
      have hdbj : dLink bj = cprev - dCon bprev - eprev := by
        rw [hprev]; abel
      dsimp [uj]
      rw [map_sub, hcomm, hdbj, map_sub, map_sub, hdCon_sq]
      abel
    rw [h1, h2]

/-- **Theorem 8.6(i), Eqs. (55)–(56) (Dual-flag boundary sign and telescoping extraction):**
1. Exact alternating sign of the final omission term in Eq. (55): for `1 ≤ pos ≤ j`,
   `(-1 : ℤ)^j * (-1 : ℤ)^(j - pos) = - (-1 : ℤ)^(pos - 1)`.
2. Exact telescoping of Eq. (56): if `Φ i = Φ (i + 1) + E i` for all `i ≤ K` and `Φ (K + 1) = 0`,
   then `Φ 0 = ∑ i ∈ Finset.range (K + 1), E i`. -/
theorem dual_flag_telescoping :
    (∀ j pos : ℕ, 1 ≤ pos → pos ≤ j →
      ((-1 : ℤ) ^ j) * ((-1 : ℤ) ^ (j - pos)) = - ((-1 : ℤ) ^ (pos - 1))) ∧
    (∀ {A : Type*} [AddCommGroup A] (K : ℕ) (Φ E : ℕ → A),
      (∀ i ≤ K, Φ i = Φ (i + 1) + E i) →
      Φ (K + 1) = 0 →
      Φ 0 = ∑ i ∈ Finset.range (K + 1), E i) := by
  constructor
  · intro j pos hpos hle
    rw [← pow_add]
    have hexp : j + (j - pos) = 2 * (j - pos) + pos := by omega
    rw [hexp, pow_add, pow_mul]
    have hsq : ((-1 : ℤ) ^ 2) = 1 := by norm_num
    rw [hsq, one_pow, one_mul]
    have hpos_eq : pos = (pos - 1) + 1 := by omega
    conv_lhs => rw [hpos_eq, pow_succ]
    ring
  · intro A _ K Φ E hrec hzero
    have hind : ∀ m : ℕ, m ≤ K + 1 →
        Φ 0 = Φ m + ∑ i ∈ Finset.range m, E i := by
      intro m hm
      induction m with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, ih (by omega), hrec n (by omega)]
        abel
    rw [hind (K + 1) le_rfl, hzero, zero_add]

/-! ### Section 9: Rank Sandwich, Propagation Exponent, and Exact Algebraic Certificates -/

/-- **Lemma 9.1, Eq. (57) (Geometric, border, and partition rank `N`th-root sandwich):**
If `C ≥ 1` and `0 < GR N ≤ BR N ≤ PR N ≤ C * GR N` for all `N ≥ 1`, then:
1. For every `N ≥ 1`,
   `GR N ^ (1 / N) ≤ BR N ^ (1 / N) ≤ PR N ^ (1 / N) ≤ C ^ (1 / N) * GR N ^ (1 / N)`;
2. If `GR N ^ (1 / N) → α` as `N → ∞`, then both `BR N ^ (1 / N) → α` and `PR N ^ (1 / N) → α`. -/
theorem gr_pr_sandwich_roots {C α : ℝ} (hC : 1 ≤ C)
    (GR BR PR : ℕ → ℝ)
    (hpos : ∀ N ≥ 1, 0 < GR N)
    (hle1 : ∀ N ≥ 1, GR N ≤ BR N)
    (hle2 : ∀ N ≥ 1, BR N ≤ PR N)
    (hle3 : ∀ N ≥ 1, PR N ≤ C * GR N) :
    (∀ N ≥ 1,
      (GR N) ^ ((1 : ℝ) / N) ≤ (BR N) ^ ((1 : ℝ) / N) ∧
      (BR N) ^ ((1 : ℝ) / N) ≤ (PR N) ^ ((1 : ℝ) / N) ∧
      (PR N) ^ ((1 : ℝ) / N) ≤ C ^ ((1 : ℝ) / N) * (GR N) ^ ((1 : ℝ) / N)) ∧
    (Filter.Tendsto (fun N : ℕ => (GR N) ^ ((1 : ℝ) / N)) Filter.atTop (nhds α) →
      Filter.Tendsto (fun N : ℕ => (BR N) ^ ((1 : ℝ) / N)) Filter.atTop (nhds α) ∧
      Filter.Tendsto (fun N : ℕ => (PR N) ^ ((1 : ℝ) / N)) Filter.atTop (nhds α)) := by
  have hpoint : ∀ N ≥ 1,
      (GR N) ^ ((1 : ℝ) / N) ≤ (BR N) ^ ((1 : ℝ) / N) ∧
      (BR N) ^ ((1 : ℝ) / N) ≤ (PR N) ^ ((1 : ℝ) / N) ∧
      (PR N) ^ ((1 : ℝ) / N) ≤ C ^ ((1 : ℝ) / N) * (GR N) ^ ((1 : ℝ) / N) := by
    intro N hN
    have hexp_nn : 0 ≤ (1 : ℝ) / N := by positivity
    have hGR0 : 0 ≤ GR N := (hpos N hN).le
    have hBR0 : 0 ≤ BR N := hGR0.trans (hle1 N hN)
    have hPR0 : 0 ≤ PR N := hBR0.trans (hle2 N hN)
    refine ⟨Real.rpow_le_rpow hGR0 (hle1 N hN) hexp_nn,
      Real.rpow_le_rpow hBR0 (hle2 N hN) hexp_nn, ?_⟩
    calc
      (PR N) ^ ((1 : ℝ) / N) ≤ (C * GR N) ^ ((1 : ℝ) / N) :=
        Real.rpow_le_rpow hPR0 (hle3 N hN) hexp_nn
      _ = C ^ ((1 : ℝ) / N) * (GR N) ^ ((1 : ℝ) / N) :=
        Real.mul_rpow (by linarith) hGR0
  refine ⟨hpoint, ?_⟩
  intro hGR_lim
  have hC_lim : Filter.Tendsto (fun N : ℕ => C ^ ((1 : ℝ) / N)) Filter.atTop (nhds 1) := by
    have hinv : Filter.Tendsto (fun N : ℕ => (1 : ℝ) / N) Filter.atTop (nhds 0) :=
      tendsto_one_div_atTop_nhds_zero_nat
    have hcont : ContinuousAt (fun t : ℝ => C ^ t) 0 :=
      Real.continuousAt_const_rpow (by linarith)
    have hcomp : Filter.Tendsto (fun N : ℕ => C ^ ((1 : ℝ) / N)) Filter.atTop (nhds (C ^ (0 : ℝ))) :=
      hcont.tendsto.comp hinv
    rwa [Real.rpow_zero] at hcomp
  have hupper_lim :
      Filter.Tendsto (fun N : ℕ => C ^ ((1 : ℝ) / N) * (GR N) ^ ((1 : ℝ) / N))
        Filter.atTop (nhds α) := by
    simpa [one_mul] using hC_lim.mul hGR_lim
  have hPR_lim :
      Filter.Tendsto (fun N : ℕ => (PR N) ^ ((1 : ℝ) / N)) Filter.atTop (nhds α) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hGR_lim hupper_lim
    · filter_upwards [Filter.eventually_ge_atTop 1] with N hN
      exact (hpoint N hN).1.trans (hpoint N hN).2.1
    · filter_upwards [Filter.eventually_ge_atTop 1] with N hN
      exact (hpoint N hN).2.2
  have hBR_lim :
      Filter.Tendsto (fun N : ℕ => (BR N) ^ ((1 : ℝ) / N)) Filter.atTop (nhds α) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hGR_lim hPR_lim
    · filter_upwards [Filter.eventually_ge_atTop 1] with N hN
      exact (hpoint N hN).1
    · filter_upwards [Filter.eventually_ge_atTop 1] with N hN
      exact (hpoint N hN).2.1
  exact ⟨hBR_lim, hPR_lim⟩

/-- **Section 9.2 (Ordered-budget monotonicity factor `exp(n (a_B - a_A)) ≤ 1`):**
Because `B ≻ A` implies `a_B ≤ a_A` in the proof of Theorem F(i), for every `n ≥ 0`
we have `Real.exp (n * (a_B - a_A)) ≤ 1`. -/
theorem ordered_budget_monotone_decay {aA aB n : ℝ} (hn : 0 ≤ n) (hle : aB ≤ aA) :
    Real.exp (n * (aB - aA)) ≤ 1 := by
  rw [Real.exp_le_one_iff]
  nlinarith

/-- **Section 9.2 (Propagation exponent balance `O(N^(3/4) √log(2 + N))`):**
For `N ≥ 2` and positive real parameters `m = √N` and `l = N^(1/4) / √log(2 + N)` with `k = m * l`
and `t = N / k`:
1. `l * √(m * log(2 + N)) + m = 2 * √N`;
2. `k * log(2 + N) = N^(3/4) * √log(2 + N)`;
3. `t * (l * √(m * log(2 + N)) + m) = 2 * N^(3/4) * √log(2 + N)`. -/
theorem propagation_exponent_three_quarters {N : ℝ} (hN : 2 ≤ N) :
    let L := Real.log (2 + N)
    let m := N ^ ((1 : ℝ) / 2)
    let l := N ^ ((1 : ℝ) / 4) / Real.sqrt L
    let k := m * l
    let t := N / k
    l * Real.sqrt (m * L) + m = 2 * N ^ ((1 : ℝ) / 2) ∧
    k * L = N ^ ((3 : ℝ) / 4) * Real.sqrt L ∧
    t * (l * Real.sqrt (m * L) + m) = 2 * N ^ ((3 : ℝ) / 4) * Real.sqrt L := by
  intro L m l k t
  have hNpos : 0 < N := by linarith
  have hLpos : 0 < L := Real.log_pos (by linarith)
  have hsqrtL_pos : 0 < Real.sqrt L := Real.sqrt_pos.2 hLpos
  have hsqrtL_sq : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt hLpos.le
  have hm_pos : 0 < m := Real.rpow_pos_of_pos hNpos _
  have hsqrtm : Real.sqrt m = N ^ ((1 : ℝ) / 4) := by
    rw [Real.sqrt_eq_rpow]
    dsimp [m]
    rw [← Real.rpow_mul hNpos.le]
    norm_num
  have h1 : l * Real.sqrt (m * L) + m = 2 * N ^ ((1 : ℝ) / 2) := by
    rw [Real.sqrt_mul hm_pos.le, hsqrtm]
    dsimp [l, m]
    have hmul : (N ^ ((1 : ℝ) / 4) / Real.sqrt L) * (N ^ ((1 : ℝ) / 4) * Real.sqrt L) =
        N ^ ((1 : ℝ) / 4) * N ^ ((1 : ℝ) / 4) := by
      field_simp
    rw [hmul, ← Real.rpow_add hNpos]
    norm_num
    ring
  have hk_eq : k = N ^ ((3 : ℝ) / 4) / Real.sqrt L := by
    dsimp [k, m, l]
    rw [mul_div_assoc', ← Real.rpow_add hNpos]
    norm_num
  have h2 : k * L = N ^ ((3 : ℝ) / 4) * Real.sqrt L := by
    rw [hk_eq]
    have hne : Real.sqrt L ≠ 0 := ne_of_gt hsqrtL_pos
    calc
      (N ^ ((3 : ℝ) / 4) / Real.sqrt L) * L
          = (N ^ ((3 : ℝ) / 4) / Real.sqrt L) * (Real.sqrt L * Real.sqrt L) := by rw [hsqrtL_sq]
      _ = N ^ ((3 : ℝ) / 4) * Real.sqrt L := by field_simp
  have h3 : t * (l * Real.sqrt (m * L) + m) = 2 * N ^ ((3 : ℝ) / 4) * Real.sqrt L := by
    rw [h1]
    dsimp [t]
    rw [hk_eq]
    have hN34_pos : 0 < N ^ ((3 : ℝ) / 4) := Real.rpow_pos_of_pos hNpos _
    have hdiv : N / (N ^ ((3 : ℝ) / 4) / Real.sqrt L) * (2 * N ^ ((1 : ℝ) / 2)) =
        2 * (N * N ^ ((1 : ℝ) / 2) / N ^ ((3 : ℝ) / 4)) * Real.sqrt L := by
      field_simp
    rw [hdiv]
    have hpow : N * N ^ ((1 : ℝ) / 2) / N ^ ((3 : ℝ) / 4) = N ^ ((3 : ℝ) / 4) := by
      calc
        N * N ^ ((1 : ℝ) / 2) / N ^ ((3 : ℝ) / 4)
            = N ^ (1 : ℝ) * N ^ ((1 : ℝ) / 2) / N ^ ((3 : ℝ) / 4) := by rw [Real.rpow_one]
        _ = N ^ ((1 : ℝ) + 1 / 2) / N ^ ((3 : ℝ) / 4) := by rw [← Real.rpow_add hNpos]
        _ = N ^ (((1 : ℝ) + 1 / 2) - 3 / 4) := by rw [← Real.rpow_sub hNpos]
        _ = N ^ ((3 : ℝ) / 4) := by norm_num
    rw [hpow]
  exact ⟨h1, h2, h3⟩

/-- **Proposition 9.5, Eq. (59) (KKT exact algebraic upper certificate):**
For any finite set `s`, probability law `μ` on `s` (`μ x ≥ 0`, `∑ x ∈ s, μ x = 1`), values
`P : α → ℝ`, and `z > 0`: if `z ≤ P x` and `μ x * (P x - z) = 0` for all `x ∈ s`, then:
1. `∑ x ∈ s, μ x * P x = z`;
2. `∑ x ∈ s, μ x * Real.log (P x) = Real.log z`;
3. for EVERY probability law `ν` on `s`, `z ≤ ∑ x ∈ s, ν x * P x` and
   `Real.log z ≤ ∑ x ∈ s, ν x * Real.log (P x)`. -/
theorem kkt_algebraic_certificate {α : Type*} {s : Finset α}
    {μ P : α → ℝ} {z : ℝ} (hz : 0 < z)
    (hμsum : ∑ x ∈ s, μ x = 1)
    (hP : ∀ x ∈ s, z ≤ P x)
    (hcomp : ∀ x ∈ s, μ x * (P x - z) = 0) :
    (∑ x ∈ s, μ x * P x = z) ∧
    (∑ x ∈ s, μ x * Real.log (P x) = Real.log z) ∧
    (∀ ν : α → ℝ, (∀ x ∈ s, 0 ≤ ν x) → (∑ x ∈ s, ν x = 1) →
      z ≤ ∑ x ∈ s, ν x * P x ∧ Real.log z ≤ ∑ x ∈ s, ν x * Real.log (P x)) := by
  have h1 : ∑ x ∈ s, μ x * P x = z := by
    have hdiff : ∑ x ∈ s, μ x * (P x - z) = 0 := Finset.sum_eq_zero hcomp
    have hexp : ∑ x ∈ s, μ x * (P x - z) = (∑ x ∈ s, μ x * P x) - (∑ x ∈ s, μ x) * z := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
    rw [hμsum, one_mul] at hexp
    linarith
  have h2 : ∑ x ∈ s, μ x * Real.log (P x) = Real.log z := by
    have hterm : ∀ x ∈ s, μ x * Real.log (P x) = μ x * Real.log z := by
      intro x hx
      rcases mul_eq_zero.1 (hcomp x hx) with hμ0 | hPz
      · simp [hμ0]
      · have : P x = z := sub_eq_zero.1 hPz
        rw [this]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, hμsum, one_mul]
  refine ⟨h1, h2, ?_⟩
  intro ν hν0 hνsum
  constructor
  · calc
      z = (∑ x ∈ s, ν x) * z := by rw [hνsum, one_mul]
      _ = ∑ x ∈ s, ν x * z := Finset.sum_mul s ν z
      _ ≤ ∑ x ∈ s, ν x * P x := Finset.sum_le_sum (fun x hx =>
          mul_le_mul_of_nonneg_left (hP x hx) (hν0 x hx))
  · calc
      Real.log z = (∑ x ∈ s, ν x) * Real.log z := by rw [hνsum, one_mul]
      _ = ∑ x ∈ s, ν x * Real.log z := Finset.sum_mul s ν (Real.log z)
      _ ≤ ∑ x ∈ s, ν x * Real.log (P x) := Finset.sum_le_sum (fun x hx =>
          mul_le_mul_of_nonneg_left (Real.log_le_log hz (hP x hx)) (hν0 x hx))

/-- **Proposition 9.5, Eq. (59) (Equivalence `z^(-1/D) < b ↔ 1 < b^D * z`):**
For positive real numbers `z > 0`, `b > 0`, and integer `D ≥ 1`,
`z ^ (-(1 : ℝ) / D) < b ↔ 1 < b ^ D * z`. -/
theorem alg_cert_strict_threshold {z b : ℝ} {D : ℕ} (hz : 0 < z) (hb : 0 < b) (hD : 1 ≤ D) :
    z ^ (-(1 : ℝ) / (D : ℝ)) < b ↔ 1 < b ^ D * z := by
  have hDpos : (0 : ℝ) < D := Nat.cast_pos.2 (by omega)
  rw [← Real.log_lt_log_iff (Real.rpow_pos_of_pos hz _) hb,
    ← Real.log_lt_log_iff zero_lt_one (mul_pos (pow_pos hb D) hz),
    Real.log_rpow hz, Real.log_one, Real.log_mul (ne_of_gt (pow_pos hb D)) (ne_of_gt hz),
    Real.log_pow]
  constructor <;> intro h
  · have hmul := mul_lt_mul_of_pos_left h hDpos
    have hcancel : (D : ℝ) * (-(1 : ℝ) / (D : ℝ) * Real.log z) = -Real.log z := by
      have hDne : (D : ℝ) ≠ 0 := ne_of_gt hDpos
      field_simp
    linarith
  · have hdiv := div_lt_div_of_pos_right (show -Real.log z < (D : ℝ) * Real.log b by linarith) hDpos
    have hDne : (D : ℝ) ≠ 0 := ne_of_gt hDpos
    have hlhs : -Real.log z / (D : ℝ) = -(1 : ℝ) / (D : ℝ) * Real.log z := by field_simp
    have hrhs : (D : ℝ) * Real.log b / (D : ℝ) = Real.log b := by field_simp
    linarith

/-- **Proposition 9.5 (Full KKT global concave optimality for rational tree weights):**
Given a finite set of allowed labelings `s`, edge set `E`, nonnegative integer weights `k : E → ℕ`
with `D = ∑ e, k e ≥ 1`, edge projections `proj : E → α → β`, and a certificate `(μ, z)` with
`z > 0`, marginals `p e y = ∑ x ∈ s with proj e x = y, μ x`, `P x = ∏ e, (p e (proj e x))^(k e)`
satisfying `z ≤ P x` and `μ x * (P x - z) = 0` for all `x ∈ s`:
1. The weighted marginal entropy of `μ` equals `-(1 / D) * Real.log z`;
2. For EVERY probability law `ν` on `s` with marginals `q e y`,
   `∑ e, (k e / D) * shannonEntropy (q e) Finset.univ ≤ -(1 / D) * Real.log z`.
This machine-checks the full converse direction of Proposition 9.5 (that any polynomial witness
`(μ, z)` of Eq. (59) certifies `max_ν ∑ w_e H(q_e) = -(1 / D) log z`). -/
theorem alg_cert_entropy_optimality {α β E : Type*} [Fintype E] [Fintype β] [DecidableEq β]
    {s : Finset α} {k : E → ℕ} {proj : E → α → β} {μ : α → ℝ} {z : ℝ}
    (hz : 0 < z) (hDpos : 1 ≤ ∑ e : E, k e)
    (hμ0 : ∀ x ∈ s, 0 ≤ μ x) (hμsum : ∑ x ∈ s, μ x = 1)
    (hcert : let p : E → β → ℝ := fun e y => ∑ x ∈ s, if proj e x = y then μ x else 0
             let P : α → ℝ := fun x => ∏ e : E, (p e (proj e x)) ^ (k e)
             (∀ x ∈ s, z ≤ P x) ∧ (∀ x ∈ s, μ x * (P x - z) = 0)) :
    let D : ℝ := ((∑ e : E, k e : ℕ) : ℝ)
    let p : E → β → ℝ := fun e y => ∑ x ∈ s, if proj e x = y then μ x else 0
    (∑ e : E, ((k e : ℝ) / D) * shannonEntropy (p e) Finset.univ = -(1 / D) * Real.log z) ∧
    (∀ ν : α → ℝ, (∀ x ∈ s, 0 ≤ ν x) → (∑ x ∈ s, ν x = 1) →
      let q : E → β → ℝ := fun e y => ∑ x ∈ s, if proj e x = y then ν x else 0
      ∑ e : E, ((k e : ℝ) / D) * shannonEntropy (q e) Finset.univ ≤ -(1 / D) * Real.log z) := by
  intro D p
  set P : α → ℝ := fun x => ∏ e : E, (p e (proj e x)) ^ (k e)
  have hD_pos : 0 < D := Nat.cast_pos.2 (by omega)
  have hD_ne : D ≠ 0 := ne_of_gt hD_pos
  have hp0 : ∀ e y, 0 ≤ p e y := fun e y =>
    Finset.sum_nonneg (fun x hx => by split_ifs <;> [exact hμ0 x hx; exact le_rfl])
  -- Every `p e (proj e x)` with `k e > 0` and `x ∈ s` is strictly positive because `P x ≥ z > 0`.
  have hp_pos : ∀ x ∈ s, ∀ e : E, 0 < k e → 0 < p e (proj e x) := by
    intro x hx e hke
    by_contra hle
    have hzero : p e (proj e x) = 0 := le_antisymm (not_lt.1 hle) (hp0 e (proj e x))
    have hP0 : P x = 0 := by
      dsimp [P]
      apply Finset.prod_eq_zero (Finset.mem_univ e)
      rw [hzero, zero_pow (Nat.ne_of_gt hke)]
    have hzx := hcert.1 x hx
    linarith
  have hlogP : ∀ x ∈ s, Real.log (P x) = ∑ e : E, (k e : ℝ) * Real.log (p e (proj e x)) := by
    intro x hx
    dsimp [P]
    rw [Real.log_prod]
    · apply Finset.sum_congr rfl
      intro e _
      rw [Real.log_pow]
    · intro e _
      by_cases hke : k e = 0
      · simp [hke]
      · exact ne_of_gt (pow_pos (hp_pos x hx e (Nat.pos_of_ne_zero hke)) (k e))
  have hmarg_pull : ∀ (ν : α → ℝ) (e : E) (f : β → ℝ),
      ∑ x ∈ s, ν x * f (proj e x) =
        ∑ y : β, (∑ x ∈ s, if proj e x = y then ν x else 0) * f y := by
    intro ν e f
    have hstep : ∀ x ∈ s, ν x * f (proj e x) =
        ∑ y : β, (if proj e x = y then ν x else 0) * f y := by
      intro x _
      rw [Finset.sum_eq_single (proj e x)]
      · simp
      · intro y _ hy
        simp [Ne.symm hy]
      · intro hy; exact absurd (Finset.mem_univ (proj e x)) hy
    rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y _
    rw [Finset.sum_mul]
  have hkkt := kkt_algebraic_certificate hz hμsum hcert.1 hcert.2
  have hmu_ent : ∑ e : E, (k e : ℝ) * shannonEntropy (p e) Finset.univ = -Real.log z := by
    have hsum_log : ∑ x ∈ s, μ x * Real.log (P x) =
        ∑ e : E, (k e : ℝ) * (∑ y : β, p e y * Real.log (p e y)) := by
      calc
        ∑ x ∈ s, μ x * Real.log (P x)
            = ∑ x ∈ s, μ x * ∑ e : E, (k e : ℝ) * Real.log (p e (proj e x)) :=
              Finset.sum_congr rfl (fun x hx => by rw [hlogP x hx])
        _ = ∑ x ∈ s, ∑ e : E, (k e : ℝ) * (μ x * Real.log (p e (proj e x))) := by
              apply Finset.sum_congr rfl
              intro x _
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro e _
              ring
        _ = ∑ e : E, (k e : ℝ) * ∑ x ∈ s, μ x * Real.log (p e (proj e x)) := by
              rw [Finset.sum_comm]
              apply Finset.sum_congr rfl
              intro e _
              rw [Finset.mul_sum]
        _ = ∑ e : E, (k e : ℝ) * (∑ y : β, p e y * Real.log (p e y)) := by
              apply Finset.sum_congr rfl
              intro e _
              rw [hmarg_pull μ e (fun y => Real.log (p e y))]
    have hneg : ∑ e : E, (k e : ℝ) * shannonEntropy (p e) Finset.univ =
        - ∑ e : E, (k e : ℝ) * (∑ y : β, p e y * Real.log (p e y)) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro e _
      unfold shannonEntropy Real.negMulLog
      simp only [neg_mul, Finset.sum_neg_distrib, mul_neg]
    rw [hneg, ← hsum_log, hkkt.2.1]
  constructor
  · calc
      ∑ e : E, ((k e : ℝ) / D) * shannonEntropy (p e) Finset.univ
          = (1 / D) * ∑ e : E, (k e : ℝ) * shannonEntropy (p e) Finset.univ := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro e _
            ring
      _ = (1 / D) * (-Real.log z) := by rw [hmu_ent]
      _ = -(1 / D) * Real.log z := by ring
  · intro ν hν0 hνsum q
    have hq0 : ∀ e y, 0 ≤ q e y := fun e y =>
      Finset.sum_nonneg (fun x hx => by split_ifs <;> [exact hν0 x hx; exact le_rfl])
    have hq_sum : ∀ e, ∑ y : β, q e y = 1 := by
      intro e
      have := hmarg_pull ν e (fun _ => (1 : ℝ))
      simp only [mul_one] at this
      rw [← this, hνsum]
    have hp_sum : ∀ e, ∑ y : β, p e y = 1 := by
      intro e
      have := hmarg_pull μ e (fun _ => (1 : ℝ))
      simp only [mul_one] at this
      rw [← this, hμsum]
    -- Gibbs inequality for every edge `e` with `k e > 0`: `H(q e) ≤ -∑ y, q e y * log (p e y)`.
    have hgibbs : ∀ e : E, 0 < k e →
        shannonEntropy (q e) Finset.univ ≤ - ∑ y : β, q e y * Real.log (p e y) := by
      intro e hke
      -- For every `y`, `negMulLog (q e y) + q e y * log (p e y) ≤ p e y - q e y`.
      have hterm : ∀ y : β,
          Real.negMulLog (q e y) + q e y * Real.log (p e y) ≤ p e y - q e y := by
        intro y
        by_cases hqy : q e y = 0
        · simp only [hqy, Real.negMulLog_zero, zero_mul, add_zero, sub_zero]
          exact hp0 e y
        · have hqy_pos : 0 < q e y := lt_of_le_of_ne (hq0 e y) (Ne.symm hqy)
          -- Since `q e y > 0`, some `x ∈ s` has `proj e x = y`, so `p e y > 0`!
          have hex : ∃ x ∈ s, proj e x = y := by
            by_contra hno
            push Not at hno
            have : q e y = 0 := Finset.sum_eq_zero (fun x hx => by simp [hno x hx])
            exact hqy this
          rcases hex with ⟨x, hx, rfl⟩
          have hpy_pos : 0 < p e (proj e x) := hp_pos x hx e hke
          have hlog := Real.log_le_sub_one_of_pos (div_pos hpy_pos hqy_pos)
          rw [Real.log_div (ne_of_gt hpy_pos) (ne_of_gt hqy_pos)] at hlog
          have hmul := mul_le_mul_of_nonneg_left hlog hqy_pos.le
          have hsimp : q e (proj e x) * (p e (proj e x) / q e (proj e x) - 1) =
              p e (proj e x) - q e (proj e x) := by field_simp
          rw [hsimp] at hmul
          unfold Real.negMulLog
          linarith
      have hsum_le :
          ∑ y : β, (Real.negMulLog (q e y) + q e y * Real.log (p e y)) ≤
            ∑ y : β, (p e y - q e y) := Finset.sum_le_sum (fun y _ => hterm y)
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hp_sum e, hq_sum e, sub_self] at hsum_le
      unfold shannonEntropy
      linarith
    have hweighted :
        ∑ e : E, (k e : ℝ) * shannonEntropy (q e) Finset.univ ≤
          - ∑ x ∈ s, ν x * Real.log (P x) := by
      have h1 : ∑ e : E, (k e : ℝ) * shannonEntropy (q e) Finset.univ ≤
          ∑ e : E, (k e : ℝ) * (- ∑ y : β, q e y * Real.log (p e y)) := by
        apply Finset.sum_le_sum
        intro e _
        by_cases hke : k e = 0
        · simp [hke]
        · exact mul_le_mul_of_nonneg_left (hgibbs e (Nat.pos_of_ne_zero hke)) (Nat.cast_nonneg _)
      have h2 : ∑ e : E, (k e : ℝ) * (- ∑ y : β, q e y * Real.log (p e y)) =
          - ∑ x ∈ s, ν x * Real.log (P x) := by
        calc
          ∑ e : E, (k e : ℝ) * (- ∑ y : β, q e y * Real.log (p e y))
              = - ∑ e : E, (k e : ℝ) * (∑ y : β, q e y * Real.log (p e y)) := by
                rw [← Finset.sum_neg_distrib]
                apply Finset.sum_congr rfl; intro e _; ring
          _ = - ∑ e : E, (k e : ℝ) * ∑ x ∈ s, ν x * Real.log (p e (proj e x)) := by
                congr 1; apply Finset.sum_congr rfl; intro e _
                rw [hmarg_pull ν e (fun y => Real.log (p e y))]
          _ = - ∑ x ∈ s, ν x * ∑ e : E, (k e : ℝ) * Real.log (p e (proj e x)) := by
                congr 1
                simp_rw [Finset.mul_sum]
                rw [Finset.sum_comm]
                apply Finset.sum_congr rfl
                intro x _
                apply Finset.sum_congr rfl
                intro e _; ring
          _ = - ∑ x ∈ s, ν x * Real.log (P x) := by
                congr 1; apply Finset.sum_congr rfl; intro x hx; rw [hlogP x hx]
      linarith
    have hnu_log := (hkkt.2.2 ν hν0 hνsum).2
    calc
      ∑ e : E, ((k e : ℝ) / D) * shannonEntropy (q e) Finset.univ
          = (1 / D) * ∑ e : E, (k e : ℝ) * shannonEntropy (q e) Finset.univ := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro e _; ring
      _ ≤ (1 / D) * (- ∑ x ∈ s, ν x * Real.log (P x)) :=
            mul_le_mul_of_nonneg_left hweighted (by positivity)
      _ ≤ (1 / D) * (- Real.log z) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = -(1 / D) * Real.log z := by ring

end KazhdanPolishchukPartitionRank
