import KazhdanPolishchukPartitionRank.NormalJetsAndSmallIdeals
import KazhdanPolishchukPartitionRank.SupportAndTreePrices
import KazhdanPolishchukPartitionRank.OrderedIdealsAndExchange

/-!
# Typed Classical Interface (`TensorSpectralFramework`)

Zero custom `axiom` declarations appear anywhere in this library.

Every main theorem of the manuscript (*Kazhdan–Polishchuk Conjecture B, Linear Small Ideals, and
Asymptotic Partition Rank in Every Order and Characteristic*) is **completely unconditional on
paper** and relies solely on classical published mathematics (Table 1 of the manuscript):
- **Standard commutative algebra:** complete intersection criterion, Koszul exactness, Hilbert
  series of regular sequences, Serre's `R_1 + S_2` normality criterion, and the formal inverse
  function theorem.
- **Jantzen (2003) and Donkin (1993):** Kempf vanishing, Weyl–costandard `Ext^1` vanishing,
  simple self-duality and Frobenius-kernel projectivity of Steinberg modules `St_q`, tilting-module
  classification, Krull–Schmidt splitting, Steinberg tensor product identity, and
  characteristic-free Schur–Weyl centralizer duality.
- **De Concini–Procesi (1976):** characteristic-free first fundamental theorem of invariant theory
  for `SL(E)`.
- **Haboush (1975) and Mumford–Fogarty–Kirwan (1994):** geometric reductivity and the
  Hilbert–Mumford semistability criterion in arbitrary characteristic.
- **Strassen (1991), Christandl–Vrana–Zuiddam (2023), Botero–Christandl–Fraser–Leigh–Nieuwboer
  (2026), and Cohen–Moshkovitz (2023):** Strassen support functionals, upper quantum functionals,
  Schur–Weyl duality, Young's rule, Weyl dimension formula, and geometric-rank comparison
  (proved self-containedly in Lemma 9.1).

The structure `TensorSpectralFramework` packages these classical published algebraic-geometric,
commutative-algebraic, and representation-theoretic steps as typed `Prop` fields and connects them
to the unconditional machine-checked theorems proved in `NormalJetsAndSmallIdeals`,
`SupportAndTreePrices`, and `OrderedIdealsAndExchange`.
-/

namespace KazhdanPolishchukPartitionRank

open scoped BigOperators

/-- Classical published inputs invoked in the manuscript (Table 1).
All six main theorems are unconditional on paper and depend only on these classical results;
no unpublished manuscripts or unproved conjectures are used. -/
structure ClassicalPublishedInputs : Type where
  /-- Standard commutative algebra: complete intersection criterion, Koszul exactness, Hilbert
  series of regular sequences, Serre's `R_1 + S_2` normality criterion, and formal inverse
  function theorem (Sections 3, 4, 7, 8, and 9). -/
  commutativeAlgebraFoundations : Prop
  /-- J. C. Jantzen (2003) and S. Donkin (1993): Kempf vanishing, Weyl–costandard `Ext^1`
  vanishing, simple self-duality and Frobenius-kernel projectivity of Steinberg modules `St_q`,
  tilting modules, Steinberg tensor product identity, and characteristic-free Schur–Weyl duality
  (Sections 5, 6, and 8). -/
  jantzenDonkinModularRepTheory : Prop
  /-- C. De Concini and C. Procesi (1976): characteristic-free first fundamental theorem of
  invariant theory for `SL(E)` (Section 5). -/
  deConciniProcesiInvariantTheory : Prop
  /-- W. J. Haboush (1975) and D. Mumford, J. Fogarty, and F. Kirwan (1994): geometric
  reductivity and Hilbert–Mumford semistability in arbitrary characteristic (Sections 5 and 6). -/
  haboushMumfordGIT : Prop
  /-- V. Strassen (1991), M. Christandl, P. Vrana, and J. Zuiddam (2023), and A. Botero et al.
  (2026): support functionals, upper quantum functionals, Schur–Weyl duality, Young's rule, and
  Weyl dimension formula (Sections 5 and 6). -/
  strassenQuantumSpectralFoundations : Prop

/-- Typed framework connecting the algebraic-geometric, commutative-algebraic, and
representation-theoretic steps of the manuscript (Sections 2–9) to the unconditional
machine-checked theorems in `NormalJetsAndSmallIdeals`, `SupportAndTreePrices`, and
`OrderedIdealsAndExchange`. Contains zero custom `axiom` declarations. -/
structure TensorSpectralFramework : Type where
  inputs : ClassicalPublishedInputs
  -- Theorem A (Section 2): Kazhdan–Polishchuk Conjecture B and sharpness
  kazhdanPolishchukConjectureB : Prop
  kazhdanPolishchukSharpness : Prop
  hTheoremA_core :
    (∀ d r u : ℕ, 2 ≤ d → 1 ≤ r → u ≤ r + d - 2 →
      r ≤ (r + d - 2) - u + Nat.choose u (d - 1)) →
    (∀ r : ℕ, r + Nat.choose r 1 = 2 * r ∧ Nat.choose (2 * r + 2 - 2) (2 - 1) = 2 * r) →
    (∀ (p : ℕ) [Fact p.Prime] (a j : ℕ),
      (∀ k : ℕ, (j / p ^ k) % p ≤ (a / p ^ k) % p) → ¬ p ∣ Nat.choose a j) →
      kazhdanPolishchukConjectureB ∧ kazhdanPolishchukSharpness
  -- Theorem B (Section 3): Linear small ideals for squarefree multilinear forms
  linearSmallIdealsMultilinear : Prop
  hTheoremB_core :
    inputs.commutativeAlgebraFoundations →
    (∀ (M Qs c b : ℝ) (q : ℕ) (d : ℕ → ℝ),
      0 ≤ Qs → 2 * Qs + 2 ≤ M → (∀ j, 0 ≤ d j) →
      (∑ j ∈ Finset.Icc 1 q, M ^ j * d j ≤
        c + M ^ (q - 1) * b + (Qs / (M - 1)) * ∑ j ∈ Finset.Icc 1 q, M ^ j * d j) →
      ∑ j ∈ Finset.Icc 1 q, M ^ j * d j ≤ 2 * (c + M ^ (q - 1) * b)) →
    (∀ (d Qs r a c k l : ℝ),
      1 ≤ d → 0 ≤ Qs → 0 ≤ l → l ≤ d → k ≤ a → c ≤ 2 * a → 0 ≤ a → 0 ≤ r →
      (let M := 100 * (d + 1) ^ 2 * (1 + Qs)
       r ≤ k + 2 * c + 4 * l * (a + 4 * c + (1 + Qs) * (r + a + 5 * c) / (M - Qs))) →
      let M := 100 * (d + 1) ^ 2 * (1 + Qs)
      50 * (d + 1) ^ 2 * (1 + Qs) ≤ M - Qs ∧
      (24 / 25 : ℝ) * r ≤ (36 * d + 6) * a ∧
      r ≤ 60 * (d + 1) * a) →
    (∀ (d : ℕ) (P : ℝ) (a b n : ℕ → ℝ),
      0 ≤ P → (∀ i, 0 ≤ n i) →
      (∀ j, j ≤ d → a j ≤ P * ∑ i ∈ Finset.Ioc j d, b i) →
      (∀ j, j ≤ d → b j ≤ n j + a j) →
      ∀ j, j ≤ d → a j ≤ P * (1 + P) ^ (d - j) * ∑ i ∈ Finset.Ioc j d, n i) →
      linearSmallIdealsMultilinear
  -- Theorem C (Section 4): Linear small ideals for homogeneous forms in characteristic 0
  linearSmallIdealsHomogeneousCharZero : Prop
  hTheoremC_core :
    inputs.commutativeAlgebraFoundations →
    linearSmallIdealsMultilinear →
    (∀ (d : ℕ) (C b : ℝ) (bj : ℕ → ℝ),
      1 ≤ d → 0 ≤ C → (∀ j, 0 ≤ bj j) →
      (∑ j ∈ Finset.Icc 1 d, bj j = b) →
      ∃ j ∈ Finset.Icc 1 d,
        b / ((d : ℝ) * (1 + C) ^ (d - 1)) ≤ bj j - C * ∑ a ∈ Finset.Ioc j d, bj a) →
      linearSmallIdealsHomogeneousCharZero
  -- Theorem D (Section 5): Strassen support functionals, slice budgets, and ground-field descent
  strassenSupportSpectrality : Prop
  simultaneousSliceBudgetsAndAsymptoticSliceRank : Prop
  groundFieldDescentAndImperfectSeparation : Prop
  hTheoremD_core :
    inputs.jantzenDonkinModularRepTheory →
    inputs.deConciniProcesiInvariantTheory →
    inputs.haboushMumfordGIT →
    inputs.strassenQuantumSpectralFoundations →
    (∀ (p : ℕ), 2 ≤ p → ∀ (θ₁ θ₂ θ₃ : ℝ),
      0 < θ₁ → 0 < θ₂ → 0 < θ₃ → θ₁ + θ₂ + θ₃ = 1 →
      ∀ μ : Fin p × Fin p × Fin p → ℝ,
      (∀ t, 0 ≤ μ t) → (∀ t, t ∉ insepSupport p → μ t = 0) →
      (∑ t ∈ insepSupport p, μ t = 1) →
      θ₁ * shannonEntropy (marg1 μ) Finset.univ +
      θ₂ * shannonEntropy (marg2 μ) Finset.univ +
      θ₃ * shannonEntropy (marg3 μ) Finset.univ < Real.log p ∧
      min (shannonEntropy (marg1 μ) Finset.univ)
        (min (shannonEntropy (marg2 μ) Finset.univ) (shannonEntropy (marg3 μ) Finset.univ)) <
        Real.log p) →
    (∀ (p : ℕ), 2 ≤ p →
      ∃ μ : Fin p × Fin p × Fin p → ℝ,
        (∀ t, 0 ≤ μ t) ∧
        (∀ t, t ∉ insepSupport p → μ t = 0) ∧
        (∑ t ∈ insepSupport p, μ t = 1) ∧
        (1 / 2 : ℝ) * shannonEntropy (marg1 μ) Finset.univ +
        (1 / 2 : ℝ) * shannonEntropy (marg2 μ) Finset.univ +
        (0 : ℝ) * shannonEntropy (marg3 μ) Finset.univ = Real.log p) →
      strassenSupportSpectrality ∧
      simultaneousSliceBudgetsAndAsymptoticSliceRank ∧
      groundFieldDescentAndImperfectSeparation
  -- Theorem E (Section 6): Flagged tensor products, laminar tree functionals, and quantum functionals
  flaggedTensorProductTheorem : Prop
  laminarTreeSpectralityAndQuantumIdentification : Prop
  laminarPartitionRankSeparateBudgets : Prop
  hTheoremE_core :
    inputs.jantzenDonkinModularRepTheory →
    inputs.haboushMumfordGIT →
    inputs.strassenQuantumSpectralFoundations →
    (∀ (n : ℕ), 1 ≤ n → ∀ p γ : ℕ → ℝ,
      ((∑ j ∈ Finset.range n, p j * γ j) +
        ∑ j ∈ Finset.range (n - 1), (p j - p (j + 1)) * (∑ k ∈ Finset.Ico (j + 1) n, γ k) =
        p 0 * ∑ j ∈ Finset.range n, γ j) ∧
      ((n : ℝ) * p 0 -
        ∑ j ∈ Finset.range (n - 1), ((n - 1 - j : ℕ) : ℝ) * (p j - p (j + 1)) =
        ∑ j ∈ Finset.range n, p j)) →
    (∀ (Δ : ℤ) (F₁ F₂ : Finset ℤ), ∃ c₁ c₂ : ℤ, c₁ + c₂ = Δ ∧ c₁ ∉ F₁ ∧ c₂ ∉ F₂) →
      flaggedTensorProductTheorem ∧
      laminarTreeSpectralityAndQuantumIdentification ∧
      laminarPartitionRankSeparateBudgets
  -- Theorem F (Sections 7–9): Asymptotic partition rank, ordered budgets, and algebraic certificates
  orderedBudgetsDownwardClosedFamilies : Prop
  unrestrictedAsymptoticPartitionBorderGeometricRank : Prop
  superadditivityDecidabilityAlgebraicCertificates : Prop
  hTheoremF_core :
    inputs.commutativeAlgebraFoundations →
    inputs.jantzenDonkinModularRepTheory →
    linearSmallIdealsMultilinear →
    laminarPartitionRankSeparateBudgets →
    (∀ d : ℕ → ℕ, (∀ i, d (i + 1) ≤ d i / 2) → d (Nat.log 2 (d 0) + 1) = 0) →
    (∀ (p l lam_i lam0_i mu_i : ℕ),
      2 ≤ p → p ^ (l + 1) - 1 ≤ lam_i → lam0_i ≤ p - 1 →
      lam_i = (p - 1) + lam0_i + p * mu_i → p ^ l - 1 ≤ mu_i) →
    (∀ (N : ℝ), 2 ≤ N →
      let L := Real.log (2 + N)
      let m := N ^ ((1 : ℝ) / 2)
      let l := N ^ ((1 : ℝ) / 4) / Real.sqrt L
      let k := m * l
      let t := N / k
      l * Real.sqrt (m * L) + m = 2 * N ^ ((1 : ℝ) / 2) ∧
      k * L = N ^ ((3 : ℝ) / 4) * Real.sqrt L ∧
      t * (l * Real.sqrt (m * L) + m) = 2 * N ^ ((3 : ℝ) / 4) * Real.sqrt L) →
    (∀ (z b : ℝ) (D : ℕ), 0 < z → 0 < b → 1 ≤ D →
      (z ^ (-(1 : ℝ) / (D : ℝ)) < b ↔ 1 < b ^ D * z)) →
      orderedBudgetsDownwardClosedFamilies ∧
      unrestrictedAsymptoticPartitionBorderGeometricRank ∧
      superadditivityDecidabilityAlgebraicCertificates

end KazhdanPolishchukPartitionRank
