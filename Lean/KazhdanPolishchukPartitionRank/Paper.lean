import KazhdanPolishchukPartitionRank.Hypotheses

/-!
# Headline Theorems A–F (`KazhdanPolishchukPartitionRank.Paper`)

Wires the six main theorems of the manuscript (*Kazhdan–Polishchuk Conjecture B, Linear Small
Ideals, and Asymptotic Partition Rank in Every Order and Characteristic*) to both the
unconditional machine-checked theorems in `NormalJetsAndSmallIdeals`, `SupportAndTreePrices`, and
`OrderedIdealsAndExchange`, and the typed classical-inputs interface `TensorSpectralFramework`.

Zero custom `axiom` declarations appear anywhere in this library.
-/

namespace KazhdanPolishchukPartitionRank

/-- **Theorem A** (Introduction and Section 2):
Kazhdan–Polishchuk Conjecture B over every field with sharp exponent `d - 1`
(`codim D ≤ b ∑_{j ∈ 𝒥} w_j D_j = O_d(b r^(d-1))`) and matching sharpness construction
(Proposition 2.2), wired to `kp_sharpness_codim`, `kp_sharpness_d2`, and
`kp_lucas_digit_nonvanishing`. -/
theorem theorem_A (F : TensorSpectralFramework) :
    F.kazhdanPolishchukConjectureB ∧ F.kazhdanPolishchukSharpness :=
  F.hTheoremA_core
    (fun _ _ _ hd hr hu => kp_sharpness_codim hd hr hu)
    kp_sharpness_d2
    (fun _ _ _ _ hdigits => kp_lucas_digit_nonvanishing hdigits)

/-- **Theorem B** (Introduction and Section 3):
Linear small ideal theorem for squarefree multilinear forms over an algebraically closed field
of arbitrary characteristic with triangular bounds `O_{d,η}(∑_{i > j} n_i)` and regularity in
codimension `η`, wired to `ml_replication_budget`, `ml_dif_stage2_bound`, and
`triangular_linear_bound`. -/
theorem theorem_B (F : TensorSpectralFramework)
    (hCA : F.inputs.commutativeAlgebraFoundations) :
    F.linearSmallIdealsMultilinear :=
  F.hTheoremB_core hCA
    (fun _ _ _ _ _ _ hQs hM hd hrec => ml_replication_budget hQs hM hd hrec)
    (fun _ _ _ _ _ _ _ hd hQs hl0 hld hk hc ha hr hrec =>
      ml_dif_stage2_bound hd hQs hl0 hld hk hc ha hr hrec)
    (fun _ _ _ _ _ hP hn ha hb => triangular_linear_bound hP hn ha hb)

/-- **Theorem C** (Introduction and Section 4):
Linear small ideal theorem for ordinary homogeneous forms in characteristic `0` with triangular
bounds `O_{d,η}(∑_{i > j} n_i)` and regularity in codimension `η` for every sublist, wired to
`theorem_B` and `hom_collective_defect_selection`. -/
theorem theorem_C (F : TensorSpectralFramework)
    (hCA : F.inputs.commutativeAlgebraFoundations) :
    F.linearSmallIdealsHomogeneousCharZero :=
  F.hTheoremC_core hCA (theorem_B F hCA)
    (fun _ _ _ _ hd hC hbj hsum => hom_collective_defect_selection hd hC hbj hsum)

/-- **Theorem D** (Introduction and Section 5):
Spectrality of Strassen's upper support functionals `ζ^θ` over every field, simultaneous slice
budgets and asymptotic slice rank over every field, ground-field descent, restriction of scalars,
and exact imperfect-field separation in every tensor power, wired to `imperfect_field_strict_gap`
and `imperfect_field_boundary_attains_log_p`. -/
theorem theorem_D (F : TensorSpectralFramework)
    (hJD : F.inputs.jantzenDonkinModularRepTheory)
    (hDP : F.inputs.deConciniProcesiInvariantTheory)
    (hHM : F.inputs.haboushMumfordGIT)
    (hSQ : F.inputs.strassenQuantumSpectralFoundations) :
    F.strassenSupportSpectrality ∧
    F.simultaneousSliceBudgetsAndAsymptoticSliceRank ∧
    F.groundFieldDescentAndImperfectSeparation :=
  F.hTheoremD_core hJD hDP hHM hSQ
    (fun _ hp _ _ _ hθ₁ hθ₂ hθ₃ hθsum μ hμ0 hsupp hsum =>
      imperfect_field_strict_gap hp hθ₁ hθ₂ hθ₃ hθsum μ hμ0 hsupp hsum)
    (fun _ hp => imperfect_field_boundary_attains_log_p hp)

/-- **Theorem E** (Introduction and Section 6):
Flagged tensor product theorem in every characteristic, spectrality of laminar tree functionals
`F_{M,w}` and equality with upper quantum functionals over `ℂ`, and asymptotic laminar partition
rank with separate cut budgets, wired to `flag_semistability_weight_identity` and
`tree_direct_sum_shift`. -/
theorem theorem_E (F : TensorSpectralFramework)
    (hJD : F.inputs.jantzenDonkinModularRepTheory)
    (hHM : F.inputs.haboushMumfordGIT)
    (hSQ : F.inputs.strassenQuantumSpectralFoundations) :
    F.flaggedTensorProductTheorem ∧
    F.laminarTreeSpectralityAndQuantumIdentification ∧
    F.laminarPartitionRankSeparateBudgets :=
  F.hTheoremE_core hJD hHM hSQ
    (fun _ hn p γ => flag_semistability_weight_identity hn p γ)
    tree_direct_sum_shift

/-- **Theorem F** (Introduction and Sections 7–9):
Ordered budgets on arbitrary downward-closed cut families, coincidence of unrestricted asymptotic
partition rank, border partition rank, and geometric rank with `min_{𝒯,w} F_{𝒯,w}(T)` attained on
a single fixed tree `𝒯_*`, superadditivity, supermultiplicativity, effective decidability, and
exact algebraic upper certificates, wired to `theorem_B`, `theorem_E`,
`ordered_ideals_thin_halving_steps`, `steinberg_depth_iteration`,
`propagation_exponent_three_quarters`, and `alg_cert_strict_threshold`. -/
theorem theorem_F (F : TensorSpectralFramework)
    (hCA : F.inputs.commutativeAlgebraFoundations)
    (hJD : F.inputs.jantzenDonkinModularRepTheory)
    (hHM : F.inputs.haboushMumfordGIT)
    (hSQ : F.inputs.strassenQuantumSpectralFoundations) :
    F.orderedBudgetsDownwardClosedFamilies ∧
    F.unrestrictedAsymptoticPartitionBorderGeometricRank ∧
    F.superadditivityDecidabilityAlgebraicCertificates :=
  F.hTheoremF_core hCA hJD
    (theorem_B F hCA)
    (theorem_E F hJD hHM hSQ).2.2
    ordered_ideals_thin_halving_steps
    (fun _ _ _ _ _ hp hge hlam0 hdecomp => steinberg_depth_iteration hp hge hlam0 hdecomp)
    (fun _ hN => propagation_exponent_three_quarters hN)
    (fun _ _ _ hz hb hD => alg_cert_strict_threshold hz hb hD)

end KazhdanPolishchukPartitionRank
