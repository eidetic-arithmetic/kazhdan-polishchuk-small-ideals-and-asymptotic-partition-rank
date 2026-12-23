# Approximate partition rank

**Research drafts — 13 December 2026.** Research drafts for the Jason Gray mathematics programme, as credited in the source.

This sequel treats ordinary Hilbert-space squared approximation error of a unit tensor over fixed finite-dimensional complex Hilbert spaces. It is distinct from the exact exponential-rate theorem in the parent paper.

## Papers

- [The fluctuation law for approximate partition rank (PDF)](error-fluctuations.pdf) · [source](error-fluctuations.tex). For the family of all cuts or a nonempty laminar family, the proposed manuscript theorem expresses the second-order logarithmic rank scale at fixed squared error via the quantile of the minimum of a correlated Gaussian indexed by entropy-minimizing cuts. It states the pointwise error limit at continuity points and addresses singular covariance and the quantile formula. A four-cycle of nonmaximally entangled pairs gives a square-root-exponential separation between unrestricted rank and the best single tree.
- [Error and success exponents for partition rank (PDF)](error-exponents.pdf) · [source](error-exponents.tex). This companion separates the exponent of squared overlap from the exponent of squared approximation error: a single cut controls the former, a tree the latter in the stated range below the exact asymptotic rate; the exact endpoint is excluded from the general error-exponent statement.

Principal research proof inputs, supplied in their original editions:

- [Adaptive contractions and partition rank (PDF)](proof-inputs/adaptive-contractions.pdf) · [source](proof-inputs/adaptive-contractions.tex).
- [Asymptotic partition rank is attained on a tree (PDF)](proof-inputs/tree-selection.pdf) · [source](proof-inputs/tree-selection.tex).
- [The price of a tensor on a tree (PDF)](proof-inputs/tree-prices.pdf) · [source](proof-inputs/tree-prices.tex).

The parent paper's [Theorems E–F](../../papers/kazhdan-polishchuk-small-ideals-and-partition-rank/Kazhdan-Polishchuk-Linear-Small-Ideals-and-Asymptotic-Partition-Rank.tex) concern the exact exponential-rate tree comparison, not the fluctuation laws here. The manuscripts are written research proofs not independently specialist-reviewed or Lean-formalized as part of this release. The references to earlier draft sources in the original TeX are preserved; the three principal proof inputs above are included, but not every historical cross-reference or private source note. No claim of unconditional correctness or priority follows merely from archiving. Source snapshot `5a0e2c706b2da6f1413477364ae533e7dff721fe`. 
