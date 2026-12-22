# Quantitative relations between sparse domination, matrix weights and Bloom commutator bounds on finite dyadic systems

Lean 4 formalisation (Lean v4.36.0, Mathlib v4.36.0) accompanying the paper
`paper/sparse_matrix_weights_and_bloom_commutators.pdf` by Dmitry Serikov.

## Setting

A finite set `X` with a positive measure `σ`, a nested sequence of partitions from the trivial one to the partition
into points, a doubling constant `D`, and a bilinear form `Λ(f,g) = ∑ L(x,y) f(x) g(y)`. The
constant `[w]` is the dyadic `A₂` constant with respect to the cells of this sequence, and `[W]` is its matrix analogue. The exponent is `p = 2`.

## Results

* **Scalar to matrix weights** (`matrixBound_of_scalarBound`). If `Λ` is bounded on `L²(w)` by `φ([w])`, then it is
  bounded on `L²(W)`, for `n × n` weights with `[W] ≤ K`, by `155648 n² D K^(3/2) φ(16 (8DK+1)²)`.
* **Equivalence** (`domination_tfae`). Uniformly over families of systems with a common doubling constant and a bound for
  the diagonal of `L`, the following are equivalent, with explicit constants in each step: scalar weighted bounds;
  local domination by sparse forms of every order `t > 1`; matrix weighted bounds for all sizes; two-weight bounds of
  Bloom type for the first commutator; one-weight bounds for the commutators of a fixed order `m ≥ 1` with indicators.
* **Iterated commutators** (`bloom_iterated`). For forms locally dominated by sparse forms of order one, a two-weight bound for
  the commutator of order `m` with the factor `([μ][λ])^((m+1)/2)`; the oscillation of the symbol is measured by
  `(μ/λ)^(1/(2m))`.
* **Sharpness** (`bloom_sharp`). A finite example in which, for equal weights, the power `m + 1` is attained.

## Relation to earlier work

The qualitative relations on `ℝ^d` between weighted bounds, sparse domination, matrix weighted bounds and Bloom bounds
for commutators are due to A. Laukkarinen and E. Lorist, *Sparse domination implies convex body domination*
(arXiv:2608.24802, whose second version announces joint work with S. Pott and D. Rule) and to J. Isralowitz, S. Pott
and S. Treil, J. Lond. Math. Soc. 106 (2022), Lemma 1.3 (the implication from matrix weighted bounds to Bloom bounds).
Matrix weighted bounds with power `3/2` are due to Nazarov–Petermichl–Treil–Volberg (2017), and iterated Bloom bounds
with power `(m+1)/2` to Lerner–Ombrosi–Rivera-Ríos (2017, 2019). This repository proves these implications with
explicit constants on one finite dyadic system and formalises the proofs in Lean 4.

## Scope and related formalisations

Every theorem, proposition and lemma of the paper is formalised in Lean 4 using Mathlib only; the remarks are not.
Not covered: operators on `ℝ^d`, exponents `p ≠ 2`, and commutators of order `m ≥ 2` with general symbols in the
equivalence. On `ℝ^d` with Lebesgue measure, `google-deepmind/formal-papers` (tag `v4.36.0`) formalises scalar sparse
domination, the sparse-operator `A₂` bound and the Fujii–Wilson reverse Hölder inequality; Tau Ceti (revision
`a6aa384`, 22 December 2026) contains dyadic maximal functions and Calderón–Zygmund decompositions.

## Modules

| Module | Content |
|---|---|
| `Filtration` | nested partitions, averages, Hölder's inequality, doubling |
| `Maximal` | maximal functions, `L^p` bound, the Coifman–Rochberg estimate, reverse Hölder inequality |
| `Stopping` | Carleson and sparse families, stopping families and their packing |
| `Domination` | local sparse domination, random signs, domination of kernels |
| `ScalarWeights` | scalar `A₂` weights, weighted bounds imply sparse domination, linear bound for sparse forms |
| `MatrixWeights` | matrix `A₂` weights, matrix weighted bounds |
| `Commutators` | iterated commutators, oscillation estimates, two-weight bounds |
| `Bloom` | the block weight, commutators with indicators, averaging over subsets |
| `Equivalence` | the equivalence theorem |
| `Sharpness` | the extremal example |

## Build

```
lake exe cache get
lake build
lake env lean AxiomAudit.lean
```

`AxiomAudit.lean` prints the axioms for all 202 declarations (only `propext`, `Classical.choice` and `Quot.sound`).

`python3 scripts/declaration_inventory.py` compares, by name, the declarations of the compiled environment (listed by
`scripts/EnvironmentInventory.lean`) with `AxiomAudit.lean` and with the names annotated in the paper.

`python3 scripts/verify_sparse_matrix_bloom.py`, run in `scripts/`, needs numpy. It tests the identities and the constants
of the paper on random finite systems and writes `scripts/sparse_matrix_bloom_verification.json`. These are floating-point
checks and are not part of any proof.

## License

Apache-2.0.
