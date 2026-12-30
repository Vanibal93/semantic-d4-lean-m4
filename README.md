# Semantic D4 · M1 through M4

This Lean 4.37.1 project verifies Theorem 1 and Corollary 1 of *A sharp bottom fan-in threshold for semantic depth-four polynomial calculus on random CNFs*, v2, 29 December 2026. The proof uses Mathlib v4.37.1. The matching local build and transitive axiom checks passed. Hosted CI is pending.

## The public statements

Import `SemanticD4` and open `SemanticD4Core.D4`. The entry points are `main_random_lcnf` and `random_3cnf_w2`. The final examples in `CheckAxioms.lean` independently type-check the statements with the probability event and density cutoff expanded.

For each integer ℓ ≥ 3 and fixed real α > log(2) / (−log(1 − 2^(−ℓ))), there exists c > 0 such that the probability of the following joint event tends to one as n tends to infinity. The CNF is unsatisfiable and every semantic refutation of bottom fan-in ℓ−1 has at least 2^(cn) distinct nonzero top products. Every accounting of the roots of the displayed circuits has at least that many roots. The specialization uses ℓ = 3, bottom fan-in two, and α > log(2) / log(8/7).

The order of quantifiers fixes c before n, the sample and all refutations. `chance` uses uniform finite counting. A `Draw` is a set of ℓ variables with a Boolean sign on each of them. A `Panel` is a function from the clause indices to these draws, so ordered samples include repetitions. At n < ℓ there may be no samples. All estimates using a probability law prove positivity of the sample size where needed. The limit is unaffected by this finite prefix.

## Proof map

All module paths in the table are under `SemanticD4/` except `SemanticD4Core.lean`.

| Manuscript | Principal results | Modules |
|---|---|---|
| Definition 1 and Lemma 1 | `IsPseudoReduction`, `degree_soundness`, `positive_rank_soundness`, `semantic_identity` | Algebra |
| Proposition 1 | `small_supports`, `coherence`, `ordinary_cnf_pseudo_reduction`, `empty_support_independent` | Supports, Normal, Clauses, Coherence, Expansion |
| Lemmas 2 and 3 | `hilbert_ratio_mono`, `product_approximator`, `product_approximator_factored`, `error_estimate` | SemanticD4Core.lean, Estimate |
| Proposition 2 and the fixed-monomial bound | `odd_multiplicity`, `size_from_rank`, `cnf_size_from_safe` | Rank, Expansion |
| Section 3, first moments | `draw_card`, `single_sat`, `fixed_inside`, `expansion_failure_bound`, `unsat_and_expansion` | Sampling, Neighborhood, Limit |
| Section 3, connected sets | `connected_witness_reduction`, `avg_independent`, `joined_parent`, `mean_bound`, `variance_bound`, `count_failure` | Witness, Average, Trees, Moments |
| Section 3, high probability events | `E2`, `E3`, `E4`, `census_whp` | Counts, Tail, Typical |
| Section 4 | `harris_decreasing_prod`, `monotone_prefix_extraction`, `connected_harris`, `safe_fraction`, `risk_bound` | Harris, Prefix, Witness, Risk |
| Section 5 | `cnf_size_from_risk`, `choose_tuning`, `eventual_budget`, `score_exponential`, `main_random_lcnf`, `random_3cnf_w2` | Witness, Typical, Growth, Main |
| Non-vacuity | `admits_display`, `root_accounting_exists`, `unsat_has_refutation` | Semantics |

## Statement fidelity

The original M1 file remains a byte-for-byte prefix of the M4 copy. Its public `product_approximator` gives the approximant, degree, fixing identity and rank bound. Its original statement omits the explicit factor witnesses of Lemma 3. M4 appends `product_approximator_factored` in that same module to access the private averaging lemmas. It proves the factorization with every q in the stated span and includes the empty product. The earlier declarations and all M2–M3 modules remain unchanged.

`Refutation` permits arbitrary sound binary consequences on Boolean zeros, a repeated premise, reuse of lines, zero validities and repeated products. The list sum implements addition in characteristic two. `topCount` counts each distinct nonzero product function across the entire proof, including functions that cancel on a particular line. A `RootAccounting` enumerates evaluations with coverage of every top product occurrence. A circuit with sharing supplies this data by enumerating its distinct rooted subcircuits. The formalization abstracts away the internal gate graph. Its exponential inequality for `topCount` is independent of the enumeration. The non-vacuity results assert existence and make no efficiency claim.

## Proof choices

- For small neighborhoods, one can enlarge a deficient neighborhood to a fixed cardinality. An integer exponent deficit gives an explicit summable bound.
- Rooted parent maps give an upper bound of j^j maps. This suffices for the stated n R^j estimate. The sharper intermediate Cayley count is unnecessary. The variance uses disjoint-coordinate resampling and a three-state encoding of overlapping pairs.
- The short-cycle count includes all sets meeting the neighborhood deficit test, even disconnected ones. The tail uses the cutoff ⌈log₂(log n)⌉ and the same weight base 2R as v2.
- Harris follows from the finite four-functions inequality on the subset lattice. Membership indicators identify these subsets with the Boolean cube. Local LYM proves monotonicity between adjacent levels. The finite tail calculation uses Markov on 2^(−Y).
- Writing p = t⁴ keeps the boundary exponents integral. `loss_exact` checks the coefficient 17·2^(ℓ−3)·α. `eventual_budget` retains the extra degree for multilinearization. Normalized floors converge to the chosen rates, giving the advertised positive exponential constant.

## Reproduction

With Git and Elan available, run these commands in the extracted root.

```bash
set -euo pipefail
lake exe cache get
lake build
lake env lean CheckAxioms.lean | tee actual-axioms.txt
diff -u Axioms.txt actual-axioms.txt
```

The workflow fetches the cache selectively by imported Mathlib module. It runs on pushes to main and on manual dispatch. The local builds used the official Lean release, matching sources via local Lake path overrides and cached Mathlib dependencies. The distributable uses the pinned Git manifest and contains no local paths or compiled dependencies.

`CheckAxioms.lean` checks 46 inherited and 143 new declarations. Each of the 189 printed lists contains exactly `propext`, `Classical.choice` and `Quot.sound`. The script also enforces the allowlist by transitive Lean names.

## Input SHA-256 values

- M2–M3 ZIP — `b5c551637c5c064c34963bcfc17b54c7695d13c119dbf42f306ad4bf7706542f`
- Original M1 source — `98f14315832f1468c4e908f5527a2cfedc56c215764c82eeaf6f2116b3df4ecd`
- Manuscript v2 TeX — `31ca2b8ea34d482e467f2b0648aa51ab4c0239a333d557317a375ccf3efc758e`
