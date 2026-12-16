# Lean formalization: the conductivity problem with imperfect bonding interfaces and finite internal conductivities

[![Build and axiom audit](https://github.com/zhuolunyang0629/RobinLean/actions/workflows/ci.yml/badge.svg)](https://github.com/zhuolunyang0629/RobinLean/actions/workflows/ci.yml)

This repository is a [Lean 4](https://lean-lang.org/) and [Mathlib](https://github.com/leanprover-community/mathlib4) formalization of
all 22 numbered results of

> Hongjie Dong, Zhuolun Yang, Hanye Zhu, *The conductivity problem with imperfect bonding interfaces and finite internal
> conductivities*, [arXiv:2610.05708v1](https://arxiv.org/abs/2610.05708v1).

A revised version of the paper (arXiv:2610.05708v2, to be posted) corrects Errata 1–4 recorded here, strengthens Theorem 8.2 (superseding Erratum 5), and fills several gaps in the printed proofs. The formalization still follows v1; see the paragraph "Revised version of the paper" in [docs/ERRATA-AND-DEVIATIONS.md](docs/ERRATA-AND-DEVIATIONS.md) for what changes.

Every result is proved in Lean:

- **9 results** use only Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **13 results** are proved relative to **7 external inputs**: published results that Mathlib does not yet provide. Three are cited by the paper (Dong–Li, Dong, and Dong–Yang–Zhu). Four are standard textbook results used in place of, or implicitly by, the paper's arguments: Evans's version of Morrey's inequality, and Gilbarg–Trudinger 8.11, 8.22 and 8.36. Each is stated as a named Lean `axiom` in its own module under `PaperFormalization/External/`. `scripts/AxiomAudit.lean` checks mechanically that each result depends on exactly the axioms listed below.

Where a Lean statement differs from the printed one, [`docs/ERRATA-AND-DEVIATIONS.md`](docs/ERRATA-AND-DEVIATIONS.md) explains the difference and the reason for it.

## The results

| Result in the paper | Lean declaration | Statement file | Axioms beyond the standard three |
|---|---|---|---|
| Theorem 1.1 | `PaperFormalization.Section5.thm_upperbound` | [`Frozen/Section5UpperBound.lean`](PaperFormalization/Frozen/Section5UpperBound.lean) | all 7 |
| Theorem 1.2 | `PaperFormalization.Section7.main_thm` | [`Frozen/Section7Optimality.lean`](PaperFormalization/Frozen/Section7Optimality.lean) | all 7 |
| Theorem 1.4 | `PaperFormalization.Section6.thm_upperbound_3` | [`Frozen/Section6UpperBound.lean`](PaperFormalization/Frozen/Section6UpperBound.lean) | all 7 |
| Theorem 1.5 | `PaperFormalization.Section5.thm_upperbound_2` | [`Frozen/Section5UpperBound2.lean`](PaperFormalization/Frozen/Section5UpperBound2.lean) | all 7 |
| Lemma 2.1 (maximum principle) | `PaperFormalization.Section2.maximum_principle` | [`Frozen/Section2MaximumPrinciple.lean`](PaperFormalization/Frozen/Section2MaximumPrinciple.lean) | none |
| Lemma 2.2 (variational formulation and unique solvability) | `PaperFormalization.Section2.variational_equivalence_and_unique_solvability` | [`Frozen/Section2VariationalEquivalence.lean`](PaperFormalization/Frozen/Section2VariationalEquivalence.lean) | none |
| Lemma 2.3 (preliminary regularity) | `PaperFormalization.Section2.preliminary_regularity` | [`Frozen/Section2PreliminaryRegularity.lean`](PaperFormalization/Frozen/Section2PreliminaryRegularity.lean) | Dong–Li, Evans, GT 8.36 |
| Theorem 3.1 | `PaperFormalization.Section3.section3_local_estimates` | [`Frozen/Section3LocalEstimates.lean`](PaperFormalization/Frozen/Section3LocalEstimates.lean) | Dong |
| Lemma 4.1 | `PaperFormalization.Section4.dimensional_reduction` | [`Frozen/Section4DimensionalReduction.lean`](PaperFormalization/Frozen/Section4DimensionalReduction.lean) | none |
| Proposition 5.1 (corrected, see errata) | `PaperFormalization.Section5.section5_reduced_decay_gap_controlled` | [`Frozen/Section5ReducedDecay.lean`](PaperFormalization/Frozen/Section5ReducedDecay.lean) | DYZ, GT 8.11, GT 8.22 |
| Lemma 5.2 | `PaperFormalization.Section5.section5_homogeneous_decay` | [`Frozen/Section5HomogeneousDecay.lean`](PaperFormalization/Frozen/Section5HomogeneousDecay.lean) | DYZ, GT 8.11 |
| Lemma 5.3 (corrected, see errata) | `PaperFormalization.Section5.section5_inhomogeneous_nonnegative_s` | [`Frozen/Section5InhomogeneousBound.lean`](PaperFormalization/Frozen/Section5InhomogeneousBound.lean) | none |
| Lemma 5.4 | `PaperFormalization.Section5.section5_zero_mode` | [`Frozen/Section5ZeroModeDecay.lean`](PaperFormalization/Frozen/Section5ZeroModeDecay.lean) | GT 8.11 |
| Lemma 5.5 | `PaperFormalization.Section5.section5_uniform_holder` | [`Frozen/Section5UniformHolder.lean`](PaperFormalization/Frozen/Section5UniformHolder.lean) | all 7 |
| Lemma 5.6 | `PaperFormalization.Section5.section5_normalized_reduction` | [`Frozen/Section5NormalizedReduction.lean`](PaperFormalization/Frozen/Section5NormalizedReduction.lean) | all 7 |
| Lemma 6.1 | `PaperFormalization.Section6.section6_zero_mode_2d` | [`Frozen/Section6ZeroModeDecay.lean`](PaperFormalization/Frozen/Section6ZeroModeDecay.lean) | none |
| Proposition 6.2 (corrected, see errata) | `PaperFormalization.Section6.section6_reduced_decay_2d_gap_controlled` | [`Frozen/Section6ReducedDecay.lean`](PaperFormalization/Frozen/Section6ReducedDecay.lean) | none |
| Lemma 7.1 | `PaperFormalization.exists_unique_radial_ode_solution_with_bounds` | [`Frozen/RadialODE.lean`](PaperFormalization/Frozen/RadialODE.lean) | none |
| Lemma 7.2 (corrected, see errata) | `PaperFormalization.radial_ode_solution_lower_barrier_and_two_sided_bounds` | [`Frozen/RadialODEBounds.lean`](PaperFormalization/Frozen/RadialODEBounds.lean) | none |
| Lemma 7.3 | `PaperFormalization.Section7.linear_lower` | [`Frozen/Section7LinearComparison.lean`](PaperFormalization/Frozen/Section7LinearComparison.lean) | none |
| Theorem 8.1 | `PaperFormalization.Section8.thm_variable_symmetric` | [`Frozen/Section8VariableSymmetric.lean`](PaperFormalization/Frozen/Section8VariableSymmetric.lean) | all 7 |
| Theorem 8.2 (corrected, see errata) | `PaperFormalization.Section8.thm_variable_general` | [`Frozen/Section8VariableGeneral.lean`](PaperFormalization/Frozen/Section8VariableGeneral.lean) | all 7 |

## How the results depend on each other

An arrow points from a result to a numbered result that its printed proof uses. Arrows implied by others are omitted. The graph comes from an independently reviewed source-level dependency graph of the paper (341 nodes); it describes the printed proofs, not the Lean modules, whose proofs differ in places (see the proof-route section of `docs/ERRATA-AND-DEVIATIONS.md`). Results marked † (orange) use some of the external inputs; the others (green) use only the standard axioms.

```mermaid
flowchart TD
  Theorem11["Theorem 1.1 †"]
  Theorem12["Theorem 1.2 †"]
  Theorem14["Theorem 1.4 †"]
  Theorem15["Theorem 1.5 †"]
  Lemma21["Lemma 2.1"]
  Lemma22["Lemma 2.2"]
  Lemma23["Lemma 2.3 †"]
  Theorem31["Theorem 3.1 †"]
  Lemma41["Lemma 4.1"]
  Proposition51["Proposition 5.1 †"]
  Lemma52["Lemma 5.2 †"]
  Lemma53["Lemma 5.3"]
  Lemma54["Lemma 5.4 †"]
  Lemma55["Lemma 5.5 †"]
  Lemma56["Lemma 5.6 †"]
  Lemma61["Lemma 6.1"]
  Proposition62["Proposition 6.2"]
  Lemma71["Lemma 7.1"]
  Lemma72["Lemma 7.2"]
  Lemma73["Lemma 7.3"]
  Theorem81["Theorem 8.1 †"]
  Theorem82["Theorem 8.2 †"]
  Theorem11 --> Lemma56
  Theorem12 --> Lemma56
  Theorem12 --> Lemma72
  Theorem12 --> Lemma73
  Theorem14 --> Lemma56
  Theorem14 --> Proposition62
  Theorem15 --> Lemma56
  Lemma22 --> Lemma21
  Lemma23 --> Lemma21
  Proposition51 --> Lemma52
  Proposition51 --> Lemma54
  Proposition51 --> Lemma53
  Lemma55 --> Lemma41
  Lemma55 --> Proposition51
  Lemma55 --> Lemma23
  Lemma55 --> Theorem31
  Lemma56 --> Lemma55
  Proposition62 --> Lemma52
  Proposition62 --> Lemma61
  Proposition62 --> Lemma53
  Lemma72 --> Lemma71
  Lemma73 --> Lemma22
  Theorem81 --> Lemma22
  Theorem81 --> Theorem11
  Theorem82 --> Lemma22
  Theorem82 --> Theorem15
  classDef cond fill:#fde4c8,stroke:#b35c00,color:#000;
  classDef plain fill:#d8efd8,stroke:#2e7d32,color:#000;
  class Theorem11,Theorem12,Theorem14,Theorem15,Lemma23,Theorem31,Proposition51,Lemma52,Lemma54,Lemma55,Lemma56,Theorem81,Theorem82 cond;
  class Lemma21,Lemma22,Lemma41,Lemma53,Lemma61,Proposition62,Lemma71,Lemma72,Lemma73 plain;
```

## The external inputs (trust boundary)

Each external input is one `axiom` in its own module. It is a Lean transcription of the cited theorem, in some cases specialized (for example to the Laplacian or to zero lower-order terms), and was checked against the cited text. Only the provider proofs in `PaperFormalization/Providers/` import these modules.

| Short name | Lean axiom | Cited result |
|---|---|---|
| Dong–Li | [`PaperFormalization.External.dongli_thm26_identity`](PaperFormalization/External/dongli_thm26_identity.lean) | H. Dong, Z. Li, *The conormal and Robin boundary value problems in nonsmooth domains satisfying a measure condition*, J. Funct. Anal. 281 (2021), no. 9, 109167, Theorem 2.6 |
| Evans | [`PaperFormalization.External.evans_morrey`](PaperFormalization/External/evans_morrey.lean) | L. C. Evans, *Partial Differential Equations*, 2nd ed., AMS GSM 19 (2010), §5.6.2 Theorem 5 (Morrey's inequality on bounded C¹ domains) |
| GT 8.36 | [`PaperFormalization.External.GT836Variable`](PaperFormalization/External/GT836Variable.lean) | D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*, Springer (Classics in Mathematics, 2001), Corollary 8.36 |
| GT 8.22 | [`PaperFormalization.External.GT822Holder`](PaperFormalization/External/GT822Holder.lean) | Gilbarg–Trudinger, Theorem 8.22 and estimate (8.65) |
| GT 8.11 | [`PaperFormalization.External.GT811Smooth`](PaperFormalization/External/GT811Smooth.lean) | Gilbarg–Trudinger, Corollary 8.11 |
| Dong | [`PaperFormalization.External.Dong27Laminate`](PaperFormalization/External/Dong27Laminate.lean) | H. Dong, *Gradient estimates for parabolic and elliptic systems from linear laminates*, Arch. Ration. Mech. Anal. 205 (2012) 119–149; Corollary 2.7 of arXiv:1201.5146v1, scalar elliptic case |
| DYZ | [`PaperFormalization.External.DYZ62Decay`](PaperFormalization/External/DYZ62Decay.lean) | H. Dong, Z. Yang, H. Zhu, *Gradient estimates for the conductivity problem with imperfect bonding interfaces*, J. Reine Angew. Math. 830 (2026) 101–139 (arXiv:2409.05652v2), Lemma 6.2 |

The repository also proves, sorry-free, that the hypotheses of each external input can be satisfied. These are the non-vacuity witnesses in `PaperFormalization/Internal/*Nonvacuity*.lean`.

## Layout

| Directory | Contents |
|---|---|
| `PaperFormalization/Frozen/` | The statement files: one declaration per file, the 22 results, 8 companion statements and the 52 definitions they use (82 files). The authors checked each statement against the paper; the Lean code of these files is unchanged since that check, and only their comments were edited for readers. |
| `PaperFormalization/Providers/` | Bridge proofs connecting each statement to the development. They are the only modules that import the external inputs. |
| `PaperFormalization/External/` | The 7 external inputs (one `axiom` per file). |
| `PaperFormalization/Internal/` | The development itself (1,436 modules). |
| `PaperFormalization.lean` | The root module: it imports every statement file and the non-vacuity witnesses. |
| `scripts/AxiomAudit.lean` | The axiom check for the 22 results. |

## Building and checking

The toolchain is pinned in `lean-toolchain` (`leanprover/lean4:v4.36.0-rc2`) and Mathlib in `lake-manifest.json` (tag `v4.36.0-rc2`).

```bash
# install elan (https://github.com/leanprover/elan), then:
lake exe cache get      # download prebuilt Mathlib
lake build              # builds all 1555 project modules
lake env lean scripts/AxiomAudit.lean   # fails unless every result has exactly the axioms listed above
```

A full project build takes 25–30 minutes on a 10-core machine with 16 GB of RAM, with Mathlib downloaded from the cache. Individual Lean processes peak at about 3.6 GB.

`#print axioms` on any declaration (after `import PaperFormalization`) reports the same information interactively.

## Errata and deviations

[docs/ERRATA-AND-DEVIATIONS.md](docs/ERRATA-AND-DEVIATIONS.md) records every place where the Lean statements differ from the source, arXiv:2610.05708v1 (the authors' submitted manuscript). It lists **5 errata**, printed assertions that are false, each with a counterexample or an inconsistency, and **12 deviations**: interpretations, scope choices, conventions and weakenings. No erratum changes the statement of a main theorem (Theorems 1.1, 1.2, 1.4 and 1.5); the constants of Theorem 1.2 may depend on $\gamma$ (a deviation).

| Source | Errata | Deviations |
|---|---|---|
| Dong–Yang–Zhu, arXiv:2610.05708v1 | 5 | 12 |

Headline items:

- **Propositions 5.1 and 6.2.** The constant cannot depend only on the printed parameters. It must also depend on the distance from $1+\sigma-2s$ to the resonant exponent (that is, on $\gamma$), and in Proposition 5.1 also on $R_0$. The Lean statements fix a lower bound for this distance before choosing the constant.
- **Lemma 7.2.** The two-sided bound (7.5) is false for large $\varepsilon$, because it contradicts (7.3). The Lean statement asserts it for $0 \lt \varepsilon \lt 1/4$, which is the range used in the proof of Theorem 1.2.
- **Theorem 8.2.** The critical bound $C\lVert\varphi\rVert_{L^\infty(\partial\Omega)}|\log(\varepsilon+|x'|^2)|$ forces $\nabla u = 0$ wherever $\varepsilon+|x'|^2 = 1$. The Lean statement adds the hypothesis $R_0 \le 1$.
- **Theorem 1.2 (deviation).** The Lean constants $c$ and $C$ may depend on $\gamma$, because the printed proof does not give constants uniform in $\gamma$.

## License

Copyright 2026 Hongjie Dong, Zhuolun Yang, Hanye Zhu. Released under the Apache License 2.0; see [`LICENSE`](LICENSE).

## Citation

Please cite the paper:

```bibtex
@misc{DongYangZhu2026finite,
  author        = {Dong, Hongjie and Yang, Zhuolun and Zhu, Hanye},
  title         = {The conductivity problem with imperfect bonding interfaces and finite internal conductivities},
  year          = {2026},
  eprint        = {2610.05708},
  archivePrefix = {arXiv}
}
```

[`CITATION.cff`](CITATION.cff) has the same information in machine-readable form.
