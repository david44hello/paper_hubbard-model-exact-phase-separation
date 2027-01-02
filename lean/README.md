<!-- LIVE-LINKS-START -->
**Lean 4, nanoda and Comparator passed all four comparisons.**

All main theorems of the paper are proved using only Lean's three standard axioms, with no external results assumed.

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | The proofs type-check in Lean. | Passed |
| nanoda | An independent kernel checked the exported proofs. | Passed |
| Comparator | The proved theorems match the four Lean statements in PhaseChallenge.lean. | Passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_hubbard-model-exact-phase-separation/
<!-- LIVE-LINKS-END -->

Theorem numbers as in version 1 of the paper.

# Light Doping Splits the Hubbard Model into Hole-Poor and Hole-Rich Phases at Every Fixed Strong Repulsion U

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_hubbard-model-exact-phase-separation).

## Scope

The four comparisons below are the three theorems and the corollary of Section 1. All are proved in dimensions d = 2 and 3 with only Lean's three standard axioms. No step from the paper, cited theorem or computer calculation is a hypothesis of these four proofs.

Take unit hopping and lattice spacing. Write N = L^d for the number of sites, h for the number of missing electrons, J = 4/U and R = J^(−1/(d+2)). For the uncentered repulsion, let E_h be the ground energy in the sector with N−h electrons. The energy per site at density δ is the limit of (E_h − E_0 + 2dh)/N along even sides L ≥ 4 tending to infinity with 0 ≤ h ≤ N and h/N tending to δ. Let a denote the limiting maximum singlet sum per site at half filling, counting each bond once. For A equal to the unit ball volume divided by (2π)^d, put κ = ((1+d/2)a/A)^(2/(d+2)) and ρ_* = A κ^(d/2).

For 0 < ν < 1/2 the density interval runs from νρ_* R^(−d) through (1−ν)ρ_* R^(−d), including both endpoints.

| Result | Proof in the ExactHubbard namespace | Scope |
| --- | --- | --- |
| Theorem 1.1 | `theorem_1_1_proved` | For sufficiently large fixed U depending on ν and d, the limit along even tori exists for all densities in [0, 1] and is exactly affine on the stated interval. Its intercept is free. |
| Corollary 1.2 | `corollary_1_2_proved` | For sufficiently large U there is a largest closed affine interval through ρ_* R^(−d)/2 in [0, 1]. As U tends to infinity, multiplying its endpoints by R^d gives limits 0 and ρ_*. |
| Theorem 1.3 | `theorem_1_3_proved` | For each ν as above there is a U₀ > 0 depending only on ν and d. For every tolerance ε > 0 there is a threshold t₀ > 0 for the rescaled length, independent of U. For every U ≥ U₀ and t ≥ t₀ one can choose ℓ in [t, 2t] with positive integral q = ℓR. For all sufficiently large even tori with q ≤ L, consider any ground state, pure or mixed, with h/N in the stated interval and any nonempty disjoint family of side-q cubes covering at least 1−ε of the sites. There is a translation of the whole family, chosen for that state and family, after which the expected fraction of cubes with missing charge in [νρ_* ℓ^d, (1−ν)ρ_* ℓ^d] is at most ε. Missing charge counts empty sites minus doubly occupied sites. |
| Theorem 1.4 | `theorem_1_4_proved` | For each ν as above and integer r₀ ≥ 1 there are U₀ > 0 and ε > 0 depending only on d, ν and r₀. For every U ≥ U₀ and every fixed translation-covariant perturbation of the following kind, the limit along even tori exists and is affine on the same interval. The perturbation consists of self-adjoint number-conserving terms on connected supports of at most r₀ sites. The sum of term norms through each site is at most ε/U. Both sector energies include this perturbation, and the limit function can depend on it. |

The lower endpoint may be positive at finite U. There is no upper cutoff on the length scale and no claim of connectedness or shape. The four conclusions use the joining estimate for a reference at the upper contact. **Proposition 7.1 uses the torus sizes specified by [9, Proposition 7.1] and [10, Proposition 6.1].** In both dimensions the block side and dyadic period must divide the torus side. The separate target in RegistryChallenge.lean allows unaligned torus sides in two dimensions and remains open. The intermediate results for Lemma 5.2 and Propositions 5.3, 8.1 and 9.1 use the product cutoffs of Section 4, taken from [9, Section 3.1]. For Propositions 8.1 and 9.1 the base side in lattice units must be divisible by the dyadic period in [9, Section 3.1]. Such a side is constructed in the proof. The broader versions of these four statements for arbitrary grids in RegistryChallenge.lean remain unproved. See the [guide](WHAT_TO_READ.md) and [claim map](CLAIM_MAP.tsv) for the intermediate scope.

## How to verify

Install Lean through Elan. The project pins Lean and Mathlib to 4.35.0. The verification is large. We suggest at least 32 GiB of available memory and four Lean workers as a starting point. Memory use depends on the build and checker. Run the following in the lean directory of a checkout with network access for the pinned dependencies.

```sh
LEAN_NUM_THREADS=4 ./scripts/check.sh
```

The script checks file hashes, builds the solution, prints the axiom reports for the four theorems and runs the standard comparator. A successful run ends with `All four comparisons passed.` The four open proof bodies in PhaseChallenge.lean are independent comparison problems. RegistrySolution.lean proves them in the separate solution library.

Copyright (C) Dave Goel 2026–now. The new Lean work and documentation in this snapshot are licensed under CC-BY-NC-SA-4.0. The files and portions from revision `11fdc534805b04627ec5d240b4eee15b6136ec53` retain their Apache License, Version 2.0, as detailed in [NOTICE](../NOTICE) and [LICENSE](../LICENSE).
