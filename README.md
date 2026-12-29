# Light Doping Splits the Hubbard Model into Hole-Poor and Hole-Rich Phases at Every Fixed Strong Repulsion U

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v1` (2026-12-24)  
**Permanent record:** https://mathpreprints.org/DSPXW.KSXGL  
**Preprint (Zenodo, v1):** https://doi.org/10.5281/zenodo.25595983  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25595982

## Abstract

We consider the Hubbard model with nearest-neighbor hopping on the square and on the simple cubic lattice, in the ground state and in the thermodynamic limit. Emery, Kivelson and Lin argued in 1990, for the t-J model, that a lightly doped antiferromagnet separates into a phase without holes and a phase that is rich in holes. We prove for the Hubbard model at every fixed large repulsion U that there are two phases, one of which has a much smaller density of holes than the other. We do not know if this smaller density is zero. The energy per site is exactly an affine function of the doping on an interval. In units of (4/U)^(d/(d+2)), where d is 2 or 3, the lower end of this interval tends to zero as U → ∞, and the upper end tends to a constant, which is given explicitly in terms of the ground state energy of the undoped antiferromagnet. In the ground states at densities inside of this interval, on arbitrarily large coarse-graining scales and for suitable divisions into cubes, nearly all cubes have either a very small density of missing electrons, or a density at least close to the one at the upper end of the interval. Thus the segregation persists on arbitrarily large scales in the thermodynamic limit. In particular, the holes do not form drops with a fixed finite characteristic size. The result is stable under small perturbations of the Hamiltonian. In the companion papers this was proved for the t-J model, where a region without holes contains no charges at all. In the Hubbard model such a region contains virtual pairs of an empty and a doubly occupied site, every local count of the charges sees them with a small probability, and this gives an error proportional to the volume. We avoid this measurement. We never look into the interior of a region with few holes, and compare the slopes of the energy at a small and at a larger density.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_hubbard-model-exact-phase-separation/tree/main/lean (checked with lake comparator and nanoda 0.4.32).

Theorem numbers as in version 1 of the paper.

All four Section 1 results (`Theorem 1.1`, `Corollary 1.2`, `Theorem 1.3`, `Theorem 1.4`) are proved unconditionally in dimensions `d = 2` and `d = 3` using only Lean's three standard axioms, with no external theorems assumed. See [`lean/README.md`](lean/README.md) and [`lean/WHAT_TO_READ.md`](lean/WHAT_TO_READ.md) for the statement map and reproduction instructions.

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_hubbard-model-exact-phase-separation/

## Contents

- `paper/hubbard_model_two_phases_v1.pdf`: the paper (v1, 23 pages).
- `paper/hubbard_model_two_phases_v1.tex`: its LaTeX source.
- `lean/`: verified Lean 4 formalization (`lean/README.md`, `lean/WHAT_TO_READ.md`, `lean/PhaseChallenge.lean`, `lean/RegistrySolution.lean`).
- `LICENSE`, `NOTICE`, `third_party/Apache-2.0.txt`: licensing terms and attribution for retained earlier Apache-2.0 material.
- `timestamps/`: independent RFC 3161 and OpenTimestamps cryptographic proofs.
- `SHA256SUMS`: checksums of the repository files.

## License

- The paper (`paper/`) and new Lean 4 formalization (`lean/`): Copyright (C) Dave Goel 2026–now. All rights reserved. See [`LICENSE`](LICENSE).
- Earlier material from revision `11fdc534805b04627ec5d240b4eee15b6136ec53` listed in [`NOTICE`](NOTICE) retains its Apache License, Version 2.0 (full text in [`third_party/Apache-2.0.txt`](third_party/Apache-2.0.txt)).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_hubbard-model-exact-phase-separation/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_hubbard-model-exact-phase-separation/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-24 10:30:11 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981427** (`2026-12-24 10:51:36 UTC`)
- **`lean_v1`** — [`timestamps/lean_v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_hubbard-model-exact-phase-separation/blob/main/timestamps/lean_v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/lean_v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_hubbard-model-exact-phase-separation/blob/main/timestamps/lean_v1/SHA256SUMS.txt) (2,688 files under `lean/`) | RFC 3161 (DigiCert): `2026-12-29 08:30:20 UTC` (verified) | Bitcoin (OpenTimestamps): submitted `2026-12-29 08:30 UTC` (pending confirmation)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
