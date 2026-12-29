# The Liouville Property of a Regular Cover Can Depend on the Metric: Answering a Question of Saloff-Coste (2004)

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v1` (2026-12-29)  
**Permanent record:** https://mathpreprints.org/VKQFB.JDHNL  
**Preprint (Zenodo, v1):** https://doi.org/10.5281/zenodo.25754603  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25754602

## Abstract

A Riemannian manifold is Liouville if its bounded harmonic functions are constant. Saloff-Coste asked in 2004 whether, for a regular cover of a closed manifold, this property depends on the metric that is lifted from the base. We show that it does. For every $d\ge 2$ there are two metrics on the connected sum of nine copies of $\mathbb{R}P^d$ and a regular cover of it such that the cover carries nonconstant bounded harmonic functions for the first lifted metric and is Liouville for the second. Brownian motion on this cover has positive speed for the first metric and speed zero for the second. The proof extends a recent construction of D'Ambrosio for Cayley graphs from walks with nearest neighbour steps to all symmetric walks with full support and exponential tails. Two such laws can be separated on a common quotient, in either order, as soon as a certain ratio of two effective conductances differs. For Brownian motion this ratio is a ratio of two Dirichlet energies on the base.

## Contents

- `paper/liouville_property_regular_covers_v1.pdf`: the paper (v1, 14 pages).
- `paper/liouville_property_regular_covers_v1.tex`: its LaTeX source.
- `lean/`: Lean 4 (`v4.37.1`) partial formalization (`RegistryChallenge.lean`, `RegistrySolution.lean`, `PrintAxioms.lean`, `CLAIM_MAP.tsv`, `WHAT_TO_READ.md`, `scripts/check.sh`).
- `LICENSE`: copyright and licensing terms.
- `SHA256SUMS`: checksums of the files.

## Lean 4 verification

Lean 4 source: https://github.com/david44hello/paper_liouville_property_regular_covers/tree/main/lean

The `lean/` folder contains a partial Lean 4 (`v4.37.1`) formalization of eleven numbered results of version 1 of the paper (in `10` compared declarations: `4` unconditional and `6` conditional, no custom axioms), checked with Lean 4, `nanoda`, and `lake comparator` (`RegistryChallenge.lean`, `RegistrySolution.lean`, `PrintAxioms.lean`, `CLAIM_MAP.tsv`, `WHAT_TO_READ.md`, and `scripts/check.sh`). Lemmas 2.2, 3.1 (part (b) as a bound on the Bochner integral without stating integrability), 3.2, and 3.3 are proved unconditionally. Propositions 4.1 and 4.6 of Section 4 are not proved yet, and Proposition 4.1 is carried as an explicit typed hypothesis (`PropDichotomyHypothesis`) alongside cited external results (D'Ambrosio's Lemma 2.2, the Kaimanovich–Vershik / Derriennic entropy criterion, and Karlsson–Ledrappier Theorem 0.1) and explicit typed structures assuming Section 1–2.2 analytic and topological steps of this paper's own proof rather than proving them in this repository (full disclosure in [`lean/README.md`](https://github.com/david44hello/paper_liouville_property_regular_covers/blob/main/lean/README.md) and [`lean/WHAT_TO_READ.md`](https://github.com/david44hello/paper_liouville_property_regular_covers/blob/main/lean/WHAT_TO_READ.md)).

## License

- The paper (`paper/`) and Lean 4 formalization (`lean/`): Copyright (C) Dave Goel 2026–now. All rights reserved. See [`LICENSE`](https://github.com/david44hello/paper_liouville_property_regular_covers/blob/main/LICENSE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_liouville_property_regular_covers/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_liouville_property_regular_covers/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-29 13:15:55 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982176** (`2026-12-29 13:42:09 UTC`)
- **`lean_v1`** — [`timestamps/lean_v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_liouville_property_regular_covers/blob/main/timestamps/lean_v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/lean_v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_liouville_property_regular_covers/blob/main/timestamps/lean_v1/SHA256SUMS.txt) (28 files: `lean/`) | RFC 3161 (DigiCert): `2026-12-29 23:41:01 UTC` (verified) | Bitcoin (OpenTimestamps): Pending Bitcoin confirmation (submitted `2026-12-29 23:41 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
