# Two-Locus Contrasts Uniquely Identify Population History and Time-Varying Mutation Rates

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v3` (2026-12-23)  
**Permanent record:** https://mathpreprints.org/BGBIA.ZVHLP  
**Preprint (Zenodo, v3):** https://doi.org/10.5281/zenodo.25568339  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25174904  
**Hexagon Math:** https://hexagonmath.org/2612.01928

## Abstract

Inferring effective population size N_e(t) from genetic variation is a central inverse problem obstructed at a single locus by Myers, Fefferman, and Patterson (2008). For neutral panmictic coalescent dynamics with bounded positive rate a(t) = 1/(2 N_e(t)) in known recombination units—under linear and symmetric two-state mutation—we prove six theorems. A triangular transform diagonalizes recombination into speeds {0, 1, 2}, giving causal transport that recovers any continuous a(t) from two unphased diploids on any open interval and jointly identifies a in C^1_b and continuous mutation clocks kappa(t) via gauge elimination. One diploid under the exact ancestral recombination graph identifies piecewise-constant histories and unknown constant clocks, separating a periodic ambiguity of McVean and Cardin's (2005) original pairwise sequentially Markov coalescent at slope 6/5. Conversely, smooth monotone histories match all single-locus first and second moments across n >= 2 yet separate on one pair, while C^s constant-tail recovery on M-point epsilon-noisy grids has uniform minimax risk Theta(max{M^-s, (log L / L)^s}) (L = log(1/epsilon)).

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_two-locus-contrasts-population-history-mutation-rates/tree/v2.01/lean (checked with lake comparator using nanoda 0.4.32). 0 of 1 checked statements are proved unconditionally, and 1 (selected analytical components and auxiliary estimates for Theorems 1.1–1.6 and Lemmas 7.1–7.2 covering Laplace transform uniqueness and causal coalescence-rate recovery from the four-carrier transport system, variable-clock gauge elimination and constant-clock integral recovery, jumps of the direct term F and kinks of the first iterate G, the Lotka–Volterra conserved-orbit family with exact 6/5 variation derivative, smooth monotone single-locus moment-matching histories with separated argSlope functional, and Gershgorin, Jackson-kernel, minimax rate-balancing, and antipodal bump-family estimates) is proved from three unformalized paper-derived inputs established in Sections 3.1–3.2 of this paper (the differentiated gauge-transport characteristic equations for J1 and J2 in (3.3), the cubic remainder bound for G0, and the quadratic remainder bound for F0), passed as theorem inputs (not formalized in Lean, and not custom Lean axioms). Passage from F and G to the full observed inverse density H in Section 4, identification of argSlope with the two-locus covariance-curve slope in Section 6, the stochastic Kingman ancestral recombination graph derivation of the transport and covariance equations, full two-sphere spherical-harmonic commutation, general-dimension Borsuk–Ulam, and the full analytical and stochastic identifiability conclusions of Theorems 1.1–1.6 are not formalized as stated.

## Contents

- `paper/two_locus_contrasts_population_history_mutation_rates_v3.pdf`: the paper (v3, 24 pages).
- `paper/two_locus_contrasts_population_history_mutation_rates_v3.tex`: its LaTeX source.
- `paper/fig1_before_after.pdf, paper/fig2_smc_vs_arg.pdf, paper/fig3_minimax_scaling.pdf`: the figures.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](timestamps/v3/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-23 14:33:37 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981317** (`2026-12-23 15:06:02 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
