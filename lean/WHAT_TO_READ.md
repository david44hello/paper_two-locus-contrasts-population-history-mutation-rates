<!-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -->
# Reading Guide

To audit the mathematical faithfulness and soundness of this formalization end-to-end, read the files in the following order:

1. **`RegistryChallenge.lean`** — The sole compared theorem `TwoLocusContrastsTarget.two_locus_contrasts_core_theorems`, stated purely in Mathlib `v4.35.0` with zero custom definitions, zero custom interface structures, and zero custom axioms (`definition_names: []` in `comparator.json`), containing one intentional comparison placeholder.
2. **`RegistrySolution.lean`** — Exact signature-matched proof of `TwoLocusContrastsTarget.two_locus_contrasts_core_theorems`, assembling all six main theorems directly from the unconditional `TwoLocusContrasts` library with zero open proofs and zero custom axioms.
3. **`CLAIM_MAP.tsv` & `PrintAxioms.lean`** — Complete 14-row index mapping the unified target theorem and its 13 supporting unconditional declarations to Theorems 1.1–1.6 and Lemmas 7.1–7.2 of *Two-Locus Contrasts Uniquely Identify Population History and Time-Varying Mutation Rates*, together with automated `#print axioms` verification.
4. **Unconditional Proof Library (`TwoLocusContrasts/`):**
   - `Core/Basic.lean` & `NonVacuity.lean` — Shared four-carrier matrices, transport predicates, SMC/Lotka–Volterra ODEs, single-locus moment functionals, minimax rate definitions, and closed-form non-vacuity witnesses.
   - `Theorems/T01`–`T02` — Four-carrier triangular transform, Laplace uniqueness, integral Grönwall stability, and global nonparametric two-diploid identifiability (Theorem 1.1).
   - `Theorems/T03`–`T04` — Six-field gauge elimination (`U = Z² w`), variable-clock recovery, and `C⁰` constant-clock integral limit Eq. (3.7) (Theorem 1.2).
   - `Theorems/T05`–`T06` — Single-diploid exact-ARG speed-2 jump `[F]_{2τ}`, speed-1 derivative kink `[G']_τ`, and panmictic vs. two-deme island asymptotics (Theorem 1.3).
   - `Theorems/T07`–`T08` — Pairwise SMC Lotka–Volterra conserved-orbit ambiguity and exact Kingman-ARG `6/5` first-variation separation (Theorem 1.4).
   - `Theorems/T09`–`T10` — Compactly supported double-zero perturbation preserving all single-locus first and ordered second moments across all `n ≥ 2` while separated by `12 ε γ` on exact-ARG `V₂` (Theorem 1.5).
   - `Theorems/T11`–`T12` — Rational-tail Gershgorin lower bound `a_min³ / 4`, shifted Chebyshev `ℓ¹ ≤ 7^r`, 6th-power Jackson kernel bounds, minimax rate balancing, and disjoint `C^s` constant-tail bump separation (Theorem 1.6 and Lemmas 7.1–7.2).
5. **`formalization.yaml` & `scripts/`** — Metadata, scope disclosure (clearly separating stochastic Kingman ARG derivation, full `S²` spherical-harmonic commutation, and general-dimension Borsuk–Ulam outside this comparison), `scripts/check.sh`, `scripts/audit.py`, and `scripts/kernel_replay.sh`.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
