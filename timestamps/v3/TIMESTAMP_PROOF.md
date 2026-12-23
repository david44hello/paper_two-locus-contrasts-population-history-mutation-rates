# Cryptographic Timestamp Proof — paper_two-locus-contrasts-population-history-mutation-rates (v3)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_two-locus-contrasts-population-history-mutation-rates (v3)`
- **Proof Package Generated:** `2026-12-23 14:33:38 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `037ce4a28e4a9699fbc4aedc46de5f92619aa8dda76833c6078f865c54f6815d`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 14:33:37 UTC** (signed by DigiCert, serial `0x6EA2741ACCD84C76955C31EF2526EA51`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Confirmed in Bitcoin block #981317 at 2026-12-23 15:06:02 UTC** (block hash `00000000000000000000f6f691593b5877f0e4f1554dcc3bc6882e725949902d`; cryptographically verified merkle root)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `two_locus_contrasts_population_history_mutation_rates_v3.pdf` | 874,537 | `7b4f793813b23d3ec107079885a664f3a4be4d29f253c4777ec913cd019e297e` |
| `two_locus_contrasts_population_history_mutation_rates_v3.tex` | 105,767 | `05cae6e597e6449d0452066713854e1f9b49c841c713c5cd7da7b6b1709a3ae2` |
| `two_locus_contrasts_population_history_mutation_rates_v3_source.zip` | 154,966 | `3ed1f04dfc025b574cd2faf63d0f711e1dd457942c4ae73efdb70d96578b78d7` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `037ce4a28e4a9699fbc4aedc46de5f92619aa8dda76833c6078f865c54f6815d`) at **`2026-12-23 14:33:37 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `two_locus_contrasts_population_history_mutation_rates_v3.pdf.tsr` certifies `two_locus_contrasts_population_history_mutation_rates_v3.pdf` (SHA-256 `7b4f793813b23d3ec107079885a664f3a4be4d29f253c4777ec913cd019e297e`) at **`2026-12-23 14:33:37 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `037ce4a28e4a9699fbc4aedc46de5f92619aa8dda76833c6078f865c54f6815d`) — **Confirmed in Bitcoin block #981317 at `2026-12-23 15:06:02 UTC`** (block `00000000000000000000f6f691593b5877f0e4f1554dcc3bc6882e725949902d`).
- **OpenTimestamps (`.ots`):** `two_locus_contrasts_population_history_mutation_rates_v3.pdf.ots` certifies `two_locus_contrasts_population_history_mutation_rates_v3.pdf` (SHA-256 `7b4f793813b23d3ec107079885a664f3a4be4d29f253c4777ec913cd019e297e`) — **Confirmed in Bitcoin block #981317 at `2026-12-23 15:06:02 UTC`** (block `00000000000000000000f6f691593b5877f0e4f1554dcc3bc6882e725949902d`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25568339
- **GitHub:** https://github.com/david44hello/paper_two-locus-contrasts-population-history-mutation-rates/tree/v3
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25568339`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Wayback Machine** (`https://github.com/david44hello/paper_two-locus-contrasts-population-history-mutation-rates/tree/v3`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_two-locus-contrasts-population-history-mutation-rates`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `two_locus_contrasts_population_history_mutation_rates_v3.pdf` and `two_locus_contrasts_population_history_mutation_rates_v3.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
