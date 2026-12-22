# Cryptographic Timestamp Proof — paper_kac-spin-glass-frsb (v3)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_kac-spin-glass-frsb (v3)`
- **Proof Package Generated:** `2026-12-22 20:49:55 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `4e7464b6d93e123cf81c5216bafc39920695ef492b94f4c57c10c4ff96d33ea9`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-22 20:49:54 UTC** (signed by DigiCert, serial `0xEFCD6FC8D07FDDB34963F7B093709DFA`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-22 20:49 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `kac_spin_glass_frsb_v3.pdf` | 670,280 | `f81e4fd3074086bd9140068ddfc44d4888b0aed00ad23a780c1a4e6bdc232a22` |
| `kac_spin_glass_frsb_v3.tex` | 117,515 | `ef0c08aec7c5f247c93957483d9df0500f8dd4a67431fedf56e1f3b6e8087f34` |
| `kac_spin_glass_frsb_v3_source.zip` | 63,325 | `bc0053b7d672ba5e4fc52fc9017d18af93b9db7f21d8e7c93796355502fea111` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `4e7464b6d93e123cf81c5216bafc39920695ef492b94f4c57c10c4ff96d33ea9`) at **`2026-12-22 20:49:54 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `kac_spin_glass_frsb_v3.pdf.tsr` certifies `kac_spin_glass_frsb_v3.pdf` (SHA-256 `f81e4fd3074086bd9140068ddfc44d4888b0aed00ad23a780c1a4e6bdc232a22`) at **`2026-12-22 20:49:54 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `4e7464b6d93e123cf81c5216bafc39920695ef492b94f4c57c10c4ff96d33ea9`) — **Pending Bitcoin confirmation — submitted 2026-12-22 20:49 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `kac_spin_glass_frsb_v3.pdf.ots` certifies `kac_spin_glass_frsb_v3.pdf` (SHA-256 `f81e4fd3074086bd9140068ddfc44d4888b0aed00ad23a780c1a4e6bdc232a22`) — **Pending Bitcoin confirmation — submitted 2026-12-22 20:49 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25542436
- **GitHub:** https://github.com/david44hello/paper_kac-spin-glass-frsb/tree/v3
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25542436`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))
- **Wayback Machine** (`https://github.com/david44hello/paper_kac-spin-glass-frsb/tree/v3`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_kac-spin-glass-frsb`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_kac-spin-glass-frsb (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `kac_spin_glass_frsb_v3.pdf` and `kac_spin_glass_frsb_v3.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
