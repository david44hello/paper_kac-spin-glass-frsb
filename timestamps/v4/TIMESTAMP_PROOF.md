# Cryptographic Timestamp Proof — paper_kac-spin-glass-frsb (v4)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_kac-spin-glass-frsb (v4)`
- **Proof Package Generated:** `2026-12-23 11:00:23 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `79d4330d1b7436f941380fd8982493cb48b55cd42a5c3c60c9b50ca1054ab044`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 11:00:22 UTC** (signed by DigiCert, serial `0xBAF5A59ABBE8626CF6DC19579AFE8391`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 11:00 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `kac_spin_glass_frsb_v4.pdf` | 779,394 | `37a6aa0a6d210c5baab6a8aeee314de1141025bce200f71c11cd87103fea5a4d` |
| `kac_spin_glass_frsb_v4.tex` | 155,723 | `8009f3acc803f475aabd5113bbb547840b6600a4e10361cf129ed05c2c776b36` |
| `kac_spin_glass_frsb_v4_source.zip` | 74,901 | `e564b3289504789d69e257e4a4ebb1a857bd06d516bbd6b47c910b36168a957e` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `79d4330d1b7436f941380fd8982493cb48b55cd42a5c3c60c9b50ca1054ab044`) at **`2026-12-23 11:00:22 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `kac_spin_glass_frsb_v4.pdf.tsr` certifies `kac_spin_glass_frsb_v4.pdf` (SHA-256 `37a6aa0a6d210c5baab6a8aeee314de1141025bce200f71c11cd87103fea5a4d`) at **`2026-12-23 11:00:22 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `79d4330d1b7436f941380fd8982493cb48b55cd42a5c3c60c9b50ca1054ab044`) — **Pending Bitcoin confirmation — submitted 2026-12-23 11:00 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `kac_spin_glass_frsb_v4.pdf.ots` certifies `kac_spin_glass_frsb_v4.pdf` (SHA-256 `37a6aa0a6d210c5baab6a8aeee314de1141025bce200f71c11cd87103fea5a4d`) — **Pending Bitcoin confirmation — submitted 2026-12-23 11:00 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25557561
- **GitHub:** https://github.com/david44hello/paper_kac-spin-glass-frsb/tree/v4
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25557561`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Wayback Machine** (`https://github.com/david44hello/paper_kac-spin-glass-frsb/tree/v4`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_kac-spin-glass-frsb`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `kac_spin_glass_frsb_v4.pdf` and `kac_spin_glass_frsb_v4.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
