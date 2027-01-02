# Safe Rust NIST P-521 SEC 1 Uncompressed Point Codec (Charon/Aeneas)

Standalone, opt-in fixture pairing a minimal `#![no_std]`, `#![forbid(unsafe_code)]`,
zero-dependency Rust NIST P-521 (`secp521r1`) uncompressed point codec with its
Charon/Aeneas Lean 4 translation, direct pure-`Init` standards specification,
and ported Lean 4 correctness proofs. It is completely isolated from the root
`cslib-frontier` package and is not required or imported by the default build.

## Standards

- **FIPS 186-5** — Digital Signature Standard (DSS)
- **NIST SP 800-186** (February 2023), **§3.2.1.5** — Curve P-521 domain parameters
- **SEC 1 v2.0**, **§§2.3.3–2.3.4** — Elliptic-curve point-to-octet-string and
  octet-string-to-point conversions (uncompressed finite-point profile only)
- **SEC 2 v2.0**, **§2.6.1** — `secp521r1`

## Layout

- `rust/` — `p521_sec1_codec` crate (`Cargo.toml`, `Cargo.lock`,
  `rust-toolchain.toml`, `src/{lib,field,curve}.rs`, `tests/codec_test.rs`).
- `lean/` — standalone Lake workspace (`lean-toolchain`, `lakefile.toml`):
  - `P521Codec/Generated/P521Sec1Codec.lean` — Charon/Aeneas-generated Lean 4
    model (with the 5-line Apache-2.0 header prepended deterministically by
    `reproduce.sh`).
  - `P521Codec/Spec/{Params,Field,Curve,Sec1}.lean` — pure-`Init` direct
    standards specification (`namespace NistP521`, including `instDecidableOnCurve`,
    no primality proof dependency).
  - `P521Codec/Proofs/{FieldBase,FieldMul,FieldBytes,CurveBase}.lean` — Aeneas
    weakest-precondition proofs (`namespace P521Codec`), including
    `point_is_on_curve_spec`, `point_from_uncompressed_bytes_spec`,
    `point_to_uncompressed_bytes_spec`, and extracted Rust roundtrip corollaries
    `point_from_to_uncompressed_bytes` and `point_to_from_uncompressed_bytes`.
  - `P521Codec/Proofs/CheckAxioms.lean` — `#guard_msgs` axiom checks asserting
    the codec theorems rely strictly on Lean's standard axioms
    (`propext`, `Classical.choice`, `Quot.sound`).
- `reproduce.sh` — fail-fast end-to-end verification script (pass `--skip-lean`
  to run Rust tests and Charon/Aeneas drift verification only).

## Scope, Contracts, and Trust Boundary

- **Uncompressed finite-point profile only.** The Rust codec operates on fixed
  `[u8; 133]` buffers (`0x04 || x (66B BE) || y (66B BE)`). The 1-byte
  point-at-infinity encoding `[0x00]` and 67-byte compressed encodings
  `0x02`/`0x03 || x` are outside the Rust input/output type (and are also
  rejected by the pure `List UInt8` specification in `Spec/Sec1.lean`).
- **Decoder (`point_from_uncompressed_bytes`).** Total over all `[u8; 133]`
  inputs (no precondition). Accepts iff `bytes[0] == 0x04`, both big-endian
  coordinates are strictly `< p = 2^521 - 1` (rejecting nonzero upper 7 bits and
  `p` itself), and `(x, y)` satisfies `y^2 ≡ x^3 - 3x + b (mod p)`. Returns
  `(pt, 1)` with `AffCanonical pt` on success, or `(AFFINE_ZERO, 0)` on failure.
- **Unchecked encoder (`point_to_uncompressed_bytes`) & membership check
  (`point_is_on_curve`).** Both require weak-reduced coordinates (`AffValid`:
  `limbs[0], limbs[2..8] < 2^58`, `limbs[1] <= 2^58`, `limbs[8] < 2^57`). The
  struct fields `Fe.limbs` and `AffinePoint.{x, y}` are public and do not
  statically enforce these invariants. `point_to_uncompressed_bytes` canonicalizes
  coordinates modulo `p` (e.g., mapping `p` to `0`), but **does not validate
  `OnCurve` and does not reject `AFFINE_ZERO`**: passing `AFFINE_ZERO` emits the
  off-curve string `0x04 || [0u8; 132]`, which `point_from_uncompressed_bytes`
  rejects with `(AFFINE_ZERO, 0)`. Equivalence with `encodeUncompressedPoint` is
  proven only under `OnCurve P521Curve (affToSpec p)`.
- **Overflow semantics.** Both `[profile.dev]` and `[profile.release]` pin
  `overflow-checks = true` in `rust/Cargo.toml` to align Rust arithmetic checks
  with Charon/Aeneas's panic-on-overflow semantics.
- **Not claimed by this fixture.** The proofs verify functional correctness and
  absence of overflow/panics in the Aeneas-translated Lean model. They do not
  verify Charon, Aeneas, `rustc`/LLVM, machine-code constant-time execution,
  memory erasure, full SEC 1 encoding support, protocol-level validation, or a
  mechanized bridge to `cslib-frontier`'s `ShortWeierstrassSEC1` definitions.
  Source-level Rust code avoids value-dependent branches and array indices, but
  no machine-code timing guarantee is claimed.

## Pinned Toolchains & Reproduction

- Rust: `nightly-2026-11-25` (`profile = "minimal"`, `doctest = false`,
  `rust/rust-toolchain.toml`, zero crate dependencies)
- Charon: `0.1.343`
- Aeneas: `nightly-2026.12.28-f06cd91`
  (`https://github.com/AeneasVerif/aeneas`, `f06cd91e15348b9f52dd41a932ba96f5c3cfbb95`,
  `subDir = "backends/lean"`)
- Lean 4: `leanprover/lean4:v4.38.0-rc2` (`lean/lean-toolchain`)

Run all checks (building Rust artifacts and `.llbc` inside a temporary scratch
directory so no generated intermediates are left in the tree):

```sh
sh tools/systems/rust-p521-codec/reproduce.sh
```

Note: `lean/` depends on pinned `aeneas` (which pulls `mathlib4` at
`v4.38.0-rc2`). `reproduce.sh --skip-lean` runs the Rust test suite, Charon
extraction (`has_errors == False`), Aeneas translation (`-abort-on-error
-warnings-as-errors`), hygiene scan, and byte-for-byte drift check without
invoking Lake.
