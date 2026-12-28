# Trap card: Cryptography and concrete security

Load this card from trusted `main` when authoring or reviewing changes under
`CslibFrontier/Crypto/` or `CslibFrontierTests/Crypto/`. Read alongside
[policy/statements.md](../../../policy/statements.md#security-theorems) and
[review/rubrics/faithfulness.md](../faithfulness.md).

## Statement and model traps

1. **Fixed-width or `encUnit` finite-domain PPT collapse:** Never attach an asymptotic
   `IsPPTOn` or `IsOraclePPTOn` hardness premise to a fixed-width or fixed-curve type (for
   example a concrete curve such as P-256, P-384, Ristretto255, or BLS12-381, or fixed digest/block
   types) or to `encUnit` without a scaling security parameter. Constant-time table lookup or brute
   force refutes the asymptotic hardness premise, making `Hardness -> Security` vacuous. Either
   parameterize over a genuinely scaling family or state an explicit concrete/query-only step and
   leave the cited security headline open.
2. **Post-adversary `∃` and unhoisted reduction overhead:** Check quantifier order. A reduction
   hidden behind `∀ A, ... -> ∃ B, adv A <= adv B + eps` without an explicit program and resource
   certificate collapses to an adversary-ignoring statistical bound. Likewise, leaving adversary
   state types/encodings or parameter choices outside `∃ t0 s0 c0 d0` lets overhead constants
   depend on the adversary.
3. **Query-only or unbounded-control computational claims:** Reject `WithinQueries`,
   `WithinOracleTime*`, `WithinTimeAndQueries`, or `∃ C, Computes(Oracle)InTimeOn` presented as a
   computational security headline unless the cited result is explicitly information-theoretic or
   query-bounded.
4. **Vacuous concrete bounds:** Evaluate concrete security expressions at the target RFC/FIPS
   parameter set. A bound that exceeds `1` at target parameters proves nothing useful.
5. **Redundant derivable ghost hypotheses:** Drop unused `{cap}`, `hCap`, or `hSupp` premises that
   never enter the reduction or conclusion (check necessity from the public statement).

## Protocol, wire-format, and verifier traps

6. **Missing algebraic and quorum guards:** Check for missing polynomial degree bounds, missing
   public-key / group-membership / non-identity (`pk ≠ 0`) checks in verifiers and key exchanges,
   and missing threshold-quorum bounds (`MIN_PARTICIPANTS`, `threshold + 1 <= quorum.card`) in
   threshold aggregation.
7. **Unauthenticated metadata and framing mismatches:** Check that ciphertext/header metadata (such
   as configuration IDs, algorithms, or version tags) is bound into AAD/transcripts, and that
   encrypted packet-length and payload framing are coupled so truncated or smuggled packets fail.
8. **Unchecked byte lengths before wire/KDF combiners:** In `Option`-returning wire or KDF
   definitions taking `List Byte` or `ByteArray` inputs (shared secrets, transcript hashes, session
   IDs, randomness), check that fixed lengths are validated before raw `++` concatenation, KDF
   extraction, or `List.zipWith`/XOR to prevent boundary collisions and silent truncation.
9. **32-bit counter wrap:** Check `% 2^32` / `UInt32` nonce or block counters for explicit message
   and AAD length caps (`< 2^32` blocks).

## Test-witness traps

10. **Attack every non-vacuity test witness directly:** Confirm each test witness in
    `CslibFrontierTests/Crypto/` is closed (zero unproved or contradictory `Prop` hypotheses),
    non-toy (not only `Unit`, `Fin 0`, `Fin 1`, or a constant family), and cryptographically
    plausible. For lattice/LWE schedules, verify modulus `q` is not exponential in dimension `n`
    with polynomial noise (for example `q = 2^(Omega(n))` with poly noise is broken by LLL, making
    `DecisionLWE` provably `False`). For finite-horizon error-surface witnesses (`if ... <= S then
    1/4 else 1`), verify all resource axes (security parameter, advice length, states, time, and
    space) are restricted so the assumed `NonuniformPRGWithin` / `IndistinguishableWithin` premise
    is not provably `False`.
