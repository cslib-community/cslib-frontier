/-
Copyright (c) 2026 Bo Peng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Peng
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.ProgrammablePRF.Pseudorandom
public import CslibFrontier.Crypto.Computational.ProgrammablePRF.SmallDomainPrivacy
import CslibFrontier.Crypto.Computational.ProgrammablePRF.SmallDomainCorrect
import CslibFrontier.Crypto.Computational.ProgrammablePRF.SmallDomainEfficiency
import CslibFrontier.Crypto.Computational.ProgrammablePRF.SmallDomainPseudorandom
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential

/-!
# Theorem 5.1 for Figure 2 on GGM

Theorem 5.1 of Ghoshal, Zhou, Shi and Peng [GhoshalZhouShiPeng2025] for the small-domain
programmable PRF of Figure 2 with the GGM tree of a length-doubling pseudorandom generator as both
puncturable PRF and padding PRF (`Cslib.Crypto.GGM.smallDomainPRF`), collecting its parts:
efficiency, programming correctness, pseudorandomness and XOR functional programming privacy,
together with the key sizes stated before Theorem 5.1.

## Main results

* `Cslib.Crypto.PseudorandomGenerator.smallDomainPRF_secure`: Theorem 5.1, with the key sizes
  (`Cslib.Crypto.GGM.smallDomainPRF_keySizeBounded`).

## Deviations from Theorem 5.1

With `n = 2 ^ binBits λ` bins and `m = 2 ^ ballBits λ` balls, the main deviations are these; the
modules of the parts list each part's own.

* **GGM only, on padded inputs.** Both PRFs are the GGM tree of a length-doubling generator,
  evaluated on inputs padded to `λ` bits so that the library's GGM theorems apply, instead of
  arbitrary secure (puncturable) PRFs. Programmed keys then have at most
  `(4 λ + 6) · max λ (log m) + 2 λ + 4 + log n` encoded bits, quadratic in `λ`, instead of the
  paper's `O(λ log n)` (#12289).
* **A smaller privacy error.** `√(n/m)/2`, half the paper's `√(n/m)`.
* **Pseudorandomness is stated.** The paper proves it as part of Theorem 5.1's proof (a PPPRF is a
  PRF); here it is a conjunct of the statement.
* **Sampler failure.** Programming also fails when its `λ`-trial rejection sampler does, which
  adds at most `2^-λ` to the correctness error.
* **Efficiency.** Running times are stated only as strict PPT.
* **Model.** Adversaries are uniform strict PPT.

## References

* [A. Ghoshal, M. Zhou, E. Shi, B. Peng, *Pseudorandom Functions with Weak Programming Privacy and
  Applications to Private Information Retrieval*][GhoshalZhouShiPeng2025], Section 5.1,
  Theorem 5.1; Appendix B.1, proof of Theorem 5.1.
-/

public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM GGM

/-- **Theorem 5.1** ([GhoshalZhouShiPeng2025], Section 5.1) for Figure 2 on GGM with balls padded
to `λ` bits, which makes programmed keys `O(λ²)` bits instead of the paper's `O(λ log n)`
(#12289): with `n = 2 ^ binBits` bins and `m = 2 ^ ballBits` balls, `m` polynomially bounded
(and with it `n`, by `hmany`), logarithms computable in polynomial time, and `m = ω(n log λ)`
(`hmany`, with `log λ = Nat.log 2 λ`), the small-domain programmable PRF is strict PPT, has master
keys of at most `4 λ + 2 + log n` encoded bits and programmed keys of at most
`(4 λ + 6) · max λ (log m) + 2 λ + 4 + log n` encoded bits, satisfies programming correctness, is
pseudorandom, and has `√(n/m)/2`-XOR functional programming privacy.

Lengths and error: at security parameter `λ` the valid points are the `log n`-bit words other than
the all-ones word (`n - 1` points; `log n = binBits λ` is `O(log λ)`, as `n ≤ m` for large `λ`)
and `outLen λ = 1`.
The error `√(n/m)/2` tends to `0` by `hmany`, so it is below one for all large `λ`; at a `λ` with
`m ≤ n/4` it is at least one, and privacy says nothing there.

Compared with the paper: the privacy error is half the paper's `√(n/m)`; pseudorandomness is part
of the paper's proof (a PPPRF is a PRF) rather than of its statement; both PRFs are the GGM tree
of a length-doubling pseudorandom generator, of depth `max λ (log m)` on padded inputs, instead of
arbitrary secure (puncturable) PRFs. The key sizes are the performance bullets stated before
Theorem 5.1 for the GGM instance, "a normal key has size `λ`" and "a programmed key has size
`O(λ log n)`". The paper's `msk = (psk, xsk, s)`, like this master key, has `2 λ + log n` bits. A
programmed key holds a co-path seed per level of the padded tree, so it has at most
`4 λ² + 8 λ + 4 + log n` bits once `m ≤ 2 ^ λ`, which holds for all large `λ` as `m` is
polynomially bounded (`Cslib.Crypto.GGM.smallDomainPRF_keySizeBounded`). -/
theorem PseudorandomGenerator.smallDomainPRF_secure
    {generator : List Bool → List Bool} {length : ℕ → ℕ}
    (hgenerator : PseudorandomGenerator generator length) (hdouble : ∀ n, 2 * n ≤ length n)
    {binBits ballBits : ℕ → ℕ}
    (hbinBits : ComputableInPolyTime binBits encUnary encUnary)
    (hballBits : ComputableInPolyTime ballBits encUnary encUnary)
    (hballs : PolynomiallyBounded fun n => 2 ^ ballBits n)
    (hmany : ∀ c : ℕ, ∀ᶠ n in Filter.atTop, c * 2 ^ binBits n * Nat.log 2 n ≤ 2 ^ ballBits n) :
    (smallDomainPRF generator binBits ballBits).IsPPT encSmallDomainKey encSmallDomainProgKey ∧
      (smallDomainPRF generator binBits ballBits).KeySizeBounded encSmallDomainKey
        encSmallDomainProgKey (fun n => 4 * n + 2 + binBits n)
        (fun n => (4 * n + 6) * max n (ballBits n) + 2 * n + 4 + binBits n) ∧
      (smallDomainPRF generator binBits ballBits).ProgrammingCorrect ∧
      (smallDomainPRF generator binBits ballBits).Pseudorandom ∧
      (smallDomainPRF generator binBits ballBits).XorFunctionalProgPrivate encSmallDomainProgKey
        (binBallError binBits ballBits) := by
  have hbinLe : ∀ᶠ n in Filter.atTop, binBits n ≤ n := by
    filter_upwards [PolynomiallyBounded.eventually_lt_two_pow hballs, hmany 1,
      Filter.eventually_ge_atTop 2] with n hball hbin hn
    have hle : 2 ^ binBits n ≤ 2 ^ ballBits n :=
      (Nat.le_mul_of_pos_right _ (Nat.log_pos one_lt_two hn)).trans (by simpa using hbin)
    exact ((Nat.pow_lt_pow_iff_right one_lt_two).1 (hle.trans_lt hball)).le
  exact ⟨GGM.smallDomainPRF_isPPT hgenerator.polyTime hbinBits hballBits hballs,
    smallDomainPRF_keySizeBounded generator binBits ballBits,
    hgenerator.smallDomainPRF_programmingCorrect hdouble hbinBits hballBits hballs hmany,
    hgenerator.smallDomainPRF_pseudorandom hdouble hbinBits hballBits hbinLe hballs,
    hgenerator.smallDomainPRF_xorFunctionalProgPrivate hdouble hbinBits hballBits hballs⟩

end Cslib.Crypto
