/-
Copyright (c) 2026 Bo Peng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Peng
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Nonuniform.RandomToRandom
public import CslibFrontier.Crypto.Computational.OneWay
public import CslibFrontier.Crypto.Computational.ProgrammablePRF.Parallel
public import CslibFrontier.Crypto.Computational.ProgrammablePRF.Pseudorandom
public import CslibFrontier.Crypto.Computational.ProgrammablePRF.SmallDomainRandomSim
import Cslib.Foundations.Data.Nat.Asymptotics
import CslibFrontier.Crypto.Computational.Commitment
import CslibFrontier.Crypto.Computational.ProgrammablePRF.ParallelEfficiency
import CslibFrontier.Crypto.Computational.ProgrammablePRF.ParallelPrivacy
import CslibFrontier.Crypto.Computational.ProgrammablePRF.ParallelPseudorandom
import CslibFrontier.Crypto.Computational.ProgrammablePRF.SmallDomainSecurity

/-!
# Figure 7 on Figure 2 from a one-way function (the PRF and privacy claims of Corollary 5.4)

Corollary 5.4 of Ghoshal, Zhou, Shi and Peng [GhoshalZhouShiPeng2025] (Section 5.2): if one-way
functions exist, there is a PRF with `δ̃`-general functional programming privacy with respect to a
simulator that outputs a random string of the appropriate length. The paper introduces it with
"Using Theorem 5.2 as the underlying PPPRF, and setting `δ̃ = ℓout · δ`" (its Theorem 5.2 is
Corollary 5.2, proved under that name in Appendix B.1), so the PRF is Figure 7
(`Cslib.Crypto.ProgrammablePRF.parallel`) applied to Figure 2 on GGM
(`Cslib.Crypto.GGM.smallDomainPRF`), as here. We write `λ` for the security parameter (`n` in the
code), `n = 2 ^ binBits λ` for the number of bins, `m = 2 ^ ballBits λ` for the number of balls and
`ℓout = outLen λ` for the number of output bits. The paper's error is
`δ̃ = ℓout · δ = ℓout · √(n/m)`; the error here is `ℓout · √(n/m)/2`, half of it, as in Theorem 5.1
here. The simulator outputs uniform strings by definition: per copy those of Corollary 5.2
(`Cslib.Crypto.GGM.smallDomainRandomSim`), and a uniform pad
(`Cslib.Crypto.ProgrammablePRF.parallelSim`). This module proves the corollary's PRF and privacy
claims and its bound on normal keys; its bounds on programmed keys and on running time stay open in
#12289 (last two deviations below).

## Parameters
Section 5.1 sets `m = n/δ²` for `δ`-security, so Corollary 5.4 takes `m = ℓout² · n / δ̃²` for its
error `δ̃`. Such an `m` need not satisfy Theorem 5.1's `m = ω(n log λ)`, which programming
correctness uses (with `ℓout` and `δ̃` constant it is `Θ(n)`). Conversely, `m = ω(n log λ)` alone
does not make the error `ℓout · √(n/m)/2` small: it is below one only if `m > ℓout² · n / 4`, so
with `ℓout = λ`, about `λ` bins and about `n log² λ` balls it tends to infinity. The first two main
results assume instead that `max (ℓout², 1) · n · λ ≤ m` for all large `λ`. Through its factor `λ`,
this implies `m = ω(n log λ)` (proved here, so it replaces that hypothesis) and bounds the error by
`1/(2√λ)`, which they state. A factor `g(λ) = ω(log λ)` growing more slowly would give both too,
with the bound `1/(2√g(λ))`; `λ` keeps the statement free of a further parameter. With `ℓout = λ`
and `n ≈ λ³` the hypothesis asks `m ≥ λ⁶`, still polynomial (the tests' instance).

Remark, not proved here: since the error decreases in `m`, a target `ε(λ)` for it with
`1/poly(λ) ≤ ε(λ) ≤ 1/(2√λ)` for all large `λ` is met, when `ℓout ≥ 1` and `n` is polynomially
bounded, by the least power of two `m ≥ ℓout² · n / (4 ε²)`, which is polynomially bounded and
satisfies the hypothesis (`ballBits` must also be computable in polynomial time from unary). For a
larger target the hypothesis asks more balls than the target needs, and it admits the paper's
`m = ℓout² · n / δ̃²` exactly when `δ̃ ≤ 1/√λ` (for `ℓout ≥ 1`); extra balls cost only running time,
which is not formalized.

## Main results

* `Cslib.Crypto.OneWay.exists_smallDomainParallel`: the PRF and privacy claims of Corollary 5.4 from
  a one-way function, the paper's assumption. One generator serves every choice of `binBits`,
  `ballBits` and `outLen` that satisfies the hypotheses above, with efficiency, key sizes,
  pseudorandomness, programming correctness, a strict-PPT simulator (which outputs uniform strings
  by definition), privacy with that simulator for the families of Definition 4.1, and the bound
  `1/(2√λ)` on the error.
* `Cslib.Crypto.PseudorandomGenerator.smallDomainParallel_secure`: the same for every secure
  length-doubling generator.
* `Cslib.Crypto.PseudorandomGenerator.smallDomainParallel_generalFunctionalProgPrivate`: privacy in
  the library's `GeneralFunctionalProgPrivate`, under Theorem 5.1's `m = ω(n log λ)` with `m`
  bounded by a polynomial in `λ` (see Parameters below), where the error need not be below one.
  That predicate quantifies over the length-preserving families that are random-to-random in the
  chosen-member sense, which include those of Definition 4.1 by the bridge below, and lets the
  simulator depend on the family.

The paper's proof (Appendix B.2) says that, given the proof of Theorem 5.3 and the simulator
construction, the corollary "is straightforward due to Theorem 5.2". The proofs here compose
Theorem 5.1 (`Cslib.Crypto.PseudorandomGenerator.smallDomainPRF_secure`), Corollary 5.2
(`Cslib.Crypto.PseudorandomGenerator.smallDomainPRF_xorProgPrivate_randomSim`), the chosen-member
steps of Theorem 5.3 (`Cslib.Crypto.ProgrammablePRF.parallel_functionalProgPrivateWith`, which
names the simulator, composed with the bridge
`Cslib.Crypto.FunctionFamily.NonuniformRandomToRandom.randomToRandom`, and
`Cslib.Crypto.ProgrammablePRF.parallel_generalFunctionalProgPrivate`), and Figure 7's programming
correctness, strict PPT, key-size transfer and pseudorandomness.

## Deviations from Corollary 5.4

* **Assumption.** `Cslib.Crypto.OneWay.exists_smallDomainParallel` assumes a one-way function, as
  the paper does, and uses the library's generator from it, which stretches `s`-bit seeds to
  `3 s + 1` bits (`Cslib.Crypto.OneWay.exists_pseudorandomGenerator_three_mul`). The other results
  assume a secure length-doubling generator (`PseudorandomGenerator generator length` with
  `2 s ≤ length s`), from which GGM is built.
* **Parameters.** In the first two results the number of balls satisfies
  `max (ℓout², 1) · n · λ ≤ m` for all large `λ` (above), in place of the paper's
  `m = ℓout² · n / δ̃²`; the third assumes Theorem 5.1's `m = ω(n log λ)`. All three bound `m` by a
  polynomial in `λ`, where Theorem 5.1 and Corollary 5.2 bound it by a polynomial in the domain
  size `n`. When `n` is polynomially bounded in `λ`, the paper's bound implies this one, but not
  conversely: `n = 4` and `m = 2 ^ (⌊log₂ λ⌋ + 1)` satisfy the third result's hypotheses on `m`.
* **Error.** The error is `ℓout · √(n/m)/2`, half the paper's `δ̃ = ℓout · √(n/m)`, as in
  Theorem 5.1 here (`Cslib.Crypto.GGM.binBallError`).
* **Figure 2 as formalized.** The deviations of `Cslib.Crypto.GGM.smallDomainPRF` (results entry
  `small-domain-pprf`) apply. Both PRFs of Figure 2 are GGM trees of one generator, evaluated at
  points padded with zeros to `λ` bits, so the tree has depth `max λ (log m)` and a programmed key
  of each copy holds `max λ (log m)` co-path seeds instead of `log m` (`λ` of them once
  `m ≤ 2 ^ λ`). The bin of a ball is read from the first `log n` bits of its `λ`-bit leaf.
  Programming draws the ball of a bin with a capped rejection sampler of `λ` trials, which outputs
  `⊥` also when every trial fails (probability at most `2^-λ`).
* **Random-to-random families.** Definition 4.1 is read member by member against the library's
  non-uniform distinguishers (`Cslib.Crypto.FunctionFamily.NonuniformRandomToRandom`): for every
  sequence of members with polynomially bounded indices, uniform strict-PPT tests with polynomially
  bounded advice. The bridge `Cslib.Crypto.FunctionFamily.NonuniformRandomToRandom.randomToRandom`
  derives the chosen-member form `Cslib.Crypto.FunctionFamily.RandomToRandom` that the proof of
  Theorem 5.3 uses (its step from Hybrid 4 to Hybrid 5), with the same `δ′`. One strict-PPT machine
  evaluates every member of `F` from its index (`FunctionFamily.IsPPT`). `F` need not preserve
  length, which Definition 4.2 assumes. The library's `GeneralFunctionalProgPrivate`, in
  `PseudorandomGenerator.smallDomainParallel_generalFunctionalProgPrivate`, quantifies over the
  length-preserving chosen-member families, which by the bridge include every length-preserving
  family of Definition 4.1.
* **Adversaries.** The one-way function and the generator are secure against uniform strict-PPT
  adversaries, and the pseudorandomness and privacy concluded hold against them, where the paper's
  adversaries are non-uniform; the distinguishers of Definition 4.1 have polynomially bounded
  advice.
* **Output length.** `outLen` is computable in polynomial time from the unary security parameter,
  where the paper asks only that `ℓout` be polynomially bounded; computability makes the simulator
  uniform.
* **Setting.** The deviations of the definitions in
  `CslibFrontier.Crypto.Computational.ProgrammablePRF.Basic` apply: evaluation is deterministic, the
  lengths are fixed before the simulator, the adversary names the member of `F` by its index, and a
  programming point outside the domain makes both privacy experiments output `false`. Programming
  outputs `⊥` when the programming of some copy does, a case Figure 7 leaves implicit.
* **Simulator output.** "A random string of appropriate length" is read as uniform components of
  fixed lengths inside a fixed framing: the encoded simulator output also has field framing and the
  zeros that pad each ball to `λ` bits. The ideal experiment hands it to the adversary as `some sk`,
  as it hands over every simulated key.
* **Key sizes.** The paper's bullets are "a normal key has size `O(ℓout · λ)`" and "a programmed key
  has size `O(λ · ℓout · log n)`". Here a master key has at most `ℓout · (16 λ + 4 log n + 11) + 1`
  encoded bits, which is `O(ℓout · λ)` as in the paper when `ℓout ≥ 1`, since `n` is polynomially
  bounded (with `ℓout = 0` it is the one bit of framing), and a
  programmed key at most `ℓout · ((16 λ + 24) · max λ (log m) + 8 λ + 4 log n + 19) + 1`, which is
  `ℓout · (16 λ² + 32 λ + 4 log n + 19) + 1` once `m ≤ 2 ^ λ` (for all large `λ`, as `m` is
  polynomially bounded): `O(ℓout · λ²)` because of the padded tree, instead of the paper's
  `O(λ · ℓout · log n)`, which stays open in #12289. The constant factors come from the encodings:
  the copies' keys are framed as list elements and the list is framed again as a field.
* **Running time.** The bound `O(n · log n · ℓout³ / δ̃²) · T_PRG(λ)` is not formalized and stays
  open in #12289; the results state only that the scheme's algorithms are strict PPT. With the
  padded tree, evaluating a ball costs `max λ (log m)` generator calls instead of `log m`.

## References

* [A. Ghoshal, M. Zhou, E. Shi, B. Peng, *Pseudorandom Functions with Weak Programming Privacy and
  Applications to Private Information Retrieval*][GhoshalZhouShiPeng2025], Section 5.1 (the choice
  `m = n/δ²`), Section 5.2, Corollary 5.4; Appendix B.2, the proof headed "Theorem 5.4".
-/

public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM GGM ProgrammablePRF
open scoped NNReal

/-- `m ≥ max (ℓout², 1) · n · λ` for all large `λ` implies `m = ω(n log λ)`, since
`c · log₂ λ ≤ λ` for all large `λ`. -/
private theorem many_of_eventually_le {binBits ballBits outLen : ℕ → ℕ}
    (h : ∀ᶠ n in Filter.atTop, max (outLen n ^ 2) 1 * 2 ^ binBits n * n ≤ 2 ^ ballBits n)
    (c : ℕ) : ∀ᶠ n in Filter.atTop, c * 2 ^ binBits n * Nat.log 2 n ≤ 2 ^ ballBits n := by
  filter_upwards [h, Nat.eventually_mul_log_le c one_lt_two] with n hn hlog
  calc c * 2 ^ binBits n * Nat.log 2 n = 2 ^ binBits n * (c * Nat.log 2 n) := by ring
    _ ≤ 2 ^ binBits n * n := Nat.mul_le_mul_left _ hlog
    _ ≤ max (outLen n ^ 2) 1 * 2 ^ binBits n * n := by
        rw [mul_assoc]
        exact Nat.le_mul_of_pos_left _ (one_pos.trans_le (le_max_right _ _))
    _ ≤ 2 ^ ballBits n := hn

/-- With `m ≥ max (ℓout², 1) · n · λ` balls at `λ > 0`, the error `ℓout · √(n/m)/2` is at most
`1/(2√λ)`. -/
private theorem outLen_mul_binBallError_le {binBits ballBits outLen : ℕ → ℕ} {n : ℕ} (hn : 0 < n)
    (h : max (outLen n ^ 2) 1 * 2 ^ binBits n * n ≤ 2 ^ ballBits n) :
    (outLen n : ℝ≥0) * binBallError binBits ballBits n ≤ (2 * NNReal.sqrt n)⁻¹ := by
  have hM : (0 : ℝ≥0) < 2 ^ ballBits n := by positivity
  have hn' : (0 : ℝ≥0) < n := by exact_mod_cast hn
  have hle : (outLen n : ℝ≥0) ^ 2 * 2 ^ binBits n * n ≤ 2 ^ ballBits n := by
    exact_mod_cast (Nat.mul_le_mul_right n (Nat.mul_le_mul_right _ (le_max_left _ 1))).trans h
  calc (outLen n : ℝ≥0) * binBallError binBits ballBits n
      = NNReal.sqrt ((outLen n : ℝ≥0) ^ 2 * (2 ^ binBits n / 2 ^ ballBits n)) / 2 := by
        rw [binBallError, NNReal.sqrt_mul, NNReal.sqrt_sq, mul_div_assoc]
    _ ≤ NNReal.sqrt (n : ℝ≥0)⁻¹ / 2 := by
        gcongr
        rw [← mul_div_assoc, div_le_iff₀ hM, ← div_eq_inv_mul, le_div_iff₀ hn']
        exact hle
    _ = (2 * NNReal.sqrt n)⁻¹ := by
        rw [NNReal.sqrt_inv, mul_inv, div_eq_mul_inv, mul_comm]

/-- **The PRF and privacy claims of Corollary 5.4** ([GhoshalZhouShiPeng2025], Section 5.2) from a
secure length-doubling generator, for Figure 7 on Figure 2 on GGM with balls padded to `λ` bits,
which makes programmed keys `O(ℓout · λ²)` bits instead of the paper's `O(λ · ℓout · log n)` (open
in #12289). Take `n = 2 ^ binBits` bins, `m = 2 ^ ballBits` balls and `ℓout = outLen` output bits,
with `binBits`, `ballBits` and `outLen` computable in polynomial time from unary, `m` polynomially
bounded and `max (ℓout², 1) · n · λ ≤ m` for all large `λ`. Then
`parallel (smallDomainPRF generator binBits ballBits) outLen` has:
1. strict-PPT algorithms (`ProgrammablePRF.IsPPT`), with master keys encoded by
   `encParallelKey encSmallDomainKey` and programmed keys by
   `encParallelProgKey encSmallDomainProgKey`;
2. master keys of at most `ℓout · (16 λ + 4 log n + 11) + 1` encoded bits, the paper's
   `O(ℓout · λ)` when `ℓout ≥ 1`, and programmed keys of at most
   `ℓout · ((16 λ + 24) · max λ (log m) + 8 λ + 4 log n + 19) + 1`
   (`ProgrammablePRF.KeySizeBounded`), which is `O(ℓout · λ²)`;
3. pseudorandomness (`ProgrammablePRF.Pseudorandom`: the paper's "a PRF");
4. programming correctness, which Theorem 5.3 claims for Figure 7;
5. a strict-PPT simulator `parallelSim outLen (smallDomainRandomSim binBits ballBits)`, which by
   definition outputs uniform strings (a uniform pad and, per copy, a uniform padded ball, uniform
   co-path seeds, a uniform padding key and a uniform offset);
6. for every `δ′` and every family `F` of PPT functions that is δ′-random-to-random in the sense of
   Definition 4.1, read member by member against distinguishers with polynomially bounded advice
   (`FunctionFamily.NonuniformRandomToRandom`), functional programming privacy with that simulator
   and error `ℓout · √(n/m)/2 + δ′`, whether or not `F` preserves length;
7. an error `ℓout · √(n/m)/2` of at most `1/(2√λ)` for all large `λ`, so it tends to zero.

Lengths and error: at security parameter `λ` the valid points are the `log n`-bit words other than
the all-ones word (`n - 1` points, Figure 7's domain `{0, …, n − 2}`) and there are
`ℓout = outLen λ` output bits. The hypothesis on `m` implies Theorem 5.1's `m = ω(n log λ)`, which
programming correctness uses.

Compared with the paper: the assumption is a length-doubling generator instead of a one-way function
(`OneWay.exists_smallDomainParallel` takes a one-way function); the number of balls is bounded below
as above, in place of the paper's `m = ℓout² · n / δ̃²` for error `δ̃`; the error is half the
paper's `δ̃ = ℓout · √(n/m)`; Figure 2 is as formalized in `smallDomainPRF` (GGM trees of depth
`max λ (log m)` on padded inputs, bins read from leaf prefixes, a capped sampler for the programmed
ball); the generator is secure against uniform strict-PPT adversaries, and the pseudorandomness and
privacy concluded hold against them, where the paper's adversaries are non-uniform; the running time
is stated only as strict PPT; and Definition 4.1, the setting (including programming points outside
the domain) and the simulator's random string are read as in the module documentation. -/
theorem PseudorandomGenerator.smallDomainParallel_secure
    {generator : List Bool → List Bool} {length : ℕ → ℕ}
    (hgenerator : PseudorandomGenerator generator length) (hdouble : ∀ n, 2 * n ≤ length n)
    {binBits ballBits outLen : ℕ → ℕ}
    (hbinBits : ComputableInPolyTime binBits encUnary encUnary)
    (hballBits : ComputableInPolyTime ballBits encUnary encUnary)
    (houtLen : ComputableInPolyTime outLen encUnary encUnary)
    (hballs : PolynomiallyBounded fun n => 2 ^ ballBits n)
    (hmany : ∀ᶠ n in Filter.atTop, max (outLen n ^ 2) 1 * 2 ^ binBits n * n ≤ 2 ^ ballBits n) :
    ((smallDomainPRF generator binBits ballBits).parallel outLen).IsPPT
        (encParallelKey encSmallDomainKey) (encParallelProgKey encSmallDomainProgKey) ∧
      ((smallDomainPRF generator binBits ballBits).parallel outLen).KeySizeBounded
        (encParallelKey encSmallDomainKey) (encParallelProgKey encSmallDomainProgKey)
        (fun n => outLen n * (16 * n + 4 * binBits n + 11) + 1)
        (fun n => outLen n * ((16 * n + 24) * max n (ballBits n) + 8 * n + 4 * binBits n + 19)
          + 1) ∧
      ((smallDomainPRF generator binBits ballBits).parallel outLen).Pseudorandom ∧
      ((smallDomainPRF generator binBits ballBits).parallel outLen).ProgrammingCorrect ∧
      IsPPTOn encUnary (encParallelProgKey encSmallDomainProgKey)
        (parallelSim outLen (smallDomainRandomSim binBits ballBits)) ∧
      (∀ {Index : Type} (encIndex : Index ↪ List Bool) (F : FunctionFamily Index)
        (δ' : ℕ → ℝ≥0), F.IsPPT encIndex → F.NonuniformRandomToRandom encIndex outLen δ' →
        ((smallDomainPRF generator binBits ballBits).parallel outLen).FunctionalProgPrivateWith
          (encParallelProgKey encSmallDomainProgKey) encIndex F
          (parallelSim outLen (smallDomainRandomSim binBits ballBits))
          (fun n => outLen n * binBallError binBits ballBits n + δ' n)) ∧
      ∀ᶠ n in Filter.atTop,
        (outLen n : ℝ≥0) * binBallError binBits ballBits n ≤ (2 * NNReal.sqrt n)⁻¹ := by
  obtain ⟨hP, hsize, hcorrect, hprf, -⟩ := hgenerator.smallDomainPRF_secure hdouble hbinBits
    hballBits hballs (many_of_eventually_le hmany)
  obtain ⟨hsim, hprivate⟩ :=
    hgenerator.smallDomainPRF_xorProgPrivate_randomSim hdouble hbinBits hballBits hballs
  refine ⟨parallel_isPPT _ outLen hP houtLen, ?_,
    parallel_pseudorandom _ outLen hP (fun _ => rfl) hprf houtLen,
    parallel_programmingCorrect _ outLen (fun _ => rfl) hcorrect houtLen.polynomiallyBounded,
    isPPTOn_parallelSim outLen hsim houtLen,
    fun encIndex F _ hF hrtr => parallel_functionalProgPrivateWith _ outLen hP (fun _ => rfl)
      hcorrect hsim hprivate houtLen encIndex F hF hrtr.randomToRandom, ?_⟩
  · convert parallel_keySizeBounded _ outLen (fun _ => rfl) hsize using 1 <;> funext n <;> ring
  · filter_upwards [hmany, Filter.eventually_ge_atTop 1] with n hn hpos
    exact outLen_mul_binBallError_le hpos hn

/-- **General functional programming privacy of Figure 7 on Figure 2, in the chosen-member form**:
a chosen-member form of the privacy claim of Corollary 5.4 ([GhoshalZhouShiPeng2025], Section 5.2),
stated with the library's `GeneralFunctionalProgPrivate`. With a secure length-doubling generator,
`n = 2 ^ binBits` bins and `m = 2 ^ ballBits` balls with Theorem 5.1's `m = ω(n log λ)`, `m` bounded
by a polynomial in `λ` (where Theorem 5.1 bounds it by a polynomial in `n`) and logarithms
computable in polynomial time, and `ℓout = outLen` output
bits computable in polynomial time from unary,
`parallel (smallDomainPRF generator binBits ballBits) outLen` has `(ℓout · √(n/m)/2)`-general
functional programming privacy in the library's sense (`GeneralFunctionalProgPrivate`).

That predicate quantifies over the families of PPT functions that preserve length and are
random-to-random in the chosen-member sense (`FunctionFamily.RandomToRandom`, where the
distinguisher chooses the member), and lets the simulator depend on the family, as Definition 4.2
does. By the bridge `FunctionFamily.NonuniformRandomToRandom.randomToRandom`, these families include
every length-preserving family of Definition 4.1 read as in
`PseudorandomGenerator.smallDomainParallel_secure`, which names the simulator, does not ask length
preservation and bounds the error, under a stronger hypothesis on `m`. The other deviations are
those of that theorem.

Lengths and error: the valid points are the `log n`-bit words other than the all-ones word and there
are `ℓout = outLen λ` output bits. The δ-loss `ℓout · √(n/m)/2`, half the paper's, is below one only
if `m > ℓout² · n / 4`, which `m = ω(n log λ)` does not give when `ℓout` grows; where it is at least
one, privacy says nothing. `PseudorandomGenerator.smallDomainParallel_secure` bounds it by
`1/(2√λ)` under a stronger hypothesis on `m`. -/
theorem PseudorandomGenerator.smallDomainParallel_generalFunctionalProgPrivate
    {generator : List Bool → List Bool} {length : ℕ → ℕ}
    (hgenerator : PseudorandomGenerator generator length) (hdouble : ∀ n, 2 * n ≤ length n)
    {binBits ballBits outLen : ℕ → ℕ}
    (hbinBits : ComputableInPolyTime binBits encUnary encUnary)
    (hballBits : ComputableInPolyTime ballBits encUnary encUnary)
    (houtLen : ComputableInPolyTime outLen encUnary encUnary)
    (hballs : PolynomiallyBounded fun n => 2 ^ ballBits n)
    (hmany : ∀ c : ℕ, ∀ᶠ n in Filter.atTop, c * 2 ^ binBits n * Nat.log 2 n ≤ 2 ^ ballBits n) :
    ((smallDomainPRF generator binBits ballBits).parallel outLen).GeneralFunctionalProgPrivate
      (encParallelProgKey encSmallDomainProgKey)
      (fun n => outLen n * binBallError binBits ballBits n) := by
  obtain ⟨hP, -, hcorrect, -, hprivate⟩ :=
    hgenerator.smallDomainPRF_secure hdouble hbinBits hballBits hballs hmany
  exact parallel_generalFunctionalProgPrivate _ outLen hP (fun _ => rfl) hcorrect hprivate houtLen

/-- **The PRF and privacy claims of Corollary 5.4** ([GhoshalZhouShiPeng2025], Section 5.2) **from a
one-way function**, the paper's assumption, for Figure 7 on Figure 2 on GGM with balls padded to `λ`
bits, which makes programmed keys `O(ℓout · λ²)` bits instead of the paper's `O(λ · ℓout · log n)`
(open in #12289). If a one-way function exists, then there is a generator such that, for all
`n = 2 ^ binBits` bins, `m = 2 ^ ballBits` balls and `ℓout = outLen` output bits with `binBits`,
`ballBits` and `outLen` computable in polynomial time from unary, `m` polynomially bounded and
`max (ℓout², 1) · n · λ ≤ m` for all large `λ`, the scheme
`parallel (smallDomainPRF generator binBits ballBits) outLen` is:
1. strict PPT, with master keys encoded by `encParallelKey encSmallDomainKey` and programmed keys by
   `encParallelProgKey encSmallDomainProgKey`;
2. with master keys of at most `ℓout · (16 λ + 4 log n + 11) + 1` encoded bits, the paper's
   `O(ℓout · λ)` when `ℓout ≥ 1`, and programmed keys of at most
   `ℓout · ((16 λ + 24) · max λ (log m) + 8 λ + 4 log n + 19) + 1`, which is `O(ℓout · λ²)`;
3. pseudorandom (the paper's "a PRF");
4. programming correct;
5. with a strict-PPT simulator `parallelSim outLen (smallDomainRandomSim binBits ballBits)`, which
   by definition outputs uniform strings;
6. for every `δ′` and every family `F` of PPT functions that is δ′-random-to-random in the sense of
   Definition 4.1, read member by member against distinguishers with polynomially bounded advice
   (`FunctionFamily.NonuniformRandomToRandom`), functionally programming private with that
   simulator and error `ℓout · √(n/m)/2 + δ′`, whether or not `F` preserves length: the paper's
   `δ̃`-general functional programming privacy, with an error half the paper's
   `δ̃ = ℓout · √(n/m)`;
7. with the error `ℓout · √(n/m)/2` at most `1/(2√λ)` for all large `λ`, so it tends to zero.

The generator is the library's pseudorandom generator from a one-way function, which stretches
`s`-bit seeds to `3 s + 1` bits, and does not depend on the parameters; the conclusions are those of
`PseudorandomGenerator.smallDomainParallel_secure`, with its lengths and error.

Compared with the paper: the number of balls is bounded below as above, in place of the paper's
`m = ℓout² · n / δ̃²`; the error is half the paper's `δ̃`; Figure 2 is as formalized in
`smallDomainPRF` (GGM trees of depth `max λ (log m)` on padded inputs, bins read from leaf prefixes,
a capped sampler for the programmed ball); the running time `O(n · log n · ℓout³ / δ̃²) · T_PRG(λ)`
is stated only as strict PPT and stays open in #12289; the one-way function is secure against
uniform strict-PPT adversaries, and the pseudorandomness and privacy concluded hold against them,
where the paper's adversaries are non-uniform; `ℓout` is computable in polynomial time; and
Definition 4.1, the setting (including programming points outside the domain) and the simulator's
random string are read as in the module documentation. -/
theorem OneWay.exists_smallDomainParallel {f : List Bool → List Bool} (hf : OneWay f) :
    ∃ generator : List Bool → List Bool, ∀ {binBits ballBits outLen : ℕ → ℕ},
      ComputableInPolyTime binBits encUnary encUnary →
      ComputableInPolyTime ballBits encUnary encUnary →
      ComputableInPolyTime outLen encUnary encUnary →
      PolynomiallyBounded (fun n => 2 ^ ballBits n) →
      (∀ᶠ n in Filter.atTop, max (outLen n ^ 2) 1 * 2 ^ binBits n * n ≤ 2 ^ ballBits n) →
      ((smallDomainPRF generator binBits ballBits).parallel outLen).IsPPT
          (encParallelKey encSmallDomainKey) (encParallelProgKey encSmallDomainProgKey) ∧
        ((smallDomainPRF generator binBits ballBits).parallel outLen).KeySizeBounded
          (encParallelKey encSmallDomainKey) (encParallelProgKey encSmallDomainProgKey)
          (fun n => outLen n * (16 * n + 4 * binBits n + 11) + 1)
          (fun n => outLen n * ((16 * n + 24) * max n (ballBits n) + 8 * n + 4 * binBits n + 19)
            + 1) ∧
        ((smallDomainPRF generator binBits ballBits).parallel outLen).Pseudorandom ∧
        ((smallDomainPRF generator binBits ballBits).parallel outLen).ProgrammingCorrect ∧
        IsPPTOn encUnary (encParallelProgKey encSmallDomainProgKey)
          (parallelSim outLen (smallDomainRandomSim binBits ballBits)) ∧
        (∀ {Index : Type} (encIndex : Index ↪ List Bool) (F : FunctionFamily Index)
          (δ' : ℕ → ℝ≥0), F.IsPPT encIndex → F.NonuniformRandomToRandom encIndex outLen δ' →
          ((smallDomainPRF generator binBits ballBits).parallel outLen).FunctionalProgPrivateWith
            (encParallelProgKey encSmallDomainProgKey) encIndex F
            (parallelSim outLen (smallDomainRandomSim binBits ballBits))
            (fun n => outLen n * binBallError binBits ballBits n + δ' n)) ∧
        ∀ᶠ n in Filter.atTop,
          (outLen n : ℝ≥0) * binBallError binBits ballBits n ≤ (2 * NNReal.sqrt n)⁻¹ := by
  obtain ⟨generator, hgenerator⟩ := hf.exists_pseudorandomGenerator_three_mul
  exact ⟨generator, fun hbinBits hballBits houtLen hballs hmany =>
    hgenerator.smallDomainParallel_secure (fun n => by omega) hbinBits hballBits houtLen hballs
      hmany⟩

end Cslib.Crypto
