/-
Copyright (c) 2026 Bo Peng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Peng
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.ProgrammablePRF.KeySize
public import CslibFrontier.Crypto.Computational.PuncturablePRF.Scheme
public import CslibFrontier.Foundations.Data.BitString.List.Binary
public import CslibFrontier.Languages.Probabilistic.RejectionSampling
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Probability.BitString
import CslibFrontier.Tactic.EncLen

/-!
# A small-domain programmable PRF (Figure 2, GGM instance)

Figure 2 of Ghoshal, Zhou, Shi and Peng [GhoshalZhouShiPeng2025] (Section 5.1), instantiated with
the GGM tree of a length-doubling generator as both the puncturable PRF `pPRF` and the padding PRF
`xPRF`, and the key sizes of the scheme.

At security parameter `n` there are `2 ^ binBits n` bins (the paper's `n`, with
`ℓin = binBits n`) and `2 ^ ballBits n` balls (the paper's `m`). A master key `SmallDomainKey`
holds a GGM key `puncturable`, a GGM key `padding` and an offset word `offset` of `binBits n` bits.
Ball `w` (a word of `ballBits n` bits) lands in bin `(leafBin y + offset) mod 2 ^ binBits n`,
where `y = GGM.eval generator puncturable (padTo n w)` and `leafBin y` is the number written by the
first `binBits n` bits of `y`. The output at a point `x` (a word of `binBits n` bits other than all
ones, which is the special bin `2 ^ binBits n - 1`) is the parity of the load of bin `x` XORed with
the first bit of `GGM.eval generator padding (padTo n x)`. Programming chooses the target bin (`x`
if the value changes, the special bin otherwise), punctures the GGM key at a uniform ball of that
bin, and keeps the padding key and the offset.

## Deviations from Section 5.1

* **Both PRFs on padded inputs, and larger programmed keys.** The paper's `pPRF` has domain
  `{0, …, m − 1}`, a GGM tree of depth `log m`. Here ball `w` is evaluated at
  `padTo n w = w ++ 0^(n - ballBits n)`, so the GGM tree has depth `max n (ballBits n)`: `n` (the
  security parameter) once `m ≤ 2 ^ n`, which holds for all large `n` when `m` is polynomially
  bounded, and `ballBits n` otherwise. The padding PRF likewise evaluates the GGM tree at
  `padTo n x` and keeps the first bit of the leaf. A punctured key holds the padded ball and one
  co-path seed per level, so a programmed key is quadratic in `n` instead of the paper's
  `O(λ log n)` (#12289); the bounds are below. The padding lets the proofs use the library's GGM
  pseudorandomness (`PseudorandomGenerator.ggm`, for `n`-bit inputs) unchanged.
* **GGM for both PRFs, and the leaf length.** Figure 2 takes any puncturable PRF and any PRF; here
  both are GGM trees of one generator, as #12289 plans, so the results are stated for GGM. A leaf
  has `n` bits, and the bin of a ball is read from the first `binBits n` bits of its leaf
  (`leafBin`), where the paper's `pPRF` outputs a bin of `log₂` of the number of bins bits.
* **Choosing a uniform ball of a bin.** Exact uniform sampling from a set whose size is not a power
  of two is impossible in strict PPT; `punctureInBin` samples a uniform index with the capped
  rejection sampler `ProbComp.sampleUniformFinTrials` with `n` trials, and outputs `⊥` (`none`) also
  when all trials fail (probability at most `2⁻ⁿ`). On success the ball is exactly uniform.
* **Bins as numbers.** A bin is a natural number below `2 ^ binBits n`, read from words most
  significant bit first (`BitString.binaryValue`); the offset is a word of `binBits n` bits.
* **Running time.** The paper's bullet "`Eval`, `PEval` and `Prog` take `O(m · log n) · T_PRG(λ)`
  time" is not formalized beyond strict PPT
  (`CslibFrontier.Crypto.Computational.ProgrammablePRF.SmallDomainEfficiency`); with the padded
  tree, evaluating a ball costs `max n (ballBits n)` generator calls instead of `log m`.

## Main definitions

* `Cslib.Crypto.GGM.smallDomainPRF`: Figure 2 on GGM, as a `ProgrammablePRF`.
* `Cslib.Crypto.GGM.punctureInBin`: puncture at a uniform ball of a given bin.

## Main results

* `Cslib.Crypto.GGM.smallDomainPRF_keySizeBounded`: the key sizes of Section 5.1 on the padded
  tree, for every generator. A programmed key has at most
  `(4 n + 6) · max n (ballBits n) + 2 n + 4 + binBits n` encoded bits, which is
  `4 n² + 8 n + 4 + binBits n` once `m ≤ 2 ^ n`, instead of the paper's `O(λ log n)`, that is
  `O(n · binBits n)` in this notation (#12289). A master key has at most `4 n + 2 + binBits n`
  encoded bits; the paper's bullet says `λ`, while its `msk = (psk, xsk, s)`, like this one, has
  `2 λ + log n` bits.

Key sizes are what distinguishes Figure 2 from the truth-table scheme of
`CslibFrontier.Crypto.Computational.ProgrammablePRF.Basic` (its section "Key size"), which on
this domain of `2 ^ binBits n - 1` points stores one bit per point. A programmed key here has
fewer bits than that table only once there are more than about `n²` bins (`4 n²` counting the
encoding's framing), against about `n log m` for the paper's tree of depth `log m`.

The other results of Section 5.1 for this scheme are in
`CslibFrontier.Crypto.Computational.ProgrammablePRF.SmallDomainEfficiency` (strict PPT),
`CslibFrontier.Crypto.Computational.ProgrammablePRF.SmallDomainCorrect` (programming correctness,
from Theorem 5.1) and
`CslibFrontier.Crypto.Computational.ProgrammablePRF.SmallDomainPseudorandom` (pseudorandomness).
Theorem 5.1's XOR functional programming privacy is in
`CslibFrontier.Crypto.Computational.ProgrammablePRF.SmallDomainPrivacy`, the whole of Theorem 5.1
with the key sizes in `CslibFrontier.Crypto.Computational.ProgrammablePRF.SmallDomainSecurity`, and
Corollary 5.2 in `CslibFrontier.Crypto.Computational.ProgrammablePRF.SmallDomainRandomSim`; the
results inventory registers them as `small-domain-pprf` and `small-domain-pprf-random-sim`.

## References

* [A. Ghoshal, M. Zhou, E. Shi, B. Peng, *Pseudorandom Functions with Weak Programming Privacy and
  Applications to Private Information Retrieval*][GhoshalZhouShiPeng2025], Section 5.1, Figure 2.
-/

@[expose] public section

namespace Cslib.Crypto.GGM

open Probability Turing.MultiTapeTM BitString
open scoped NNReal

/-! ### Words, balls and bins -/

/-- Pad a word with `false` bits to `n` bits; longer words are unchanged. -/
def padTo (n : ℕ) (w : List Bool) : List Bool := w ++ List.replicate (n - w.length) false

/-- Padding a word of at most `n` bits gives `n` bits. -/
theorem length_padTo {n : ℕ} {w : List Bool} (hw : w.length ≤ n) : (padTo n w).length = n := by
  simp only [padTo, List.length_append, List.length_replicate]
  omega

/-- Padding is injective on words of one length. -/
theorem padTo_injective_of_length_eq {n : ℕ} {u v : List Bool} (hlen : u.length = v.length)
    (h : padTo n u = padTo n v) : u = v :=
  (List.append_inj h hlen).1

/-- The words of `k` bits in increasing binary order (most significant bit first): the balls. -/
def allWords (k : ℕ) : List (List Bool) := (List.range (2 ^ k)).map (binaryWord k)

/-- Every ball has `k` bits. -/
theorem length_of_mem_allWords {k : ℕ} {w : List Bool} (hw : w ∈ allWords k) :
    w.length = k := by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hw
  exact length_binaryWord (List.mem_range.1 hi)

/-- The bin of a leaf before the offset: the number written by its first `binBits` bits. -/
def leafBin (binBits : ℕ) (leaf : List Bool) : ℕ := binaryValue (leaf.take binBits)

/-- A bin index has `binBits` bits. -/
theorem leafBin_lt (binBits : ℕ) (leaf : List Bool) : leafBin binBits leaf < 2 ^ binBits :=
  (binaryValue_lt_two_pow _).trans_le (Nat.pow_le_pow_right two_pos (List.length_take_le _ _))

/-- Shift a bin by the number written by `offset`, modulo `2 ^ binBits`. -/
def shiftBin (binBits bin : ℕ) (offset : List Bool) : ℕ := (bin + binaryValue offset) % 2 ^ binBits

/-- The special bin `2 ^ binBits - 1`, written by the all-ones word, reserved for programming. -/
def specialBin (binBits : ℕ) : ℕ := 2 ^ binBits - 1

/-- A master key of Figure 2 on GGM. -/
structure SmallDomainKey where
  /-- The GGM key of the puncturable PRF `pPRF` that throws the balls. -/
  puncturable : List Bool
  /-- The GGM key of the padding PRF `xPRF`. -/
  padding : List Bool
  /-- The offset `s`, a word of `binBits n` bits. -/
  offset : List Bool
  deriving DecidableEq

/-- Encoding of `SmallDomainKey`: `puncturable`, `padding` (both `encBits`, framed) and `offset`
(`encBits`). -/
enc_structure encSmallDomainKey : SmallDomainKey where
  puncturable : encBits,
  padding : encBits,
  offset : encBits

/-- A programmed key of Figure 2 on GGM (when programming succeeds). -/
structure SmallDomainProgKey where
  /-- The GGM key punctured at one ball. -/
  punctured : PuncturedKeyWord
  /-- The GGM key of the padding PRF. -/
  padding : List Bool
  /-- The offset. -/
  offset : List Bool
  deriving DecidableEq

/-- Encoding of `SmallDomainProgKey`: `punctured` (`encPuncturedKeyWord`, framed), `padding`
(`encBits`, framed) and `offset` (`encBits`). -/
enc_structure encSmallDomainProgKey : SmallDomainProgKey where
  punctured : encPuncturedKeyWord,
  padding : encBits,
  offset : encBits

variable (generator : List Bool → List Bool) (binBits ballBits : ℕ → ℕ)

/-- The balls that the GGM key `key` with offset `offset` throws into bin `target`. -/
def ballsInBin (n : ℕ) (key offset : List Bool) (target : ℕ) : List (List Bool) :=
  (allWords (ballBits n)).filter fun ball =>
    shiftBin (binBits n) (leafBin (binBits n) (eval generator key (padTo n ball))) offset = target

/-- The parity of the load of bin `target` (the paper's `Parity(x)`). -/
def binParity (n : ℕ) (key offset : List Bool) (target : ℕ) : Bool :=
  (ballsInBin generator binBits ballBits n key offset target).length % 2 == 1

/-- The padding bit `xPRF(xsk, x)`: the first bit of the GGM leaf of `padTo n x`. -/
def paddingBit (n : ℕ) (padding x : List Bool) : Bool :=
  (eval generator padding (padTo n x)).headD false

/-- Evaluation of Figure 2: the one-bit word `Parity(x) ⊕ xPRF(xsk, x)`. -/
def smallDomainEval (n : ℕ) (msk : SmallDomainKey) (x : List Bool) : List Bool :=
  [binParity generator binBits ballBits n msk.puncturable msk.offset (binaryValue x) ^^
    paddingBit generator n msk.padding x]

/-- Puncture the GGM key `key` at a uniform ball of bin `target`, or return `none` when the bin is
empty or the `n`-trial rejection sampler for the ball's index fails. -/
noncomputable def punctureInBin (n : ℕ) (key offset : List Bool) (target : ℕ) :
    ProbComp (Option PuncturedKeyWord) :=
  let balls := ballsInBin generator binBits ballBits n key offset target
  if balls = [] then pure none else do
    let index? ← ProbComp.sampleUniformFinTrials balls.length n
    pure (index?.map fun index => ggmPunctureWord generator key (padTo n balls[index]))

/-- Programming of Figure 2: target the bin of `x` if `v` differs from the current value at `x`,
and the special bin otherwise; puncture at a uniform ball of the target bin. -/
noncomputable def smallDomainProg (n : ℕ) (msk : SmallDomainKey) (x v : List Bool) :
    ProbComp (Option SmallDomainProgKey) := do
  let target := if v = smallDomainEval generator binBits ballBits n msk x then
    specialBin (binBits n) else binaryValue x
  let punctured? ← punctureInBin generator binBits ballBits n msk.puncturable msk.offset target
  pure (punctured?.map fun punctured => ⟨punctured, msk.padding, msk.offset⟩)

/-- The parity of the load of bin `target` computed from a punctured key: balls at which the
punctured key evaluates to `none` are not counted. -/
def puncturedParity (n : ℕ) (punctured : PuncturedKeyWord) (offset : List Bool) (target : ℕ) :
    Bool :=
  ((allWords (ballBits n)).filter fun ball =>
    match ggmEvalPuncWord generator punctured (padTo n ball) with
    | some leaf => shiftBin (binBits n) (leafBin (binBits n) leaf) offset = target
    | none => false).length % 2 == 1

/-- Programmed evaluation of Figure 2: the one-bit word `Parity(x) ⊕ xPRF(xsk, x)`, with the parity
computed from the punctured key. -/
def smallDomainPEval (n : ℕ) (sk : SmallDomainProgKey) (x : List Bool) : List Bool :=
  [puncturedParity generator binBits ballBits n sk.punctured sk.offset (binaryValue x) ^^
    paddingBit generator n sk.padding x]

/-- **Figure 2 on GGM** ([GhoshalZhouShiPeng2025], Section 5.1): the one-bit programmable PRF
(`outLen n = 1`) on the domain of `binBits n`-bit words other than the all-ones word, with
`2 ^ ballBits n` balls. The definition takes any `binBits` and `ballBits`; the results of
Section 5.1 assume `2 ^ binBits n` and `2 ^ ballBits n` polynomially bounded, so that points have
`O(log n)` bits. -/
noncomputable def smallDomainPRF : ProgrammablePRF SmallDomainKey SmallDomainProgKey where
  valid n x := x.length == binBits n && x != List.replicate (binBits n) true
  outLen _ := 1
  gen n := do
    let puncturable ← BitString.sampleList n
    let padding ← BitString.sampleList n
    let offset ← BitString.sampleList (binBits n)
    pure ⟨puncturable, padding, offset⟩
  eval := smallDomainEval generator binBits ballBits
  prog := smallDomainProg generator binBits ballBits
  peval := smallDomainPEval generator binBits ballBits
  eval_length _ _ _ _ _ := rfl
  peval_length _ _ _ _ := rfl

/-! ### Key sizes -/

/-- A master key that `gen n` can output has GGM keys of `n` bits and an offset of `binBits n`
bits. -/
private theorem length_of_mem_support_smallDomainGen {n : ℕ} {msk : SmallDomainKey}
    (hmsk : msk ∈ (ProbComp.eval ((smallDomainPRF generator binBits ballBits).gen n)).support) :
    msk.puncturable.length = n ∧ msk.padding.length = n ∧ msk.offset.length = binBits n := by
  simp only [smallDomainPRF, ProbComp.eval_bind, ProbComp.eval_pure, eval_sampleList,
    PMF.mem_support_bind_iff, PMF.support_pure, Set.mem_singleton_iff] at hmsk
  obtain ⟨p, hp, q, hq, o, ho, rfl⟩ := hmsk
  exact ⟨length_of_mem_support_uniformList hp, length_of_mem_support_uniformList hq,
    length_of_mem_support_uniformList ho⟩

/-- A key that `punctureInBin` can output is the GGM key punctured at a padded ball. -/
private theorem eq_ggmPunctureWord_of_mem_support_punctureInBin {n : ℕ}
    {key offset : List Bool} {target : ℕ} {punctured? : Option PuncturedKeyWord}
    (h : punctured? ∈
      (ProbComp.eval (punctureInBin generator binBits ballBits n key offset target)).support) :
    ∀ punctured ∈ punctured?, ∃ ball ∈ allWords (ballBits n),
      punctured = ggmPunctureWord generator key (padTo n ball) := by
  intro punctured hpunctured
  simp only [punctureInBin] at h
  split_ifs at h with hempty
  · simp only [ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at h
    subst h
    simp at hpunctured
  · simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
      PMF.support_pure, Set.mem_singleton_iff] at h
    obtain ⟨index?, -, rfl⟩ := h
    obtain ⟨index, -, rfl⟩ := Option.mem_map.1 hpunctured
    refine ⟨_, ?_, rfl⟩
    exact List.mem_of_mem_filter (List.getElem_mem index.isLt)

/-- The encoded length of a programmed key of Figure 2 whose GGM key `key` is punctured at
`point`: each of the `point.length` levels contributes a co-path seed of at most `key.length` bits
and a bit of the point, each framed twice. -/
private theorem length_encSmallDomainProgKey_ggmPunctureWord_le
    (key point padding offset : List Bool) :
    (encSmallDomainProgKey ⟨ggmPunctureWord generator key point, padding, offset⟩).length ≤
      (4 * key.length + 6) * point.length + 2 * padding.length + offset.length + 4 := by
  have hcopath := length_encList_le encBits (ggmPunctureWord generator key point).copath
    (b := key.length) fun s hs => by
      simpa only [encBits_apply] using mem_copath_ggmPunctureWord_length_le generator key point s hs
  rw [length_copath_ggmPunctureWord] at hcopath
  have hring : (4 * key.length + 6) * point.length =
      2 * (point.length * (2 * key.length + 1)) + 4 * point.length := by ring
  enc_len [encSmallDomainProgKey_apply, encPuncturedKeyWord_apply, puncturedPoint_ggmPunctureWord]

/-- **Key sizes of Figure 2 on GGM, with balls padded to `n` bits** ([GhoshalZhouShiPeng2025],
Section 5.1, the bullets "a normal key has size `λ`" and "a programmed key has size
`O(λ log n)`"): a programmed key holds a co-path seed for each of the `max n (ballBits n)` levels
of the padded tree instead of `log m`, so it is quadratic in `n` once `m ≤ 2 ^ n` instead of the
paper's `O(λ log n)`, which is `O(n · binBits n)` here (#12289).

For every generator, a master key has at most `4 n + 2 + binBits n` encoded bits
(`encSmallDomainKey`: two GGM keys of `n` bits and the offset, each but the last framed), and a
programmed key at most `(4 n + 6) · max n (ballBits n) + 2 n + 4 + binBits n`
(`encSmallDomainProgKey`): the padded ball and its co-path seeds of at most `n` bits, the padding
key, the offset and framing. This is `4 n² + 8 n + 4 + binBits n` once `m ≤ 2 ^ n`, which holds
for all large `n` when `m` is polynomially bounded; otherwise balls are not padded. The master key
is the paper's `msk = (psk, xsk, s)`: the bullet says `λ`, while `msk` has `2 λ + log n` bits.

Length schedule and error: both bounds hold at every `n`, for any `binBits` and `ballBits`,
including ones for which the domain (`binBits n`-bit points other than the all-ones word, with
`outLen n = 1`) or the bounds are not polynomial in `n`; with polynomially many bins and balls,
as in Section 5.1, both are polynomial and `max n (ballBits n) = n` for all large `n`. There is no
error term. Every master key attains its bound, and a programmed key attains its bound when every
co-path seed has `n` bits, as when the generator's outputs on `n`-bit seeds have at least `2 n`
bits (the hypothesis `hdouble` of the correctness and pseudorandomness theorems); the tests check
both on concrete keys. -/
theorem smallDomainPRF_keySizeBounded :
    (smallDomainPRF generator binBits ballBits).KeySizeBounded encSmallDomainKey
      encSmallDomainProgKey (fun n => 4 * n + 2 + binBits n)
      (fun n => (4 * n + 6) * max n (ballBits n) + 2 * n + 4 + binBits n) where
  master n msk hmsk := by
    obtain ⟨hp, hq, ho⟩ := length_of_mem_support_smallDomainGen generator binBits ballBits hmsk
    enc_len [encSmallDomainKey_apply]
  programmed n msk hmsk x v _ _ sk hsk := by
    obtain ⟨hp, hq, ho⟩ := length_of_mem_support_smallDomainGen generator binBits ballBits hmsk
    simp only [smallDomainPRF, smallDomainProg, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.mem_support_bind_iff, PMF.support_pure, Set.mem_singleton_iff] at hsk
    obtain ⟨punctured?, hpunctured?, hsk⟩ := hsk
    obtain ⟨punctured, rfl, rfl⟩ := Option.map_eq_some_iff.1 hsk.symm
    obtain ⟨ball, hball, rfl⟩ :=
      eq_ggmPunctureWord_of_mem_support_punctureInBin generator binBits ballBits hpunctured?
        punctured rfl
    have hpoint : (padTo n ball).length = max n (ballBits n) := by
      simp only [padTo, List.length_append, List.length_replicate, length_of_mem_allWords hball]
      omega
    have hkey := length_encSmallDomainProgKey_ggmPunctureWord_le generator msk.puncturable
      (padTo n ball) msk.padding msk.offset
    rw [hp, hq, ho, hpoint] at hkey
    omega

end Cslib.Crypto.GGM
