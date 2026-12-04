/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.LWE.SearchToDecision
public import CslibFrontier.Crypto.Computational.Basic
public import CslibFrontier.Computability.Probabilistic.Parameter
public import CslibFrontier.Languages.Probabilistic.UniformNat
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
import CslibFrontier.Computability.Interactive.Security.Repeat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary.Decode
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.Repeat
import CslibFrontier.Computability.Probabilistic.Traverse
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Crypto.Game.CloseTo.UniformNat
import CslibFrontier.Crypto.Game.Statistical
import CslibFrontier.Crypto.Negligible.InversePolynomial
import CslibFrontier.Foundations.Data.List.OfFn
import CslibFrontier.Foundations.Data.List.OfFnGetD
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Repeat
import CslibFrontier.Languages.Probabilistic.Traverse
import CslibFrontier.Probability.Concentration
import CslibFrontier.Probability.IID
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.Union
import CslibFrontier.Probability.Product.Reindex
import CslibFrontier.Tactic.PPT

/-!
# Certified search-to-decision reduction for prime-modulus LWE

Building on the semantic coordinate-shift and secret-rerandomization trial laws in
`CslibFrontier.Crypto.Computational.LWE.SearchToDecision`, this module realizes the computable,
uniform strict-PPT word reduction `reduceSearchToDecisionWord` using approximate modular sampling
(`ProbComp.sampleModNat`), polynomial-time word arithmetic on decoded residue matrices
(`decodeZModRows`, `shiftRerandomizeRows`, `encodeNatRows`), and computable argmax selection
(`argmaxGuess`), proving:

* `Cslib.Crypto.PrimeLWE.isPPTOn_reduceSearchToDecisionWord` and
  `Cslib.Crypto.PrimeLWE.isPPT_reduceSearchToDecisionWord`: uniform strict PPT certificates for
  any unary polynomial-time schedules `n, m, q, N, width` and uniform strict PPT distinguisher.
* `Cslib.Crypto.PrimeLWE.searchToDecisionWord`: concrete finite success lower bound combining
  the Hoeffding bound with the total-variation approximation error
  `N * (m * (n + 1) + n * q * (n + m)) * (q / 2 ^ width)` from approximate `ZMod q` sampling.
* `Cslib.Crypto.PrimeLWE.primeDecisionLWE_of_primeSearchLWE`: an **unregistered average-case
  search-to-decision step** after `[Regev2009]` Lemma 4.2 (p. 31), deriving `PrimeDecisionLWE`
  from a uniform-polynomial-budget family of the novel assumption `PrimeSearchLWE` when `n, m, q`
  are computable in unary polynomial time (#3673, #5293).

## Main definitions

* `Cslib.Crypto.PrimeLWE.PrimeDecisionLWE`: asymptotic prime-modulus decision-LWE computational
  indistinguishability notion (`ComputationallyIndistinguishable` on encoded real vs. uniform
  ensembles).
* `Cslib.Crypto.PrimeLWE.PrimeSearchLWE`: uniform-secret negligible-success search-LWE assumption,
  novel to this library relative to `[Regev2009]` Section 2 (`LWE_{p,χ}`, p. 15).
* `Cslib.Crypto.PrimeLWE.decodeZModRows`, `Cslib.Crypto.PrimeLWE.encodeNatRows`,
  `Cslib.Crypto.PrimeLWE.unflattenRows`, `Cslib.Crypto.PrimeLWE.shiftRerandomizeRows`,
  `Cslib.Crypto.PrimeLWE.argmaxGuess`: computable residue-matrix codecs and argmax selection.
* `Cslib.Crypto.PrimeLWE.reduceSearchToDecisionWord`: computable search-to-decision reduction
  using `ProbComp.sampleModNat`.

## Main results

* `Cslib.Crypto.PrimeLWE.isPPTOn_reduceSearchToDecisionWord`,
  `Cslib.Crypto.PrimeLWE.isPPT_reduceSearchToDecisionWord`: uniform strict PPT certificates.
* `Cslib.Crypto.PrimeLWE.searchToDecisionWord`: concrete search success bound with TV error.
* `Cslib.Crypto.PrimeLWE.primeDecisionLWE_of_primeSearchLWE`: unregistered asymptotic average-case
  step after `[Regev2009]` Lemma 4.2 (p. 31) under `PrimeSearchLWE`.

## Source-to-Lean mapping and deviations

* [O. Regev, *On lattices, learning with errors, random linear codes, and cryptography*][Regev2009]
  (May 2, 2009 author PDF, `https://cims.nyu.edu/~regev/papers/qcrypto.pdf`), Section 2 (p. 15)
  and Lemma 4.2 (p. 31). `primeDecisionLWE_of_primeSearchLWE` is framed as an unregistered
  average-case step after Lemma 4.2 (no `CslibFrontierResults/` registration is claimed; the
  worst-case search Lemma 4.2 remains open):
  1. **Uniform secret and average-case distinguisher:** Regev's Lemma 4.2 takes an all-secret
     distinguisher with gap exponentially close to `1` (obtained from an average-case
     distinguisher via Lemma 4.1 on a non-negligible fraction of good secrets) and concludes a
     worst-case solver; here `PrimeDecisionLWE` and `PrimeSearchLWE` both use a uniform secret
     `s ← Fin (n κ) → ZMod (q κ)`, and Hoeffding amplification turns any non-negligible
     distinguishing advantage (`¬ Negligible`) directly into `> 1 / 4` search success.
  2. **Negligible vs. overwhelming search hardness and sample schedule:** `PrimeSearchLWE` fixes one
     sample count `m κ` and requires every uniform strict PPT `m κ`-sample solver to have
     `Negligible` success instead of failing to reach probability exponentially close to `1` over
     arbitrary polynomial sample counts, making `PrimeSearchLWE` novel to this library (stronger
     than Regev's uniform-PPT §2 definition only when quantified over all unary polynomial-time
     sample schedules `M` in a nondegenerate regime).
  3. **Sample blow-up and parameter regime:** `searchSamples (n κ) (q κ) (N κ) (m κ)` uses
     `(n κ * q κ + 1) * N κ * m κ` samples per run, under unary polynomial-time `n, m, q` with
     `Fact (Nat.Prime (q κ))` (without restricting `q ≤ poly(n)`), assuming `PrimeSearchLWE` over
     all unary polynomial-time sample schedules `M`.
  4. **Approximate sampling width:** Exact `ZMod q` draws are replaced by `ProbComp.sampleModNat`
     with unary polynomial-time bit-width schedule `width κ` so that the total-variation error
     `N * (m * (n + 1) + n * q * (n + m)) * (q / 2 ^ width)` stays `≤ 1 / 16`.
-/

public section

namespace Cslib.Crypto.PrimeLWE

open Probability Turing.MultiTapeTM Filter
open scoped ENNReal NNReal

/-! ### Asymptotic prime-modulus LWE definitions -/

/-- Asymptotic prime-modulus decision LWE ([Regev2009], Section 2, p. 15; Section 4, Lemma 4.1,
p. 30): the encoded real and uniform matrix ensembles are computationally indistinguishable against
uniform strict PPT distinguishers. -/
@[expose]
def PrimeDecisionLWE (n m q : ℕ → ℕ) [∀ κ, Fact (Nat.Prime (q κ))]
    (noise : (κ : ℕ) → PMF (ZMod (q κ))) : Prop :=
  ComputationallyIndistinguishable (realEnsemble n m q noise) (uniformEnsemble n m q)

/-- Asymptotic prime-modulus search LWE at sample schedule `m`, novel to this library relative to
`[Regev2009]` Section 2 (`A_{s,χ}` and `LWE_{p,χ}`, p. 15, May 2, 2009 author PDF).

Deviations from Regev's definition:
1. Draws the secret `s` uniformly at random from `Fin (n κ) → ZMod (q κ)` instead of quantifying
   over every `s ∈ ℤ_p^n`;
2. Requires every solver's success probability to be `Negligible` rather than ruling out algorithms
   succeeding with probability exponentially close to `1`;
3. Fixes prime modulus `q κ` (`Fact (Nat.Prime (q κ))`), sample count `m κ` (so a single-schedule
   instance only constrains solvers receiving `m κ` samples, whereas Regev's solver draws
   polynomially many samples as needed), arbitrary noise law `noise κ`, and uniform classical
   strict PPT solvers (`IsPPT encBits`).

Relation and plausibility: at a single schedule `m`, `PrimeSearchLWE n m q noise` only rules out
uniform strict PPT solvers using `m κ` samples (with negligible success on a uniform secret), and is
meaningful only when `m κ`, `n κ`, `q κ`, and `noise κ` make secret recovery nondegenerate (for
example, `m κ = 0` holds whenever `n κ` grows even for zero noise, since without samples a uniform
secret is guessed with probability `q κ ^ (-n κ)` while zero-noise `LWE_{p,χ}` is broken by
Gaussian elimination). Quantified over all unary polynomial-time sample schedules `M` (as assumed by
`primeDecisionLWE_of_primeSearchLWE`), the family is stronger than Regev's uniform-PPT §2 definition
for well-posed parameter and noise regimes: it rules out every uniform strict PPT solver using
polynomially many samples with non-negligible success, while random self-reducibility over `s` and
success amplification for the converse are standard in lattice cryptography and not proved in this
library; it is plausible for standard nondegenerate prime-modulus LWE regimes (such as discrete
Gaussian noise with prime `2 ≤ q ≤ poly(n)` `[Regev2009]`). -/
@[expose]
def PrimeSearchLWE (n m q : ℕ → ℕ) [∀ κ, Fact (Nat.Prime (q κ))]
    (noise : (κ : ℕ) → PMF (ZMod (q κ))) : Prop :=
  ∀ adversary : ℕ → List Bool → ProbComp (List Bool),
    IsPPT encBits adversary →
      Negligible fun κ =>
        Game.succProbability (searchGame (n κ) (m κ) (q κ) (noise κ) (adversary κ))

/-! ### Computable residue-matrix codecs, trial transforms, and argmax -/

/-- Decode a framed binary matrix word into rows of residues reduced modulo `q`. -/
@[expose]
def decodeZModRows (q : ℕ) (word : List Bool) : List (List ℕ) :=
  (frames word).map fun r => (frames r).map fun w => (decodeIntBin w % (q : ℤ)).toNat

/-- Encode rows of canonical residue naturals using the same binary-integer framing as
`encMatrix`. -/
@[expose]
def encodeNatRows (rows : List (List ℕ)) : List Bool :=
  encList (encList encIntBin) (rows.map fun row => row.map Int.ofNat)

/-- Group a flat list of residues into `m` rows of length `cols`. -/
@[expose]
def unflattenRows (m cols : ℕ) (flat : List ℕ) : List (List ℕ) :=
  (List.range m).map fun i => (flat.drop (i * cols)).take cols

/-- Re-randomize the secret by `s'` and shift column `j` by guess `g` and vector `r` on a block
of `m` rows modulo `q`. -/
@[expose]
def shiftRerandomizeRows (n m q j g : ℕ) (block : List (List ℕ)) (s' r : List ℕ) :
    List (List ℕ) :=
  (List.range m).map fun i =>
    let row := block.getD i []
    let dot := ((List.range n).map fun c => row.getD (c + 1) 0 * s'.getD c 0).sum
    let b' := (row.getD 0 0 + dot + (g + s'.getD j 0) * r.getD i 0) % q
    let a' := (List.range n).map fun c =>
      if c == j then (row.getD (c + 1) 0 + r.getD i 0) % q else row.getD (c + 1) 0 % q
    b' :: a'

/-- Absolute difference between two natural acceptance counts. -/
private def countDist (a b : ℕ) : ℕ :=
  if a < b then b - a else a - b

/-- Selection step for `argmaxGuess`. -/
private def argmaxStep (par : List ℕ × ℕ) (best g : ℕ) : ℕ :=
  if countDist (par.fst.getD best 0) par.snd < countDist (par.fst.getD g 0) par.snd then g else best

/-- Computably select an index `g < q` whose acceptance count in `counts` is farthest from `cU`
(returns `0` if `q = 0`). -/
@[expose]
def argmaxGuess (q cU : ℕ) (counts : List ℕ) : ℕ :=
  (List.range q).foldl
    (fun best g =>
      let dBest :=
        if counts.getD best 0 < cU then cU - counts.getD best 0 else counts.getD best 0 - cU
      let dG := if counts.getD g 0 < cU then cU - counts.getD g 0 else counts.getD g 0 - cU
      if dBest < dG then g else best) 0

/-- One uniform comparison trial drawing `m * (n + 1)` approximate residues modulo `q` via
`ProbComp.sampleModNat width q`. -/
private noncomputable def uniformTrialWord (κ m n q width : ℕ)
    (adversary : ℕ → List Bool → ProbComp Bool) : ProbComp Bool := do
  let flat ← OracleComp.replicate (m * (n + 1)) (ProbComp.sampleModNat width q)
  adversary κ (encodeNatRows (unflattenRows m (n + 1) flat))

/-- One coordinate trial for guess `g` at coordinate `j` on `block`, drawing approximate
re-randomization vector `s'` and column shift `r` via `ProbComp.sampleModNat width q`. -/
private noncomputable def coordTrialWord (κ n m q width : ℕ)
    (adversary : ℕ → List Bool → ProbComp Bool) (block : List (List ℕ)) (j g : ℕ) :
    ProbComp Bool := do
  let s' ← OracleComp.replicate n (ProbComp.sampleModNat width q)
  let r ← OracleComp.replicate m (ProbComp.sampleModNat width q)
  adversary κ (encodeNatRows (shiftRerandomizeRows n m q j g block s' r))

/-- Computable search-to-decision reduction using `ProbComp.sampleModNat width q` and
`argmaxGuess`, operating on decoded matrix rows. -/
private noncomputable def reduceSearchToDecisionRows (κ n m q N width : ℕ)
    (adversary : ℕ → List Bool → ProbComp Bool) (rows : List (List ℕ)) : ProbComp (List Bool) := do
  let cU ← OracleComp.countTrue N (uniformTrialWord κ m n q width adversary)
  let guesses ← (List.range n).mapM fun j => do
    let counts ← (List.range q).mapM fun g => do
      let res ← (List.range N).mapM fun t =>
        coordTrialWord κ n m q width adversary
          ((rows.drop (((j * q + g) * N + t) * m)).take m) j g
      return res.count true
    return argmaxGuess q cU counts
  return encList encIntBin (guesses.map Int.ofNat)

/-- Computable search-to-decision reduction using `ProbComp.sampleModNat width q` and
`argmaxGuess`. -/
noncomputable def reduceSearchToDecisionWord (κ n m q N width : ℕ)
    (adversary : ℕ → List Bool → ProbComp Bool) (word : List Bool) : ProbComp (List Bool) :=
  reduceSearchToDecisionRows κ n m q N width adversary (decodeZModRows q word)

/-! ### Polynomial-time certificates -/

open ComputableInPolyTime

private theorem poly_decodeZModRows :
    ComputableInPolyTime (fun p : ℕ × List Bool => decodeZModRows p.fst p.snd)
      (encProd encUnary encBits) (encList (encList encNat)) := by
  unfold decodeZModRows
  have hq : ComputableInPolyTime (fun p : ℕ × List Bool => p.fst)
      (encProd encUnary encBits) encNat := unary_to_binary.comp (fst encUnary encBits)
  have hrows : ComputableInPolyTime (fun p : ℕ × List Bool => frames p.snd)
      (encProd encUnary encBits) (encList encBits) :=
    computableInPolyTime_frames.comp (snd encUnary encBits)
  refine mapWithInput hrows ?_
  have hframes : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool => frames p.snd)
      (encProd (encProd encUnary encBits) encBits) (encList encBits) :=
    computableInPolyTime_frames.comp (snd _ _)
  refine mapWithInput hframes ?_
  have hw : ComputableInPolyTime (fun p : ((ℕ × List Bool) × List Bool) × List Bool =>
      decodeIntBin p.snd)
      (encProd (encProd (encProd encUnary encBits) encBits) encBits) encIntBin :=
    computableInPolyTime_decodeIntBin.comp (snd _ _)
  have hq' : ComputableInPolyTime (fun p : ((ℕ × List Bool) × List Bool) × List Bool =>
      p.fst.fst.fst)
      (encProd (encProd (encProd encUnary encBits) encBits) encBits) encNat :=
    hq.comp ((fst _ _).comp (fst _ _))
  exact intBin_emodNat' hw hq'

private theorem poly_encodeNatRows :
    ComputableInPolyTime encodeNatRows (encList (encList encNat)) encBits := by
  unfold encodeNatRows
  have hmap : ComputableInPolyTime (fun rows : List (List ℕ) => rows.map (List.map Int.ofNat))
      (encList (encList encNat)) (encList (encList encIntBin)) := by
    refine mapWithInput (id' (encIn := encList (encList encNat))) ?_
    exact mapWithInput (snd _ _) (intBin_natCast.comp (snd _ _))
  exact (of_eq (encIn := encList (encList encIntBin)) (encOut := encBits) fun _ => rfl).comp hmap

private theorem poly_unflattenRows :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × List ℕ => unflattenRows p.fst.fst p.fst.snd p.snd)
      (encProd (encProd encUnary encUnary) (encList encNat)) (encList (encList encNat)) := by
  unfold unflattenRows
  let encIn := encProd (encProd encUnary encUnary) (encList encNat)
  refine mapWithInput (unary_range' ((fst (encProd encUnary encUnary) (encList encNat)).fst')) ?_
  have hcols : ComputableInPolyTime (fun q : ((ℕ × ℕ) × List ℕ) × ℕ => q.fst.fst.snd)
      (encProd encIn encUnary) encUnary := (fst encIn encUnary).fst'.snd'
  have hi : ComputableInPolyTime (fun q : ((ℕ × ℕ) × List ℕ) × ℕ => q.snd)
      (encProd encIn encUnary) encUnary := snd encIn encUnary
  have hflat : ComputableInPolyTime (fun q : ((ℕ × ℕ) × List ℕ) × ℕ => q.fst.snd)
      (encProd encIn encUnary) (encList encNat) := (fst encIn encUnary).snd'
  exact listTakeWithInput (listDropWithInput hflat (unary_mul' hi hcols)) hcols

private theorem poly_shiftRerandomizeRow :
    ComputableInPolyTime
      (fun q : (((((ℕ × ℕ) × ℕ) × (ℕ × ℕ)) × List (List ℕ)) × (List ℕ × List ℕ)) × ℕ =>
        ((q.fst.fst.snd.getD q.snd []).getD 0 0 +
            ((List.range q.fst.fst.fst.fst.fst.fst).map fun c =>
              (q.fst.fst.snd.getD q.snd []).getD (c + 1) 0 * q.fst.snd.fst.getD c 0).sum +
            (q.fst.fst.fst.snd.snd + q.fst.snd.fst.getD q.fst.fst.fst.snd.fst 0) *
              q.fst.snd.snd.getD q.snd 0) % q.fst.fst.fst.fst.snd ::
          (List.range q.fst.fst.fst.fst.fst.fst).map fun c =>
            if c == q.fst.fst.fst.snd.fst then
              ((q.fst.fst.snd.getD q.snd []).getD (c + 1) 0 + q.fst.snd.snd.getD q.snd 0) %
                q.fst.fst.fst.fst.snd
            else (q.fst.fst.snd.getD q.snd []).getD (c + 1) 0 % q.fst.fst.fst.fst.snd)
      (encProd (encProd (encProd (encProd (encProd encUnary encUnary) encUnary)
        (encProd encUnary encUnary)) (encList (encList encNat)))
        (encProd (encList encNat) (encList encNat)) |> fun encP => encProd encP encUnary)
      (encList encNat) := by
  let encP := encProd (encProd (encProd (encProd (encProd encUnary encUnary) encUnary)
    (encProd encUnary encUnary)) (encList (encList encNat)))
    (encProd (encList encNat) (encList encNat))
  let encQ := encProd encP encUnary
  have hP : ComputableInPolyTime (fun q : _ × ℕ => q.fst) encQ encP := fst _ _
  have hn : ComputableInPolyTime (fun q => q.fst.fst.fst.fst.fst.fst) encQ encUnary :=
    (fst _ _).fst'.fst'.fst'.fst'.comp hP
  have hq : ComputableInPolyTime (fun q => q.fst.fst.fst.fst.snd) encQ encNat :=
    (unary_to_binary.comp (fst _ _).fst'.fst'.snd').comp hP
  have hj : ComputableInPolyTime (fun q => q.fst.fst.fst.snd.fst) encQ encUnary :=
    (fst _ _).fst'.snd'.fst'.comp hP
  have hg : ComputableInPolyTime (fun q => q.fst.fst.fst.snd.snd) encQ encNat :=
    (unary_to_binary.comp (fst _ _).fst'.snd'.snd').comp hP
  have hrow : ComputableInPolyTime (fun q => q.fst.fst.snd.getD q.snd []) encQ (encList encNat) :=
    listGetDWithInput ((fst _ _).snd'.comp hP) (snd _ _) []
  have hdotList : ComputableInPolyTime (fun q =>
      (List.range q.fst.fst.fst.fst.fst.fst).map fun c =>
        (q.fst.fst.snd.getD q.snd []).getD (c + 1) 0 * q.fst.snd.fst.getD c 0)
      encQ (encList encNat) := by
    refine mapWithInput (unary_range' hn) ?_
    have hc : ComputableInPolyTime (fun w : _ × ℕ => w.snd) (encProd encQ encUnary) encUnary :=
      snd _ _
    exact binary_mul' (listGetDWithInput (hrow.comp (fst _ _)) (unary_add' hc (const 1)) 0)
      (listGetDWithInput ((snd _ _).fst'.comp (hP.comp (fst _ _))) hc 0)
  have hri := listGetDWithInput ((snd _ _).snd'.comp hP) (snd encP encUnary) 0
  have hsj := listGetDWithInput ((snd _ _).fst'.comp hP) hj 0
  have hb' := binary_mod' (binary_add' (binary_add' (listGetDWithInput hrow (const 0) 0)
    (binary_sum.comp hdotList)) (binary_mul' (binary_add' hg hsj) hri)) hq
  have ha' : ComputableInPolyTime (fun q =>
      (List.range q.fst.fst.fst.fst.fst.fst).map fun c =>
        if c == q.fst.fst.fst.snd.fst then
          ((q.fst.fst.snd.getD q.snd []).getD (c + 1) 0 + q.fst.snd.snd.getD q.snd 0) %
            q.fst.fst.fst.fst.snd
        else (q.fst.fst.snd.getD q.snd []).getD (c + 1) 0 % q.fst.fst.fst.fst.snd)
      encQ (encList encNat) := by
    refine mapWithInput (unary_range' hn) ?_
    have hc : ComputableInPolyTime (fun w : _ × ℕ => w.snd) (encProd encQ encUnary) encUnary :=
      snd _ _
    have hrc := listGetDWithInput (hrow.comp (fst encQ encUnary)) (unary_add' hc (const 1)) 0
    exact (beq hc (hj.comp (fst encQ encUnary))).ite'
      (binary_mod' (binary_add' hrc (hri.comp (fst encQ encUnary))) (hq.comp (fst encQ encUnary)))
      (binary_mod' hrc (hq.comp (fst encQ encUnary)))
  exact (cons encNat).comp (hb'.prod ha')

private theorem poly_shiftRerandomizeRows :
    ComputableInPolyTime
      (fun p : ((((ℕ × ℕ) × ℕ) × (ℕ × ℕ)) × List (List ℕ)) × (List ℕ × List ℕ) =>
        shiftRerandomizeRows p.fst.fst.fst.fst.fst p.fst.fst.fst.fst.snd p.fst.fst.fst.snd
          p.fst.fst.snd.fst p.fst.fst.snd.snd
          p.fst.snd p.snd.fst p.snd.snd)
      (encProd (encProd (encProd (encProd (encProd encUnary encUnary) encUnary)
        (encProd encUnary encUnary)) (encList (encList encNat)))
        (encProd (encList encNat) (encList encNat)))
      (encList (encList encNat)) :=
  mapWithInput (unary_range' (fst _ _).fst'.fst'.fst'.snd') poly_shiftRerandomizeRow

private theorem foldl_argmax_le (counts : List ℕ) (cU q : ℕ) :
    ∀ (l : List ℕ) (init : ℕ), init ≤ q → (∀ g ∈ l, g ≤ q) →
      l.foldl (argmaxStep (counts, cU)) init ≤ q
  | [], _, hinit, _ => hinit
  | g :: l, init, hinit, hl => by
    apply foldl_argmax_le counts cU q l _ _ (fun x hx => hl x (List.mem_cons_of_mem g hx))
    dsimp only [argmaxStep]
    split_ifs
    · exact hl g (List.mem_cons_self ..)
    · exact hinit

private theorem poly_argmaxGuess :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × List ℕ => argmaxGuess p.fst.fst p.fst.snd p.snd)
      (encProd (encProd encUnary encUnary) (encList encUnary)) encUnary := by
  change ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List ℕ => (List.range p.fst.fst).foldl (argmaxStep (p.snd, p.fst.snd)) 0)
      (encProd (encProd encUnary encUnary) (encList encUnary)) encUnary
  let encIn := encProd (encProd encUnary encUnary) (encList encUnary)
  have hdist : ComputableInPolyTime (fun p : ℕ × ℕ => countDist p.fst p.snd)
      (encProd encUnary encUnary) encUnary :=
    ((unary_lt' (fst encUnary encUnary) (snd encUnary encUnary)).ite'
      (unary_sub' (snd encUnary encUnary) (fst encUnary encUnary))
      (unary_sub' (fst encUnary encUnary) (snd encUnary encUnary))).of_enc_eq fun p => by
      by_cases h : p.fst < p.snd <;> simp [countDist, h]
  have hstep : ComputableInPolyTime
      (fun q : ((List ℕ × ℕ) × ℕ) × ℕ => argmaxStep q.fst.fst q.fst.snd q.snd)
      (encProd (encProd (encProd (encList encUnary) encUnary) encUnary) encUnary) encUnary := by
    let encS := encProd (encProd (encProd (encList encUnary) encUnary) encUnary) encUnary
    have hcounts : ComputableInPolyTime (fun q : ((List ℕ × ℕ) × ℕ) × ℕ => q.fst.fst.fst)
        encS (encList encUnary) := (fst _ _).fst'.fst'
    have hcU : ComputableInPolyTime (fun q : ((List ℕ × ℕ) × ℕ) × ℕ => q.fst.fst.snd)
        encS encUnary := (fst _ _).fst'.snd'
    have hbest : ComputableInPolyTime (fun q : ((List ℕ × ℕ) × ℕ) × ℕ => q.fst.snd)
        encS encUnary := (fst _ _).snd'
    have hg : ComputableInPolyTime (fun q : ((List ℕ × ℕ) × ℕ) × ℕ => q.snd)
        encS encUnary := snd _ _
    have hd1 := hdist.comp ((listGetDWithInput hcounts hbest 0).prod hcU)
    have hd2 := hdist.comp ((listGetDWithInput hcounts hg 0).prod hcU)
    exact ((unary_lt' hd1 hd2).ite' hg hbest).of_enc_eq fun q => by
      simp [argmaxStep]
  refine foldlWith (encIn := encIn) (encA := encUnary) (encB := encUnary)
    (encL := encList encUnary) (encP := encProd (encList encUnary) encUnary)
    (par := fun p => (p.snd, p.fst.snd)) (list := fun p => List.range p.fst.fst)
    (init := fun _ => 0)
    (step := argmaxStep)
    ((snd _ _).prod (fst _ _).snd') (unary_range' (fst _ _).fst') (const 0) hstep
    PolyBounded.self fun p i _ => ?_
  have hle : ((List.range p.fst.fst).take i).foldl (argmaxStep (p.snd, p.fst.snd)) 0 ≤ p.fst.fst :=
    foldl_argmax_le p.snd p.fst.snd p.fst.fst ((List.range p.fst.fst).take i) 0 (Nat.zero_le _)
      fun g hg => (List.mem_range.mp (List.mem_of_mem_take hg)).le
  have hlen : p.fst.fst ≤ (encIn p).length :=
    (by simp [encUnary_apply] : p.fst.fst ≤ (encUnary p.fst.fst).length).trans
      ((length_le_encProd_left encUnary encUnary p.fst).trans
        (length_le_encProd_left (encProd encUnary encUnary) (encList encUnary) p))
  simpa only [encUnary_apply, List.length_replicate] using hle.trans hlen

private theorem isPPTOn_uniformTrialWord {α : Type} {input : α ↪ List Bool}
    {κ m n q width : α → ℕ} {adversary : ℕ → List Bool → ProbComp Bool}
    (hκ : ComputableInPolyTime κ input encUnary)
    (hm : ComputableInPolyTime m input encUnary)
    (hn : ComputableInPolyTime n input encUnary)
    (hq : ComputableInPolyTime q input encUnary)
    (hwidth : ComputableInPolyTime width input encUnary)
    (hadversary : IsPPT encBool adversary) :
    IsPPTOn input encBool fun a =>
      uniformTrialWord (κ a) (m a) (n a) (q a) (width a) adversary := by
  unfold uniformTrialWord
  have hsample : IsPPTOn input encNat fun a => ProbComp.sampleModNat (width a) (q a) :=
    isPPTOn_sampleModNat hwidth (unary_to_binary.comp hq)
  have hrep : IsPPTOn input (encList encNat) fun a =>
      OracleComp.replicate (m a * (n a + 1)) (ProbComp.sampleModNat (width a) (q a)) :=
    hsample.replicate (unary_mul' hm (unary_add' hn (const 1)))
  have hword : ComputableInPolyTime
      (fun p : α × List ℕ => encodeNatRows (unflattenRows (m p.fst) (n p.fst + 1) p.snd))
      (encProd input (encList encNat)) encBits :=
    poly_encodeNatRows.comp (poly_unflattenRows.comp
      (((hm.comp (fst _ _)).prod (unary_add' (hn.comp (fst _ _)) (const 1))).prod (snd _ _)))
  exact hrep.bind_with (hadversary.preprocess (hκ.comp (fst input (encList encNat))) hword)

private theorem isPPTOn_coordTrialWord {α : Type} {input : α ↪ List Bool}
    {κ n m q width j g : α → ℕ} {block : α → List (List ℕ)}
    {adversary : ℕ → List Bool → ProbComp Bool}
    (hκ : ComputableInPolyTime κ input encUnary)
    (hn : ComputableInPolyTime n input encUnary)
    (hm : ComputableInPolyTime m input encUnary)
    (hq : ComputableInPolyTime q input encUnary)
    (hwidth : ComputableInPolyTime width input encUnary)
    (hj : ComputableInPolyTime j input encUnary)
    (hg : ComputableInPolyTime g input encUnary)
    (hblock : ComputableInPolyTime block input (encList (encList encNat)))
    (hadversary : IsPPT encBool adversary) :
    IsPPTOn input encBool fun a =>
      coordTrialWord (κ a) (n a) (m a) (q a) (width a) adversary (block a) (j a) (g a) := by
  unfold coordTrialWord
  have hsample : IsPPTOn input encNat fun a => ProbComp.sampleModNat (width a) (q a) :=
    isPPTOn_sampleModNat hwidth (unary_to_binary.comp hq)
  have hs' : IsPPTOn input (encList encNat) fun a =>
      OracleComp.replicate (n a) (ProbComp.sampleModNat (width a) (q a)) := hsample.replicate hn
  have hr : IsPPTOn (encProd input (encList encNat)) (encList encNat) fun p =>
      OracleComp.replicate (m p.fst) (ProbComp.sampleModNat (width p.fst) (q p.fst)) :=
    (hsample.replicate hm).preprocess (fst input (encList encNat))
  refine hs'.bind_with (hr.bind_with ?_)
  let encA := encProd (encProd input (encList encNat)) (encList encNat)
  have ha : ComputableInPolyTime (fun x : (α × List ℕ) × List ℕ => x.fst.fst) encA input :=
    (fst _ _).fst'
  have hsnd : ComputableInPolyTime (fun x : (α × List ℕ) × List ℕ => (x.fst.snd, x.snd))
      encA (encProd (encList encNat) (encList encNat)) :=
    ((fst _ _).snd').prod (snd _ _)
  have hword : ComputableInPolyTime
      (fun x : (α × List ℕ) × List ℕ =>
        encodeNatRows (shiftRerandomizeRows (n x.fst.fst) (m x.fst.fst) (q x.fst.fst)
          (j x.fst.fst) (g x.fst.fst)
          (block x.fst.fst) x.fst.snd x.snd))
      encA encBits :=
    poly_encodeNatRows.comp (poly_shiftRerandomizeRows.comp
      (((((hn.comp ha).prod (hm.comp ha)).prod (hq.comp ha)).prod
        ((hj.comp ha).prod (hg.comp ha))).prod (hblock.comp ha) |>.prod hsnd))
  exact hadversary.preprocess (hκ.comp ha) hword

private theorem isPPTOn_coordCountWord {α : Type} {input : α ↪ List Bool}
    {κ n m q N width : α → ℕ} {rows : α → List (List ℕ)}
    {adversary : ℕ → List Bool → ProbComp Bool}
    (hκ : ComputableInPolyTime κ input encUnary)
    (hn : ComputableInPolyTime n input encUnary)
    (hm : ComputableInPolyTime m input encUnary)
    (hq : ComputableInPolyTime q input encUnary)
    (hN : ComputableInPolyTime N input encUnary)
    (hwidth : ComputableInPolyTime width input encUnary)
    (hrows : ComputableInPolyTime rows input (encList (encList encNat)))
    (hadversary : IsPPT encBool adversary) :
    IsPPTOn (encProd (encProd (encProd input encUnary) encUnary) encUnary) encUnary fun p => do
      let res ← (List.range (N p.fst.fst.fst)).mapM fun t =>
        coordTrialWord (κ p.fst.fst.fst) (n p.fst.fst.fst) (m p.fst.fst.fst) (q p.fst.fst.fst)
          (width p.fst.fst.fst) adversary
          (((rows p.fst.fst.fst).drop
            (((p.fst.snd * q p.fst.fst.fst + p.snd) * N p.fst.fst.fst + t) *
              m p.fst.fst.fst)).take (m p.fst.fst.fst))
          p.fst.snd p.snd
      return res.count true := by
  let encG := encProd (encProd (encProd input encUnary) encUnary) encUnary
  let encT := encProd encG encUnary
  have ha3 : ComputableInPolyTime (fun p : ((α × ℕ) × ℕ) × ℕ => p.fst.fst.fst) encG input :=
    (fst _ _).fst'.fst'
  have ha4 : ComputableInPolyTime (fun p : (((α × ℕ) × ℕ) × ℕ) × ℕ => p.fst.fst.fst.fst)
      encT input := (fst _ _).fst'.fst'.fst'
  have htrial : IsPPTOn encT encBool fun p =>
      coordTrialWord (κ p.fst.fst.fst.fst) (n p.fst.fst.fst.fst) (m p.fst.fst.fst.fst)
        (q p.fst.fst.fst.fst) (width p.fst.fst.fst.fst) adversary
        (((rows p.fst.fst.fst.fst).drop
          (((p.fst.fst.snd * q p.fst.fst.fst.fst + p.fst.snd) * N p.fst.fst.fst.fst + p.snd) *
            m p.fst.fst.fst.fst)).take (m p.fst.fst.fst.fst))
        p.fst.fst.snd p.fst.snd := by
    have hj : ComputableInPolyTime (fun p : (((α × ℕ) × ℕ) × ℕ) × ℕ => p.fst.fst.snd)
        encT encUnary := (fst _ _).fst'.snd'
    have hg : ComputableInPolyTime (fun p : (((α × ℕ) × ℕ) × ℕ) × ℕ => p.fst.snd)
        encT encUnary := (fst _ _).snd'
    have ht : ComputableInPolyTime (fun p : (((α × ℕ) × ℕ) × ℕ) × ℕ => p.snd)
        encT encUnary := snd _ _
    have hidx := unary_mul' (unary_add' (unary_mul' (unary_add' (unary_mul' hj (hq.comp ha4))
      hg) (hN.comp ha4)) ht) (hm.comp ha4)
    exact isPPTOn_coordTrialWord (hκ.comp ha4) (hn.comp ha4) (hm.comp ha4) (hq.comp ha4)
      (hwidth.comp ha4) hj hg (listTakeWithInput (listDropWithInput (hrows.comp ha4)
        hidx) (hm.comp ha4)) hadversary
  exact (IsPPTOn.mapMWith htrial (unary_range' (hN.comp ha3))).bind_with
    (countWithInput (snd encG (encList encBool))
      (const (encIn := encProd encG (encList encBool)) true)).isPPTOn

private theorem isPPTOn_reduceSearchToDecisionRows {α : Type} {input : α ↪ List Bool}
    {κ n m q N width : α → ℕ} {rows : α → List (List ℕ)}
    {adversary : ℕ → List Bool → ProbComp Bool}
    (hκ : ComputableInPolyTime κ input encUnary)
    (hn : ComputableInPolyTime n input encUnary)
    (hm : ComputableInPolyTime m input encUnary)
    (hq : ComputableInPolyTime q input encUnary)
    (hN : ComputableInPolyTime N input encUnary)
    (hwidth : ComputableInPolyTime width input encUnary)
    (hrows : ComputableInPolyTime rows input (encList (encList encNat)))
    (hadversary : IsPPT encBool adversary) :
    IsPPTOn input encBits fun a =>
      reduceSearchToDecisionRows (κ a) (n a) (m a) (q a) (N a) (width a) adversary (rows a) := by
  unfold reduceSearchToDecisionRows
  have hcU : IsPPTOn input encUnary fun a =>
      OracleComp.countTrue (N a) (uniformTrialWord (κ a) (m a) (n a) (q a) (width a) adversary) :=
    (isPPTOn_uniformTrialWord hκ hm hn hq hwidth hadversary).countTrue hN
  refine hcU.bind_with ?_
  let encA := encProd input encUnary
  let encJ := encProd encA encUnary
  have ha1 : ComputableInPolyTime (fun p : α × ℕ => p.fst) encA input := fst input encUnary
  have ha2 : ComputableInPolyTime (fun p : (α × ℕ) × ℕ => p.fst.fst) encJ input := (fst _ _).fst'
  have hres := isPPTOn_coordCountWord hκ hn hm hq hN hwidth hrows hadversary
  have hguess : IsPPTOn encJ encUnary fun p => do
      let counts ← (List.range (q p.fst.fst)).mapM fun g => do
        let res ← (List.range (N p.fst.fst)).mapM fun t =>
          coordTrialWord (κ p.fst.fst) (n p.fst.fst) (m p.fst.fst) (q p.fst.fst) (width p.fst.fst)
            adversary (((rows p.fst.fst).drop
              (((p.snd * q p.fst.fst + g) * N p.fst.fst + t) * m p.fst.fst)).take (m p.fst.fst))
            p.snd g
        return res.count true
      return argmaxGuess (q p.fst.fst) p.fst.snd counts :=
    (IsPPTOn.mapMWith hres (unary_range' (hq.comp ha2))).bind_with
      ((poly_argmaxGuess.comp (((hq.comp (ha2.comp (fst encJ (encList encUnary)))).prod
        ((fst encJ (encList encUnary)).fst'.snd')).prod
        (snd encJ (encList encUnary)))).isPPTOn.congr fun _ => rfl)
  have hguesses : IsPPTOn encA (encList encUnary) fun p =>
      (List.range (n p.fst)).mapM fun j => do
        let counts ← (List.range (q p.fst)).mapM fun g => do
          let res ← (List.range (N p.fst)).mapM fun t =>
            coordTrialWord (κ p.fst) (n p.fst) (m p.fst) (q p.fst) (width p.fst)
              adversary (((rows p.fst).drop
                (((j * q p.fst + g) * N p.fst + t) * m p.fst)).take (m p.fst))
              j g
          return res.count true
        return argmaxGuess (q p.fst) p.snd counts :=
    IsPPTOn.mapMWith hguess (unary_range' (hn.comp ha1))
  have hfinal : ComputableInPolyTime
      (fun guesses : List ℕ => encList encIntBin (guesses.map Int.ofNat))
      (encList encUnary) encBits :=
    (of_eq (encIn := encList encIntBin) (encOut := encBits) fun _ => rfl).comp
      (mapWithInput (id' (encIn := encList encUnary)) (intBin_natCast_unary.comp (snd _ _)))
  exact hguesses.bind_with (hfinal.comp (snd encA (encList encUnary))).isPPTOn

/-- Uniform strict PPT certificate for `reduceSearchToDecisionWord` over arbitrary unary
polynomial-time parameter schedules. -/
@[program_certificate]
theorem isPPTOn_reduceSearchToDecisionWord {α : Type} {input : α ↪ List Bool}
    {κ n m q N width : α → ℕ} {word : α → List Bool}
    {adversary : ℕ → List Bool → ProbComp Bool}
    (hκ : ComputableInPolyTime κ input encUnary)
    (hn : ComputableInPolyTime n input encUnary)
    (hm : ComputableInPolyTime m input encUnary)
    (hq : ComputableInPolyTime q input encUnary)
    (hN : ComputableInPolyTime N input encUnary)
    (hwidth : ComputableInPolyTime width input encUnary)
    (hword : ComputableInPolyTime word input encBits)
    (hadversary : IsPPT encBool adversary) :
    IsPPTOn input encBits fun a =>
      reduceSearchToDecisionWord (κ a) (n a) (m a) (q a) (N a) (width a) adversary (word a) :=
  isPPTOn_reduceSearchToDecisionRows hκ hn hm hq hN hwidth
    (poly_decodeZModRows.comp (hq.prod hword)) hadversary

/-- `reduceSearchToDecisionWord` is uniformly strict PPT whenever its dimension, modulus,
repetition, and sampling-width schedules are computable in unary polynomial time and `adversary`
is uniform strict PPT. -/
@[program_certificate]
theorem isPPT_reduceSearchToDecisionWord {n m q N width : ℕ → ℕ}
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hm : ComputableInPolyTime m encUnary encUnary)
    (hq : ComputableInPolyTime q encUnary encUnary)
    (hN : ComputableInPolyTime N encUnary encUnary)
    (hwidth : ComputableInPolyTime width encUnary encUnary)
    {adversary : Distinguisher} (hadversary : IsPPT encBool adversary) :
    IsPPT encBits fun κ word =>
      reduceSearchToDecisionWord κ (n κ) (m κ) (q κ) (N κ) (width κ) adversary word :=
  isPPTOn_reduceSearchToDecisionWord (fst encUnary encBits) (hn.comp (fst _ _))
    (hm.comp (fst _ _)) (hq.comp (fst _ _)) (hN.comp (fst _ _)) (hwidth.comp (fst _ _))
    (snd encUnary encBits) hadversary

/-! ### Statistical bridge to exact uniform residue sampling -/

/-- Exact uniform residue sampler in `ℕ` (drawing `ZMod q` uniformly and taking `ZMod.val`). -/
private noncomputable def uniformModNat (q : ℕ) [NeZero q] : ProbComp ℕ :=
  ZMod.val <$> ProbComp.uniform (ZMod q)

private theorem closeTo_uniformModNat_sampleModNat (width q : ℕ) [NeZero q] :
    CloseTo (ProbComp.eval (uniformModNat q)) (ProbComp.eval (ProbComp.sampleModNat width q))
      ((q : ℝ≥0∞) / 2 ^ width) := by
  have h := (closeTo_uniform_sampleModNat width q).map ZMod.val
  have hleft : (PMF.uniformOfFintype (ZMod q)).map ZMod.val = ProbComp.eval (uniformModNat q) := by
    simp [uniformModNat, ProbComp.eval_map, ProbComp.eval_uniform]
  have hright : ((ProbComp.eval (ProbComp.sampleModNat width q)).map (Nat.cast : ℕ → ZMod q)).map
      ZMod.val = ProbComp.eval (ProbComp.sampleModNat width q) := by
    rw [PMF.map_comp, ProbComp.eval_sampleModNat]
    simp only [PMF.map_comp, Function.comp_def, ZMod.val_natCast,
      Nat.mod_eq_of_lt (Nat.mod_lt _ (NeZero.pos q))]
  simpa only [hleft, hright] using h

/-- Exact-uniform twin of `uniformTrialWord`. -/
private noncomputable def uniformTrialExact (κ m n q : ℕ) [NeZero q]
    (adversary : ℕ → List Bool → ProbComp Bool) : ProbComp Bool := do
  let flat ← OracleComp.replicate (m * (n + 1)) (uniformModNat q)
  adversary κ (encodeNatRows (unflattenRows m (n + 1) flat))

/-- Exact-uniform twin of `coordTrialWord`. -/
private noncomputable def coordTrialExact (κ n m q : ℕ) [NeZero q]
    (adversary : ℕ → List Bool → ProbComp Bool) (block : List (List ℕ)) (j g : ℕ) :
    ProbComp Bool := do
  let s' ← OracleComp.replicate n (uniformModNat q)
  let r ← OracleComp.replicate m (uniformModNat q)
  adversary κ (encodeNatRows (shiftRerandomizeRows n m q j g block s' r))

/-- Exact-uniform twin of `reduceSearchToDecisionRows` (with computable `argmaxGuess`). -/
private noncomputable def reduceSearchToDecisionExactRows (κ n m q N : ℕ) [NeZero q]
    (adversary : ℕ → List Bool → ProbComp Bool) (rows : List (List ℕ)) : ProbComp (List Bool) := do
  let cU ← OracleComp.countTrue N (uniformTrialExact κ m n q adversary)
  let guesses ← (List.range n).mapM fun j => do
    let counts ← (List.range q).mapM fun g => do
      let res ← (List.range N).mapM fun t =>
        coordTrialExact κ n m q adversary
          ((rows.drop (((j * q + g) * N + t) * m)).take m) j g
      return res.count true
    return argmaxGuess q cU counts
  return encList encIntBin (guesses.map Int.ofNat)

private noncomputable def reduceSearchToDecisionExact (κ n m q N : ℕ) [NeZero q]
    (adversary : ℕ → List Bool → ProbComp Bool) (word : List Bool) : ProbComp (List Bool) :=
  reduceSearchToDecisionExactRows κ n m q N adversary (decodeZModRows q word)

private theorem closeTo_uniformTrialExact_word (κ m n q width : ℕ) [NeZero q]
    (adversary : ℕ → List Bool → ProbComp Bool) :
    CloseTo (ProbComp.eval (uniformTrialExact κ m n q adversary))
      (ProbComp.eval (uniformTrialWord κ m n q width adversary))
      ((m * (n + 1) : ℕ) * ((q : ℝ≥0∞) / 2 ^ width)) := by
  simpa only [uniformTrialExact, uniformTrialWord, ProbComp.eval_bind] using
    ((closeTo_uniformModNat_sampleModNat width q).eval_replicate (m * (n + 1))).bind_left _

private theorem closeTo_coordTrialExact_word (κ n m q width : ℕ) [NeZero q]
    (adversary : ℕ → List Bool → ProbComp Bool) (block : List (List ℕ)) (j g : ℕ) :
    CloseTo (ProbComp.eval (coordTrialExact κ n m q adversary block j g))
      (ProbComp.eval (coordTrialWord κ n m q width adversary block j g))
      (((n + m : ℕ) : ℝ≥0∞) * ((q : ℝ≥0∞) / 2 ^ width)) := by
  unfold coordTrialExact coordTrialWord
  simp only [ProbComp.eval_bind]
  have hs' := (closeTo_uniformModNat_sampleModNat width q).eval_replicate n
  have hr := (closeTo_uniformModNat_sampleModNat width q).eval_replicate m
  have hbind := hs'.bind
    (f := fun s' => (ProbComp.eval (OracleComp.replicate m (uniformModNat q))).bind fun r =>
      ProbComp.eval (adversary κ (encodeNatRows (shiftRerandomizeRows n m q j g block s' r))))
    (g := fun s' => (ProbComp.eval (OracleComp.replicate m (ProbComp.sampleModNat width q))).bind
      fun r =>
      ProbComp.eval (adversary κ (encodeNatRows (shiftRerandomizeRows n m q j g block s' r))))
    fun s' _ => hr.bind_left _
  refine hbind.mono ?_
  rw [Nat.cast_add, add_mul]

private theorem closeTo_reduceSearchToDecisionExact_word (κ n m q N width : ℕ) [NeZero q]
    (adversary : ℕ → List Bool → ProbComp Bool) (word : List Bool) :
    CloseTo (ProbComp.eval (reduceSearchToDecisionExact κ n m q N adversary word))
      (ProbComp.eval (reduceSearchToDecisionWord κ n m q N width adversary word))
      (((N * (m * (n + 1) + n * q * (n + m)) : ℕ) : ℝ≥0∞) * ((q : ℝ≥0∞) / 2 ^ width)) := by
  unfold reduceSearchToDecisionExact reduceSearchToDecisionWord
    reduceSearchToDecisionExactRows reduceSearchToDecisionRows
  have hcU : CloseTo
      (ProbComp.eval (OracleComp.countTrue N (uniformTrialExact κ m n q adversary)))
      (ProbComp.eval (OracleComp.countTrue N (uniformTrialWord κ m n q width adversary)))
      ((N * (m * (n + 1)) : ℕ) * ((q : ℝ≥0∞) / 2 ^ width)) := by
    unfold OracleComp.countTrue
    simp only [ProbComp.eval_map]
    refine ((closeTo_uniformTrialExact_word κ m n q width adversary).eval_replicate N).map
      _ |>.mono ?_
    push_cast; ring_nf; rfl
  have htrial (rows : List (List ℕ)) (j g t : ℕ) :=
    closeTo_coordTrialExact_word κ n m q width adversary
      ((rows.drop (((j * q + g) * N + t) * m)).take m) j g
  have hres (rows : List (List ℕ)) (j g : ℕ) : CloseTo
      (ProbComp.eval ((List.range N).mapM (fun t => coordTrialExact κ n m q adversary
        ((rows.drop (((j * q + g) * N + t) * m)).take m) j g) >>= fun res => pure (res.count true)))
      (ProbComp.eval ((List.range N).mapM (fun t => coordTrialWord κ n m q width adversary
        ((rows.drop (((j * q + g) * N + t) * m)).take m) j g) >>= fun res => pure (res.count true)))
      ((N * (n + m) : ℕ) * ((q : ℝ≥0∞) / 2 ^ width)) := by
    simp only [ProbComp.eval_bind]
    refine ((CloseTo.eval_mapM _ _ _ (htrial rows j g) (List.range N)).bind_left _).mono ?_
    rw [List.length_range]; push_cast; ring_nf; rfl
  have hcounts (rows : List (List ℕ)) (cU j : ℕ) : CloseTo
      (ProbComp.eval ((List.range q).mapM (fun g =>
        (List.range N).mapM (fun t => coordTrialExact κ n m q adversary
          ((rows.drop (((j * q + g) * N + t) * m)).take m) j g) >>=
          fun res => pure (res.count true)) >>= fun cs => pure (argmaxGuess q cU cs)))
      (ProbComp.eval ((List.range q).mapM (fun g =>
        (List.range N).mapM (fun t => coordTrialWord κ n m q width adversary
          ((rows.drop (((j * q + g) * N + t) * m)).take m) j g) >>=
          fun res => pure (res.count true)) >>= fun cs => pure (argmaxGuess q cU cs)))
      ((q * (N * (n + m)) : ℕ) * ((q : ℝ≥0∞) / 2 ^ width)) := by
    simp only [ProbComp.eval_bind]
    refine ((CloseTo.eval_mapM _ _ _ (hres rows j) (List.range q)).bind_left _).mono ?_
    rw [List.length_range]; push_cast; ring_nf; rfl
  have hguesses (rows : List (List ℕ)) (cU : ℕ) : CloseTo
      (ProbComp.eval ((List.range n).mapM (fun j =>
        (List.range q).mapM (fun g =>
          (List.range N).mapM (fun t => coordTrialExact κ n m q adversary
            ((rows.drop (((j * q + g) * N + t) * m)).take m) j g) >>=
            fun res => pure (res.count true)) >>= fun cs => pure (argmaxGuess q cU cs))))
      (ProbComp.eval ((List.range n).mapM (fun j =>
        (List.range q).mapM (fun g =>
          (List.range N).mapM (fun t => coordTrialWord κ n m q width adversary
            ((rows.drop (((j * q + g) * N + t) * m)).take m) j g) >>=
            fun res => pure (res.count true)) >>= fun cs => pure (argmaxGuess q cU cs))))
      ((n * (q * (N * (n + m))) : ℕ) * ((q : ℝ≥0∞) / 2 ^ width)) := by
    refine (CloseTo.eval_mapM _ _ _ (hcounts rows cU) (List.range n)).mono ?_
    rw [List.length_range]; push_cast; ring_nf; rfl
  simp only [ProbComp.eval_bind]
  refine (hcU.bind (fun cU _ => (hguesses (decodeZModRows q word) cU).bind_left _)).mono ?_
  push_cast; ring_nf; rfl

/-! ### Exact equivalence between `reduceSearchToDecisionExact` and estimator trials -/

private def slotEquiv (n q : ℕ) [Fact (Nat.Prime q)] :
    Option (Fin n × ZMod q) ≃ Fin (n * q + 1) where
  toFun
    | none => ⟨n * q, Nat.lt_succ_self _⟩
    | some (j, g) => ⟨j.val * q + g.val, by nlinarith [j.isLt, ZMod.val_lt g]⟩
  invFun k :=
    if hk : k.val = n * q then none
    else
      have hq : 0 < q := Nat.Prime.pos Fact.out
      some (⟨k.val / q, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm q n]; omega)⟩,
        ((k.val % q : ℕ) : ZMod q))
  left_inv
    | none => by simp
    | some (j, g) => by
      have hq : 0 < q := Nat.Prime.pos Fact.out
      have hlt : j.val * q + g.val < n * q := by nlinarith [j.isLt, ZMod.val_lt g]
      have hdiv : (j.val * q + g.val) / q = j.val := by
        rw [Nat.mul_comm j.val q, Nat.mul_add_div hq, Nat.div_eq_of_lt (ZMod.val_lt g), add_zero]
      simp [hlt.ne, hdiv]
  right_inv k := by
    by_cases hk : k.val = n * q
    · ext; simp [hk]
    · have hq : 0 < q := Nat.Prime.pos Fact.out
      ext
      simp only [hk, ↓reduceDIte, ZMod.val_natCast_of_lt (Nat.mod_lt k.val hq)]
      exact Nat.div_add_mod' k.val q

private def blockIndexEquiv (n q N m : ℕ) [Fact (Nat.Prime q)] :
    (Option (Fin n × ZMod q) × Fin N) × Fin m ≃ Fin (searchSamples n q N m) :=
  ((slotEquiv n q).prodCongr (Equiv.refl (Fin N))).prodCongr (Equiv.refl (Fin m)) |>.trans
    { toFun := fun ((s, t), i) =>
        ⟨(s.val * N + t.val) * m + i.val, by
          have hs : s.val * N + t.val < (n * q + 1) * N := by nlinarith [s.isLt, t.isLt]
          have h1 : (s.val * N + t.val + 1) * m ≤ (n * q + 1) * N * m :=
            Nat.mul_le_mul_right m hs
          rw [searchSamples]; linarith [i.isLt]⟩
      invFun := fun idx =>
        have hposN : 0 < N := Nat.pos_of_ne_zero fun h => by
          rw [searchSamples, h, mul_zero, zero_mul] at idx; exact Fin.elim0 idx
        have hposm : 0 < m := Nat.pos_of_ne_zero fun h => by
          rw [searchSamples, h, mul_zero] at idx; exact Fin.elim0 idx
        have hlt : idx.val / m < (n * q + 1) * N :=
          Nat.div_lt_of_lt_mul (by linarith [idx.isLt, show searchSamples n q N m =
            m * ((n * q + 1) * N) by rw [searchSamples]; ring])
        ((⟨(idx.val / m) / N, Nat.div_lt_of_lt_mul (by
          rw [Nat.mul_comm N (n * q + 1)]; exact hlt)⟩,
          ⟨(idx.val / m) % N, Nat.mod_lt _ hposN⟩),
          ⟨idx.val % m, Nat.mod_lt _ hposm⟩)
      left_inv := fun ((s, t), i) => by
        have hposm : 0 < m := Nat.pos_of_ne_zero fun h => Fin.elim0 (h ▸ i)
        have hposN : 0 < N := Nat.pos_of_ne_zero fun h => Fin.elim0 (h ▸ t)
        ext
        · change (((s.val * N + t.val) * m + i.val) / m) / N = s.val
          rw [Nat.mul_comm (s.val * N + t.val) m, Nat.mul_add_div hposm,
            Nat.div_eq_of_lt i.isLt, add_zero, Nat.mul_comm s.val N, Nat.mul_add_div hposN,
            Nat.div_eq_of_lt t.isLt, add_zero]
        · change (((s.val * N + t.val) * m + i.val) / m) % N = t.val
          rw [Nat.mul_comm (s.val * N + t.val) m, Nat.mul_add_div hposm,
            Nat.div_eq_of_lt i.isLt, add_zero, Nat.mul_comm s.val N, Nat.mul_add_mod,
            Nat.mod_eq_of_lt t.isLt]
        · change ((s.val * N + t.val) * m + i.val) % m = i.val
          rw [Nat.mul_comm (s.val * N + t.val) m, Nat.mul_add_mod, Nat.mod_eq_of_lt i.isLt]
      right_inv := fun idx => by
        have hposm : 0 < m := Nat.pos_of_ne_zero fun h => by
          rw [searchSamples, h, mul_zero] at idx; exact Fin.elim0 idx
        have hposN : 0 < N := Nat.pos_of_ne_zero fun h => by
          rw [searchSamples, h, mul_zero, zero_mul] at idx; exact Fin.elim0 idx
        ext
        change ((idx.val / m / N * N + idx.val / m % N) * m + idx.val % m) = idx.val
        rw [Nat.div_add_mod' (idx.val / m) N, Nat.div_add_mod' idx.val m] }

private noncomputable def indexedBlock {n q N m : ℕ} [Fact (Nat.Prime q)]
    (P : Matrix (Fin (searchSamples n q N m)) (Fin (n + 1)) (ZMod q))
    (o : Option (Fin n × ZMod q)) (t : Fin N) : Matrix (Fin m) (Fin (n + 1)) (ZMod q) :=
  fun i => P (blockIndexEquiv n q N m ((o, t), i))

private theorem sampleLaw_map_indexedBlock {n q N m : ℕ} [Fact (Nat.Prime q)]
    (noise : PMF (ZMod q)) (s : Fin n → ZMod q) :
    (sampleLaw n (searchSamples n q N m) q noise s).map indexedBlock =
      PMF.pi fun _ : Option (Fin n × ZMod q) => PMF.pi fun _ : Fin N =>
        sampleLaw n m q noise s := by
  have hpi (μ : PMF (Fin (n + 1) → ZMod q)) :
      (PMF.pi fun _ : Fin (searchSamples n q N m) => μ).map indexedBlock =
        PMF.pi fun _ : Option (Fin n × ZMod q) => PMF.pi fun _ : Fin N =>
          PMF.pi fun _ : Fin m => μ := by
    change (PMF.pi fun _ : Fin (searchSamples n q N m) => μ).map
        (Function.curry ∘ Function.curry ∘ fun b k => b (blockIndexEquiv n q N m k)) = _
    rw [← PMF.map_comp, ← PMF.map_comp, PMF.pi_map_comp_equiv, PMF.pi_map_curry, PMF.pi_map_curry]
  rw [sampleLaw_eq_pi, hpi, sampleLaw_eq_pi]
  rfl

private theorem encList_encZMod_eq (q : ℕ) [NeZero q] (l : List (ZMod q)) :
    encList (encZMod q) l = encList encIntBin (l.map fun a => (a.val : ℤ)) := by
  rw [encList_eq_encList_bits_map, encList_eq_encList_bits_map (enc := encIntBin), List.map_map]
  congr 1
  refine List.map_congr_left fun a _ => ?_
  dsimp only [encZMod, Function.Embedding.coeFn_mk, Function.comp_def]
  rw [ZMod.cast_eq_val]

private theorem encList_encList_encZMod_eq (q : ℕ) [NeZero q] (rs : List (List (ZMod q))) :
    encList (encList (encZMod q)) rs =
      encList (encList encIntBin) (rs.map fun r => r.map fun a => (a.val : ℤ)) := by
  rw [encList_eq_encList_bits_map, encList_eq_encList_bits_map (enc := encList encIntBin),
    List.map_map]
  congr 1
  exact List.map_congr_left fun r _ => encList_encZMod_eq q r

private theorem decodeZModRows_encMatrix {rows cols q : ℕ} [Fact (Nat.Prime q)]
    (M : Matrix (Fin rows) (Fin cols) (ZMod q)) :
    decodeZModRows q (encMatrix rows cols q M) =
      List.ofFn fun i => List.ofFn fun j => (M i j).val := by
  dsimp only [decodeZModRows, encMatrix, Function.Embedding.coeFn_mk]
  rw [frames_encList, List.map_ofFn]
  refine List.ext_getElem (by simp) fun i hi₁ hi₂ => ?_
  have hi' : i < rows := by simpa using hi₂
  simp only [List.getElem_ofFn, Function.comp_def, frames_encList, List.getElem_map]
  refine List.ext_getElem (by simp) fun j hj₁ hj₂ => ?_
  have hj' : j < cols := by simpa using hj₂
  simp only [List.getElem_ofFn, List.getElem_map]
  dsimp only [encZMod, Function.Embedding.coeFn_mk]
  rw [decodeIntBin_encIntBin, ZMod.cast_eq_val]
  norm_cast
  exact Nat.mod_eq_of_lt (ZMod.val_lt (M ⟨i, hi'⟩ ⟨j, hj'⟩))

private theorem slice_decodeZModRows_encMatrix {n q N m : ℕ} [Fact (Nat.Prime q)]
    (P : Matrix (Fin (searchSamples n q N m)) (Fin (n + 1)) (ZMod q))
    (j : Fin n) (g : Fin q) (t : Fin N) :
    (((decodeZModRows q (encMatrix (searchSamples n q N m) (n + 1) q P)).drop
        (((j.val * q + g.val) * N + t.val) * m)).take m) =
      List.ofFn fun i : Fin m => List.ofFn fun c : Fin (n + 1) =>
        (indexedBlock P (some (j, (g.val : ZMod q))) t i c).val := by
  rw [decodeZModRows_encMatrix]
  let rows := List.ofFn fun idx : Fin (searchSamples n q N m) =>
    List.ofFn fun c : Fin (n + 1) => (P idx c).val
  let base := ((j.val * q + g.val) * N + t.val) * m
  have hslot : (slotEquiv n q (some (j, (g.val : ZMod q)))).val = j.val * q + g.val := by
    simp [slotEquiv, ZMod.val_natCast_of_lt g.isLt]
  have hbound : base + m ≤ rows.length := by
    have hs : j.val * q + g.val < n * q := by nlinarith [j.isLt, g.isLt]
    have h1 : (j.val * q + g.val) * N + t.val + 1 ≤ (n * q + 1) * N := by nlinarith [t.isLt]
    rw [List.length_ofFn, searchSamples]
    dsimp only [base]
    nlinarith
  have hlen : (rows.drop base |>.take m).length = m := by
    rw [List.length_take, List.length_drop]
    omega
  refine List.ext_getElem (by simpa [rows, base] using hlen) ?_
  intro i hi₁ hi₂
  have him : i < m := by simpa using hi₂
  simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn]
  refine List.ext_getElem (by simp) fun c hc₁ hc₂ => ?_
  have hc' : c < n + 1 := by simpa using hc₁
  simp only [List.getElem_ofFn]
  have hbi : (blockIndexEquiv n q N m ((some (j, (g.val : ZMod q)), t), ⟨i, him⟩)).val =
      base + i := by
    simp [blockIndexEquiv, hslot, base]
  exact congrArg (fun k => (P k ⟨c, hc'⟩).val) (Fin.ext hbi.symm)

private theorem encodeNatRows_unflattenRows {m n q : ℕ} [Fact (Nat.Prime q)]
    (flat : Fin (m * (n + 1)) → ZMod q) :
    encodeNatRows (unflattenRows m (n + 1) (List.ofFn fun k => (flat k).val)) =
      encMatrix m (n + 1) q (fun i c => flat ⟨i.val * (n + 1) + c.val, by
        nlinarith [i.isLt, c.isLt]⟩) := by
  dsimp only [encodeNatRows, unflattenRows, encMatrix, Function.Embedding.coeFn_mk]
  rw [encList_encList_encZMod_eq, List.map_ofFn]
  congr 1
  refine List.ext_getElem (by simp) fun i hi₁ hi₂ => ?_
  have him : i < m := by simpa using hi₂
  simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, Function.comp_def]
  have hle : i * (n + 1) + (n + 1) ≤ m * (n + 1) := by nlinarith [him]
  refine List.ext_getElem (by
    simp only [List.length_map, List.length_take, List.length_drop, List.length_ofFn]
    rw [Nat.min_eq_left (by omega)]) fun c hc₁ hc₂ => ?_
  simp only [List.getElem_map, List.getElem_take, List.getElem_drop, List.getElem_ofFn]
  rfl

private theorem encodeNatRows_shiftRerandomizeRows {n m q : ℕ} [Fact (Nat.Prime q)]
    (block : Matrix (Fin m) (Fin (n + 1)) (ZMod q)) (j : Fin n) (g : ZMod q)
    (s' : Fin n → ZMod q) (r : Fin m → ZMod q) :
    encodeNatRows (shiftRerandomizeRows n m q j.val g.val
        (List.ofFn fun i => List.ofFn fun c => (block i c).val)
        (List.ofFn fun c => (s' c).val) (List.ofFn fun i => (r i).val)) =
      encMatrix m (n + 1) q
        (shiftCoordinate (rerandomizeSecret block s') j (g + s' j) r) := by
  dsimp only [encodeNatRows, shiftRerandomizeRows, encMatrix, Function.Embedding.coeFn_mk]
  rw [encList_encList_encZMod_eq, List.map_ofFn]
  congr 1
  refine List.ext_getElem (by simp) fun i hi₁ hi₂ => ?_
  have him : i < m := by simpa using hi₂
  simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, Function.comp_def]
  rw [List.ofFn_succ, List.map_cons]
  have hdot :
      ((((List.range n).map fun c =>
        ((List.ofFn fun i : Fin m => List.ofFn fun c : Fin (n + 1) => (block i c).val).getD i
          []).getD (c + 1) 0 *
          (List.ofFn fun c => (s' c).val).getD c 0).sum : ℕ) : ZMod q) =
        Matrix.mulVec (fun (r' : Fin m) (c : Fin n) => block r' c.succ) s' ⟨i, him⟩ := by
    rw [List.sum_map_range]
    simp only [Nat.cast_sum, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [List.getD_ofFn_eq_dite, dite_eq_left him, List.getD_ofFn_eq_dite,
      dite_eq_left (by omega : c.val + 1 < n + 1), List.getD_ofFn_eq_dite, dite_eq_left c.isLt]
    simp only [Nat.cast_mul, ZMod.natCast_zmod_val]
    rfl
  refine List.ext_getElem (by simp) fun c hc₁ hc₂ => ?_
  rcases c with _ | c
  · simp only [List.getElem_cons_zero, shiftCoordinate, rerandomizeSecret, Fin.cons_zero,
      Fin.cons_succ]
    congr 1
    rw [← ZMod.val_natCast (n := q)]
    refine congrArg ZMod.val ?_
    rw [Nat.cast_add, Nat.cast_add, hdot, List.getD_ofFn_eq_dite, dite_eq_left him,
      List.getD_ofFn_eq_dite, dite_eq_left (Nat.succ_pos n), List.getD_ofFn_eq_dite,
      dite_eq_left j.isLt, List.getD_ofFn_eq_dite, dite_eq_left him]
    push_cast
    simp only [ZMod.natCast_zmod_val, add_assoc, Fin.eta]
    rfl
  · have hcn : c < n := by simpa using hc₁
    simp only [List.getElem_cons_succ, List.getElem_map, List.getElem_range, List.getElem_ofFn,
      shiftCoordinate, rerandomizeSecret, Fin.cons_succ]
    congr 1
    by_cases hcj : c = j.val
    · simp only [hcj, beq_self_eq_true, ↓reduceIte]
      rw [List.getD_ofFn_eq_dite, dite_eq_left him, List.getD_ofFn_eq_dite,
        dite_eq_left (by omega : j.val + 1 < n + 1), List.getD_ofFn_eq_dite, dite_eq_left him,
        Fin.eta, ← ZMod.val_natCast (n := q)]
      refine congrArg ZMod.val ?_
      push_cast
      simp only [ZMod.natCast_zmod_val]
      rfl
    · have hfin : (⟨c, hcn⟩ : Fin n) ≠ j := fun h => hcj (congrArg Fin.val h)
      simp only [beq_iff_eq, hcj, ↓reduceIte, hfin]
      rw [List.getD_ofFn_eq_dite, dite_eq_left him, List.getD_ofFn_eq_dite,
        dite_eq_left (by omega : c + 1 < n + 1), ← ZMod.val_natCast (n := q)]
      refine congrArg ZMod.val ?_
      simp only [ZMod.natCast_zmod_val]
      rfl

private theorem eval_uniformTrialExact (κ m n q : ℕ) [Fact (Nat.Prime q)]
    (adversary : ℕ → List Bool → ProbComp Bool) :
    ProbComp.eval (uniformTrialExact κ m n q adversary) =
      uniformLaw (fun M => adversary κ (encMatrix m (n + 1) q M)) := by
  unfold uniformTrialExact uniformLaw
  rw [ProbComp.eval_bind]
  have hrep : ProbComp.eval (OracleComp.replicate (m * (n + 1)) (uniformModNat q)) =
      (PMF.uniformOfFintype (Fin (m * (n + 1)) → ZMod q)).map
        fun flat => List.ofFn fun k => (flat k).val :=
    ProbComp.eval_replicate_of_uniform (m * (n + 1)) (uniformModNat q) ZMod.val
      (by simp [uniformModNat, ProbComp.eval_map, ProbComp.eval_uniform])
  let e : (Fin (m * (n + 1)) → ZMod q) ≃ Matrix (Fin m) (Fin (n + 1)) (ZMod q) :=
    { toFun := fun flat i c => flat ⟨i.val * (n + 1) + c.val, by nlinarith [i.isLt, c.isLt]⟩
      invFun := fun M idx =>
        have hlt : idx.val / (n + 1) < m := Nat.div_lt_of_lt_mul (by
          rw [Nat.mul_comm (n + 1) m]; exact idx.isLt)
        M ⟨idx.val / (n + 1), hlt⟩ ⟨idx.val % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩
      left_inv := fun flat => funext fun idx => by
        simp only [Nat.div_add_mod' idx.val (n + 1), Fin.eta]
      right_inv := fun M => by
        ext i c
        simp [Nat.mul_comm i.val (n + 1), Nat.mul_add_div (Nat.succ_pos n),
          Nat.div_eq_of_lt c.isLt, Nat.mod_eq_of_lt c.isLt] }
  rw [hrep, PMF.bind_map, ← Probability.PMF.uniformOfFintype_map_equiv e, PMF.bind_map]
  simp only [Function.comp_def]
  refine congrArg _ (funext fun flat => ?_)
  exact congrArg (fun w => ProbComp.eval (adversary κ w)) (encodeNatRows_unflattenRows flat)

private theorem eval_coordTrialExact {n m q : ℕ} [Fact (Nat.Prime q)] (κ : ℕ)
    (adversary : ℕ → List Bool → ProbComp Bool)
    (block : Matrix (Fin m) (Fin (n + 1)) (ZMod q)) (j : Fin n) (g : ZMod q) :
    ProbComp.eval (coordTrialExact κ n m q adversary
        (List.ofFn fun i => List.ofFn fun c => (block i c).val) j.val g.val) =
      ProbComp.eval
        (coordinateTrial (fun M => adversary κ (encMatrix m (n + 1) q M)) j g block) := by
  unfold coordTrialExact coordinateTrial lweSelfReduceDistinguisher
  have hs' : ProbComp.eval (OracleComp.replicate n (uniformModNat q)) =
      (PMF.uniformOfFintype (Fin n → ZMod q)).map fun v => List.ofFn fun i => (v i).val :=
    ProbComp.eval_replicate_of_uniform n (uniformModNat q) ZMod.val
      (by simp [uniformModNat, ProbComp.eval_map, ProbComp.eval_uniform])
  have hr : ProbComp.eval (OracleComp.replicate m (uniformModNat q)) =
      (PMF.uniformOfFintype (Fin m → ZMod q)).map fun v => List.ofFn fun i => (v i).val :=
    ProbComp.eval_replicate_of_uniform m (uniformModNat q) ZMod.val
      (by simp [uniformModNat, ProbComp.eval_map, ProbComp.eval_uniform])
  simp only [ProbComp.eval_bind, ProbComp.eval_uniform, hs', hr, PMF.bind_map, Function.comp_def]
  refine congrArg _ (funext fun s' => congrArg _ (funext fun r => ?_))
  exact congrArg (fun w => ProbComp.eval (adversary κ w))
    (encodeNatRows_shiftRerandomizeRows block j g s' r)

private theorem countDist_le_argmaxGuess (q cU : ℕ) (hq : 0 < q) (counts : List ℕ) :
    (∀ g < q, countDist (counts.getD g 0) cU ≤
        countDist (counts.getD (argmaxGuess q cU counts) 0) cU) ∧
      argmaxGuess q cU counts < q := by
  have hfold : ∀ (l : List ℕ) (init : ℕ), init < q → (∀ g ∈ l, g < q) →
      (countDist (counts.getD init 0) cU ≤
          countDist (counts.getD (l.foldl (argmaxStep (counts, cU)) init) 0) cU) ∧
        (∀ g ∈ l, countDist (counts.getD g 0) cU ≤
          countDist (counts.getD (l.foldl (argmaxStep (counts, cU)) init) 0) cU) ∧
        l.foldl (argmaxStep (counts, cU)) init < q := by
    intro l
    induction l with
    | nil =>
      intro init hinit _
      exact ⟨le_rfl, fun _ h => False.elim (List.not_mem_nil h), hinit⟩
    | cons x xs ih =>
      intro init hinit hl
      have hx : x < q := hl x (List.mem_cons_self ..)
      have hxs : ∀ g ∈ xs, g < q := fun g hg => hl g (List.mem_cons_of_mem x hg)
      dsimp only [List.foldl_cons, argmaxStep]
      split_ifs with hlt
      · obtain ⟨h1, h2, h3⟩ := ih x hx hxs
        refine ⟨hlt.le.trans h1, fun g hg => ?_, h3⟩
        rcases List.mem_cons.mp hg with rfl | hgx
        · exact h1
        · exact h2 g hgx
      · obtain ⟨h1, h2, h3⟩ := ih init hinit hxs
        refine ⟨h1, fun g hg => ?_, h3⟩
        rcases List.mem_cons.mp hg with rfl | hgx
        · exact (not_lt.mp hlt).trans h1
        · exact h2 g hgx
  obtain ⟨_, hmax, hlt⟩ := hfold (List.range q) 0 hq (fun g hg => List.mem_range.mp hg)
  change (∀ g < q, countDist (counts.getD g 0) cU ≤
      countDist (counts.getD ((List.range q).foldl (argmaxStep (counts, cU)) 0) 0) cU) ∧
    (List.range q).foldl (argmaxStep (counts, cU)) 0 < q
  exact ⟨fun g hg => hmax g (List.mem_range.mpr hg), hlt⟩

private theorem argmaxGuess_eq_of_close {n q N : ℕ} [Fact (Nat.Prime q)]
    (X : Option (Fin n × ZMod q) → Fin N → Bool) (s : Fin n → ZMod q) {pR pU : ℝ}
    (hnone : |(trueCount (X none) : ℝ) - N * pU| < N * |pR - pU| / 4)
    (hsome : ∀ j g, |(trueCount (X (some (j, g))) : ℝ) - N * (if g = s j then pR else pU)| <
      N * |pR - pU| / 4) :
    ∀ j : Fin n,
      argmaxGuess q (trueCount (X none))
        (List.ofFn fun g : Fin q => trueCount (X (some (j, (g.val : ZMod q))))) = (s j).val := by
  intro j
  have hq : 0 < q := Nat.Prime.pos Fact.out
  let counts := List.ofFn fun g : Fin q => trueCount (X (some (j, (g.val : ZMod q))))
  obtain ⟨hmax, hlt⟩ := countDist_le_argmaxGuess q (trueCount (X none)) hq counts
  have hget (g : ℕ) (hg : g < q) :
      counts.getD g 0 = trueCount (X (some (j, (g : ZMod q)))) := by
    simp [counts, hg]
  let w : ZMod q := (argmaxGuess q (trueCount (X none)) counts : ZMod q)
  have hwval : w.val = argmaxGuess q (trueCount (X none)) counts := ZMod.val_natCast_of_lt hlt
  suffices w = s j by simpa [hwval] using congrArg ZMod.val this
  by_contra hne
  have hc : |(trueCount (X (some (j, s j))) : ℝ) - N * pR| < N * |pR - pU| / 4 := by
    simpa only [↓reduceIte] using hsome j (s j)
  have hw : |(trueCount (X (some (j, w))) : ℝ) - N * pU| < N * |pR - pU| / 4 := by
    simpa only [hne, ↓reduceIte] using hsome j w
  have hle_nat := hmax (s j).val (ZMod.val_lt _)
  rw [hget _ (ZMod.val_lt _), ZMod.natCast_zmod_val, hget _ hlt] at hle_nat
  have hle : |(trueCount (X (some (j, s j))) : ℝ) - trueCount (X none)| ≤
      |(trueCount (X (some (j, w))) : ℝ) - trueCount (X none)| := by
    have hcd (a b : ℕ) : (countDist a b : ℝ) = |(a : ℝ) - b| := by
      unfold countDist; split_ifs with h
      · rw [Nat.cast_sub h.le, abs_of_nonpos (by exact_mod_cast (by omega : (a : ℤ) - b ≤ 0))]
        ring
      · rw [Nat.cast_sub (not_lt.mp h),
          abs_of_nonneg (by exact_mod_cast (by omega : 0 ≤ (a : ℤ) - b))]
    simpa only [hcd] using (by exact_mod_cast hle_nat : (countDist _ _ : ℝ) ≤ countDist _ _)
  set cU := (trueCount (X none) : ℝ)
  set cR := (trueCount (X (some (j, s j))) : ℝ)
  set cW := (trueCount (X (some (j, w))) : ℝ)
  have hN : |(N : ℝ) * pR - N * pU| = N * |pR - pU| := by
    rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg N)]
  have h1 := abs_sub_comm (N * pU) cU ▸ abs_sub_le cW (N * pU) cU
  have h2 := abs_sub_comm (N * pR) cR ▸ abs_sub_le (N * pR) cR (N * pU)
  linarith [abs_sub_le cR cU (N * pU)]

private theorem sum_toNat_eq_trueCount {N : ℕ} (x : Fin N → Bool) :
    (∑ i : Fin N, (x i).toNat) = trueCount x := by
  unfold trueCount
  rw [Finset.card_filter]
  exact Finset.sum_congr rfl fun i _ => by cases x i <;> rfl

private theorem list_count_ofFn_true {N : ℕ} (x : Fin N → Bool) :
    (List.ofFn x).count true = trueCount x := by
  simpa only [BitString.weight_eq_sum_toNat, sum_toNat_eq_trueCount] using
    (BitString.count_true_ofFn x).trans (BitString.weight_eq_sum_toNat x)

private theorem encIntBin_map_ofFn_eq_encZModVec {n q : ℕ} [Fact (Nat.Prime q)]
    (gs : Fin n → ℕ) (s : Fin n → ZMod q) :
    (encList encIntBin ((List.ofFn gs).map Int.ofNat) = encZModVec n q s) ↔
      ∀ j : Fin n, gs j = (s j).val := by
  dsimp only [encZModVec, Function.Embedding.coeFn_mk]
  rw [encList_encZMod_eq, EmbeddingLike.apply_eq_iff_eq]
  simp only [List.map_ofFn, Function.comp_def]
  constructor
  · intro h j
    have hj := congrArg (fun l : List ℤ => l.getD j.val 0) h
    simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, j.isLt, ↓reduceDIte,
      Option.getD_some] at hj
    exact Int.ofNat.inj hj
  · intro h
    congr 1; funext j
    simp [h j]

private theorem eval_reduceSearchToDecisionExact_block {n m q : ℕ} [Fact (Nat.Prime q)]
    (κ : ℕ) (adversary : ℕ → List Bool → ProbComp Bool) (N : ℕ)
    (P : Matrix (Fin (searchSamples n q N m)) (Fin (n + 1)) (ZMod q)) :
    ProbComp.eval (reduceSearchToDecisionExact κ n m q N adversary
        (encMatrix (searchSamples n q N m) (n + 1) q P)) =
      (PMF.pi fun _ : Fin N =>
          uniformLaw fun M => adversary κ (encMatrix m (n + 1) q M)).bind fun xU =>
        (PMF.pi fun j : Fin n => PMF.pi fun g : Fin q => PMF.pi fun t : Fin N =>
          ProbComp.eval (coordinateTrial (fun M => adversary κ (encMatrix m (n + 1) q M))
            j (g.val : ZMod q) (indexedBlock P (some (j, (g.val : ZMod q))) t))).bind fun Xc =>
          PMF.pure (encList encIntBin
            ((List.ofFn fun j : Fin n => argmaxGuess q (trueCount xU)
              (List.ofFn fun g : Fin q => trueCount (Xc j g))).map Int.ofNat)) := by
  let D := fun M : Matrix (Fin m) (Fin (n + 1)) (ZMod q) => adversary κ (encMatrix m (n + 1) q M)
  unfold reduceSearchToDecisionExact reduceSearchToDecisionExactRows
  simp only [ProbComp.eval_bind, ProbComp.eval_pure]
  rw [ProbComp.eval_countTrue, eval_uniformTrialExact]
  simp_rw [sum_toNat_eq_trueCount]
  rw [PMF.bind_map]
  refine congrArg _ (funext fun xU => ?_)
  have htrial (j : Fin n) (g : Fin q) :
      ProbComp.eval ((List.range N).mapM fun t =>
        coordTrialExact κ n m q adversary
          (((decodeZModRows q (encMatrix (searchSamples n q N m) (n + 1) q P)).drop
            (((j.val * q + g.val) * N + t) * m)).take m) j.val g.val) =
        (PMF.pi fun t : Fin N =>
          ProbComp.eval (coordinateTrial D j (g.val : ZMod q)
            (indexedBlock P (some (j, (g.val : ZMod q))) t))).map List.ofFn := by
    rw [ProbComp.eval_mapM_range, Probability.PMF.piFin_eq_pi]
    congr 2; funext t
    rw [slice_decodeZModRows_encMatrix]
    have h1 := eval_coordTrialExact κ adversary (indexedBlock P (some (j, (g.val : ZMod q))) t) j
      (g.val : ZMod q)
    rw [ZMod.val_natCast_of_lt g.isLt] at h1
    exact h1
  have hcounts (j : Fin n) :
      ProbComp.eval ((List.range q).mapM fun g => do
        let res ← (List.range N).mapM fun t =>
          coordTrialExact κ n m q adversary
            (((decodeZModRows q (encMatrix (searchSamples n q N m) (n + 1) q P)).drop
              (((j.val * q + g) * N + t) * m)).take m) j.val g
        return res.count true) =
        (PMF.pi fun g : Fin q => PMF.pi fun t : Fin N =>
          ProbComp.eval (coordinateTrial D j (g.val : ZMod q)
            (indexedBlock P (some (j, (g.val : ZMod q))) t))).map
          (fun Xjg => List.ofFn fun g : Fin q => trueCount (Xjg g)) := by
    refine ProbComp.eval_mapM_range_map q _ _ (fun _ => trueCount) fun g => ?_
    rw [ProbComp.eval_bind, htrial j g, PMF.bind_map]
    simp only [ProbComp.eval_pure, PMF.map, Function.comp_def]
    congr 2; funext x
    exact congrArg PMF.pure (list_count_ofFn_true x)
  have hguesses := ProbComp.eval_mapM_range_map n
    (fun j : Fin n => PMF.pi fun g : Fin q => PMF.pi fun t : Fin N =>
      ProbComp.eval (coordinateTrial D j (g.val : ZMod q)
        (indexedBlock P (some (j, (g.val : ZMod q))) t)))
    (fun j => (List.range q).mapM (fun g => do
        let res ← (List.range N).mapM fun t =>
          coordTrialExact κ n m q adversary
            (((decodeZModRows q (encMatrix (searchSamples n q N m) (n + 1) q P)).drop
              (((j * q + g) * N + t) * m)).take m) j g
        return res.count true) >>= fun counts => pure (argmaxGuess q (trueCount xU) counts))
    (fun _ Xjg => argmaxGuess q (trueCount xU) (List.ofFn fun g : Fin q => trueCount (Xjg g)))
    (fun j => by rw [ProbComp.eval_bind, hcounts j, PMF.bind_map]; rfl)
  change (ProbComp.eval ((List.range n).mapM _)).bind _ = _
  rw [hguesses, PMF.bind_map]
  rfl

private noncomputable def estimatorKernel {n m q : ℕ} [Fact (Nat.Prime q)]
    (D : Matrix (Fin m) (Fin (n + 1)) (ZMod q) → ProbComp Bool) (N : ℕ)
    (o : Option (Fin n × ZMod q))
    (B : Fin N → Matrix (Fin m) (Fin (n + 1)) (ZMod q)) : PMF (Fin N → Bool) :=
  match o with
  | none => PMF.pi fun _ : Fin N => uniformLaw D
  | some (j, g) => PMF.pi fun t : Fin N => ProbComp.eval (coordinateTrial D j g (B t))

private theorem pi_option_split_eval {n m q : ℕ} [Fact (Nat.Prime q)]
    (D : Matrix (Fin m) (Fin (n + 1)) (ZMod q) → ProbComp Bool) (N : ℕ)
    (B : Option (Fin n × ZMod q) → Fin N → Matrix (Fin m) (Fin (n + 1)) (ZMod q)) :
    (PMF.pi fun _ : Fin N => uniformLaw D).bind (fun xU =>
      (PMF.pi fun j : Fin n => PMF.pi fun g : Fin q => PMF.pi fun t : Fin N =>
        ProbComp.eval (coordinateTrial D j (g.val : ZMod q)
          (B (some (j, (g.val : ZMod q))) t))).bind fun Xc =>
        PMF.pure (encList encIntBin
          ((List.ofFn fun j : Fin n => argmaxGuess q (trueCount xU)
            (List.ofFn fun g : Fin q => trueCount (Xc j g))).map Int.ofNat))) =
      (PMF.pi fun o => estimatorKernel D N o (B o)).bind
        fun X => PMF.pure (encList encIntBin
          ((List.ofFn fun j : Fin n => argmaxGuess q (trueCount (X none))
            (List.ofFn fun g : Fin q => trueCount (X (some (j, (g.val : ZMod q)))))).map
            Int.ofNat)) := by
  let K (o : Option (Fin n × ZMod q)) := estimatorKernel D N o (B o)
  let e : Option (Fin n × Fin q) ≃ Option (Fin n × ZMod q) :=
    { toFun := Option.map fun (j, g) => (j, (g.val : ZMod q))
      invFun := Option.map fun (j, g) => (j, ⟨g.val, ZMod.val_lt g⟩)
      left_inv := fun x => by
        cases x with
        | none => simp
        | some p => ext; simp [Nat.mod_eq_of_lt p.snd.isLt]
      right_inv := fun x => by cases x with | none => simp | some p => simp }
  have hreindex : (PMF.pi fun o => K o).map (fun X k => X (e k)) =
      PMF.pi fun k : Option (Fin n × Fin q) => K (e k) :=
    Probability.PMF.pi_map_piCongrLeft_symm K e
  have hRHS : (PMF.pi fun o => K o).bind (fun X => PMF.pure (encList encIntBin
      ((List.ofFn fun j : Fin n => argmaxGuess q (trueCount (X none))
        (List.ofFn fun g : Fin q => trueCount (X (some (j, (g.val : ZMod q)))))).map
        Int.ofNat))) =
      (PMF.pi fun k : Option (Fin n × Fin q) => K (e k)).bind fun X' => PMF.pure (encList encIntBin
        ((List.ofFn fun j : Fin n => argmaxGuess q (trueCount (X' none))
          (List.ofFn fun g : Fin q => trueCount (X' (some (j, g))))).map Int.ofNat)) := by
    rw [← hreindex, PMF.bind_map]
    rfl
  rw [hRHS, Probability.PMF.pi_option_eq_bind (fun k => K (e k)), PMF.bind_bind]
  refine congrArg _ (funext fun xU => ?_)
  rw [PMF.bind_map]
  have hcurry : PMF.pi (fun j : Fin n => PMF.pi fun g : Fin q =>
      PMF.pi fun t : Fin N => ProbComp.eval (coordinateTrial D j (g.val : ZMod q)
        (B (some (j, (g.val : ZMod q))) t))) =
      (PMF.pi fun a : Fin n × Fin q => K (e (some a))).map Function.curry :=
    (Probability.PMF.pi_map_curry fun a : Fin n × Fin q => K (e (some a))).symm
  rw [hcurry, PMF.bind_map]
  rfl

private theorem eval_reduceSearchToDecisionExact (n m q : ℕ) [Fact (Nat.Prime q)]
    (κ : ℕ) (noise : PMF (ZMod q)) (adversary : ℕ → List Bool → ProbComp Bool) (N : ℕ)
    (s : Fin n → ZMod q) :
    (sampleLaw n (searchSamples n q N m) q noise s).bind
        (fun P => ProbComp.eval (reduceSearchToDecisionExact κ n m q N adversary
          (encMatrix (searchSamples n q N m) (n + 1) q P))) =
      (PMF.pi fun o => PMF.pi fun _ : Fin N =>
        estimatorLaw noise (fun M => adversary κ (encMatrix m (n + 1) q M)) s o).bind fun X =>
          PMF.pure (encList encIntBin
            ((List.ofFn fun j : Fin n => argmaxGuess q (trueCount (X none))
              (List.ofFn fun g : Fin q => trueCount (X (some (j, (g.val : ZMod q)))))).map
              Int.ofNat)) := by
  let D := fun M : Matrix (Fin m) (Fin (n + 1)) (ZMod q) => adversary κ (encMatrix m (n + 1) q M)
  have hK (o : Option (Fin n × ZMod q)) :
      (PMF.pi fun _ : Fin N => sampleLaw n m q noise s).bind (estimatorKernel D N o) =
        PMF.pi fun _ : Fin N => estimatorLaw noise D s o := by
    rcases o with _ | ⟨j, g⟩
    · rw [show estimatorKernel D N none = fun _ => PMF.pi fun _ : Fin N => uniformLaw D from
          funext fun _ => rfl, PMF.bind_const]
      rfl
    · rw [show estimatorKernel D N (some (j, g)) = fun B => PMF.pi fun t : Fin N =>
          ProbComp.eval (coordinateTrial D j g (B t)) from funext fun _ => rfl]
      rw [← Probability.PMF.pi_bind (fun _ : Fin N => sampleLaw n m q noise s)
        (fun _ M => ProbComp.eval (coordinateTrial D j g M))]
      congr 1; funext t
      exact sampleLaw_bind_coordinateTrial noise D s j g
  calc (sampleLaw n (searchSamples n q N m) q noise s).bind
        (fun P => ProbComp.eval (reduceSearchToDecisionExact κ n m q N adversary
          (encMatrix (searchSamples n q N m) (n + 1) q P)))
      = ((sampleLaw n (searchSamples n q N m) q noise s).map indexedBlock).bind (fun B =>
          (PMF.pi fun o => estimatorKernel D N o (B o)).bind fun X => PMF.pure (encList encIntBin
            ((List.ofFn fun j : Fin n => argmaxGuess q (trueCount (X none))
              (List.ofFn fun g : Fin q => trueCount (X (some (j, (g.val : ZMod q)))))).map
              Int.ofNat))) := by
        rw [PMF.bind_map]
        refine congrArg _ (funext fun P => ?_)
        exact (eval_reduceSearchToDecisionExact_block κ adversary N P).trans
          (pi_option_split_eval D N (indexedBlock P))
    _ = ((PMF.pi fun o => PMF.pi fun _ : Fin N => sampleLaw n m q noise s).bind fun B =>
          PMF.pi fun o => estimatorKernel D N o (B o)).bind fun X => PMF.pure (encList encIntBin
            ((List.ofFn fun j : Fin n => argmaxGuess q (trueCount (X none))
              (List.ofFn fun g : Fin q => trueCount (X (some (j, (g.val : ZMod q)))))).map
              Int.ofNat)) := by
        rw [sampleLaw_map_indexedBlock, PMF.bind_bind]
    _ = _ := by
        rw [← Probability.PMF.pi_bind]
        exact congrArg (fun ν : ∀ o, PMF (Fin N → Bool) => (PMF.pi ν).bind _) (funext hK)

private theorem searchGame_reduceSearchToDecisionExact {n m q : ℕ} [Fact (Nat.Prime q)]
    (κ : ℕ) (noise : PMF (ZMod q)) (adversary : ℕ → List Bool → ProbComp Bool) (N : ℕ) :
    (PMF.uniformOfFintype (Fin n → ZMod q)).bind (fun s =>
      (PMF.pi fun o => PMF.pi fun _ : Fin N =>
        estimatorLaw noise (fun M => adversary κ (encMatrix m (n + 1) q M)) s o).bind fun X =>
          PMF.pure (decide (∀ j : Fin n,
            argmaxGuess q (trueCount (X none))
              (List.ofFn fun g : Fin q => trueCount (X (some (j, (g.val : ZMod q))))) =
              (s j).val))) =
      searchGame n (searchSamples n q N m) q noise
        (reduceSearchToDecisionExact κ n m q N adversary) := by
  simp only [searchGame, pmf_norm]
  refine congrArg _ (funext fun s => ?_)
  have hev := eval_reduceSearchToDecisionExact n m q κ noise adversary N s
  have hev_map := congrArg (PMF.map fun w => decide (w = encZModVec n q s)) hev
  rw [PMF.map_bind, PMF.map_bind] at hev_map
  simp only [PMF.map, PMF.pure_bind, Function.comp_def, encIntBin_map_ofFn_eq_encZModVec]
    at hev_map
  simpa only [sampleLaw, pmf_norm] using hev_map.symm

private theorem searchGame_exact_false_le {n m q : ℕ} [Fact (Nat.Prime q)]
    (noise : PMF (ZMod q)) (D : Matrix (Fin m) (Fin (n + 1)) (ZMod q) → ProbComp Bool)
    (N : ℕ) (s : Fin n → ZMod q) :
    ((PMF.pi fun o => PMF.pi fun _ : Fin N => estimatorLaw noise D s o).map
      fun X => decide (∀ j : Fin n,
        argmaxGuess q (trueCount (X none))
          (List.ofFn fun g : Fin q => trueCount (X (some (j, (g.val : ZMod q))))) =
          (s j).val)) false ≤
      ENNReal.ofReal ((n * q + 1) * (2 * Real.exp (-(N * |(realLaw noise D true).toReal -
        (uniformLaw D true).toReal| ^ 2) / 8))) := by
  set pR := (realLaw noise D true).toReal
  set pU := (uniformLaw D true).toReal
  set B := (n * q + 1) * (2 * Real.exp (-(N * |pR - pU| ^ 2) / 8))
  have hB : 0 ≤ B := by positivity
  rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply,
    ENNReal.le_ofReal_iff_toReal_le (PMF.toOuterMeasure_ne_top _ _) hB]
  set μ := PMF.pi fun o => PMF.pi fun _ : Fin N => estimatorLaw noise D s o
  let p (o : Option (Fin n × ZMod q)) : ℝ := (estimatorLaw noise D s o true).toReal
  let E (o : Option (Fin n × ZMod q)) : Set (Option (Fin n × ZMod q) → Fin N → Bool) :=
    {X | N * |pR - pU| / 4 ≤ |(trueCount (X o) : ℝ) - N * p o|}
  have hpre : ((fun X => decide (∀ j : Fin n, argmaxGuess q (trueCount (X none))
      (List.ofFn fun g : Fin q => trueCount (X (some (j, (g.val : ZMod q))))) =
      (s j).val)) ⁻¹' {false}) ⊆ ⋃ o ∈ Finset.univ, E o := by
    intro X hX
    simp only [Set.mem_preimage, Set.mem_singleton_iff, decide_eq_false_iff_not] at hX
    by_contra hnot
    simp only [Set.mem_iUnion, Finset.mem_univ, exists_const, not_exists, Set.mem_ofPred_eq,
      not_le, E] at hnot
    refine hX (argmaxGuess_eq_of_close X s (pR := pR) (pU := pU) ?_ (fun j g => ?_))
    · simpa [p, estimatorLaw] using hnot none
    · by_cases hg : g = s j <;> simpa [p, estimatorLaw, hg] using hnot (some (j, g))
  have hE (o : Option (Fin n × ZMod q)) :
      (μ.toOuterMeasure (E o)).toReal ≤ 2 * Real.exp (-(N * |pR - pU| ^ 2) / 8) := by
    have h := Probability.PMF.iid_bool_count_far_le (N := N) (estimatorLaw noise D s o)
      (ε := N * |pR - pU| / 4) (by positivity)
    change ((PMF.pi fun _ : Fin N => estimatorLaw noise D s o).toOuterMeasure
      {x | N * |pR - pU| / 4 ≤ |(trueCount x : ℝ) - N * p o|}).toReal ≤ _ at h
    rw [← Probability.PMF.pi_map_eval
      (fun o => PMF.pi fun _ : Fin N => estimatorLaw noise D s o) o,
      PMF.toOuterMeasure_map_apply] at h
    refine h.trans_eq ?_
    congr 2
    rcases eq_or_ne (N : ℝ) 0 with hN | hN
    · simp [hN]
    · field_simp; ring
  calc (μ.toOuterMeasure _).toReal
      ≤ (μ.toOuterMeasure (⋃ o ∈ Finset.univ, E o)).toReal :=
        ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _) (MeasureTheory.measure_mono hpre)
    _ ≤ ∑ o, (μ.toOuterMeasure (E o)).toReal :=
        Probability.PMF.toOuterMeasure_toReal_biUnion_finset_le μ Finset.univ E
    _ ≤ ∑ _o : Option (Fin n × ZMod q), 2 * Real.exp (-(N * |pR - pU| ^ 2) / 8) :=
        Finset.sum_le_sum fun o _ => hE o
    _ = B := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_option, Fintype.card_prod,
          Fintype.card_fin, ZMod.card, nsmul_eq_mul, B]
        push_cast; ring

/-- Concrete finite-budget success bound for the exact-uniform computable-argmax twin
`reduceSearchToDecisionExact`. -/
private theorem searchToDecisionExact {n m q : ℕ} [Fact (Nat.Prime q)] {noise : PMF (ZMod q)}
    (κ : ℕ) (adversary : ℕ → List Bool → ProbComp Bool) (N : ℕ) :
    1 - (n * q + 1) * (2 * Real.exp (-(N * (Game.advantage
        (distinguishingGame
          (realEnsemble (fun _ => n) (fun _ => m) (fun _ => q) (fun _ => noise) 0)
          (adversary κ))
        (distinguishingGame (uniformEnsemble (fun _ => n) (fun _ => m) (fun _ => q) 0)
          (adversary κ)) : ℝ) ^ 2) / 8)) ≤
      Game.succProbability (searchGame n (searchSamples n q N m) q noise
        (reduceSearchToDecisionExact κ n m q N adversary)) := by
  set D := fun M : Matrix (Fin m) (Fin (n + 1)) (ZMod q) => adversary κ (encMatrix m (n + 1) q M)
  set B := (n * q + 1) * (2 * Real.exp (-(N * |(realLaw noise D true).toReal -
    (uniformLaw D true).toReal| ^ 2) / 8))
  have hB : 0 ≤ B := by positivity
  set game := searchGame n (searchSamples n q N m) q noise
    (reduceSearchToDecisionExact κ n m q N adversary) with hgame
  simp only [Game.coe_advantage, Game.coe_succProbability, distinguishingGame_eq_bind,
    realEnsemble, uniformEnsemble, pmf_norm]
  change 1 - B ≤ (game true).toReal
  have hfalse : game false ≤ ENNReal.ofReal B := by
    rw [hgame, ← searchGame_reduceSearchToDecisionExact κ noise adversary N]
    exact PMF.bind_apply_le_on_support _ fun s _ => searchGame_exact_false_le noise D N s
  linarith [PMF.toReal_false_eq_one_sub game, ENNReal.toReal_le_of_le_ofReal hB hfalse]

/-- Concrete finite-budget search success bound for the computable PPT reduction
`reduceSearchToDecisionWord`, combining the Hoeffding bound for `reduceSearchToDecisionExact` with
the total-variation approximation error from `ProbComp.sampleModNat`. -/
theorem searchToDecisionWord {n m q : ℕ} [Fact (Nat.Prime q)] {noise : PMF (ZMod q)}
    (κ : ℕ) (adversary : ℕ → List Bool → ProbComp Bool) (N width : ℕ) :
    1 - (n * q + 1) * (2 * Real.exp (-(N * (Game.advantage
          (distinguishingGame
            (realEnsemble (fun _ => n) (fun _ => m) (fun _ => q) (fun _ => noise) 0)
            (adversary κ))
          (distinguishingGame (uniformEnsemble (fun _ => n) (fun _ => m) (fun _ => q) 0)
            (adversary κ)) : ℝ) ^ 2) / 8)) -
        ((N * (m * (n + 1) + n * q * (n + m)) : ℕ) : ℝ) * ((q : ℝ) / 2 ^ width) ≤
      Game.succProbability (searchGame n (searchSamples n q N m) q noise
        (reduceSearchToDecisionWord κ n m q N width adversary)) := by
  let ε : ℝ := ((N * (m * (n + 1) + n * q * (n + m)) : ℕ) : ℝ) * ((q : ℝ) / 2 ^ width)
  have hε : 0 ≤ ε := by positivity
  have hENN :
      ((N * (m * (n + 1) + n * q * (n + m)) : ℕ) : ℝ≥0∞) * ((q : ℝ≥0∞) / 2 ^ width) =
        ENNReal.ofReal ε := by
    dsimp only [ε]
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
      ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast]
    simp [ENNReal.ofReal_pow]
  have hclose : CloseTo
      (searchGame n (searchSamples n q N m) q noise
        (reduceSearchToDecisionExact κ n m q N adversary))
      (searchGame n (searchSamples n q N m) q noise
        (reduceSearchToDecisionWord κ n m q N width adversary))
      (ENNReal.ofReal ε) := by
    simp only [searchGame, pmf_norm, ← hENN]
    refine CloseTo.bind_right _ fun s _ => CloseTo.bind_right _ fun A _ =>
      CloseTo.bind_right _ fun e _ => ?_
    exact (closeTo_reduceSearchToDecisionExact_word κ n m q N width adversary _).map _
  have hdiff := hclose.abs_toReal_sub_le hε {true}
  rw [PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_apply_singleton,
    ← Game.coe_succProbability, ← Game.coe_succProbability] at hdiff
  have hexact := searchToDecisionExact (n := n) (m := m) (q := q) (noise := noise) κ adversary N
  linarith [(abs_le.mp hdiff).right]

private theorem exp_mul_add_le (a b : ℝ) (hb : 4 ≤ b) :
    (a + 1) * (2 * Real.exp (-(a + b))) ≤ 2 / 5 := by
  have ha1 : (a + 1) * Real.exp (-a) ≤ 1 := by
    calc (a + 1) * Real.exp (-a) ≤ Real.exp a * Real.exp (-a) :=
          mul_le_mul_of_nonneg_right (Real.add_one_le_exp a) (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hb4 : Real.exp (-b) ≤ 1 / 5 := by
    have h5 : (5 : ℝ) ≤ Real.exp 4 := by linarith [Real.add_one_le_exp (4 : ℝ)]
    calc Real.exp (-b) ≤ Real.exp (-4) := Real.exp_le_exp.mpr (by linarith)
      _ = (Real.exp 4)⁻¹ := Real.exp_neg 4
      _ ≤ 1 / 5 := by rw [one_div]; exact inv_anti₀ (by norm_num) h5
  calc (a + 1) * (2 * Real.exp (-(a + b)))
      = 2 * ((a + 1) * Real.exp (-a)) * Real.exp (-b) := by
        rw [neg_add, Real.exp_add]; ring
    _ ≤ 2 * 1 * (1 / 5) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left ha1 (by norm_num)) hb4 (Real.exp_pos _).le
          (by positivity)
    _ = 2 / 5 := by norm_num

private theorem nat_tv_bound_le (N A q k : ℕ) :
    ((N * A : ℕ) : ℝ) * ((q : ℝ) / 2 ^ (q + N + A + k + 4)) ≤ 1 / 16 := by
  have hprod : (N * A * q : ℕ) ≤ 2 ^ (q + N + A) := by
    calc N * A * q ≤ 2 ^ N * 2 ^ A * 2 ^ q :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.lt_two_pow_self.le) (Nat.lt_two_pow_self.le))
            (Nat.lt_two_pow_self.le)
      _ = 2 ^ (q + N + A) := by
          rw [← Nat.pow_add, ← Nat.pow_add, show N + A + q = q + N + A by omega]
  have hpow : (2 : ℝ) ^ (q + N + A + k + 4) = (2 : ℝ) ^ (q + N + A) * 2 ^ (k + 4) := by
    rw [show q + N + A + k + 4 = (q + N + A) + (k + 4) by omega, pow_add]
  have h16 : (16 : ℝ) ≤ (2 : ℝ) ^ (k + 4) := by
    calc (16 : ℝ) = (2 : ℝ) ^ 4 := by norm_num
      _ ≤ (2 : ℝ) ^ (k + 4) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hden : (N * A * q : ℝ) ≤ (2 : ℝ) ^ (q + N + A) := by exact_mod_cast hprod
  rw [Nat.cast_mul, mul_div_assoc', div_le_iff₀ (by positivity)]
  calc ((N : ℝ) * A) * q ≤ (2 : ℝ) ^ (q + N + A) := by simpa [mul_assoc] using hden
    _ = 1 / 16 * ((2 : ℝ) ^ (q + N + A) * 16) := by ring
    _ ≤ 1 / 16 * ((2 : ℝ) ^ (q + N + A) * 2 ^ (k + 4)) := by gcongr
    _ = 1 / 16 * 2 ^ (q + N + A + k + 4) := by rw [hpow]

private theorem search_succ_gt_quarter_of_inv_bound {n m q κ C : ℕ} [Fact (Nat.Prime q)]
    (noise : PMF (ZMod q)) (adversary : ℕ → List Bool → ProbComp Bool)
    (hC : 0 < C)
    (hinv : 1 / (C : ℝ) < (Game.advantage
      (distinguishingGame (realEnsemble (fun _ => n) (fun _ => m) (fun _ => q) (fun _ => noise) 0)
        (adversary κ))
      (distinguishingGame (uniformEnsemble (fun _ => n) (fun _ => m) (fun _ => q) 0)
        (adversary κ)) : ℝ)) :
    (1 / 4 : ℝ) < Game.succProbability (searchGame n (searchSamples n q
        (C ^ 2 * (8 * (n * q + κ + 4))) m) q noise
      (reduceSearchToDecisionWord κ n m q (C ^ 2 * (8 * (n * q + κ + 4)))
        (q + C ^ 2 * (8 * (n * q + κ + 4)) + (m * (n + 1) + n * q * (n + m)) + κ + 4)
        adversary)) := by
  let N := C ^ 2 * (8 * (n * q + κ + 4))
  let width := q + N + (m * (n + 1) + n * q * (n + m)) + κ + 4
  let adv : ℝ := Game.advantage
    (distinguishingGame (realEnsemble (fun _ => n) (fun _ => m) (fun _ => q) (fun _ => noise) 0)
      (adversary κ))
    (distinguishingGame (uniformEnsemble (fun _ => n) (fun _ => m) (fun _ => q) 0)
      (adversary κ))
  have hadv_sq : ((n * q + κ + 4 : ℕ) : ℝ) ≤ (N : ℝ) * adv ^ 2 / 8 := by
    have h1 : 1 ≤ (C : ℝ) * adv := by
      have h1' : 1 < adv * C := (div_lt_iff₀ (by positivity)).mp hinv
      linarith
    have h2 : 1 ≤ (C : ℝ) ^ 2 * adv ^ 2 := by
      simpa [mul_pow] using pow_le_pow_left₀ (by positivity) h1 2
    have hmul : ((n * q + κ + 4 : ℕ) : ℝ) * 8 ≤ (N : ℝ) * adv ^ 2 := by
      calc ((n * q + κ + 4 : ℕ) : ℝ) * 8
          = 1 * (8 * ((n * q + κ + 4 : ℕ) : ℝ)) := by ring
        _ ≤ ((C : ℝ) ^ 2 * adv ^ 2) * (8 * ((n * q + κ + 4 : ℕ) : ℝ)) := by gcongr
        _ = (N : ℝ) * adv ^ 2 := by dsimp only [N]; push_cast; ring
    linarith
  have hhoeff : (n * q + 1 : ℝ) * (2 * Real.exp (-(N * adv ^ 2) / 8)) ≤ 2 / 5 := by
    have hle : Real.exp (-(N * adv ^ 2) / 8) ≤ Real.exp (-((n * q : ℝ) + ((κ + 4 : ℕ) : ℝ))) := by
      refine Real.exp_le_exp.mpr ?_
      push_cast at hadv_sq ⊢
      linarith
    calc (n * q + 1 : ℝ) * (2 * Real.exp (-(N * adv ^ 2) / 8))
        ≤ (n * q + 1 : ℝ) * (2 * Real.exp (-((n * q : ℝ) + ((κ + 4 : ℕ) : ℝ)))) := by gcongr
      _ ≤ 2 / 5 := exp_mul_add_le (n * q) (κ + 4 : ℕ) (by exact_mod_cast (by omega : 4 ≤ κ + 4))
  have htv := nat_tv_bound_le N (m * (n + 1) + n * q * (n + m)) q κ
  have hbound := searchToDecisionWord (n := n) (m := m) (q := q) (noise := noise) κ adversary
    N width
  linarith

/-- Any uniform strict PPT decision distinguisher with non-negligible advantage yields an efficient
uniform strict PPT search adversary violating `PrimeSearchLWE` on a unary polynomial-time
sample schedule. -/
private theorem not_primeSearchLWE_of_nonnegl_advantage (n m q : ℕ → ℕ)
    [∀ κ, Fact (Nat.Prime (q κ))]
    (noise : (κ : ℕ) → PMF (ZMod (q κ)))
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hm : ComputableInPolyTime m encUnary encUnary)
    (hq : ComputableInPolyTime q encUnary encUnary)
    (adversary : ℕ → List Bool → ProbComp Bool) (hadversary : IsPPT encBool adversary)
    (hnonnegl : ¬ Negligible fun κ => Game.advantage
      (distinguishingGame (realEnsemble n m q noise κ) (adversary κ))
      (distinguishingGame (uniformEnsemble n m q κ) (adversary κ))) :
    ∃ M : ℕ → ℕ, ComputableInPolyTime M encUnary encUnary ∧
      ¬ PrimeSearchLWE n M q noise := by
  have hex : ∃ p : ℕ → ℕ, PolynomiallyBounded p ∧ (∀ κ, 0 < p κ) ∧
      ∃ᶠ κ : ℕ in atTop, 1 / (p κ : ℝ) <
        (Game.advantage
          (distinguishingGame (realEnsemble n m q noise κ) (adversary κ))
          (distinguishingGame (uniformEnsemble n m q κ) (adversary κ)) : ℝ) := by
    rw [negligible_iff_eventually_le_inv_polynomial] at hnonnegl
    push Not at hnonnegl
    exact hnonnegl
  obtain ⟨p, hp, hpos, hfreq⟩ := hex
  obtain ⟨c, d, hcd⟩ := polynomiallyBounded_iff_le.mp hp
  have hc_pos : 0 < c := by
    have h0 := hcd 0
    have hp0 := hpos 0
    simp only [zero_add, one_pow, mul_one] at h0
    omega
  let N (κ : ℕ) : ℕ := (c * (κ + 1) ^ d) ^ 2 * (8 * (n κ * q κ + κ + 4))
  let width (κ : ℕ) : ℕ := q κ + N κ + (m κ * (n κ + 1) + n κ * q κ * (n κ + m κ)) + κ + 4
  let M (κ : ℕ) : ℕ := searchSamples (n κ) (q κ) (N κ) (m κ)
  have hN : ComputableInPolyTime N encUnary encUnary := by
    dsimp only [N]
    have hcpoly := unary_mul' (const c) ((unary_pow d).comp (unary_add' id' (const 1)))
    exact unary_mul' ((unary_pow 2).comp hcpoly)
      (unary_mul' (const 8) (unary_add' (unary_add' (unary_mul' hn hq) id') (const 4)))
  have hwidth : ComputableInPolyTime width encUnary encUnary := by
    dsimp only [width]
    have hA := unary_add' (unary_mul' hm (unary_add' hn (const 1)))
      (unary_mul' (unary_mul' hn hq) (unary_add' hn hm))
    exact unary_add' (unary_add' (unary_add' (unary_add' hq hN) hA) id') (const 4)
  have hM : ComputableInPolyTime M encUnary encUnary := by
    dsimp only [M, searchSamples]
    exact unary_mul' (unary_mul' (unary_add' (unary_mul' hn hq) (const 1)) hN) hm
  refine ⟨M, hM, fun hsearch => ?_⟩
  let red : ℕ → List Bool → ProbComp (List Bool) :=
    fun κ word => reduceSearchToDecisionWord κ (n κ) (m κ) (q κ) (N κ) (width κ) adversary word
  have hred : IsPPT encBits red := isPPT_reduceSearchToDecisionWord hn hm hq hN hwidth hadversary
  have hev : ∀ᶠ κ : ℕ in atTop,
      (Game.succProbability (searchGame (n κ) (M κ) (q κ) (noise κ) (red κ)) : ℝ) ≤ 1 / 4 := by
    filter_upwards [negligible_iff_eventually_le_inv_pow.mp (hsearch red hred) 1,
      eventually_ge_atTop 4] with κ hκ hκ4
    have h1 : (Game.succProbability (searchGame (n κ) (M κ) (q κ) (noise κ) (red κ)) : ℝ) ≤
        1 / (κ : ℝ) := by
      simpa only [pow_one, one_div] using (by exact_mod_cast hκ :
        (Game.succProbability (searchGame (n κ) (M κ) (q κ) (noise κ) (red κ)) : ℝ) ≤
          (1 / (κ : ℝ) ^ 1))
    exact h1.trans (one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hκ4))
  obtain ⟨κ, hadv, hsucc⟩ := (hfreq.and_eventually hev).exists
  have hinv : 1 / ((c * (κ + 1) ^ d : ℕ) : ℝ) <
      (Game.advantage
        (distinguishingGame (realEnsemble (fun _ => n κ) (fun _ => m κ) (fun _ => q κ)
          (fun _ => noise κ) 0) (adversary κ))
        (distinguishingGame (uniformEnsemble (fun _ => n κ) (fun _ => m κ) (fun _ => q κ) 0)
          (adversary κ)) : ℝ) :=
    lt_of_le_of_lt (one_div_le_one_div_of_le (by exact_mod_cast hpos κ)
      (by exact_mod_cast hcd κ)) hadv
  have hquarter := search_succ_gt_quarter_of_inv_bound (noise κ) adversary
    (by positivity : 0 < c * (κ + 1) ^ d) hinv
  linarith

/-- Average-case search-to-decision step for prime-modulus LWE after `[Regev2009]` Lemma 4.2
(p. 31, May 2, 2009 author PDF), under the novel uniform-secret negligible-success assumption
`PrimeSearchLWE` (worst-case Lemma 4.2 remains open; no `CslibFrontierResults/` registration is
claimed).

When `n`, `m`, and `q` (`q` prime) are computable in unary polynomial time and `PrimeSearchLWE`
holds across all unary polynomial-time sample schedules `M`, `PrimeDecisionLWE n m q noise` follows
for uniform secrets `Fin (n κ) → ZMod (q κ)` by Hoeffding amplification over
`searchSamples (n κ) (q κ) (N κ) (m κ)` samples with `ProbComp.sampleModNat` width `width κ`. -/
theorem primeDecisionLWE_of_primeSearchLWE (n m q : ℕ → ℕ)
    [∀ κ, Fact (Nat.Prime (q κ))]
    (noise : (κ : ℕ) → PMF (ZMod (q κ)))
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hm : ComputableInPolyTime m encUnary encUnary)
    (hq : ComputableInPolyTime q encUnary encUnary)
    (hsearch : ∀ M : ℕ → ℕ, ComputableInPolyTime M encUnary encUnary →
      PrimeSearchLWE n M q noise) :
    PrimeDecisionLWE n m q noise := by
  intro adversary hadversary
  by_contra hnonnegl
  obtain ⟨M, hM, hnot⟩ :=
    not_primeSearchLWE_of_nonnegl_advantage n m q noise hn hm hq adversary hadversary hnonnegl
  exact hnot (hsearch M hM)

end Cslib.Crypto.PrimeLWE
