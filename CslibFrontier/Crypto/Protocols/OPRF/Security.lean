/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
public import CslibFrontier.Computability.Probabilistic.Memoize
public import CslibFrontier.Computability.Probabilistic.Oracle
public import CslibFrontier.Computability.Probabilistic.Oracle.RunState
public import CslibFrontier.Computability.Probabilistic.UniformNat.ModIndex
public import CslibFrontier.Crypto.Computational.DiffieHellman.Decodable
public import CslibFrontier.Crypto.Protocols.OPRF.Scheme
public import CslibFrontier.Languages.Probabilistic.BitString
public import CslibFrontier.Languages.Probabilistic.RandomOracle
public import Mathlib.Data.FinEnum
import CslibFrontier.Computability.Interactive.Security.Oracle
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Probabilistic.Oracle.CachedSampler
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.QueryBounds
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Crypto.Computational.DiffieHellman.EncodingBounds
import CslibFrontier.Crypto.Computational.DiffieHellman.SampleExp
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.UniformNat.LowerBound
import CslibFrontier.Languages.Probabilistic.UntilBad.Flag
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.StatisticalDistance.CloseTo
import CslibFrontier.Tactic.EncLen

/-!
# Computational ROM security of Diffie–Hellman OPRF (`OPRF1` and `OPRF2`)

Building on `CslibFrontier/Crypto/Protocols/OPRF/Scheme.lean`, this module formalizes the
random-oracle pseudorandomness of `F'(k, x) := H'(x, k • H(x))` ([BonehShoup2023], Section 11.6.3,
eq. (11.21), pp. 454–456) and its certified strict-PPT reduction to standard Computational
Diffie–Hellman (`CDH`) ([BonehShoup2023], Exercise 11.3, p. 458), together with the
deviating-sender wrong-output randomness bound for `OPRF2` (p. 456).

* **ROM PRF game (`oprfPRFWordRealGame`, `oprfPRFWordIdealGame`, `OPRFWordPRF`):** models a
  fair-coin word distinguisher given `(n, d, pk)` (`pk = F.encode d (k • g)` when
  `includePK = true` for `OPRF2`, and `pk = []` when `includePK = false` for `OPRF1`) and oracle
  access `OPRFOp` to `.hashIn` (`H`), `.hashOut` (`H'`), and `.eval` (`F'(k, ·)` in real vs. an
  independent random function `R(·)` in ideal).
* **Certified CDH reduction (`oprfToCDHWord`, `isPPTOn_oprfToCDHWord`, `CDH.oprfWordPRF`):** using a
  `fillMissing` random-oracle simulation for unevaluated `H`-queries, `CloseTo` uniform-exponent
  hops, `ProbOracleComp.closeTo_runWith_of_untilBad_inv`, and the self-contained 0-query bound for
  `1 / order`, standard `F.toPrimeOrderGroupFamily.CDH setup` (zero novel hardness assumptions!)
  implies both `OPRF2` (`includePK = true`) and `OPRF1` (`includePK = false`) word-level ROM PRF
  security whenever `setup` has polynomially bounded description and group-element encodings.
* **Deviating-sender `OPRF2` security (`oprf2_deviating_sender_hit_le`,
  `closeTo_oprf2_deviating_sender_rom_eval`):** when a deviating `OPRF2` sender adds `dev v ≠ 0` to
  `k • v`, the fair-coin receiver's unblinded output hits any fixed set of `Q` sender queries to
  `H'` with probability at most `Q / (F.order d - 1) + 2 / 2 ^ n`, leaving `H'(x, unblinded)` close
  to uniform.

## Main definitions

* `Cslib.Crypto.Protocols.OPRF.OPRFOp`: ROM OPRF adversary oracle operations (`.hashIn`, `.hashOut`,
  `.eval`).
* `Cslib.Crypto.Protocols.OPRF.encOPRFPRFInput`: input encoding `(n, d, pk)` for ROM OPRF
  distinguishers.
* `Cslib.Crypto.Protocols.OPRF.oprfPRFWordRealGame`,
  `Cslib.Crypto.Protocols.OPRF.oprfPRFWordIdealGame`,
  `Cslib.Crypto.Protocols.OPRF.OPRFWordPRF`: fair-coin word-level ROM PRF games and security notion.
* `Cslib.Crypto.Protocols.OPRF.oprfToCDHWord`: certified strict-PPT reduction from `OPRFWordPRF` to
  word-level `WordCDH`.

## Main results

* `Cslib.Crypto.Protocols.OPRF.isPPTOn_oprfToCDHWord`: uniform strict-PPT certificate for
  `oprfToCDHWord`.
* `Cslib.Crypto.Protocols.OPRF.WordCDH.oprfWordPRF`,
  `Cslib.Crypto.Protocols.OPRF.CDH.oprfWordPRF`: `F.WordCDH setup` (and
  `F.toPrimeOrderGroupFamily.CDH setup` when decodable) implies
  `OPRFWordPRF F setup includePK outLen` for both `OPRF2` (`true`) and `OPRF1` (`false`).
* `Cslib.Crypto.Protocols.OPRF.oprf2_deviating_sender_hit_le`,
  `Cslib.Crypto.Protocols.OPRF.closeTo_oprf2_deviating_sender_rom_eval`: `OPRF2` deviating-sender
  output randomness bounds.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 11.6.3 (eq. (11.21), `OPRF1`, `OPRF2`, pp. 454–456) and
  Exercise 11.3 (p. 458).
-/

public section

namespace Cslib.Crypto.Protocols.OPRF

open Cslib Cslib.Probability Cslib.Crypto Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### Oracle interface, games, and security definition -/

/-- Oracle operations available to a ROM distinguisher against Diffie–Hellman OPRF: `hashIn`
queries `H : {0,1}^* → G`, `hashOut` queries `H' : {0,1}^* × G → {0,1}^ℓ` (on words), and
`eval` queries the OPRF evaluation oracle `x ↦ H'(x, k • H(x))` (real) or `R(x)` (ideal). -/
inductive OPRFOp where
  /-- Evaluate the hash-to-group random oracle `H(x)`. -/
  | hashIn
  /-- Evaluate the output random oracle `H'(q)` (`(x, w)` framed via `encProd encBits encBits`). -/
  | hashOut
  /-- Evaluate the OPRF oracle at `x`. -/
  | eval
  deriving DecidableEq

instance : FinEnum OPRFOp :=
  FinEnum.ofList [.hashIn, .hashOut, .eval] (by intro x; cases x <;> simp)

/-- Word encoding of ROM OPRF distinguisher inputs `(n, d, pk)`. -/
abbrev encOPRFPRFInput (F : PrimeOrderGroupFamily) :
    (ℕ × F.Desc × List Bool) ↪ List Bool :=
  encProd encUnary (encProd F.encDesc encBits)

/-- Fair-coin group-element word sampler `F.encode d ((e : ZMod (F.order d)) • F.generator d)` with
`e ← F.sampleExp n d`. -/
@[expose] noncomputable def oprfSampleGroupWord (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc) :
    ProbComp (List Bool) :=
  (fun e => F.smul (d, e, F.encode d (F.generator d))) <$> F.sampleExp n d

/-- `oprfSampleGroupWord` is uniform strict PPT. -/
@[program_certificate]
theorem isPPTOn_oprfSampleGroupWord {F : PrimeOrderGroupFamily} {γ : Type}
    {encIn : γ ↪ List Bool} {n : γ → ℕ} {d : γ → F.Desc}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hd : ComputableInPolyTime d encIn F.encDesc) :
    IsPPTOn encIn encBits (fun a => oprfSampleGroupWord F (n a) (d a)) := by
  refine (F.isPPTOn_sampleExp hn hd).map_with ?_
  have hd' := hd.comp (ComputableInPolyTime.fst encIn encNat)
  have he := ComputableInPolyTime.snd encIn encNat
  exact F.computableInPolyTime_smul.comp
    (hd'.prod (he.prod (F.computableInPolyTime_encode_generator hd')))

/-- Real ROM OPRF oracle handler using lazy association-list memoization: `.hashIn` queries
`H(x)` (`cH`), `.hashOut` queries `H'(q)` (`cH'`), and `.eval` returns `H'(encProd (x, k • H(x)))`
updating both `cH` and `cH'`. -/
@[expose] noncomputable def oprfPRFRealHandler (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    (outLen k : ℕ) (req : OPRFOp × List Bool) :
    StateT (List (List Bool × List Bool) × List (List Bool × List Bool)) ProbComp (List Bool) :=
  fun (cH, cH') =>
    match req.1 with
    | .hashIn => do
      let (hWord, cH₁) ← memoize (fun _ => oprfSampleGroupWord F n d) req.2 cH
      return (hWord, (cH₁, cH'))
    | .hashOut => do
      let (y, cH₁') ← memoize (fun _ => BitString.sampleList outLen) req.2 cH'
      return (y, (cH, cH₁'))
    | .eval => do
      let (hWord, cH₁) ← memoize (fun _ => oprfSampleGroupWord F n d) req.2 cH
      let wWord := F.smul (d, k, hWord)
      let qWord := encProd encBits encBits (req.2, wWord)
      let (y, cH₁') ← memoize (fun _ => BitString.sampleList outLen) qWord cH'
      return (y, (cH₁, cH₁'))

/-- Ideal ROM OPRF oracle handler using three independent lazy random oracles (`cH`, `cH'`,
`cEval`). An `.eval` query evaluates a fresh independent random function `R(x)` (`cEval`). -/
@[expose] noncomputable def oprfPRFIdealHandler (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    (outLen : ℕ) (req : OPRFOp × List Bool) :
    StateT (List (List Bool × List Bool) × List (List Bool × List Bool) ×
        List (List Bool × List Bool)) ProbComp (List Bool) :=
  fun (cH, cH', cEval) =>
    match req.1 with
    | .hashIn => do
      let (hWord, cH₁) ← memoize (fun _ => oprfSampleGroupWord F n d) req.2 cH
      return (hWord, (cH₁, cH', cEval))
    | .hashOut => do
      let (y, cH₁') ← memoize (fun _ => BitString.sampleList outLen) req.2 cH'
      return (y, (cH, cH₁', cEval))
    | .eval => do
      let (y, cEval₁) ← memoize (fun _ => BitString.sampleList outLen) req.2 cEval
      return (y, (cH, cH', cEval₁))

/-- Real ROM OPRF game ([BonehShoup2023], eq. (11.21), pp. 454–456): draws `d ← setup n` and
key `k ← F.sampleExp n d`, passes `pk = F.encode d (k • g)` (`OPRF2`, `includePK = true`) or `[]`
(`OPRF1`, `includePK = false`), and runs `adversary` against `oprfPRFRealHandler`. -/
@[expose] noncomputable def oprfPRFWordRealGame (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) (includePK : Bool) (outLen : ℕ → ℕ)
    (adversary : ℕ × F.Desc × List Bool → WordOracleComp OPRFOp Bool) (n : ℕ) : Game :=
  Game.withSetup (setup n) fun d => do
    let k ← F.sampleExp n d
    let pk := if includePK then F.smul (d, k, F.encode d (F.generator d)) else []
    Prod.fst <$> ((adversary (n, d, pk)).runState fun q =>
      oprfPRFRealHandler F n d (outLen n) k q).run ([], [])

/-- Ideal ROM OPRF game: draws `d ← setup n` and `k ← F.sampleExp n d`, passes `pk` as in the
real game, and runs `adversary` against the independent random function `.eval` of
`oprfPRFIdealHandler`. -/
@[expose] noncomputable def oprfPRFWordIdealGame (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) (includePK : Bool) (outLen : ℕ → ℕ)
    (adversary : ℕ × F.Desc × List Bool → WordOracleComp OPRFOp Bool) (n : ℕ) : Game :=
  Game.withSetup (setup n) fun d => do
    let k ← F.sampleExp n d
    let pk := if includePK then F.smul (d, k, F.encode d (F.generator d)) else []
    Prod.fst <$> ((adversary (n, d, pk)).runState fun q =>
      oprfPRFIdealHandler F n d (outLen n) q).run ([], [], [])

/-- Word-level ROM pseudorandomness of the Diffie–Hellman OPRF ([BonehShoup2023], §11.6.3,
eq. (11.21)): every uniform strict oracle-PPT adversary has negligible advantage distinguishing the
real `F'(k, x) = H'(x, k • H(x))` game (`oprfPRFWordRealGame`) from the ideal random-function
game (`oprfPRFWordIdealGame`). Setting `includePK = true` models `OPRF2` (with public key
`u = k • g`) and `includePK = false` models `OPRF1` (without public key). -/
@[expose] def OPRFWordPRF (F : PrimeOrderGroupFamily) (setup : ℕ → PMF F.Desc)
    (includePK : Bool) (outLen : ℕ → ℕ) : Prop :=
  ∀ adversary : ℕ × F.Desc × List Bool → WordOracleComp OPRFOp Bool,
    IsOraclePPTOn (encOPRFPRFInput F) encBool adversary →
      Negligible fun n =>
        Game.advantage (oprfPRFWordRealGame F setup includePK outLen adversary n)
          (oprfPRFWordIdealGame F setup includePK outLen adversary n)

/-! ### Certified strict-PPT CDH reduction (`oprfToCDHWord`) -/

/-- CDH reduction's simulated oracle handler for `OPRFOp`: answers `.hashIn` by sampling
`r ← sampleUnitExp F n d` (memoized as `(x, r)` in `cH`) and returning `r • vWord`, `.hashOut`
via `cH'`, and `.eval` by populating `cH` identically and returning a fresh random value from
`cEval`. -/
@[expose] noncomputable def oprfCDHHandler (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    (outLen : ℕ) (vWord : List Bool) (req : OPRFOp × List Bool) :
    StateT (List (List Bool × ℕ) × List (List Bool × List Bool) × List (List Bool × List Bool))
      ProbComp (List Bool) :=
  fun (cH, cH', cEval) =>
    match req.1 with
    | .hashIn =>
      (fun (r, cH₁) => (F.smul (d, r, vWord), (cH₁, cH', cEval))) <$>
        memoize (fun _ => sampleUnitExp F n d) req.2 cH
    | .hashOut =>
      (fun (y, cH₁') => (y, (cH, cH₁', cEval))) <$>
        memoize (fun _ => BitString.sampleList outLen) req.2 cH'
    | .eval => do
      let (_, cH₁) ← memoize (fun _ => sampleUnitExp F n d) req.2 cH
      (fun (y, cEval₁) => (y, (cH₁, cH', cEval₁))) <$>
        memoize (fun _ => BitString.sampleList outLen) req.2 cEval

private abbrev OPRFCDHState :=
  List (List Bool × ℕ) × List (List Bool × List Bool) × List (List Bool × List Bool)

private abbrev encOPRFCDHState : OPRFCDHState ↪ List Bool :=
  encProd (encMemoCache encBits encNat)
    (encProd (encMemoCache encBits encBits) (encMemoCache encBits encBits))

private abbrev encCDHReq : ((OPRFOp × List Bool) × OPRFCDHState) ↪ List Bool :=
  encProd (encProd (encFinEnum OPRFOp) encBits) encOPRFCDHState

private abbrev encCDHCall (F : PrimeOrderGroupFamily) :
    ((ℕ × F.Desc × List Bool × List Bool) × (OPRFOp × List Bool) × OPRFCDHState) ↪ List Bool :=
  encProd F.encWordCDHInput encCDHReq

/-- Explicit word-level CDH reduction ([BonehShoup2023], Exercise 11.3, p. 458): on CDH challenge
`(d, uWord, vWord)`, returns `F.encode d 0` immediately if `vWord = F.encode d 0`; otherwise runs
`adversary (n, d, pk)` against `oprfCDHHandler`, picks a uniformly sampled entry index `idx` from
`cH'`, decodes `q = encProd encBits encBits (x, w)` via `(undelimit q, dropDelimited q)`, looks up
the blinding factor `r` for `x` in `cH`, and outputs `F.smul (d, invExpNat F d r, w)`. -/
@[expose] noncomputable def oprfToCDHWord (F : PrimeOrderGroupFamily) (includePK : Bool)
    (outLen : ℕ → ℕ)
    (adversary : ℕ × F.Desc × List Bool → WordOracleComp OPRFOp Bool)
    (n : ℕ) (inst : F.Desc × List Bool × List Bool) : ProbComp (List Bool) :=
  let (d, uWord, vWord) := inst
  if vWord == F.encode d 0 then
    return F.encode d 0
  else do
    let pk := if includePK then uWord else []
    let (_, (cH, cH', _)) ←
      ((adversary (n, d, pk)).runState fun req =>
        oprfCDHHandler F n d (outLen n) vWord req).run ([], [], [])
    let idx ← ProbComp.sampleModIndex n cH'.length
    let qWord := (cH'.getD idx ([], [])).1
    let xWord := undelimit qWord
    let wWord := dropDelimited qWord
    match cH.lookup xWord with
    | some r => return F.smul (d, invExpNat F d r, wWord)
    | none => return F.encode d 0

private def extractOPRFCDH (F : PrimeOrderGroupFamily) (d : F.Desc)
    (st : OPRFCDHState) (idx : ℕ) : List Bool :=
  let qWord := (st.2.1.getD idx ([], [])).1
  (st.1.find? (fun entry => undelimit qWord == entry.1)).elim (F.encode d 0) fun entry =>
    F.smul (d, invExpNat F d entry.2, dropDelimited qWord)

private theorem extractOPRFCDH_eq (F : PrimeOrderGroupFamily) (d : F.Desc)
    (st : OPRFCDHState) (idx : ℕ) :
    extractOPRFCDH F d st idx =
      match st.1.lookup (undelimit (st.2.1.getD idx ([], [])).1) with
      | some r => F.smul (d, invExpNat F d r, dropDelimited (st.2.1.getD idx ([], [])).1)
      | none => F.encode d 0 := by
  simp only [extractOPRFCDH, List.lookup_eq_map_find?]
  cases st.1.find? (fun entry => undelimit (st.2.1.getD idx ([], [])).1 == entry.1) <;> rfl

private theorem cpt_cdhCall_n (F : PrimeOrderGroupFamily) :
    ComputableInPolyTime (fun p => p.1.1) (encCDHCall F) encUnary :=
  (ComputableInPolyTime.fst encUnary (encProd F.encDesc (encProd encBits encBits))).comp
    (.fst F.encWordCDHInput encCDHReq)

private theorem cpt_cdhCall_d (F : PrimeOrderGroupFamily) :
    ComputableInPolyTime (fun p => p.1.2.1) (encCDHCall F) F.encDesc :=
  (ComputableInPolyTime.fst F.encDesc (encProd encBits encBits)).comp
    ((ComputableInPolyTime.snd encUnary (encProd F.encDesc (encProd encBits encBits))).comp
      (.fst F.encWordCDHInput encCDHReq))

private theorem cpt_cdhCall_v (F : PrimeOrderGroupFamily) :
    ComputableInPolyTime (fun p => p.1.2.2.2) (encCDHCall F) encBits :=
  (ComputableInPolyTime.snd encBits encBits).comp
    ((ComputableInPolyTime.snd F.encDesc (encProd encBits encBits)).comp
      ((ComputableInPolyTime.snd encUnary (encProd F.encDesc (encProd encBits encBits))).comp
        (.fst F.encWordCDHInput encCDHReq)))

private theorem cpt_cdhCall_req (F : PrimeOrderGroupFamily) :
    ComputableInPolyTime (fun p => p.2.1.2) (encCDHCall F) encBits :=
  (ComputableInPolyTime.snd (encFinEnum OPRFOp) encBits).comp
    ((ComputableInPolyTime.fst (encProd (encFinEnum OPRFOp) encBits) encOPRFCDHState).comp
      (.snd F.encWordCDHInput encCDHReq))

private theorem cpt_cdhCall_st (F : PrimeOrderGroupFamily) :
    ComputableInPolyTime (fun p => p.2.2) (encCDHCall F) encOPRFCDHState :=
  (ComputableInPolyTime.snd (encProd (encFinEnum OPRFOp) encBits) encOPRFCDHState).comp
    (.snd F.encWordCDHInput encCDHReq)

private theorem cpt_cdhCall_cH (F : PrimeOrderGroupFamily) :
    ComputableInPolyTime (fun p => p.2.2.1) (encCDHCall F) (encMemoCache encBits encNat) :=
  (ComputableInPolyTime.fst (encMemoCache encBits encNat) _).comp (cpt_cdhCall_st F)

private theorem cpt_cdhCall_cH' (F : PrimeOrderGroupFamily) :
    ComputableInPolyTime (fun p => p.2.2.2.1) (encCDHCall F) (encMemoCache encBits encBits) :=
  (ComputableInPolyTime.fst (encMemoCache encBits encBits) (encMemoCache encBits encBits)).comp
    ((ComputableInPolyTime.snd (encMemoCache encBits encNat) _).comp (cpt_cdhCall_st F))

private theorem cpt_cdhCall_cE (F : PrimeOrderGroupFamily) :
    ComputableInPolyTime (fun p => p.2.2.2.2) (encCDHCall F) (encMemoCache encBits encBits) :=
  (ComputableInPolyTime.snd (encMemoCache encBits encBits) (encMemoCache encBits encBits)).comp
    ((ComputableInPolyTime.snd (encMemoCache encBits encNat) _).comp (cpt_cdhCall_st F))

private theorem isPPTOn_oprfCDHMemoH {F : PrimeOrderGroupFamily} :
    IsPPTOn (encCDHCall F) (encProd encNat (encMemoCache encBits encNat)) fun p =>
      memoize (fun _ => sampleUnitExp F p.1.1 p.1.2.1) p.2.1.2 p.2.2.1 :=
  @IsPPTOn.memoize _ _ _ _ _ (encCDHCall F) encBits encNat
    (fun p _ => sampleUnitExp F p.1.1 p.1.2.1) (fun p => p.2.1.2) (fun p => p.2.2.1)
    (isPPTOn_sampleUnitExp (cpt_cdhCall_n F) (cpt_cdhCall_d F))
    (cpt_cdhCall_req F) (cpt_cdhCall_cH F)

private theorem isPPTOn_oprfCDHHashIn {F : PrimeOrderGroupFamily} :
    IsPPTOn (encCDHCall F) (encProd encBits encOPRFCDHState) fun p =>
      (fun rc : ℕ × List (List Bool × ℕ) =>
        (F.smul (p.1.2.1, rc.1, p.1.2.2.2), (rc.2, p.2.2.2.1, p.2.2.2.2))) <$>
      memoize (fun _ => sampleUnitExp F p.1.1 p.1.2.1) p.2.1.2 p.2.2.1 := by
  have hp := ComputableInPolyTime.fst (encCDHCall F) (encProd encNat (encMemoCache encBits encNat))
  have hres := ComputableInPolyTime.snd (encCDHCall F)
    (encProd encNat (encMemoCache encBits encNat))
  have hsmul := F.computableInPolyTime_smul.comp
    (((cpt_cdhCall_d F).comp hp).prod
      (((ComputableInPolyTime.fst encNat (encMemoCache encBits encNat)).comp hres).prod
        ((cpt_cdhCall_v F).comp hp)))
  have hcH₁ := (ComputableInPolyTime.snd encNat (encMemoCache encBits encNat)).comp hres
  exact (isPPTOn_oprfCDHMemoH (F := F)).map_with
    (hsmul.prod (hcH₁.prod (((cpt_cdhCall_cH' F).comp hp).prod ((cpt_cdhCall_cE F).comp hp))))

private theorem isPPTOn_oprfCDHHashOut {F : PrimeOrderGroupFamily}
    {outLen : ℕ → ℕ} (hout : ComputableInPolyTime outLen encUnary encUnary) :
    IsPPTOn (encCDHCall F) (encProd encBits encOPRFCDHState) fun p =>
      (fun yc : List Bool × List (List Bool × List Bool) =>
        (yc.1, (p.2.2.1, yc.2, p.2.2.2.2))) <$>
      memoize (fun _ => BitString.sampleList (outLen p.1.1)) p.2.1.2 p.2.2.2.1 := by
  have hlenOut : ComputableInPolyTime (fun p => outLen p.1.1) (encCDHCall F) encUnary :=
    hout.comp (cpt_cdhCall_n F)
  have hm : IsPPTOn (encCDHCall F) (encProd encBits (encMemoCache encBits encBits)) fun p =>
      memoize (fun _ => BitString.sampleList (outLen p.1.1)) p.2.1.2 p.2.2.2.1 :=
    IsPPTOn.memoize (compute := fun p _ => BitString.sampleList (outLen p.1.1))
      (ComputableInPolyTime.sampleList hlenOut) (cpt_cdhCall_req F) (cpt_cdhCall_cH' F)
  have hp := ComputableInPolyTime.fst (encCDHCall F)
    (encProd encBits (encMemoCache encBits encBits))
  have hres := ComputableInPolyTime.snd (encCDHCall F)
    (encProd encBits (encMemoCache encBits encBits))
  exact hm.map_with
    (((ComputableInPolyTime.fst encBits (encMemoCache encBits encBits)).comp hres).prod
      (((cpt_cdhCall_cH F).comp hp).prod
        (((ComputableInPolyTime.snd encBits (encMemoCache encBits encBits)).comp hres).prod
          ((cpt_cdhCall_cE F).comp hp))))

private theorem isPPTOn_oprfCDHEval {F : PrimeOrderGroupFamily}
    {outLen : ℕ → ℕ} (hout : ComputableInPolyTime outLen encUnary encUnary) :
    IsPPTOn (encCDHCall F) (encProd encBits encOPRFCDHState) fun p =>
      (memoize (fun _ => sampleUnitExp F p.1.1 p.1.2.1) p.2.1.2 p.2.2.1).bind fun rcH =>
        (fun yc : List Bool × List (List Bool × List Bool) =>
          (yc.1, (rcH.2, p.2.2.2.1, yc.2))) <$>
          memoize (fun _ => BitString.sampleList (outLen p.1.1)) p.2.1.2 p.2.2.2.2 := by
  have hfst₁ := ComputableInPolyTime.fst (encCDHCall F)
    (encProd encNat (encMemoCache encBits encNat))
  have hsnd₁ := ComputableInPolyTime.snd (encCDHCall F)
    (encProd encNat (encMemoCache encBits encNat))
  have hlenOut₂ : ComputableInPolyTime (fun q : ((ℕ × F.Desc × List Bool × List Bool) ×
      (OPRFOp × List Bool) × OPRFCDHState) × (ℕ × List (List Bool × ℕ)) => outLen q.1.1.1)
      (encProd (encCDHCall F) (encProd encNat (encMemoCache encBits encNat))) encUnary :=
    hout.comp ((cpt_cdhCall_n F).comp hfst₁)
  have hmEval : IsPPTOn (encProd (encCDHCall F) (encProd encNat (encMemoCache encBits encNat)))
      (encProd encBits (encMemoCache encBits encBits)) fun q =>
      memoize (fun _ => BitString.sampleList (outLen q.1.1.1)) q.1.2.1.2 q.1.2.2.2.2 :=
    IsPPTOn.memoize (compute := fun q _ => BitString.sampleList (outLen q.1.1.1))
      (ComputableInPolyTime.sampleList hlenOut₂)
      ((cpt_cdhCall_req F).comp hfst₁) ((cpt_cdhCall_cE F).comp hfst₁)
  have hq := ComputableInPolyTime.fst
    (encProd (encCDHCall F) (encProd encNat (encMemoCache encBits encNat)))
    (encProd encBits (encMemoCache encBits encBits))
  have hres := ComputableInPolyTime.snd
    (encProd (encCDHCall F) (encProd encNat (encMemoCache encBits encNat)))
    (encProd encBits (encMemoCache encBits encBits))
  have hcH₁ := (ComputableInPolyTime.snd encNat (encMemoCache encBits encNat)).comp (hsnd₁.comp hq)
  exact (isPPTOn_oprfCDHMemoH (F := F)).bind_with (hmEval.map_with
    (((ComputableInPolyTime.fst encBits (encMemoCache encBits encBits)).comp hres).prod
      (hcH₁.prod ((((cpt_cdhCall_cH' F).comp hfst₁).comp hq).prod
        ((ComputableInPolyTime.snd encBits (encMemoCache encBits encBits)).comp hres)))))

private theorem isPPTOn_oprfCDHHandlerStep {F : PrimeOrderGroupFamily}
    {outLen : ℕ → ℕ} (hout : ComputableInPolyTime outLen encUnary encUnary) :
    IsPPTOn (encCDHCall F) (encProd encBits encOPRFCDHState) fun p =>
      oprfCDHHandler F p.1.1 p.1.2.1 (outLen p.1.1) p.1.2.2.2 p.2.1 p.2.2 := by
  have hp2 : ComputableInPolyTime Prod.snd (encCDHCall F) encCDHReq :=
    .snd F.encWordCDHInput encCDHReq
  have hop : ComputableInPolyTime (fun p => p.2.1.1) (encCDHCall F) (encFinEnum OPRFOp) :=
    (ComputableInPolyTime.fst (encFinEnum OPRFOp) encBits).comp
      ((ComputableInPolyTime.fst (encProd (encFinEnum OPRFOp) encBits) encOPRFCDHState).comp hp2)
  refine (IsPPTOn.cond (hop.beq (.const .hashIn)) isPPTOn_oprfCDHHashIn
    (IsPPTOn.cond (hop.beq (.const .hashOut)) (isPPTOn_oprfCDHHashOut hout)
      (isPPTOn_oprfCDHEval hout))).congr fun p => ?_
  cases h : p.2.1.1 <;> simp [oprfCDHHandler, h]

private theorem oprfCDHHandler_hashIn_bound {F : PrimeOrderGroupFamily} (bU bS maxVal : ℕ)
    {d : F.Desc} {vWord : List Bool} {n : ℕ} {req : List Bool} {cH : List (List Bool × ℕ)}
    (h1 : ∀ e ∈ cH, (encNat e.2).length ≤ bU)
    (hb : bU ≤ maxVal ∧ bS ≤ maxVal)
    (hU : ∀ r ∈ (ProbComp.eval (sampleUnitExp F n d)).support, (encNat r).length ≤ bU)
    (hS : ∀ r, (encNat r).length ≤ bU → (F.smul (d, r, vWord)).length ≤ bS)
    {r : ℕ} {cH₁ : List (List Bool × ℕ)}
    (hmr : (r, cH₁) ∈ (ProbComp.eval (memoize (fun _ => sampleUnitExp F n d) req cH)).support) :
    (∀ e ∈ cH₁, (encNat e.2).length ≤ bU) ∧
      (F.smul (d, r, vWord)).length ≤ 4 * req.length + 2 * maxVal + 3 ∧
      (encMemoCache encBits encNat cH₁).length ≤
        (encMemoCache encBits encNat cH).length + (4 * req.length + 2 * bU + 3) := by
  rw [ProbComp.eval_memoize] at hmr
  obtain ⟨hr, hcH₁, hgrow⟩ := memoize_call_size_le encBits encNat
    (fun _ => ProbComp.eval (sampleUnitExp F n d)) req cH bU h1 hU (r, cH₁) hmr
  have hsm : (F.smul (d, r, vWord)).length ≤ bS := hS r hr
  rw [encBits_apply] at hgrow
  refine ⟨hcH₁, hsm.trans (by omega), hgrow.trans (by omega)⟩

private theorem oprfCDHHandler_bits_bound {outLen maxVal : ℕ} {req : List Bool}
    {c : List (List Bool × List Bool)}
    (h2 : ∀ e ∈ c, e.2.length ≤ maxVal)
    (hB : ∀ y ∈ (ProbComp.eval (BitString.sampleList outLen)).support, y.length ≤ maxVal)
    {y : List Bool} {c₁ : List (List Bool × List Bool)}
    (hm : (y, c₁) ∈
      (ProbComp.eval (memoize (fun _ => BitString.sampleList outLen) req c)).support) :
    (∀ e ∈ c₁, e.2.length ≤ maxVal) ∧ y.length ≤ 4 * req.length + 2 * maxVal + 3 ∧
      (encMemoCache encBits encBits c₁).length ≤
        (encMemoCache encBits encBits c).length + (4 * req.length + 2 * maxVal + 3) := by
  rw [ProbComp.eval_memoize] at hm
  obtain ⟨hy, hc₁, hgrow⟩ := memoize_call_size_le encBits encBits
    (fun _ => ProbComp.eval (BitString.sampleList outLen)) req c maxVal
    (fun e he => by simpa only [encBits_apply] using h2 e he)
    (fun y hy => by simpa only [encBits_apply] using hB y hy) (y, c₁) hm
  simp only [encBits_apply] at hy hgrow
  exact ⟨fun e he => by simpa only [encBits_apply] using hc₁ e he, hy.trans (by omega),
    hgrow.trans (by omega)⟩

private theorem length_encOPRFCDHState_add {st st' : OPRFCDHState} {Δ₁ Δ₂ Δ₃ : ℕ}
    (h1 : (encMemoCache encBits encNat st'.1).length ≤
      (encMemoCache encBits encNat st.1).length + Δ₁)
    (h2 : (encMemoCache encBits encBits st'.2.1).length ≤
      (encMemoCache encBits encBits st.2.1).length + Δ₂)
    (h3 : (encMemoCache encBits encBits st'.2.2).length ≤
      (encMemoCache encBits encBits st.2.2).length + Δ₃) :
    (encOPRFCDHState st').length ≤ (encOPRFCDHState st).length + (2 * Δ₁ + 2 * Δ₂ + Δ₃) := by
  enc_len [encOPRFCDHState]

private theorem isPPTOn_oprfCDH_smul_pure (F : PrimeOrderGroupFamily) :
    IsPPTOn (encProd F.encWordCDHInput encNat) encBits (fun p =>
      pure (F.smul (p.1.2.1, p.2, p.1.2.2.2))) :=
  ComputableInPolyTime.isPPTOn (F.computableInPolyTime_smul.comp
    (((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp
      (ComputableInPolyTime.fst _ _))).prod ((ComputableInPolyTime.snd _ _).prod
        ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp
          ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)))))))

private theorem oprfCDHHandler_size_bounds {F : PrimeOrderGroupFamily}
    {outLen : ℕ → ℕ} (hout : ComputableInPolyTime outLen encUnary encUnary) :
    ∃ (bU maxVal : ℕ × F.Desc × List Bool × List Bool → ℕ),
      ComputableInPolyTime maxVal F.encWordCDHInput encUnary ∧
      (∀ (a : ℕ × F.Desc × List Bool × List Bool) (req : OPRFOp × List Bool) (st : OPRFCDHState),
        ((∀ e ∈ st.1, (encNat e.2).length ≤ bU a) ∧
          (∀ e ∈ st.2.1, e.2.length ≤ maxVal a) ∧
          (∀ e ∈ st.2.2, e.2.length ≤ maxVal a)) →
        ∀ res ∈ (ProbComp.eval (oprfCDHHandler F a.1 a.2.1 (outLen a.1) a.2.2.2 req st)).support,
          ((∀ e ∈ res.2.1, (encNat e.2).length ≤ bU a) ∧
            (∀ e ∈ res.2.2.1, e.2.length ≤ maxVal a) ∧
            (∀ e ∈ res.2.2.2, e.2.length ≤ maxVal a)) ∧
          res.1.length ≤ 16 * req.2.length + 6 * maxVal a + 16 ∧
          (encOPRFCDHState res.2).length ≤ (encOPRFCDHState st).length +
            (16 * req.2.length + 6 * maxVal a + 16)) := by
  have hunit : IsPPTOn F.encWordCDHInput encNat (fun a => sampleUnitExp F a.1 a.2.1) :=
    isPPTOn_sampleUnitExp (ComputableInPolyTime.fst _ _)
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _))
  obtain ⟨cU, dU, hlenU⟩ := hunit.length_le
  obtain ⟨cS, dS, hlenS⟩ := (isPPTOn_oprfCDH_smul_pure F).length_le
  let bU (a : ℕ × F.Desc × List Bool × List Bool) : ℕ :=
    cU * ((F.encWordCDHInput a).length + 1) ^ dU
  let bS (a : ℕ × F.Desc × List Bool × List Bool) : ℕ :=
    cS * (2 * (F.encWordCDHInput a).length + bU a + 2) ^ dS
  let maxVal (a : ℕ × F.Desc × List Bool × List Bool) : ℕ := bU a + bS a + outLen a.1
  refine ⟨bU, maxVal, ?_, ?_⟩
  · have hbU : ComputableInPolyTime bU F.encWordCDHInput encUnary := by dsimp only [bU]; fun_prop
    have hbS : ComputableInPolyTime bS F.encWordCDHInput encUnary := by dsimp only [bS]; fun_prop
    have ho : ComputableInPolyTime (fun a : ℕ × F.Desc × List Bool × List Bool => outLen a.1)
        F.encWordCDHInput encUnary := hout.comp (ComputableInPolyTime.fst _ _)
    dsimp only [maxVal]; fun_prop
  · intro a req st ⟨h1, h2, h3⟩ ⟨reply, st'⟩ hmem
    have hS : ∀ r, (encNat r).length ≤ bU a → (F.smul (a.2.1, r, a.2.2.2)).length ≤ bS a := by
      intro r hr
      have hlenp : (encProd F.encWordCDHInput encNat (a, r)).length ≤
          2 * (F.encWordCDHInput a).length + bU a + 1 := by enc_len
      exact (hlenS (a, r) _ (by simp [ProbComp.eval_pure])).trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
    have hB : ∀ y ∈ (ProbComp.eval (BitString.sampleList (outLen a.1))).support,
        y.length ≤ maxVal a := fun y hy => by
      rw [BitString.eval_sampleList] at hy
      have := BitString.length_of_mem_support_uniformList hy
      dsimp only [maxVal]; omega
    have hbd : bU a ≤ maxVal a ∧ bS a ≤ maxVal a := by dsimp only [maxVal]; constructor <;> omega
    rcases hop : req.1 with _ | _ | _ <;>
      simp only [oprfCDHHandler, hop, ProbComp.eval_map, PMF.mem_support_map_iff,
        ProbComp.eval_bind, PMF.mem_support_bind_iff] at hmem
    · obtain ⟨⟨r, cH₁⟩, hmr, ⟨rfl, rfl⟩⟩ := hmem
      obtain ⟨hcH₁, hrlen, hgrow⟩ := oprfCDHHandler_hashIn_bound (bU a) (bS a) (maxVal a) h1
        hbd (hlenU a) hS hmr
      refine ⟨⟨hcH₁, h2, h3⟩, hrlen.trans (by omega), ?_⟩
      exact (length_encOPRFCDHState_add (st' := (cH₁, st.2.1, st.2.2)) (Δ₂ := 0) (Δ₃ := 0)
        hgrow (by simp) (by simp)).trans (by omega)
    · obtain ⟨⟨y, cH₁'⟩, hmy, ⟨rfl, rfl⟩⟩ := hmem
      obtain ⟨hcH₁', hylen, hgrow⟩ := oprfCDHHandler_bits_bound h2 hB hmy
      refine ⟨⟨h1, hcH₁', h3⟩, hylen.trans (by omega), ?_⟩
      exact (length_encOPRFCDHState_add (st' := (st.1, cH₁', st.2.2)) (Δ₁ := 0) (Δ₃ := 0)
        (by simp) hgrow (by simp)).trans (by omega)
    · obtain ⟨⟨r, cH₁⟩, hmr, ⟨y, cEval₁⟩, hmy, ⟨rfl, rfl⟩⟩ := hmem
      obtain ⟨hcH₁, _, hgrowH⟩ := oprfCDHHandler_hashIn_bound (bU a) (bS a) (maxVal a) h1
        hbd (hlenU a) hS hmr
      obtain ⟨hcEval₁, hylen, hgrowE⟩ := oprfCDHHandler_bits_bound h3 hB hmy
      refine ⟨⟨hcH₁, h2, hcEval₁⟩, hylen.trans (by omega), ?_⟩
      exact (length_encOPRFCDHState_add (st' := (cH₁, st.2.1, cEval₁)) (Δ₂ := 0)
        hgrowH (by simp) hgrowE).trans (by omega)

private theorem computableInPolyTime_extractOPRFCDH (F : PrimeOrderGroupFamily) :
    ComputableInPolyTime
      (fun q : ((ℕ × F.Desc × List Bool × List Bool) × (Bool × OPRFCDHState)) × ℕ =>
        extractOPRFCDH F q.1.1.2.1 q.1.2.2 q.2)
      (encProd (encProd F.encWordCDHInput (encProd encBool encOPRFCDHState)) encUnary)
      encBits := by
  let E := encProd (encProd F.encWordCDHInput (encProd encBool encOPRFCDHState)) encUnary
  have hq1 : ComputableInPolyTime Prod.fst E
      (encProd F.encWordCDHInput (encProd encBool encOPRFCDHState)) := .fst _ _
  have hidx' : ComputableInPolyTime Prod.snd E encUnary := .snd _ _
  have ha := (ComputableInPolyTime.fst F.encWordCDHInput _).comp hq1
  have hd : ComputableInPolyTime (fun q : _ => q.1.1.2.1) E F.encDesc :=
    (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp ha)
  have hst : ComputableInPolyTime (fun q : _ => q.1.2.2) E encOPRFCDHState :=
    (ComputableInPolyTime.snd encBool encOPRFCDHState).comp
      ((ComputableInPolyTime.snd F.encWordCDHInput _).comp hq1)
  have hcH : ComputableInPolyTime (fun q : _ => q.1.2.2.1) E (encMemoCache encBits encNat) :=
    (ComputableInPolyTime.fst _ _).comp hst
  have hcH' : ComputableInPolyTime (fun q : _ => q.1.2.2.2.1) E
      (encMemoCache encBits encBits) :=
    (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp hst)
  have hqWord : ComputableInPolyTime (fun q : _ => (q.1.2.2.2.1.getD q.2 ([], [])).1) E
      encBits :=
    (ComputableInPolyTime.fst encBits encBits).comp
      (ComputableInPolyTime.listGetDWithInput hcH' hidx' (([], []) : List Bool × List Bool))
  have hxWord := ComputableInPolyTime.undelimit.comp hqWord
  have hwWord := ComputableInPolyTime.dropDelimited.comp hqWord
  have hfind : ComputableInPolyTime
      (fun q : _ => q.1.2.2.1.find?
        (fun entry => undelimit (q.1.2.2.2.1.getD q.2 ([], [])).1 == entry.1))
      E (encSilentOption (encProd encBits encNat)) :=
    ComputableInPolyTime.findWithInput hcH (by fun_prop)
  have hnone := F.computableInPolyTime_encode_zero hd
  have hsome : ComputableInPolyTime
      (fun p : (((ℕ × F.Desc × List Bool × List Bool) × (Bool × OPRFCDHState)) × ℕ) ×
          (List Bool × ℕ) =>
        F.smul (p.1.1.1.2.1, invExpNat F p.1.1.1.2.1 p.2.2,
          dropDelimited (p.1.1.2.2.2.1.getD p.1.2 ([], [])).1))
      (encProd E (encProd encBits encNat)) encBits := by
    have hp1 := ComputableInPolyTime.fst E (encProd encBits encNat)
    have hp2 := ComputableInPolyTime.snd E (encProd encBits encNat)
    have hd' := hd.comp hp1
    have hr' := (ComputableInPolyTime.snd encBits encNat).comp hp2
    have hinv := computableInPolyTime_invExpNat hd' hr'
    exact F.computableInPolyTime_smul.comp (hd'.prod (hinv.prod (hwWord.comp hp1)))
  exact ComputableInPolyTime.optionElimWithInput
    (body := fun q entry => F.smul
      (q.1.1.2.1, invExpNat F q.1.1.2.1 entry.2,
        dropDelimited (q.1.2.2.2.1.getD q.2 ([], [])).1))
    hfind hnone hsome

private theorem computableInPolyTime_oprfToCDHWord_prepare
    (F : PrimeOrderGroupFamily) (includePK : Bool) :
    ComputableInPolyTime
      (fun a : ℕ × F.Desc × List Bool × List Bool =>
        (a.1, a.2.1, if includePK then a.2.2.1 else []))
      F.encWordCDHInput (encOPRFPRFInput F) := by
  have hn : ComputableInPolyTime (fun a : ℕ × F.Desc × List Bool × List Bool => a.1)
      F.encWordCDHInput encUnary := .fst _ _
  have hd : ComputableInPolyTime (fun a : ℕ × F.Desc × List Bool × List Bool => a.2.1)
      F.encWordCDHInput F.encDesc := (ComputableInPolyTime.fst _ _).comp (.snd _ _)
  have hu : ComputableInPolyTime (fun a : ℕ × F.Desc × List Bool × List Bool => a.2.2.1)
      F.encWordCDHInput encBits :=
    (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp (.snd _ _))
  have hpk : ComputableInPolyTime
      (fun a : ℕ × F.Desc × List Bool × List Bool => if includePK then a.2.2.1 else [])
      F.encWordCDHInput encBits := by cases includePK <;> simp [hu, ComputableInPolyTime.const]
  exact hn.prod (hd.prod hpk)

/-- `oprfToCDHWord` is uniform strict PPT whenever `outLen` is computable in polynomial time
(in unary) and `adversary` is uniform strict oracle-PPT. -/
@[program_certificate]
theorem isPPTOn_oprfToCDHWord {F : PrimeOrderGroupFamily} {includePK : Bool}
    {outLen : ℕ → ℕ} (hout : ComputableInPolyTime outLen encUnary encUnary)
    {adversary : ℕ × F.Desc × List Bool → WordOracleComp OPRFOp Bool}
    (hA : IsOraclePPTOn (encOPRFPRFInput F) encBool adversary) :
    IsPPTOn F.encWordCDHInput encBits
      (fun x => oprfToCDHWord F includePK outLen adversary x.1 x.2) := by
  obtain ⟨bU, maxVal, hmaxVal, hbounds⟩ := oprfCDHHandler_size_bounds (F := F) hout
  let prepare (a : ℕ × F.Desc × List Bool × List Bool) : ℕ × F.Desc × List Bool :=
    (a.1, a.2.1, if includePK then a.2.2.1 else [])
  let inv (a : ℕ × F.Desc × List Bool × List Bool) (st : OPRFCDHState) : Prop :=
    (∀ e ∈ st.1, (encNat e.2).length ≤ bU a) ∧
    (∀ e ∈ st.2.1, e.2.length ≤ maxVal a) ∧
    (∀ e ∈ st.2.2, e.2.length ≤ maxVal a)
  have hrun : IsPPTOn F.encWordCDHInput (encProd encBool encOPRFCDHState) fun a =>
      ((adversary (prepare a)).runState fun req =>
        oprfCDHHandler F a.1 a.2.1 (outLen a.1) a.2.2.2 req).run ([], [], []) :=
    hA.isPPTOn_runState (operationEncoding := encFinEnum OPRFOp)
      (resources := fun a (q : List Bool) => 16 * q.length + 6 * maxVal a + 16)
      (computableInPolyTime_oprfToCDHWord_prepare F includePK)
      (isPPTOn_oprfCDHHandlerStep hout) (.const ([], [], []))
      inv (by simp [inv]) (by fun_prop) (fun a req st hinv res => hbounds a req st hinv res)
  have hidx : IsPPTOn (encProd F.encWordCDHInput (encProd encBool encOPRFCDHState)) encUnary
      fun p : (ℕ × F.Desc × List Bool × List Bool) × (Bool × OPRFCDHState) =>
        ProbComp.sampleModIndex p.1.1 p.2.2.2.1.length := by
    have hp1 := ComputableInPolyTime.fst F.encWordCDHInput (encProd encBool encOPRFCDHState)
    have hp2 := ComputableInPolyTime.snd F.encWordCDHInput (encProd encBool encOPRFCDHState)
    have hcH' : ComputableInPolyTime (fun p : (ℕ × F.Desc × List Bool × List Bool) ×
          (Bool × OPRFCDHState) => p.2.2.2.1)
        (encProd F.encWordCDHInput (encProd encBool encOPRFCDHState))
        (encMemoCache encBits encBits) :=
      (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp
        ((ComputableInPolyTime.snd _ _).comp hp2))
    exact isPPTOn_sampleModIndex ((ComputableInPolyTime.fst _ _).comp hp1)
      (ComputableInPolyTime.length_list' hcH')
  have hbody : IsPPTOn F.encWordCDHInput encBits fun a =>
      (((adversary (prepare a)).runState fun req =>
        oprfCDHHandler F a.1 a.2.1 (outLen a.1) a.2.2.2 req).run ([], [], [])).bind fun r =>
        (fun idx => extractOPRFCDH F a.2.1 r.2 idx) <$>
          ProbComp.sampleModIndex a.1 r.2.2.1.length :=
    hrun.bind_with (hidx.map_with (computableInPolyTime_extractOPRFCDH F))
  have hd : ComputableInPolyTime (fun a : ℕ × F.Desc × List Bool × List Bool => a.2.1)
      F.encWordCDHInput F.encDesc := (ComputableInPolyTime.fst _ _).comp (.snd _ _)
  have hcond : ComputableInPolyTime
      (fun a : ℕ × F.Desc × List Bool × List Bool => a.2.2.2 == F.encode a.2.1 0)
      F.encWordCDHInput encBool :=
    ((ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.snd _ _).comp (.snd _ _))).beq (F.computableInPolyTime_encode_zero hd)
  refine (IsPPTOn.cond hcond
    (ComputableInPolyTime.isPPTOn (F.computableInPolyTime_encode_zero hd)) hbody).congr fun a => ?_
  by_cases hzero : a.2.2.2 == F.encode a.2.1 0
  · simp only [oprfToCDHWord, hzero, ↓reduceIte]
  · simp only [oprfToCDHWord, prepare, hzero, Bool.false_eq_true, ↓reduceIte]
    change ProbComp.eval (_ >>= _) = ProbComp.eval (_ >>= _)
    simp only [ProbComp.eval_bind, ProbComp.eval_map]
    refine congrArg (PMF.bind _) (funext fun r => ?_)
    rw [← PMF.bind_pure_comp]
    refine congrArg (PMF.bind _) (funext fun idx => ?_)
    dsimp only [Function.comp_apply]
    rw [extractOPRFCDH_eq]
    cases r.2.1.lookup (undelimit (r.2.2.1.getD idx ([], [])).1) <;>
      simp [ProbComp.eval_pure]

/-! ### Hybrid game-hopping reduction to CDH -/

private theorem closeTo_runWith_probOracle {Query State α : Type} {spec : Query → Type}
    {prog : ProbOracleComp spec α} {Q : ℕ} (hQ : prog.IsQueryBounded Q)
    (left right : (q : Query) → StateT State PMF (spec q)) (ε : ℝ≥0∞)
    (hstep : ∀ q s, CloseTo (left q s) (right q s) ε) (s : State) :
    CloseTo (ProbOracleComp.runWith left prog s)
      (ProbOracleComp.runWith right prog s) (Q * ε) := by
  rw [ProbOracleComp.runWith_eq_run_interpret, ProbOracleComp.runWith_eq_run_interpret]
  simp only [← OracleComp.runWith_eq_run_interpret]
  refine hQ.closeTo_runWith (left := OracleComp.sumHandler _ left)
    (right := OracleComp.sumHandler _ right) (ε := ε) (fun q st => ?_) s
  cases q with
  | inl m => simp [OracleComp.sumHandler, CloseTo.refl]
  | inr q => simpa [OracleComp.sumHandler] using hstep q st

private theorem closeTo_answer_of_closeTo {Query Value : Type} [DecidableEq Query]
    {μ ν : PMF Value} {ε : ℝ≥0∞} (h : CloseTo μ ν ε) (q : Query)
    (cache : RandomOracle.Cache (fun _ : Query => Value)) :
    CloseTo (RandomOracle.answer (fun _ => μ) q cache)
      (RandomOracle.answer (fun _ => ν) q cache) ε := by
  cases hc : cache q with
  | some v =>
    rw [RandomOracle.answer_of_some _ _ _ _ hc, RandomOracle.answer_of_some _ _ _ _ hc]
    exact (CloseTo.refl _).mono bot_le
  | none =>
    rw [RandomOracle.answer_of_none _ _ _ hc, RandomOracle.answer_of_none _ _ _ hc]
    exact h.map _

private theorem closeTo_uniform_zmod_units (q : ℕ) [Fact q.Prime] :
    CloseTo (PMF.uniformOfFintype (ZMod q))
      ((PMF.uniformOfFintype (ZMod q)ˣ).map (Units.val : (ZMod q)ˣ → ZMod q))
      ((q : ℝ≥0∞)⁻¹) := by
  rw [closeTo_iff_tsum_tsub_le]
  have hcard : Fintype.card (ZMod q)ˣ = q - 1 := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime Fact.out]
  have hle : ((q : ℝ≥0∞)⁻¹) ≤ ((q - 1 : ℕ) : ℝ≥0∞)⁻¹ :=
    ENNReal.inv_le_inv.mpr (by exact_mod_cast Nat.sub_le q 1)
  have hterm : ∀ x : ZMod q,
      (PMF.uniformOfFintype (ZMod q) x -
        ((PMF.uniformOfFintype (ZMod q)ˣ).map (Units.val : (ZMod q)ˣ → ZMod q)) x) =
        if x = 0 then (q : ℝ≥0∞)⁻¹ else 0 := by
    intro x
    by_cases hx : x = 0
    · subst hx
      have h0 : ((PMF.uniformOfFintype (ZMod q)ˣ).map Units.val) (0 : ZMod q) = 0 := by
        rw [PMF.map_apply, tsum_eq_zero_iff]
        intro u
        simp [Ne.symm u.ne_zero]
      simp [PMF.uniformOfFintype_apply, ZMod.card, h0]
    · let u : (ZMod q)ˣ := Units.mk0 x hx
      have hu : ((PMF.uniformOfFintype (ZMod q)ˣ).map Units.val) x =
          ((q - 1 : ℕ) : ℝ≥0∞)⁻¹ := by
        rw [PMF.map_apply, tsum_eq_single u (fun v hv => by
          simp [show x ≠ (v : ZMod q) from fun h => hv (Units.ext h.symm)])]
        simp [PMF.uniformOfFintype_apply, hcard, u]
      simp only [hx, ↓reduceIte, PMF.uniformOfFintype_apply, ZMod.card, hu]
      exact tsub_eq_zero_of_le hle
  simp only [hterm, tsum_ite_eq]
  rfl

private def oprfSplitPair? (q : List Bool) : Option (List Bool × List Bool) :=
  let p := (undelimit q, dropDelimited q)
  if encProd encBits encBits p = q then some p else none

private theorem oprfSplitPair?_encPair (x w : List Bool) :
    oprfSplitPair? (encProd encBits encBits (x, w)) = some (x, w) := by
  have henc : encProd encBits encBits (x, w) = delimit x ++ w := by
    simp [encProd_apply, encBits_apply]
  have h1 : undelimit (encProd encBits encBits (x, w)) = x := by
    rw [henc, undelimit_delimit_append]
  have h2 : dropDelimited (encProd encBits encBits (x, w)) = w := by
    rw [henc, dropDelimited_delimit_append]
  simp [oprfSplitPair?, henc, undelimit_delimit_append, dropDelimited_delimit_append]

private theorem eq_encPair_of_oprfSplitPair?_eq_some {q : List Bool} {p : List Bool × List Bool}
    (h : oprfSplitPair? q = some p) : q = encProd encBits encBits p := by
  unfold oprfSplitPair? at h
  dsimp only at h
  split_ifs at h with heq
  · cases h
    exact heq.symm

private abbrev BitsCache := RandomOracle.Cache (fun _ : List Bool => List Bool)
private abbrev ElemCache (F : PrimeOrderGroupFamily) (d : F.Desc) :=
  RandomOracle.Cache (fun _ : List Bool => F.Carrier d)

private noncomputable def oprfRealFuncHandler (F : PrimeOrderGroupFamily) (d : F.Desc)
    (kExp outLen : ℕ) (hDist : PMF (List Bool)) (req : OPRFOp × List Bool) :
    StateT (BitsCache × BitsCache) PMF (List Bool) :=
  fun (cH, cH') =>
    match req.1 with
    | .hashIn =>
      (fun (hWord, cH₁) => (hWord, (cH₁, cH'))) <$> RandomOracle.answer (fun _ => hDist) req.2 cH
    | .hashOut =>
      (fun (y, cH₁') => (y, (cH, cH₁'))) <$>
        RandomOracle.answer (fun _ => BitString.uniformList outLen) req.2 cH'
    | .eval =>
      (RandomOracle.answer (fun _ => hDist) req.2 cH).bind fun (hWord, cH₁) =>
        (fun (y, cH₁') => (y, (cH₁, cH₁'))) <$>
          RandomOracle.answer (fun _ => BitString.uniformList outLen)
            (encProd encBits encBits (req.2, F.smul (d, kExp, hWord))) cH'

private noncomputable def oprfRealElemHandler (F : PrimeOrderGroupFamily) (d : F.Desc)
    (k : ZMod (F.order d)) (outLen : ℕ) (hDist : PMF (F.Carrier d)) (req : OPRFOp × List Bool) :
    StateT (ElemCache F d × BitsCache) PMF (List Bool) :=
  fun (cH, cH') =>
    match req.1 with
    | .hashIn =>
      (fun (h, cH₁) => (F.encode d h, (cH₁, cH'))) <$>
        RandomOracle.answer (fun _ => hDist) req.2 cH
    | .hashOut =>
      (fun (y, cH₁') => (y, (cH, cH₁'))) <$>
        RandomOracle.answer (fun _ => BitString.uniformList outLen) req.2 cH'
    | .eval =>
      (RandomOracle.answer (fun _ => hDist) req.2 cH).bind fun (h, cH₁) =>
        (fun (y, cH₁') => (y, (cH₁, cH₁'))) <$>
          RandomOracle.answer (fun _ => BitString.uniformList outLen)
            (encProd encBits encBits (req.2, F.encode d (k • h))) cH'

private noncomputable def oprfIdealElemHandler (F : PrimeOrderGroupFamily) (d : F.Desc)
    (outLen : ℕ) (hDist : PMF (F.Carrier d)) (req : OPRFOp × List Bool) :
    StateT (ElemCache F d × BitsCache × BitsCache) PMF (List Bool) :=
  fun (cH, cH', cEval) =>
    match req.1 with
    | .hashIn =>
      (fun (h, cH₁) => (F.encode d h, (cH₁, cH', cEval))) <$>
        RandomOracle.answer (fun _ => hDist) req.2 cH
    | .hashOut =>
      (fun (y, cH₁') => (y, (cH, cH₁', cEval))) <$>
        RandomOracle.answer (fun _ => BitString.uniformList outLen) req.2 cH'
    | .eval =>
      (RandomOracle.answer (fun _ => hDist) req.2 cH).bind fun (_, cH₁) =>
        (fun (y, cEval₁) => (y, (cH₁, cH', cEval₁))) <$>
          RandomOracle.answer (fun _ => BitString.uniformList outLen) req.2 cEval

private noncomputable def oprfElemSampDist (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc) :
    PMF (F.Carrier d) :=
  (ProbComp.eval (F.sampleExp n d)).map fun e : ℕ => (e : ZMod (F.order d)) • F.generator d

private noncomputable def oprfElemUnifDist (F : PrimeOrderGroupFamily) (d : F.Desc) :
    PMF (F.Carrier d) :=
  (PMF.uniformOfFintype (ZMod (F.order d))).map fun e => e • F.generator d

private theorem map_encode_oprfElemSampDist (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc) :
    (oprfElemSampDist F n d).map (F.encode d) = ProbComp.eval (oprfSampleGroupWord F n d) := by
  dsimp only [oprfElemSampDist, oprfSampleGroupWord]
  rw [ProbComp.eval_map, PMF.map_comp]
  refine congrArg (fun f => PMF.map f (ProbComp.eval (F.sampleExp n d))) (funext fun e => ?_)
  simp [F.smul_encode]

private theorem closeTo_oprfElemUnif_samp (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc) :
    CloseTo (oprfElemUnifDist F d) (oprfElemSampDist F n d) ((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
  have hm := (F.closeTo_uniform_sampleExp n d).map
    (fun e : ZMod (F.order d) => e • F.generator d)
  dsimp only [oprfElemUnifDist, oprfElemSampDist]
  rw [PMF.map_comp] at hm
  simpa only [Function.comp_def, ENNReal.coe_div (pow_ne_zero n two_ne_zero), ENNReal.coe_one,
    ENNReal.coe_pow, ENNReal.coe_ofNat] using hm

private theorem runWith_realList_eq_realFunc (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    (outLen kExp : ℕ) (prog : WordOracleComp OPRFOp Bool) :
    ((ProbComp.eval ((prog.runState fun req =>
        oprfPRFRealHandler F n d outLen kExp req).run ([], []))).map Prod.fst) =
      (ProbOracleComp.runWith
        (oprfRealFuncHandler F d kExp outLen (ProbComp.eval (oprfSampleGroupWord F n d)))
        prog (fun _ => none, fun _ => none)).map Prod.fst := by
  rw [ProbOracleComp.eval_runState]
  have hrep : (ProbOracleComp.runWith (fun req s =>
      ProbComp.eval (oprfPRFRealHandler F n d outLen kExp req s)) prog ([], [])).map
        (fun s => (s.1, (RandomOracle.ofList s.2.1, RandomOracle.ofList s.2.2))) =
      ProbOracleComp.runWith
        (oprfRealFuncHandler F d kExp outLen (ProbComp.eval (oprfSampleGroupWord F n d)))
        prog (fun _ => none, fun _ => none) := by
    refine ProbOracleComp.runWith_map_state _ _
      (fun s : List (List Bool × List Bool) × List (List Bool × List Bool) =>
        (RandomOracle.ofList s.1, RandomOracle.ofList s.2)) (fun req s => ?_) prog ([], [])
    rcases s with ⟨cH, cH'⟩
    rcases hop : req.1 with _ | _ | _
    · simp only [oprfPRFRealHandler, oprfRealFuncHandler, hop, ProbComp.eval_bind,
        ProbComp.eval_pure, ProbComp.eval_memoize, PMF.map_bind, PMF.pure_map]
      rw [← RandomOracle.memoize_map_ofList, PMF.monad_map_eq_map, PMF.map_comp]
      rfl
    · simp only [oprfPRFRealHandler, oprfRealFuncHandler, hop, ProbComp.eval_bind,
        ProbComp.eval_pure, ProbComp.eval_memoize, BitString.eval_sampleList,
        PMF.map_bind, PMF.pure_map]
      rw [← RandomOracle.memoize_map_ofList, PMF.monad_map_eq_map, PMF.map_comp]
      rfl
    · simp only [oprfPRFRealHandler, oprfRealFuncHandler, hop, ProbComp.eval_bind,
        ProbComp.eval_pure, ProbComp.eval_memoize, BitString.eval_sampleList,
        PMF.map_bind, PMF.pure_map]
      rw [← RandomOracle.memoize_map_ofList, PMF.bind_map]
      refine congrArg (PMF.bind _) (funext fun r => ?_)
      dsimp only [Function.comp_def]
      rw [← RandomOracle.memoize_map_ofList, PMF.monad_map_eq_map, PMF.map_comp]
      rfl
  rw [← hrep, PMF.map_comp]
  rfl

private theorem answer_map_encode_eq (F : PrimeOrderGroupFamily) (d : F.Desc)
    (hDist : PMF (F.Carrier d)) (x : List Bool) (cH : ElemCache F d) :
    (RandomOracle.answer (fun _ => hDist) x cH).map
        (fun (h, cH₁) => (F.encode d h, fun y => (cH₁ y).map (F.encode d))) =
      RandomOracle.answer (fun _ => hDist.map (F.encode d)) x
        (fun y => (cH y).map (F.encode d)) := by
  cases hc : cH x with
  | none =>
    rw [RandomOracle.answer_of_none _ _ _ hc,
      RandomOracle.answer_of_none _ _ _ (by simp [hc]), PMF.map_comp, PMF.map_comp]
    refine congrArg (fun f => PMF.map f hDist) (funext fun h => Prod.ext rfl ?_)
    funext y
    by_cases hy : y = x <;> simp [Function.update, hy]
  | some h =>
    rw [RandomOracle.answer_of_some _ _ _ _ hc,
      RandomOracle.answer_of_some _ _ _ (F.encode d h) (by simp [hc]), PMF.pure_map]

private theorem runWith_realElem_eq_realFunc (F : PrimeOrderGroupFamily) (d : F.Desc)
    (kExp outLen : ℕ) (hDist : PMF (F.Carrier d)) (prog : WordOracleComp OPRFOp Bool) :
    (ProbOracleComp.runWith (oprfRealElemHandler F d kExp outLen hDist) prog
        (fun _ => none, fun _ => none)).map Prod.fst =
      (ProbOracleComp.runWith (oprfRealFuncHandler F d kExp outLen (hDist.map (F.encode d))) prog
        (fun _ => none, fun _ => none)).map Prod.fst := by
  have hrep : (ProbOracleComp.runWith (oprfRealElemHandler F d kExp outLen hDist) prog
        (fun _ => none, fun _ => none)).map
        (fun s => (s.1, (fun y => (s.2.1 y).map (F.encode d), s.2.2))) =
      ProbOracleComp.runWith (oprfRealFuncHandler F d kExp outLen (hDist.map (F.encode d))) prog
        (fun _ => none, fun _ => none) := by
    refine ProbOracleComp.runWith_map_state _ _
      (fun s : ElemCache F d × BitsCache => (fun y => (s.1 y).map (F.encode d), s.2))
      (fun req s => ?_) prog (fun _ => none, fun _ => none)
    rcases s with ⟨cH, cH'⟩
    rcases hop : req.1 with _ | _ | _
    · simp only [oprfRealElemHandler, oprfRealFuncHandler, hop, PMF.monad_map_eq_map,
        PMF.map_comp]
      rw [← answer_map_encode_eq F d hDist req.2 cH, PMF.map_comp]
      rfl
    · simp [oprfRealElemHandler, oprfRealFuncHandler, hop, PMF.monad_map_eq_map, PMF.map_comp,
        Function.comp_def]
    · simp only [oprfRealElemHandler, oprfRealFuncHandler, hop, PMF.map_bind,
        PMF.monad_map_eq_map, PMF.map_comp, Function.comp_def]
      rw [← answer_map_encode_eq F d hDist req.2 cH, PMF.bind_map]
      refine congrArg (PMF.bind _) (funext fun r => ?_)
      simp [F.smul_encode]
  rw [← hrep, PMF.map_comp]
  rfl

private noncomputable def oprfIdealFuncHandler (_F : PrimeOrderGroupFamily) (_d : _F.Desc)
    (outLen : ℕ) (hDist : PMF (List Bool)) (req : OPRFOp × List Bool) :
    StateT (BitsCache × BitsCache × BitsCache) PMF (List Bool) :=
  fun (cH, cH', cEval) =>
    match req.1 with
    | .hashIn =>
      (fun (hWord, cH₁) => (hWord, (cH₁, cH', cEval))) <$>
        RandomOracle.answer (fun _ => hDist) req.2 cH
    | .hashOut =>
      (fun (y, cH₁') => (y, (cH, cH₁', cEval))) <$>
        RandomOracle.answer (fun _ => BitString.uniformList outLen) req.2 cH'
    | .eval =>
      (fun (y, cEval₁) => (y, (cH, cH', cEval₁))) <$>
        RandomOracle.answer (fun _ => BitString.uniformList outLen) req.2 cEval

private noncomputable def oprfIdealElemLazyHandler (F : PrimeOrderGroupFamily) (d : F.Desc)
    (outLen : ℕ) (hDist : PMF (F.Carrier d)) (req : OPRFOp × List Bool) :
    StateT (ElemCache F d × BitsCache × BitsCache) PMF (List Bool) :=
  fun (cH, cH', cEval) =>
    match req.1 with
    | .hashIn =>
      (fun (h, cH₁) => (F.encode d h, (cH₁, cH', cEval))) <$>
        RandomOracle.answer (fun _ => hDist) req.2 cH
    | .hashOut =>
      (fun (y, cH₁') => (y, (cH, cH₁', cEval))) <$>
        RandomOracle.answer (fun _ => BitString.uniformList outLen) req.2 cH'
    | .eval =>
      (fun (y, cEval₁) => (y, (cH, cH', cEval₁))) <$>
        RandomOracle.answer (fun _ => BitString.uniformList outLen) req.2 cEval

private theorem oprf_answer_comm {Value : Type} (μ : PMF Value) {q x : List Bool} (hqx : q ≠ x)
    (c : RandomOracle.Cache (fun _ => Value)) {β : Type}
    (f : Value → Value → RandomOracle.Cache (fun _ => Value) → PMF β) :
    ((RandomOracle.answer (fun _ => μ) q c).bind fun p =>
      (RandomOracle.answer (fun _ => μ) x p.2).bind fun r => f p.1 r.1 r.2) =
    ((RandomOracle.answer (fun _ => μ) x c).bind fun r =>
      (RandomOracle.answer (fun _ => μ) q r.2).bind fun p => f p.1 r.1 p.2) := by
  cases hcq : c q <;> cases hcx : c x <;>
    simp only [RandomOracle.answer, hcq, hcx, Function.update_of_ne hqx.symm,
      Function.update_of_ne hqx, PMF.pure_bind, PMF.bind_map, Function.comp_def]
  rw [PMF.bind_comm]
  refine congrArg (PMF.bind _) (funext fun b => congrArg (PMF.bind _) (funext fun a => ?_))
  rw [Function.update_comm hqx.symm]

private theorem runWith_idealList_eq_idealFunc (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    (outLen : ℕ) (prog : WordOracleComp OPRFOp Bool) :
    ((ProbComp.eval ((prog.runState fun req =>
        oprfPRFIdealHandler F n d outLen req).run ([], [], []))).map Prod.fst) =
      (ProbOracleComp.runWith
        (oprfIdealFuncHandler F d outLen (ProbComp.eval (oprfSampleGroupWord F n d)))
        prog (fun _ => none, fun _ => none, fun _ => none)).map Prod.fst := by
  rw [ProbOracleComp.eval_runState]
  have hrep : (ProbOracleComp.runWith (fun req s =>
      ProbComp.eval (oprfPRFIdealHandler F n d outLen req s)) prog ([], [], [])).map
        (fun s => (s.1,
          (RandomOracle.ofList s.2.1, RandomOracle.ofList s.2.2.1, RandomOracle.ofList s.2.2.2))) =
      ProbOracleComp.runWith
        (oprfIdealFuncHandler F d outLen (ProbComp.eval (oprfSampleGroupWord F n d)))
        prog (fun _ => none, fun _ => none, fun _ => none) := by
    refine ProbOracleComp.runWith_map_state _ _
      (fun s : List (List Bool × List Bool) × List (List Bool × List Bool) ×
          List (List Bool × List Bool) =>
        (RandomOracle.ofList s.1, RandomOracle.ofList s.2.1, RandomOracle.ofList s.2.2))
      (fun req s => ?_) prog ([], [], [])
    rcases s with ⟨cH, cH', cEval⟩
    rcases hop : req.1 with _ | _ | _
    · simp only [oprfPRFIdealHandler, oprfIdealFuncHandler, hop, ProbComp.eval_bind,
        ProbComp.eval_pure, ProbComp.eval_memoize, PMF.map_bind, PMF.pure_map]
      rw [← RandomOracle.memoize_map_ofList, PMF.monad_map_eq_map, PMF.map_comp]
      rfl
    · simp only [oprfPRFIdealHandler, oprfIdealFuncHandler, hop, ProbComp.eval_bind,
        ProbComp.eval_pure, ProbComp.eval_memoize, BitString.eval_sampleList,
        PMF.map_bind, PMF.pure_map]
      rw [← RandomOracle.memoize_map_ofList, PMF.monad_map_eq_map, PMF.map_comp]
      rfl
    · simp only [oprfPRFIdealHandler, oprfIdealFuncHandler, hop, ProbComp.eval_bind,
        ProbComp.eval_pure, ProbComp.eval_memoize, BitString.eval_sampleList,
        PMF.map_bind, PMF.pure_map]
      rw [← RandomOracle.memoize_map_ofList, PMF.monad_map_eq_map, PMF.map_comp]
      rfl
  rw [← hrep, PMF.map_comp]
  rfl

private theorem runWith_idealElemLazy_eq_idealFunc (F : PrimeOrderGroupFamily) (d : F.Desc)
    (outLen : ℕ) (hDist : PMF (F.Carrier d)) (prog : WordOracleComp OPRFOp Bool) :
    (ProbOracleComp.runWith (oprfIdealElemLazyHandler F d outLen hDist) prog
        (fun _ => none, fun _ => none, fun _ => none)).map Prod.fst =
      (ProbOracleComp.runWith (oprfIdealFuncHandler F d outLen (hDist.map (F.encode d))) prog
        (fun _ => none, fun _ => none, fun _ => none)).map Prod.fst := by
  have hrep : (ProbOracleComp.runWith (oprfIdealElemLazyHandler F d outLen hDist) prog
        (fun _ => none, fun _ => none, fun _ => none)).map
        (fun s => (s.1, (fun y => (s.2.1 y).map (F.encode d), s.2.2.1, s.2.2.2))) =
      ProbOracleComp.runWith (oprfIdealFuncHandler F d outLen (hDist.map (F.encode d))) prog
        (fun _ => none, fun _ => none, fun _ => none) := by
    refine ProbOracleComp.runWith_map_state _ _
      (fun s : ElemCache F d × BitsCache × BitsCache =>
        (fun y => (s.1 y).map (F.encode d), s.2.1, s.2.2))
      (fun req s => ?_) prog (fun _ => none, fun _ => none, fun _ => none)
    rcases s with ⟨cH, cH', cEval⟩
    rcases hop : req.1 with _ | _ | _
    · simp only [oprfIdealElemLazyHandler, oprfIdealFuncHandler, hop, PMF.monad_map_eq_map,
        PMF.map_comp]
      rw [← answer_map_encode_eq F d hDist req.2 cH, PMF.map_comp]
      rfl
    · simp [oprfIdealElemLazyHandler, oprfIdealFuncHandler, hop, PMF.monad_map_eq_map,
        PMF.map_comp, Function.comp_def]
    · simp [oprfIdealElemLazyHandler, oprfIdealFuncHandler, hop, PMF.monad_map_eq_map,
        PMF.map_comp, Function.comp_def]
  rw [← hrep, PMF.map_comp]
  rfl

private theorem oprfIdealElemLazy_presample_cH (F : PrimeOrderGroupFamily) (d : F.Desc)
    (outLen : ℕ) (hDist : PMF (F.Carrier d)) (q : List Bool) {α : Type} :
    ∀ (prog : WordOracleComp OPRFOp α) (cH : ElemCache F d) (cH' cEval : BitsCache),
      ((RandomOracle.answer (fun _ => hDist) q cH).bind fun (_, cH₁) =>
        (ProbOracleComp.runWith (oprfIdealElemLazyHandler F d outLen hDist) prog
          (cH₁, cH', cEval)).map Prod.fst) =
      (ProbOracleComp.runWith (oprfIdealElemLazyHandler F d outLen hDist) prog
        (cH, cH', cEval)).map Prod.fst := by
  intro prog cH cH' cEval
  rw [ProbOracleComp.runWith]
  induction prog generalizing cH cH' cEval with
  | pure a => simp [OracleComp.runWith, PMF.bind_const]
  | liftBind r cont ih =>
    have hbind (r : ℕ ⊕ OPRFOp × List Bool)
        (k : probOracleSpec (fun _ => List Bool) r → WordOracleComp OPRFOp α) :
        PFunctor.FreeM.liftBind r k = (OracleComp.query r >>= k) := rfl
    cases r with
    | inl m =>
      rw [hbind (.inl m) cont]
      simp only [ProbOracleComp.runWith, OracleComp.runWith_bind, OracleComp.runWith_query,
        OracleComp.sumHandler, PMF.map_bind, PMF.bind_map, Function.comp_def]
      rw [PMF.bind_comm]
      exact congrArg (PMF.bind _) (funext fun c => ih c cH cH' cEval)
    | inr req =>
      rw [hbind (.inr req) cont]
      rcases req with ⟨op, x⟩
      cases op with
      | hashIn =>
        simp only [ProbOracleComp.runWith, OracleComp.runWith_bind, OracleComp.runWith_query,
          OracleComp.sumHandler, oprfIdealElemLazyHandler, PMF.monad_map_eq_map, PMF.map_bind,
          PMF.bind_map, Function.comp_def]
        by_cases hqx : q = x
        · subst hqx
          cases hc : cH q <;>
            simp [RandomOracle.answer, hc, PMF.pure_bind, PMF.bind_map, Function.comp_def]
        · refine (oprf_answer_comm hDist hqx cH fun _ b c₂ =>
            (OracleComp.runWith (OracleComp.sumHandler
              (fun n => StateT.lift (ProbComp.unifOracle n))
              (oprfIdealElemLazyHandler F d outLen hDist)) (cont (F.encode d b))
                (c₂, cH', cEval)).map Prod.fst).trans ?_
          exact congrArg (PMF.bind _) (funext fun r => ih (F.encode d r.1) r.2 cH' cEval)
      | hashOut =>
        simp only [ProbOracleComp.runWith, OracleComp.runWith_bind, OracleComp.runWith_query,
          OracleComp.sumHandler, oprfIdealElemLazyHandler, PMF.monad_map_eq_map, PMF.map_bind,
          PMF.bind_map, Function.comp_def]
        rw [PMF.bind_comm]
        exact congrArg (PMF.bind _) (funext fun ⟨y, cH₁'⟩ => ih y cH cH₁' cEval)
      | eval =>
        simp only [ProbOracleComp.runWith, OracleComp.runWith_bind, OracleComp.runWith_query,
          OracleComp.sumHandler, oprfIdealElemLazyHandler, PMF.monad_map_eq_map, PMF.map_bind,
          PMF.bind_map, Function.comp_def]
        rw [PMF.bind_comm]
        exact congrArg (PMF.bind _) (funext fun ⟨y, cEval₁⟩ => ih y cH cH' cEval₁)

private theorem runWith_idealElem_eq_idealElemLazy (F : PrimeOrderGroupFamily) (d : F.Desc)
    (outLen : ℕ) (hDist : PMF (F.Carrier d)) {α : Type} :
    ∀ (prog : WordOracleComp OPRFOp α) (cH : ElemCache F d) (cH' cEval : BitsCache),
      (ProbOracleComp.runWith (oprfIdealElemHandler F d outLen hDist) prog
          (cH, cH', cEval)).map Prod.fst =
        (ProbOracleComp.runWith (oprfIdealElemLazyHandler F d outLen hDist) prog
          (cH, cH', cEval)).map Prod.fst := by
  intro prog cH cH' cEval
  rw [ProbOracleComp.runWith, ProbOracleComp.runWith]
  induction prog generalizing cH cH' cEval with
  | pure a => simp [OracleComp.runWith]
  | liftBind r cont ih =>
    have hbind (r : ℕ ⊕ OPRFOp × List Bool)
        (k : probOracleSpec (fun _ => List Bool) r → WordOracleComp OPRFOp α) :
        PFunctor.FreeM.liftBind r k = (OracleComp.query r >>= k) := rfl
    cases r with
    | inl m =>
      rw [hbind (.inl m) cont, OracleComp.runWith_bind, OracleComp.runWith_query,
        OracleComp.runWith_bind, OracleComp.runWith_query]
      simp only [OracleComp.sumHandler, PMF.map_bind, PMF.bind_map, Function.comp_def]
      exact congrArg (PMF.bind _) (funext fun c => ih c cH cH' cEval)
    | inr req =>
      rw [hbind (.inr req) cont, OracleComp.runWith_bind, OracleComp.runWith_query,
        OracleComp.runWith_bind, OracleComp.runWith_query]
      rcases req with ⟨op, x⟩
      cases op with
      | hashIn =>
        simp only [OracleComp.sumHandler, oprfIdealElemHandler, oprfIdealElemLazyHandler,
          PMF.monad_map_eq_map, PMF.map_bind, PMF.bind_map, Function.comp_def]
        exact congrArg (PMF.bind _) (funext fun ⟨h, cH₁⟩ => ih (F.encode d h) cH₁ cH' cEval)
      | hashOut =>
        simp only [OracleComp.sumHandler, oprfIdealElemHandler, oprfIdealElemLazyHandler,
          PMF.monad_map_eq_map, PMF.map_bind, PMF.bind_map, Function.comp_def]
        exact congrArg (PMF.bind _) (funext fun ⟨y, cH₁'⟩ => ih y cH cH₁' cEval)
      | eval =>
        simp only [OracleComp.sumHandler, oprfIdealElemHandler, oprfIdealElemLazyHandler,
          PMF.monad_map_eq_map, PMF.map_bind, PMF.bind_map, PMF.bind_bind, Function.comp_def]
        rw [PMF.bind_comm]
        refine congrArg (PMF.bind _) (funext fun ⟨y, cEval₁⟩ => ?_)
        have ih_y : ((RandomOracle.answer (fun _ => hDist) x cH).bind fun (_, cH₁) =>
            (OracleComp.runWith
              (OracleComp.sumHandler (fun n => StateT.lift (ProbComp.unifOracle n))
                (oprfIdealElemHandler F d outLen hDist))
              (cont y) (cH₁, cH', cEval₁)).map Prod.fst) =
            (RandomOracle.answer (fun _ => hDist) x cH).bind fun (_, cH₁) =>
              (OracleComp.runWith
                (OracleComp.sumHandler (fun n => StateT.lift (ProbComp.unifOracle n))
                  (oprfIdealElemLazyHandler F d outLen hDist))
                (cont y) (cH₁, cH', cEval₁)).map Prod.fst :=
          congrArg (PMF.bind _) (funext fun ⟨_, cH₁⟩ => ih y cH₁ cH' cEval₁)
        exact ih_y.trans (oprfIdealElemLazy_presample_cH F d outLen hDist x (cont y) cH cH' cEval₁)

private theorem runWith_idealList_eq_idealElem (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    (outLen : ℕ) (prog : WordOracleComp OPRFOp Bool) :
    ((ProbComp.eval ((prog.runState fun req =>
        oprfPRFIdealHandler F n d outLen req).run ([], [], []))).map Prod.fst) =
      (ProbOracleComp.runWith (oprfIdealElemHandler F d outLen (oprfElemSampDist F n d)) prog
        (fun _ => none, fun _ => none, fun _ => none)).map Prod.fst := by
  rw [runWith_idealList_eq_idealFunc, ← map_encode_oprfElemSampDist,
    ← runWith_idealElemLazy_eq_idealFunc, ← runWith_idealElem_eq_idealElemLazy]

private abbrev OPRFCoupledState (F : PrimeOrderGroupFamily) (d : F.Desc) :=
  ElemCache F d × BitsCache × BitsCache × Bool

private def oprfHitAt (F : PrimeOrderGroupFamily) (d : F.Desc) (k : ZMod (F.order d))
    (cH : ElemCache F d) (qWord : List Bool) : Bool :=
  match oprfSplitPair? qWord with
  | some (x, w) =>
    match cH x with
    | some h => decide (w = F.encode d (k • h))
    | none => false
  | none => false

private def oprfCombinedH' (F : PrimeOrderGroupFamily) (d : F.Desc) (k : ZMod (F.order d))
    (cH : ElemCache F d) (cH' cEval : BitsCache) (qWord : List Bool) : Option (List Bool) :=
  match cH' qWord with
  | some y => some y
  | none =>
    match oprfSplitPair? qWord with
    | some (x, w) =>
      match cH x with
      | some h => if w = F.encode d (k • h) then cEval x else none
      | none => none
    | none => none

private def oprfCoupledInv {F : PrimeOrderGroupFamily} {d : F.Desc}
    (st : OPRFCoupledState F d) : Prop :=
  ∀ x, (st.2.2.1 x).isSome → (st.1 x).isSome

private noncomputable def oprfCoupledIdealHandler (F : PrimeOrderGroupFamily) (d : F.Desc)
    (k : ZMod (F.order d)) (outLen : ℕ) (req : OPRFOp × List Bool) :
    StateT (OPRFCoupledState F d) PMF (List Bool) :=
  fun (cH, cH', cEval, bad) =>
    match req.1 with
    | .hashIn =>
      (RandomOracle.answer (fun _ => oprfElemUnifDist F d) req.2 cH).map fun (h, cH₁) =>
        let q := encProd encBits encBits (req.2, F.encode d (k • h))
        (F.encode d h, (cH₁, cH', cEval, bad || (cH' q).isSome))
    | .hashOut =>
      let bad₁ := bad || oprfHitAt F d k cH req.2
      (RandomOracle.answer (fun _ => BitString.uniformList outLen) req.2 cH').map
        fun (y, cH₁') => (y, (cH, cH₁', cEval, bad₁))
    | .eval =>
      (RandomOracle.answer (fun _ => oprfElemUnifDist F d) req.2 cH).bind fun (h, cH₁) =>
        let q := encProd encBits encBits (req.2, F.encode d (k • h))
        let bad₁ := bad || (cH' q).isSome
        (RandomOracle.answer (fun _ => BitString.uniformList outLen) req.2 cEval).map
          fun (y, cEval₁) => (y, (cH₁, cH', cEval₁, bad₁))

private noncomputable def oprfCoupledRealHandler (F : PrimeOrderGroupFamily) (d : F.Desc)
    (k : ZMod (F.order d)) (outLen : ℕ) (req : OPRFOp × List Bool) :
    StateT (OPRFCoupledState F d) PMF (List Bool) :=
  fun (cH, cH', cEval, bad) =>
    match req.1 with
    | .hashIn =>
      (RandomOracle.answer (fun _ => oprfElemUnifDist F d) req.2 cH).map fun (h, cH₁) =>
        let q := encProd encBits encBits (req.2, F.encode d (k • h))
        (F.encode d h, (cH₁, cH', cEval, bad || (cH' q).isSome))
    | .hashOut =>
      let bad₁ := bad || oprfHitAt F d k cH req.2
      match oprfCombinedH' F d k cH cH' cEval req.2 with
      | some y => PMF.pure (y, (cH, Function.update cH' req.2 (some y), cEval, bad₁))
      | none =>
        (BitString.uniformList outLen).map fun y =>
          (y, (cH, Function.update cH' req.2 (some y), cEval, bad₁))
    | .eval =>
      (RandomOracle.answer (fun _ => oprfElemUnifDist F d) req.2 cH).bind fun (h, cH₁) =>
        let q := encProd encBits encBits (req.2, F.encode d (k • h))
        let bad₁ := bad || (cH' q).isSome
        match cH' q with
        | some y => PMF.pure (y, (cH₁, cH', Function.update cEval req.2 (some y), bad₁))
        | none =>
          (RandomOracle.answer (fun _ => BitString.uniformList outLen) req.2 cEval).map
            fun (y, cEval₁) => (y, (cH₁, cH', cEval₁, bad₁))

private theorem oprfCombinedH'_eq_of_hashIn {F : PrimeOrderGroupFamily} {d : F.Desc}
    {k : ZMod (F.order d)} {cH cH₁ : ElemCache F d} {cH' cEval : BitsCache} {x : List Bool}
    {h : F.Carrier d} (hx : oprfCoupledInv (cH, cH', cEval, false))
    (hcH₁ : (h, cH₁) ∈ (RandomOracle.answer (fun _ => oprfElemUnifDist F d) x cH).support) :
    ∀ qWord, oprfCombinedH' F d k cH₁ cH' cEval qWord =
      oprfCombinedH' F d k cH cH' cEval qWord := by
  intro qWord
  cases hc : cH x with
  | some h₀ =>
    rw [RandomOracle.answer_of_some _ _ _ _ hc, PMF.mem_support_pure_iff, Prod.mk.injEq] at hcH₁
    rw [hcH₁.2]
  | none =>
    rw [RandomOracle.answer_of_none _ _ _ hc, PMF.mem_support_map_iff] at hcH₁
    obtain ⟨h₀, _, hh₀⟩ := hcH₁
    injection hh₀ with _ hupd
    have hce : cEval x = none := by
      by_contra hne
      have : (cEval x).isSome = true := Option.isSome_iff_ne_none.mpr hne
      have := hx x this
      simp [hc] at this
    simp only [oprfCombinedH', ← hupd]
    cases cH' qWord with
    | some _ => rfl
    | none =>
      cases oprfSplitPair? qWord with
      | none => rfl
      | some p =>
        rcases p with ⟨x', w'⟩
        by_cases hpx : x' = x
        · subst hpx
          simp [Function.update, hc, hce, ite_self]
        · simp [Function.update, hpx]

private theorem oprfCombinedH'_update_hashOut {F : PrimeOrderGroupFamily} {d : F.Desc}
    {k : ZMod (F.order d)} (cH : ElemCache F d) (cH' cEval : BitsCache) (qWord y : List Bool) :
    oprfCombinedH' F d k cH (Function.update cH' qWord (some y)) cEval =
      Function.update (oprfCombinedH' F d k cH cH' cEval) qWord (some y) := by
  funext q
  by_cases hq : q = qWord
  · subst hq
    simp [oprfCombinedH', Function.update]
  · simp [oprfCombinedH', Function.update, hq]

private theorem oprfCombinedH'_eval_none {F : PrimeOrderGroupFamily} {d : F.Desc}
    {k : ZMod (F.order d)} {cH cH₁ : ElemCache F d} {cH' cEval : BitsCache} {x y : List Bool}
    {h : F.Carrier d} (hnone : cH' (encProd encBits encBits (x, F.encode d (k • h))) = none)
    (hcH_step : (cH x = none ∧ cH₁ = Function.update cH x (some h)) ∨
      (cH x = some h ∧ cH₁ = cH)) :
    oprfCombinedH' F d k cH₁ cH' (Function.update cEval x (some y)) =
      Function.update (oprfCombinedH' F d k cH cH' cEval)
        (encProd encBits encBits (x, F.encode d (k • h))) (some y) := by
  funext qWord
  let target := encProd encBits encBits (x, F.encode d (k • h))
  have hcH₁_x : cH₁ x = some h := by
    rcases hcH_step with ⟨_, rfl⟩ | ⟨h1, rfl⟩
    · simp [Function.update]
    · simp [h1]
  by_cases hq : qWord = target
  · subst hq
    rw [Function.update_self]
    simp only [oprfCombinedH']
    rw [hnone, oprfSplitPair?_encPair]
    dsimp only
    rw [hcH₁_x]
    simp [Function.update]
  · rw [Function.update_of_ne hq]
    simp only [oprfCombinedH']
    cases cH' qWord with
    | some _ => rfl
    | none =>
      cases hsp : oprfSplitPair? qWord with
      | none => rfl
      | some p =>
        rcases p with ⟨x', w'⟩
        by_cases hxx : x' = x
        · subst hxx
          have hne : w' ≠ F.encode d (k • h) := fun hw =>
            hq (by rw [eq_encPair_of_oprfSplitPair?_eq_some hsp, hw])
          rcases hcH_step with ⟨hc, rfl⟩ | ⟨hc, rfl⟩ <;>
            simp [Function.update, hc, hne]
        · rcases hcH_step with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp [Function.update, hxx]

private theorem oprfCombinedH'_eval_some {F : PrimeOrderGroupFamily} {d : F.Desc}
    {k : ZMod (F.order d)} {cH cH₁ : ElemCache F d} {cH' cEval : BitsCache} {x y : List Bool}
    {h : F.Carrier d} (hsome : cH' (encProd encBits encBits (x, F.encode d (k • h))) = some y)
    (hcH_step : (cH x = none ∧ cH₁ = Function.update cH x (some h)) ∨
      (cH x = some h ∧ cH₁ = cH)) :
    oprfCombinedH' F d k cH₁ cH' (Function.update cEval x (some y)) =
      oprfCombinedH' F d k cH cH' cEval := by
  funext qWord
  simp only [oprfCombinedH']
  cases hc' : cH' qWord with
  | some _ => rfl
  | none =>
    cases hsp : oprfSplitPair? qWord with
    | none => rfl
    | some p =>
      rcases p with ⟨x', w'⟩
      by_cases hxx : x' = x
      · subst hxx
        have hne : w' ≠ F.encode d (k • h) := fun hw => by
          have := eq_encPair_of_oprfSplitPair?_eq_some hsp
          rw [this, hw, hsome] at hc'
          cases hc'
        rcases hcH_step with ⟨hc, rfl⟩ | ⟨hc, rfl⟩ <;> simp [Function.update, hc, hne]
      · rcases hcH_step with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp [Function.update, hxx]

private theorem answer_step_cases {α β : Type} [DecidableEq α] (μ : PMF β) (x : α)
    (c : α → Option β) {y : β} {c₁ : α → Option β}
    (hm : (y, c₁) ∈ (RandomOracle.answer (fun _ => μ) x c).support) :
    (c x = none ∧ c₁ = Function.update c x (some y)) ∨ (c x = some y ∧ c₁ = c) := by
  cases hc : c x with
  | none =>
    rw [RandomOracle.answer_of_none _ _ _ hc, PMF.mem_support_map_iff] at hm
    obtain ⟨v, _, hv⟩ := hm
    injection hv with hv1 hv2
    exact Or.inl ⟨rfl, by rw [← hv2, hv1]⟩
  | some v =>
    rw [RandomOracle.answer_of_some _ _ _ _ hc, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
    exact Or.inr ⟨hm.1 ▸ rfl, hm.2⟩

private theorem oprfCoupledRealHandler_inv (F : PrimeOrderGroupFamily) (d : F.Desc)
    (k : ZMod (F.order d)) (outLen : ℕ) (req : OPRFOp × List Bool)
    (st : OPRFCoupledState F d) (hst : oprfCoupledInv st)
    (res : List Bool × OPRFCoupledState F d)
    (hmem : res ∈ (oprfCoupledRealHandler F d k outLen req st).support) :
    oprfCoupledInv res.2 := by
  rcases req with ⟨op, req⟩
  rcases st with ⟨cH, cH', cEval, bad⟩
  rcases res with ⟨ans, ⟨cH₁, cH₁', cEval₁, bad₁⟩⟩
  rcases op with _ | _ | _
  · simp only [oprfCoupledRealHandler, PMF.mem_support_map_iff] at hmem
    obtain ⟨⟨h, cH₀⟩, hh, heq⟩ := hmem
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨_, rfl, rfl, rfl, _⟩
    intro x hx
    rcases answer_step_cases _ _ _ hh with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · by_cases hxq : x = req
      · simp [Function.update, hxq]
      · simp [Function.update, hxq, hst x hx]
    · exact hst x hx
  · simp only [oprfCoupledRealHandler] at hmem
    cases hc : oprfCombinedH' F d k cH cH' cEval req with
    | some y =>
      simp only [hc, PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
      rcases hmem.2 with ⟨rfl, _, rfl, _⟩; exact hst
    | none =>
      simp only [hc, PMF.mem_support_map_iff] at hmem
      obtain ⟨y, _, heq⟩ := hmem
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨_, rfl, _, rfl, _⟩; exact hst
  · simp only [oprfCoupledRealHandler, PMF.mem_support_bind_iff] at hmem
    obtain ⟨⟨h, cH₀⟩, hh, hmem2⟩ := hmem
    have hmem_cH : ∀ x, (cH x).isSome → (cH₀ x).isSome := fun x hx => by
      rcases answer_step_cases _ _ _ hh with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · by_cases hxq : x = req
        · simp [Function.update, hxq]
        · simp [Function.update, hxq, hx]
      · exact hx
    have hcH₀_req : (cH₀ req).isSome = true := by
      rcases answer_step_cases _ _ _ hh with ⟨_, rfl⟩ | ⟨h1, rfl⟩
      · simp [Function.update]
      · simp [h1]
    cases hc' : cH' (encProd encBits encBits (req, F.encode d (k • h))) with
    | some y =>
      simp only [hc', PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem2
      rcases hmem2.2 with ⟨rfl, _, rfl, _⟩
      intro x hx
      by_cases hxq : x = req
      · subst hxq; exact hcH₀_req
      · exact hmem_cH x (hst x (by simpa [Function.update, hxq] using hx))
    | none =>
      simp only [hc', PMF.mem_support_map_iff] at hmem2
      obtain ⟨⟨y, cEval₀⟩, hy, heq⟩ := hmem2
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨_, rfl, _, rfl, _⟩
      intro x hx
      rcases answer_step_cases _ _ _ hy with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · by_cases hxq : x = req
        · subst hxq; exact hcH₀_req
        · exact hmem_cH x (hst x (by simpa [Function.update, hxq] using hx))
      · exact hmem_cH x (hst x hx)

private theorem oprfCoupledRealHandler_step_eval (F : PrimeOrderGroupFamily) (d : F.Desc)
    (k : ZMod (F.order d)) (outLen : ℕ) (req : List Bool)
    (cH : ElemCache F d) (cH' cEval : BitsCache) (hst : ∀ x, (cEval x).isSome → (cH x).isSome) :
    ((RandomOracle.answer (fun _ => oprfElemUnifDist F d) req cH).bind fun p =>
      let q := encProd encBits encBits (req, F.encode d (k • p.1))
      match cH' q with
      | some y =>
        PMF.pure (y, (p.2, oprfCombinedH' F d k p.2 cH' (Function.update cEval req (some y))))
      | none =>
        (RandomOracle.answer (fun _ => BitString.uniformList outLen) req cEval).map
          fun q_1 => (q_1.1, (p.2, oprfCombinedH' F d k p.2 cH' q_1.2))) =
      (RandomOracle.answer (fun _ => oprfElemUnifDist F d) req cH).bind fun p =>
        (RandomOracle.answer (fun _ => BitString.uniformList outLen)
          (encProd encBits encBits (req, F.encode d (k • p.1)))
          (oprfCombinedH' F d k cH cH' cEval)).map fun q_1 => (q_1.1, (p.2, q_1.2)) := by
  refine PMF.bind_congr_on_support _ _ _ fun ⟨h, cH₁⟩ hh => ?_
  dsimp only
  have hcH_step := answer_step_cases _ _ _ hh
  cases hc' : cH' (encProd encBits encBits (req, F.encode d (k • h))) with
  | some y =>
    have hcomb : oprfCombinedH' F d k cH cH' cEval
        (encProd encBits encBits (req, F.encode d (k • h))) = some y := by
      simp only [oprfCombinedH']
      rw [hc']
    rw [RandomOracle.answer_of_some _ _ _ _ hcomb, PMF.pure_map]
    exact congrArg PMF.pure (Prod.ext rfl (Prod.ext rfl (oprfCombinedH'_eval_some hc' hcH_step)))
  | none =>
    have hcH_req : oprfCombinedH' F d k cH cH' cEval
          (encProd encBits encBits (req, F.encode d (k • h))) = cEval req ∨
        (cH req = none ∧ oprfCombinedH' F d k cH cH' cEval
          (encProd encBits encBits (req, F.encode d (k • h))) = none) := by
      rcases hcH_step with ⟨hc0, _⟩ | ⟨hc0, _⟩
      · refine Or.inr ⟨hc0, ?_⟩
        simp only [oprfCombinedH']
        rw [hc', oprfSplitPair?_encPair]
        dsimp only
        rw [hc0]
      · refine Or.inl ?_
        simp only [oprfCombinedH']
        rw [hc', oprfSplitPair?_encPair]
        dsimp only
        rw [hc0]
        simp only [↓reduceIte]
    cases hev : cEval req with
    | some y =>
      have hc0 : cH req = some h := by
        rcases hcH_step with ⟨hc0, _⟩ | ⟨hc0, _⟩
        · have := hst req (by simp [hev]); simp [hc0] at this
        · exact hc0
      have hcomb : oprfCombinedH' F d k cH cH' cEval
          (encProd encBits encBits (req, F.encode d (k • h))) = some y := by
        simp only [oprfCombinedH']
        rw [hc', oprfSplitPair?_encPair]
        dsimp only
        rw [hc0]
        simp only [↓reduceIte, hev]
      rw [RandomOracle.answer_of_some _ _ _ _ hev,
        RandomOracle.answer_of_some _ _ _ _ hcomb, PMF.pure_map, PMF.pure_map]
      rcases hcH_step with ⟨hc0', _⟩ | ⟨_, rfl⟩
      · exact False.elim (by simp [hc0'] at hc0)
      · dsimp only
    | none =>
      have hc1 : oprfCombinedH' F d k cH cH' cEval
          (encProd encBits encBits (req, F.encode d (k • h))) = none := by
        rcases hcH_req with h1 | ⟨_, h1⟩
        · exact h1.trans hev
        · exact h1
      rw [RandomOracle.answer_of_none _ _ _ hev, RandomOracle.answer_of_none _ _ _ hc1,
        PMF.map_comp, PMF.map_comp]
      refine congrArg (fun f => PMF.map f (BitString.uniformList outLen)) (funext fun y => ?_)
      exact Prod.ext rfl (Prod.ext rfl (oprfCombinedH'_eval_none hc' hcH_step))

private theorem runWith_coupledReal_eq_realElem (F : PrimeOrderGroupFamily) (d : F.Desc)
    (k : ZMod (F.order d)) (outLen : ℕ) (prog : WordOracleComp OPRFOp Bool) :
    (ProbOracleComp.runWith (oprfCoupledRealHandler F d k outLen) prog
        (fun _ => none, fun _ => none, fun _ => none, false)).map Prod.fst =
      (ProbOracleComp.runWith (oprfRealElemHandler F d k outLen (oprfElemUnifDist F d)) prog
        (fun _ => none, fun _ => none)).map Prod.fst := by
  let repr (st : OPRFCoupledState F d) : ElemCache F d × BitsCache :=
    (st.1, oprfCombinedH' F d k st.1 st.2.1 st.2.2.1)
  have hstep : ∀ req (st : OPRFCoupledState F d), oprfCoupledInv st →
      (oprfCoupledRealHandler F d k outLen req st).map
        (fun (a, s') => (a, repr s')) =
      oprfRealElemHandler F d k outLen (oprfElemUnifDist F d) req (repr st) := by
    intro ⟨op, req⟩ ⟨cH, cH', cEval, bad⟩ hst
    rcases op with _ | _ | _
    · simp only [oprfCoupledRealHandler, oprfRealElemHandler, repr, PMF.monad_map_eq_map,
        PMF.map_comp]
      refine Cslib.Probability.PMF.map_congr_on_support _ _ _ fun ⟨h, cH₁⟩ hh => ?_
      exact Prod.ext rfl (Prod.ext rfl (funext fun q =>
        oprfCombinedH'_eq_of_hashIn hst hh q))
    · simp only [oprfCoupledRealHandler, oprfRealElemHandler, repr, PMF.monad_map_eq_map]
      cases hc : oprfCombinedH' F d k cH cH' cEval req with
      | some y =>
        rw [RandomOracle.answer_of_some _ _ _ _ hc, PMF.pure_map, PMF.pure_map]
        dsimp only
        have hupd : Function.update (oprfCombinedH' F d k cH cH' cEval) req (some y) =
            oprfCombinedH' F d k cH cH' cEval := by
          funext z; by_cases hz : z = req <;> simp [Function.update, hz, hc]
        rw [oprfCombinedH'_update_hashOut, hupd]
      | none =>
        rw [RandomOracle.answer_of_none _ _ _ hc, PMF.map_comp, PMF.map_comp]
        refine congrArg (fun f => PMF.map f (BitString.uniformList outLen)) (funext fun y => ?_)
        simp only [Function.comp_apply]
        rw [oprfCombinedH'_update_hashOut]
    · simp only [oprfCoupledRealHandler, oprfRealElemHandler, repr, PMF.monad_map_eq_map,
        PMF.map_bind]
      have hL : (RandomOracle.answer (fun _ => oprfElemUnifDist F d) req cH).bind (fun a =>
          PMF.map (fun x => (x.1, x.2.1, oprfCombinedH' F d k x.2.1 x.2.2.1 x.2.2.2.1))
            (match cH' (encProd encBits encBits (req, F.encode d (k • a.1))) with
            | some y => PMF.pure (y, a.2, cH', Function.update cEval req (some y),
                bad || (cH' (encProd encBits encBits (req, F.encode d (k • a.1)))).isSome)
            | none => PMF.map (fun x => (x.1, a.2, cH', x.2,
                bad || (cH' (encProd encBits encBits (req, F.encode d (k • a.1)))).isSome))
              (RandomOracle.answer (fun _ => BitString.uniformList outLen) req cEval))) =
          (RandomOracle.answer (fun _ => oprfElemUnifDist F d) req cH).bind fun p =>
            let q := encProd encBits encBits (req, F.encode d (k • p.1))
            match cH' q with
            | some y => PMF.pure (y, (p.2, oprfCombinedH' F d k p.2 cH'
                (Function.update cEval req (some y))))
            | none => (RandomOracle.answer (fun _ => BitString.uniformList outLen) req cEval).map
                fun q_1 => (q_1.1, (p.2, oprfCombinedH' F d k p.2 cH' q_1.2)) := by
        refine congrArg (PMF.bind _) (funext fun ⟨h, cH₁⟩ => ?_)
        dsimp only
        cases cH' (encProd encBits encBits (req, F.encode d (k • h))) <;>
          simp [PMF.pure_map, PMF.map_comp, Function.comp_def]
      convert hL.trans (oprfCoupledRealHandler_step_eval F d k outLen req cH cH' cEval hst)
      cases cH' (encProd encBits encBits (req, F.encode d (k • _))) <;> rfl
  have hmain := ProbOracleComp.runWith_map_state_of_invariant _ _ repr oprfCoupledInv
    (fun q s hs a s' hmem => oprfCoupledRealHandler_inv F d k outLen q s hs (a, s') hmem)
    hstep prog (fun _ => none, fun _ => none, fun _ => none, false) (fun x hx => by simp at hx)
  have hrepr0 : repr (fun _ => none, fun _ => none, fun _ => none, false) =
      (fun _ => none, fun _ => none) :=
    Prod.ext rfl (funext fun x => by
      simp only [repr, oprfCombinedH']
      cases oprfSplitPair? x <;> rfl)
  rw [← hrepr0, ← hmain, PMF.map_comp]
  rfl

private theorem oprfCoupledIdealHandler_inv (F : PrimeOrderGroupFamily) (d : F.Desc)
    (k : ZMod (F.order d)) (outLen : ℕ) (req : OPRFOp × List Bool)
    (st : OPRFCoupledState F d) (hst : oprfCoupledInv st)
    (res : List Bool × OPRFCoupledState F d)
    (hmem : res ∈ (oprfCoupledIdealHandler F d k outLen req st).support) :
    oprfCoupledInv res.2 := by
  rcases req with ⟨op, req⟩
  rcases st with ⟨cH, cH', cEval, bad⟩
  rcases res with ⟨ans, ⟨cH₁, cH₁', cEval₁, bad₁⟩⟩
  rcases op with _ | _ | _
  · simp only [oprfCoupledIdealHandler, PMF.mem_support_map_iff] at hmem
    obtain ⟨⟨h, cH₀⟩, hh, heq⟩ := hmem
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨_, rfl, _, rfl, _⟩
    intro x hx
    rcases answer_step_cases _ _ _ hh with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · by_cases hxq : x = req
      · simp [Function.update, hxq]
      · simp [Function.update, hxq, hst x hx]
    · exact hst x hx
  · simp only [oprfCoupledIdealHandler, PMF.mem_support_map_iff] at hmem
    obtain ⟨⟨y, cH₀'⟩, _, heq⟩ := hmem
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨_, rfl, _, rfl, _⟩
    exact hst
  · simp only [oprfCoupledIdealHandler, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hmem
    obtain ⟨⟨h, cH₀⟩, hh, ⟨y, cEval₀⟩, hy, heq⟩ := hmem
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨_, rfl, _, rfl, _⟩
    have hcH₀_req : (cH₀ req).isSome = true := by
      rcases answer_step_cases _ _ _ hh with ⟨_, rfl⟩ | ⟨h1, rfl⟩
      · simp [Function.update]
      · simp [h1]
    have hmem_cH : ∀ x, (cH x).isSome → (cH₀ x).isSome := fun x hx => by
      rcases answer_step_cases _ _ _ hh with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · by_cases hxq : x = req
        · simp [Function.update, hxq]
        · simp [Function.update, hxq, hx]
      · exact hx
    intro x hx
    rcases answer_step_cases _ _ _ hy with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · by_cases hxq : x = req
      · subst hxq; exact hcH₀_req
      · exact hmem_cH x (hst x (by simpa [Function.update, hxq] using hx))
    · exact hmem_cH x (hst x hx)

private theorem oprfCoupledIdealHandler_agree_hashOut (F : PrimeOrderGroupFamily) (d : F.Desc)
    (k : ZMod (F.order d)) (outLen : ℕ) (req : List Bool)
    (cH : ElemCache F d) (cH' cEval : BitsCache)
    (a : List Bool) (s' : OPRFCoupledState F d) (hb' : s'.2.2.2 = false) :
    oprfCoupledIdealHandler F d k outLen (.hashOut, req) (cH, cH', cEval, false) (a, s') =
      oprfCoupledRealHandler F d k outLen (.hashOut, req) (cH, cH', cEval, false) (a, s') := by
  by_cases hhit : oprfHitAt F d k cH req = true
  · have hz1 : (oprfCoupledIdealHandler F d k outLen (.hashOut, req)
        (cH, cH', cEval, false)) (a, s') = 0 :=
      (PMF.apply_eq_zero_iff _ _).mpr fun hmem => by
        simp only [oprfCoupledIdealHandler, hhit, Bool.or_true, PMF.mem_support_map_iff] at hmem
        obtain ⟨_, _, heq⟩ := hmem
        rcases s' with ⟨s1, s2, s3, s4⟩
        simp only [Prod.mk.injEq] at heq
        rcases heq with ⟨_, _, _, _, h4⟩
        rw [← h4] at hb'
        exact Bool.false_ne_true hb'.symm
    have hz2 : (oprfCoupledRealHandler F d k outLen (.hashOut, req)
        (cH, cH', cEval, false)) (a, s') = 0 :=
      (PMF.apply_eq_zero_iff _ _).mpr fun hmem => by
        simp only [oprfCoupledRealHandler, hhit, Bool.or_true] at hmem
        rcases s' with ⟨s1, s2, s3, s4⟩
        cases hc : oprfCombinedH' F d k cH cH' cEval req with
        | some y =>
          simp only [hc, PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
          rcases hmem with ⟨_, _, _, _, h4⟩
          dsimp only at hb'
          exact Bool.false_ne_true (hb'.symm.trans h4)
        | none =>
          simp only [hc, PMF.mem_support_map_iff] at hmem
          obtain ⟨_, _, heq⟩ := hmem
          simp only [Prod.mk.injEq] at heq
          simp [← heq.2.2.2.2] at hb'
    rw [hz1, hz2]
  · have hhf : oprfHitAt F d k cH req = false := Bool.eq_false_iff.mpr hhit
    have hcomb : oprfCombinedH' F d k cH cH' cEval req = cH' req := by
      simp only [oprfCombinedH']
      cases hc : cH' req with
      | some y => rfl
      | none =>
        simp only [oprfHitAt] at hhf
        cases hsp : oprfSplitPair? req with
        | none => rfl
        | some p =>
          simp only [hsp] at hhf
          cases hcH : cH p.1 with
          | none => simp [hcH]
          | some h =>
            simp only [hcH, decide_eq_false_iff_not] at hhf
            simp [hcH, hhf]
    cases hc : cH' req with
    | some y =>
      have hupd : Function.update cH' req (some y) = cH' := by
        funext z; by_cases hz : z = req
        · subst hz; simp [Function.update, hc]
        · simp [Function.update, hz]
      simp [oprfCoupledIdealHandler, oprfCoupledRealHandler, hhf, hcomb, hc,
        RandomOracle.answer_of_some _ _ _ _ hc, hupd]
    | none =>
      rw [oprfCoupledIdealHandler, oprfCoupledRealHandler]
      dsimp only
      rw [hhf, hcomb, hc, RandomOracle.answer_of_none _ _ _ hc, PMF.map_comp]
      rfl

private theorem oprfCoupledIdealHandler_agree (F : PrimeOrderGroupFamily) (d : F.Desc)
    (k : ZMod (F.order d)) (outLen : ℕ) (req : OPRFOp × List Bool)
    (st : OPRFCoupledState F d) (_hst : oprfCoupledInv st) (hnb : ¬st.2.2.2 = true)
    (a : List Bool) (s' : OPRFCoupledState F d) (hnb' : ¬s'.2.2.2 = true) :
    oprfCoupledIdealHandler F d k outLen req st (a, s') =
      oprfCoupledRealHandler F d k outLen req st (a, s') := by
  have hb : st.2.2.2 = false := Bool.eq_false_iff.mpr hnb
  have hb' : s'.2.2.2 = false := Bool.eq_false_iff.mpr hnb'
  rcases req with ⟨op, req⟩
  rcases st with ⟨cH, cH', cEval, bad⟩
  simp only at hb
  subst hb
  rcases op with _ | _ | _
  · rfl
  · exact oprfCoupledIdealHandler_agree_hashOut F d k outLen req cH cH' cEval a s' hb'
  · simp only [oprfCoupledIdealHandler, oprfCoupledRealHandler, PMF.bind_apply]
    refine tsum_congr fun ⟨h, cH₁⟩ => congrArg _ ?_
    cases hc' : cH' (encProd encBits encBits (req, F.encode d (k • h))) with
    | none => simp
    | some y =>
      rcases s' with ⟨s1, s2, s3, s4⟩
      have hz1 : ((RandomOracle.answer (fun _ => BitString.uniformList outLen) req cEval).map
          fun (y', cEval₁) => (y', (cH₁, cH', cEval₁, true))) (a, (s1, s2, s3, s4)) = 0 :=
        (PMF.apply_eq_zero_iff _ _).mpr fun hmem => by
          simp only [PMF.mem_support_map_iff] at hmem
          obtain ⟨_, _, heq⟩ := hmem
          simp only [Prod.mk.injEq] at heq
          dsimp only at hb'
          exact Bool.false_ne_true (hb'.symm.trans heq.2.2.2.2.symm)
      have hz2 : (PMF.pure (y, (cH₁, cH', Function.update cEval req (some y), true)))
          (a, (s1, s2, s3, s4)) = 0 :=
        (PMF.apply_eq_zero_iff _ _).mpr fun hmem => by
          simp only [PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
          rcases hmem with ⟨_, _, _, _, h4⟩
          dsimp only at hb'
          exact Bool.false_ne_true (hb'.symm.trans h4)
      simp [hz1, hz2]

private theorem closeTo_coupledIdeal_coupledReal (F : PrimeOrderGroupFamily) (d : F.Desc)
    (k : ZMod (F.order d)) (outLen : ℕ) (prog : WordOracleComp OPRFOp Bool) :
    CloseTo
      (ProbOracleComp.runWith (oprfCoupledIdealHandler F d k outLen) prog
        (fun _ => none, fun _ => none, fun _ => none, false))
      (ProbOracleComp.runWith (oprfCoupledRealHandler F d k outLen) prog
        (fun _ => none, fun _ => none, fun _ => none, false))
      ((ProbOracleComp.runWith (oprfCoupledIdealHandler F d k outLen) prog
        (fun _ => none, fun _ => none, fun _ => none, false)).toOuterMeasure
          {x | x.2.2.2.2 = true}) := by
  refine ProbOracleComp.closeTo_runWith_of_untilBad_inv
    (oprfCoupledIdealHandler F d k outLen) (oprfCoupledRealHandler F d k outLen)
    oprfCoupledInv (fun st => st.2.2.2 = true)
    (fun req st hst _ a s' hmem _ =>
      oprfCoupledIdealHandler_inv F d k outLen req st hst (a, s') hmem)
    (fun ⟨op, req⟩ ⟨cH, cH', cEval, bad⟩ hbad ⟨ax, s1, s2, s3, b4⟩ hx => by
      simp only at hbad; subst hbad
      rcases op with _ | _ | _ <;>
        simp only [oprfCoupledIdealHandler, PMF.mem_support_map_iff,
          PMF.mem_support_bind_iff] at hx
      · obtain ⟨_, _, heq⟩ := hx
        simp only [Prod.mk.injEq] at heq
        simp [← heq.2.2.2.2]
      · obtain ⟨_, _, heq⟩ := hx
        simp only [Prod.mk.injEq] at heq
        simp [← heq.2.2.2.2]
      · obtain ⟨_, _, _, _, heq⟩ := hx
        simp only [Prod.mk.injEq] at heq
        simp [← heq.2.2.2.2])
    (oprfCoupledIdealHandler_agree F d k outLen) prog (fun x hx => by simp at hx) (by simp)

private def oprfElemWin (F : PrimeOrderGroupFamily) (d : F.Desc) (k : ZMod (F.order d))
    (cH : ElemCache F d) (cH' : BitsCache) : Prop :=
  ∃ x h, cH x = some h ∧ (cH' (encProd encBits encBits (x, F.encode d (k • h)))).isSome

private theorem oprfElemWin_mono {F : PrimeOrderGroupFamily} {d : F.Desc} {k : ZMod (F.order d)}
    {cH cH₁ : ElemCache F d} {cH' cH₁' : BitsCache}
    (h1 : ∀ x h, cH x = some h → cH₁ x = some h)
    (h2 : ∀ q, (cH' q).isSome → (cH₁' q).isSome)
    (hw : oprfElemWin F d k cH cH') : oprfElemWin F d k cH₁ cH₁' :=
  let ⟨x, h, hx, hq⟩ := hw
  ⟨x, h, h1 x h hx, h2 _ hq⟩

private theorem oprf_answer_mono_isSome {β : Type} {μ : PMF β} {q : List Bool}
    {c c₁ : RandomOracle.Cache (fun _ => β)} {y : β}
    (hm : (y, c₁) ∈ (RandomOracle.answer (fun _ => μ) q c).support)
    (z : List Bool) (hz : (c z).isSome = true) : (c₁ z).isSome = true := by
  rcases answer_step_cases _ _ _ hm with ⟨_, rfl⟩ | ⟨_, rfl⟩
  · by_cases hzq : z = q
    · simp [Function.update, hzq]
    · simp [Function.update, hzq, hz]
  · exact hz

private theorem oprf_answer_mono_eq {β : Type} {μ : PMF β} {q : List Bool}
    {c c₁ : RandomOracle.Cache (fun _ => β)} {y : β}
    (hm : (y, c₁) ∈ (RandomOracle.answer (fun _ => μ) q c).support)
    (z : List Bool) (v : β) (hz : c z = some v) : c₁ z = some v := by
  rcases answer_step_cases _ _ _ hm with ⟨hc, rfl⟩ | ⟨_, rfl⟩
  · have hzq : z ≠ q := fun h => by subst h; simp [hz] at hc
    simp [Function.update, hzq, hz]
  · exact hz

private theorem oprfCoupledIdeal_bad_imp_win (F : PrimeOrderGroupFamily) (d : F.Desc)
    (k : ZMod (F.order d)) (outLen : ℕ) (prog : WordOracleComp OPRFOp Bool) :
    ∀ res ∈ (ProbOracleComp.runWith (oprfCoupledIdealHandler F d k outLen) prog
        (fun _ => none, fun _ => none, fun _ => none, false)).support,
      res.2.2.2.2 = true → oprfElemWin F d k res.2.1 res.2.2.1 := by
  rintro ⟨resB, resSt⟩ hres
  refine ProbOracleComp.runWith_invariant (oprfCoupledIdealHandler F d k outLen)
    (fun st => st.2.2.2 = true → oprfElemWin F d k st.1 st.2.1) (fun ⟨op, req⟩
      ⟨cH, cH', cEval, bad⟩ hst a ⟨cH₁, cH₁', cEval₁, bad₁⟩ hmem hbad₁ => ?_) prog _ (by simp)
    resB resSt hres
  rcases op with _ | _ | _
  · simp only [oprfCoupledIdealHandler, PMF.mem_support_map_iff] at hmem
    obtain ⟨⟨h, cH₀⟩, hh, heq⟩ := hmem
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨_, rfl, rfl, rfl, hbd⟩
    rw [← hbd] at hbad₁
    rcases Bool.or_eq_true_iff.mp hbad₁ with hb | hhit
    · exact oprfElemWin_mono (oprf_answer_mono_eq hh) (fun _ h => h) (hst hb)
    · refine ⟨req, h, ?_, hhit⟩
      rcases answer_step_cases _ _ _ hh with ⟨_, rfl⟩ | ⟨h1, rfl⟩
      · simp [Function.update]
      · simp [h1]
  · simp only [oprfCoupledIdealHandler, PMF.mem_support_map_iff] at hmem
    obtain ⟨⟨y, cH₀'⟩, hh', heq⟩ := hmem
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨_, rfl, rfl, rfl, hbd⟩
    rw [← hbd] at hbad₁
    rcases Bool.or_eq_true_iff.mp hbad₁ with hb | hhit
    · exact oprfElemWin_mono (fun _ _ h => h) (oprf_answer_mono_isSome hh') (hst hb)
    · simp only [oprfHitAt] at hhit
      cases hsp : oprfSplitPair? req with
      | none => simp [hsp] at hhit
      | some p =>
        rcases p with ⟨x', w'⟩
        rw [hsp] at hhit
        dsimp only at hhit
        cases hcH : cH x' with
        | none =>
          rw [hcH] at hhit
          cases hhit
        | some h =>
          rw [hcH] at hhit
          dsimp only at hhit
          rw [decide_eq_true_eq] at hhit
          refine ⟨x', h, hcH, ?_⟩
          rw [← hhit, ← eq_encPair_of_oprfSplitPair?_eq_some hsp]
          rcases answer_step_cases _ _ _ hh' with ⟨_, rfl⟩ | ⟨h1, rfl⟩
          · simp [Function.update]
          · simp [h1]
  · simp only [oprfCoupledIdealHandler, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hmem
    obtain ⟨⟨h, cH₀⟩, hh, ⟨y, cEval₀⟩, _, heq⟩ := hmem
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨_, rfl, rfl, rfl, hbd⟩
    rw [← hbd] at hbad₁
    rcases Bool.or_eq_true_iff.mp hbad₁ with hb | hhit
    · exact oprfElemWin_mono (oprf_answer_mono_eq hh) (fun _ h => h) (hst hb)
    · refine ⟨req, h, ?_, hhit⟩
      rcases answer_step_cases _ _ _ hh with ⟨_, rfl⟩ | ⟨h1, rfl⟩
      · simp [Function.update]
      · simp [h1]

private theorem runWith_coupledIdeal_map_eq_idealElem (F : PrimeOrderGroupFamily) (d : F.Desc)
    (k : ZMod (F.order d)) (outLen : ℕ) (prog : WordOracleComp OPRFOp Bool) :
    (ProbOracleComp.runWith (oprfCoupledIdealHandler F d k outLen) prog
        (fun _ => none, fun _ => none, fun _ => none, false)).map
        (fun (b, st) => (b, (st.1, st.2.1, st.2.2.1))) =
      ProbOracleComp.runWith (oprfIdealElemHandler F d outLen (oprfElemUnifDist F d)) prog
        (fun _ => none, fun _ => none, fun _ => none) := by
  refine ProbOracleComp.runWith_map_state _ _
    (fun st : OPRFCoupledState F d => (st.1, st.2.1, st.2.2.1))
    (fun ⟨op, req⟩ ⟨cH, cH', cEval, bad⟩ => ?_) prog _
  rcases op with _ | _ | _ <;>
    simp [oprfCoupledIdealHandler, oprfIdealElemHandler, PMF.monad_map_eq_map,
      PMF.map_comp, PMF.map_bind, Function.comp_def]

private noncomputable def oprfElemCDHDist (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    (b : ZMod (F.order d)) : PMF (F.Carrier d) :=
  (ProbComp.eval (sampleUnitExp F n d)).map fun r : ℕ =>
    ((r : ZMod (F.order d)) * b) • F.generator d

private theorem closeTo_oprfElemUnif_cdhDist (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    {b : ZMod (F.order d)} (hb : b ≠ 0) :
    CloseTo (oprfElemUnifDist F d) (oprfElemCDHDist F n d b)
      ((F.order d : ℝ≥0∞)⁻¹ + ((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞)) := by
  have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  let u : (ZMod (F.order d))ˣ := Units.mk0 b hb
  let mulU : (ZMod (F.order d))ˣ ≃ (ZMod (F.order d))ˣ := Equiv.mulRight u
  have heq : (PMF.uniformOfFintype (ZMod (F.order d))ˣ).map
      (fun ρ : (ZMod (F.order d))ˣ => (ρ : ZMod (F.order d)) • F.generator d) =
      (PMF.uniformOfFintype (ZMod (F.order d))ˣ).map
        (fun ρ : (ZMod (F.order d))ˣ => ((ρ : ZMod (F.order d)) * b) • F.generator d) := by
    conv_lhs => rw [← PMF.uniformOfFintype_map_equiv mulU]
    rw [PMF.map_comp]
    rfl
  have h1 : CloseTo (oprfElemUnifDist F d)
      ((PMF.uniformOfFintype (ZMod (F.order d))ˣ).map
        (fun ρ : (ZMod (F.order d))ˣ => ((ρ : ZMod (F.order d)) * b) • F.generator d))
      ((F.order d : ℝ≥0∞)⁻¹) := by
    rw [← heq]
    simpa only [oprfElemUnifDist, PMF.map_comp, Function.comp_def] using
      (closeTo_uniform_zmod_units (F.order d)).map (fun e => e • F.generator d)
  have h2 : CloseTo
      ((PMF.uniformOfFintype (ZMod (F.order d))ˣ).map
        (fun ρ : (ZMod (F.order d))ˣ => ((ρ : ZMod (F.order d)) * b) • F.generator d))
      (oprfElemCDHDist F n d b) ((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
    have hm := (closeTo_uniform_sampleUnitExp F n d).map
      (fun ρ : (ZMod (F.order d))ˣ => ((ρ : ZMod (F.order d)) * b) • F.generator d)
    have hmap : ((ProbComp.eval (sampleUnitExp F n d)).map (expToUnit (F.order d))).map
          (fun ρ : (ZMod (F.order d))ˣ => ((ρ : ZMod (F.order d)) * b) • F.generator d) =
        oprfElemCDHDist F n d b := by
      dsimp only [oprfElemCDHDist]
      rw [PMF.map_comp]
      refine Cslib.Probability.PMF.map_congr_on_support (ProbComp.eval (sampleUnitExp F n d))
        _ _ fun r hr => ?_
      simp [coe_expToUnit_of_ne_zero (natCast_ne_zero_of_mem_support_sampleUnitExp hr)]
    rwa [hmap] at hm
  exact h1.trans h2

private noncomputable def oprfCDHRun (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    (outLen : ℕ) (vWord : List Bool) (prog : WordOracleComp OPRFOp Bool) :
    PMF (Bool × OPRFCDHState) :=
  ProbComp.eval ((prog.runState fun req => oprfCDHHandler F n d outLen vWord req).run ([], [], []))

private theorem oprfCDHRun_cH_nonzero (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    (outLen : ℕ) (vWord : List Bool) (prog : WordOracleComp OPRFOp Bool) :
    ∀ res ∈ (oprfCDHRun F n d outLen vWord prog).support,
      ∀ e ∈ res.2.1, (e.2 : ZMod (F.order d)) ≠ 0 := by
  rintro ⟨resB, resSt⟩ hres
  rw [oprfCDHRun, ProbOracleComp.eval_runState] at hres
  refine ProbOracleComp.runWith_invariant
    (fun req s => ProbComp.eval (oprfCDHHandler F n d outLen vWord req s))
    (fun st : OPRFCDHState => ∀ e ∈ st.1, (e.2 : ZMod (F.order d)) ≠ 0)
    (fun ⟨op, req⟩ ⟨cH, cH', cEval⟩ hst a ⟨cH₁, cH₁', cEval₁⟩ hmem => ?_) prog _ (by simp)
    resB resSt hres
  have hmem_cH : ∀ {c₀ r₀}, (r₀, c₀) ∈ (ProbComp.eval (memoize (fun _ => sampleUnitExp F n d)
      req cH)).support → (c₀ = cH) ∨ ∃ r ∈ (ProbComp.eval (sampleUnitExp F n d)).support,
      c₀ = (req, r) :: cH := fun hm => by
    rw [ProbComp.eval_memoize, RandomOracle.mem_support_memoize_iff] at hm
    rcases hm with ⟨_, hnext⟩ | ⟨_, hr, hnext⟩
    · exact Or.inl hnext
    · exact Or.inr ⟨_, hr, hnext⟩
  rcases op with _ | _ | _
  · simp only [oprfCDHHandler, ProbComp.eval_map, PMF.mem_support_map_iff] at hmem
    obtain ⟨⟨r, cH₀⟩, hh, heq⟩ := hmem
    rcases Prod.mk.inj (Prod.mk.inj heq).2 with ⟨rfl, _, _⟩
    rcases hmem_cH hh with rfl | ⟨r, hr, rfl⟩
    · exact hst
    · intro e he; rcases List.mem_cons.mp he with rfl | he
      · exact natCast_ne_zero_of_mem_support_sampleUnitExp hr
      · exact hst e he
  · simp only [oprfCDHHandler, ProbComp.eval_map, PMF.mem_support_map_iff] at hmem
    obtain ⟨_, _, heq⟩ := hmem
    rcases Prod.mk.inj (Prod.mk.inj heq).2 with ⟨rfl, _, _⟩
    exact hst
  · simp only [oprfCDHHandler, ProbComp.eval_bind, ProbComp.eval_map,
      PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hmem
    obtain ⟨⟨r, cH₀⟩, hh, _, _, heq⟩ := hmem
    rcases Prod.mk.inj (Prod.mk.inj heq).2 with ⟨rfl, _, _⟩
    rcases hmem_cH hh with rfl | ⟨r, hr, rfl⟩
    · exact hst
    · intro e he; rcases List.mem_cons.mp he with rfl | he
      · exact natCast_ne_zero_of_mem_support_sampleUnitExp hr
      · exact hst e he

private theorem runWith_cdhRun_map_eq_idealElem (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    (outLen : ℕ) (b : ZMod (F.order d)) (prog : WordOracleComp OPRFOp Bool) :
    (oprfCDHRun F n d outLen (F.encode d (b • F.generator d)) prog).map
        (fun (bit, st) => (bit,
          (fun x => (st.1.lookup x).map (fun r : ℕ => ((r : ZMod (F.order d)) * b) • F.generator d),
           RandomOracle.ofList st.2.1, RandomOracle.ofList st.2.2))) =
      ProbOracleComp.runWith (oprfIdealElemHandler F d outLen (oprfElemCDHDist F n d b)) prog
        (fun _ => none, fun _ => none, fun _ => none) := by
  let toElem : ℕ → F.Carrier d := fun r => ((r : ZMod (F.order d)) * b) • F.generator d
  let repr (st : OPRFCDHState) :=
    (fun x => (st.1.lookup x).map toElem, RandomOracle.ofList st.2.1, RandomOracle.ofList st.2.2)
  have hm_cH : ∀ req cH,
      ((ProbComp.eval (memoize (fun _ => sampleUnitExp F n d) req cH)).map
        fun (p : ℕ × List (List Bool × ℕ)) => (toElem p.1, fun x => (p.2.lookup x).map toElem)) =
      RandomOracle.answer (fun _ => oprfElemCDHDist F n d b) req
        (fun x => (cH.lookup x).map toElem) := by
    intro req cH
    rw [ProbComp.eval_memoize]
    cases hl : cH.lookup req with
    | some r =>
      have hl' : (fun x => (cH.lookup x).map toElem) req = some (toElem r) := by simp [hl]
      simp only [memoize, hl]
      rw [PMF.monad_pure_eq_pure, PMF.pure_map,
        RandomOracle.answer_of_some (fun _ => oprfElemCDHDist F n d b)
          (fun x => (cH.lookup x).map toElem) req _ hl']
    | none =>
      have hl' : (fun x => (cH.lookup x).map toElem) req = none := by simp [hl]
      simp only [memoize, hl]
      simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
      rw [show (fun value => PMF.pure (value, (req, value) :: cH)) =
          PMF.pure ∘ (fun value => (value, (req, value) :: cH)) from rfl, PMF.bind_pure_comp,
        RandomOracle.answer_of_none (fun _ => oprfElemCDHDist F n d b)
          (fun x => (cH.lookup x).map toElem) req hl', oprfElemCDHDist, PMF.map_comp, PMF.map_comp]
      refine congrArg (fun f => PMF.map f (ProbComp.eval (sampleUnitExp F n d)))
        (funext fun r => ?_)
      refine Prod.ext rfl (funext fun y => ?_)
      by_cases hy : y = req
      · subst hy; simp [List.lookup_cons, Function.update, toElem]
      · simp [List.lookup_cons, Function.update, hy, beq_false_of_ne hy, toElem]
  rw [oprfCDHRun, ProbOracleComp.eval_runState]
  refine ProbOracleComp.runWith_map_state _ _ repr (fun ⟨op, req⟩ ⟨cH, cH', cEval⟩ => ?_) prog _
  rcases op with _ | _ | _
  · simp only [oprfCDHHandler, oprfIdealElemHandler, ProbComp.eval_map, PMF.map_comp,
      PMF.monad_map_eq_map]
    rw [← hm_cH req cH, PMF.map_comp]
    refine congrArg (fun f => PMF.map f _) (funext fun p => ?_)
    rcases p with ⟨r, cH₁⟩
    simp [toElem, F.smul_encode, mul_smul, repr]
  · simp only [oprfCDHHandler, oprfIdealElemHandler, ProbComp.eval_map, ProbComp.eval_memoize,
      BitString.eval_sampleList, PMF.monad_map_eq_map, repr]
    rw [← RandomOracle.memoize_map_ofList, PMF.map_comp, PMF.map_comp]
    rfl
  · simp only [oprfCDHHandler, oprfIdealElemHandler, ProbComp.eval_bind, ProbComp.eval_map,
      ProbComp.eval_memoize, BitString.eval_sampleList, PMF.monad_map_eq_map, PMF.map_bind, repr]
    rw [← hm_cH req cH, ProbComp.eval_memoize, PMF.bind_map]
    refine congrArg (PMF.bind _) (funext fun p => ?_)
    rcases p with ⟨r, cH₁⟩
    dsimp only [Function.comp_def]
    rw [← RandomOracle.memoize_map_ofList, PMF.map_comp, PMF.map_comp]
    rfl

private theorem oprfCDHRun_cH'_length_le (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    (outLen : ℕ) (vWord : List Bool) {prog : WordOracleComp OPRFOp Bool} {Q : ℕ}
    (hQ : prog.IsQueryBounded Q) :
    ∀ res ∈ (oprfCDHRun F n d outLen vWord prog).support, res.2.2.1.length ≤ Q := by
  intro res hres
  have hmeas := ProbOracleComp.measure_runState_le (cost := fun _ => 1) hQ
    (fun req => oprfCDHHandler F n d outLen vWord req)
    (fun st : OPRFCDHState => st.2.1.length) (fun ⟨op, req⟩ ⟨cH, cH', cEval⟩ ⟨a, ⟨cH₁, cH₁', _⟩⟩
      hm => by
      rcases op with _ | _ | _ <;>
        simp only [StateT.run, oprfCDHHandler, ProbComp.eval_map, PMF.mem_support_map_iff,
          ProbComp.eval_bind, PMF.mem_support_bind_iff] at hm
      · obtain ⟨_, _, heq⟩ := hm; rcases Prod.mk.inj (Prod.mk.inj heq).2 with ⟨_, rfl, _⟩; simp
      · obtain ⟨⟨y, c⟩, hy, heq⟩ := hm
        rcases Prod.mk.inj (Prod.mk.inj heq).2 with ⟨_, rfl, _⟩
        rw [ProbComp.eval_memoize] at hy
        exact RandomOracle.length_le_of_mem_support_memoize _ _ _ hy
      · obtain ⟨_, _, _, _, heq⟩ := hm
        rcases Prod.mk.inj (Prod.mk.inj heq).2 with ⟨_, rfl, _⟩; simp) ([], [], []) res hres
  simpa using hmeas

private theorem oprf_mem_of_lookup_eq_some {α β : Type} [BEq α] [LawfulBEq α]
    {a : α} {b : β} : ∀ {l : List (α × β)}, l.lookup a = some b → (a, b) ∈ l
  | [], h => by cases h
  | (k, v) :: tl, h => by
    by_cases hk : a == k
    · simp only [List.lookup_cons, hk, Option.some.injEq] at h
      simp [beq_iff_eq.mp hk, h]
    · simp only [List.lookup_cons, hk] at h
      exact List.mem_cons_of_mem _ (oprf_mem_of_lookup_eq_some h)

private theorem oprfToCDHWord_eval_eq (F : PrimeOrderGroupFamily) (includePK : Bool)
    (outLen : ℕ → ℕ) (adversary : ℕ × F.Desc × List Bool → WordOracleComp OPRFOp Bool)
    (n : ℕ) (d : F.Desc) {k b : ZMod (F.order d)} (hb : b ≠ 0) :
    ((ProbComp.eval (oprfToCDHWord F includePK outLen adversary n
        (d, F.encode d (k • F.generator d), F.encode d (b • F.generator d)))).map
          (fun guess => decide (guess = F.encode d ((k * b) • F.generator d)))) true =
      ∑' z : Bool × OPRFCDHState,
        oprfCDHRun F n d (outLen n) (F.encode d (b • F.generator d))
          (adversary (n, d, if includePK then F.encode d (k • F.generator d) else [])) z *
          ((ProbComp.eval (ProbComp.sampleModIndex n z.2.2.1.length)).bind fun idx =>
            PMF.pure (decide (extractOPRFCDH F d z.2 idx =
              F.encode d ((k * b) • F.generator d)))) true := by
  let vWord := F.encode d (b • F.generator d)
  have hne0 : (vWord == F.encode d 0) = false := by
    simp only [vWord, beq_eq_false_iff_ne, ne_eq, (F.encode_injective d).eq_iff]
    intro h0
    have hsm : b • F.generator d = (0 : ZMod (F.order d)) • F.generator d := by simpa using h0
    exact hb (F.smul_generator_injective d hsm)
  simp only [oprfToCDHWord, hne0, Bool.false_eq_true, ↓reduceIte, vWord, oprfCDHRun,
    ProbComp.eval_bind, PMF.map_bind, PMF.bind_apply]
  refine tsum_congr fun z => congrArg (_ * ·) ?_
  refine tsum_congr fun idx => congrArg (_ * ·) ?_
  cases h : z.2.1.lookup (undelimit (z.2.2.1.getD idx ([], [])).1) <;>
    simp only [extractOPRFCDH_eq, h, ProbComp.eval_pure, PMF.pure_map, PMF.pure_apply]

private theorem oprfCDHState_point_bound (F : PrimeOrderGroupFamily) (outLen : ℕ → ℕ)
    (adversary : ℕ × F.Desc × List Bool → WordOracleComp OPRFOp Bool)
    (n : ℕ) (d : F.Desc) (k b : ZMod (F.order d)) (pk : List Bool) {Q : ℕ}
    (hQpk : (adversary (n, d, pk)).IsQueryBounded Q)
    (z : Bool × OPRFCDHState)
    (hz : z ∈ (oprfCDHRun F n d (outLen n) (F.encode d (b • F.generator d))
      (adversary (n, d, pk))).support)
    (hwin : oprfElemWin F d k (fun x => (z.2.1.lookup x).map fun r : ℕ =>
      ((r : ZMod (F.order d)) * b) • F.generator d) (RandomOracle.ofList z.2.2.1)) :
    1 ≤ (Q : ℝ≥0∞) * ((ProbComp.eval (ProbComp.sampleModIndex n z.2.2.1.length)).bind
      fun idx => PMF.pure (decide (extractOPRFCDH F d z.2 idx =
        F.encode d ((k * b) • F.generator d)))) true + (Q : ℝ≥0∞) / 2 ^ n := by
  rcases z with ⟨bit, st⟩
  rcases hwin with ⟨x, h, hx, hq⟩
  obtain ⟨r, hr_look, hr_eq⟩ := Option.map_eq_some_iff.mp hx
  have hr_nz := oprfCDHRun_cH_nonzero F n d (outLen n) _ _ _ hz (x, r)
    (oprf_mem_of_lookup_eq_some hr_look)
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hq
  obtain ⟨i, hi_lt, hi_eq⟩ := List.mem_iff_getElem.mp (oprf_mem_of_lookup_eq_some hy)
  have hlen_le := oprfCDHRun_cH'_length_le F n d (outLen n) (F.encode d (b • F.generator d))
    hQpk _ hz
  have hidx_eq : extractOPRFCDH F d st i = F.encode d ((k * b) • F.generator d) := by
    have hgd : (st.2.1.getD i ([], [])).1 = encProd encBits encBits (x, F.encode d (k • h)) := by
      simpa [List.getD, hi_lt] using congrArg Prod.fst hi_eq
    rw [extractOPRFCDH_eq, hgd,
      show undelimit (encProd encBits encBits (x, F.encode d (k • h))) = x by
        simp [encProd_apply, encBits_apply, undelimit_delimit_append],
      show dropDelimited (encProd encBits encBits (x, F.encode d (k • h))) =
        F.encode d (k • h) by
        simp [encProd_apply, encBits_apply, dropDelimited_delimit_append], hr_look]
    dsimp only
    rw [F.smul_encode, ← hr_eq]
    congr 1
    have hinv := natCast_invExpNat hr_nz
    calc (invExpNat F d r : ZMod (F.order d)) • (k • (((r : ZMod (F.order d)) * b) • F.generator d))
        = ((invExpNat F d r : ZMod (F.order d)) * k * ((r : ZMod (F.order d)) * b)) •
            F.generator d := by simp [mul_smul]
      _ = ((k * b) * ((invExpNat F d r : ZMod (F.order d)) * (r : ZMod (F.order d)))) •
            F.generator d := by congr 1; ring
      _ = (k * b) • F.generator d := by rw [hinv, inv_mul_cancel₀ hr_nz, mul_one]
  have hlower := ProbComp.one_le_mul_eval_sampleModNat_add (w := n) (m := st.2.1.length) hi_lt
  have hterm_le : ProbComp.eval (ProbComp.sampleModNat n st.2.1.length) i ≤
      ((ProbComp.eval (ProbComp.sampleModIndex n st.2.1.length)).bind fun idx =>
        PMF.pure (decide (extractOPRFCDH F d st idx =
          F.encode d ((k * b) • F.generator d)))) true := by
    rw [← ProbComp.sampleModIndex_eq_sampleModNat n (Nat.zero_lt_of_lt hi_lt), PMF.bind_apply]
    calc (ProbComp.eval (ProbComp.sampleModIndex n st.2.1.length)) i
        = (ProbComp.eval (ProbComp.sampleModIndex n st.2.1.length)) i *
            (PMF.pure (decide (extractOPRFCDH F d st i =
              F.encode d ((k * b) • F.generator d)))) true := by simp [hidx_eq]
      _ ≤ _ := le_tsum (fun idx => (ProbComp.eval (ProbComp.sampleModIndex n st.2.1.length))
          idx * (PMF.pure (decide (extractOPRFCDH F d st idx =
            F.encode d ((k * b) • F.generator d)))) true) i
  have hq_le : (st.2.1.length : ℝ≥0∞) ≤ Q := by exact_mod_cast hlen_le
  calc (1 : ℝ≥0∞)
      ≤ (st.2.1.length : ℝ≥0∞) * ProbComp.eval (ProbComp.sampleModNat n st.2.1.length) i +
          (st.2.1.length : ℝ≥0∞) / 2 ^ n := hlower
    _ ≤ (Q : ℝ≥0∞) * ((ProbComp.eval (ProbComp.sampleModIndex n st.2.1.length)).bind fun idx =>
          PMF.pure (decide (extractOPRFCDH F d st idx =
            F.encode d ((k * b) • F.generator d)))) true + (Q : ℝ≥0∞) / 2 ^ n := by gcongr

private theorem oprfCDHState_win_bound (F : PrimeOrderGroupFamily) (includePK : Bool)
    (outLen : ℕ → ℕ) (adversary : ℕ × F.Desc × List Bool → WordOracleComp OPRFOp Bool)
    (n : ℕ) (d : F.Desc) {k b : ZMod (F.order d)} (hb : b ≠ 0) {Q : ℕ}
    (hQ : ∀ pk, (pk = [] ∨ ∃ x : F.Carrier d, pk = F.encode d x) →
      (adversary (n, d, pk)).IsQueryBounded Q) :
    (ProbOracleComp.runWith (oprfIdealElemHandler F d (outLen n) (oprfElemCDHDist F n d b))
      (adversary (n, d, if includePK then F.encode d (k • F.generator d) else []))
      (fun _ => none, fun _ => none, fun _ => none)).toOuterMeasure
        {x | oprfElemWin F d k x.2.1 x.2.2.1} ≤
      (Q : ℝ≥0∞) * (((ProbComp.eval (oprfToCDHWord F includePK outLen adversary n
        (d, F.encode d (k • F.generator d), F.encode d (b • F.generator d)))).map
          (fun guess => decide (guess = F.encode d ((k * b) • F.generator d)))) true) +
      (Q : ℝ≥0∞) / 2 ^ n := by
  let pk := if includePK then F.encode d (k • F.generator d) else []
  have hQpk : (adversary (n, d, pk)).IsQueryBounded Q :=
    hQ pk (by cases includePK <;> simp [pk])
  let cdhRun := oprfCDHRun F n d (outLen n) (F.encode d (b • F.generator d))
    (adversary (n, d, pk))
  let toElem : ℕ → F.Carrier d := fun r => ((r : ZMod (F.order d)) * b) • F.generator d
  have hcdh_eq := oprfToCDHWord_eval_eq F includePK outLen adversary n d (k := k) hb
  rw [← runWith_cdhRun_map_eq_idealElem, PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply,
    hcdh_eq]
  have hpoint : ∑' z : Bool × OPRFCDHState,
      ({z | oprfElemWin F d k (fun x => (z.2.1.lookup x).map toElem)
        (RandomOracle.ofList z.2.2.1)}.indicator cdhRun z) ≤
      ∑' z : Bool × OPRFCDHState,
        ((Q : ℝ≥0∞) * (cdhRun z * ((ProbComp.eval (ProbComp.sampleModIndex n z.2.2.1.length)).bind
          fun idx => PMF.pure (decide (extractOPRFCDH F d z.2 idx =
            F.encode d ((k * b) • F.generator d)))) true) +
          cdhRun z * ((Q : ℝ≥0∞) / 2 ^ n)) := by
    refine tsum_le_tsum fun z => ?_
    by_cases hwin : oprfElemWin F d k (fun x => (z.2.1.lookup x).map toElem)
        (RandomOracle.ofList z.2.2.1)
    · by_cases hsupp : z ∈ cdhRun.support
      · rw [Set.indicator_of_mem (by exact hwin)]
        have hpb := oprfCDHState_point_bound F outLen adversary n d k b pk hQpk z hsupp hwin
        calc cdhRun z = cdhRun z * 1 := (mul_one _).symm
          _ ≤ cdhRun z * ((Q : ℝ≥0∞) * ((ProbComp.eval (ProbComp.sampleModIndex n
                z.2.2.1.length)).bind fun idx => PMF.pure (decide (extractOPRFCDH F d z.2 idx =
                  F.encode d ((k * b) • F.generator d)))) true + (Q : ℝ≥0∞) / 2 ^ n) :=
              mul_le_mul_of_nonneg_left hpb zero_le
          _ = _ := by rw [mul_add, ← mul_assoc, mul_comm (cdhRun z) (Q : ℝ≥0∞), mul_assoc]
      · simp [(PMF.apply_eq_zero_iff _ _).mpr hsupp]
    · simp [Set.indicator_of_notMem, hwin]
  refine hpoint.trans (le_of_eq ?_)
  rw [tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, cdhRun.tsum_coe, one_mul]

private theorem closeTo_oprfPRF_real_unif (F : PrimeOrderGroupFamily) (includePK : Bool)
    (outLen : ℕ → ℕ) (adversary : ℕ × F.Desc × List Bool → WordOracleComp OPRFOp Bool)
    (n : ℕ) (d : F.Desc) {Q : ℕ}
    (hQ : ∀ pk, (pk = [] ∨ ∃ x : F.Carrier d, pk = F.encode d x) →
      (adversary (n, d, pk)).IsQueryBounded Q) :
    CloseTo
      ((ProbComp.eval (F.sampleExp n d)).bind fun kExp =>
        let pk := if includePK then F.smul (d, kExp, F.encode d (F.generator d)) else []
        (ProbComp.eval (((adversary (n, d, pk)).runState fun q =>
          oprfPRFRealHandler F n d (outLen n) kExp q).run ([], []))).map Prod.fst)
      ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun k =>
        (ProbOracleComp.runWith (oprfRealElemHandler F d k (outLen n) (oprfElemUnifDist F d))
          (adversary (n, d, if includePK then F.encode d (k • F.generator d) else []))
          (fun _ => none, fun _ => none)).map Prod.fst)
      (((Q + 1 : ℕ) : ℝ≥0∞) / 2 ^ n) := by
  let sampBody (k : ZMod (F.order d)) : Game :=
    (ProbOracleComp.runWith (oprfRealElemHandler F d k (outLen n) (oprfElemSampDist F n d))
      (adversary (n, d, if includePK then F.encode d (k • F.generator d) else []))
      (fun _ => none, fun _ => none)).map Prod.fst
  let unifBody (k : ZMod (F.order d)) : Game :=
    (ProbOracleComp.runWith (oprfRealElemHandler F d k (outLen n) (oprfElemUnifDist F d))
      (adversary (n, d, if includePK then F.encode d (k • F.generator d) else []))
      (fun _ => none, fun _ => none)).map Prod.fst
  have hlhs : ((ProbComp.eval (F.sampleExp n d)).bind fun kExp =>
      let pk := if includePK then F.smul (d, kExp, F.encode d (F.generator d)) else []
      (ProbComp.eval (((adversary (n, d, pk)).runState fun q =>
        oprfPRFRealHandler F n d (outLen n) kExp q).run ([], []))).map Prod.fst) =
      ((ProbComp.eval (F.sampleExp n d)).map (Nat.cast : ℕ → ZMod (F.order d))).bind sampBody := by
    rw [PMF.bind_map]
    refine congrArg (PMF.bind (ProbComp.eval (F.sampleExp n d))) (funext fun kExp => ?_)
    have hpk : (if includePK then F.smul (d, kExp, F.encode d (F.generator d)) else []) =
        if includePK then F.encode d ((kExp : ZMod (F.order d)) • F.generator d) else [] := by
      cases includePK <;> simp [F.smul_encode]
    simp only [hpk, sampBody, Function.comp_apply]
    rw [runWith_realList_eq_realFunc, ← map_encode_oprfElemSampDist, ← runWith_realElem_eq_realFunc]
  have hk_close : CloseTo
      ((ProbComp.eval (F.sampleExp n d)).map (Nat.cast : ℕ → ZMod (F.order d)))
      (PMF.uniformOfFintype (ZMod (F.order d))) ((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
    simpa only [ENNReal.coe_div (pow_ne_zero n two_ne_zero), ENNReal.coe_one, ENNReal.coe_pow,
      ENNReal.coe_ofNat] using (F.closeTo_uniform_sampleExp n d).symm
  have hstep : ∀ k : ZMod (F.order d), CloseTo (sampBody k) (unifBody k)
      ((Q : ℝ≥0∞) * ((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞)) := fun k => by
    have hQk := hQ (if includePK then F.encode d (k • F.generator d) else [])
      (by cases includePK <;> simp)
    refine (closeTo_runWith_probOracle hQk _ _ _ (fun ⟨op, req⟩ ⟨cH, cH'⟩ => ?_) _).map _
    rcases op with _ | _ | _
    · exact (closeTo_answer_of_closeTo (closeTo_oprfElemUnif_samp F n d).symm req cH).map _
    · exact (CloseTo.refl _).mono bot_le
    · let cont : F.Carrier d × ElemCache F d →
          PMF (List Bool × ElemCache F d × BitsCache) := fun (h, cH₁) =>
        (RandomOracle.answer (fun _ => BitString.uniformList (outLen n))
          (encProd encBits encBits (req, F.encode d (k • h))) cH').map
          fun (y, cH₁') => (y, (cH₁, cH₁'))
      exact (closeTo_answer_of_closeTo (closeTo_oprfElemUnif_samp F n d).symm
        req cH).bind_left cont
  rw [hlhs]
  refine (CloseTo.bind hk_close fun k _ => hstep k).mono (le_of_eq ?_)
  push_cast [ENNReal.coe_div (pow_ne_zero n two_ne_zero)]
  simp only [div_eq_mul_inv]
  ring

private theorem closeTo_oprfPRF_unif_ideal (F : PrimeOrderGroupFamily) (includePK : Bool)
    (outLen : ℕ → ℕ) (adversary : ℕ × F.Desc × List Bool → WordOracleComp OPRFOp Bool)
    (n : ℕ) (d : F.Desc) {Q : ℕ}
    (hQ : ∀ pk, (pk = [] ∨ ∃ x : F.Carrier d, pk = F.encode d x) →
      (adversary (n, d, pk)).IsQueryBounded Q) :
    CloseTo
      ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun k =>
        (ProbOracleComp.runWith (oprfIdealElemHandler F d (outLen n) (oprfElemUnifDist F d))
          (adversary (n, d, if includePK then F.encode d (k • F.generator d) else []))
          (fun _ => none, fun _ => none, fun _ => none)).map Prod.fst)
      ((ProbComp.eval (F.sampleExp n d)).bind fun kExp =>
        let pk := if includePK then F.smul (d, kExp, F.encode d (F.generator d)) else []
        (ProbComp.eval (((adversary (n, d, pk)).runState fun q =>
          oprfPRFIdealHandler F n d (outLen n) q).run ([], [], []))).map Prod.fst)
      (((Q + 1 : ℕ) : ℝ≥0∞) / 2 ^ n) := by
  let unifBody (k : ZMod (F.order d)) : Game :=
    (ProbOracleComp.runWith (oprfIdealElemHandler F d (outLen n) (oprfElemUnifDist F d))
      (adversary (n, d, if includePK then F.encode d (k • F.generator d) else []))
      (fun _ => none, fun _ => none, fun _ => none)).map Prod.fst
  let sampBody (k : ZMod (F.order d)) : Game :=
    (ProbOracleComp.runWith (oprfIdealElemHandler F d (outLen n) (oprfElemSampDist F n d))
      (adversary (n, d, if includePK then F.encode d (k • F.generator d) else []))
      (fun _ => none, fun _ => none, fun _ => none)).map Prod.fst
  have hrhs : ((ProbComp.eval (F.sampleExp n d)).bind fun kExp =>
      let pk := if includePK then F.smul (d, kExp, F.encode d (F.generator d)) else []
      (ProbComp.eval (((adversary (n, d, pk)).runState fun q =>
        oprfPRFIdealHandler F n d (outLen n) q).run ([], [], []))).map Prod.fst) =
      ((ProbComp.eval (F.sampleExp n d)).map (Nat.cast : ℕ → ZMod (F.order d))).bind sampBody := by
    rw [PMF.bind_map]
    refine congrArg (PMF.bind (ProbComp.eval (F.sampleExp n d))) (funext fun kExp => ?_)
    have hpk : (if includePK then F.smul (d, kExp, F.encode d (F.generator d)) else []) =
        if includePK then F.encode d ((kExp : ZMod (F.order d)) • F.generator d) else [] := by
      cases includePK <;> simp [F.smul_encode]
    simp only [hpk, sampBody, runWith_idealList_eq_idealElem, Function.comp_apply]
  have hk_close : CloseTo (PMF.uniformOfFintype (ZMod (F.order d)))
      ((ProbComp.eval (F.sampleExp n d)).map (Nat.cast : ℕ → ZMod (F.order d)))
      ((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
    simpa only [ENNReal.coe_div (pow_ne_zero n two_ne_zero), ENNReal.coe_one, ENNReal.coe_pow,
      ENNReal.coe_ofNat] using F.closeTo_uniform_sampleExp n d
  have hstep : ∀ k : ZMod (F.order d), CloseTo (unifBody k) (sampBody k)
      ((Q : ℝ≥0∞) * ((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞)) := fun k => by
    have hQk := hQ (if includePK then F.encode d (k • F.generator d) else [])
      (by cases includePK <;> simp)
    refine (closeTo_runWith_probOracle hQk _ _ _ (fun ⟨op, req⟩ ⟨cH, cH', cEval⟩ => ?_) _).map _
    rcases op with _ | _ | _
    · exact (closeTo_answer_of_closeTo (closeTo_oprfElemUnif_samp F n d) req cH).map _
    · exact (CloseTo.refl _).mono bot_le
    · let cont : F.Carrier d × ElemCache F d →
          PMF (List Bool × ElemCache F d × BitsCache × BitsCache) := fun (_, cH₁) =>
        (RandomOracle.answer (fun _ => BitString.uniformList (outLen n)) req cEval).map
          fun (y, cEval₁) => (y, (cH₁, cH', cEval₁))
      exact (closeTo_answer_of_closeTo (closeTo_oprfElemUnif_samp F n d)
        req cH).bind_left cont
  rw [hrhs]
  refine (CloseTo.bind hk_close fun k _ => hstep k).mono (le_of_eq ?_)
  push_cast [ENNReal.coe_div (pow_ne_zero n two_ne_zero)]
  simp only [div_eq_mul_inv]
  ring

private theorem oprfElemWin_prob_le_cdh_point (F : PrimeOrderGroupFamily) (includePK : Bool)
    (outLen : ℕ → ℕ) (adversary : ℕ × F.Desc × List Bool → WordOracleComp OPRFOp Bool)
    (n : ℕ) (d : F.Desc) (k b : ZMod (F.order d)) {Q : ℕ}
    (hQ : ∀ pk, (pk = [] ∨ ∃ x : F.Carrier d, pk = F.encode d x) →
      (adversary (n, d, pk)).IsQueryBounded Q) (hb : b ≠ 0) :
    (ProbOracleComp.runWith (oprfIdealElemHandler F d (outLen n) (oprfElemUnifDist F d))
      (adversary (n, d, if includePK then F.encode d (k • F.generator d) else []))
      (fun _ => none, fun _ => none, fun _ => none)).toOuterMeasure
        {x | oprfElemWin F d k x.2.1 x.2.2.1} ≤
      (Q : ℝ≥0∞) * (((ProbComp.eval (oprfToCDHWord F includePK outLen adversary n
        (d, F.encode d (k • F.generator d), F.encode d (b • F.generator d)))).map
          (fun guess => decide (guess = F.encode d ((k * b) • F.generator d)))) true) +
      (2 * (Q : ℝ≥0∞) / 2 ^ n + (Q : ℝ≥0∞) * (F.order d : ℝ≥0∞)⁻¹) := by
  let pk := if includePK then F.encode d (k • F.generator d) else []
  have hQpk : (adversary (n, d, pk)).IsQueryBounded Q :=
    hQ pk (by cases includePK <;> simp [pk])
  have hclose := closeTo_runWith_probOracle hQpk
    (oprfIdealElemHandler F d (outLen n) (oprfElemUnifDist F d))
    (oprfIdealElemHandler F d (outLen n) (oprfElemCDHDist F n d b))
    ((F.order d : ℝ≥0∞)⁻¹ + ((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞))
    (fun ⟨op, req⟩ ⟨cH, cH', cEval⟩ => by
      rcases op with _ | _ | _
      · exact (closeTo_answer_of_closeTo (closeTo_oprfElemUnif_cdhDist F n d hb) req cH).map _
      · exact (CloseTo.refl _).mono bot_le
      · let cont : F.Carrier d × ElemCache F d →
            PMF (List Bool × ElemCache F d × BitsCache × BitsCache) := fun (_, cH₁) =>
          (RandomOracle.answer (fun _ => BitString.uniformList (outLen n)) req cEval).map
            fun (y, cEval₁) => (y, (cH₁, cH', cEval₁))
        exact (closeTo_answer_of_closeTo (closeTo_oprfElemUnif_cdhDist F n d hb)
          req cH).bind_left cont)
    (fun _ => none, fun _ => none, fun _ => none) {x | oprfElemWin F d k x.2.1 x.2.2.1}
  have hcdh := oprfCDHState_win_bound F includePK outLen adversary n d (k := k) hb hQ
  refine hclose.trans ((add_le_add hcdh le_rfl).trans (le_of_eq ?_))
  push_cast [ENNReal.coe_div (pow_ne_zero n two_ne_zero)]
  simp only [div_eq_mul_inv]
  ring

private theorem oprfElemWin_prob_le_cdh (F : PrimeOrderGroupFamily) (includePK : Bool)
    (outLen : ℕ → ℕ) (adversary : ℕ × F.Desc × List Bool → WordOracleComp OPRFOp Bool)
    (n : ℕ) (d : F.Desc) (k : ZMod (F.order d)) {Q : ℕ}
    (hQ : ∀ pk, (pk = [] ∨ ∃ x : F.Carrier d, pk = F.encode d x) →
      (adversary (n, d, pk)).IsQueryBounded Q) :
    (ProbOracleComp.runWith (oprfIdealElemHandler F d (outLen n) (oprfElemUnifDist F d))
      (adversary (n, d, if includePK then F.encode d (k • F.generator d) else []))
      (fun _ => none, fun _ => none, fun _ => none)).toOuterMeasure
        {x | oprfElemWin F d k x.2.1 x.2.2.1} ≤
      ((2 * Q : ℕ) : ℝ≥0∞) / 2 ^ n + ((Q + 1 : ℕ) : ℝ≥0∞) * (F.order d : ℝ≥0∞)⁻¹ +
        (Q : ℝ≥0∞) * ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun b =>
          (ProbComp.eval (oprfToCDHWord F includePK outLen adversary n
            (d, F.encode d (k • F.generator d), F.encode d (b • F.generator d)))).map
            (fun guess => decide (guess = F.encode d ((k * b) • F.generator d)))) true := by
  have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  let pk := if includePK then F.encode d (k • F.generator d) else []
  let μ := ProbOracleComp.runWith (oprfIdealElemHandler F d (outLen n) (oprfElemUnifDist F d))
    (adversary (n, d, pk)) (fun _ => none, fun _ => none, fun _ => none)
  let S : Set (Bool × ElemCache F d × BitsCache × BitsCache) :=
    {x | oprfElemWin F d k x.2.1 x.2.2.1}
  calc μ.toOuterMeasure S
      = ∑' b : ZMod (F.order d),
          (PMF.uniformOfFintype (ZMod (F.order d))) b * μ.toOuterMeasure S := by
        symm
        rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    _ ≤ ∑' b : ZMod (F.order d), (PMF.uniformOfFintype (ZMod (F.order d))) b *
          if b = 0 then 1 else
            ((Q : ℝ≥0∞) * (((ProbComp.eval (oprfToCDHWord F includePK outLen adversary n
              (d, F.encode d (k • F.generator d), F.encode d (b • F.generator d)))).map
                (fun guess => decide (guess = F.encode d ((k * b) • F.generator d)))) true) +
            (2 * (Q : ℝ≥0∞) / 2 ^ n + (Q : ℝ≥0∞) * (F.order d : ℝ≥0∞)⁻¹)) := by
        refine tsum_le_tsum fun b => ?_
        gcongr
        by_cases hb : b = 0
        · simp only [hb, ↓reduceIte]
          exact (MeasureTheory.OuterMeasure.mono _ (Set.subset_univ _)).trans_eq
            ((PMF.toOuterMeasure_apply_eq_one_iff _ _).2 (Set.subset_univ _))
        · simp only [hb, ↓reduceIte]
          exact oprfElemWin_prob_le_cdh_point F includePK outLen adversary n d k b hQ hb
    _ ≤ (F.order d : ℝ≥0∞)⁻¹ +
          ((Q : ℝ≥0∞) * ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun b =>
            (ProbComp.eval (oprfToCDHWord F includePK outLen adversary n
              (d, F.encode d (k • F.generator d), F.encode d (b • F.generator d)))).map
              (fun guess => decide (guess = F.encode d ((k * b) • F.generator d)))) true +
          (2 * (Q : ℝ≥0∞) / 2 ^ n + (Q : ℝ≥0∞) * (F.order d : ℝ≥0∞)⁻¹)) := by
        have h0 : ∑' b : ZMod (F.order d), (PMF.uniformOfFintype (ZMod (F.order d))) b *
            (if b = 0 then (1 : ℝ≥0∞) else 0) = (F.order d : ℝ≥0∞)⁻¹ := by
          rw [tsum_eq_single (0 : ZMod (F.order d)) (fun b hb => by simp [hb])]
          simp [PMF.uniformOfFintype_apply, ZMod.card]
        have hsum_le : ∀ b : ZMod (F.order d),
            (PMF.uniformOfFintype (ZMod (F.order d))) b * (if b = 0 then 1 else
              ((Q : ℝ≥0∞) * (((ProbComp.eval (oprfToCDHWord F includePK outLen adversary n
                (d, F.encode d (k • F.generator d), F.encode d (b • F.generator d)))).map
                  (fun guess => decide (guess = F.encode d ((k * b) • F.generator d)))) true) +
              (2 * (Q : ℝ≥0∞) / 2 ^ n + (Q : ℝ≥0∞) * (F.order d : ℝ≥0∞)⁻¹))) ≤
            (PMF.uniformOfFintype (ZMod (F.order d))) b * (if b = 0 then (1 : ℝ≥0∞) else 0) +
            ((Q : ℝ≥0∞) * ((PMF.uniformOfFintype (ZMod (F.order d))) b *
              ((ProbComp.eval (oprfToCDHWord F includePK outLen adversary n
                (d, F.encode d (k • F.generator d), F.encode d (b • F.generator d)))).map
                (fun guess => decide (guess = F.encode d ((k * b) • F.generator d)))) true) +
              (PMF.uniformOfFintype (ZMod (F.order d))) b *
                (2 * (Q : ℝ≥0∞) / 2 ^ n + (Q : ℝ≥0∞) * (F.order d : ℝ≥0∞)⁻¹)) := fun b => by
          by_cases hb : b = 0 <;> [simp [hb]; simp [hb, mul_add, mul_left_comm]]
        refine (tsum_le_tsum hsum_le).trans_eq ?_
        simp only [tsum_add, h0, ENNReal.tsum_mul_left,
          ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul, PMF.bind_apply]
    _ = ((2 * Q : ℕ) : ℝ≥0∞) / 2 ^ n + ((Q + 1 : ℕ) : ℝ≥0∞) * (F.order d : ℝ≥0∞)⁻¹ + _ := by
        push_cast; ring

private theorem closeTo_oprfPRF_unif_mid (F : PrimeOrderGroupFamily) (includePK : Bool)
    (outLen : ℕ → ℕ) (adversary : ℕ × F.Desc × List Bool → WordOracleComp OPRFOp Bool)
    (n : ℕ) (d : F.Desc) {Q : ℕ}
    (hQ : ∀ pk, (pk = [] ∨ ∃ x : F.Carrier d, pk = F.encode d x) →
      (adversary (n, d, pk)).IsQueryBounded Q) :
    CloseTo
      ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun k =>
        (ProbOracleComp.runWith (oprfRealElemHandler F d k (outLen n) (oprfElemUnifDist F d))
          (adversary (n, d, if includePK then F.encode d (k • F.generator d) else []))
          (fun _ => none, fun _ => none)).map Prod.fst)
      ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun k =>
        (ProbOracleComp.runWith (oprfIdealElemHandler F d (outLen n) (oprfElemUnifDist F d))
          (adversary (n, d, if includePK then F.encode d (k • F.generator d) else []))
          (fun _ => none, fun _ => none, fun _ => none)).map Prod.fst)
      (((2 * Q : ℕ) : ℝ≥0∞) / 2 ^ n + ((Q + 1 : ℕ) : ℝ≥0∞) * (F.order d : ℝ≥0∞)⁻¹ +
        (Q : ℝ≥0∞) * ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun a =>
          (PMF.uniformOfFintype (ZMod (F.order d))).bind fun b =>
            (ProbComp.eval (oprfToCDHWord F includePK outLen adversary n
              (d, F.encode d (a • F.generator d), F.encode d (b • F.generator d)))).map
              (fun guess => decide (guess = F.encode d ((a * b) • F.generator d)))) true) := by
  have hpt : ∀ k ∈ (PMF.uniformOfFintype (ZMod (F.order d))).support,
      CloseTo
        ((ProbOracleComp.runWith (oprfRealElemHandler F d k (outLen n) (oprfElemUnifDist F d))
          (adversary (n, d, if includePK then F.encode d (k • F.generator d) else []))
          (fun _ => none, fun _ => none)).map Prod.fst)
        ((ProbOracleComp.runWith (oprfIdealElemHandler F d (outLen n) (oprfElemUnifDist F d))
          (adversary (n, d, if includePK then F.encode d (k • F.generator d) else []))
          (fun _ => none, fun _ => none, fun _ => none)).map Prod.fst)
        (((2 * Q : ℕ) : ℝ≥0∞) / 2 ^ n + ((Q + 1 : ℕ) : ℝ≥0∞) * (F.order d : ℝ≥0∞)⁻¹ +
          (Q : ℝ≥0∞) * ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun b =>
            (ProbComp.eval (oprfToCDHWord F includePK outLen adversary n
              (d, F.encode d (k • F.generator d), F.encode d (b • F.generator d)))).map
              (fun guess => decide (guess = F.encode d ((k * b) • F.generator d)))) true) := by
    intro k _
    let pk := if includePK then F.encode d (k • F.generator d) else []
    have hbad_le : (ProbOracleComp.runWith (oprfCoupledIdealHandler F d k (outLen n))
        (adversary (n, d, pk)) (fun _ => none, fun _ => none, fun _ => none, false)).toOuterMeasure
          {x | x.2.2.2.2 = true} ≤
        (ProbOracleComp.runWith (oprfIdealElemHandler F d (outLen n) (oprfElemUnifDist F d))
          (adversary (n, d, pk)) (fun _ => none, fun _ => none, fun _ => none)).toOuterMeasure
            {x | oprfElemWin F d k x.2.1 x.2.2.1} := by
      rw [← runWith_coupledIdeal_map_eq_idealElem, PMF.toOuterMeasure_map_apply]
      refine PMF.toOuterMeasure_mono _ (fun x ⟨hbad, hx⟩ => ?_)
      exact oprfCoupledIdeal_bad_imp_win F d k (outLen n) _ x hx hbad
    have hc := (closeTo_coupledIdeal_coupledReal F d k (outLen n) (adversary (n, d, pk))).symm.map
      Prod.fst
    have hid : (ProbOracleComp.runWith (oprfCoupledIdealHandler F d k (outLen n))
        (adversary (n, d, pk))
        (fun _ => none, fun _ => none, fun _ => none, false)).map Prod.fst =
        (ProbOracleComp.runWith (oprfIdealElemHandler F d (outLen n) (oprfElemUnifDist F d))
          (adversary (n, d, pk)) (fun _ => none, fun _ => none, fun _ => none)).map Prod.fst := by
      have hm := congrArg (PMF.map Prod.fst)
        (runWith_coupledIdeal_map_eq_idealElem F d k (outLen n) (adversary (n, d, pk)))
      simpa [PMF.map_comp, Function.comp_def] using hm
    rw [runWith_coupledReal_eq_realElem, hid] at hc
    exact hc.mono (hbad_le.trans (oprfElemWin_prob_le_cdh F includePK outLen adversary n d k hQ))
  refine (CloseTo.bind_right_tsum _ hpt).mono (le_of_eq ?_)
  simp_rw [mul_add]
  simp only [tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul, PMF.bind_apply]
  congr 2
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun a => ?_
  rw [mul_left_comm]

private theorem closeTo_oprfPRF_cond_d (F : PrimeOrderGroupFamily) (includePK : Bool)
    (outLen : ℕ → ℕ) (adversary : ℕ × F.Desc × List Bool → WordOracleComp OPRFOp Bool)
    (n : ℕ) (d : F.Desc) {Q : ℕ}
    (hQ : ∀ pk, (pk = [] ∨ ∃ x : F.Carrier d, pk = F.encode d x) →
      (adversary (n, d, pk)).IsQueryBounded Q) :
    CloseTo
      ((ProbComp.eval (F.sampleExp n d)).bind fun kExp =>
        let pk := if includePK then F.smul (d, kExp, F.encode d (F.generator d)) else []
        (ProbComp.eval (((adversary (n, d, pk)).runState fun q =>
          oprfPRFRealHandler F n d (outLen n) kExp q).run ([], []))).map Prod.fst)
      ((ProbComp.eval (F.sampleExp n d)).bind fun kExp =>
        let pk := if includePK then F.smul (d, kExp, F.encode d (F.generator d)) else []
        (ProbComp.eval (((adversary (n, d, pk)).runState fun q =>
          oprfPRFIdealHandler F n d (outLen n) q).run ([], [], []))).map Prod.fst)
      (((4 * Q + 2 : ℕ) : ℝ≥0∞) / 2 ^ n +
        ((Q + 1 : ℕ) : ℝ≥0∞) * (F.order d : ℝ≥0∞)⁻¹ +
        (Q : ℝ≥0∞) * ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun a =>
          (PMF.uniformOfFintype (ZMod (F.order d))).bind fun b =>
            (ProbComp.eval (oprfToCDHWord F includePK outLen adversary n
              (d, F.encode d (a • F.generator d), F.encode d (b • F.generator d)))).map
              (fun guess => decide (guess = F.encode d ((a * b) • F.generator d)))) true) := by
  have h1 := closeTo_oprfPRF_real_unif F includePK outLen adversary n d hQ
  have hmid := closeTo_oprfPRF_unif_mid F includePK outLen adversary n d hQ
  have h2 := closeTo_oprfPRF_unif_ideal F includePK outLen adversary n d hQ
  refine ((h1.trans hmid).trans h2).mono (le_of_eq ?_)
  simp only [div_eq_mul_inv]
  push_cast
  ring

private theorem neg_inv_order_of_wordCDH {F : PrimeOrderGroupFamily} {setup : ℕ → PMF F.Desc}
    (hCDH : F.WordCDH setup) :
    Negligible fun n => (∑' d : F.Desc, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal := by
  let zeroAdv : ℕ → F.Desc × List Bool × List Bool → ProbComp (List Bool) :=
    fun _ inst => pure (F.encode inst.1 0)
  have hzero : IsPPTOn F.encWordCDHInput encBits (fun x => zeroAdv x.1 x.2) :=
    ComputableInPolyTime.isPPTOn
      (F.computableInPolyTime_encode_zero ((ComputableInPolyTime.fst _ _).comp (.snd _ _)))
  have hle : ∀ n, (∑' d : F.Desc, setup n d * (F.order d : ℝ≥0∞)⁻¹) ≤
      (Game.succProbability (F.cdhWordGame setup zeroAdv n) : ℝ≥0∞) := fun n => by
    rw [Game.coe_succProbability_ennreal]
    simp only [PrimeOrderGroupFamily.cdhWordGame, Game.withSetup, ProbComp.eval_bind,
      ProbComp.eval_uniform, ProbComp.eval_pure, PMF.pure_bind, zeroAdv, PMF.bind_apply,
      PMF.pure_apply]
    refine tsum_le_tsum fun d => mul_le_mul_of_nonneg_left ?_ zero_le
    have h0 : (F.order d : ℝ≥0∞)⁻¹ =
        (PMF.uniformOfFintype (ZMod (F.order d))) (0 : ZMod (F.order d)) *
          ∑' b : ZMod (F.order d), (PMF.uniformOfFintype (ZMod (F.order d))) b *
            (if true = decide (F.encode d 0 =
                F.encode d (((0 : ZMod (F.order d)) * b) • F.generator d))
              then (1 : ℝ≥0∞) else 0) := by
      simp only [zero_mul, zero_smul, decide_true, ↓reduceIte, mul_one, PMF.tsum_coe]
      simp [PMF.uniformOfFintype_apply, ZMod.card]
    rw [h0]
    convert le_tsum (fun a : ZMod (F.order d) =>
      (PMF.uniformOfFintype (ZMod (F.order d))) a *
        ∑' b : ZMod (F.order d), (PMF.uniformOfFintype (ZMod (F.order d))) b *
          if true = decide (F.encode d 0 = F.encode d ((a * b) • F.generator d))
          then (1 : ℝ≥0∞) else 0) 0
  refine negligible_of_le (hCDH zeroAdv hzero) fun n => ?_
  have hle_n := hle n
  rw [← ENNReal.coe_le_coe]
  exact (ENNReal.coe_toNNReal (by
    refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
    exact hle_n.trans (Game.coe_succProbability_ennreal _ ▸ PMF.coe_le_one _ _))).trans_le hle_n

private theorem oprfWordPRF_query_bound {F : PrimeOrderGroupFamily} {setup : ℕ → PMF F.Desc}
    {adversary : ℕ × F.Desc × List Bool → WordOracleComp OPRFOp Bool}
    (hdesc : ∃ c k : ℕ, ∀ n, ∀ d ∈ (setup n).support,
      (F.encDesc d).length ≤ c * (n + 1) ^ k)
    (hA : IsOraclePPTOn (encOPRFPRFInput F) encBool adversary) :
    ∃ Q : ℕ → ℕ, PolynomiallyBounded Q ∧ ∀ n, ∀ d ∈ (setup n).support, ∀ pk,
      (pk = [] ∨ ∃ x : F.Carrier d, pk = F.encode d x) →
      (adversary (n, d, pk)).IsQueryBounded (Q n) := by
  obtain ⟨cd, kd, hdesc_le⟩ := hdesc
  obtain ⟨ce, ke, henc_le⟩ := F.exists_length_encode_le
  obtain ⟨ca, da, hQ_raw⟩ := hA.query_bounds
  let Ld (n : ℕ) : ℕ := cd * (n + 1) ^ kd
  let B (n : ℕ) : ℕ := ce * (Ld n + 1) ^ ke
  let Q (n : ℕ) : ℕ := ca * (2 * n + 4 * Ld n + 4 * B n + 8) ^ da
  refine ⟨Q, by dsimp only [Q, B, Ld]; fun_prop, fun n d hd pk hpk => ?_⟩
  have hpk_le : pk.length ≤ B n := by
    rcases hpk with rfl | ⟨x, rfl⟩
    · simp
    · exact (henc_le d x).trans (by
        have := hdesc_le n d hd; dsimp only [B, Ld]; gcongr)
  refine (hQ_raw (n, d, pk)).1.mono ?_
  have hdesc_n : (F.encDesc d).length ≤ Ld n := hdesc_le n d hd
  have hlen : (encOPRFPRFInput F (n, d, pk)).length + 1 ≤
      2 * n + 4 * Ld n + 4 * B n + 8 := by
    enc_len [encOPRFPRFInput]
  dsimp only [Q]
  gcongr

/-- **Word-level CDH implies Diffie–Hellman OPRF pseudorandomness** ([BonehShoup2023], §11.6.3,
eq. (11.21) and Exercise 11.3, p. 458): every uniform strict oracle-PPT distinguisher against
`OPRF2` (`includePK = true`) or `OPRF1` (`includePK = false`) has negligible advantage under
`WordCDH`, whenever `outLen` is polynomial-time computable in unary and `setup` outputs group
descriptions of polynomially bounded length. -/
theorem WordCDH.oprfWordPRF {F : PrimeOrderGroupFamily} {setup : ℕ → PMF F.Desc}
    {includePK : Bool} {outLen : ℕ → ℕ}
    (hCDH : F.WordCDH setup)
    (hout : ComputableInPolyTime outLen encUnary encUnary)
    (hdesc : ∃ c k : ℕ, ∀ n, ∀ d ∈ (setup n).support,
      (F.encDesc d).length ≤ c * (n + 1) ^ k) :
    OPRFWordPRF F setup includePK outLen := by
  intro adversary hA
  obtain ⟨Q, hQ_poly, hQ_bound⟩ := oprfWordPRF_query_bound hdesc hA
  have hcdh_red := hCDH (oprfToCDHWord F includePK outLen adversary)
    (isPPTOn_oprfToCDHWord hout hA)
  have hinv_neg := neg_inv_order_of_wordCDH hCDH
  have hbound_nn : Negligible fun n =>
      (((4 * Q n + 2 : ℕ) : ℝ≥0) / 2 ^ n) +
        ((Q n + 1 : ℕ) : ℝ≥0) * (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal +
        (Q n : ℝ≥0) * Game.succProbability (F.cdhWordGame setup
          (oprfToCDHWord F includePK outLen adversary) n) := by
    refine ((Cslib.PolynomiallyBounded.negligible_div_two_pow (by fun_prop)).add
      (hinv_neg.polynomiallyBounded_mul (by fun_prop))).add
      (hcdh_red.polynomiallyBounded_mul (by fun_prop))
  refine negligible_of_le hbound_nn fun n => ?_
  rw [← ENNReal.coe_le_coe, ← Game.closeTo_iff_coe_advantage_le]
  have htsum := CloseTo.bind_right_tsum (setup n)
    fun d hd => closeTo_oprfPRF_cond_d F includePK outLen adversary n d (hQ_bound n d hd)
  have hgame_r : oprfPRFWordRealGame F setup includePK outLen adversary n =
      (setup n).bind fun d => (ProbComp.eval (F.sampleExp n d)).bind fun kExp =>
        let pk := if includePK then F.smul (d, kExp, F.encode d (F.generator d)) else []
        (ProbComp.eval (((adversary (n, d, pk)).runState fun q =>
          oprfPRFRealHandler F n d (outLen n) kExp q).run ([], []))).map Prod.fst := by
    simp [oprfPRFWordRealGame, Game.withSetup, ProbComp.eval_bind, ProbComp.eval_map]
  have hgame_i : oprfPRFWordIdealGame F setup includePK outLen adversary n =
      (setup n).bind fun d => (ProbComp.eval (F.sampleExp n d)).bind fun kExp =>
        let pk := if includePK then F.smul (d, kExp, F.encode d (F.generator d)) else []
        (ProbComp.eval (((adversary (n, d, pk)).runState fun q =>
          oprfPRFIdealHandler F n d (outLen n) q).run ([], [], []))).map Prod.fst := by
    simp [oprfPRFWordIdealGame, Game.withSetup, ProbComp.eval_bind, ProbComp.eval_map]
  rw [hgame_r, hgame_i]
  refine htsum.mono (le_of_eq ?_)
  have hcdh_true : (Game.succProbability (F.cdhWordGame setup
      (oprfToCDHWord F includePK outLen adversary) n) : ℝ≥0∞) =
      ∑' d : F.Desc, setup n d * ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun a =>
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun b =>
          (ProbComp.eval (oprfToCDHWord F includePK outLen adversary n
            (d, F.encode d (a • F.generator d), F.encode d (b • F.generator d)))).map
            (fun guess => decide (guess = F.encode d ((a * b) • F.generator d)))) true := by
    rw [Game.coe_succProbability_ennreal]
    simp [PrimeOrderGroupFamily.cdhWordGame, Game.withSetup, ProbComp.eval_bind,
      ProbComp.eval_uniform, PMF.bind_apply, PMF.map_apply]
  have hinv_eq : ((∑' d : F.Desc, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal : ℝ≥0∞) =
      ∑' d : F.Desc, setup n d * (F.order d : ℝ≥0∞)⁻¹ := by
    refine ENNReal.coe_toNNReal (ne_top_of_le_ne_top ENNReal.one_ne_top ?_)
    calc ∑' d : F.Desc, setup n d * (F.order d : ℝ≥0∞)⁻¹
        ≤ ∑' d : F.Desc, setup n d * 1 := by
          refine tsum_le_tsum fun d => ?_
          gcongr
          exact ENNReal.inv_le_one.mpr (by exact_mod_cast (F.prime_order d).pos)
      _ = 1 := by simp [(setup n).tsum_coe]
  simp_rw [mul_add]
  rw [tsum_add, tsum_add, ENNReal.tsum_mul_right, (setup n).tsum_coe, one_mul]
  simp_rw [mul_left_comm ((setup n) _)]
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, ← hcdh_true, ← hinv_eq]
  push_cast [ENNReal.coe_div (pow_ne_zero n two_ne_zero)]
  rfl

/-- **Typed CDH implies Diffie–Hellman OPRF pseudorandomness** for every
`DecodablePrimeOrderGroupFamily` ([BonehShoup2023], §11.6.3, eq. (11.21) and Exercise 11.3,
p. 458): derived directly from `WordCDH.oprfWordPRF` via `cdh_iff_encoded`. -/
theorem CDH.oprfWordPRF {F : DecodablePrimeOrderGroupFamily} {setup : ℕ → PMF F.Desc}
    {includePK : Bool} {outLen : ℕ → ℕ}
    (hCDH : F.toPrimeOrderGroupFamily.CDH setup)
    (hout : ComputableInPolyTime outLen encUnary encUnary)
    (hdesc : ∃ c k : ℕ, ∀ n, ∀ d ∈ (setup n).support,
      (F.encDesc d).length ≤ c * (n + 1) ^ k) :
    OPRFWordPRF F.toPrimeOrderGroupFamily setup includePK outLen :=
  WordCDH.oprfWordPRF ((F.cdh_iff_encoded setup).mp hCDH) hout hdesc

/-! ### Deviating-sender `OPRF2` security in the random-oracle model -/

/-- **Deviating-sender `OPRF2` oracle-hit bound** ([BonehShoup2023], §11.6.3, p. 456): when a
deviating sender adds `dev v ≠ 0` to `k • v`, the fair-coin receiver's `H'` query word
`encProd encBits encBits (xWord, F.encode d unblinded)` hits any fixed list `queries` of `H'`
queries with probability at most `queries.length / (F.order d - 1) + 2 / 2 ^ n`. -/
theorem oprf2_deviating_sender_hit_le (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    (k : ZMod (F.order d)) (h : F.Carrier d) (dev : F.Carrier d → F.Carrier d)
    (hdev : ∀ v, dev v ≠ 0) (xWord : List Bool) (queries : List (List Bool)) :
    ((ProbComp.eval (oprfBlind2Word F n d (F.encode d h))).map fun st =>
      encProd encBits encBits (xWord,
        F.encode d (maskedUnblind (k • F.generator d) (expToUnit (F.order d) st.blindExp)
          (st.maskExp : ZMod (F.order d))
          (k • maskedBlind (F.generator d) (expToUnit (F.order d) st.blindExp)
            (st.maskExp : ZMod (F.order d)) h +
            dev (maskedBlind (F.generator d) (expToUnit (F.order d) st.blindExp)
              (st.maskExp : ZMod (F.order d)) h))))).toOuterMeasure
      {q | q ∈ queries} ≤
      ((queries.length : ℝ≥0∞) / (F.order d - 1 : ℕ)) + ((2 / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
  have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  let q := F.order d
  let f : F.Carrier d → List Bool := fun u => encProd encBits encBits (xWord, F.encode d u)
  have hj := (oprf2_deviating_sender_joint F n d k h dev hdev).map (fun p => f p.2)
  have hid_eq : (((PMF.uniformOfFintype (ZMod q)).bind fun τ =>
      (PMF.uniformOfFintype (ZMod q)ˣ).map fun ρ =>
        (F.encode d (τ • F.generator d), k • h + ρ • F.generator d)).map fun p => f p.2) =
      (PMF.uniformOfFintype (ZMod q)ˣ).map fun ρ => f (k • h + ρ • F.generator d) := by
    rw [PMF.map_bind]
    simp only [PMF.map_comp, Function.comp_def, PMF.bind_const]
  rw [PMF.map_comp, hid_eq] at hj
  let g : (ZMod q)ˣ → List Bool := fun ρ => f (k • h + ρ • F.generator d)
  have hginj : Function.Injective g := fun ρ₁ ρ₂ hρ => by
    have h1 := congrArg dropDelimited hρ
    simp only [g, f, encProd_apply, encBits_apply, dropDelimited_delimit_append] at h1
    have h2 : k • h + ρ₁ • F.generator d = k • h + ρ₂ • F.generator d :=
      F.encode_injective d h1
    have h3 : (ρ₁ : ZMod q) • F.generator d = (ρ₂ : ZMod q) • F.generator d :=
      add_left_cancel h2
    exact Units.ext (F.smul_generator_injective d h3)
  have hcard : Fintype.card (ZMod q)ˣ = q - 1 := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime Fact.out]
  have hunif : ((PMF.uniformOfFintype (ZMod q)ˣ).map g).toOuterMeasure {w | w ∈ queries} ≤
      (queries.length : ℝ≥0∞) / (q - 1 : ℕ) := by
    rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply]
    have hfilt : (Finset.univ.filter fun ρ : (ZMod q)ˣ => g ρ ∈ queries).card ≤ queries.length := by
      calc (Finset.univ.filter fun ρ : (ZMod q)ˣ => g ρ ∈ queries).card
          = ((Finset.univ.filter fun ρ : (ZMod q)ˣ => g ρ ∈ queries).image g).card :=
            (Finset.card_image_of_injective _ hginj).symm
        _ ≤ queries.toFinset.card := Finset.card_le_card fun w hw => by
            simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hw
            obtain ⟨_, hmem, rfl⟩ := hw
            exact List.mem_toFinset.mpr hmem
        _ ≤ queries.length := List.toFinset_card_le queries
    have hle : ∑' ρ : (ZMod q)ˣ,
          (if g ρ ∈ queries then ((q - 1 : ℕ) : ℝ≥0∞)⁻¹ else 0) ≤
        (queries.length : ℝ≥0∞) / (q - 1 : ℕ) := by
      rw [tsum_fintype, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
        nsmul_eq_mul, div_eq_mul_inv]
      gcongr
    refine le_trans (le_of_eq ?_) hle
    refine tsum_congr fun ρ => ?_
    by_cases hmem : g ρ ∈ queries <;>
      simp [Set.indicator, hmem, PMF.uniformOfFintype_apply, hcard]
  exact (hj {w | w ∈ queries}).trans (add_le_add hunif le_rfl)

/-- **Deviating-sender `OPRF2` output randomness in the ROM** ([BonehShoup2023], §11.6.3, p. 456):
against any fixed cache of `cache.length` prior queries to `H'`, a deviating sender adding
`dev v ≠ 0` to `k • v` leaves the fair-coin receiver's unblinded ROM evaluation `H'(x, unblinded)`
within statistical distance `cache.length / (F.order d - 1) + 2 / 2 ^ n` of uniform
`BitString.uniformList outLen`. -/
theorem closeTo_oprf2_deviating_sender_rom_eval (F : PrimeOrderGroupFamily) (n outLen : ℕ)
    (d : F.Desc) (k : ZMod (F.order d)) (h : F.Carrier d) (dev : F.Carrier d → F.Carrier d)
    (hdev : ∀ v, dev v ≠ 0) (xWord : List Bool) (cache : List (List Bool × List Bool)) :
    CloseTo
      ((ProbComp.eval (oprfBlind2Word F n d (F.encode d h))).bind fun st =>
        let u := maskedUnblind (k • F.generator d) (expToUnit (F.order d) st.blindExp)
          (st.maskExp : ZMod (F.order d))
          (k • maskedBlind (F.generator d) (expToUnit (F.order d) st.blindExp)
            (st.maskExp : ZMod (F.order d)) h +
            dev (maskedBlind (F.generator d) (expToUnit (F.order d) st.blindExp)
              (st.maskExp : ZMod (F.order d)) h))
        (RandomOracle.answer (fun _ => BitString.uniformList outLen)
          (encProd encBits encBits (xWord, F.encode d u)) (RandomOracle.ofList cache)).map
          Prod.fst)
      (BitString.uniformList outLen)
      (((cache.length : ℝ≥0∞) / (F.order d - 1 : ℕ)) + ((2 / 2 ^ n : ℝ≥0) : ℝ≥0∞)) := by
  let unblinded (st : OPRF2BlindState) :=
    maskedUnblind (k • F.generator d) (expToUnit (F.order d) st.blindExp)
      (st.maskExp : ZMod (F.order d))
      (k • maskedBlind (F.generator d) (expToUnit (F.order d) st.blindExp)
        (st.maskExp : ZMod (F.order d)) h +
        dev (maskedBlind (F.generator d) (expToUnit (F.order d) st.blindExp)
          (st.maskExp : ZMod (F.order d)) h))
  let qDist := (ProbComp.eval (oprfBlind2Word F n d (F.encode d h))).map fun st =>
    encProd encBits encBits (xWord, F.encode d (unblinded st))
  have hbind_eq : ((ProbComp.eval (oprfBlind2Word F n d (F.encode d h))).bind fun st =>
      (RandomOracle.answer (fun _ => BitString.uniformList outLen)
        (encProd encBits encBits (xWord, F.encode d (unblinded st)))
        (RandomOracle.ofList cache)).map Prod.fst) =
      qDist.bind fun qWord =>
        (RandomOracle.answer (fun _ => BitString.uniformList outLen) qWord
          (RandomOracle.ofList cache)).map Prod.fst := by
    dsimp only [qDist]
    rw [PMF.bind_map]
    rfl
  let queries := cache.map Prod.fst
  have hclose : CloseTo
      (qDist.bind fun qWord => (RandomOracle.answer (fun _ => BitString.uniformList outLen) qWord
        (RandomOracle.ofList cache)).map Prod.fst)
      (qDist.bind fun _ => BitString.uniformList outLen)
      (∑' qWord, qDist qWord * if qWord ∈ queries then (1 : ℝ≥0∞) else 0) := by
    refine CloseTo.bind_right_tsum qDist fun qWord _ => ?_
    by_cases hmem : qWord ∈ queries
    · simp only [hmem, ↓reduceIte]
      intro S
      exact ((MeasureTheory.OuterMeasure.mono _ (Set.subset_univ S)).trans_eq
        ((PMF.toOuterMeasure_apply_eq_one_iff _ _).2 (Set.subset_univ _))).trans le_add_self
    · have hnone_aux : ∀ l : List (List Bool × List Bool),
          qWord ∉ l.map Prod.fst → (RandomOracle.ofList l) qWord = none := by
        intro l hl
        induction l with
        | nil => rfl
        | cons hd tl ih =>
          have hne : qWord ≠ hd.1 := fun h => hl (h ▸ List.mem_cons_self ..)
          have hnot : qWord ∉ tl.map Prod.fst := fun h => hl (List.mem_cons_of_mem _ h)
          rw [RandomOracle.ofList_cons, Function.update_of_ne hne, ih hnot]
      have hnone : (RandomOracle.ofList cache) qWord = none := hnone_aux cache hmem
      simp only [hmem, ↓reduceIte]
      rw [RandomOracle.answer_of_none _ _ _ hnone, PMF.map_comp]
      change CloseTo ((BitString.uniformList outLen).map id) (BitString.uniformList outLen) 0
      rw [PMF.map_id]
      exact CloseTo.refl _
  rw [hbind_eq]
  rw [PMF.bind_const] at hclose
  have hsum_eq : (∑' qWord, qDist qWord * if qWord ∈ queries then (1 : ℝ≥0∞) else 0) =
      qDist.toOuterMeasure {q | q ∈ queries} := by
    rw [PMF.toOuterMeasure_apply]
    refine tsum_congr fun qWord => ?_
    by_cases hmem : qWord ∈ queries <;> simp [Set.indicator, hmem]
  rw [hsum_eq] at hclose
  have hhit := oprf2_deviating_sender_hit_le F n d k h dev hdev xWord queries
  rw [List.length_map] at hhit
  exact hclose.mono hhit

end Cslib.Crypto.Protocols.OPRF
