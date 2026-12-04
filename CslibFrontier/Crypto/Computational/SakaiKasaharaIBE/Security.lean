/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.SakaiKasaharaIBE.Scheme
public import CslibFrontier.Crypto.Computational.SakaiKasaharaIBE.BDHI
public import CslibFrontier.Computability.Probabilistic.Oracle.Parameter
public import CslibFrontier.Languages.Probabilistic.Oracle.RunState
import CslibFrontier.Computability.Interactive.Security.Oracle
import CslibFrontier.Computability.Interactive.Security.Repeat
import CslibFrontier.Computability.Probabilistic.Oracle.SubstitutionGrowth
import CslibFrontier.Computability.Probabilistic.Oracle.Time
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.Repeat
import CslibFrontier.Crypto.Computational.DiffieHellman.EncodingBounds
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.Simulation.CloseTo
import CslibFrontier.Probability.IID
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PolyTime.Init

/-!
# Selective-ID ROM IND-sID-CPA security of Sakai–Kasahara IBE under Decision `ℓ`-BDHI

Word-level selective-identity Random Oracle Model (`IND-sID-CPA`) security experiment
(`skSelectiveROMGame`, `SKSelectiveROMSecure`) for Sakai–Kasahara identity-based encryption over
`P : PairingGroupFamily`, a direct uniform strict-PPT Decision `ℓ`-BDHI distinguisher reduction
(`bdhiAdversary`, `isPPT_bdhiAdversary`), a concrete hybrid advantage bound
(`advantage_skSelectiveROM_le_bounded`), and asymptotic security theorems
(`DecisionBDHIHard.skSelectiveROMSecure_bounded`, `DecisionBDHIHard.skSelectiveROMSecure`,
`DecisionBDHIHard.skSelectiveROMSecure_of_pow_le`).

## Main definitions

* `Cslib.Crypto.SakaiKasaharaIBE.SelectiveROMIBEAdversary`,
  `Cslib.Crypto.SakaiKasaharaIBE.SelectiveROMIBEAdversary.IsPPT`: three-stage selective-ID ROM
  adversary with uniform strict-(oracle)-PPT certificates.
* `Cslib.Crypto.SakaiKasaharaIBE.skSelectiveROMGame`,
  `Cslib.Crypto.SakaiKasaharaIBE.SKSelectiveROMSecure`: two-world selective-ID ROM security
  experiment and asymptotic security predicate.
* `Cslib.Crypto.SakaiKasaharaIBE.bdhiAdversary`: uniform strict-PPT reduction to
  `DecisionBDHIHard`.

## Main results

* `Cslib.Crypto.SakaiKasaharaIBE.isPPT_bdhiAdversary`: uniform strict-PPT certificate for
  `bdhiAdversary`.
* `Cslib.Crypto.SakaiKasaharaIBE.advantage_skSelectiveROM_le_bounded`: concrete security bound.
* `Cslib.Crypto.SakaiKasaharaIBE.DecisionBDHIHard.skSelectiveROMSecure_bounded`,
  `Cslib.Crypto.SakaiKasaharaIBE.DecisionBDHIHard.skSelectiveROMSecure`,
  `Cslib.Crypto.SakaiKasaharaIBE.DecisionBDHIHard.skSelectiveROMSecure_of_pow_le`: asymptotic
  `SKSelectiveROMSecure` theorems under `DecisionBDHIHard`.
-/

public section

namespace Cslib.Crypto.SakaiKasaharaIBE

open Probability Turing.MultiTapeTM
open scoped ENNReal NNReal Cslib.Probability.PMF

/-! ### Selective-ID ROM adversary and security game -/

/-- Three-stage selective-ID Random Oracle Model adversary:
`target` picks `(idStar, st₀)` before seeing `mpk`; `choose` queries `Bool × List Bool`
(`false` = RO `H₁`, `true` = `Extract`) on `(n, st₀, mpkWord)` and outputs `((m₀, m₁), st₁)`;
`guess` queries the same oracles on `(n, st₁, ctWord)` and outputs a bit. -/
structure SelectiveROMIBEAdversary where
  /-- Pick `(idStar, st₀)` from security parameter `n` alone. -/
  target : ℕ → ProbComp (List Bool × List Bool)
  /-- Choose challenge scalars `(m₀, m₁)` and state `st₁` given `(n, st₀, mpkWord)`. -/
  choose : ℕ → List Bool → List Bool → WordOracleComp Bool ((ℕ × ℕ) × List Bool)
  /-- Output distinguishing bit given `(n, st₁, ctWord)`. -/
  guess : ℕ → List Bool → List Bool → WordOracleComp Bool Bool

/-- Encoding of `(n, state, word)` inputs to `choose` and `guess`. -/
abbrev encSelectiveStageIn : ℕ × List Bool × List Bool ↪ List Bool :=
  encProd encUnary (encProd encBits encBits)

/-- Encoding of `((m₀, m₁), st₁)` outputs of `choose`. -/
abbrev encSelectiveChooseOut : (ℕ × ℕ) × List Bool ↪ List Bool :=
  encProd (encProd encNat encNat) encBits

/-- Uniform strict (oracle) PPT admissibility of all three stages of `SelectiveROMIBEAdversary`. -/
structure SelectiveROMIBEAdversary.IsPPT (A : SelectiveROMIBEAdversary) : Prop where
  /-- Stage 1 (`target`) is uniform strict PPT on `n`. -/
  target : IsPPTOn encUnary (encProd encBits encBits) A.target
  /-- Stage 2 (`choose`) is uniform strict oracle PPT on `(n, st₀, mpkWord)`. -/
  choose : IsOraclePPTOn encSelectiveStageIn encSelectiveChooseOut
    (fun p => A.choose p.1 p.2.1 p.2.2)
  /-- Stage 3 (`guess`) is uniform strict oracle PPT on `(n, st₁, ctWord)`. -/
  guess : IsOraclePPTOn encSelectiveStageIn encBool (fun p => A.guess p.1 p.2.1 p.2.2)

/-- State of the real RO + extraction handler: `(roCache, queriedTarget)`. -/
abbrev RealROMState := List (List Bool × ℕ) × Bool

/-- Bit-string encoding of `RealROMState`. -/
@[expose] def encRealROMState : RealROMState ↪ List Bool :=
  encProd (encList (encProd encBits encNat)) encBool

/-- Lazy RO lookup/sample helper returning a tag `< q` (via `P.G₀.sampleExp`). -/
@[expose] noncomputable def realLookupOrSample (P : PairingGroupFamily) (n : ℕ) (d : P.G₀.Desc)
    (idWord : List Bool) (cache : List (List Bool × ℕ)) :
    ProbComp (ℕ × List (List Bool × ℕ)) :=
  match cache.find? (fun e => idWord == e.1) with
  | some (_, w) => pure (w, cache)
  | none => (fun w => (w, (idWord, w) :: cache)) <$> P.G₀.sampleExp n d

/-- Real-world combined RO (`false`) and key-extraction (`true`) oracle handler. -/
@[expose] noncomputable def realROHandler (P : PairingGroupFamily) (n : ℕ) (idStar : List Bool)
    (sk : SecretKey P) (req : Bool × List Bool) (st : RealROMState) :
    ProbComp (List Bool × RealROMState) :=
  if req.1 then
    if req.2 == idStar then pure ([], (st.1, true))
    else do
      let (w, c') ← realLookupOrSample P n sk.desc req.2 st.1
      return (skExtract P sk w, (c', st.2))
  else do
    let (w, c') ← realLookupOrSample P n sk.desc req.2 st.1
    return (encNat w, (c', st.2))

/-- Experiment `bit` of selective-ID ROM `IND-sID-CPA` for Sakai–Kasahara IBE. -/
@[expose] noncomputable def skSelectiveROMExperiment (P : PairingGroupFamily)
    (setup : ℕ → PMF P.G₀.Desc) (A : SelectiveROMIBEAdversary) (bit : Bool) (n : ℕ) : Game := do
  let d ← setup n
  let (idStar, st₀) ← ProbComp.eval (A.target n)
  let (pk, sk) ← ProbComp.eval (skKeyGen P n d)
  let (chOut, s₁) ← ProbComp.eval
    ((ProbOracleComp.runState (A.choose n st₀ (encPublicKey P pk))
      (realROHandler P n idStar sk)).run ([], false))
  let ((m₀, m₁), st₁) := chOut
  let (wStar, c₂) ← ProbComp.eval (realLookupOrSample P n d idStar s₁.1)
  let mNat := if bit then m₁ else m₀
  let ct ← ProbComp.eval (skEncrypt P n pk wStar mNat)
  let (b', s₃) ← ProbComp.eval
    ((ProbOracleComp.runState (A.guess n st₁ (encCiphertextWord ct))
      (realROHandler P n idStar sk)).run (c₂, s₁.2))
  return (b' && !s₃.2)

/-- Alias for `skSelectiveROMExperiment`. -/
noncomputable abbrev skSelectiveROMGame (P : PairingGroupFamily)
    (setup : ℕ → PMF P.G₀.Desc) (A : SelectiveROMIBEAdversary) (bit : Bool) (n : ℕ) : Game :=
  skSelectiveROMExperiment P setup A bit n

/-- Selective-ID Random Oracle Model (`IND-sID-CPA`) security for word-level Sakai–Kasahara IBE. -/
@[expose] def SKSelectiveROMSecure (P : PairingGroupFamily)
    (setup : ℕ → PMF P.G₀.Desc) : Prop :=
  ∀ A : SelectiveROMIBEAdversary, A.IsPPT →
    Negligible fun n =>
      Game.advantage (skSelectiveROMGame P setup A false n)
        (skSelectiveROMGame P setup A true n)

/-! ### Direct strict-PPT Decision `ℓ`-BDHI reduction -/

/-- Deterministic simulated RO (`false`) and extraction (`true`) handler using pre-sampled
`(wStar, deltas)` and quotient evaluation from `inp.g₁Powers`. -/
@[expose] def simROHandler (P : PairingGroupFamily) (cap : ℕ) (inp : BDHIInput P)
    (idStar : List Bool) (wStar : ℕ) (deltas f : List ℕ) (deg : ℕ)
    (req : Bool × List Bool) (st : RealROMState) : List Bool × RealROMState :=
  let q := P.G₀.order inp.desc
  if req.1 then
    if req.2 == idStar then ([], (st.1, true))
    else
      match st.1.find? (fun e => req.2 == e.1) with
      | some (_, Δ) =>
        (polyEvalG₀ P.G₀ cap inp.desc inp.g₁Powers (polyDivLinear q Δ f).1, st)
      | none =>
        if st.1.length < deg then
          let Δ := deltas.getD st.1.length 0 % q
          (polyEvalG₀ P.G₀ cap inp.desc inp.g₁Powers (polyDivLinear q Δ f).1,
            ((req.2, Δ) :: st.1, st.2))
        else ([], st)
  else
    if req.2 == idStar then (encNat (wStar % q), st)
    else
      match st.1.find? (fun e => req.2 == e.1) with
      | some (_, Δ) => (encNat ((wStar % q + Δ) % q), st)
      | none =>
        if st.1.length < deg then
          let Δ := deltas.getD st.1.length 0 % q
          (encNat ((wStar % q + Δ) % q), ((req.2, Δ) :: st.1, st.2))
        else ([], st)

/-- Deterministic challenge ciphertext constructed from a Decision `ℓ`-BDHI tuple
`(wWord, candWord)` and polynomial coefficients `f`. -/
@[expose] def bdheChallengeCt (P : PairingGroupFamily) (cap : ℕ) (inp : BDHIInput P)
    (f : List ℕ) (mNat : ℕ) : CiphertextWord :=
  let d := inp.desc
  let mWord := P.GT.smul (d, mNat, P.GT.toFamily.encode d (P.GT.generator d))
  let tailWord := polyEvalG₀ P.G₀ cap d inp.g₁Powers f.tail
  let mask := P.GT.add (d, P.GT.smul (d, f.headD 0, inp.candWord),
    P.pairEncoded (d, tailWord, inp.wWord))
  ⟨inp.wWord, P.GT.add (d, mWord, mask)⟩

/-- Deterministic master public key `pkSim = ⟨d, polyEvalG₀ ... f, α•g₁ - wStar•g₁⟩`. -/
@[expose] def simPublicKey (P : PairingGroupFamily) (cap : ℕ) (inp : BDHIInput P)
    (wStar : ℕ) (f : List ℕ) : PublicKey P :=
  let d := inp.desc
  let q := P.G₀.order d
  let g₁Word := polyEvalG₀ P.G₀ cap d inp.g₁Powers f
  let negW := P.G₁.smul (d, q - wStar % q, P.G₁.toFamily.encode d (P.G₁.generator d))
  ⟨d, g₁Word, P.G₁.add (d, inp.uWord, negW)⟩

/-- Direct uniform strict-PPT Decision `ℓ`-BDHI distinguisher built from `A` and bit `bit`. -/
@[expose] noncomputable def bdhiAdversary (P : PairingGroupFamily) (deg : ℕ → ℕ)
    (bit : Bool) (A : SelectiveROMIBEAdversary) : BDHIAdversary P := fun n inp => do
  let (idStar, st₀) ← A.target n
  let β ← sampleUnitExp P.G₀ n inp.desc
  let wStar ← P.G₀.sampleExp n inp.desc
  let deltas ← OracleComp.replicate (deg n) (P.G₀.sampleExp n inp.desc)
  let d := inp.desc
  let q := P.G₀.order d
  let cap := g₀EncodeBound P.G₀ d
  let f := polyProd q β deltas
  let pkSim := simPublicKey P cap inp wStar f
  if inp.uWord == P.G₁.toFamily.encode d 0 ∨ f.headD 0 % q = 0 ∨
      pkSim.g₁Word == P.G₀.encode d 0 then
    return false
  else
    let (chOut, s₁) ← (ProbOracleComp.runState (A.choose n st₀ (encPublicKey P pkSim))
      (fun req st => pure (simROHandler P cap inp idStar wStar deltas f (deg n) req st))).run
      ([], false)
    let ((m₀, m₁), st₁) := chOut
    let mNat := if bit then m₁ else m₀
    let ct := bdheChallengeCt P cap inp f mNat
    let (b', s₂) ← (ProbOracleComp.runState (A.guess n st₁ (encCiphertextWord ct))
      (fun req st => pure (simROHandler P cap inp idStar wStar deltas f (deg n) req st))).run s₁
    return (b' && !s₂.2)

/-! ### Uniform strict-PPT certificates for `bdhiAdversary` -/

private abbrev BdhiCtx (P : PairingGroupFamily) :=
  ((((ℕ × BDHIInput P) × (List Bool × List Bool)) × ℕ) × ℕ) × List ℕ

private abbrev encBdhiCtx (P : PairingGroupFamily) : BdhiCtx P ↪ List Bool :=
  encProd (encProd (encProd (encProd (encProd encUnary (encBDHIInput P))
    (encProd encBits encBits)) encNat) encNat) (encList encNat)

private abbrev SimRoPar (P : PairingGroupFamily) :=
  BDHIInput P × List Bool × ℕ × List ℕ × List ℕ × ℕ

private abbrev encSimRoPar (P : PairingGroupFamily) : SimRoPar P ↪ List Bool :=
  encProd (encBDHIInput P)
    (encProd encBits (encProd encNat
      (encProd (encList encNat) (encProd (encList encNat) encUnary))))

private theorem computableInPolyTime_listTail_nat :
    ComputableInPolyTime (fun l : List ℕ => l.tail) (encList encNat) (encList encNat) :=
  ((ComputableInPolyTime.dropUnary (encA := encNat)).comp
    (ComputableInPolyTime.id'.prod (ComputableInPolyTime.const (encOut := encUnary) 1))).of_enc_eq
    fun l => congrArg (encList encNat) (by cases l <;> simp)

private theorem computableInPolyTime_listHeadD_nat :
    ComputableInPolyTime (fun l : List ℕ => l.headD 0) (encList encNat) encNat :=
  (ComputableInPolyTime.listGetDWithInput (ComputableInPolyTime.id' (encIn := encList encNat))
    (ComputableInPolyTime.const (encOut := encUnary) 0) 0).of_enc_eq fun l =>
    congrArg encNat (by cases l <;> rfl)

private theorem computableInPolyTime_bdhiInputRaw (P : PairingGroupFamily) :
    ComputableInPolyTime
      (fun x : BDHIInput P => (x.desc, (x.g₁Powers, (x.uWord, (x.wWord, x.candWord)))))
      (encBDHIInput P)
      (encProd P.G₀.encDesc
        (encProd (encList encBits) (encProd encBits (encProd encBits encBits)))) :=
  ComputableInPolyTime.of_eq
    (encIn := encBDHIInput P)
    (encOut := encProd P.G₀.encDesc
      (encProd (encList encBits) (encProd encBits (encProd encBits encBits))))
    fun _ => rfl

private theorem computableInPolyTime_simPublicKey (P : PairingGroupFamily) :
    ComputableInPolyTime (fun x : BdhiCtx P =>
      simPublicKey P (g₀EncodeBound P.G₀ x.1.1.1.1.2.desc) x.1.1.1.1.2 x.1.2
        (polyProd (P.G₀.order x.1.1.1.1.2.desc) x.1.1.2 x.2))
      (encBdhiCtx P) (encPublicKey P) := by
  let encIn := encBdhiCtx P
  have hid := ComputableInPolyTime.id' (encIn := encIn)
  have hraw := (computableInPolyTime_bdhiInputRaw P).comp hid.fst'.fst'.fst'.fst'.snd'
  have hd := hraw.fst'
  have hg₁ := hraw.snd'.fst'
  have hu := hraw.snd'.snd'.fst'
  have hβ := hid.fst'.fst'.snd'
  have hw := hid.fst'.snd'
  have hdel := hid.snd'
  have hq := P.G₀.computableInPolyTime_order_comp hd
  have hcap := (computableInPolyTime_g₀EncodeBound P.G₀).comp hd
  have hf := computableInPolyTime_polyProd.comp (hq.prod (hβ.prod hdel))
  have hg₁Sim := (computableInPolyTime_polyEvalG₀ P.G₀).comp (hd.prod (hcap.prod (hg₁.prod hf)))
  have hnegW := P.G₁.toFamily.computableInPolyTime_smul_comp hd
    (ComputableInPolyTime.binary_sub' hq (ComputableInPolyTime.binary_mod' hw hq))
    (P.G₁.computableInPolyTime_encode_generator hd)
  exact computableInPolyTime_publicKey_mk hd hg₁Sim
    (P.G₁.toFamily.computableInPolyTime_add_comp hd hu hnegW)

private theorem computableInPolyTime_bdheChallengeCt (P : PairingGroupFamily) :
    ComputableInPolyTime
      (fun x : BDHIInput P × List ℕ × ℕ =>
        bdheChallengeCt P (g₀EncodeBound P.G₀ x.1.desc) x.1 x.2.1 x.2.2)
      (encProd (encBDHIInput P) (encProd (encList encNat) encNat)) encCiphertextWord := by
  let encIn := encProd (encBDHIInput P) (encProd (encList encNat) encNat)
  have hid := ComputableInPolyTime.id' (encIn := encIn)
  have hraw := (computableInPolyTime_bdhiInputRaw P).comp hid.fst'
  have hd := hraw.fst'
  have hg₁ := hraw.snd'.fst'
  have hw := hraw.snd'.snd'.snd'.fst'
  have hc := hraw.snd'.snd'.snd'.snd'
  have hf := hid.snd'.fst'
  have hm := hid.snd'.snd'
  have hcap := (computableInPolyTime_g₀EncodeBound P.G₀).comp hd
  have hmW := P.GT.toFamily.computableInPolyTime_smul_comp hd hm
    (P.GT.computableInPolyTime_encode_generator hd)
  have htail := (computableInPolyTime_polyEvalG₀ P.G₀).comp
    (hd.prod (hcap.prod (hg₁.prod (computableInPolyTime_listTail_nat.comp hf))))
  have hc₀ := computableInPolyTime_listHeadD_nat.comp hf
  have hmask := P.GT.toFamily.computableInPolyTime_add_comp hd
    (P.GT.toFamily.computableInPolyTime_smul_comp hd hc₀ hc)
    (P.computableInPolyTime_pairEncoded.comp (hd.prod (htail.prod hw)))
  exact computableInPolyTime_ciphertextWord_mk hw
    (P.GT.toFamily.computableInPolyTime_add_comp hd hmW hmask)

private theorem computableInPolyTime_simROHandler_core (P : PairingGroupFamily) :
    ComputableInPolyTime
      (fun q : SimRoPar P × (Bool × List Bool) × RealROMState =>
        simROHandler P (g₀EncodeBound P.G₀ q.1.1.desc) q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2.1
          q.1.2.2.2.2.1 q.1.2.2.2.2.2 q.2.1 q.2.2)
      (encHandlerCall (encSimRoPar P) encBool encRealROMState)
      (encProd encBits encRealROMState) := by
  let encIn := encHandlerCall (encSimRoPar P) encBool encRealROMState
  have hid := ComputableInPolyTime.id' (encIn := encIn)
  have hpar := hid.fst'
  have hraw := (computableInPolyTime_bdhiInputRaw P).comp hpar.fst'
  have hd := hraw.fst'
  have hg₁ := hraw.snd'.fst'
  have hidStar := hpar.snd'.fst'
  have hw := hpar.snd'.snd'.fst'
  have hdel := hpar.snd'.snd'.snd'.fst'
  have hf := hpar.snd'.snd'.snd'.snd'.fst'
  have hdeg := hpar.snd'.snd'.snd'.snd'.snd'
  have hq := P.G₀.computableInPolyTime_order_comp hd
  have hcap := (computableInPolyTime_g₀EncodeBound P.G₀).comp hd
  have hreq1 := hid.snd'.fst'.fst'
  have hreq2 := hid.snd'.fst'.snd'
  have hst1 : ComputableInPolyTime (fun x : SimRoPar P × (Bool × List Bool) × RealROMState =>
      x.2.2.1) encIn (encList (encProd encBits encNat)) := hid.snd'.snd'.fst'
  have hst2 : ComputableInPolyTime (fun x : SimRoPar P × (Bool × List Bool) × RealROMState =>
      x.2.2.2) encIn encBool := hid.snd'.snd'.snd'
  have hst := hst1.prod hst2
  have hlen := (ComputableInPolyTime.length (encProd encBits encNat)).comp hst1
  have hfound : ComputableInPolyTime (fun x : SimRoPar P × (Bool × List Bool) × RealROMState =>
      x.2.2.1.find? (fun e => x.2.1.2 == e.1))
      encIn (encOption (encProd encBits encNat)) := by fun_prop
  have hΔ_hit := (ComputableInPolyTime.optionGetDWithInput hfound
    (ComputableInPolyTime.const (([] : List Bool), 0))).snd'
  have hΔ_miss := ComputableInPolyTime.binary_mod'
    (ComputableInPolyTime.listGetDWithInput hdel hlen 0) hq
  have hEval {Δ : SimRoPar P × (Bool × List Bool) × RealROMState → ℕ}
      (hΔ : ComputableInPolyTime Δ encIn encNat) :=
    (computableInPolyTime_polyEvalG₀ P.G₀).comp (hd.prod (hcap.prod (hg₁.prod
      ((computableInPolyTime_polyDivLinear.comp (hq.prod (hΔ.prod hf))).fst'))))
  have hwq := ComputableInPolyTime.binary_mod' hw hq
  have hTag {Δ : SimRoPar P × (Bool × List Bool) × RealROMState → ℕ}
      (hΔ : ComputableInPolyTime Δ encIn encNat) :=
    ComputableInPolyTime.binary_mod' (ComputableInPolyTime.binary_add' hwq hΔ) hq
  have hExtHit := (hEval hΔ_hit).prod hst
  have hExtMiss := (ComputableInPolyTime.unary_lt.comp (hlen.prod hdeg)).ite_decide
    ((hEval hΔ_miss).prod (((hreq2.prod hΔ_miss).cons' hst1).prod hst2))
    ((ComputableInPolyTime.const ([] : List Bool)).prod hst)
  have hisSome : ComputableInPolyTime (fun x : SimRoPar P × (Bool × List Bool) × RealROMState =>
      (x.2.2.1.find? (fun e => x.2.1.2 == e.1)).isSome) encIn encBool := by fun_prop
  have hExt := (ComputableInPolyTime.decide_eq' hreq2 hidStar).ite_decide
    ((ComputableInPolyTime.const ([] : List Bool)).prod
      (hst1.prod (ComputableInPolyTime.const true)))
    (hisSome.ite' hExtHit hExtMiss)
  have hRoHit := ((ComputableInPolyTime.encoding_comp (hTag hΔ_hit)).prod hst)
  have hRoMiss := (ComputableInPolyTime.unary_lt.comp (hlen.prod hdeg)).ite_decide
    ((ComputableInPolyTime.encoding_comp (hTag hΔ_miss)).prod
      (((hreq2.prod hΔ_miss).cons' hst1).prod hst2))
    ((ComputableInPolyTime.const ([] : List Bool)).prod hst)
  have hRo := (ComputableInPolyTime.decide_eq' hreq2 hidStar).ite_decide
    ((ComputableInPolyTime.encoding_comp hwq).prod hst)
    (hisSome.ite' hRoHit hRoMiss)
  exact (hreq1.ite' hExt hRo).of_enc_eq fun q => by
    unfold simROHandler
    cases h1 : q.2.1.1 <;> cases hfd : q.2.2.1.find? (fun e => q.2.1.2 == e.1) <;>
      by_cases h2 : q.2.1.2 = q.1.2.1 <;>
      simp [hfd, h2, encRealROMState, encProd_apply, encBool_apply]

private theorem simROHandler_growth (P : PairingGroupFamily) (cap : ℕ) (inp : BDHIInput P)
    (idStar : List Bool) (wStar : ℕ) (deltas f : List ℕ) (degVal : ℕ)
    (req : Bool × List Bool) (st : RealROMState) :
    (encRealROMState (simROHandler P cap inp idStar wStar deltas f degVal req st).2).length ≤
      (encRealROMState st).length +
        (8 * req.2.length + 4 * (encNat (P.G₀.order inp.desc)).length + 16) := by
  rcases st with ⟨cache, flag⟩
  have hq : 0 < P.G₀.order inp.desc := (P.G₀.prime_order inp.desc).pos
  have hmod_le (x : ℕ) : (encNat (x % P.G₀.order inp.desc)).length ≤
      (encNat (P.G₀.order inp.desc)).length := by
    simpa only [encNat_apply, Nat.size_eq_bits_len] using
      Nat.size_le_size (Nat.mod_lt x hq).le
  have hcons (Δ : ℕ) :
      (encRealROMState ((req.2, Δ % P.G₀.order inp.desc) :: cache, flag)).length ≤
        (encRealROMState (cache, flag)).length +
          (8 * req.2.length + 4 * (encNat (P.G₀.order inp.desc)).length + 16) := by
    have hm := hmod_le Δ
    simp only [encRealROMState, length_encProd, encList_cons, List.length_append, length_delimit,
      encBits_apply]
    omega
  have htrue : (encRealROMState (cache, true)).length ≤
      (encRealROMState (cache, flag)).length +
        (8 * req.2.length + 4 * (encNat (P.G₀.order inp.desc)).length + 16) := by
    simp only [encRealROMState, length_encProd, encBool_apply, List.length_singleton]
    omega
  cases h1 : req.1 <;> cases h2 : (req.2 == idStar)
  · simp only [simROHandler, h1, h2, ↓reduceIte, Bool.false_eq_true]
    cases (cache, flag).1.find? (fun e => req.2 == e.1) with
    | none => split_ifs <;> [exact hcons _; exact Nat.le_add_right _ _]
    | some _ => exact Nat.le_add_right _ _
  · simp only [simROHandler, h1, h2, ↓reduceIte, Bool.false_eq_true]
    exact Nat.le_add_right _ _
  · simp only [simROHandler, h1, h2, ↓reduceIte, Bool.false_eq_true]
    cases (cache, flag).1.find? (fun e => req.2 == e.1) with
    | none => split_ifs <;> [exact hcons _; exact Nat.le_add_right _ _]
    | some _ => exact Nat.le_add_right _ _
  · simpa [simROHandler, h1, h2] using htrue

private theorem isPPTOn_simRunStage {β : Type} {output : β ↪ List Bool}
    {prog : ℕ × List Bool × List Bool → WordOracleComp Bool β}
    (P : PairingGroupFamily)
    (hprog : IsOraclePPTOn encSelectiveStageIn output prog)
    {Caller : Type} {encC : Caller ↪ List Bool}
    (prepare : Caller → ℕ × List Bool × List Bool)
    (hprepare : ComputableInPolyTime prepare encC encSelectiveStageIn)
    (parFn : Caller → SimRoPar P)
    (hpar : ComputableInPolyTime parFn encC (encSimRoPar P))
    (initial : Caller → RealROMState)
    (hinitial : ComputableInPolyTime initial encC encRealROMState) :
    IsPPTOn encC (encProd output encRealROMState) (fun a =>
      let p := parFn a
      let cap := g₀EncodeBound P.G₀ p.1.desc
      ((ProbOracleComp.runState (prog (prepare a)) fun req st =>
        pure (simROHandler P cap p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2 req st)).run
        (initial a))) := by
  let handler : Caller → Bool × List Bool → RealROMState → ProbComp (List Bool × RealROMState) :=
    fun a req st =>
      let p := parFn a
      pure (simROHandler P (g₀EncodeBound P.G₀ p.1.desc) p.1 p.2.1 p.2.2.1
        p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2 req st)
  have hhandler : IsPPTOn (encHandlerCall encC encBool encRealROMState)
      (encProd encBits encRealROMState) (fun ⟨caller, req, st⟩ => handler caller req st) := by
    let encH := encHandlerCall encC encBool encRealROMState
    have hid := ComputableInPolyTime.id' (encIn := encH)
    have hcomp := (computableInPolyTime_simROHandler_core P).comp
      ((hpar.comp hid.fst').prod hid.snd')
    exact hcomp.isPPTOn
  let growth (a : Caller) (w : List Bool) : ℕ :=
    8 * w.length + 4 * (encNat (P.G₀.order (parFn a).1.desc)).length + 16
  refine (hprog.run_interpret_preprocess_of_bounded_growth hprepare hhandler hinitial
    (fun _ _ => True) (fun _ => trivial) (growth := growth) ?_ fun a req st _ res hres => ?_)
  · let encG := encProd encC encBits
    have hid := ComputableInPolyTime.id' (encIn := encG)
    have hd := ((computableInPolyTime_bdhiInputRaw P).comp
      (hpar.comp hid.fst').fst').fst'
    have hordLen : ComputableInPolyTime (fun x : Caller × List Bool =>
        (encNat (P.G₀.order (parFn x.1).1.desc)).length) encG encUnary :=
      (ComputableInPolyTime.encoding_length encNat).comp (P.G₀.computableInPolyTime_order_comp hd)
    have hwLen : ComputableInPolyTime (fun x : Caller × List Bool => x.2.length) encG encUnary :=
      (ComputableInPolyTime.length encBool).comp hid.snd'
    exact (((PolyBounded.const 8).mul hwLen.polyBounded).add
      ((PolyBounded.const 4).mul hordLen.polyBounded)).add (.const 16)
  · rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hres
    subst hres
    exact ⟨trivial, simROHandler_growth P _ _ _ _ _ _ _ req st⟩

private theorem isPPTOn_bdhiStageOne (P : PairingGroupFamily) (deg : ℕ → ℕ)
    (hdeg : ComputableInPolyTime deg encUnary encUnary)
    (A : SelectiveROMIBEAdversary) (hA : A.IsPPT) :
    IsPPTOn (encBdhiCtx P) (encProd encSelectiveChooseOut encRealROMState) (fun x =>
      let d := x.1.1.1.1.2.desc; let q := P.G₀.order d; let cap := g₀EncodeBound P.G₀ d
      let f := polyProd q x.1.1.2 x.2
      let pkSim := simPublicKey P cap x.1.1.1.1.2 x.1.2 f
      (ProbOracleComp.runState (A.choose x.1.1.1.1.1 x.1.1.1.2.2 (encPublicKey P pkSim))
        (fun req st => pure (simROHandler P cap x.1.1.1.1.2 x.1.1.1.2.1 x.1.2 x.2 f
          (deg x.1.1.1.1.1) req st))).run ([], false)) := by
  let encIn := encBdhiCtx P
  have hid := ComputableInPolyTime.id' (encIn := encIn)
  have hraw := (computableInPolyTime_bdhiInputRaw P).comp hid.fst'.fst'.fst'.fst'.snd'
  have hd := hraw.fst'
  have hq := P.G₀.computableInPolyTime_order_comp hd
  have hf := computableInPolyTime_polyProd.comp (hq.prod (hid.fst'.fst'.snd'.prod hid.snd'))
  have hpk := (ComputableInPolyTime.of_eq (f := encPublicKey P) (encOut := encBits)
    fun _ => rfl).comp (computableInPolyTime_simPublicKey P)
  have hprep : ComputableInPolyTime (fun x : BdhiCtx P =>
      (x.1.1.1.1.1, (x.1.1.1.2.2, encPublicKey P (simPublicKey P (g₀EncodeBound P.G₀
        x.1.1.1.1.2.desc) x.1.1.1.1.2 x.1.2 (polyProd (P.G₀.order x.1.1.1.1.2.desc)
          x.1.1.2 x.2))))) encIn encSelectiveStageIn :=
    hid.fst'.fst'.fst'.fst'.fst'.prod (hid.fst'.fst'.fst'.snd'.snd'.prod hpk)
  have hpar : ComputableInPolyTime (fun x : BdhiCtx P =>
      ((x.1.1.1.1.2, (x.1.1.1.2.1, (x.1.2, (x.2,
        (polyProd (P.G₀.order x.1.1.1.1.2.desc) x.1.1.2 x.2, deg x.1.1.1.1.1))))) : SimRoPar P))
      encIn (encSimRoPar P) :=
    hid.fst'.fst'.fst'.fst'.snd'.prod (hid.fst'.fst'.fst'.snd'.fst'.prod
      (hid.fst'.snd'.prod (hid.snd'.prod (hf.prod (hdeg.comp hid.fst'.fst'.fst'.fst'.fst')))))
  have hinit : ComputableInPolyTime (fun _ : BdhiCtx P => (([] : List (List Bool × ℕ)), false))
      encIn encRealROMState :=
    (ComputableInPolyTime.const []).prod (ComputableInPolyTime.const false)
  exact isPPTOn_simRunStage P hA.choose _ hprep _ hpar _ hinit

private theorem isPPTOn_bdhiStageTwo (P : PairingGroupFamily) (deg : ℕ → ℕ)
    (hdeg : ComputableInPolyTime deg encUnary encUnary) (bit : Bool)
    (A : SelectiveROMIBEAdversary) (hA : A.IsPPT) :
    IsPPTOn (encProd (encBdhiCtx P) (encProd encSelectiveChooseOut encRealROMState))
      (encProd encBool encRealROMState) (fun q =>
        let x := q.1; let chOut := q.2.1; let s₁ := q.2.2
        let d := x.1.1.1.1.2.desc; let cap := g₀EncodeBound P.G₀ d
        let f := polyProd (P.G₀.order d) x.1.1.2 x.2
        let mNat := if bit then chOut.1.2 else chOut.1.1
        let ct := bdheChallengeCt P cap x.1.1.1.1.2 f mNat
        (ProbOracleComp.runState (A.guess x.1.1.1.1.1 chOut.2 (encCiphertextWord ct))
          (fun req st => pure (simROHandler P cap x.1.1.1.1.2 x.1.1.1.2.1 x.1.2 x.2 f
            (deg x.1.1.1.1.1) req st))).run s₁) := by
  let encIn := encProd (encBdhiCtx P) (encProd encSelectiveChooseOut encRealROMState)
  have hid := ComputableInPolyTime.id' (encIn := encIn)
  have hx := hid.fst'
  have hch := hid.snd'.fst'
  have hraw := (computableInPolyTime_bdhiInputRaw P).comp hx.fst'.fst'.fst'.fst'.snd'
  have hq := P.G₀.computableInPolyTime_order_comp hraw.fst'
  have hf := computableInPolyTime_polyProd.comp (hq.prod (hx.fst'.fst'.snd'.prod hx.snd'))
  have hmNat : ComputableInPolyTime (fun q : BdhiCtx P × ((ℕ × ℕ) × List Bool) × RealROMState =>
      if bit then q.2.1.1.2 else q.2.1.1.1) encIn encNat := by
    cases bit <;> [exact hch.fst'.fst'; exact hch.fst'.snd']
  have hct := (ComputableInPolyTime.of_eq (f := encCiphertextWord) (encOut := encBits)
    fun _ => rfl).comp ((computableInPolyTime_bdheChallengeCt P).comp
      (hx.fst'.fst'.fst'.fst'.snd'.prod (hf.prod hmNat)))
  have hprep : ComputableInPolyTime (fun q : BdhiCtx P × ((ℕ × ℕ) × List Bool) × RealROMState =>
      (q.1.1.1.1.1.1, (q.2.1.2, encCiphertextWord (bdheChallengeCt P
        (g₀EncodeBound P.G₀ q.1.1.1.1.1.2.desc) q.1.1.1.1.1.2
        (polyProd (P.G₀.order q.1.1.1.1.1.2.desc) q.1.1.1.2 q.1.2)
        (if bit then q.2.1.1.2 else q.2.1.1.1))))) encIn encSelectiveStageIn :=
    hx.fst'.fst'.fst'.fst'.fst'.prod (hch.snd'.prod hct)
  have hpar : ComputableInPolyTime (fun q : BdhiCtx P × ((ℕ × ℕ) × List Bool) × RealROMState =>
      ((q.1.1.1.1.1.2, (q.1.1.1.1.2.1, (q.1.1.2, (q.1.2,
        (polyProd (P.G₀.order q.1.1.1.1.1.2.desc) q.1.1.1.2 q.1.2, deg q.1.1.1.1.1.1))))) :
        SimRoPar P)) encIn (encSimRoPar P) :=
    hx.fst'.fst'.fst'.fst'.snd'.prod (hx.fst'.fst'.fst'.snd'.fst'.prod
      (hx.fst'.snd'.prod (hx.snd'.prod (hf.prod (hdeg.comp hx.fst'.fst'.fst'.fst'.fst')))))
  exact isPPTOn_simRunStage P hA.guess _ hprep _ hpar _ hid.snd'.snd'

private theorem isPPTOn_bdhiGuard (P : PairingGroupFamily) :
    ComputableInPolyTime (fun x : BdhiCtx P =>
      let d := x.1.1.1.1.2.desc; let q := P.G₀.order d; let cap := g₀EncodeBound P.G₀ d
      let f := polyProd q x.1.1.2 x.2; let pkSim := simPublicKey P cap x.1.1.1.1.2 x.1.2 f
      x.1.1.1.1.2.uWord == P.G₁.toFamily.encode d 0 || decide (f.headD 0 % q = 0) ||
        pkSim.g₁Word == P.G₀.encode d 0) (encBdhiCtx P) encBool := by
  let encIn := encBdhiCtx P
  have hid := ComputableInPolyTime.id' (encIn := encIn)
  have hraw := (computableInPolyTime_bdhiInputRaw P).comp hid.fst'.fst'.fst'.fst'.snd'
  have hd := hraw.fst'
  have hq := P.G₀.computableInPolyTime_order_comp hd
  have hf := computableInPolyTime_polyProd.comp (hq.prod (hid.fst'.fst'.snd'.prod hid.snd'))
  have hpk := computableInPolyTime_simPublicKey P
  have hcond1 := ComputableInPolyTime.beq hraw.snd'.snd'.fst'
    (P.G₁.computableInPolyTime_encode_zero hd)
  have hc₀ := ComputableInPolyTime.binary_mod'
    (computableInPolyTime_listHeadD_nat.comp hf) hq
  have hcond2 := ComputableInPolyTime.decide_eq' hc₀ (ComputableInPolyTime.const 0)
  have hpkG₁ : ComputableInPolyTime (fun x : BdhiCtx P =>
      (simPublicKey P (g₀EncodeBound P.G₀ x.1.1.1.1.2.desc) x.1.1.1.1.2 x.1.2
        (polyProd (P.G₀.order x.1.1.1.1.2.desc) x.1.1.2 x.2)).g₁Word) encIn encBits :=
    ((ComputableInPolyTime.fst encBits encBits).comp
      ((ComputableInPolyTime.snd P.G₀.encDesc _).comp
        ((ComputableInPolyTime.of_eq
          (f := fun pk : PublicKey P => (pk.desc, (pk.g₁Word, pk.pkWord)))
          (encIn := encPublicKey P) (encOut := encProd P.G₀.encDesc (encProd encBits encBits))
          fun _ => rfl).comp hpk)))
  have hcond3 := ComputableInPolyTime.beq hpkG₁ (P.G₀.computableInPolyTime_encode_zero hd)
  exact (ComputableInPolyTime.bool_or.comp
    (hcond1.prod (ComputableInPolyTime.bool_or.comp (hcond2.prod hcond3)))).of_enc_eq
    fun _ => by simp only [Function.comp_apply, Bool.or_assoc]

private theorem isPPTOn_bdhiTail (P : PairingGroupFamily) (deg : ℕ → ℕ)
    (hdeg : ComputableInPolyTime deg encUnary encUnary) (bit : Bool)
    (A : SelectiveROMIBEAdversary) (hA : A.IsPPT) :
    IsPPTOn (encBdhiCtx P) encBool (fun x =>
      let n := x.1.1.1.1.1; let inp := x.1.1.1.1.2
      let idStar := x.1.1.1.2.1; let st₀ := x.1.1.1.2.2
      let β := x.1.1.2; let wStar := x.1.2; let deltas := x.2
      let d := inp.desc; let q := P.G₀.order d; let cap := g₀EncodeBound P.G₀ d
      let f := polyProd q β deltas; let pkSim := simPublicKey P cap inp wStar f
      if inp.uWord == P.G₁.toFamily.encode d 0 ∨ f.headD 0 % q = 0 ∨
          pkSim.g₁Word == P.G₀.encode d 0 then return false
      else do
        let (chOut, s₁) ← (ProbOracleComp.runState (A.choose n st₀ (encPublicKey P pkSim))
          (fun req st => pure (simROHandler P cap inp idStar wStar deltas f (deg n) req st))).run
          ([], false)
        let ((m₀, m₁), st₁) := chOut
        let mNat := if bit then m₁ else m₀
        let ct := bdheChallengeCt P cap inp f mNat
        let (b', s₂) ← (ProbOracleComp.runState (A.guess n st₁ (encCiphertextWord ct))
          (fun req st => pure (simROHandler P cap inp idStar wStar deltas f (deg n) req st))).run s₁
        return (b' && !s₂.2)) := by
  have hret : IsPPTOn (encProd (encProd (encBdhiCtx P)
      (encProd encSelectiveChooseOut encRealROMState)) (encProd encBool encRealROMState))
      encBool (fun p => return (p.2.1 && !p.2.2.2)) := by
    let encR := encProd (encProd (encBdhiCtx P) (encProd encSelectiveChooseOut encRealROMState))
      (encProd encBool encRealROMState)
    have hidR := ComputableInPolyTime.id' (encIn := encR)
    exact (ComputableInPolyTime.bool_and.comp
      (hidR.snd'.fst'.prod (ComputableInPolyTime.bool_not.comp hidR.snd'.snd'.snd'))).isPPTOn
  have hrun : IsPPTOn (encBdhiCtx P) encBool (fun x => do
      let d := x.1.1.1.1.2.desc; let q := P.G₀.order d; let cap := g₀EncodeBound P.G₀ d
      let f := polyProd q x.1.1.2 x.2
      let pkSim := simPublicKey P cap x.1.1.1.1.2 x.1.2 f
      let (chOut, s₁) ← (ProbOracleComp.runState
        (A.choose x.1.1.1.1.1 x.1.1.1.2.2 (encPublicKey P pkSim))
        (fun req st => pure (simROHandler P cap x.1.1.1.1.2 x.1.1.1.2.1 x.1.2 x.2 f
          (deg x.1.1.1.1.1) req st))).run ([], false)
      let ((m₀, m₁), st₁) := chOut
      let mNat := if bit then m₁ else m₀
      let ct := bdheChallengeCt P cap x.1.1.1.1.2 f mNat
      let (b', s₂) ← (ProbOracleComp.runState (A.guess x.1.1.1.1.1 st₁ (encCiphertextWord ct))
        (fun req st => pure (simROHandler P cap x.1.1.1.1.2 x.1.1.1.2.1 x.1.2 x.2 f
          (deg x.1.1.1.1.1) req st))).run s₁
      return (b' && !s₂.2)) :=
    IsPPTOn.bind_with (isPPTOn_bdhiStageOne P deg hdeg A hA)
      (IsPPTOn.bind_with (isPPTOn_bdhiStageTwo P deg hdeg bit A hA) hret)
  have hfalseBranch : IsPPTOn (encBdhiCtx P) encBool (fun _ => pure false) :=
    (ComputableInPolyTime.const (encIn := encBdhiCtx P) false).isPPTOn
  exact (hfalseBranch.cond (isPPTOn_bdhiGuard P) hrun).congr fun x => by
    dsimp only
    by_cases h : x.1.1.1.1.2.uWord == P.G₁.toFamily.encode x.1.1.1.1.2.desc 0 ∨
        (polyProd (P.G₀.order x.1.1.1.1.2.desc) x.1.1.2 x.2).headD 0 %
          P.G₀.order x.1.1.1.1.2.desc = 0 ∨
        (simPublicKey P (g₀EncodeBound P.G₀ x.1.1.1.1.2.desc) x.1.1.1.1.2 x.1.2
          (polyProd (P.G₀.order x.1.1.1.1.2.desc) x.1.1.2 x.2)).g₁Word ==
            P.G₀.encode x.1.1.1.1.2.desc 0
    · have htrue : (x.1.1.1.1.2.uWord == P.G₁.toFamily.encode x.1.1.1.1.2.desc 0 ||
          decide ((polyProd (P.G₀.order x.1.1.1.1.2.desc) x.1.1.2 x.2).headD 0 %
            P.G₀.order x.1.1.1.1.2.desc = 0) ||
          (simPublicKey P (g₀EncodeBound P.G₀ x.1.1.1.1.2.desc) x.1.1.1.1.2 x.1.2
            (polyProd (P.G₀.order x.1.1.1.1.2.desc) x.1.1.2 x.2)).g₁Word ==
              P.G₀.encode x.1.1.1.1.2.desc 0) = true := by
        simpa [Bool.or_eq_true, decide_eq_true_eq, or_assoc] using h
      simp only [h, ↓reduceIte, htrue]
    · have hfalse : (x.1.1.1.1.2.uWord == P.G₁.toFamily.encode x.1.1.1.1.2.desc 0 ||
          decide ((polyProd (P.G₀.order x.1.1.1.1.2.desc) x.1.1.2 x.2).headD 0 %
            P.G₀.order x.1.1.1.1.2.desc = 0) ||
          (simPublicKey P (g₀EncodeBound P.G₀ x.1.1.1.1.2.desc) x.1.1.1.1.2 x.1.2
            (polyProd (P.G₀.order x.1.1.1.1.2.desc) x.1.1.2 x.2)).g₁Word ==
              P.G₀.encode x.1.1.1.1.2.desc 0) = false := by
        simpa [Bool.or_eq_true, decide_eq_true_eq, and_assoc] using h
      simp only [h, ↓reduceIte, hfalse, Bool.false_eq_true]

/-- The reduction `bdhiAdversary` is uniform strict-PPT whenever `deg` is computable in
polynomial time and `A` is uniform strict-(oracle)-PPT. -/
theorem isPPT_bdhiAdversary (P : PairingGroupFamily) (deg : ℕ → ℕ)
    (hdeg : ComputableInPolyTime deg encUnary encUnary) (bit : Bool)
    (A : SelectiveROMIBEAdversary) (hA : A.IsPPT) :
    (bdhiAdversary P deg bit A).IsPPT := by
  let enc0 := encProd encUnary (encBDHIInput P)
  have hid0 := ComputableInPolyTime.id' (encIn := enc0)
  have htarget := hA.target.preprocess hid0.fst'
  let enc1 := encProd enc0 (encProd encBits encBits)
  have hid1 := ComputableInPolyTime.id' (encIn := enc1)
  have hβ := isPPTOn_sampleUnitExp P.G₀ hid1.fst'.fst'
    ((computableInPolyTime_bdhiInputRaw P).comp hid1.fst'.snd').fst'
  let enc2 := encProd enc1 encNat
  have hid2 := ComputableInPolyTime.id' (encIn := enc2)
  have hw := P.G₀.isPPTOn_sampleExp hid2.fst'.fst'.fst'
    ((computableInPolyTime_bdhiInputRaw P).comp hid2.fst'.fst'.snd').fst'
  let enc3 := encProd enc2 encNat
  have hid3 := ComputableInPolyTime.id' (encIn := enc3)
  have hdeltas := IsPPTOn.replicate
    (P.G₀.isPPTOn_sampleExp hid3.fst'.fst'.fst'.fst'
      ((computableInPolyTime_bdhiInputRaw P).comp hid3.fst'.fst'.fst'.snd').fst')
    (hdeg.comp hid3.fst'.fst'.fst'.fst')
  unfold BDHIAdversary.IsPPT bdhiAdversary
  exact IsPPTOn.bind_with htarget
    (IsPPTOn.bind_with hβ (IsPPTOn.bind_with hw
      (IsPPTOn.bind_with hdeltas (isPPTOn_bdhiTail P deg hdeg bit A hA))))

/-! ### Algebraic lemmas for BDHI polynomial simulation -/

private theorem polyEvalZMod_zero_eq (q : ℕ) (cs : List ℕ) :
    polyEvalZMod q cs 0 = (cs.headD 0 : ZMod q) := by
  cases cs <;> simp

private theorem polyEvalZMod_head_add_mul_tail (q : ℕ) (cs : List ℕ) (x : ZMod q) :
    polyEvalZMod q cs x = (cs.headD 0 : ZMod q) + x * polyEvalZMod q cs.tail x := by
  cases cs <;> simp

private theorem polyDivLinear_rem_zmod_eq_zero {q β Δ : ℕ} (hq : 0 < q) (deltas : List ℕ)
    (hmem : ∃ m ∈ deltas, (m : ZMod q) = (Δ : ZMod q)) :
    ((polyDivLinear q Δ (polyProd q β deltas)).2 : ZMod q) = 0 := by
  have hev1 := polyEvalZMod_polyDivLinear (m := Δ) hq (polyProd q β deltas) (-(Δ : ZMod q))
  have hev2 := polyEvalZMod_polyProd (β := β) hq deltas (-(Δ : ZMod q))
  rw [neg_add_cancel, zero_mul, zero_add] at hev1
  rcases hmem with ⟨m, hm, hmEq⟩
  have hprod : (List.map (fun m' : ℕ => -(Δ : ZMod q) + (m' : ZMod q)) deltas).prod = 0 :=
    List.prod_eq_zero (List.mem_map.mpr ⟨m, hm, by rw [hmEq, neg_add_cancel]⟩)
  rw [← hev1, hev2, hprod, mul_zero]

private theorem polyEvalG₀_polyProd_eq (P : PairingGroupFamily) (d : P.G₀.Desc) (degVal β : ℕ)
    (α : ZMod (P.G₀.order d)) (deltas : List ℕ) (hlen : deltas.length ≤ degVal) :
    polyEvalG₀ P.G₀ (g₀EncodeBound P.G₀ d) d (bdhiPowers P d degVal α)
      (polyProd (P.G₀.order d) β deltas) =
      P.G₀.encode d (polyEvalZMod (P.G₀.order d) (polyProd (P.G₀.order d) β deltas) α •
        P.G₀.generator d) := by
  have hq : 0 < P.G₀.order d := (P.G₀.prime_order d).pos
  refine polyEvalG₀_powers P.G₀ _ d (length_encode_le_g₀EncodeBound P.G₀ d) _ α _ _
    fun i hi => getD_bdhiPowers P d degVal α ?_
  have hlen' := polyProd_length_le (β := β) hq deltas
  omega

private theorem polyEvalG₀_polyDivLinear_eq (P : PairingGroupFamily) (d : P.G₀.Desc)
    (degVal β Δ : ℕ) (α : ZMod (P.G₀.order d)) (deltas : List ℕ) (hlen : deltas.length ≤ degVal)
    (hmem : ∃ m ∈ deltas, (m : ZMod (P.G₀.order d)) = (Δ : ZMod (P.G₀.order d)))
    (hne : α + (Δ : ZMod (P.G₀.order d)) ≠ 0) :
    let q := P.G₀.order d
    let f := polyProd q β deltas
    polyEvalG₀ P.G₀ (g₀EncodeBound P.G₀ d) d (bdhiPowers P d degVal α) (polyDivLinear q Δ f).1 =
      P.G₀.encode d (((α + (Δ : ZMod q))⁻¹ * polyEvalZMod q f α) • P.G₀.generator d) := by
  have hq : 0 < P.G₀.order d := (P.G₀.prime_order d).pos
  have hpow : polyEvalG₀ P.G₀ (g₀EncodeBound P.G₀ d) d (bdhiPowers P d degVal α)
      (polyDivLinear (P.G₀.order d) Δ (polyProd (P.G₀.order d) β deltas)).1 =
      P.G₀.encode d (polyEvalZMod (P.G₀.order d)
        (polyDivLinear (P.G₀.order d) Δ (polyProd (P.G₀.order d) β deltas)).1 α •
        P.G₀.generator d) := by
    refine polyEvalG₀_powers P.G₀ _ d (length_encode_le_g₀EncodeBound P.G₀ d) _ α _ _
      fun i hi => getD_bdhiPowers P d degVal α ?_
    have hq1 := polyDivLinear_quot_length_le (m := Δ) hq (polyProd (P.G₀.order d) β deltas)
    have hq2 := polyProd_length_le (β := β) hq deltas
    have hneNil : polyProd (P.G₀.order d) β deltas ≠ [] := polyProd_ne_nil hq deltas
    have hlen_pos : 0 < (polyProd (P.G₀.order d) β deltas).length :=
      List.length_pos_iff_ne_nil.mpr hneNil
    omega
  dsimp only
  rw [hpow]
  congr 2
  have hev := polyEvalZMod_polyDivLinear (m := Δ) hq (polyProd (P.G₀.order d) β deltas) α
  have hrem := polyDivLinear_rem_zmod_eq_zero (β := β) hq deltas hmem
  rw [hrem, add_zero] at hev
  rw [hev, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]

private theorem simPublicKey_eq (P : PairingGroupFamily) (d : P.G₀.Desc) (degVal β : ℕ)
    (α wStar r : ZMod (P.G₀.order d)) (candWord : List Bool) (deltas : List ℕ)
    (hlen : deltas.length ≤ degVal) :
    let inp : BDHIInput P := ⟨d, bdhiPowers P d degVal α,
      P.G₁.encode d (α • P.G₁.generator d), P.G₁.encode d (r • P.G₁.generator d), candWord⟩
    let q := P.G₀.order d
    let f := polyProd q β deltas
    simPublicKey P (g₀EncodeBound P.G₀ d) inp wStar.val f =
      ⟨d, P.G₀.encode d (polyEvalZMod q f α • P.G₀.generator d),
        P.G₁.encode d ((α - wStar) • P.G₁.generator d)⟩ := by
  have hwlt : wStar.val < P.G₀.order d := ZMod.val_lt wStar
  dsimp only [simPublicKey]
  congr 1
  · exact polyEvalG₀_polyProd_eq P d degVal β α deltas hlen
  · simp only [P.G₁.smul_encode, P.G₁.add_encode, Nat.mod_eq_of_lt hwlt,
      Nat.cast_sub hwlt.le, ZMod.natCast_self, ZMod.natCast_zmod_val, zero_sub]
    rw [← add_smul, sub_eq_add_neg]

private theorem bdheChallengeCt_eq (P : PairingGroupFamily) (d : P.G₀.Desc) (degVal β mNat : ℕ)
    (α r cand : ZMod (P.G₀.order d)) (deltas : List ℕ) (hlen : deltas.length ≤ degVal) :
    let inp : BDHIInput P := ⟨d, bdhiPowers P d degVal α,
      P.G₁.encode d (α • P.G₁.generator d), P.G₁.encode d (r • P.G₁.generator d),
      P.GT.encode d (cand • P.GT.generator d)⟩
    let q := P.G₀.order d
    let f := polyProd q β deltas
    bdheChallengeCt P (g₀EncodeBound P.G₀ d) inp f mNat =
      ⟨P.G₁.encode d (r • P.G₁.generator d),
        P.GT.encode d (((mNat : ZMod q) + (f.headD 0 : ZMod q) * cand +
          r * polyEvalZMod q f.tail α) • P.GT.generator d)⟩ := by
  have hq : 0 < P.G₀.order d := (P.G₀.prime_order d).pos
  have htailPow : polyEvalG₀ P.G₀ (g₀EncodeBound P.G₀ d) d (bdhiPowers P d degVal α)
      (polyProd (P.G₀.order d) β deltas).tail =
      P.G₀.encode d (polyEvalZMod (P.G₀.order d) (polyProd (P.G₀.order d) β deltas).tail α •
        P.G₀.generator d) := by
    refine polyEvalG₀_powers P.G₀ _ d (length_encode_le_g₀EncodeBound P.G₀ d) _ α _ _
      fun i hi => getD_bdhiPowers P d degVal α ?_
    have h1 : (polyProd (P.G₀.order d) β deltas).tail.length =
        (polyProd (P.G₀.order d) β deltas).length - 1 := List.length_tail
    have h2 := polyProd_length_le (β := β) hq deltas
    omega
  unfold bdheChallengeCt
  dsimp only
  rw [htailPow, P.pairEncoded_encode, P.pair_smul_smul, P.pair_generator]
  simp only [P.GT.smul_encode, P.GT.add_encode, smul_smul]
  congr 2
  rw [← add_smul, ← add_smul]
  congr 1
  ring

private theorem bad_guard_iff (P : PairingGroupFamily) (d : P.G₀.Desc) (degVal : ℕ)
    (uβ : (ZMod (P.G₀.order d))ˣ) (α wStar r cand : ZMod (P.G₀.order d))
    (deltas : List ℕ) (hlen : deltas.length ≤ degVal) :
    let q := P.G₀.order d
    have : Fact q.Prime := ⟨P.G₀.prime_order d⟩
    let inp : BDHIInput P := ⟨d, bdhiPowers P d degVal α,
      P.G₁.encode d (α • P.G₁.generator d), P.G₁.encode d (r • P.G₁.generator d),
      P.GT.encode d (cand • P.GT.generator d)⟩
    let f := polyProd q (uβ : ZMod q).val deltas
    let pkSim := simPublicKey P (g₀EncodeBound P.G₀ d) inp wStar.val f
    (inp.uWord == P.G₁.toFamily.encode d 0 ∨ f.headD 0 % q = 0 ∨
        pkSim.g₁Word == P.G₀.encode d 0) ↔
      (α = 0 ∨ (∃ m ∈ deltas, (m : ZMod q) = 0) ∨ (∃ m ∈ deltas, α + (m : ZMod q) = 0)) := by
  have : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  have hq : 0 < P.G₀.order d := (P.G₀.prime_order d).pos
  have hpk := simPublicKey_eq P d degVal (uβ : ZMod (P.G₀.order d)).val α wStar r
    (P.GT.encode d (cand • P.GT.generator d)) deltas hlen
  dsimp only at hpk ⊢
  have hc1 : ((P.G₁.encode d (α • P.G₁.generator d) == P.G₁.toFamily.encode d 0) = true) ↔
      α = 0 := by
    have h0 : P.G₁.toFamily.encode d 0 = P.G₁.encode d ((0 : ZMod (P.G₀.order d)) •
        P.G₁.generator d) := by rw [zero_smul]
    rw [beq_iff_eq, h0, (P.G₁.toFamily.encode_injective d).eq_iff,
      (P.G₁.toFamily.smul_generator_injective d).eq_iff]
  have hc2 : (polyProd (P.G₀.order d) (uβ : ZMod (P.G₀.order d)).val deltas).headD 0 %
      P.G₀.order d = 0 ↔ ∃ m ∈ deltas, (m : ZMod (P.G₀.order d)) = 0 := by
    rw [← Nat.dvd_iff_mod_eq_zero, ← ZMod.natCast_eq_zero_iff, ← polyEvalZMod_zero_eq,
      polyEvalZMod_polyProd hq, ZMod.natCast_zmod_val, mul_eq_zero,
      or_iff_right uβ.ne_zero, List.prod_eq_zero_iff]
    simp
  have hc3 : ((simPublicKey P (g₀EncodeBound P.G₀ d)
        ⟨d, bdhiPowers P d degVal α, P.G₁.encode d (α • P.G₁.generator d),
          P.G₁.encode d (r • P.G₁.generator d), P.GT.encode d (cand • P.GT.generator d)⟩
        wStar.val (polyProd (P.G₀.order d) (uβ : ZMod (P.G₀.order d)).val deltas)).g₁Word ==
      P.G₀.encode d 0) = true ↔ ∃ m ∈ deltas, α + (m : ZMod (P.G₀.order d)) = 0 := by
    rw [hpk, beq_iff_eq]
    have h0 : P.G₀.encode d 0 = P.G₀.encode d ((0 : ZMod (P.G₀.order d)) • P.G₀.generator d) := by
      rw [zero_smul]
    rw [h0, (P.G₀.encode_injective d).eq_iff, (P.G₀.smul_generator_injective d).eq_iff,
      polyEvalZMod_polyProd hq, ZMod.natCast_zmod_val, mul_eq_zero, or_iff_right uβ.ne_zero,
      List.prod_eq_zero_iff]
    simp
  simp only [hc1, hc2, hc3]

/-! ### Random-game hiding (`bdhiRandomGame false = bdhiRandomGame true`) -/

private theorem bdhiAdversary_eval_z (P : PairingGroupFamily) (deg : ℕ → ℕ)
    (A : SelectiveROMIBEAdversary) (n : ℕ) (d : P.G₀.Desc)
    (α r z : ZMod (P.G₀.order d)) (b : Bool) :
    ProbComp.eval (bdhiAdversary P deg b A n ⟨d, bdhiPowers P d (deg n) α,
      P.G₁.encode d (α • P.G₁.generator d), P.G₁.encode d (r • P.G₁.generator d),
      P.GT.encode d (z • P.GT.generator d)⟩) =
    (ProbComp.eval (A.target n)).bind fun idSt =>
      (ProbComp.eval (sampleUnitExp P.G₀ n d)).bind fun β =>
      (ProbComp.eval (P.G₀.sampleExp n d)).bind fun wStar =>
      (ProbComp.eval (OracleComp.replicate (deg n) (P.G₀.sampleExp n d))).bind fun deltas =>
        let cap := g₀EncodeBound P.G₀ d
        let f := polyProd (P.G₀.order d) β deltas
        let inp₀ : BDHIInput P := ⟨d, bdhiPowers P d (deg n) α,
          P.G₁.encode d (α • P.G₁.generator d), P.G₁.encode d (r • P.G₁.generator d), []⟩
        let pkSim := simPublicKey P cap inp₀ wStar f
        if inp₀.uWord == P.G₁.toFamily.encode d 0 ∨ f.headD 0 % P.G₀.order d = 0 ∨
            pkSim.g₁Word == P.G₀.encode d 0 then PMF.pure false
        else
          (ProbComp.eval ((ProbOracleComp.runState
            (A.choose n idSt.2 (encPublicKey P pkSim))
            (fun req st => pure (simROHandler P cap inp₀ idSt.1 wStar deltas f
              (deg n) req st))).run ([], false))).bind fun (chOut, s₁) =>
            let inp : BDHIInput P := ⟨d, bdhiPowers P d (deg n) α,
              P.G₁.encode d (α • P.G₁.generator d), P.G₁.encode d (r • P.G₁.generator d),
              P.GT.encode d (z • P.GT.generator d)⟩
            let mNat := if b then chOut.1.2 else chOut.1.1
            let ct := bdheChallengeCt P cap inp f mNat
            (ProbComp.eval ((ProbOracleComp.runState
              (A.guess n chOut.2 (encCiphertextWord ct))
              (fun req st => pure (simROHandler P cap inp₀ idSt.1 wStar deltas f
                (deg n) req st))).run s₁)).bind fun (b', s₂) =>
              PMF.pure (b' && !s₂.2) := by
  have hite (c : Prop) [Decidable c] (x y : ProbComp Bool) :
      ProbComp.eval (if c then x else y) = if c then ProbComp.eval x else ProbComp.eval y := by
    split_ifs <;> rfl
  unfold bdhiAdversary
  simp only [hite, ProbComp.eval_bind, ProbComp.eval_pure, ProbOracleComp.eval_runState]
  rfl

private theorem bdhiRandomGame_comm_z (P : PairingGroupFamily) (deg : ℕ → ℕ)
    (A : SelectiveROMIBEAdversary) (n : ℕ) (d : P.G₀.Desc)
    (α r : ZMod (P.G₀.order d)) (b : Bool) :
    ((PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun z =>
      ProbComp.eval (bdhiAdversary P deg b A n ⟨d, bdhiPowers P d (deg n) α,
        P.G₁.encode d (α • P.G₁.generator d), P.G₁.encode d (r • P.G₁.generator d),
        P.GT.encode d (z • P.GT.generator d)⟩)) =
    ((ProbComp.eval (A.target n)).bind fun idSt =>
      (ProbComp.eval (sampleUnitExp P.G₀ n d)).bind fun β =>
      (ProbComp.eval (P.G₀.sampleExp n d)).bind fun wStar =>
      (ProbComp.eval (OracleComp.replicate (deg n) (P.G₀.sampleExp n d))).bind fun deltas =>
        let cap := g₀EncodeBound P.G₀ d
        let f := polyProd (P.G₀.order d) β deltas
        let inp₀ : BDHIInput P := ⟨d, bdhiPowers P d (deg n) α,
          P.G₁.encode d (α • P.G₁.generator d), P.G₁.encode d (r • P.G₁.generator d), []⟩
        let pkSim := simPublicKey P cap inp₀ wStar f
        if inp₀.uWord == P.G₁.toFamily.encode d 0 ∨ f.headD 0 % P.G₀.order d = 0 ∨
            pkSim.g₁Word == P.G₀.encode d 0 then PMF.pure false
        else
          (ProbComp.eval ((ProbOracleComp.runState
            (A.choose n idSt.2 (encPublicKey P pkSim))
            (fun req st => pure (simROHandler P cap inp₀ idSt.1 wStar deltas f
              (deg n) req st))).run ([], false))).bind fun (chOut, s₁) =>
          (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun z =>
            let inp : BDHIInput P := ⟨d, bdhiPowers P d (deg n) α,
              P.G₁.encode d (α • P.G₁.generator d), P.G₁.encode d (r • P.G₁.generator d),
              P.GT.encode d (z • P.GT.generator d)⟩
            let mNat := if b then chOut.1.2 else chOut.1.1
            let ct := bdheChallengeCt P cap inp f mNat
            (ProbComp.eval ((ProbOracleComp.runState
              (A.guess n chOut.2 (encCiphertextWord ct))
              (fun req st => pure (simROHandler P cap inp₀ idSt.1 wStar deltas f
                (deg n) req st))).run s₁)).bind fun (b', s₂) =>
              PMF.pure (b' && !s₂.2)) := by
  simp_rw [bdhiAdversary_eval_z]
  rw [PMF.bind_comm (PMF.uniformOfFintype (ZMod (P.G₀.order d)))]
  refine PMF.bind_congr_on_support _ _ _ fun idSt _ => ?_
  rw [PMF.bind_comm (PMF.uniformOfFintype (ZMod (P.G₀.order d)))]
  refine PMF.bind_congr_on_support _ _ _ fun β _ => ?_
  rw [PMF.bind_comm (PMF.uniformOfFintype (ZMod (P.G₀.order d)))]
  refine PMF.bind_congr_on_support _ _ _ fun wStar _ => ?_
  rw [PMF.bind_comm (PMF.uniformOfFintype (ZMod (P.G₀.order d)))]
  refine PMF.bind_congr_on_support _ _ _ fun deltas _ => ?_
  by_cases hguard :
      (P.G₁.encode d (α • P.G₁.generator d) == P.G₁.toFamily.encode d 0) = true ∨
        (polyProd (P.G₀.order d) β deltas).headD 0 % P.G₀.order d = 0 ∨
          ((simPublicKey P (g₀EncodeBound P.G₀ d)
              ⟨d, bdhiPowers P d (deg n) α, P.G₁.encode d (α • P.G₁.generator d),
                P.G₁.encode d (r • P.G₁.generator d), []⟩ wStar
              (polyProd (P.G₀.order d) β deltas)).g₁Word == P.G₀.encode d 0) = true
  · simp only [hguard, ↓reduceIte, PMF.bind_const]
  · simp only [hguard, ↓reduceIte]
    rw [PMF.bind_comm]

private theorem bdhiRandomGame_false_eq_true (P : PairingGroupFamily) (deg : ℕ → ℕ)
    (setup : ℕ → PMF P.G₀.Desc) (A : SelectiveROMIBEAdversary) (n : ℕ) :
    bdhiRandomGame P deg setup (bdhiAdversary P deg false A) n =
      bdhiRandomGame P deg setup (bdhiAdversary P deg true A) n := by
  unfold bdhiRandomGame bdhiRandomExperiment
  simp only [PMF.monad_bind_eq_bind]
  refine PMF.bind_congr_on_support _ _ _ fun d _ => ?_
  have : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  refine PMF.bind_congr_on_support _ _ _ fun α _ => ?_
  refine PMF.bind_congr_on_support _ _ _ fun r _ => ?_
  rw [bdhiRandomGame_comm_z P deg A n d α r false, bdhiRandomGame_comm_z P deg A n d α r true]
  refine PMF.bind_congr_on_support _ _ _ fun idSt _ => ?_
  refine PMF.bind_congr_on_support _ _ _ fun β _ => ?_
  refine PMF.bind_congr_on_support _ _ _ fun wStar _ => ?_
  refine PMF.bind_congr_on_support _ _ _ fun deltas hmem => ?_
  by_cases hguard :
      (P.G₁.encode d (α • P.G₁.generator d) == P.G₁.toFamily.encode d 0) = true ∨
        (polyProd (P.G₀.order d) β deltas).headD 0 % P.G₀.order d = 0 ∨
          ((simPublicKey P (g₀EncodeBound P.G₀ d)
              ⟨d, bdhiPowers P d (deg n) α, P.G₁.encode d (α • P.G₁.generator d),
                P.G₁.encode d (r • P.G₁.generator d), []⟩ wStar
              (polyProd (P.G₀.order d) β deltas)).g₁Word == P.G₀.encode d 0) = true
  · simp only [hguard, ↓reduceIte]
  · simp only [hguard, ↓reduceIte]
    refine PMF.bind_congr_on_support _ _ _ fun ⟨chOut, s₁⟩ _ => ?_
    have hc₀ : (polyProd (P.G₀.order d) β deltas).headD 0 % P.G₀.order d ≠ 0 :=
      fun h0 => hguard (Or.inr (Or.inl h0))
    have hc₀z : ((polyProd (P.G₀.order d) β deltas).headD 0 : ZMod (P.G₀.order d)) ≠ 0 :=
      fun h0 => hc₀ (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ _).mp h0))
    let shift : ZMod (P.G₀.order d) :=
      ((polyProd (P.G₀.order d) β deltas).headD 0 : ZMod (P.G₀.order d))⁻¹ *
        ((chOut.1.1 : ZMod (P.G₀.order d)) - (chOut.1.2 : ZMod (P.G₀.order d)))
    have hshift : (PMF.uniformOfFintype (ZMod (P.G₀.order d))).map (· + shift) =
        PMF.uniformOfFintype (ZMod (P.G₀.order d)) :=
      PMF.uniformOfFintype_map_equiv (Equiv.addRight shift)
    conv_rhs => rw [← hshift, PMF.bind_map]
    refine PMF.bind_congr_on_support _ _ _ fun z _ => ?_
    dsimp only [Function.comp_def]
    have hdeltas : deltas.length ≤ deg n := by
      rw [ProbComp.eval_replicate_iid, PMF.mem_support_map_iff] at hmem
      rcases hmem with ⟨v, _, rfl⟩
      simp
    have hct0 := bdheChallengeCt_eq P d (deg n) β chOut.1.1 α r z deltas hdeltas
    have hct1 := bdheChallengeCt_eq P d (deg n) β chOut.1.2 α r (z + shift) deltas hdeltas
    have hct_eq : bdheChallengeCt P (g₀EncodeBound P.G₀ d)
        ⟨d, bdhiPowers P d (deg n) α, P.G₁.encode d (α • P.G₁.generator d),
          P.G₁.encode d (r • P.G₁.generator d), P.GT.encode d (z • P.GT.generator d)⟩
        (polyProd (P.G₀.order d) β deltas) chOut.1.1 =
        bdheChallengeCt P (g₀EncodeBound P.G₀ d)
        ⟨d, bdhiPowers P d (deg n) α, P.G₁.encode d (α • P.G₁.generator d),
          P.G₁.encode d (r • P.G₁.generator d),
          P.GT.encode d ((z + shift) • P.GT.generator d)⟩
        (polyProd (P.G₀.order d) β deltas) chOut.1.2 := by
      rw [hct0, hct1]; congr 3; dsimp only [shift]
      rw [mul_add, ← mul_assoc, mul_inv_cancel₀ hc₀z, one_mul]; ring
    simp only [Bool.false_eq_true, ↓reduceIte, hct_eq]

/-! ### Statistical closeness helpers and Hop 1 (idealizing `sampleExp` / `sampleUnitExp`) -/

private theorem sampleExp_lt {F : PrimeOrderGroupFamily} {n : ℕ} {d : F.Desc} {w : ℕ}
    (hw : w ∈ (ProbComp.eval (F.sampleExp n d)).support) : w < F.order d := by
  simp only [PrimeOrderGroupFamily.sampleExp, ProbComp.eval_sampleModNat,
    PMF.mem_support_map_iff] at hw
  rcases hw with ⟨x, _, rfl⟩
  exact Nat.mod_lt x (F.prime_order d).pos

private theorem closeTo_sampleExp_uniformVal (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc) :
    CloseTo (ProbComp.eval (F.sampleExp n d))
      ((PMF.uniformOfFintype (ZMod (F.order d))).map ZMod.val) (1 / 2 ^ n : ℝ≥0) := by
  have : NeZero (F.order d) := ⟨(F.prime_order d).ne_zero⟩
  have hm : ((ProbComp.eval (F.sampleExp n d)).map (Nat.cast : ℕ → ZMod (F.order d))).map
      ZMod.val = ProbComp.eval (F.sampleExp n d) := by
    rw [PMF.map_comp, ← PMF.bind_pure_comp]
    conv_rhs => rw [← PMF.bind_pure (ProbComp.eval (F.sampleExp n d))]
    refine PMF.bind_congr_on_support _ _ _ fun w hw => ?_
    simp [ZMod.val_natCast_of_lt (sampleExp_lt hw)]
  simpa only [hm] using (F.closeTo_uniform_sampleExp n d).symm.map ZMod.val

open Classical in
private theorem closeTo_sampleUnitExp_uniformVal (F : PrimeOrderGroupFamily) (n : ℕ)
    (d : F.Desc) :
    CloseTo (ProbComp.eval (sampleUnitExp F n d))
      ((PMF.uniformOfFintype (ZMod (F.order d))ˣ).map
        fun u : (ZMod (F.order d))ˣ => (u : ZMod (F.order d)).val)
      (1 / 2 ^ n : ℝ≥0) := by
  have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  refine Game.closeTo_of_advantage_decide_le fun E => ?_
  have h := advantage_bind_sampleUnitExp_le F n d fun u =>
    PMF.pure (decide ((u : ZMod (F.order d)).val ∈ E))
  refine le_of_eq_of_le (congrArg₂ Game.advantage ?_ ?_) h
  · refine PMF.bind_congr_on_support _ _ _ fun α hα => ?_
    have hr := sampleUnitExp_mem_range hα
    rw [zmodSubOneEquivUnit_sub_one hr.1 hr.2, ZMod.val_natCast_of_lt hr.2]
    rfl
  · simp [PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]

private theorem closeTo_runState_of_closeTo {β : Type} {prog : WordOracleComp Bool β} {Q : ℕ}
    (hQ : prog.IsQueryBounded Q)
    (O₁ : Bool × List Bool → StateT RealROMState ProbComp (List Bool))
    (O₂ : Bool × List Bool → StateT RealROMState PMF (List Bool))
    {ε : ℝ≥0∞} (hclose : ∀ req st, CloseTo (ProbComp.eval (O₁ req st)) (O₂ req st) ε)
    (s : RealROMState) :
    CloseTo (ProbComp.eval ((ProbOracleComp.runState prog O₁).run s))
      (ProbOracleComp.runWith O₂ prog s) (Q * ε) := by
  rw [ProbOracleComp.eval_runState, ProbOracleComp.runWith_eq_run_interpret,
    ProbOracleComp.runWith_eq_run_interpret]
  have hsim := OracleComp.closeTo_run_interpret_simulation
    (Sum.elim (fun _ : ℕ => 0) (fun _ : Bool × List Bool => 1))
    (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifOracle m))
      fun q s => ProbComp.eval (O₁ q s))
    (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifOracle m)) O₂)
    PMF.pure ε (fun q st => by
      cases q with
      | inl m =>
        simp only [OracleComp.sumHandler, PMF.map, PMF.pure_bind, Prod.mk.eta, PMF.bind_pure,
          Function.comp_def, Sum.elim_inl, Nat.cast_zero, zero_mul]
        exact CloseTo.refl _
      | inr req =>
        simp only [OracleComp.sumHandler, Sum.elim_inr, Nat.cast_one, one_mul, PMF.pure_bind]
        simpa [PMF.map, PMF.bind_pure, Function.comp_def] using hclose req st)
    prog hQ s
  simpa only [PMF.map, Prod.mk.eta, PMF.bind_pure, PMF.pure_bind, Function.comp_def] using hsim

private noncomputable def idealLookupOrSample (q : ℕ) [NeZero q] (idWord : List Bool)
    (cache : List (List Bool × ℕ)) : PMF (ℕ × List (List Bool × ℕ)) :=
  match cache.find? (fun e => idWord == e.1) with
  | some (_, w) => PMF.pure (w, cache)
  | none =>
    ((PMF.uniformOfFintype (ZMod q)).map ZMod.val).map fun w => (w, (idWord, w) :: cache)

private noncomputable def idealROHandler (P : PairingGroupFamily) (idStar : List Bool)
    (sk : SecretKey P) (req : Bool × List Bool) (st : RealROMState) :
    PMF (List Bool × RealROMState) :=
  have : NeZero (P.G₀.order sk.desc) := ⟨(P.G₀.prime_order sk.desc).ne_zero⟩
  if req.1 then
    if req.2 == idStar then PMF.pure ([], (st.1, true))
    else
      (idealLookupOrSample (P.G₀.order sk.desc) req.2 st.1).map fun (w, c') =>
        (skExtract P sk w, (c', st.2))
  else
    (idealLookupOrSample (P.G₀.order sk.desc) req.2 st.1).map fun (w, c') =>
      (encNat w, (c', st.2))

private theorem closeTo_realLookupOrSample_ideal (P : PairingGroupFamily) (n : ℕ) (d : P.G₀.Desc)
    (idWord : List Bool) (cache : List (List Bool × ℕ)) :
    have : NeZero (P.G₀.order d) := ⟨(P.G₀.prime_order d).ne_zero⟩
    CloseTo (ProbComp.eval (realLookupOrSample P n d idWord cache))
      (idealLookupOrSample (P.G₀.order d) idWord cache) (1 / 2 ^ n : ℝ≥0) := by
  have : NeZero (P.G₀.order d) := ⟨(P.G₀.prime_order d).ne_zero⟩
  unfold realLookupOrSample idealLookupOrSample
  cases cache.find? (fun e => idWord == e.1) with
  | some p => exact (CloseTo.refl _).mono zero_le
  | none =>
    simpa only [ProbComp.eval_map] using
      (closeTo_sampleExp_uniformVal P.G₀ n d).map fun w => (w, (idWord, w) :: cache)

private theorem closeTo_realROHandler_ideal (P : PairingGroupFamily) (n : ℕ)
    (idStar : List Bool) (sk : SecretKey P) (req : Bool × List Bool) (st : RealROMState) :
    CloseTo (ProbComp.eval (realROHandler P n idStar sk req st))
      (idealROHandler P idStar sk req st) (1 / 2 ^ n : ℝ≥0) := by
  have : NeZero (P.G₀.order sk.desc) := ⟨(P.G₀.prime_order sk.desc).ne_zero⟩
  unfold realROHandler idealROHandler
  split_ifs with h1 h2
  · exact (CloseTo.refl _).mono zero_le
  · simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.map]
    exact (closeTo_realLookupOrSample_ideal P n sk.desc req.2 st.1).map
      fun (w, c') => (skExtract P sk w, (c', st.2))
  · simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.map]
    exact (closeTo_realLookupOrSample_ideal P n sk.desc req.2 st.1).map
      fun (w, c') => (encNat w, (c', st.2))

private noncomputable def skRealInner (P : PairingGroupFamily) (A : SelectiveROMIBEAdversary)
    (bit : Bool) (n : ℕ) (d : P.G₀.Desc) (idStar st₀ : List Bool) : Game := do
  let (pk, sk) ← ProbComp.eval (skKeyGen P n d)
  let (chOut, s₁) ← ProbComp.eval
    ((ProbOracleComp.runState (A.choose n st₀ (encPublicKey P pk))
      (realROHandler P n idStar sk)).run ([], false))
  let ((m₀, m₁), st₁) := chOut
  let (wStar, c₂) ← ProbComp.eval (realLookupOrSample P n d idStar s₁.1)
  let mNat := if bit then m₁ else m₀
  let ct ← ProbComp.eval (skEncrypt P n pk wStar mNat)
  let (b', s₃) ← ProbComp.eval
    ((ProbOracleComp.runState (A.guess n st₁ (encCiphertextWord ct))
      (realROHandler P n idStar sk)).run (c₂, s₁.2))
  return (b' && !s₃.2)

private noncomputable def skIdealExpInner (P : PairingGroupFamily) (A : SelectiveROMIBEAdversary)
    (bit : Bool) (n : ℕ) (d : P.G₀.Desc) (idStar st₀ : List Bool) : Game :=
  have : NeZero (P.G₀.order d) := ⟨(P.G₀.prime_order d).ne_zero⟩
  do
  let uβ ← PMF.uniformOfFintype (ZMod (P.G₀.order d))ˣ
  let s ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
  let (pk, sk) := skKeyGenPair P d (uβ : ZMod (P.G₀.order d)).val s.val
  let (chOut, s₁) ← ProbOracleComp.runWith (idealROHandler P idStar sk)
    (A.choose n st₀ (encPublicKey P pk)) ([], false)
  let ((m₀, m₁), st₁) := chOut
  let (wStar, c₂) ← idealLookupOrSample (P.G₀.order d) idStar s₁.1
  let mNat := if bit then m₁ else m₀
  let mWord := P.GT.smul (d, mNat, P.GT.toFamily.encode d (P.GT.generator d))
  let r' ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
  let ct := skEncryptWord P pk wStar r'.val mWord
  let (b', s₃) ← ProbOracleComp.runWith (idealROHandler P idStar sk)
    (A.guess n st₁ (encCiphertextWord ct)) (c₂, s₁.2)
  return (b' && !s₃.2)

private theorem closeTo_skRealTail_idealTail (P : PairingGroupFamily)
    (A : SelectiveROMIBEAdversary) (bit : Bool) (n : ℕ) (d : P.G₀.Desc) (idStar st₀ : List Bool)
    (deg₁ deg₂ : ℕ) (uβ : (ZMod (P.G₀.order d))ˣ) (s : ZMod (P.G₀.order d))
    (hq₁ : let pk := (skKeyGenPair P d (uβ : ZMod (P.G₀.order d)).val s.val).1
      (A.choose n st₀ (encPublicKey P pk)).IsQueryBounded deg₁)
    (hq₂ : ∀ st₁ ct, (∃ u : P.G₁.Carrier d, ct.uWord = P.G₁.encode d u) →
      (∃ v : P.GT.Carrier d, ct.vWord = P.GT.encode d v) →
      (∃ chOut s₁, (chOut, s₁) ∈ (ProbOracleComp.runWith
        (idealROHandler P idStar ⟨d, (uβ : ZMod (P.G₀.order d)).val, s.val⟩)
        (A.choose n st₀ (encPublicKey P
          (skKeyGenPair P d (uβ : ZMod (P.G₀.order d)).val s.val).1)) ([], false)).support ∧
        st₁ = chOut.2) →
      (A.guess n st₁ (encCiphertextWord ct)).IsQueryBounded deg₂) :
    let q := P.G₀.order d
    have : NeZero q := ⟨(P.G₀.prime_order d).ne_zero⟩
    let (pk, sk) := skKeyGenPair P d (uβ : ZMod q).val s.val
    CloseTo
      (do
        let (chOut, s₁) ← ProbComp.eval ((ProbOracleComp.runState
          (A.choose n st₀ (encPublicKey P pk)) (realROHandler P n idStar sk)).run ([], false))
        let ((m₀, m₁), st₁) := chOut
        let (wStar, c₂) ← ProbComp.eval (realLookupOrSample P n d idStar s₁.1)
        let mNat := if bit then m₁ else m₀
        let ct ← ProbComp.eval (skEncrypt P n pk wStar mNat)
        let (b', s₃) ← ProbComp.eval ((ProbOracleComp.runState
          (A.guess n st₁ (encCiphertextWord ct)) (realROHandler P n idStar sk)).run (c₂, s₁.2))
        return (b' && !s₃.2))
      (do
        let (chOut, s₁) ← ProbOracleComp.runWith (idealROHandler P idStar sk)
          (A.choose n st₀ (encPublicKey P pk)) ([], false)
        let ((m₀, m₁), st₁) := chOut
        let (wStar, c₂) ← idealLookupOrSample q idStar s₁.1
        let mNat := if bit then m₁ else m₀
        let mWord := P.GT.smul (d, mNat, P.GT.toFamily.encode d (P.GT.generator d))
        let r' ← PMF.uniformOfFintype (ZMod q)
        let ct := skEncryptWord P pk wStar r'.val mWord
        let (b', s₃) ← ProbOracleComp.runWith (idealROHandler P idStar sk)
          (A.guess n st₁ (encCiphertextWord ct)) (c₂, s₁.2)
        return (b' && !s₃.2))
      (((deg₁ + deg₂ + 2 : ℕ) : ℝ≥0∞) * ((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞)) := by
  have : NeZero (P.G₀.order d) := ⟨(P.G₀.prime_order d).ne_zero⟩
  let q := P.G₀.order d
  let ε : ℝ≥0∞ := (1 / 2 ^ n : ℝ≥0)
  let pk := (skKeyGenPair P d (uβ : ZMod q).val s.val).1
  let sk := (skKeyGenPair P d (uβ : ZMod q).val s.val).2
  have hc1 := closeTo_runState_of_closeTo hq₁ (realROHandler P n idStar sk)
    (idealROHandler P idStar sk) (closeTo_realROHandler_ideal P n idStar sk) ([], false)
  have hsum : (deg₁ : ℝ≥0∞) * ε + ((deg₂ + 2 : ℕ) : ℝ≥0∞) * ε =
      ((deg₁ + deg₂ + 2 : ℕ) : ℝ≥0∞) * ε := by
    simp only [Nat.cast_add, add_mul]; ring
  refine (hc1.bind (δ := ((deg₂ + 2 : ℕ) : ℝ≥0∞) * ε) fun ⟨chOut, s₁⟩ hsupp => ?_).mono
    (le_of_eq hsum)
  dsimp only
  have hsum2 : ε + (ε + (deg₂ : ℝ≥0∞) * ε) = ((deg₂ + 2 : ℕ) : ℝ≥0∞) * ε := by
    simp only [Nat.cast_add, add_mul]; ring
  refine ((closeTo_realLookupOrSample_ideal P n d idStar s₁.1).bind
    (δ := ε + (deg₂ : ℝ≥0∞) * ε) fun ⟨wStar, c₂⟩ _ => ?_).mono (le_of_eq hsum2)
  dsimp only
  let mNat := if bit then chOut.1.2 else chOut.1.1
  let mWord := P.GT.smul (d, mNat, P.GT.toFamily.encode d (P.GT.generator d))
  have henc : CloseTo (ProbComp.eval (skEncrypt P n pk wStar mNat))
      ((PMF.uniformOfFintype (ZMod q)).map fun r' : ZMod q =>
        skEncryptWord P pk wStar r'.val mWord) ε := by
    dsimp only [pk, mWord, q]
    simpa only [skEncrypt, skKeyGenPair, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map,
      PMF.bind_bind, PMF.pure_bind, Function.comp_def] using
      (closeTo_sampleExp_uniformVal P.G₀ n d).map fun r =>
        skEncryptWord P (skKeyGenPair P d (uβ : ZMod (P.G₀.order d)).val s.val).1 wStar r
          (P.GT.smul (d, mNat, P.GT.toFamily.encode d (P.GT.generator d)))
  simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
  have hrw :
      ((PMF.uniformOfFintype (ZMod q)).bind fun r' : ZMod q =>
        (ProbOracleComp.runWith (idealROHandler P idStar sk)
          (A.guess n chOut.2 (encCiphertextWord (skEncryptWord P pk wStar r'.val mWord)))
          (c₂, s₁.2)).bind fun (b', s₃) => PMF.pure (b' && !s₃.2)) =
      ((PMF.uniformOfFintype (ZMod q)).map fun r' : ZMod q =>
        skEncryptWord P pk wStar r'.val mWord).bind fun ct =>
        (ProbOracleComp.runWith (idealROHandler P idStar sk)
          (A.guess n chOut.2 (encCiphertextWord ct)) (c₂, s₁.2)).bind
          fun (b', s₃) => PMF.pure (b' && !s₃.2) := by
    rw [PMF.bind_map]
    rfl
  dsimp only [pk, sk, mNat, mWord, q, skKeyGenPair] at hrw ⊢
  rw [hrw]
  refine henc.bind (δ := (deg₂ : ℝ≥0∞) * ε) fun ct hct_mem => ?_
  rw [PMF.mem_support_map_iff] at hct_mem
  rcases hct_mem with ⟨r', _, rfl⟩
  have hct : (∃ u : P.G₁.Carrier d, (skEncryptWord P pk wStar r'.val mWord).uWord =
        P.G₁.encode d u) ∧
      ∃ v : P.GT.Carrier d, (skEncryptWord P pk wStar r'.val mWord).vWord = P.GT.encode d v := by
    refine ⟨⟨r' • (s • P.G₁.generator d + (wStar : ZMod q) • P.G₁.generator d), ?_⟩,
      ⟨(mNat : ZMod q) • P.GT.generator d + (r' * (uβ : ZMod q)) • P.GT.generator d, ?_⟩⟩
    · simp [skEncryptWord, pk, skKeyGenPair, P.G₁.smul_encode, P.G₁.add_encode]
    · simp [skEncryptWord, pk, skKeyGenPair, mWord, P.G₀.smul_encode, P.GT.smul_encode,
        P.GT.add_encode, P.pairEncoded_encode, map_smul, P.pair_generator, smul_smul]
  have hguess := closeTo_runState_of_closeTo (hq₂ chOut.2 _ hct.1 hct.2 ⟨chOut, s₁, hsupp, rfl⟩)
    (realROHandler P n idStar sk) (idealROHandler P idStar sk)
    (closeTo_realROHandler_ideal P n idStar sk) (c₂, s₁.2)
  dsimp only [sk, skKeyGenPair] at hguess
  simpa only [← PMF.bind_pure_comp, Function.comp_def] using hguess.map fun res => res.1 && !res.2.2

private theorem closeTo_skRealInner_idealInner (P : PairingGroupFamily)
    (A : SelectiveROMIBEAdversary) (bit : Bool) (n : ℕ) (d : P.G₀.Desc) (idStar st₀ : List Bool)
    (deg₁ deg₂ : ℕ)
    (hq₁ : ∀ uβ : (ZMod (P.G₀.order d))ˣ, ∀ s : ZMod (P.G₀.order d),
      let pk := (skKeyGenPair P d (uβ : ZMod (P.G₀.order d)).val s.val).1
      (A.choose n st₀ (encPublicKey P pk)).IsQueryBounded deg₁)
    (hq₂ : ∀ uβ : (ZMod (P.G₀.order d))ˣ, ∀ s : ZMod (P.G₀.order d),
      ∀ st₁ ct, (∃ u : P.G₁.Carrier d, ct.uWord = P.G₁.encode d u) →
        (∃ v : P.GT.Carrier d, ct.vWord = P.GT.encode d v) →
        (∃ chOut s₁, (chOut, s₁) ∈ (ProbOracleComp.runWith
          (idealROHandler P idStar ⟨d, (uβ : ZMod (P.G₀.order d)).val, s.val⟩)
          (A.choose n st₀ (encPublicKey P
            (skKeyGenPair P d (uβ : ZMod (P.G₀.order d)).val s.val).1)) ([], false)).support ∧
          st₁ = chOut.2) →
        (A.guess n st₁ (encCiphertextWord ct)).IsQueryBounded deg₂) :
    CloseTo (skRealInner P A bit n d idStar st₀) (skIdealExpInner P A bit n d idStar st₀)
      (((deg₁ + deg₂ + 4 : ℕ) : ℝ≥0∞) * ((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞)) := by
  have : NeZero (P.G₀.order d) := ⟨(P.G₀.prime_order d).ne_zero⟩
  let ε : ℝ≥0∞ := (1 / 2 ^ n : ℝ≥0)
  unfold skRealInner skIdealExpInner skKeyGen
  simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, ProbComp.eval_bind,
    ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
  have hsum : ε + ((deg₁ + deg₂ + 3 : ℕ) : ℝ≥0∞) * ε =
      ((deg₁ + deg₂ + 4 : ℕ) : ℝ≥0∞) * ε := by
    simp only [Nat.cast_add, add_mul]; ring
  let F : ℕ → ℕ → Game := fun β s =>
    (ProbOracleComp.runWith (idealROHandler P idStar ⟨d, β, s⟩)
      (A.choose n st₀ ((encPublicKey P) (skKeyGenPair P d β s).1)) ([], false)).bind fun c1 =>
      (idealLookupOrSample (P.G₀.order d) idStar c1.2.1).bind fun w1 =>
        (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun r' =>
          (ProbOracleComp.runWith (idealROHandler P idStar ⟨d, β, s⟩)
            (A.guess n c1.1.2 (encCiphertextWord
              (skEncryptWord P (skKeyGenPair P d β s).1 w1.1 r'.val
                (P.GT.smul (d, if bit = true then c1.1.1.2 else c1.1.1.1,
                  P.GT.encode d (P.GT.generator d))))))
            (w1.2, c1.2.2)).bind fun g1 => PMF.pure (g1.1 && !g1.2.2)
  have hrw₁ :
      ((PMF.uniformOfFintype (ZMod (P.G₀.order d))ˣ).bind fun uβ =>
        (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun s =>
          F (uβ : ZMod (P.G₀.order d)).val s.val) =
      ((PMF.uniformOfFintype (ZMod (P.G₀.order d))ˣ).map fun u : (ZMod (P.G₀.order d))ˣ =>
        (u : ZMod (P.G₀.order d)).val).bind fun β =>
        ((PMF.uniformOfFintype (ZMod (P.G₀.order d))).map ZMod.val).bind fun s => F β s := by
    conv_rhs =>
      rw [PMF.bind_map]
      dsimp only [Function.comp_def]
      arg 2; ext uβ
      rw [PMF.bind_map]
    rfl
  change CloseTo _
    ((PMF.uniformOfFintype (ZMod (P.G₀.order d))ˣ).bind fun uβ =>
      (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun s =>
        F (uβ : ZMod (P.G₀.order d)).val s.val) _
  rw [hrw₁]
  refine ((closeTo_sampleUnitExp_uniformVal P.G₀ n d).bind
    (δ := ((deg₁ + deg₂ + 3 : ℕ) : ℝ≥0∞) * ε) fun β hβ => ?_).mono (le_of_eq hsum)
  rw [PMF.mem_support_map_iff] at hβ
  rcases hβ with ⟨uβ, _, rfl⟩
  have hsum2 : ε + ((deg₁ + deg₂ + 2 : ℕ) : ℝ≥0∞) * ε =
      ((deg₁ + deg₂ + 3 : ℕ) : ℝ≥0∞) * ε := by
    simp only [Nat.cast_add, add_mul]; ring
  refine ((closeTo_sampleExp_uniformVal P.G₀ n d).bind
    (δ := ((deg₁ + deg₂ + 2 : ℕ) : ℝ≥0∞) * ε) fun s hs => ?_).mono (le_of_eq hsum2)
  rw [PMF.mem_support_map_iff] at hs
  rcases hs with ⟨sz, _, rfl⟩
  exact closeTo_skRealTail_idealTail P A bit n d idStar st₀ deg₁ deg₂ uβ sz
    (hq₁ uβ sz) (hq₂ uβ sz)

/-! ### Hop 2 (lazy ROM to eager `wStar` and `deltas`) -/

private noncomputable def eagerWStarHandler (P : PairingGroupFamily) (idStar : List Bool)
    (sk : SecretKey P) (wStar : ZMod (P.G₀.order sk.desc))
    (req : Bool × List Bool) (st : RealROMState) : PMF (List Bool × RealROMState) :=
  have : NeZero (P.G₀.order sk.desc) := ⟨(P.G₀.prime_order sk.desc).ne_zero⟩
  if req.1 then
    if req.2 == idStar then PMF.pure ([], (st.1, true))
    else
      (idealLookupOrSample (P.G₀.order sk.desc) req.2 st.1).map fun (w, c') =>
        (skExtract P sk w, (c', st.2))
  else
    if req.2 == idStar then PMF.pure (encNat wStar.val, st)
    else
      (idealLookupOrSample (P.G₀.order sk.desc) req.2 st.1).map fun (w, c') =>
        (encNat w, (c', st.2))

private theorem find?_filter_ne_idStar (idStar : List Bool) (c : List (List Bool × ℕ))
    {k : List Bool} (hk : (k == idStar) = false) :
    (c.filter (fun e => e.1 != idStar)).find? (fun e => k == e.1) =
      c.find? (fun e => k == e.1) := by
  induction c with
  | nil => rfl
  | cons p c ih =>
    by_cases hp : p.1 != idStar
    · simp only [List.filter_cons, hp, ↓reduceIte, List.find?_cons]
      cases k == p.1 <;> [exact ih; rfl]
    · simp only [List.filter_cons, hp, Bool.false_eq_true, ↓reduceIte]
      have hne : (k == p.1) = false := by
        simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hp
        simpa [hp] using hk
      simp only [List.find?_cons, hne]
      exact ih

private theorem find?_idStar_cons_ne {idStar k : List Bool} (hk : (k == idStar) = false)
    (w : ℕ) (c : List (List Bool × ℕ)) :
    ((k, w) :: c).find? (fun e => idStar == e.1) = c.find? (fun e => idStar == e.1) := by
  have hk' : (idStar == k) = false :=
    beq_false_of_ne fun h => Bool.false_ne_true (hk.symm.trans (beq_iff_eq.mpr h.symm))
  simp [hk']

private noncomputable def relateWStar (q : ℕ) [NeZero q] (idStar : List Bool)
    (st : RealROMState) : PMF (ZMod q × RealROMState) :=
  let c' := st.1.filter (fun e => e.1 != idStar)
  match st.1.find? (fun e => idStar == e.1) with
  | some (_, w) => PMF.pure ((w : ZMod q), (c', st.2))
  | none => (PMF.uniformOfFintype (ZMod q)).map fun wStar => (wStar, (c', st.2))

private theorem idealROHandler_step_wStar (P : PairingGroupFamily) (idStar : List Bool)
    (sk : SecretKey P) (req : Bool × List Bool) (st : RealROMState)
    (hinv : ∀ e ∈ st.1, e.2 < P.G₀.order sk.desc) :
    let q := P.G₀.order sk.desc
    have : NeZero q := ⟨(P.G₀.prime_order sk.desc).ne_zero⟩
    ((idealROHandler P idStar sk req st).bind fun (a, s') =>
      (relateWStar q idStar s').map fun (wStar, t') => (a, wStar, t')) =
    ((relateWStar q idStar st).bind fun (wStar, t) =>
      (eagerWStarHandler P idStar sk wStar req t).map fun (a, t') => (a, wStar, t')) := by
  have : NeZero (P.G₀.order sk.desc) := ⟨(P.G₀.prime_order sk.desc).ne_zero⟩
  let q := P.G₀.order sk.desc
  have hcase_ne (hk : (req.2 == idStar) = false) (f : ℕ → List Bool) :
      ((idealLookupOrSample q req.2 st.1).bind fun (w, c') =>
        (relateWStar q idStar (c', st.2)).map fun (wStar, t') => (f w, wStar, t')) =
      ((relateWStar q idStar st).bind fun (wStar, t) =>
        (idealLookupOrSample q req.2 t.1).map fun (w, c') => (f w, wStar, (c', t.2))) := by
    unfold idealLookupOrSample relateWStar
    dsimp only
    cases hfd_id : st.1.find? (fun e => idStar == e.1)
    · simp only [PMF.bind_map, PMF.map_comp, Function.comp_def]
      rw [find?_filter_ne_idStar idStar st.1 hk]
      cases st.1.find? (fun e => req.2 == e.1) with
      | some p => simp [hfd_id, PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
      | none =>
        have hne' : (req.2 != idStar) = true := by simpa [bne_iff_ne, beq_iff_eq] using hk
        simp only [PMF.map, PMF.bind_bind, Function.comp_def, PMF.pure_bind]
        simp only [List.filter_cons, hne', ↓reduceIte, find?_idStar_cons_ne hk, hfd_id,
          PMF.bind_bind, PMF.pure_bind]
        rw [PMF.bind_comm]
    · simp only [PMF.pure_bind, PMF.map_comp, Function.comp_def]
      rw [find?_filter_ne_idStar idStar st.1 hk]
      cases st.1.find? (fun e => req.2 == e.1) with
      | some p => simp [hfd_id, PMF.pure_bind]
      | none =>
        have hne' : (req.2 != idStar) = true := by simpa [bne_iff_ne, beq_iff_eq] using hk
        simp [hne', find?_idStar_cons_ne hk, hfd_id, PMF.map, PMF.bind_bind, PMF.pure_bind]
  unfold idealROHandler eagerWStarHandler
  by_cases h1 : req.1 <;> by_cases h2 : req.2 == idStar
  · simp only [h1, h2, ↓reduceIte, PMF.pure_bind, PMF.map]
    unfold relateWStar
    cases st.1.find? (fun e => idStar == e.1) <;> simp [Function.comp_def]
  · simp only [h1, h2, ↓reduceIte, Bool.false_eq_true]
    simpa [PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def] using
      hcase_ne (Bool.eq_false_iff.mpr h2) (skExtract P sk)
  · simp only [h1, h2, ↓reduceIte, Bool.false_eq_true]
    have hnone_id : st.1.find? (fun e => req.2 == e.1) = st.1.find? (fun e => idStar == e.1) := by
      rw [beq_iff_eq.mp h2]
    unfold idealLookupOrSample relateWStar
    rw [hnone_id]
    cases hf : st.1.find? (fun e => idStar == e.1) with
    | some p =>
      have hp : p ∈ st.1 := List.mem_of_find?_eq_some hf
      have hlt : p.2 < q := hinv p hp
      simp [hf, PMF.pure_bind, PMF.map, ZMod.val_natCast_of_lt hlt]
    | none =>
      have hflt (w : ℕ) : ((req.2, w) :: st.1).filter (fun e => e.1 != idStar) =
          st.1.filter (fun e => e.1 != idStar) := by
        have hid : (req.2 != idStar) = false := by simp [beq_iff_eq.mp h2]
        simp [hid]
      have hbeq : (idStar == req.2) = true := by rw [beq_iff_eq] at h2 ⊢; exact h2.symm
      simp only [PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
      refine PMF.bind_congr_on_support _ _ _ fun wStar _ => ?_
      rw [List.find?_cons, hbeq]
      simp [beq_iff_eq.mp h2]
  · simp only [h1, h2, ↓reduceIte, Bool.false_eq_true]
    simpa [PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def] using
      hcase_ne (Bool.eq_false_iff.mpr h2) encNat

private theorem idealROHandler_inv_lt (P : PairingGroupFamily) (idStar : List Bool)
    (sk : SecretKey P) (req : Bool × List Bool) (st : RealROMState)
    (hinv : ∀ e ∈ st.1, e.2 < P.G₀.order sk.desc) (a : List Bool) (s' : RealROMState)
    (hmem : (a, s') ∈ (idealROHandler P idStar sk req st).support) :
    ∀ e ∈ s'.1, e.2 < P.G₀.order sk.desc := by
  have : NeZero (P.G₀.order sk.desc) := ⟨(P.G₀.prime_order sk.desc).ne_zero⟩
  have hlu (k : List Bool) {w : ℕ} {c' : List (List Bool × ℕ)}
      (hc : (w, c') ∈ (idealLookupOrSample (P.G₀.order sk.desc) k st.1).support) :
      ∀ e ∈ c', e.2 < P.G₀.order sk.desc := by
    unfold idealLookupOrSample at hc
    cases hfd : st.1.find? (fun e => k == e.1) with
    | some p =>
      simp only [hfd, PMF.mem_support_pure_iff] at hc
      cases hc; exact hinv
    | none =>
      simp only [hfd, PMF.mem_support_map_iff] at hc
      rcases hc with ⟨w', ⟨z, _, rfl⟩, hpair⟩
      cases hpair
      intro e he
      rcases List.mem_cons.mp he with rfl | he
      · exact ZMod.val_lt z
      · exact hinv e he
  unfold idealROHandler at hmem
  split_ifs at hmem with h1 h2
  · simp only [PMF.mem_support_pure_iff] at hmem; cases hmem; exact hinv
  · simp only [PMF.mem_support_map_iff] at hmem
    rcases hmem with ⟨⟨w, c'⟩, hc, heq⟩; cases heq; exact hlu req.2 hc
  · simp only [PMF.mem_support_map_iff] at hmem
    rcases hmem with ⟨⟨w, c'⟩, hc, heq⟩; cases heq; exact hlu req.2 hc

private noncomputable def skEagerWStarInner (P : PairingGroupFamily) (A : SelectiveROMIBEAdversary)
    (bit : Bool) (n : ℕ) (d : P.G₀.Desc) (idStar st₀ : List Bool) : Game :=
  have : NeZero (P.G₀.order d) := ⟨(P.G₀.prime_order d).ne_zero⟩
  do
  let uβ ← PMF.uniformOfFintype (ZMod (P.G₀.order d))ˣ
  let s ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
  let pk := (skKeyGenPair P d (uβ : ZMod (P.G₀.order d)).val s.val).1
  let sk : SecretKey P := ⟨d, (uβ : ZMod (P.G₀.order d)).val, s.val⟩
  let wStar ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
  let (chOut, s₁) ← ProbOracleComp.runWith (eagerWStarHandler P idStar sk wStar)
    (A.choose n st₀ (encPublicKey P pk)) ([], false)
  let ((m₀, m₁), st₁) := chOut
  let mNat := if bit then m₁ else m₀
  let mWord := P.GT.smul (d, mNat, P.GT.toFamily.encode d (P.GT.generator d))
  let r' ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
  let ct := skEncryptWord P pk wStar.val r'.val mWord
  let (b', s₃) ← ProbOracleComp.runWith (eagerWStarHandler P idStar sk wStar)
    (A.guess n st₁ (encCiphertextWord ct)) s₁
  return (b' && !s₃.2)

private theorem idealROHandler_preserves_idStar (P : PairingGroupFamily) (idStar : List Bool)
    (sk : SecretKey P) (wStar : ZMod (P.G₀.order sk.desc)) (req : Bool × List Bool)
    (st : RealROMState)
    (h2 : st.1.find? (fun e => idStar == e.1) = some (idStar, wStar.val)) (a : List Bool)
    (s' : RealROMState) (hs' : (a, s') ∈ (idealROHandler P idStar sk req st).support) :
    s'.1.find? (fun e => idStar == e.1) = some (idStar, wStar.val) := by
  have : NeZero (P.G₀.order sk.desc) := ⟨(P.G₀.prime_order sk.desc).ne_zero⟩
  unfold idealROHandler at hs'
  split_ifs at hs' with ha hb
  · simp only [PMF.mem_support_pure_iff] at hs'; cases hs'; exact h2
  · simp only [PMF.mem_support_map_iff] at hs'
    rcases hs' with ⟨⟨w, c'⟩, hc, heq⟩; cases heq
    unfold idealLookupOrSample at hc
    cases hfd : st.1.find? (fun e => req.2 == e.1) with
    | some _ => simp only [hfd, PMF.mem_support_pure_iff] at hc; cases hc; exact h2
    | none =>
      simp only [hfd, PMF.mem_support_map_iff] at hc
      rcases hc with ⟨w', _, hpair⟩; cases hpair
      rwa [find?_idStar_cons_ne (Bool.eq_false_iff.mpr hb)]
  · simp only [PMF.mem_support_map_iff] at hs'
    rcases hs' with ⟨⟨w, c'⟩, hc, heq⟩; cases heq
    by_cases hb' : req.2 == idStar
    · simp only [idealLookupOrSample, beq_iff_eq.mp hb'] at hc
      have h2' : st.1.find? (fun e => idStar == e.1) = some (idStar, wStar.val) := h2
      rw [h2'] at hc
      simp only [PMF.mem_support_pure_iff] at hc; cases hc; exact h2
    · unfold idealLookupOrSample at hc
      cases hfd : st.1.find? (fun e => req.2 == e.1) with
      | some _ => simp only [hfd, PMF.mem_support_pure_iff] at hc; cases hc; exact h2
      | none =>
        simp only [hfd, PMF.mem_support_map_iff] at hc
        rcases hc with ⟨w', _, hpair⟩; cases hpair
        rwa [find?_idStar_cons_ne (Bool.eq_false_iff.mpr hb')]

private theorem runWith_ideal_guess_eq_eagerWStar (P : PairingGroupFamily) (idStar : List Bool)
    (sk : SecretKey P) (wStar : ZMod (P.G₀.order sk.desc)) {β : Type}
    (prog : WordOracleComp Bool β) (c : List (List Bool × ℕ)) (flag : Bool)
    (hinv : ∀ e ∈ c, e.2 < P.G₀.order sk.desc)
    (hfind : c.find? (fun e => idStar == e.1) = some (idStar, wStar.val)) :
    (ProbOracleComp.runWith (idealROHandler P idStar sk) prog (c, flag)).map
        (fun res => (res.1, (res.2.1.filter (fun e => e.1 != idStar), res.2.2))) =
      ProbOracleComp.runWith (eagerWStarHandler P idStar sk wStar) prog
        (c.filter (fun e => e.1 != idStar), flag) := by
  have : NeZero (P.G₀.order sk.desc) := ⟨(P.G₀.prime_order sk.desc).ne_zero⟩
  let q := P.G₀.order sk.desc
  let inv : RealROMState → Prop := fun st =>
    (∀ e ∈ st.1, e.2 < q) ∧ st.1.find? (fun e => idStar == e.1) = some (idStar, wStar.val)
  let rel : RealROMState → PMF RealROMState := fun st =>
    PMF.pure (st.1.filter (fun e => e.1 != idStar), st.2)
  have hsim := ProbOracleComp.runWith_simulation_of_invariant (idealROHandler P idStar sk)
    (eagerWStarHandler P idStar sk wStar) rel inv
    (fun req st ⟨h1, h2⟩ a s' hs' =>
      ⟨idealROHandler_inv_lt P idStar sk req st h1 a s' hs',
        idealROHandler_preserves_idStar P idStar sk wStar req st h2 a s' hs'⟩)
    (fun req st ⟨h1, h2⟩ => by
      have hst := idealROHandler_step_wStar P idStar sk req st h1
      have hst' : ((idealROHandler P idStar sk req st).bind fun (a, s') =>
            PMF.pure (a, wStar, (s'.1.filter (fun e => e.1 != idStar), s'.2))) =
          ((relateWStar q idStar st).bind fun (w', t) =>
            (eagerWStarHandler P idStar sk w' req t).map fun (a, t') => (a, w', t')) := by
        rw [← hst]
        refine PMF.bind_congr_on_support _ _ _ fun ⟨a, s'⟩ hs' => ?_
        have hs'_find := idealROHandler_preserves_idStar P idStar sk wStar req st h2 a s' hs'
        dsimp only [relateWStar]
        rw [hs'_find]
        simp
      dsimp only [relateWStar] at hst'
      rw [h2] at hst'
      simpa only [rel, PMF.pure_bind, PMF.map, PMF.bind_bind, PMF.bind_pure,
        Function.comp_def, ZMod.natCast_zmod_val, Prod.mk.eta] using
        congrArg (PMF.map fun x : List Bool × ZMod q × RealROMState => (x.1, x.2.2)) hst')
    prog (c, flag) ⟨hinv, hfind⟩
  simpa only [rel, PMF.map_id, PMF.bind_pure, PMF.pure_bind, PMF.map, Function.comp_def] using hsim

private theorem skIdealExpInner_readIdStar_eq (P : PairingGroupFamily)
    (A : SelectiveROMIBEAdversary) (bit : Bool) (n : ℕ) (d : P.G₀.Desc) (idStar : List Bool)
    (pk : PublicKey P) (sk : SecretKey P) (hsk : sk.desc = d)
    (chOut : (ℕ × ℕ) × List Bool) (s₁ : RealROMState)
    (hs₁ : ∀ e ∈ s₁.1, e.2 < P.G₀.order d) :
    have : NeZero (P.G₀.order d) := ⟨(P.G₀.prime_order d).ne_zero⟩
    let q := P.G₀.order d
    ((idealLookupOrSample q idStar s₁.1).bind fun (wStar, c₂) =>
      let mNat := if bit then chOut.1.2 else chOut.1.1
      let mWord := P.GT.smul (d, mNat, P.GT.toFamily.encode d (P.GT.generator d))
      (PMF.uniformOfFintype (ZMod q)).bind fun r' =>
        let ct := skEncryptWord P pk wStar r'.val mWord
        (ProbOracleComp.runWith (idealROHandler P idStar sk)
          (A.guess n chOut.2 (encCiphertextWord ct)) (c₂, s₁.2)).bind
          fun (b', s₃) => PMF.pure (b' && !s₃.2)) =
    ((relateWStar q idStar s₁).bind fun (wStar, t₁) =>
      let mNat := if bit then chOut.1.2 else chOut.1.1
      let mWord := P.GT.smul (d, mNat, P.GT.toFamily.encode d (P.GT.generator d))
      (PMF.uniformOfFintype (ZMod q)).bind fun r' =>
        let ct := skEncryptWord P pk wStar.val r'.val mWord
        (ProbOracleComp.runWith (eagerWStarHandler P idStar sk (hsk ▸ wStar))
          (A.guess n chOut.2 (encCiphertextWord ct)) t₁).bind
          fun (b', s₃) => PMF.pure (b' && !s₃.2)) := by
  subst hsk
  have : NeZero (P.G₀.order sk.desc) := ⟨(P.G₀.prime_order sk.desc).ne_zero⟩
  let q := P.G₀.order sk.desc
  have hg (wStar : ZMod q) (c₂ : List (List Bool × ℕ)) (hc₂ : ∀ e ∈ c₂, e.2 < q)
      (hfind : c₂.find? (fun e => idStar == e.1) = some (idStar, wStar.val))
      (hcfilt : c₂.filter (fun e => e.1 != idStar) = s₁.1.filter (fun e => e.1 != idStar)) :
      ∀ ct,
      (ProbOracleComp.runWith (idealROHandler P idStar sk)
          (A.guess n chOut.2 (encCiphertextWord ct)) (c₂, s₁.2)).bind
          (fun (b', s₃) => PMF.pure (b' && !s₃.2)) =
      (ProbOracleComp.runWith (eagerWStarHandler P idStar sk wStar)
          (A.guess n chOut.2 (encCiphertextWord ct))
          (s₁.1.filter (fun e => e.1 != idStar), s₁.2)).bind
          (fun (b', s₃) => PMF.pure (b' && !s₃.2)) := by
    intro ct
    have hge := congrArg (PMF.bind · (fun (b', s₃) => PMF.pure (b' && !s₃.2)))
      (runWith_ideal_guess_eq_eagerWStar P idStar sk wStar
        (A.guess n chOut.2 (encCiphertextWord ct)) c₂ s₁.2 hc₂ hfind)
    simpa [PMF.bind_map, Function.comp_def, hcfilt] using hge
  unfold idealLookupOrSample relateWStar
  cases hfd : s₁.1.find? (fun e => idStar == e.1) with
  | some p =>
    have hp : p ∈ s₁.1 := List.mem_of_find?_eq_some hfd
    have hlt : p.2 < q := hs₁ p hp
    have hidEq : idStar = p.1 := by simpa using List.find?_some hfd
    have hp_eq : p = (idStar, p.2) := Prod.ext hidEq.symm rfl
    simp only [PMF.pure_bind, ZMod.val_natCast_of_lt hlt]
    refine PMF.bind_congr_on_support _ _ _ fun r' _ => ?_
    exact hg (p.2 : ZMod q) s₁.1 hs₁
      (by rw [ZMod.val_natCast_of_lt hlt, ← hp_eq]; exact hfd) rfl _
  | none =>
    simp only [PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
    refine PMF.bind_congr_on_support _ _ _ fun wStar _ => ?_
    refine PMF.bind_congr_on_support _ _ _ fun r' _ => ?_
    have hc₂ : ∀ e ∈ (idStar, wStar.val) :: s₁.1, e.2 < q := fun e he => by
      rcases List.mem_cons.mp he with rfl | he
      · exact ZMod.val_lt wStar
      · exact hs₁ e he
    have hfind' : ((idStar, wStar.val) :: s₁.1).find? (fun e => idStar == e.1) =
        some (idStar, wStar.val) := by simp
    have hcfilt : ((idStar, wStar.val) :: s₁.1).filter (fun e => e.1 != idStar) =
        s₁.1.filter (fun e => e.1 != idStar) := by simp
    exact hg wStar ((idStar, wStar.val) :: s₁.1) hc₂ hfind' hcfilt _

private theorem skIdealExpInner_read_comm (P : PairingGroupFamily)
    (A : SelectiveROMIBEAdversary) (bit : Bool) (n : ℕ) (d : P.G₀.Desc) (idStar st₀ : List Bool)
    (uβ : (ZMod (P.G₀.order d))ˣ) (s : ZMod (P.G₀.order d)) :
    have : NeZero (P.G₀.order d) := ⟨(P.G₀.prime_order d).ne_zero⟩
    let q := P.G₀.order d
    let pk := (skKeyGenPair P d (uβ : ZMod q).val s.val).1
    let sk : SecretKey P := ⟨d, (uβ : ZMod q).val, s.val⟩
    ((ProbOracleComp.runWith (idealROHandler P idStar sk)
        (A.choose n st₀ (encPublicKey P pk)) ([], false)).bind fun (chOut, s₁) =>
      (idealLookupOrSample q idStar s₁.1).bind fun (wStar, c₂) =>
        let mNat := if bit then chOut.1.2 else chOut.1.1
        let mWord := P.GT.smul (d, mNat, P.GT.toFamily.encode d (P.GT.generator d))
        (PMF.uniformOfFintype (ZMod q)).bind fun r' =>
          let ct := skEncryptWord P pk wStar r'.val mWord
          (ProbOracleComp.runWith (idealROHandler P idStar sk)
            (A.guess n chOut.2 (encCiphertextWord ct)) (c₂, s₁.2)).bind
            fun (b', s₃) => PMF.pure (b' && !s₃.2)) =
    (((ProbOracleComp.runWith (idealROHandler P idStar sk)
        (A.choose n st₀ (encPublicKey P pk)) ([], false)).bind fun x =>
      (relateWStar q idStar x.2).map fun x_1 => (x.1, x_1)).bind
        fun (chOut, wStar, t₁) =>
          let mNat := if bit then chOut.1.2 else chOut.1.1
          let mWord := P.GT.smul (d, mNat, P.GT.toFamily.encode d (P.GT.generator d))
          (PMF.uniformOfFintype (ZMod q)).bind fun r' =>
            let ct := skEncryptWord P pk wStar.val r'.val mWord
            (ProbOracleComp.runWith (eagerWStarHandler P idStar sk wStar)
              (A.guess n chOut.2 (encCiphertextWord ct)) t₁).bind
              fun (b', s₃) => PMF.pure (b' && !s₃.2)) := by
  have : NeZero (P.G₀.order d) := ⟨(P.G₀.prime_order d).ne_zero⟩
  let q := P.G₀.order d
  let pk := (skKeyGenPair P d (uβ : ZMod q).val s.val).1
  let sk : SecretKey P := ⟨d, (uβ : ZMod q).val, s.val⟩
  simp only [PMF.bind_map, Function.comp_def, PMF.bind_bind]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨chOut, s₁⟩ hs₁ => ?_
  exact skIdealExpInner_readIdStar_eq P A bit n d idStar pk sk rfl chOut s₁
    (ProbOracleComp.runWith_invariant (idealROHandler P idStar sk)
      (fun st => ∀ e ∈ st.1, e.2 < q) (idealROHandler_inv_lt P idStar sk)
      (A.choose n st₀ (encPublicKey P pk)) ([], false) (fun _ hx => by simp at hx)
      chOut s₁ hs₁)

private theorem skIdealExpInner_eq_eagerWStar (P : PairingGroupFamily)
    (A : SelectiveROMIBEAdversary) (bit : Bool) (n : ℕ) (d : P.G₀.Desc) (idStar st₀ : List Bool) :
    skIdealExpInner P A bit n d idStar st₀ = skEagerWStarInner P A bit n d idStar st₀ := by
  have : NeZero (P.G₀.order d) := ⟨(P.G₀.prime_order d).ne_zero⟩
  let q := P.G₀.order d
  unfold skIdealExpInner skEagerWStarInner
  simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
  refine PMF.bind_congr_on_support _ _ _ fun uβ _ => ?_
  refine PMF.bind_congr_on_support _ _ _ fun s _ => ?_
  let pk := (skKeyGenPair P d (uβ : ZMod q).val s.val).1
  let sk : SecretKey P := ⟨d, (uβ : ZMod q).val, s.val⟩
  let O' : Bool × List Bool → StateT (ZMod q × RealROMState) PMF (List Bool) :=
    fun req ⟨wStar, st⟩ => (eagerWStarHandler P idStar sk wStar req st).map fun (a, t') =>
      (a, (wStar, t'))
  have hsim1 := ProbOracleComp.runWith_simulation_of_invariant (idealROHandler P idStar sk) O'
    (relateWStar q idStar) (fun st => ∀ e ∈ st.1, e.2 < q) (idealROHandler_inv_lt P idStar sk)
    (fun req st hinv => idealROHandler_step_wStar P idStar sk req st hinv)
    (A.choose n st₀ (encPublicKey P pk)) ([], false) (fun _ hx => by simp at hx)
  have hrel0 : relateWStar q idStar ([], false) =
      (PMF.uniformOfFintype (ZMod q)).map fun wStar => (wStar, ([], false)) := by
    simp [relateWStar]
  rw [hrel0, PMF.bind_map] at hsim1
  have hrw := skIdealExpInner_read_comm P A bit n d idStar st₀ uβ s
  dsimp only [q, pk, sk] at hrw
  change ((ProbOracleComp.runWith (idealROHandler P idStar sk)
      (A.choose n st₀ (encPublicKey P pk)) ([], false)).bind fun (chOut, s₁) =>
    (idealLookupOrSample q idStar s₁.1).bind fun (wStar, c₂) =>
      let mNat := if bit then chOut.1.2 else chOut.1.1
      let mWord := P.GT.smul (d, mNat, P.GT.toFamily.encode d (P.GT.generator d))
      (PMF.uniformOfFintype (ZMod q)).bind fun r' =>
        let ct := skEncryptWord P pk wStar r'.val mWord
        (ProbOracleComp.runWith (idealROHandler P idStar sk)
          (A.guess n chOut.2 (encCiphertextWord ct)) (c₂, s₁.2)).bind
          fun (b', s₃) => PMF.pure (b' && !s₃.2)) = _
  rw [hrw, hsim1]
  simp only [Function.comp_def, PMF.bind_bind]
  refine PMF.bind_congr_on_support _ _ _ fun wStar _ => ?_
  have hsim2 := ProbOracleComp.runWith_simulation
    (eagerWStarHandler P idStar sk wStar) O' (fun st => PMF.pure (wStar, st))
    (fun req st => by simp [O', PMF.pure_bind, ← PMF.bind_pure_comp, Function.comp_def])
    (A.choose n st₀ (encPublicKey P pk)) ([], false)
  have hsim2' :
      ProbOracleComp.runWith O' (A.choose n st₀ (encPublicKey P pk)) (wStar, ([], false)) =
      (ProbOracleComp.runWith (eagerWStarHandler P idStar sk wStar)
        (A.choose n st₀ (encPublicKey P pk)) ([], false)).map
        fun (chOut, st) => (chOut, (wStar, st)) := by
    simpa only [PMF.pure_bind, PMF.map, PMF.bind_bind, Function.comp_def] using hsim2.symm
  rw [hsim2', PMF.bind_map]
  dsimp only [pk, sk, Function.comp_def]

private def eagerDeltaROHandler (P : PairingGroupFamily) (d : P.G₀.Desc)
    (uβ : (ZMod (P.G₀.order d))ˣ) (α wStar : ZMod (P.G₀.order d)) (idStar : List Bool)
    (deltas : List ℕ) (degVal : ℕ) (req : Bool × List Bool) (st : RealROMState) :
    List Bool × RealROMState :=
  let q := P.G₀.order d
  let sk : SecretKey P := ⟨d, (uβ : ZMod q).val, (α - wStar).val⟩
  if req.1 then
    if req.2 == idStar then ([], (st.1, true))
    else
      match st.1.find? (fun e => req.2 == e.1) with
      | some (_, Δ) => (skExtract P sk ((wStar.val + Δ) % q), st)
      | none =>
        if st.1.length < degVal then
          let Δ := deltas.getD st.1.length 0 % q
          (skExtract P sk ((wStar.val + Δ) % q), ((req.2, Δ) :: st.1, st.2))
        else ([], st)
  else
    if req.2 == idStar then (encNat wStar.val, st)
    else
      match st.1.find? (fun e => req.2 == e.1) with
      | some (_, Δ) => (encNat ((wStar.val + Δ) % q), st)
      | none =>
        if st.1.length < degVal then
          let Δ := deltas.getD st.1.length 0 % q
          (encNat ((wStar.val + Δ) % q), ((req.2, Δ) :: st.1, st.2))
        else ([], st)

private theorem iid_zero' {α : Type} (μ : PMF α) : PMF.iid μ 0 = PMF.pure Fin.elim0 := by
  ext f
  have hf : f = Fin.elim0 := Subsingleton.elim f Fin.elim0
  simp [hf]

private theorem iid_succ_eq_bind' {α : Type} (μ : PMF α) (k : ℕ) :
    PMF.iid μ (k + 1) = μ.bind fun x => (PMF.iid μ k).map (Fin.cons x) := by
  ext f
  rw [PMF.iid_apply, Fin.prod_univ_succ]
  simp only [PMF.bind_apply, PMF.map_apply, PMF.iid_apply]
  rw [tsum_eq_single (f 0)]
  · congr 1
    rw [tsum_eq_single (fun i : Fin k => f i.succ)]
    · have hfin : Fin.cons (f 0) (fun i : Fin k => f i.succ) = f :=
        funext fun i => Fin.cases rfl (fun _ => rfl) i
      simp [hfin]
    · intro g hg
      have hne : f ≠ Fin.cons (f 0) g := fun heq => hg (funext fun i => by
        simpa using congrArg (fun h => h i.succ) heq.symm)
      simp [hne]
  · intro x hx
    have h0 : ∀ g : Fin k → α, f ≠ Fin.cons x g := fun g heq =>
      hx (by simpa using congrArg (fun h => h 0) heq.symm)
    simp [h0]

private theorem iid_map' {α β : Type} (μ : PMF α) (f : α → β) (k : ℕ) :
    PMF.iid (μ.map f) k = (PMF.iid μ k).map (fun v i => f (v i)) := by
  induction k with
  | zero =>
    simp only [iid_zero', PMF.map, PMF.pure_bind, Function.comp_def]
    congr 1; exact funext fun i => i.elim0
  | succ k ih =>
    rw [iid_succ_eq_bind', ih, iid_succ_eq_bind' μ k]
    simp only [PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
    refine PMF.bind_congr_on_support _ _ _ fun x _ =>
      PMF.bind_congr_on_support _ _ _ fun v _ => ?_
    congr 1; exact funext fun i => Fin.cases rfl (fun _ => rfl) i

private theorem iid_map_listOfFn_succ {α : Type} (μ : PMF α) (k : ℕ) :
    (PMF.iid μ (k + 1)).map List.ofFn =
      μ.bind fun x => ((PMF.iid μ k).map List.ofFn).map fun xs => x :: xs := by
  rw [iid_succ_eq_bind']
  simp [PMF.map, PMF.bind_bind, PMF.pure_bind, List.ofFn_succ]

private theorem find?_map_val {q : ℕ} (wStar : ZMod q) (c : List (List Bool × ℕ))
    (k : List Bool) :
    (c.map fun e : List Bool × ℕ => (e.1, ((e.2 : ZMod q) - wStar).val)).find?
      (fun e => k == e.1) =
    (c.find? (fun e => k == e.1)).map
      (fun e => (e.1, ((e.2 : ZMod q) - wStar).val)) := by
  induction c with
  | nil => rfl
  | cons p c ih =>
    simp only [List.map_cons, List.find?_cons]
    cases k == p.1 <;> [exact ih; rfl]

private theorem eagerWStarHandler_step_cache (P : PairingGroupFamily) (idStar : List Bool)
    (sk : SecretKey P) (wStar : ZMod (P.G₀.order sk.desc)) (req : Bool × List Bool)
    (c : List (List Bool × ℕ)) (flag : Bool) {a : List Bool} {s₁ : RealROMState}
    (ha : (a, s₁) ∈ (eagerWStarHandler P idStar sk wStar req (c, flag)).support) :
    s₁.1 = c ∨ ∃ w, w < P.G₀.order sk.desc ∧ s₁.1 = (req.2, w) :: c := by
  have : NeZero (P.G₀.order sk.desc) := ⟨(P.G₀.prime_order sk.desc).ne_zero⟩
  have hlu {reply : ℕ → List Bool}
      (h : (a, s₁) ∈ ((idealLookupOrSample (P.G₀.order sk.desc) req.2 c).map
        fun x => (reply x.1, (x.2, flag))).support) :
      s₁.1 = c ∨ ∃ w, w < P.G₀.order sk.desc ∧ s₁.1 = (req.2, w) :: c := by
    unfold idealLookupOrSample at h
    cases hfd : c.find? (fun e => req.2 == e.1) <;> simp only [hfd] at h
    · rw [PMF.mem_support_map_iff] at h; rcases h with ⟨⟨w, c'⟩, hw, hp⟩; cases hp
      rw [PMF.mem_support_map_iff] at hw; rcases hw with ⟨w₂, hw₂, hc'⟩; cases hc'
      rw [PMF.mem_support_map_iff] at hw₂; rcases hw₂ with ⟨z, _, rfl⟩
      exact Or.inr ⟨z.val, ZMod.val_lt z, rfl⟩
    · simp only [PMF.mem_support_map_iff, PMF.mem_support_pure_iff] at h
      rcases h with ⟨_, rfl, hp⟩; cases hp; exact Or.inl rfl
  cases h1 : req.1 <;> cases h2 : (req.2 == idStar)
  · simp only [eagerWStarHandler, h1, h2, Bool.false_eq_true, ↓reduceIte] at ha; exact hlu ha
  · simp only [eagerWStarHandler, h1, h2, Bool.false_eq_true, ↓reduceIte,
      PMF.mem_support_pure_iff] at ha; cases ha; exact Or.inl rfl
  · simp only [eagerWStarHandler, h1, h2, Bool.false_eq_true, ↓reduceIte] at ha; exact hlu ha
  · simp only [eagerWStarHandler, h1, h2, ↓reduceIte, PMF.mem_support_pure_iff] at ha
    cases ha; exact Or.inl rfl

private theorem eagerWStarHandler_suffix (P : PairingGroupFamily) (idStar : List Bool)
    (sk : SecretKey P) (wStar : ZMod (P.G₀.order sk.desc)) {β : Type}
    {prog : WordOracleComp Bool β} {rem : ℕ} (hrem : prog.IsQueryBounded rem)
    {c : List (List Bool × ℕ)} {flag : Bool} {res : β} {s' : RealROMState}
    (hs : (res, s') ∈ (ProbOracleComp.runWith (eagerWStarHandler P idStar sk wStar)
      prog (c, flag)).support) :
    ∃ pfx, s'.1 = pfx ++ c := by
  have : NeZero (P.G₀.order sk.desc) := ⟨(P.G₀.prime_order sk.desc).ne_zero⟩
  rw [ProbOracleComp.runWith_eq_run_interpret] at hs
  induction hrem generalizing c flag res s' with
  | pure a _ =>
    rw [OracleComp.interpret_pure, StateT.run_pure] at hs
    simp only [Pure.pure, PMF.mem_support_pure_iff] at hs
    cases hs; exact ⟨[], rfl⟩
  | liftBind qReq cont _ _ ih =>
    rw [OracleComp.run_interpret_bind, OracleComp.run_interpret_query] at hs
    simp only [Bind.bind] at hs
    rw [PMF.mem_support_bind_iff] at hs
    rcases hs with ⟨⟨a, s₁⟩, ha, hrest⟩
    obtain ⟨pfx', hpfx'⟩ := ih a hrest
    cases qReq with
    | inl m =>
      dsimp only [OracleComp.sumHandler, StateT.lift] at ha
      simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure] at ha
      change (a, s₁) ∈ ((ProbComp.unifOracle m).map (·, (c, flag))).support at ha
      rw [PMF.mem_support_map_iff] at ha
      rcases ha with ⟨_, _, hpair⟩; cases hpair; exact ⟨pfx', hpfx'⟩
    | inr req =>
      simp only [OracleComp.sumHandler] at ha
      rcases eagerWStarHandler_step_cache P idStar sk wStar req c flag ha with
        hs₁ | ⟨w, _, hs₁⟩
      · rw [hs₁] at hpfx'; exact ⟨pfx', hpfx'⟩
      · rw [hs₁] at hpfx'; exact ⟨pfx' ++ [(req.2, w)], by simpa [List.append_assoc] using hpfx'⟩

private def newDeltas (q : ℕ) (wStar : ZMod q) (c s : List (List Bool × ℕ)) : List ℕ :=
  (s.take (s.length - c.length)).reverse.map fun e => ((e.2 : ZMod q) - wStar).val

private theorem newDeltas_self {q : ℕ} (wStar : ZMod q) (c : List (List Bool × ℕ)) :
    newDeltas q wStar c c = [] := by
  simp [newDeltas]

private theorem newDeltas_cons {q : ℕ} (wStar : ZMod q) (e : List Bool × ℕ)
    (c s : List (List Bool × ℕ)) (hs : ∃ pfx, s = pfx ++ e :: c) :
    newDeltas q wStar c s = ((e.2 : ZMod q) - wStar).val :: newDeltas q wStar (e :: c) s := by
  rcases hs with ⟨pfx, rfl⟩
  have h1 : (pfx ++ e :: c).length - c.length = pfx.length + 1 := by simp; omega
  have h2 : (pfx ++ e :: c).length - (e :: c).length = pfx.length := by simp
  have ht1 : (pfx ++ e :: c).take (pfx.length + 1) = pfx ++ [e] := by
    rw [List.take_append]; simp [List.take_succ_cons]
  have ht2 : (pfx ++ e :: c).take pfx.length = pfx := by simp
  rw [newDeltas, newDeltas]
  simp only [h1, h2, ht1, ht2, List.map_cons, List.reverse_append,
    List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append]

private theorem newDeltas_nil_length {q : ℕ} (wStar : ZMod q) (s : List (List Bool × ℕ)) :
    (newDeltas q wStar [] s).length = s.length := by
  simp [newDeltas]

private theorem runWith_eagerWStar_eq_eagerDeltas_miss (P : PairingGroupFamily) (d : P.G₀.Desc)
    [NeZero (P.G₀.order d)]
    (uβ : (ZMod (P.G₀.order d))ˣ) (α wStar : ZMod (P.G₀.order d)) (idStar : List Bool)
    (degVal : ℕ) (req : Bool × List Bool) {β : Type} (cont : List Bool → WordOracleComp Bool β)
    (c : List (List Bool × ℕ)) (flag : Bool) (rem : ℕ) (pre : List ℕ)
    (hpre : pre.length = c.length) (hc : ∀ e ∈ c, e.2 < P.G₀.order d)
    (hlen : c.length + (rem + 1) ≤ degVal) (_hnone : c.find? (fun e => req.2 == e.1) = none)
    (_hne : (req.2 == idStar) = false) (reply : ℕ → List Bool)
    (hcont : ∀ a, (cont a).IsQueryBounded rem)
    (ih : ∀ r c' flag' pre', pre'.length = c'.length → (∀ e ∈ c', e.2 < P.G₀.order d) →
      c'.length + rem ≤ degVal →
      let q := P.G₀.order d
      let unif := (PMF.uniformOfFintype (ZMod q)).map ZMod.val
      let sk : SecretKey P := ⟨d, (uβ : ZMod q).val, (α - wStar).val⟩
      ((OracleComp.interpret (OracleComp.sumHandler
          (fun m => StateT.lift (ProbComp.unifOracle m))
          (eagerWStarHandler P idStar sk wStar)) (cont r)).run (c', flag')).bind
        (fun (res, s') =>
          let cs' := s'.1.map fun e => (e.1, ((e.2 : ZMod q) - wStar).val)
          ((PMF.iid unif (degVal - s'.1.length)).map List.ofFn).map fun rest =>
            (res, (cs', s'.2), pre' ++ newDeltas q wStar c' s'.1 ++ rest)) =
      ((PMF.iid unif (degVal - c'.length)).map List.ofFn).bind fun rest =>
        let deltas := pre' ++ rest
        let c₀ := c'.map fun e => (e.1, ((e.2 : ZMod q) - wStar).val)
        ((OracleComp.interpret (OracleComp.sumHandler
          (fun m => StateT.lift (ProbComp.unifOracle m))
          fun req st => PMF.pure (eagerDeltaROHandler P d uβ α wStar idStar deltas
            degVal req st)) (cont r)).run (c₀, flag')).map
          fun (res, st') => (res, st', deltas)) :
    (((PMF.uniformOfFintype (ZMod (P.G₀.order d))).map ZMod.val).bind fun w =>
      ((OracleComp.interpret (OracleComp.sumHandler
          (fun m => StateT.lift (ProbComp.unifOracle m))
          (eagerWStarHandler P idStar
            ⟨d, (uβ : ZMod (P.G₀.order d)).val, (α - wStar).val⟩ wStar)) (cont (reply w))).run
        ((req.2, w) :: c, flag)).bind fun (res, sf) =>
          let csf := sf.1.map fun e => (e.1, ((e.2 : ZMod (P.G₀.order d)) - wStar).val)
          ((PMF.iid ((PMF.uniformOfFintype (ZMod (P.G₀.order d))).map ZMod.val)
              (degVal - sf.1.length)).map List.ofFn).map fun rest =>
            (res, (csf, sf.2), pre ++ newDeltas (P.G₀.order d) wStar c sf.1 ++ rest)) =
    ((PMF.iid ((PMF.uniformOfFintype (ZMod (P.G₀.order d))).map ZMod.val)
        (degVal - c.length)).map List.ofFn).bind fun rest =>
      let deltas := pre ++ rest
      let c₀ := c.map fun e => (e.1, ((e.2 : ZMod (P.G₀.order d)) - wStar).val)
      let Δ := deltas.getD c₀.length 0 % P.G₀.order d
      ((OracleComp.interpret (OracleComp.sumHandler
        (fun m => StateT.lift (ProbComp.unifOracle m))
        fun req st => PMF.pure (eagerDeltaROHandler P d uβ α wStar idStar deltas
          degVal req st)) (cont (reply ((wStar.val + Δ) % P.G₀.order d)))).run
        ((req.2, Δ) :: c₀, flag)).map fun (res, sf) => (res, sf, deltas) := by
  let q := P.G₀.order d
  let unif := (PMF.uniformOfFintype (ZMod q)).map ZMod.val
  let sk : SecretKey P := ⟨d, (uβ : ZMod q).val, (α - wStar).val⟩
  have hshift : (PMF.uniformOfFintype (ZMod q)).map (fun Δ : ZMod q => (wStar + Δ).val) = unif := by
    simpa [unif, PMF.map_comp, Function.comp_def] using congrArg (PMF.map ZMod.val)
      (PMF.uniformOfFintype_map_equiv (Equiv.addLeft wStar))
  have hsub : degVal - c.length = (degVal - (c.length + 1)) + 1 := by omega
  dsimp only [unif] at hshift
  conv_lhs =>
    arg 1; rw [← hshift]
  rw [PMF.bind_map]
  conv_rhs =>
    rw [hsub, iid_map_listOfFn_succ unif (degVal - (c.length + 1))]
    dsimp only [unif]
    rw [PMF.bind_map, PMF.bind_bind]
  dsimp only [Function.comp_def]
  refine PMF.bind_congr_on_support _ _ _ fun Δ _ => ?_
  have hL :
      (((OracleComp.interpret (OracleComp.sumHandler
          (fun m => StateT.lift (ProbComp.unifOracle m))
          (eagerWStarHandler P idStar sk wStar)) (cont (reply (wStar + Δ).val))).run
        ((req.2, (wStar + Δ).val) :: c, flag)).bind fun (res, sf) =>
          let csf := sf.1.map fun e => (e.1, ((e.2 : ZMod q) - wStar).val)
          ((PMF.iid unif (degVal - sf.1.length)).map List.ofFn).map fun rest =>
            (res, (csf, sf.2), pre ++ newDeltas q wStar c sf.1 ++ rest)) =
      (((OracleComp.interpret (OracleComp.sumHandler
          (fun m => StateT.lift (ProbComp.unifOracle m))
          (eagerWStarHandler P idStar sk wStar)) (cont (reply (wStar + Δ).val))).run
        ((req.2, (wStar + Δ).val) :: c, flag)).bind fun (res, sf) =>
          let csf := sf.1.map fun e => (e.1, ((e.2 : ZMod q) - wStar).val)
          ((PMF.iid unif (degVal - sf.1.length)).map List.ofFn).map fun rest =>
            (res, (csf, sf.2), (pre ++ [Δ.val]) ++
              newDeltas q wStar ((req.2, (wStar + Δ).val) :: c) sf.1 ++ rest)) := by
    refine PMF.bind_congr_on_support _ _ _ fun ⟨res, sf⟩ hsf => ?_
    have hsuf := eagerWStarHandler_suffix P idStar sk wStar (hcont (reply (wStar + Δ).val)) (by
      simpa only [ProbOracleComp.runWith_eq_run_interpret] using hsf)
    have hnd := newDeltas_cons wStar (req.2, (wStar + Δ).val) c sf.1 hsuf
    have hΔ : ((((wStar + Δ).val : ℕ) : ZMod q) - wStar).val = Δ.val := by simp
    dsimp only [q] at hnd ⊢
    rw [hnd]
    simp only [hΔ, List.append_assoc, List.cons_append, List.nil_append]
  have hc' : ∀ e ∈ (req.2, (wStar + Δ).val) :: c, e.2 < P.G₀.order d := fun e he =>
    (List.mem_cons.mp he).elim (fun h => h ▸ ZMod.val_lt _) (hc e)
  have hih := ih (reply (wStar + Δ).val) ((req.2, (wStar + Δ).val) :: c) flag (pre ++ [Δ.val])
    (by simp [hpre]) hc' (by simp only [List.length_cons]; omega)
  have hΔ' : ((((wStar + Δ).val : ℕ) : ZMod q) - wStar).val = Δ.val := by simp
  dsimp only [q] at hih; rw [List.map_cons, hΔ'] at hih
  refine hL.trans (hih.trans ?_)
  conv_rhs => rw [PMF.bind_map]
  dsimp only [q, Function.comp_def, List.length_cons]
  refine PMF.bind_congr_on_support _ _ _ fun rest _ => ?_
  have hget : (pre ++ Δ.val :: rest).getD
      (c.map fun e => (e.1, ((e.2 : ZMod q) - wStar).val)).length 0 % q = Δ.val := by
    rw [List.length_map, List.getD_eq_getElem?_getD,
      List.getElem?_append_right hpre.le, hpre, Nat.sub_self]
    simp [Nat.mod_eq_of_lt (ZMod.val_lt Δ)]
  have hadd : (wStar.val + Δ.val) % q = (wStar + Δ).val := by rw [← ZMod.val_add]
  dsimp only [q] at hget hadd; simp only [List.append_assoc, List.singleton_append, hget, hadd]

private theorem runWith_eagerWStar_eq_eagerDeltas_hit (P : PairingGroupFamily) (d : P.G₀.Desc)
    (uβ : (ZMod (P.G₀.order d))ˣ) (α wStar : ZMod (P.G₀.order d)) (idStar : List Bool)
    (degVal : ℕ) (req : Bool × List Bool) {β : Type} (cont : List Bool → WordOracleComp Bool β)
    (c : List (List Bool × ℕ)) (flag flag' : Bool) (rem : ℕ) (pre : List ℕ)
    (hpre : pre.length = c.length) (hc : ∀ e ∈ c, e.2 < P.G₀.order d)
    (hlen : c.length + rem ≤ degVal) (reply : List Bool) (hmatch : ∀ deltas,
      eagerDeltaROHandler P d uβ α wStar idStar deltas degVal req
        (c.map fun e => (e.1, ((e.2 : ZMod (P.G₀.order d)) - wStar).val), flag) =
      (reply, (c.map fun e => (e.1, ((e.2 : ZMod (P.G₀.order d)) - wStar).val), flag')))
    (ih : ∀ r c' flag₁ pre', pre'.length = c'.length → (∀ e ∈ c', e.2 < P.G₀.order d) →
      c'.length + rem ≤ degVal →
      let q := P.G₀.order d
      let unif := (PMF.uniformOfFintype (ZMod q)).map ZMod.val
      let sk : SecretKey P := ⟨d, (uβ : ZMod q).val, (α - wStar).val⟩
      ((OracleComp.interpret (OracleComp.sumHandler
          (fun m => StateT.lift (ProbComp.unifOracle m))
          (eagerWStarHandler P idStar sk wStar)) (cont r)).run (c', flag₁)).bind
        (fun (res, s') =>
          let cs' := s'.1.map fun e => (e.1, ((e.2 : ZMod q) - wStar).val)
          ((PMF.iid unif (degVal - s'.1.length)).map List.ofFn).map fun rest =>
            (res, (cs', s'.2), pre' ++ newDeltas q wStar c' s'.1 ++ rest)) =
      ((PMF.iid unif (degVal - c'.length)).map List.ofFn).bind fun rest =>
        let deltas := pre' ++ rest
        let c₀ := c'.map fun e => (e.1, ((e.2 : ZMod q) - wStar).val)
        ((OracleComp.interpret (OracleComp.sumHandler
          (fun m => StateT.lift (ProbComp.unifOracle m))
          fun req st => PMF.pure (eagerDeltaROHandler P d uβ α wStar idStar deltas
            degVal req st)) (cont r)).run (c₀, flag₁)).map
          fun (res, st') => (res, st', deltas)) :
    have : NeZero (P.G₀.order d) := ⟨(P.G₀.prime_order d).ne_zero⟩
    let q := P.G₀.order d
    let unif := (PMF.uniformOfFintype (ZMod q)).map ZMod.val
    let sk : SecretKey P := ⟨d, (uβ : ZMod q).val, (α - wStar).val⟩
    ((OracleComp.interpret (OracleComp.sumHandler
        (fun m => StateT.lift (ProbComp.unifOracle m))
        (eagerWStarHandler P idStar sk wStar)) (cont reply)).run (c, flag')).bind
      (fun (res, sf) =>
        let csf := sf.1.map fun e => (e.1, ((e.2 : ZMod q) - wStar).val)
        ((PMF.iid unif (degVal - sf.1.length)).map List.ofFn).map fun rest =>
          (res, (csf, sf.2), pre ++ newDeltas q wStar c sf.1 ++ rest)) =
    ((PMF.iid unif (degVal - c.length)).map List.ofFn).bind fun rest =>
      let deltas := pre ++ rest
      let c₀ := c.map fun e => (e.1, ((e.2 : ZMod q) - wStar).val)
      let st' := (eagerDeltaROHandler P d uβ α wStar idStar deltas degVal req (c₀, flag)).2
      let a := (eagerDeltaROHandler P d uβ α wStar idStar deltas degVal req (c₀, flag)).1
      ((OracleComp.interpret (OracleComp.sumHandler
        (fun m => StateT.lift (ProbComp.unifOracle m))
        fun req st => PMF.pure (eagerDeltaROHandler P d uβ α wStar idStar deltas
          degVal req st)) (cont a)).run st').map
        fun (res, sf) => (res, sf, deltas) := by
  dsimp only
  refine (ih reply c flag' pre hpre hc hlen).trans ?_
  refine PMF.bind_congr_on_support _ _ _ fun rest _ => ?_
  rw [hmatch (pre ++ rest)]

private theorem runWith_eagerWStar_eq_eagerDeltas_inr (P : PairingGroupFamily) (d : P.G₀.Desc)
    (uβ : (ZMod (P.G₀.order d))ˣ) (α wStar : ZMod (P.G₀.order d)) (idStar : List Bool)
    (degVal : ℕ) {β : Type} (req : Bool × List Bool)
    (cont : List Bool → WordOracleComp Bool β) (c : List (List Bool × ℕ)) (flag : Bool)
    (n : ℕ) (pre : List ℕ) (hpre : pre.length = c.length)
    (hc : ∀ e ∈ c, e.2 < P.G₀.order d) (hlen : c.length + (n + 1) ≤ degVal)
    (hcont : ∀ a, (cont a).IsQueryBounded n)
    (ih : ∀ a c₁ flag₁ pre₁, pre₁.length = c₁.length → (∀ e ∈ c₁, e.2 < P.G₀.order d) →
      c₁.length + n ≤ degVal →
      ((ProbOracleComp.runWith (eagerWStarHandler P idStar
          ⟨d, (uβ : ZMod (P.G₀.order d)).val, (α - wStar).val⟩ wStar) (cont a) (c₁, flag₁)).bind
        fun (res, s') =>
          let cs' := s'.1.map fun e => (e.1, ((e.2 : ZMod (P.G₀.order d)) - wStar).val)
          ((PMF.iid ((PMF.uniformOfFintype (ZMod (P.G₀.order d))).map ZMod.val)
              (degVal - s'.1.length)).map List.ofFn).map fun rest =>
            (res, (cs', s'.2), pre₁ ++ newDeltas (P.G₀.order d) wStar c₁ s'.1 ++ rest)) =
      ((PMF.iid ((PMF.uniformOfFintype (ZMod (P.G₀.order d))).map ZMod.val)
          (degVal - c₁.length)).map List.ofFn).bind fun rest =>
        let deltas := pre₁ ++ rest
        let c₀ := c₁.map fun e => (e.1, ((e.2 : ZMod (P.G₀.order d)) - wStar).val)
        (ProbOracleComp.runWith (fun req st => PMF.pure (eagerDeltaROHandler P d uβ α wStar
          idStar deltas degVal req st)) (cont a) (c₀, flag₁)).map fun (res, st') =>
          (res, st', deltas)) :
    have : NeZero (P.G₀.order d) := ⟨(P.G₀.prime_order d).ne_zero⟩
    let q := P.G₀.order d
    let unif := (PMF.uniformOfFintype (ZMod q)).map ZMod.val
    let sk : SecretKey P := ⟨d, (uβ : ZMod q).val, (α - wStar).val⟩
    ((eagerWStarHandler P idStar sk wStar req (c, flag)).bind fun (a, s₁) =>
      ((OracleComp.interpret (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifOracle m))
        (eagerWStarHandler P idStar sk wStar)) (cont a)).run s₁).bind fun (res, s') =>
          let c' := s'.1.map fun e => (e.1, ((e.2 : ZMod q) - wStar).val)
          ((PMF.iid unif (degVal - s'.1.length)).map List.ofFn).map fun rest =>
            (res, (c', s'.2), pre ++ newDeltas q wStar c s'.1 ++ rest)) =
    ((PMF.iid unif (degVal - c.length)).map List.ofFn).bind fun rest =>
      let deltas := pre ++ rest
      let c₀ := c.map fun e => (e.1, ((e.2 : ZMod q) - wStar).val)
      ((PMF.pure (eagerDeltaROHandler P d uβ α wStar idStar deltas degVal req (c₀, flag))).bind
        fun (a, s₁) =>
        ((OracleComp.interpret (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifOracle m))
          fun req st => PMF.pure (eagerDeltaROHandler P d uβ α wStar idStar deltas degVal req st))
          (cont a)).run s₁).map fun (res, st') => (res, st', deltas)) := by
  have : NeZero (P.G₀.order d) := ⟨(P.G₀.prime_order d).ne_zero⟩
  let q := P.G₀.order d
  let sk : SecretKey P := ⟨d, (uβ : ZMod q).val, (α - wStar).val⟩
  simp only [PMF.pure_bind]
  have hlt_deg : c.length < degVal := by omega
  have hsub_add (w : ℕ) (hw : w < q) : (wStar.val + ((w : ZMod q) - wStar).val) % q = w := by
    have h1 : ((wStar.val + ((w : ZMod q) - wStar).val : ℕ) : ZMod q) = (w : ZMod q) := by
      simp only [Nat.cast_add, ZMod.natCast_zmod_val, add_sub_cancel]
    rw [← ZMod.val_natCast (n := q), h1, ZMod.val_natCast_of_lt hw]
  let ih' := fun (r : List Bool) (c' : List (List Bool × ℕ)) (flag' : Bool) (pre' : List ℕ)
      (hp' : pre'.length = c'.length) (hc' : ∀ e ∈ c', e.2 < P.G₀.order d)
      (hl' : c'.length + n ≤ degVal) => by
    simpa only [ProbOracleComp.runWith_eq_run_interpret] using ih r c' flag' pre' hp' hc' hl'
  cases h1 : req.1 <;> cases h2 : (req.2 == idStar)
  · simp only [eagerWStarHandler, h1, h2, Bool.false_eq_true, ↓reduceIte, idealLookupOrSample]
    cases hfd : c.find? (fun e => req.2 == e.1) with
    | some p =>
      rw [PMF.bind_map, PMF.pure_bind]
      exact runWith_eagerWStar_eq_eagerDeltas_hit P d uβ α wStar idStar degVal req cont c flag flag
        n pre hpre hc (by omega) (encNat p.2) (fun deltas => by
          dsimp only [q] at hsub_add
          simp only [eagerDeltaROHandler, h1, h2, Bool.false_eq_true, ↓reduceIte, find?_map_val,
            hfd, Option.map_some, hsub_add p.2 (hc p (List.mem_of_find?_eq_some hfd))]) ih'
    | none =>
      dsimp
      rw [PMF.bind_map, PMF.bind_map]
      dsimp only [Function.comp_def]
      refine (runWith_eagerWStar_eq_eagerDeltas_miss P d uβ α wStar idStar degVal req cont c
        flag n pre hpre hc hlen hfd h2 encNat hcont ih').trans ?_
      refine PMF.bind_congr_on_support _ _ _ fun rest _ => ?_
      simp [eagerDeltaROHandler, h1, h2, hfd, hlt_deg]
  · simp only [eagerWStarHandler, h1, h2, Bool.false_eq_true, ↓reduceIte, PMF.pure_bind]
    exact runWith_eagerWStar_eq_eagerDeltas_hit P d uβ α wStar idStar degVal req cont c flag flag
      n pre hpre hc (by omega) (encNat wStar.val) (fun deltas => by
        simp [eagerDeltaROHandler, h1, h2]) ih'
  · simp only [eagerWStarHandler, h1, h2, Bool.false_eq_true, ↓reduceIte, idealLookupOrSample]
    cases hfd : c.find? (fun e => req.2 == e.1) with
    | some p =>
      rw [PMF.bind_map, PMF.pure_bind]
      exact runWith_eagerWStar_eq_eagerDeltas_hit P d uβ α wStar idStar degVal req cont c flag flag
        n pre hpre hc (by omega) (skExtract P sk p.2) (fun deltas => by
          dsimp only [q, sk] at hsub_add ⊢
          simp only [eagerDeltaROHandler, h1, h2, Bool.false_eq_true, ↓reduceIte, find?_map_val,
            hfd, Option.map_some, hsub_add p.2 (hc p (List.mem_of_find?_eq_some hfd))]) ih'
    | none =>
      dsimp
      rw [PMF.bind_map, PMF.bind_map]
      dsimp only [Function.comp_def]
      refine (runWith_eagerWStar_eq_eagerDeltas_miss P d uβ α wStar idStar degVal req cont c
        flag n pre hpre hc hlen hfd h2 (skExtract P sk) hcont ih').trans ?_
      refine PMF.bind_congr_on_support _ _ _ fun rest _ => ?_
      simp [eagerDeltaROHandler, h1, h2, hfd, hlt_deg, sk]
  · simp only [eagerWStarHandler, h1, h2, ↓reduceIte, PMF.pure_bind]
    exact runWith_eagerWStar_eq_eagerDeltas_hit P d uβ α wStar idStar degVal req cont c flag true
      n pre hpre hc (by omega) [] (fun deltas => by simp [eagerDeltaROHandler, h1, h2]) ih'

private theorem runWith_eagerWStar_eq_eagerDeltas (P : PairingGroupFamily) (d : P.G₀.Desc)
    (uβ : (ZMod (P.G₀.order d))ˣ) (α wStar : ZMod (P.G₀.order d)) (idStar : List Bool)
    (degVal : ℕ) {β : Type} (prog : WordOracleComp Bool β) (rem : ℕ)
    (hrem : prog.IsQueryBounded rem) (c : List (List Bool × ℕ)) (flag : Bool) (pre : List ℕ)
    (hpre : pre.length = c.length) (hc : ∀ e ∈ c, e.2 < P.G₀.order d)
    (hlen : c.length + rem ≤ degVal) :
    have : NeZero (P.G₀.order d) := ⟨(P.G₀.prime_order d).ne_zero⟩
    let q := P.G₀.order d
    let unif := (PMF.uniformOfFintype (ZMod q)).map ZMod.val
    let sk : SecretKey P := ⟨d, (uβ : ZMod q).val, (α - wStar).val⟩
    ((ProbOracleComp.runWith (eagerWStarHandler P idStar sk wStar) prog (c, flag)).bind
      fun (res, s') =>
        let c' := s'.1.map fun e => (e.1, ((e.2 : ZMod q) - wStar).val)
        ((PMF.iid unif (degVal - s'.1.length)).map List.ofFn).map fun rest =>
          (res, (c', s'.2), pre ++ newDeltas q wStar c s'.1 ++ rest)) =
    ((PMF.iid unif (degVal - c.length)).map List.ofFn).bind fun rest =>
      let deltas := pre ++ rest
      let c₀ := c.map fun e => (e.1, ((e.2 : ZMod q) - wStar).val)
      (ProbOracleComp.runWith (fun req st => PMF.pure (eagerDeltaROHandler P d uβ α wStar idStar
        deltas degVal req st)) prog (c₀, flag)).map fun (res, st') => (res, st', deltas) := by
  have : NeZero (P.G₀.order d) := ⟨(P.G₀.prime_order d).ne_zero⟩
  let q := P.G₀.order d
  let unif := (PMF.uniformOfFintype (ZMod q)).map ZMod.val
  simp only [ProbOracleComp.runWith_eq_run_interpret]
  induction hrem generalizing c flag pre with
  | pure a n => simp [newDeltas_self, PMF.pure_bind, ← PMF.bind_pure_comp]
  | liftBind qReq cont n hcont ih =>
    rw [OracleComp.run_interpret_bind, OracleComp.run_interpret_query]
    cases qReq with
    | inl m =>
      simp only [Sum.elim_inl, Nat.add_zero] at hlen
      dsimp only [OracleComp.sumHandler, StateT.lift]
      simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_map,
        Function.comp_def, PMF.bind_bind, PMF.pure_bind]
      conv_rhs =>
        arg 2; ext rest
        rw [OracleComp.run_interpret_bind, OracleComp.run_interpret_query]
        dsimp only [OracleComp.sumHandler, StateT.lift]
        simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.map_bind, PMF.bind_map,
          Function.comp_def, PMF.bind_bind, PMF.pure_bind]
      conv_rhs => rw [PMF.bind_comm _ (ProbComp.unifOracle m)]
      refine PMF.bind_congr_on_support _ _ _ fun x _ => ?_
      have hcomm := ih x c flag pre hpre hc hlen
      simpa only [← PMF.bind_pure_comp, PMF.bind_bind, PMF.pure_bind, Function.comp_def] using
        hcomm
    | inr req =>
      simp only [Sum.elim_inr] at hlen
      conv_rhs =>
        arg 2; ext rest
        rw [OracleComp.run_interpret_bind, OracleComp.run_interpret_query]
        simp only [OracleComp.sumHandler, PMF.monad_bind_eq_bind, PMF.map_bind]
      simp only [OracleComp.sumHandler, PMF.monad_bind_eq_bind, PMF.bind_bind]
      exact runWith_eagerWStar_eq_eagerDeltas_inr P d uβ α wStar idStar degVal req cont c flag _
        pre hpre hc hlen hcont (fun a c₁ flag₁ pre₁ hp₁ hc₁ hlen₁ => by
          simpa only [ProbOracleComp.runWith_eq_run_interpret] using
            ih a c₁ flag₁ pre₁ hp₁ hc₁ hlen₁)

private theorem eagerWStarHandler_length_le (P : PairingGroupFamily) (idStar : List Bool)
    (sk : SecretKey P) (wStar : ZMod (P.G₀.order sk.desc)) {β : Type}
    {prog : WordOracleComp Bool β} {rem : ℕ} (hrem : prog.IsQueryBounded rem)
    (c : List (List Bool × ℕ)) (flag : Bool) (hc : ∀ e ∈ c, e.2 < P.G₀.order sk.desc)
    {res : β} {s' : RealROMState}
    (hs : (res, s') ∈ (ProbOracleComp.runWith (eagerWStarHandler P idStar sk wStar)
      prog (c, flag)).support) :
    s'.1.length ≤ c.length + rem ∧ ∀ e ∈ s'.1, e.2 < P.G₀.order sk.desc := by
  have : NeZero (P.G₀.order sk.desc) := ⟨(P.G₀.prime_order sk.desc).ne_zero⟩
  rw [ProbOracleComp.runWith_eq_run_interpret] at hs
  induction hrem generalizing c flag res s' with
  | pure a n =>
    rw [OracleComp.interpret_pure, StateT.run_pure] at hs
    simp only [Pure.pure, PMF.mem_support_pure_iff] at hs
    cases hs; exact ⟨Nat.le_add_right _ _, hc⟩
  | liftBind qReq cont n _ ih =>
    rw [OracleComp.run_interpret_bind, OracleComp.run_interpret_query] at hs
    simp only [Bind.bind] at hs
    rw [PMF.mem_support_bind_iff] at hs
    rcases hs with ⟨⟨a, s₁⟩, ha, hrest⟩
    cases qReq with
    | inl m =>
      dsimp only [OracleComp.sumHandler, StateT.lift] at ha
      simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure] at ha
      change (a, s₁) ∈ ((ProbComp.unifOracle m).map (·, (c, flag))).support at ha
      rw [PMF.mem_support_map_iff] at ha
      rcases ha with ⟨_, _, hpair⟩; cases hpair
      have hind := ih a c flag hc hrest
      simp only [Sum.elim_inl, Nat.add_zero]
      exact hind
    | inr req =>
      simp only [Sum.elim_inr]
      simp only [OracleComp.sumHandler] at ha
      have hstep : s₁.1.length ≤ c.length + 1 ∧ ∀ e ∈ s₁.1, e.2 < P.G₀.order sk.desc := by
        rcases eagerWStarHandler_step_cache P idStar sk wStar req c flag ha with
          hs₁ | ⟨w, hw, hs₁⟩ <;> rw [hs₁]
        · exact ⟨Nat.le_add_right _ _, hc⟩
        · exact ⟨by simp, fun e he => (List.mem_cons.mp he).elim (· ▸ hw) (hc e)⟩
      have hind := ih a s₁.1 s₁.2 hstep.2 hrest
      exact ⟨hind.1.trans (by omega), hind.2⟩

private noncomputable def skEagerDeltasInner (P : PairingGroupFamily) (A : SelectiveROMIBEAdversary)
    (bit : Bool) (n : ℕ) (d : P.G₀.Desc) (idStar st₀ : List Bool) (degVal : ℕ) : Game :=
  have : NeZero (P.G₀.order d) := ⟨(P.G₀.prime_order d).ne_zero⟩
  do
  let q := P.G₀.order d
  let uβ ← PMF.uniformOfFintype (ZMod q)ˣ
  let α ← PMF.uniformOfFintype (ZMod q)
  let wStar ← PMF.uniformOfFintype (ZMod q)
  let deltas ← (PMF.iid ((PMF.uniformOfFintype (ZMod q)).map ZMod.val) degVal).map List.ofFn
  let (pk, _) := skKeyGenPair P d (uβ : ZMod q).val (α - wStar).val
  let (chOut, s₁) ← ProbOracleComp.runWith
    (fun req st => PMF.pure (eagerDeltaROHandler P d uβ α wStar idStar deltas degVal req st))
    (A.choose n st₀ (encPublicKey P pk)) ([], false)
  let ((m₀, m₁), st₁) := chOut
  let mNat := if bit then m₁ else m₀
  let mWord := P.GT.smul (d, mNat, P.GT.toFamily.encode d (P.GT.generator d))
  let r' ← PMF.uniformOfFintype (ZMod q)
  let ct := skEncryptWord P pk wStar.val r'.val mWord
  let (b', s₃) ← ProbOracleComp.runWith
    (fun req st => PMF.pure (eagerDeltaROHandler P d uβ α wStar idStar deltas degVal req st))
    (A.guess n st₁ (encCiphertextWord ct)) s₁
  return (b' && !s₃.2)

private theorem skEagerWStarInner_guess_eq_eagerDeltas (P : PairingGroupFamily)
    (A : SelectiveROMIBEAdversary) (bit : Bool) (n : ℕ) (d : P.G₀.Desc) (idStar st₀ : List Bool)
    (deg₁ deg₂ degVal : ℕ) (hdeg : deg₁ + deg₂ ≤ degVal)
    (uβ : (ZMod (P.G₀.order d))ˣ) (α wStar : ZMod (P.G₀.order d))
    (hq₁ : let pk := (skKeyGenPair P d (uβ : ZMod (P.G₀.order d)).val (α - wStar).val).1
      (A.choose n st₀ (encPublicKey P pk)).IsQueryBounded deg₁)
    (hq₂ : ∀ st₁ ct, (∃ u : P.G₁.Carrier d, ct.uWord = P.G₁.encode d u) →
      (∃ v : P.GT.Carrier d, ct.vWord = P.GT.encode d v) →
      (∃ chOut s₁, (chOut, s₁) ∈ (ProbOracleComp.runWith
        (eagerWStarHandler P idStar ⟨d, (uβ : ZMod (P.G₀.order d)).val, (α - wStar).val⟩ wStar)
        (A.choose n st₀ (encPublicKey P
          (skKeyGenPair P d (uβ : ZMod (P.G₀.order d)).val (α - wStar).val).1))
        ([], false)).support ∧ st₁ = chOut.2) →
      (A.guess n st₁ (encCiphertextWord ct)).IsQueryBounded deg₂)
    (chOut : (ℕ × ℕ) × List Bool) (s₁ : RealROMState) (pre : List ℕ)
    (hpre : pre.length = s₁.1.length)
    (hs₁ : (chOut, s₁) ∈ (ProbOracleComp.runWith
      (eagerWStarHandler P idStar ⟨d, (uβ : ZMod (P.G₀.order d)).val, (α - wStar).val⟩ wStar)
      (A.choose n st₀ (encPublicKey P
        (skKeyGenPair P d (uβ : ZMod (P.G₀.order d)).val (α - wStar).val).1))
      ([], false)).support) :
    have : NeZero (P.G₀.order d) := ⟨(P.G₀.prime_order d).ne_zero⟩
    let q := P.G₀.order d
    let unif := (PMF.uniformOfFintype (ZMod q)).map ZMod.val
    let pk := (skKeyGenPair P d (uβ : ZMod q).val (α - wStar).val).1
    let sk : SecretKey P := ⟨d, (uβ : ZMod q).val, (α - wStar).val⟩
    let c' := s₁.1.map fun e => (e.1, ((e.2 : ZMod q) - wStar).val)
    let mNat := if bit then chOut.1.2 else chOut.1.1
    let mWord := P.GT.smul (d, mNat, P.GT.toFamily.encode d (P.GT.generator d))
    (PMF.uniformOfFintype (ZMod q)).bind (fun r' =>
      let ct := skEncryptWord P pk wStar.val r'.val mWord
      (ProbOracleComp.runWith (eagerWStarHandler P idStar sk wStar)
        (A.guess n chOut.2 (encCiphertextWord ct)) s₁).bind fun (b', s₃) =>
        PMF.pure (b' && !s₃.2)) =
    ((PMF.iid unif (degVal - s₁.1.length)).map List.ofFn).bind fun rest =>
      let deltas := pre ++ rest
      (PMF.uniformOfFintype (ZMod q)).bind fun r' =>
        let ct := skEncryptWord P pk wStar.val r'.val mWord
        (ProbOracleComp.runWith (fun req st => PMF.pure (eagerDeltaROHandler P d uβ α wStar
          idStar deltas degVal req st))
          (A.guess n chOut.2 (encCiphertextWord ct)) (c', s₁.2)).bind fun (b', s₃) =>
          PMF.pure (b' && !s₃.2) := by
  have : NeZero (P.G₀.order d) := ⟨(P.G₀.prime_order d).ne_zero⟩
  let q := P.G₀.order d
  let unif := (PMF.uniformOfFintype (ZMod q)).map ZMod.val
  let pk := (skKeyGenPair P d (uβ : ZMod q).val (α - wStar).val).1
  let sk : SecretKey P := ⟨d, (uβ : ZMod q).val, (α - wStar).val⟩
  have hinv := eagerWStarHandler_length_le P idStar sk wStar hq₁ [] false
    (fun _ hx => by simp at hx) hs₁
  simp only [List.length_nil, Nat.zero_add] at hinv
  dsimp only [q, unif, pk, sk]
  rw [PMF.bind_comm ((PMF.iid ((PMF.uniformOfFintype (ZMod (P.G₀.order d))).map ZMod.val)
    (degVal - s₁.1.length)).map List.ofFn)]
  refine PMF.bind_congr_on_support _ _ _ fun r' _ => ?_
  let mNat := if bit then chOut.1.2 else chOut.1.1
  let mWord := P.GT.smul (d, mNat, P.GT.toFamily.encode d (P.GT.generator d))
  let ct := skEncryptWord P pk wStar.val r'.val mWord
  have hct : (∃ u : P.G₁.Carrier d, ct.uWord = P.G₁.encode d u) ∧
      ∃ v : P.GT.Carrier d, ct.vWord = P.GT.encode d v := by
    refine ⟨⟨r' • ((α - wStar) • P.G₁.generator d + wStar • P.G₁.generator d),
        by simp [ct, skEncryptWord, pk, skKeyGenPair, P.G₁.smul_encode, P.G₁.add_encode]⟩,
      ⟨(mNat : ZMod q) • P.GT.generator d +
          (r' * (uβ : ZMod q)) • P.GT.generator d,
        by simp [ct, skEncryptWord, pk, skKeyGenPair, mWord, P.G₀.smul_encode, P.GT.smul_encode,
          P.GT.add_encode, P.pairEncoded_encode, map_smul, P.pair_generator, smul_smul]⟩⟩
  have hqGuess := hq₂ chOut.2 ct hct.1 hct.2 ⟨chOut, s₁, hs₁, rfl⟩
  have h2 := runWith_eagerWStar_eq_eagerDeltas P d uβ α wStar idStar degVal
    (A.guess n chOut.2 (encCiphertextWord ct)) deg₂ hqGuess s₁.1 s₁.2 pre hpre hinv.2
    (by omega)
  have hpost := congrArg (PMF.map fun (res : Bool × RealROMState × List ℕ) => res.1)
    (congrArg (PMF.map fun (b', st, dl) => (b' && !st.2, st, dl)) h2)
  dsimp only [q, unif, pk, sk, mNat, mWord, ct] at hpost ⊢
  simp only [PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def, PMF.bind_const] at hpost
  simp only [PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
  exact hpost

private theorem skEagerWStarInner_eq_eagerDeltas (P : PairingGroupFamily)
    (A : SelectiveROMIBEAdversary) (bit : Bool) (n : ℕ) (d : P.G₀.Desc) (idStar st₀ : List Bool)
    (deg₁ deg₂ degVal : ℕ) (hdeg : deg₁ + deg₂ ≤ degVal)
    (hq₁ : ∀ uβ : (ZMod (P.G₀.order d))ˣ, ∀ s : ZMod (P.G₀.order d),
      let pk := (skKeyGenPair P d (uβ : ZMod (P.G₀.order d)).val s.val).1
      (A.choose n st₀ (encPublicKey P pk)).IsQueryBounded deg₁)
    (hq₂ : ∀ uβ : (ZMod (P.G₀.order d))ˣ, ∀ s wStar : ZMod (P.G₀.order d),
      ∀ st₁ ct, (∃ u : P.G₁.Carrier d, ct.uWord = P.G₁.encode d u) →
        (∃ v : P.GT.Carrier d, ct.vWord = P.GT.encode d v) →
        (∃ chOut s₁, (chOut, s₁) ∈ (ProbOracleComp.runWith
          (eagerWStarHandler P idStar ⟨d, (uβ : ZMod (P.G₀.order d)).val, s.val⟩ wStar)
          (A.choose n st₀ (encPublicKey P
            (skKeyGenPair P d (uβ : ZMod (P.G₀.order d)).val s.val).1)) ([], false)).support ∧
          st₁ = chOut.2) →
        (A.guess n st₁ (encCiphertextWord ct)).IsQueryBounded deg₂) :
    skEagerWStarInner P A bit n d idStar st₀ =
      skEagerDeltasInner P A bit n d idStar st₀ degVal := by
  have : NeZero (P.G₀.order d) := ⟨(P.G₀.prime_order d).ne_zero⟩
  let q := P.G₀.order d
  let unif := (PMF.uniformOfFintype (ZMod q)).map ZMod.val
  unfold skEagerWStarInner skEagerDeltasInner
  simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
  refine PMF.bind_congr_on_support _ _ _ fun uβ _ => ?_
  rw [PMF.bind_comm (PMF.uniformOfFintype (ZMod q))]
  have hshift : ∀ wStar : ZMod q,
      (PMF.uniformOfFintype (ZMod q)).map (· - wStar) = PMF.uniformOfFintype (ZMod q) :=
    fun wStar => PMF.uniformOfFintype_map_equiv (Equiv.subRight wStar)
  conv_lhs =>
    arg 2; ext wStar
    arg 1; rw [← hshift wStar]
  conv_lhs =>
    arg 2; ext wStar
    rw [PMF.bind_map]
    dsimp only [Function.comp_def]
  rw [PMF.bind_comm (PMF.uniformOfFintype (ZMod q))]
  refine PMF.bind_congr_on_support _ _ _ fun α _ => ?_
  refine PMF.bind_congr_on_support _ _ _ fun wStar _ => ?_
  let pk := (skKeyGenPair P d (uβ : ZMod q).val (α - wStar).val).1
  let sk : SecretKey P := ⟨d, (uβ : ZMod q).val, (α - wStar).val⟩
  have h1 := runWith_eagerWStar_eq_eagerDeltas P d uβ α wStar idStar degVal
    (A.choose n st₀ (encPublicKey P pk)) deg₁ (hq₁ uβ (α - wStar)) [] false [] rfl
    (fun _ hx => by simp at hx) (by simp; omega)
  simp only [List.length_nil, Nat.sub_zero, List.nil_append, List.map_nil] at h1
  have hL :
      ((ProbOracleComp.runWith (eagerWStarHandler P idStar sk wStar)
          (A.choose n st₀ (encPublicKey P pk)) ([], false)).bind fun (chOut, s₁) =>
        let mNat := if bit then chOut.1.2 else chOut.1.1
        let mWord := P.GT.smul (d, mNat, P.GT.toFamily.encode d (P.GT.generator d))
        (PMF.uniformOfFintype (ZMod q)).bind fun r' =>
          let ct := skEncryptWord P pk wStar.val r'.val mWord
          (ProbOracleComp.runWith (eagerWStarHandler P idStar sk wStar)
            (A.guess n chOut.2 (encCiphertextWord ct)) s₁).bind fun (b', s₃) =>
            PMF.pure (b' && !s₃.2)) =
      (((ProbOracleComp.runWith (eagerWStarHandler P idStar sk wStar)
          (A.choose n st₀ (encPublicKey P pk)) ([], false)).bind fun (chOut, s₁) =>
        let c' := s₁.1.map fun e => (e.1, ((e.2 : ZMod q) - wStar).val)
        ((PMF.iid unif (degVal - s₁.1.length)).map List.ofFn).map fun rest =>
          (chOut, (c', s₁.2), newDeltas q wStar [] s₁.1 ++ rest)).bind fun (chOut, st₁, deltas) =>
        let mNat := if bit then chOut.1.2 else chOut.1.1
        let mWord := P.GT.smul (d, mNat, P.GT.toFamily.encode d (P.GT.generator d))
        (PMF.uniformOfFintype (ZMod q)).bind fun r' =>
          let ct := skEncryptWord P pk wStar.val r'.val mWord
          (ProbOracleComp.runWith (fun req st => PMF.pure (eagerDeltaROHandler P d uβ α wStar
            idStar deltas degVal req st))
            (A.guess n chOut.2 (encCiphertextWord ct)) st₁).bind fun (b', s₃) =>
            PMF.pure (b' && !s₃.2)) := by
    simp only [PMF.bind_map, Function.comp_def, PMF.bind_bind]
    refine PMF.bind_congr_on_support _ _ _ fun ⟨chOut, s₁⟩ hs₁ => ?_
    have hg := skEagerWStarInner_guess_eq_eagerDeltas P A bit n d idStar st₀ deg₁ deg₂ degVal hdeg
      uβ α wStar (hq₁ uβ (α - wStar)) (hq₂ uβ (α - wStar) wStar) chOut s₁
      (newDeltas q wStar [] s₁.1) (newDeltas_nil_length wStar s₁.1) hs₁
    simp only [PMF.bind_map, Function.comp_def] at hg
    exact hg
  rw [hL, h1, PMF.bind_bind]
  refine PMF.bind_congr_on_support _ _ _ fun deltas _ => ?_
  rw [PMF.bind_map]
  rfl

/-! ### Hop 3 (eager `deltas` vs `bdhiRealGame` via `Bad` event) -/

private theorem eagerDelta_eq_simROHandler_step (P : PairingGroupFamily) (d : P.G₀.Desc)
    (degVal : ℕ) (uβ : (ZMod (P.G₀.order d))ˣ) (α wStar r cand : ZMod (P.G₀.order d))
    (idStar : List Bool) (deltas : List ℕ) (hlen : deltas.length = degVal)
    (hbad1 : ∀ m ∈ deltas, α + (m : ZMod (P.G₀.order d)) ≠ 0)
    (req : Bool × List Bool) (st : RealROMState) (hstLen : st.1.length < degVal)
    (hstMem : ∀ e ∈ st.1, ∃ m ∈ deltas, (m : ZMod (P.G₀.order d)) = (e.2 : ZMod (P.G₀.order d))) :
    let q := P.G₀.order d
    let uProd : (ZMod q)ˣ := Units.mk0 (deltas.map fun (m : ℕ) => α + (m : ZMod q)).prod
      (List.prod_ne_zero fun h0 => by
        rw [List.mem_map] at h0; rcases h0 with ⟨m, hm, hm0⟩; exact hbad1 m hm hm0)
    let inp : BDHIInput P := ⟨d, bdhiPowers P d degVal α,
      P.G₁.encode d (α • P.G₁.generator d), P.G₁.encode d (r • P.G₁.generator d),
      P.GT.encode d (cand • P.GT.generator d)⟩
    let f := polyProd q (uβ : ZMod q).val deltas
    simROHandler P (g₀EncodeBound P.G₀ d) inp idStar wStar.val deltas f degVal req st =
      eagerDeltaROHandler P d (uβ * uProd) α wStar idStar deltas degVal req st := by
  have : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  have hq : 0 < P.G₀.order d := (P.G₀.prime_order d).pos
  let q := P.G₀.order d
  let uProd : (ZMod q)ˣ := Units.mk0 (deltas.map fun (m : ℕ) => α + (m : ZMod q)).prod
    (List.prod_ne_zero fun h0 => by
      rw [List.mem_map] at h0; rcases h0 with ⟨m, hm, hm0⟩; exact hbad1 m hm hm0)
  let f := polyProd q (uβ : ZMod q).val deltas
  have hprod_eq : polyEvalZMod q f α = ((uβ * uProd : (ZMod q)ˣ) : ZMod q) := by
    rw [polyEvalZMod_polyProd hq, Units.val_mul, ZMod.natCast_zmod_val]; rfl
  have hExtEq (Δ : ℕ) (hΔ : ∃ m ∈ deltas, (m : ZMod q) = (Δ : ZMod q)) :
      polyEvalG₀ P.G₀ (g₀EncodeBound P.G₀ d) d (bdhiPowers P d degVal α) (polyDivLinear q Δ f).1 =
        skExtract P ⟨d, ((uβ * uProd : (ZMod q)ˣ) : ZMod q).val, (α - wStar).val⟩
          ((wStar.val + Δ) % q) := by
    rcases hΔ with ⟨m, hm, hmEq⟩
    have hne : α + (Δ : ZMod q) ≠ 0 := by rw [← hmEq]; exact hbad1 m hm
    have hne' : ((((α - wStar).val + ((wStar.val + Δ) % q) : ℕ) : ZMod q)) ≠ 0 := by
      have hcast :
          ((((α - wStar).val + ((wStar.val + Δ) % q) : ℕ) : ZMod q)) = α + (Δ : ZMod q) := by
        simp only [Nat.cast_add, ZMod.natCast_mod, ZMod.natCast_zmod_val]; ring
      rw [hcast]; exact hne
    rw [polyEvalG₀_polyDivLinear_eq P d degVal (uβ : ZMod q).val Δ α deltas hlen.le ⟨m, hm, hmEq⟩
      hne, skExtract_eq_encode P _ _ hne']
    have hcast' :
        (((α - wStar).val : ZMod q) + (((wStar.val + Δ) % q : ℕ) : ZMod q)) =
          α + (Δ : ZMod q) := by
      simp only [ZMod.natCast_mod, Nat.cast_add, ZMod.natCast_zmod_val]; ring
    dsimp only [f] at hprod_eq
    simp only [toParams, Params.extractKey, smul_smul]
    rw [hcast', hprod_eq, ZMod.natCast_zmod_val, mul_comm]
  unfold simROHandler eagerDeltaROHandler
  cases h1 : req.1 <;> cases h2 : (req.2 == idStar)
  · simp [Nat.mod_eq_of_lt (ZMod.val_lt wStar)]
  · simp [Nat.mod_eq_of_lt (ZMod.val_lt wStar)]
  · simp only [↓reduceIte, Bool.false_eq_true]
    cases hfd : st.1.find? (fun e => req.2 == e.1) with
    | some p => exact congrArg (·, st) (hExtEq p.2 (hstMem p (List.mem_of_find?_eq_some hfd)))
    | none =>
      have hlt_d : st.1.length < deltas.length := hlen ▸ hstLen
      have hmem : ∃ m ∈ deltas, (m : ZMod q) = ((deltas.getD st.1.length 0 % q : ℕ) : ZMod q) :=
        ⟨deltas[st.1.length], List.getElem_mem hlt_d, by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt_d]
          simp [ZMod.natCast_mod]⟩
      simp only [hstLen, ↓reduceIte]
      exact congrArg (·, ((req.2, deltas.getD st.1.length 0 % q) :: st.1, st.2))
        (hExtEq (deltas.getD st.1.length 0 % q) hmem)
  · simp

private theorem eagerDeltaROHandler_step_inv (P : PairingGroupFamily) (d : P.G₀.Desc)
    (u : (ZMod (P.G₀.order d))ˣ) (α wStar : ZMod (P.G₀.order d)) (idStar : List Bool)
    (deltas : List ℕ) (degVal : ℕ) (hlen : deltas.length = degVal) (req : Bool × List Bool)
    (c : List (List Bool × ℕ)) (flag : Bool)
    (hcMem : ∀ e ∈ c, ∃ m ∈ deltas, (m : ZMod (P.G₀.order d)) = (e.2 : ZMod (P.G₀.order d))) :
    let out := eagerDeltaROHandler P d u α wStar idStar deltas degVal req (c, flag)
    out.2.1.length ≤ c.length + 1 ∧
      ∀ e ∈ out.2.1, ∃ m ∈ deltas, (m : ZMod (P.G₀.order d)) = (e.2 : ZMod (P.G₀.order d)) := by
  intro out
  cases h1 : req.1 <;> cases h2 : (req.2 == idStar) <;>
    simp only [out, eagerDeltaROHandler, h1, h2, Bool.false_eq_true, ↓reduceIte]
  · cases hfd : c.find? (fun e => req.2 == e.1)
    · by_cases hlt' : c.length < degVal <;> simp only [hlt', ↓reduceIte]
      · refine ⟨by simp, fun e he => ?_⟩
        rcases List.mem_cons.mp he with rfl | he
        · exact ⟨deltas[c.length], List.getElem_mem (hlen ▸ hlt'), by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hlen ▸ hlt')]
            simp [ZMod.natCast_mod]⟩
        · exact hcMem e he
      · exact ⟨Nat.le_add_right _ _, hcMem⟩
    · exact ⟨Nat.le_add_right _ _, hcMem⟩
  · exact ⟨Nat.le_add_right _ _, hcMem⟩
  · cases hfd : c.find? (fun e => req.2 == e.1)
    · by_cases hlt' : c.length < degVal <;> simp only [hlt', ↓reduceIte]
      · refine ⟨by simp, fun e he => ?_⟩
        rcases List.mem_cons.mp he with rfl | he
        · exact ⟨deltas[c.length], List.getElem_mem (hlen ▸ hlt'), by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hlen ▸ hlt')]
            simp [ZMod.natCast_mod]⟩
        · exact hcMem e he
      · exact ⟨Nat.le_add_right _ _, hcMem⟩
    · exact ⟨Nat.le_add_right _ _, hcMem⟩
  · exact ⟨Nat.le_add_right _ _, hcMem⟩

private theorem simROHandler_eq_eagerDeltaROHandler_run (P : PairingGroupFamily) (d : P.G₀.Desc)
    (degVal : ℕ) (uβ : (ZMod (P.G₀.order d))ˣ) (α wStar r cand : ZMod (P.G₀.order d))
    (idStar : List Bool) (deltas : List ℕ) (hlen : deltas.length = degVal)
    (hbad1 : ∀ m ∈ deltas, α + (m : ZMod (P.G₀.order d)) ≠ 0)
    {β : Type} (prog : WordOracleComp Bool β) (rem : ℕ) (hrem : prog.IsQueryBounded rem)
    (c : List (List Bool × ℕ)) (flag : Bool) (hc : c.length + rem ≤ degVal)
    (hcMem : ∀ e ∈ c, ∃ m ∈ deltas, (m : ZMod (P.G₀.order d)) = (e.2 : ZMod (P.G₀.order d))) :
    let q := P.G₀.order d
    have : Fact q.Prime := ⟨P.G₀.prime_order d⟩
    let uProd : (ZMod q)ˣ := Units.mk0 (deltas.map fun (m : ℕ) => α + (m : ZMod q)).prod
      (List.prod_ne_zero fun h0 => by
        rw [List.mem_map] at h0; rcases h0 with ⟨m, hm, hm0⟩; exact hbad1 m hm hm0)
    let inp : BDHIInput P := ⟨d, bdhiPowers P d degVal α,
      P.G₁.encode d (α • P.G₁.generator d), P.G₁.encode d (r • P.G₁.generator d),
      P.GT.encode d (cand • P.GT.generator d)⟩
    let f := polyProd q (uβ : ZMod q).val deltas
    ProbOracleComp.runWith (fun req st => PMF.pure (simROHandler P (g₀EncodeBound P.G₀ d) inp
        idStar wStar.val deltas f degVal req st)) prog (c, flag) =
      ProbOracleComp.runWith (fun req st => PMF.pure (eagerDeltaROHandler P d (uβ * uProd) α
        wStar idStar deltas degVal req st)) prog (c, flag) := by
  have : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  dsimp only
  rw [ProbOracleComp.runWith_eq_run_interpret, ProbOracleComp.runWith_eq_run_interpret]
  induction hrem generalizing c flag with
  | pure a n => rfl
  | liftBind qReq cont n _ ih =>
    rw [OracleComp.run_interpret_bind, OracleComp.run_interpret_query,
      OracleComp.run_interpret_bind, OracleComp.run_interpret_query]
    cases qReq with
    | inl m =>
      simp only [Sum.elim_inl, Nat.add_zero] at hc
      dsimp only [OracleComp.sumHandler, StateT.lift]
      simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind]
      exact PMF.bind_congr_on_support _ _ _ fun x _ => ih x c flag hc hcMem
    | inr req =>
      simp only [Sum.elim_inr] at hc
      simp only [OracleComp.sumHandler]
      have hlt : c.length < degVal := by omega
      have hstep := eagerDelta_eq_simROHandler_step P d degVal uβ α wStar r cand idStar deltas
        hlen hbad1 req (c, flag) hlt hcMem
      dsimp only at hstep
      rw [hstep]
      let uProd : (ZMod (P.G₀.order d))ˣ := Units.mk0
        (deltas.map fun (m : ℕ) => α + (m : ZMod (P.G₀.order d))).prod
        (List.prod_ne_zero fun h0 => by
          rw [List.mem_map] at h0; rcases h0 with ⟨m, hm, hm0⟩; exact hbad1 m hm hm0)
      let out := eagerDeltaROHandler P d (uβ * uProd) α wStar idStar deltas degVal req (c, flag)
      obtain ⟨hlen2, hmem2⟩ := eagerDeltaROHandler_step_inv P d (uβ * uProd) α wStar idStar
        deltas degVal hlen req c flag hcMem
      simp only [PMF.monad_bind_eq_bind, PMF.pure_bind]
      exact ih out.1 out.2.1 out.2.2 (by dsimp only [out]; omega) hmem2

private noncomputable def bdhiIdealInner (P : PairingGroupFamily) (A : SelectiveROMIBEAdversary)
    (bit : Bool) (n : ℕ) (d : P.G₀.Desc) (idStar st₀ : List Bool) (degVal : ℕ) : Game :=
  have : NeZero (P.G₀.order d) := ⟨(P.G₀.prime_order d).ne_zero⟩
  do
  let q := P.G₀.order d
  let α ← PMF.uniformOfFintype (ZMod q)
  let r ← PMF.uniformOfFintype (ZMod q)
  let uβ ← PMF.uniformOfFintype (ZMod q)ˣ
  let wStar ← PMF.uniformOfFintype (ZMod q)
  let deltas ← (PMF.iid ((PMF.uniformOfFintype (ZMod q)).map ZMod.val) degVal).map List.ofFn
  let inp : BDHIInput P := ⟨d, bdhiPowers P d degVal α,
    P.G₁.encode d (α • P.G₁.generator d), P.G₁.encode d (r • P.G₁.generator d),
    P.GT.encode d ((r * α⁻¹) • P.GT.generator d)⟩
  let cap := g₀EncodeBound P.G₀ d
  let f := polyProd q (uβ : ZMod q).val deltas
  let pkSim := simPublicKey P cap inp wStar.val f
  if inp.uWord == P.G₁.toFamily.encode d 0 ∨ f.headD 0 % q = 0 ∨
      pkSim.g₁Word == P.G₀.encode d 0 then PMF.pure false
  else
    let (chOut, s₁) ← ProbOracleComp.runWith
      (fun req st => PMF.pure (simROHandler P cap inp idStar wStar.val deltas f degVal req st))
      (A.choose n st₀ (encPublicKey P pkSim)) ([], false)
    let ((m₀, m₁), st₁) := chOut
    let mNat := if bit then m₁ else m₀
    let ct := bdheChallengeCt P cap inp f mNat
    let (b', s₂) ← ProbOracleComp.runWith
      (fun req st => PMF.pure (simROHandler P cap inp idStar wStar.val deltas f degVal req st))
      (A.guess n st₁ (encCiphertextWord ct)) s₁
    PMF.pure (b' && !s₂.2)

open Classical in
private theorem closeTo_bind_off_event {α β : Type} (μ : PMF α) (bad : Set α)
    (f g : α → PMF β) (h : ∀ a ∈ μ.support, a ∉ bad → f a = g a) :
    CloseTo (μ.bind f) (μ.bind g) (μ.toOuterMeasure bad) := by
  let pF := μ.bind fun a => (f a).map (a, ·)
  let pG := μ.bind fun a => (g a).map (a, ·)
  have h1 : CloseTo pF pG (pF.toOuterMeasure {p : α × β | p.1 ∈ bad}) := by
    refine CloseTo.of_le_off_event {p : α × β | p.1 ∈ bad} fun ⟨a, b⟩ ha => ?_
    change a ∉ bad at ha
    simp only [pF, pG, PMF.bind_apply]
    refine tsum_le_tsum fun a₁ => ?_
    by_cases h1 : a₁ = a
    · rw [h1]
      by_cases hmem : a ∈ μ.support
      · rw [h a hmem ha]
      · simp only [PMF.mem_support_iff, not_not] at hmem; simp [hmem]
    · simp [PMF.map_apply, Ne.symm h1]
  have hprob : pF.toOuterMeasure {p : α × β | p.1 ∈ bad} = μ.toOuterMeasure bad := by
    simp only [pF, PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_map_apply]
    refine tsum_congr fun a => ?_
    by_cases ha : a ∈ bad
    · have huniv : (Prod.mk a ⁻¹' {p : α × β | p.1 ∈ bad}) = Set.univ := by ext; simp [ha]
      rw [PMF.toOuterMeasure_apply]
      simp [huniv, ha]
    · have hempty : (Prod.mk a ⁻¹' {p : α × β | p.1 ∈ bad}) = ∅ := by ext; simp [ha]
      simp [hempty, ha]
  have hmp (p : PMF β) : PMF.map (fun x => x) p = p := PMF.map_id p
  rw [hprob] at h1
  simpa [pF, pG, PMF.map_bind, PMF.map_comp, Function.comp_def, hmp] using
    h1.map Prod.snd

open Classical in
private theorem iid_exists_prob_le {γ : Type} (μ : PMF γ) (P : γ → Prop) (k : ℕ) :
    (PMF.iid μ k).toOuterMeasure {v : Fin k → γ | ∃ i, P (v i)} ≤
      (k : ℝ≥0∞) * μ.toOuterMeasure {x | P x} := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iid_succ_eq_bind', PMF.toOuterMeasure_bind_apply]
    have hstep (x : γ) :
        ((PMF.iid μ k).map (Fin.cons x)).toOuterMeasure {v | ∃ i, P (v i)} ≤
          (if P x then (1 : ℝ≥0∞) else 0) + (k : ℝ≥0∞) * μ.toOuterMeasure {y | P y} := by
      rw [PMF.toOuterMeasure_map_apply]
      by_cases hx : P x
      · simp only [hx, ↓reduceIte]
        exact (PMF.toOuterMeasure_le_one _ _).trans le_self_add
      · simp only [hx, ↓reduceIte, zero_add]
        have hsub : (Fin.cons x ⁻¹' {v : Fin (k + 1) → γ | ∃ i, P (v i)}) ⊆
            {v' : Fin k → γ | ∃ j, P (v' j)} := by
          intro v' hv'
          rcases hv' with ⟨i, hi⟩
          cases i using Fin.cases with
          | zero => exact absurd hi hx
          | succ j => exact ⟨j, hi⟩
        exact (MeasureTheory.measure_mono hsub).trans ih
    calc ∑' x, μ x * ((PMF.iid μ k).map (Fin.cons x)).toOuterMeasure {v | ∃ i, P (v i)}
        ≤ ∑' x, (μ x * (if P x then (1 : ℝ≥0∞) else 0) +
            μ x * ((k : ℝ≥0∞) * μ.toOuterMeasure {y | P y})) := by
          refine tsum_le_tsum fun x => ?_
          rw [← mul_add]
          exact mul_le_mul_right (hstep x) (μ x)
      _ = μ.toOuterMeasure {x | P x} + (k : ℝ≥0∞) * μ.toOuterMeasure {y | P y} := by
          rw [tsum_add, ENNReal.tsum_mul_right, μ.tsum_coe, one_mul,
            PMF.toOuterMeasure_apply]
          congr 1
          refine tsum_congr fun x => ?_
          by_cases hx : P x <;> simp [hx]
      _ = ((k + 1 : ℕ) : ℝ≥0∞) * μ.toOuterMeasure {x | P x} := by
          rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]

private theorem badEvent_prob_le (q degVal : ℕ) [Fact q.Prime] :
    let law : PMF (ZMod q × List ℕ) :=
      (PMF.uniformOfFintype (ZMod q)).bind fun α =>
        ((PMF.iid ((PMF.uniformOfFintype (ZMod q)).map ZMod.val) degVal).map List.ofFn).map
          fun deltas => (α, deltas)
    law.toOuterMeasure {p | p.1 = 0 ∨ (∃ m ∈ p.2, (m : ZMod q) = 0) ∨
        (∃ m ∈ p.2, p.1 + (m : ZMod q) = 0)} ≤
      ((2 * degVal + 1 : ℕ) : ℝ≥0∞) / q := by
  intro law
  have hq : 0 < q := (Fact.out : q.Prime).pos
  have hlaw : law = ((PMF.uniformOfFintype (ZMod q)).bind fun α =>
      (PMF.iid (PMF.uniformOfFintype (ZMod q)) degVal).map fun v =>
        (α, List.ofFn fun i => (v i).val)) := by
    simp [law, iid_map', PMF.map_comp, Function.comp_def]
  rw [hlaw, PMF.toOuterMeasure_bind_apply]
  have hunif_sing (c : ZMod q) : (PMF.uniformOfFintype (ZMod q)).toOuterMeasure {x | x = c} =
      (1 : ℝ≥0∞) / q := by
    rw [show {x : ZMod q | x = c} = {c} from rfl, PMF.toOuterMeasure_apply_singleton,
      PMF.uniformOfFintype_apply, ZMod.card, one_div]
  have hcond (α : ZMod q) :
      ((PMF.iid (PMF.uniformOfFintype (ZMod q)) degVal).map fun v =>
        (α, List.ofFn fun i => (v i).val)).toOuterMeasure
        {p | p.1 = 0 ∨ (∃ m ∈ p.2, (m : ZMod q) = 0) ∨ (∃ m ∈ p.2, p.1 + (m : ZMod q) = 0)} ≤
      (if α = 0 then (1 : ℝ≥0∞) else 0) +
        ((degVal : ℝ≥0∞) * ((1 : ℝ≥0∞) / q) + (degVal : ℝ≥0∞) * ((1 : ℝ≥0∞) / q)) := by
    rw [PMF.toOuterMeasure_map_apply]
    by_cases hα : α = 0
    · simp only [hα, ↓reduceIte]
      exact (PMF.toOuterMeasure_le_one _ _).trans le_self_add
    · simp only [hα, ↓reduceIte, zero_add]
      have hsub : (fun v : Fin degVal → ZMod q => (α, List.ofFn fun i => (v i).val)) ⁻¹'
          {p | p.1 = 0 ∨ (∃ m ∈ p.2, (m : ZMod q) = 0) ∨ (∃ m ∈ p.2, p.1 + (m : ZMod q) = 0)} ⊆
          {v | ∃ i, v i = 0} ∪ {v | ∃ i, α + v i = 0} := by
        intro v hv
        rcases hv with h0 | ⟨m, hm, hm0⟩ | ⟨m, hm, hm0⟩
        · exact absurd h0 hα
        · left; rw [List.mem_ofFn] at hm; rcases hm with ⟨i, rfl⟩
          exact ⟨i, by simpa [ZMod.natCast_zmod_val] using hm0⟩
        · right; rw [List.mem_ofFn] at hm; rcases hm with ⟨i, rfl⟩
          exact ⟨i, by simpa [ZMod.natCast_zmod_val] using hm0⟩
      refine (MeasureTheory.measure_mono hsub).trans
        ((MeasureTheory.measure_union_le _ _).trans ?_)
      have h1 := iid_exists_prob_le (PMF.uniformOfFintype (ZMod q)) (fun x => x = 0) degVal
      have h2 := iid_exists_prob_le (PMF.uniformOfFintype (ZMod q)) (fun x => α + x = 0) degVal
      rw [hunif_sing 0] at h1
      have hs2 : {x : ZMod q | α + x = 0} = {x | x = -α} := by
        ext x; rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, add_comm, add_eq_zero_iff_eq_neg]
      rw [hs2, hunif_sing (-α)] at h2
      exact add_le_add h1 h2
  calc ∑' α, (PMF.uniformOfFintype (ZMod q)) α *
        ((PMF.iid (PMF.uniformOfFintype (ZMod q)) degVal).map _).toOuterMeasure _
      ≤ ∑' α, ((PMF.uniformOfFintype (ZMod q)) α * (if α = 0 then (1 : ℝ≥0∞) else 0) +
          (PMF.uniformOfFintype (ZMod q)) α *
            ((degVal : ℝ≥0∞) * ((1 : ℝ≥0∞) / q) + (degVal : ℝ≥0∞) * ((1 : ℝ≥0∞) / q))) := by
        refine tsum_le_tsum fun α => ?_
        rw [← mul_add]; exact mul_le_mul_right (hcond α) _
    _ = ((1 : ℝ≥0∞) / q) +
        ((degVal : ℝ≥0∞) * ((1 : ℝ≥0∞) / q) + (degVal : ℝ≥0∞) * ((1 : ℝ≥0∞) / q)) := by
        rw [tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
        congr 1
        rw [← hunif_sing 0, PMF.toOuterMeasure_apply]
        refine tsum_congr fun a => ?_
        by_cases ha : a = 0 <;> simp [ha]
    _ = ((2 * degVal + 1 : ℕ) : ℝ≥0∞) / q := by
        simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, div_eq_mul_inv]
        ring

private theorem eagerDeltaROHandler_length_mem_le (P : PairingGroupFamily) (d : P.G₀.Desc)
    (uβ : (ZMod (P.G₀.order d))ˣ) (α wStar : ZMod (P.G₀.order d)) (idStar : List Bool)
    (deltas : List ℕ) (degVal : ℕ) (hlen : deltas.length = degVal)
    {β : Type} {prog : WordOracleComp Bool β} {rem : ℕ} (hrem : prog.IsQueryBounded rem)
    (c : List (List Bool × ℕ)) (flag : Bool)
    (hcMem : ∀ e ∈ c, ∃ m ∈ deltas, (m : ZMod (P.G₀.order d)) = (e.2 : ZMod (P.G₀.order d)))
    {res : β} {s' : RealROMState}
    (hs : (res, s') ∈ (ProbOracleComp.runWith (fun req st => PMF.pure
      (eagerDeltaROHandler P d uβ α wStar idStar deltas degVal req st)) prog (c, flag)).support) :
    s'.1.length ≤ c.length + rem ∧
      ∀ e ∈ s'.1, ∃ m ∈ deltas, (m : ZMod (P.G₀.order d)) = (e.2 : ZMod (P.G₀.order d)) := by
  rw [ProbOracleComp.runWith_eq_run_interpret] at hs
  induction hrem generalizing c flag res s' with
  | pure a n =>
    rw [OracleComp.interpret_pure, StateT.run_pure] at hs
    simp only [Pure.pure, PMF.mem_support_pure_iff] at hs
    cases hs; exact ⟨Nat.le_add_right _ _, hcMem⟩
  | liftBind qReq cont n _ ih =>
    rw [OracleComp.run_interpret_bind, OracleComp.run_interpret_query] at hs
    simp only [Bind.bind] at hs
    rw [PMF.mem_support_bind_iff] at hs
    rcases hs with ⟨⟨a, s₁⟩, ha, hrest⟩
    cases qReq with
    | inl m =>
      simp only [Sum.elim_inl, Nat.add_zero]
      dsimp only [OracleComp.sumHandler, StateT.lift] at ha
      simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure] at ha
      change (a, s₁) ∈ ((ProbComp.unifOracle m).map (·, (c, flag))).support at ha
      rw [PMF.mem_support_map_iff] at ha
      rcases ha with ⟨_, _, hpair⟩; cases hpair; exact ih a c flag hcMem hrest
    | inr req =>
      simp only [Sum.elim_inr]
      simp only [OracleComp.sumHandler, PMF.mem_support_pure_iff] at ha
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp ha
      obtain ⟨hlen1, hmem1⟩ := eagerDeltaROHandler_step_inv P d uβ α wStar idStar deltas degVal
        hlen req c flag hcMem
      have hind := ih _ _ _ hmem1 hrest
      exact ⟨hind.1.trans (by omega), hind.2⟩

private theorem bdheChallengeCt_eq_skEncryptWord (P : PairingGroupFamily) (d : P.G₀.Desc)
    (degVal mNat : ℕ) (uβ : (ZMod (P.G₀.order d))ˣ) (α r wStar : ZMod (P.G₀.order d))
    (deltas : List ℕ) (hlen : deltas.length = degVal)
    (hbad1 : ∀ m ∈ deltas, α + (m : ZMod (P.G₀.order d)) ≠ 0) (hα : α ≠ 0) :
    have : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
    let q := P.G₀.order d
    let uProd : (ZMod q)ˣ := Units.mk0 (deltas.map fun (m : ℕ) => α + (m : ZMod q)).prod
      (List.prod_ne_zero fun h0 => by
        rw [List.mem_map] at h0; rcases h0 with ⟨m, hm, hm0⟩; exact hbad1 m hm hm0)
    let pk := (skKeyGenPair P d ((uβ * uProd : (ZMod q)ˣ) : ZMod q).val (α - wStar).val).1
    let inp : BDHIInput P := ⟨d, bdhiPowers P d degVal α,
      P.G₁.encode d (α • P.G₁.generator d), P.G₁.encode d (r • P.G₁.generator d),
      P.GT.encode d ((r * α⁻¹) • P.GT.generator d)⟩
    let f := polyProd q (uβ : ZMod q).val deltas
    let mWord := P.GT.smul (d, mNat, P.GT.toFamily.encode d (P.GT.generator d))
    let ct := skEncryptWord P pk wStar.val (r * α⁻¹).val mWord
    bdheChallengeCt P (g₀EncodeBound P.G₀ d) inp f mNat = ct ∧
      (∃ u : P.G₁.Carrier d, ct.uWord = P.G₁.encode d u) ∧
      (∃ v : P.GT.Carrier d, ct.vWord = P.GT.encode d v) := by
  have : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  have hq : 0 < P.G₀.order d := (P.G₀.prime_order d).pos
  let q := P.G₀.order d
  let uProd : (ZMod q)ˣ := Units.mk0 (deltas.map fun (m : ℕ) => α + (m : ZMod q)).prod
    (List.prod_ne_zero fun h0 => by
      rw [List.mem_map] at h0; rcases h0 with ⟨m, hm, hm0⟩; exact hbad1 m hm hm0)
  let pk := (skKeyGenPair P d ((uβ * uProd : (ZMod q)ˣ) : ZMod q).val (α - wStar).val).1
  let f := polyProd q (uβ : ZMod q).val deltas
  have hprod_eq : polyEvalZMod q f α = ((uβ * uProd : (ZMod q)ˣ) : ZMod q) := by
    rw [polyEvalZMod_polyProd hq, Units.val_mul, ZMod.natCast_zmod_val]; rfl
  have hev := polyEvalZMod_head_add_mul_tail q f α
  refine ⟨?_, ⟨r • P.G₁.generator d, ?_⟩,
    ⟨((mNat : ZMod q) + r * α⁻¹ * ((uβ * uProd : (ZMod q)ˣ) : ZMod q)) • P.GT.generator d, ?_⟩⟩
  · rw [bdheChallengeCt_eq P d degVal (uβ : ZMod q).val mNat α r (r * α⁻¹) deltas hlen.le]
    have hev' : (f.headD 0 : ZMod q) * (r * α⁻¹) + r * polyEvalZMod q f.tail α =
        r * α⁻¹ * ((uβ * uProd : (ZMod q)ˣ) : ZMod q) := by
      calc (f.headD 0 : ZMod q) * (r * α⁻¹) + r * polyEvalZMod q f.tail α
          = (f.headD 0 : ZMod q) * (r * α⁻¹) + r * (α⁻¹ * α) * polyEvalZMod q f.tail α := by
            rw [inv_mul_cancel₀ hα, mul_one]
        _ = r * α⁻¹ * polyEvalZMod q f α := by rw [hev]; ring
        _ = r * α⁻¹ * ((uβ * uProd : (ZMod q)ˣ) : ZMod q) := by rw [hprod_eq]
    simp only [skEncryptWord, skKeyGenPair, P.G₀.smul_encode, P.G₁.smul_encode,
      P.G₁.add_encode, P.GT.smul_encode, P.GT.add_encode, P.pairEncoded_encode, map_smul,
      LinearMap.smul_apply, P.pair_generator, smul_smul, ZMod.natCast_zmod_val, ← add_smul,
      sub_add_cancel]
    congr 1
    · congr 1; rw [mul_assoc, inv_mul_cancel₀ hα, mul_one]
    · dsimp only [f] at hev'; rw [add_assoc, hev']
  · simp only [skEncryptWord, skKeyGenPair, P.G₁.smul_encode, P.G₁.add_encode, smul_smul,
      ZMod.natCast_zmod_val, ← add_smul, sub_add_cancel]
    rw [mul_assoc, inv_mul_cancel₀ hα, mul_one]
  · simp only [skEncryptWord, skKeyGenPair, P.G₀.smul_encode, P.GT.smul_encode,
      P.GT.add_encode, P.pairEncoded_encode, map_smul, LinearMap.smul_apply, P.pair_generator,
      ZMod.natCast_zmod_val]
    rw [smul_smul, add_smul]

private theorem skEagerDeltas_pointwise_eq_bdhiIdeal (P : PairingGroupFamily)
    (A : SelectiveROMIBEAdversary) (bit : Bool) (n : ℕ) (d : P.G₀.Desc) (idStar st₀ : List Bool)
    (deg₁ deg₂ degVal stBound : ℕ) (hdeg : deg₁ + deg₂ ≤ degVal)
    (α r wStar : ZMod (P.G₀.order d)) (uβ : (ZMod (P.G₀.order d))ˣ)
    (deltas : List ℕ) (hlen : deltas.length = degVal)
    (hgood : ¬ (α = 0 ∨ (∃ m ∈ deltas, (m : ZMod (P.G₀.order d)) = 0) ∨
      (∃ m ∈ deltas, α + (m : ZMod (P.G₀.order d)) = 0)))
    (hq₁ : ∀ pk : PublicKey P, pk.desc = d →
      (∃ x : P.G₀.Carrier d, pk.g₁Word = P.G₀.encode d x) →
      (∃ y : P.G₁.Carrier d, pk.pkWord = P.G₁.encode d y) →
      (A.choose n st₀ (encPublicKey P pk)).IsQueryBounded deg₁ ∧
      ∀ (O : Bool × List Bool → StateT RealROMState PMF (List Bool)) chOut s₁,
        (chOut, s₁) ∈ (ProbOracleComp.runWith O (A.choose n st₀ (encPublicKey P pk))
          ([], false)).support → chOut.2.length ≤ stBound)
    (hq₂ : ∀ st₁ : List Bool, st₁.length ≤ stBound → ∀ ct : CiphertextWord,
      (∃ u : P.G₁.Carrier d, ct.uWord = P.G₁.encode d u) →
      (∃ v : P.GT.Carrier d, ct.vWord = P.GT.encode d v) →
      (A.guess n st₁ (encCiphertextWord ct)).IsQueryBounded deg₂)
    [Fact (P.G₀.order d).Prime] :
    let q := P.G₀.order d
    let hbad1 : ∀ m ∈ deltas, α + (m : ZMod q) ≠ 0 :=
      fun m hm h => hgood (Or.inr (Or.inr ⟨m, hm, h⟩))
    let uProd : (ZMod q)ˣ := Units.mk0 (deltas.map fun (m : ℕ) => α + (m : ZMod q)).prod
      (List.prod_ne_zero fun h0 => by
        rw [List.mem_map] at h0; rcases h0 with ⟨m, hm, hm0⟩; exact hbad1 m hm hm0)
    let pk := (skKeyGenPair P d ((uβ * uProd : (ZMod q)ˣ) : ZMod q).val (α - wStar).val).1
    let inp : BDHIInput P := ⟨d, bdhiPowers P d degVal α,
      P.G₁.encode d (α • P.G₁.generator d), P.G₁.encode d (r • P.G₁.generator d),
      P.GT.encode d ((r * α⁻¹) • P.GT.generator d)⟩
    let cap := g₀EncodeBound P.G₀ d
    let f := polyProd q (uβ : ZMod q).val deltas
    let pkSim := simPublicKey P cap inp wStar.val f
    ((ProbOracleComp.runWith (fun req st => PMF.pure (eagerDeltaROHandler P d (uβ * uProd) α
        wStar idStar deltas degVal req st))
      (A.choose n st₀ (encPublicKey P pk)) ([], false)).bind fun (chOut, s₁) =>
      let ((m₀, m₁), st₁) := chOut
      let mNat := if bit then m₁ else m₀
      let mWord := P.GT.smul (d, mNat, P.GT.toFamily.encode d (P.GT.generator d))
      let ct := skEncryptWord P pk wStar.val (r * α⁻¹).val mWord
      (ProbOracleComp.runWith (fun req st => PMF.pure (eagerDeltaROHandler P d (uβ * uProd) α
        wStar idStar deltas degVal req st))
        (A.guess n st₁ (encCiphertextWord ct)) s₁).bind fun (b', s₃) =>
        PMF.pure (b' && !s₃.2)) =
    (if inp.uWord == P.G₁.toFamily.encode d 0 ∨ f.headD 0 % q = 0 ∨
        pkSim.g₁Word == P.G₀.encode d 0 then PMF.pure false
    else
      (ProbOracleComp.runWith (fun req st => PMF.pure
        (simROHandler P cap inp idStar wStar.val deltas f degVal req st))
        (A.choose n st₀ (encPublicKey P pkSim)) ([], false)).bind fun (chOut, s₁) =>
        let ((m₀, m₁), st₁) := chOut
        let mNat := if bit then m₁ else m₀
        let ct := bdheChallengeCt P cap inp f mNat
        (ProbOracleComp.runWith (fun req st => PMF.pure
          (simROHandler P cap inp idStar wStar.val deltas f degVal req st))
          (A.guess n st₁ (encCiphertextWord ct)) s₁).bind fun (b', s₂) =>
          PMF.pure (b' && !s₂.2)) := by
  have hq : 0 < P.G₀.order d := (P.G₀.prime_order d).pos
  let q := P.G₀.order d
  have hα : α ≠ 0 := fun h => hgood (Or.inl h)
  have hbad1 : ∀ m ∈ deltas, α + (m : ZMod q) ≠ 0 :=
    fun m hm h => hgood (Or.inr (Or.inr ⟨m, hm, h⟩))
  let uProd : (ZMod q)ˣ := Units.mk0 (deltas.map fun (m : ℕ) => α + (m : ZMod q)).prod
    (List.prod_ne_zero fun h0 => by
      rw [List.mem_map] at h0; rcases h0 with ⟨m, hm, hm0⟩; exact hbad1 m hm hm0)
  let pk := (skKeyGenPair P d ((uβ * uProd : (ZMod q)ˣ) : ZMod q).val (α - wStar).val).1
  let inp : BDHIInput P := ⟨d, bdhiPowers P d degVal α, P.G₁.encode d (α • P.G₁.generator d),
    P.G₁.encode d (r • P.G₁.generator d), P.GT.encode d ((r * α⁻¹) • P.GT.generator d)⟩
  let cap := g₀EncodeBound P.G₀ d
  let f := polyProd q (uβ : ZMod q).val deltas
  let pkSim := simPublicKey P cap inp wStar.val f
  have hguard : ¬ (inp.uWord == P.G₁.toFamily.encode d 0 ∨ f.headD 0 % q = 0 ∨
      pkSim.g₁Word == P.G₀.encode d 0) := by
    dsimp only [inp, f, pkSim, cap]
    exact mt (bad_guard_iff P d degVal uβ α wStar r (r * α⁻¹) deltas hlen.le).mp hgood
  have hnot_if : ∀ {α : Type} (c : Prop) [Decidable c] (t e : α), ¬ c → (if c then t else e) = e :=
    fun c _ t e hc => ite_eq_right_iff.mpr fun h => absurd h hc
  dsimp only [q, hbad1, uProd, inp, cap, f]
  rw [hnot_if _ _ _ hguard]
  have hpk : pkSim = pk := by
    dsimp only [pkSim, cap, inp, f]
    rw [simPublicKey_eq P d degVal (uβ : ZMod q).val α wStar r
      (P.GT.encode d ((r * α⁻¹) • P.GT.generator d)) deltas hlen.le]
    have hprod_eq : polyEvalZMod q f α = ((uβ * uProd : (ZMod q)ˣ) : ZMod q) := by
      rw [polyEvalZMod_polyProd hq, Units.val_mul, ZMod.natCast_zmod_val]; rfl
    dsimp only [f] at hprod_eq
    rw [hprod_eq]
    simp only [pk, skKeyGenPair, P.G₀.smul_encode, P.G₁.smul_encode, ZMod.natCast_zmod_val]
  have hpk_well := hq₁ pk rfl
    ⟨((uβ * uProd : (ZMod q)ˣ) : ZMod q) • P.G₀.generator d,
      by simp [pk, skKeyGenPair, P.G₀.smul_encode]⟩
    ⟨(α - wStar) • P.G₁.generator d, by simp [pk, skKeyGenPair, P.G₁.smul_encode]⟩
  have hch_eq := simROHandler_eq_eagerDeltaROHandler_run P d degVal uβ α wStar r (r * α⁻¹)
    idStar deltas hlen hbad1 (A.choose n st₀ (encPublicKey P pk)) deg₁ hpk_well.1
    [] false (by simp; omega) (fun _ hx => by simp at hx)
  dsimp only [pkSim, cap, inp, f] at hpk
  conv_rhs => rw [hpk]
  rw [hch_eq]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨chOut, s₁⟩ hs₁ => ?_
  have hs₁_inv := eagerDeltaROHandler_length_mem_le P d (uβ * uProd) α wStar idStar deltas
    degVal hlen hpk_well.1 [] false (fun _ hx => by simp at hx) hs₁
  have hst₁_len : chOut.2.length ≤ stBound := hpk_well.2 _ chOut s₁ hs₁
  let mNat := if bit then chOut.1.2 else chOut.1.1
  obtain ⟨hct_eq, hct_u, hct_v⟩ :=
    bdheChallengeCt_eq_skEncryptWord P d degVal mNat uβ α r wStar deltas hlen hbad1 hα
  rw [hct_eq]
  have hqG := hq₂ chOut.2 hst₁_len _ hct_u hct_v
  simp only [List.length_nil, Nat.zero_add] at hs₁_inv
  rw [simROHandler_eq_eagerDeltaROHandler_run P d degVal uβ α wStar r (r * α⁻¹) idStar
    deltas hlen hbad1 (A.guess n chOut.2 (encCiphertextWord _)) deg₂ hqG s₁.1 s₁.2
    (by omega) hs₁_inv.2]

private theorem skEagerDeltas_eq_bdhiIdeal_on_good (P : PairingGroupFamily)
    (A : SelectiveROMIBEAdversary) (bit : Bool) (n : ℕ) (d : P.G₀.Desc) (idStar st₀ : List Bool)
    (deg₁ deg₂ degVal stBound : ℕ) (hdeg : deg₁ + deg₂ ≤ degVal)
    (α : ZMod (P.G₀.order d)) (deltas : List ℕ) (hlen : deltas.length = degVal)
    (hgood : ¬ (α = 0 ∨ (∃ m ∈ deltas, (m : ZMod (P.G₀.order d)) = 0) ∨
      (∃ m ∈ deltas, α + (m : ZMod (P.G₀.order d)) = 0)))
    (hq₁ : ∀ pk : PublicKey P, pk.desc = d →
      (∃ x : P.G₀.Carrier d, pk.g₁Word = P.G₀.encode d x) →
      (∃ y : P.G₁.Carrier d, pk.pkWord = P.G₁.encode d y) →
      (A.choose n st₀ (encPublicKey P pk)).IsQueryBounded deg₁ ∧
      ∀ (O : Bool × List Bool → StateT RealROMState PMF (List Bool)) chOut s₁,
        (chOut, s₁) ∈ (ProbOracleComp.runWith O (A.choose n st₀ (encPublicKey P pk))
          ([], false)).support → chOut.2.length ≤ stBound)
    (hq₂ : ∀ st₁ : List Bool, st₁.length ≤ stBound → ∀ ct : CiphertextWord,
      (∃ u : P.G₁.Carrier d, ct.uWord = P.G₁.encode d u) →
      (∃ v : P.GT.Carrier d, ct.vWord = P.GT.encode d v) →
      (A.guess n st₁ (encCiphertextWord ct)).IsQueryBounded deg₂) :
    have : NeZero (P.G₀.order d) := ⟨(P.G₀.prime_order d).ne_zero⟩
    let q := P.G₀.order d
    ((PMF.uniformOfFintype (ZMod q)ˣ).bind fun uβ =>
      (PMF.uniformOfFintype (ZMod q)).bind fun wStar =>
        let (pk, _) := skKeyGenPair P d (uβ : ZMod q).val (α - wStar).val
        (ProbOracleComp.runWith (fun req st => PMF.pure
          (eagerDeltaROHandler P d uβ α wStar idStar deltas degVal req st))
          (A.choose n st₀ (encPublicKey P pk)) ([], false)).bind fun (chOut, s₁) =>
          let ((m₀, m₁), st₁) := chOut
          let mNat := if bit then m₁ else m₀
          let mWord := P.GT.smul (d, mNat, P.GT.toFamily.encode d (P.GT.generator d))
          (PMF.uniformOfFintype (ZMod q)).bind fun r' =>
            let ct := skEncryptWord P pk wStar.val r'.val mWord
            (ProbOracleComp.runWith (fun req st => PMF.pure
              (eagerDeltaROHandler P d uβ α wStar idStar deltas degVal req st))
              (A.guess n st₁ (encCiphertextWord ct)) s₁).bind fun (b', s₃) =>
              PMF.pure (b' && !s₃.2)) =
    ((PMF.uniformOfFintype (ZMod q)).bind fun r =>
      (PMF.uniformOfFintype (ZMod q)ˣ).bind fun uβ =>
        (PMF.uniformOfFintype (ZMod q)).bind fun wStar =>
          let inp : BDHIInput P := ⟨d, bdhiPowers P d degVal α,
            P.G₁.encode d (α • P.G₁.generator d), P.G₁.encode d (r • P.G₁.generator d),
            P.GT.encode d ((r * α⁻¹) • P.GT.generator d)⟩
          let cap := g₀EncodeBound P.G₀ d
          let f := polyProd q (uβ : ZMod q).val deltas
          let pkSim := simPublicKey P cap inp wStar.val f
          if inp.uWord == P.G₁.toFamily.encode d 0 ∨ f.headD 0 % q = 0 ∨
              pkSim.g₁Word == P.G₀.encode d 0 then PMF.pure false
          else
            (ProbOracleComp.runWith (fun req st => PMF.pure
              (simROHandler P cap inp idStar wStar.val deltas f degVal req st))
              (A.choose n st₀ (encPublicKey P pkSim)) ([], false)).bind fun (chOut, s₁) =>
              let ((m₀, m₁), st₁) := chOut
              let mNat := if bit then m₁ else m₀
              let ct := bdheChallengeCt P cap inp f mNat
              (ProbOracleComp.runWith (fun req st => PMF.pure
                (simROHandler P cap inp idStar wStar.val deltas f degVal req st))
                (A.guess n st₁ (encCiphertextWord ct)) s₁).bind fun (b', s₂) =>
                PMF.pure (b' && !s₂.2)) := by
  have : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  let q := P.G₀.order d
  have hα : α ≠ 0 := fun h => hgood (Or.inl h)
  have hbad1 : ∀ m ∈ deltas, α + (m : ZMod q) ≠ 0 :=
    fun m hm h => hgood (Or.inr (Or.inr ⟨m, hm, h⟩))
  let uProd : (ZMod q)ˣ := Units.mk0 (deltas.map fun (m : ℕ) => α + (m : ZMod q)).prod
    (List.prod_ne_zero fun h0 => by
      rw [List.mem_map] at h0; rcases h0 with ⟨m, hm, hm0⟩; exact hbad1 m hm hm0)
  have huβShift : (PMF.uniformOfFintype (ZMod q)ˣ).map (· * uProd) =
      PMF.uniformOfFintype (ZMod q)ˣ :=
    PMF.uniformOfFintype_map_equiv (Equiv.mulRight uProd)
  have hrShift : (PMF.uniformOfFintype (ZMod q)).map (· * α⁻¹) =
      PMF.uniformOfFintype (ZMod q) :=
    PMF.uniformOfFintype_map_equiv (Equiv.mulRight₀ α⁻¹ (inv_ne_zero hα))
  dsimp only [q]
  conv_lhs =>
    rw [← huβShift, PMF.bind_map]
    dsimp only [Function.comp_def]
    arg 2; ext uβ
    arg 2; ext wStar
    dsimp only [skKeyGenPair]
    arg 2; ext chOutS
    rw [← hrShift, PMF.bind_map]
    dsimp only [Function.comp_def]
  conv_lhs =>
    arg 2; ext uβ; arg 2; ext wStar
    rw [PMF.bind_comm]
  conv_lhs => arg 2; ext uβ; rw [PMF.bind_comm (PMF.uniformOfFintype (ZMod q))]
  rw [PMF.bind_comm (PMF.uniformOfFintype (ZMod q)ˣ)]
  refine PMF.bind_congr_on_support _ _ _ fun r _ => ?_
  refine PMF.bind_congr_on_support _ _ _ fun uβ _ => ?_
  refine PMF.bind_congr_on_support _ _ _ fun wStar _ => ?_
  exact skEagerDeltas_pointwise_eq_bdhiIdeal P A bit n d idStar st₀ deg₁ deg₂ degVal stBound
    hdeg α r wStar uβ deltas hlen hgood hq₁ hq₂

private theorem skEagerDeltasInner_eq_law_bind (P : PairingGroupFamily)
    (A : SelectiveROMIBEAdversary) (bit : Bool) (n : ℕ) (d : P.G₀.Desc) (idStar st₀ : List Bool)
    (degVal : ℕ) :
    have : NeZero (P.G₀.order d) := ⟨(P.G₀.prime_order d).ne_zero⟩
    let q := P.G₀.order d
    let unif := (PMF.uniformOfFintype (ZMod q)).map ZMod.val
    let law : PMF (ZMod q × List ℕ) := (PMF.uniformOfFintype (ZMod q)).bind fun α =>
      ((PMF.iid unif degVal).map List.ofFn).map fun deltas => (α, deltas)
    skEagerDeltasInner P A bit n d idStar st₀ degVal = law.bind fun (α, deltas) =>
      (PMF.uniformOfFintype (ZMod q)ˣ).bind fun uβ =>
        (PMF.uniformOfFintype (ZMod q)).bind fun wStar =>
          let (pk, _) := skKeyGenPair P d (uβ : ZMod q).val (α - wStar).val
          (ProbOracleComp.runWith (fun req st => PMF.pure
            (eagerDeltaROHandler P d uβ α wStar idStar deltas degVal req st))
            (A.choose n st₀ (encPublicKey P pk)) ([], false)).bind fun (chOut, s₁) =>
            let ((m₀, m₁), st₁) := chOut
            let mNat := if bit then m₁ else m₀
            let mWord := P.GT.smul (d, mNat, P.GT.toFamily.encode d (P.GT.generator d))
            (PMF.uniformOfFintype (ZMod q)).bind fun r' =>
              let ct := skEncryptWord P pk wStar.val r'.val mWord
              (ProbOracleComp.runWith (fun req st => PMF.pure
                (eagerDeltaROHandler P d uβ α wStar idStar deltas degVal req st))
                (A.guess n st₁ (encCiphertextWord ct)) s₁).bind fun (b', s₃) =>
                PMF.pure (b' && !s₃.2) := by
  have : NeZero (P.G₀.order d) := ⟨(P.G₀.prime_order d).ne_zero⟩
  unfold skEagerDeltasInner
  simp only [PMF.monad_bind_eq_bind, PMF.bind_map, PMF.bind_bind, Function.comp_def]
  rw [PMF.bind_comm (PMF.uniformOfFintype (ZMod (P.G₀.order d))ˣ)]
  refine PMF.bind_congr_on_support _ _ _ fun α _ => ?_
  conv_lhs =>
    arg 2; ext uβ
    rw [PMF.bind_comm (PMF.uniformOfFintype (ZMod (P.G₀.order d)))]
  rw [PMF.bind_comm (PMF.uniformOfFintype (ZMod (P.G₀.order d))ˣ)]
  rfl

private theorem bdhiIdealInner_eq_law_bind (P : PairingGroupFamily) (A : SelectiveROMIBEAdversary)
    (bit : Bool) (n : ℕ) (d : P.G₀.Desc) (idStar st₀ : List Bool) (degVal : ℕ) :
    have : NeZero (P.G₀.order d) := ⟨(P.G₀.prime_order d).ne_zero⟩
    let q := P.G₀.order d
    let unif := (PMF.uniformOfFintype (ZMod q)).map ZMod.val
    let law : PMF (ZMod q × List ℕ) := (PMF.uniformOfFintype (ZMod q)).bind fun α =>
      ((PMF.iid unif degVal).map List.ofFn).map fun deltas => (α, deltas)
    bdhiIdealInner P A bit n d idStar st₀ degVal = law.bind fun (α, deltas) =>
      (PMF.uniformOfFintype (ZMod q)).bind fun r =>
        (PMF.uniformOfFintype (ZMod q)ˣ).bind fun uβ =>
          (PMF.uniformOfFintype (ZMod q)).bind fun wStar =>
            let inp : BDHIInput P := ⟨d, bdhiPowers P d degVal α,
              P.G₁.encode d (α • P.G₁.generator d), P.G₁.encode d (r • P.G₁.generator d),
              P.GT.encode d ((r * α⁻¹) • P.GT.generator d)⟩
            let cap := g₀EncodeBound P.G₀ d
            let f := polyProd q (uβ : ZMod q).val deltas
            let pkSim := simPublicKey P cap inp wStar.val f
            if inp.uWord == P.G₁.toFamily.encode d 0 ∨ f.headD 0 % q = 0 ∨
                pkSim.g₁Word == P.G₀.encode d 0 then PMF.pure false
            else
              (ProbOracleComp.runWith (fun req st => PMF.pure
                (simROHandler P cap inp idStar wStar.val deltas f degVal req st))
                (A.choose n st₀ (encPublicKey P pkSim)) ([], false)).bind fun (chOut, s₁) =>
                let ((m₀, m₁), st₁) := chOut
                let mNat := if bit then m₁ else m₀
                let ct := bdheChallengeCt P cap inp f mNat
                (ProbOracleComp.runWith (fun req st => PMF.pure
                  (simROHandler P cap inp idStar wStar.val deltas f degVal req st))
                  (A.guess n st₁ (encCiphertextWord ct)) s₁).bind fun (b', s₂) =>
                  PMF.pure (b' && !s₂.2) := by
  have : NeZero (P.G₀.order d) := ⟨(P.G₀.prime_order d).ne_zero⟩
  unfold bdhiIdealInner
  simp only [PMF.monad_bind_eq_bind, PMF.bind_map, PMF.bind_bind, Function.comp_def]
  refine PMF.bind_congr_on_support _ _ _ fun α _ => ?_
  conv_lhs =>
    arg 2; ext r; arg 2; ext uβ
    rw [PMF.bind_comm (PMF.uniformOfFintype (ZMod (P.G₀.order d)))]
  conv_lhs =>
    arg 2; ext r
    rw [PMF.bind_comm (PMF.uniformOfFintype (ZMod (P.G₀.order d))ˣ)]
  rw [PMF.bind_comm (PMF.uniformOfFintype (ZMod (P.G₀.order d)))]

private theorem closeTo_skEagerDeltasInner_bdhiIdealInner (P : PairingGroupFamily)
    (A : SelectiveROMIBEAdversary) (bit : Bool) (n : ℕ) (d : P.G₀.Desc) (idStar st₀ : List Bool)
    (deg₁ deg₂ degVal stBound : ℕ) (hdeg : deg₁ + deg₂ ≤ degVal)
    (hq₁ : ∀ pk : PublicKey P, pk.desc = d →
      (∃ x : P.G₀.Carrier d, pk.g₁Word = P.G₀.encode d x) →
      (∃ y : P.G₁.Carrier d, pk.pkWord = P.G₁.encode d y) →
      (A.choose n st₀ (encPublicKey P pk)).IsQueryBounded deg₁ ∧
      ∀ (O : Bool × List Bool → StateT RealROMState PMF (List Bool)) chOut s₁,
        (chOut, s₁) ∈ (ProbOracleComp.runWith O (A.choose n st₀ (encPublicKey P pk))
          ([], false)).support → chOut.2.length ≤ stBound)
    (hq₂ : ∀ st₁ : List Bool, st₁.length ≤ stBound → ∀ ct : CiphertextWord,
      (∃ u : P.G₁.Carrier d, ct.uWord = P.G₁.encode d u) →
      (∃ v : P.GT.Carrier d, ct.vWord = P.GT.encode d v) →
      (A.guess n st₁ (encCiphertextWord ct)).IsQueryBounded deg₂) :
    CloseTo (skEagerDeltasInner P A bit n d idStar st₀ degVal)
      (bdhiIdealInner P A bit n d idStar st₀ degVal)
      (((2 * degVal + 1 : ℕ) : ℝ≥0∞) / P.G₀.order d) := by
  have : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  let q := P.G₀.order d
  let unif := (PMF.uniformOfFintype (ZMod q)).map ZMod.val
  let law : PMF (ZMod q × List ℕ) :=
    (PMF.uniformOfFintype (ZMod q)).bind fun α =>
      ((PMF.iid unif degVal).map List.ofFn).map fun deltas => (α, deltas)
  rw [skEagerDeltasInner_eq_law_bind, bdhiIdealInner_eq_law_bind]
  have hbad := badEvent_prob_le q degVal
  refine (closeTo_bind_off_event law
    {p | p.1 = 0 ∨ (∃ m ∈ p.2, (m : ZMod q) = 0) ∨ (∃ m ∈ p.2, p.1 + (m : ZMod q) = 0)}
    _ _ fun ⟨α, deltas⟩ hmem hgood => ?_).mono hbad
  have hlen : deltas.length = degVal := by
    simp only [law, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hmem
    rcases hmem with ⟨α', _, deltas', ⟨v, _, rfl⟩, heq⟩
    cases heq; simp
  exact skEagerDeltas_eq_bdhiIdeal_on_good P A bit n d idStar st₀ deg₁ deg₂ degVal stBound
    hdeg α deltas hlen hgood hq₁ hq₂

private noncomputable def bdhiRealInner (P : PairingGroupFamily) (A : SelectiveROMIBEAdversary)
    (bit : Bool) (deg : ℕ → ℕ) (n : ℕ) (d : P.G₀.Desc) (idStar st₀ : List Bool) : Game := do
  let q := P.G₀.order d
  let α ← PMF.uniformOfFintype (ZMod q)
  let r ← PMF.uniformOfFintype (ZMod q)
  let β ← ProbComp.eval (sampleUnitExp P.G₀ n d)
  let wStar ← ProbComp.eval (P.G₀.sampleExp n d)
  let deltas ← ProbComp.eval (OracleComp.replicate (deg n) (P.G₀.sampleExp n d))
  let inp : BDHIInput P := ⟨d, bdhiPowers P d (deg n) α,
    P.G₁.encode d (α • P.G₁.generator d), P.G₁.encode d (r • P.G₁.generator d),
    P.GT.encode d ((r * α⁻¹) • P.GT.generator d)⟩
  let cap := g₀EncodeBound P.G₀ d
  let f := polyProd q β deltas
  let pkSim := simPublicKey P cap inp wStar f
  if inp.uWord == P.G₁.toFamily.encode d 0 ∨ f.headD 0 % q = 0 ∨
      pkSim.g₁Word == P.G₀.encode d 0 then PMF.pure false
  else
    let (chOut, s₁) ← ProbOracleComp.runWith
      (fun req st => PMF.pure (simROHandler P cap inp idStar wStar deltas f (deg n) req st))
      (A.choose n st₀ (encPublicKey P pkSim)) ([], false)
    let ((m₀, m₁), st₁) := chOut
    let mNat := if bit then m₁ else m₀
    let ct := bdheChallengeCt P cap inp f mNat
    let (b', s₂) ← ProbOracleComp.runWith
      (fun req st => PMF.pure (simROHandler P cap inp idStar wStar deltas f (deg n) req st))
      (A.guess n st₁ (encCiphertextWord ct)) s₁
    PMF.pure (b' && !s₂.2)

private theorem closeTo_bdhiIdealInner_realInner (P : PairingGroupFamily)
    (A : SelectiveROMIBEAdversary) (bit : Bool) (deg : ℕ → ℕ) (n : ℕ) (d : P.G₀.Desc)
    (idStar st₀ : List Bool) :
    CloseTo (bdhiIdealInner P A bit n d idStar st₀ (deg n))
      (bdhiRealInner P A bit deg n d idStar st₀)
      (((deg n + 2 : ℕ) : ℝ≥0∞) * ((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞)) := by
  have : NeZero (P.G₀.order d) := ⟨(P.G₀.prime_order d).ne_zero⟩
  let q := P.G₀.order d; let ε : ℝ≥0∞ := (1 / 2 ^ n : ℝ≥0)
  have hsum : ε + (ε + (deg n : ℝ≥0∞) * ε) =
      (((deg n + 2 : ℕ) : ℝ≥0∞) * ((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞)) := by
    dsimp only [ε]; simp only [Nat.cast_add, Nat.cast_ofNat, add_mul]; ring
  unfold bdhiIdealInner bdhiRealInner
  simp only [PMF.monad_bind_eq_bind]
  let F : ZMod q → ZMod q → ℕ → ℕ → List ℕ → Game := fun α r β wStar deltas =>
    let inp : BDHIInput P := ⟨d, bdhiPowers P d (deg n) α,
      P.G₁.encode d (α • P.G₁.generator d), P.G₁.encode d (r • P.G₁.generator d),
      P.GT.encode d ((r * α⁻¹) • P.GT.generator d)⟩
    let cap := g₀EncodeBound P.G₀ d; let f := polyProd q β deltas
    let pkSim := simPublicKey P cap inp wStar f
    if inp.uWord == P.G₁.toFamily.encode d 0 ∨ f.headD 0 % q = 0 ∨
        pkSim.g₁Word == P.G₀.encode d 0 then PMF.pure false
    else
      (ProbOracleComp.runWith (fun req st => PMF.pure
        (simROHandler P cap inp idStar wStar deltas f (deg n) req st))
        (A.choose n st₀ (encPublicKey P pkSim)) ([], false)).bind fun (chOut, s₁) =>
        let ((m₀, m₁), st₁) := chOut
        let ct := bdheChallengeCt P cap inp f (if bit then m₁ else m₀)
        (ProbOracleComp.runWith (fun req st => PMF.pure
          (simROHandler P cap inp idStar wStar deltas f (deg n) req st))
          (A.guess n st₁ (encCiphertextWord ct)) s₁).bind fun (b', s₂) => PMF.pure (b' && !s₂.2)
  refine (CloseTo.bind_right _ fun α _ => CloseTo.bind_right _ fun r _ => ?_).mono
    (le_of_eq hsum)
  have hβ := (closeTo_sampleUnitExp_uniformVal P.G₀ n d).symm
  have hw := (closeTo_sampleExp_uniformVal P.G₀ n d).symm
  have hdel := CloseTo.iid_replicate (closeTo_sampleExp_uniformVal P.G₀ n d).symm (deg n)
  have hmap :
      ((PMF.uniformOfFintype (ZMod q)ˣ).bind fun uβ => (PMF.uniformOfFintype (ZMod q)).bind
        fun wStar => ((PMF.iid ((PMF.uniformOfFintype (ZMod q)).map ZMod.val) (deg n)).map
          List.ofFn).bind fun deltas => F α r (uβ : ZMod q).val wStar.val deltas) =
      ((PMF.uniformOfFintype (ZMod q)ˣ).map fun u : (ZMod q)ˣ => (u : ZMod q).val).bind
        fun β => ((PMF.uniformOfFintype (ZMod q)).map ZMod.val).bind fun wStar =>
          ((PMF.iid ((PMF.uniformOfFintype (ZMod q)).map ZMod.val) (deg n)).map
            List.ofFn).bind fun deltas => F α r β wStar deltas := by
    conv_rhs => rw [PMF.bind_map]; dsimp only [Function.comp_def]; arg 2; ext uβ; rw [PMF.bind_map]
    rfl
  change CloseTo ((PMF.uniformOfFintype (ZMod q)ˣ).bind fun uβ =>
    (PMF.uniformOfFintype (ZMod q)).bind fun wStar => ((PMF.iid
      ((PMF.uniformOfFintype (ZMod q)).map ZMod.val) (deg n)).map List.ofFn).bind
      fun deltas => F α r (uβ : ZMod q).val wStar.val deltas) _ _
  rw [hmap]
  refine hβ.bind (δ := ε + (deg n : ℝ≥0∞) * ε) fun β _ => ?_
  refine hw.bind (δ := (deg n : ℝ≥0∞) * ε) fun wStar _ => ?_
  refine (hdel.bind (δ := 0) fun deltas _ => ?_).mono (le_of_eq (add_zero _))
  exact CloseTo.refl _

private theorem skSelectiveROMGame_eq_bind (P : PairingGroupFamily)
    (setup : ℕ → PMF P.G₀.Desc) (A : SelectiveROMIBEAdversary) (bit : Bool) (n : ℕ) :
    skSelectiveROMGame P setup A bit n = (setup n).bind fun d =>
      (ProbComp.eval (A.target n)).bind fun ⟨idStar, st₀⟩ =>
        skRealInner P A bit n d idStar st₀ := rfl

private theorem bdhiRealGame_eq_bind (P : PairingGroupFamily) (deg : ℕ → ℕ)
    (setup : ℕ → PMF P.G₀.Desc) (A : SelectiveROMIBEAdversary) (bit : Bool) (n : ℕ) :
    bdhiRealGame P deg setup (bdhiAdversary P deg bit A) n = (setup n).bind fun d =>
      (ProbComp.eval (A.target n)).bind fun ⟨idStar, st₀⟩ =>
        bdhiRealInner P A bit deg n d idStar st₀ := by
  have hite (c : Prop) [Decidable c] (x y : ProbComp Bool) :
      ProbComp.eval (if c then x else y) =
        if c then ProbComp.eval x else ProbComp.eval y := by
    split_ifs <;> rfl
  unfold bdhiRealGame bdhiRealExperiment bdhiAdversary bdhiRealInner
  refine PMF.bind_congr_on_support _ _ _ fun d _ => ?_
  simp only [hite, PMF.monad_bind_eq_bind, ProbComp.eval_bind,
    ProbComp.eval_pure, ProbOracleComp.eval_runState]
  conv_lhs =>
    arg 2; ext α
    rw [PMF.bind_comm (PMF.uniformOfFintype (ZMod (P.G₀.order d)))]
  rw [PMF.bind_comm (PMF.uniformOfFintype (ZMod (P.G₀.order d)))]

private theorem advantage_skSelectiveROM_bit_le (P : PairingGroupFamily) (deg : ℕ → ℕ)
    (setup : ℕ → PMF P.G₀.Desc) (A : SelectiveROMIBEAdversary) (bit : Bool) (n : ℕ)
    (deg₁ deg₂ stBound : ℕ) (hdeg : deg₁ + deg₂ ≤ deg n)
    (qMin : ℝ≥0) (hqMin : 0 < qMin)
    (horder : ∀ d ∈ (setup n).support, qMin ≤ (P.G₀.order d : ℝ≥0))
    (hq₁ : ∀ d ∈ (setup n).support, ∀ idStar st₀,
      (idStar, st₀) ∈ (ProbComp.eval (A.target n)).support →
      ∀ pk : PublicKey P, pk.desc = d →
        (∃ x : P.G₀.Carrier d, pk.g₁Word = P.G₀.encode d x) →
        (∃ y : P.G₁.Carrier d, pk.pkWord = P.G₁.encode d y) →
        (A.choose n st₀ (encPublicKey P pk)).IsQueryBounded deg₁ ∧
        ∀ (O : Bool × List Bool → StateT RealROMState PMF (List Bool)) chOut s₁,
          (chOut, s₁) ∈ (ProbOracleComp.runWith O (A.choose n st₀ (encPublicKey P pk))
            ([], false)).support → chOut.2.length ≤ stBound)
    (hq₂ : ∀ d ∈ (setup n).support, ∀ st₁ : List Bool, st₁.length ≤ stBound →
      ∀ ct : CiphertextWord,
        (∃ u : P.G₁.Carrier d, ct.uWord = P.G₁.encode d u) →
        (∃ v : P.GT.Carrier d, ct.vWord = P.GT.encode d v) →
        (A.guess n st₁ (encCiphertextWord ct)).IsQueryBounded deg₂) :
    Game.advantage (skSelectiveROMGame P setup A bit n)
      (bdhiRealGame P deg setup (bdhiAdversary P deg bit A) n) ≤
    ((2 * deg n + 6 : ℕ) : ℝ≥0) / 2 ^ n + ((2 * deg n + 1 : ℕ) : ℝ≥0) / qMin := by
  rw [← ENNReal.coe_le_coe, ← Game.closeTo_iff_coe_advantage_le]
  rw [skSelectiveROMGame_eq_bind, bdhiRealGame_eq_bind]
  refine (CloseTo.bind_right (setup n) fun d hd =>
    CloseTo.bind_right (ProbComp.eval (A.target n)) fun ⟨idStar, st₀⟩ ht => ?_).mono le_rfl
  have hc₁ := closeTo_skRealInner_idealInner P A bit n d idStar st₀ deg₁ deg₂
    (fun uβ s => (hq₁ d hd idStar st₀ ht
      (skKeyGenPair P d (uβ : ZMod (P.G₀.order d)).val s.val).1 rfl
      ⟨(uβ : ZMod (P.G₀.order d)) • P.G₀.generator d,
        by simp [skKeyGenPair, P.G₀.smul_encode]⟩
      ⟨s • P.G₁.generator d, by simp [skKeyGenPair, P.G₁.smul_encode]⟩).1)
    (fun uβ s st₁ ct hu hv ⟨chOut, s₁, _, hst⟩ =>
      hq₂ d hd st₁ (hst ▸ (hq₁ d hd idStar st₀ ht
        (skKeyGenPair P d (uβ : ZMod (P.G₀.order d)).val s.val).1 rfl
        ⟨(uβ : ZMod (P.G₀.order d)) • P.G₀.generator d,
          by simp [skKeyGenPair, P.G₀.smul_encode]⟩
        ⟨s • P.G₁.generator d, by simp [skKeyGenPair, P.G₁.smul_encode]⟩).2 _ chOut s₁ ‹_›)
        ct hu hv)
  have hc₂ := skIdealExpInner_eq_eagerWStar P A bit n d idStar st₀
  have hc₃ := skEagerWStarInner_eq_eagerDeltas P A bit n d idStar st₀ deg₁ deg₂ (deg n) hdeg
    (fun uβ s => (hq₁ d hd idStar st₀ ht
      (skKeyGenPair P d (uβ : ZMod (P.G₀.order d)).val s.val).1 rfl
      ⟨(uβ : ZMod (P.G₀.order d)) • P.G₀.generator d,
        by simp [skKeyGenPair, P.G₀.smul_encode]⟩
      ⟨s • P.G₁.generator d, by simp [skKeyGenPair, P.G₁.smul_encode]⟩).1)
    (fun uβ s wStar st₁ ct hu hv ⟨chOut, s₁, _, hst⟩ =>
      hq₂ d hd st₁ (hst ▸ (hq₁ d hd idStar st₀ ht
        (skKeyGenPair P d (uβ : ZMod (P.G₀.order d)).val s.val).1 rfl
        ⟨(uβ : ZMod (P.G₀.order d)) • P.G₀.generator d,
          by simp [skKeyGenPair, P.G₀.smul_encode]⟩
        ⟨s • P.G₁.generator d, by simp [skKeyGenPair, P.G₁.smul_encode]⟩).2 _ chOut s₁ ‹_›)
        ct hu hv)
  have hc₄ := closeTo_skEagerDeltasInner_bdhiIdealInner P A bit n d idStar st₀ deg₁ deg₂
    (deg n) stBound hdeg
    (fun pk hpk1 hpk2 hpk3 => hq₁ d hd idStar st₀ ht pk hpk1 hpk2 hpk3) (hq₂ d hd)
  have hc₅ := closeTo_bdhiIdealInner_realInner P A bit deg n d idStar st₀
  rw [hc₂, hc₃] at hc₁
  refine ((hc₁.trans hc₄).trans hc₅).mono ?_
  have hqle : ((2 * deg n + 1 : ℕ) : ℝ≥0∞) / P.G₀.order d ≤
      ((2 * deg n + 1 : ℕ) : ℝ≥0∞) / (qMin : ℝ≥0∞) := by
    gcongr; exact ENNReal.coe_le_coe.mpr (horder d hd)
  calc _ ≤ (((deg n + 4 : ℕ) : ℝ≥0∞) * ((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞) +
        (((deg n + 2 : ℕ) : ℝ≥0∞) * ((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞))) +
        ((2 * deg n + 1 : ℕ) : ℝ≥0∞) / (qMin : ℝ≥0∞) := by
          rw [add_assoc, add_comm (((2 * deg n + 1 : ℕ) : ℝ≥0∞) / _), ← add_assoc]
          gcongr
    _ = _ := by
          simp only [ENNReal.coe_add, ENNReal.coe_div hqMin.ne', ENNReal.coe_natCast,
            one_div, ← add_mul, ← Nat.cast_add]
          rw [show (deg n + 4 + (deg n + 2) : ℕ) = 2 * deg n + 6 by omega]
          simp [div_eq_mul_inv]

/-- Concrete security reduction for selective-ID ROM Sakai–Kasahara IBE: for any security parameter
`n` at which all queries of `A.choose` and `A.guess` are bounded by `deg₁ n + deg₂ n ≤ deg n` and
all descriptors in `(setup n).support` have prime order at least `qMin`, the IND-sID-CPA advantage
of `A` is bounded by the two `bdhiAdversary` advantages plus the dyadic and `1 / qMin` losses. -/
theorem advantage_skSelectiveROM_le_bounded (P : PairingGroupFamily) (deg : ℕ → ℕ)
    (setup : ℕ → PMF P.G₀.Desc) (A : SelectiveROMIBEAdversary) (n : ℕ)
    (deg₁ deg₂ stBound : ℕ) (hdeg : deg₁ + deg₂ ≤ deg n)
    (qMin : ℝ≥0) (hqMin : 0 < qMin)
    (horder : ∀ d ∈ (setup n).support, qMin ≤ (P.G₀.order d : ℝ≥0))
    (hq₁ : ∀ d ∈ (setup n).support, ∀ idStar st₀,
      (idStar, st₀) ∈ (ProbComp.eval (A.target n)).support →
      ∀ pk : PublicKey P, pk.desc = d →
        (∃ x : P.G₀.Carrier d, pk.g₁Word = P.G₀.encode d x) →
        (∃ y : P.G₁.Carrier d, pk.pkWord = P.G₁.encode d y) →
        (A.choose n st₀ (encPublicKey P pk)).IsQueryBounded deg₁ ∧
        ∀ (O : Bool × List Bool → StateT RealROMState PMF (List Bool)) chOut s₁,
          (chOut, s₁) ∈ (ProbOracleComp.runWith O (A.choose n st₀ (encPublicKey P pk))
            ([], false)).support → chOut.2.length ≤ stBound)
    (hq₂ : ∀ d ∈ (setup n).support, ∀ st₁ : List Bool, st₁.length ≤ stBound →
      ∀ ct : CiphertextWord,
        (∃ u : P.G₁.Carrier d, ct.uWord = P.G₁.encode d u) →
        (∃ v : P.GT.Carrier d, ct.vWord = P.GT.encode d v) →
        (A.guess n st₁ (encCiphertextWord ct)).IsQueryBounded deg₂) :
    Game.advantage (skSelectiveROMGame P setup A false n)
        (skSelectiveROMGame P setup A true n) ≤
      Game.advantage (bdhiRealGame P deg setup (bdhiAdversary P deg false A) n)
        (bdhiRandomGame P deg setup (bdhiAdversary P deg false A) n) +
      Game.advantage (bdhiRealGame P deg setup (bdhiAdversary P deg true A) n)
        (bdhiRandomGame P deg setup (bdhiAdversary P deg true A) n) +
      ((4 * deg n + 12 : ℕ) : ℝ≥0) / 2 ^ n + ((4 * deg n + 2 : ℕ) : ℝ≥0) / qMin := by
  have hF := advantage_skSelectiveROM_bit_le P deg setup A false n deg₁ deg₂ stBound hdeg
    qMin hqMin horder hq₁ hq₂
  have hT := advantage_skSelectiveROM_bit_le P deg setup A true n deg₁ deg₂ stBound hdeg
    qMin hqMin horder hq₁ hq₂
  have hrand : Game.advantage (bdhiRandomGame P deg setup (bdhiAdversary P deg false A) n)
      (bdhiRandomGame P deg setup (bdhiAdversary P deg true A) n) = 0 := by
    rw [bdhiRandomGame_false_eq_true, Game.advantage_self]
  calc Game.advantage (skSelectiveROMGame P setup A false n)
        (skSelectiveROMGame P setup A true n)
      ≤ Game.advantage (skSelectiveROMGame P setup A false n)
          (bdhiRealGame P deg setup (bdhiAdversary P deg false A) n) +
        (Game.advantage (bdhiRealGame P deg setup (bdhiAdversary P deg false A) n)
          (bdhiRandomGame P deg setup (bdhiAdversary P deg false A) n) +
        (Game.advantage (bdhiRandomGame P deg setup (bdhiAdversary P deg false A) n)
          (bdhiRandomGame P deg setup (bdhiAdversary P deg true A) n) +
        (Game.advantage (bdhiRandomGame P deg setup (bdhiAdversary P deg true A) n)
          (bdhiRealGame P deg setup (bdhiAdversary P deg true A) n) +
        Game.advantage (bdhiRealGame P deg setup (bdhiAdversary P deg true A) n)
          (skSelectiveROMGame P setup A true n)))) := by
        refine (Game.advantage_triangle _
          (bdhiRealGame P deg setup (bdhiAdversary P deg false A) n) _).trans
          (add_le_add le_rfl ?_)
        refine (Game.advantage_triangle _
          (bdhiRandomGame P deg setup (bdhiAdversary P deg false A) n) _).trans
          (add_le_add le_rfl ?_)
        refine (Game.advantage_triangle _
          (bdhiRandomGame P deg setup (bdhiAdversary P deg true A) n) _).trans
          (add_le_add le_rfl ?_)
        exact Game.advantage_triangle _
          (bdhiRealGame P deg setup (bdhiAdversary P deg true A) n) _
    _ ≤ _ := by
        rw [hrand, zero_add, Game.advantage_comm (bdhiRandomGame _ _ _ _ n),
          Game.advantage_comm (bdhiRealGame _ _ _ _ n) (skSelectiveROMGame _ _ _ _ n)]
        calc _ ≤ (((2 * deg n + 6 : ℕ) : ℝ≥0) / 2 ^ n + ((2 * deg n + 1 : ℕ) : ℝ≥0) / qMin) +
            (Game.advantage (bdhiRealGame P deg setup (bdhiAdversary P deg false A) n)
              (bdhiRandomGame P deg setup (bdhiAdversary P deg false A) n) +
            (Game.advantage (bdhiRealGame P deg setup (bdhiAdversary P deg true A) n)
              (bdhiRandomGame P deg setup (bdhiAdversary P deg true A) n) +
            (((2 * deg n + 6 : ℕ) : ℝ≥0) / 2 ^ n + ((2 * deg n + 1 : ℕ) : ℝ≥0) / qMin))) := by
              gcongr
          _ = _ := by
              simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
              ring

/-- Step toward Sakai–Kasahara IBE security: under `DecisionBDHIHard` and negligible `1 / qMin`,
any uniform strict-(oracle)-PPT selective-ID adversary satisfying uniform polynomial query/state
bounds has negligible IND-sID-CPA advantage. -/
theorem DecisionBDHIHard.skSelectiveROMSecure_bounded (P : PairingGroupFamily)
    (setup : ℕ → PMF P.G₀.Desc) (hbdhi : DecisionBDHIHard P setup)
    (A : SelectiveROMIBEAdversary) (hA : A.IsPPT)
    (deg₁ deg₂ stBound : ℕ → ℕ)
    (hpoly₁ : PolynomiallyBounded deg₁) (hpoly₂ : PolynomiallyBounded deg₂)
    (qMin : ℕ → ℝ≥0) (hqMinPos : ∀ n, 0 < qMin n) (hqMinNeg : Negligible fun n => 1 / qMin n)
    (horder : ∀ n, ∀ d ∈ (setup n).support, qMin n ≤ (P.G₀.order d : ℝ≥0))
    (hq₁ : ∀ n, ∀ d ∈ (setup n).support, ∀ idStar st₀,
      (idStar, st₀) ∈ (ProbComp.eval (A.target n)).support →
      ∀ pk : PublicKey P, pk.desc = d →
        (∃ x : P.G₀.Carrier d, pk.g₁Word = P.G₀.encode d x) →
        (∃ y : P.G₁.Carrier d, pk.pkWord = P.G₁.encode d y) →
        (A.choose n st₀ (encPublicKey P pk)).IsQueryBounded (deg₁ n) ∧
        ∀ (O : Bool × List Bool → StateT RealROMState PMF (List Bool)) chOut s₁,
          (chOut, s₁) ∈ (ProbOracleComp.runWith O (A.choose n st₀ (encPublicKey P pk))
            ([], false)).support → chOut.2.length ≤ stBound n)
    (hq₂ : ∀ n, ∀ d ∈ (setup n).support, ∀ st₁ : List Bool, st₁.length ≤ stBound n →
      ∀ ct : CiphertextWord,
        (∃ u : P.G₁.Carrier d, ct.uWord = P.G₁.encode d u) →
        (∃ v : P.GT.Carrier d, ct.vWord = P.GT.encode d v) →
        (A.guess n st₁ (encCiphertextWord ct)).IsQueryBounded (deg₂ n)) :
    Negligible fun n =>
      Game.advantage (skSelectiveROMGame P setup A false n)
        (skSelectiveROMGame P setup A true n) := by
  obtain ⟨c₁, k₁, hc₁⟩ := polynomiallyBounded_iff_le.mp hpoly₁
  obtain ⟨c₂, k₂, hc₂⟩ := polynomiallyBounded_iff_le.mp hpoly₂
  let k := max k₁ k₂
  let deg : ℕ → ℕ := fun n => (c₁ + c₂) * (n + 1) ^ k + 1
  have hdeg_poly : PolynomiallyBounded deg := by dsimp [deg]; fun_prop
  have hdeg_pt : ComputableInPolyTime deg encUnary encUnary := by
    dsimp [deg]
    exact ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const (c₁ + c₂))
        ((ComputableInPolyTime.unary_pow k).comp
          (ComputableInPolyTime.unary_add' ComputableInPolyTime.id'
            (ComputableInPolyTime.const 1))))
      (ComputableInPolyTime.const 1)
  have hdeg_pos : ∀ n, 1 ≤ deg n := fun n => Nat.le_add_left 1 _
  have hdeg_sum (n : ℕ) : deg₁ n + deg₂ n ≤ deg n := by
    have hp₁ : (n + 1) ^ k₁ ≤ (n + 1) ^ k :=
      Nat.pow_le_pow_right (Nat.succ_pos n) (le_max_left _ _)
    have hp₂ : (n + 1) ^ k₂ ≤ (n + 1) ^ k :=
      Nat.pow_le_pow_right (Nat.succ_pos n) (le_max_right _ _)
    have h1 := (hc₁ n).trans (Nat.mul_le_mul_left c₁ hp₁)
    have h2 := (hc₂ n).trans (Nat.mul_le_mul_left c₂ hp₂)
    dsimp [deg]
    nlinarith
  have hadvF := hbdhi deg hdeg_poly hdeg_pos (bdhiAdversary P deg false A)
    (isPPT_bdhiAdversary P deg hdeg_pt false A hA)
  have hadvT := hbdhi deg hdeg_poly hdeg_pos (bdhiAdversary P deg true A)
    (isPPT_bdhiAdversary P deg hdeg_pt true A hA)
  have hdyad : Negligible fun n : ℕ => (((4 * deg n + 12 : ℕ) : ℝ≥0) / 2 ^ n) := by
    have hpow : Negligible fun n : ℕ => ((1 / 2 : ℝ≥0) ^ n) :=
      negligible_geometric (by norm_num : (1 / 2 : ℝ≥0) < 1)
    have hpoly4 : PolynomiallyBounded (fun n => 4 * deg n + 12) := by
      dsimp [deg]; fun_prop
    simpa only [div_eq_mul_inv, one_mul, inv_pow, mul_comm] using
      hpow.mul_polynomiallyBounded hpoly4
  have hqLoss : Negligible fun n : ℕ => (((4 * deg n + 2 : ℕ) : ℝ≥0) / qMin n) := by
    have hpoly4' : PolynomiallyBounded (fun n => 4 * deg n + 2) := by
      dsimp [deg]; fun_prop
    simpa only [div_eq_mul_inv, one_mul, mul_one, mul_comm] using
      hqMinNeg.mul_polynomiallyBounded hpoly4'
  negligible using fun n =>
    advantage_skSelectiveROM_le_bounded P deg setup A n (deg₁ n) (deg₂ n) (stBound n)
      (hdeg_sum n) (qMin n) (hqMinPos n) (horder n) (hq₁ n) (hq₂ n)

private theorem exists_poly_query_bounds_choose (P : PairingGroupFamily)
    (setup : ℕ → PMF P.G₀.Desc) (A : SelectiveROMIBEAdversary) (hA : A.IsPPT)
    (hsetupLen : ∃ c k : ℕ, ∀ n, ∀ d ∈ (setup n).support,
      (P.G₀.encDesc d).length ≤ c * (n + 1) ^ k) :
    ∃ deg₁ : ℕ → ℕ, PolynomiallyBounded deg₁ ∧
      ∀ n, ∀ d ∈ (setup n).support, ∀ idStar st₀,
        (idStar, st₀) ∈ (ProbComp.eval (A.target n)).support →
        ∀ pk : PublicKey P, pk.desc = d →
          (∃ x : P.G₀.Carrier d, pk.g₁Word = P.G₀.encode d x) →
          (∃ y : P.G₁.Carrier d, pk.pkWord = P.G₁.encode d y) →
          (A.choose n st₀ (encPublicKey P pk)).IsQueryBounded (deg₁ n) ∧
          ∀ (O : Bool × List Bool → StateT RealROMState PMF (List Bool)) chOut s₁,
            (chOut, s₁) ∈ (ProbOracleComp.runWith O (A.choose n st₀ (encPublicKey P pk))
              ([], false)).support → chOut.2.length ≤ deg₁ n := by
  obtain ⟨c_s, k_s, hs⟩ := hsetupLen
  obtain ⟨c_0, k_0, h0⟩ := PrimeOrderGroupFamily.exists_length_encode_le P.G₀
  obtain ⟨c_1, k_1, h1⟩ := PrimeOrderGroupFamily.exists_length_encode_le P.G₁.toFamily
  obtain ⟨c_t, k_t, ht⟩ := hA.target.length_le
  obtain ⟨t₁, ht₁_poly, hcomp₁⟩ :=
    isOraclePPTOn_iff_exists_polyBounded_computesOracleInTimeOn.mp hA.choose
  obtain ⟨c₁, k₁, hc₁⟩ := ht₁_poly.exists_le
  let descB (n : ℕ) := c_s * (n + 1) ^ k_s
  let g0B (n : ℕ) := c_0 * (descB n + 1) ^ k_0
  let g1B (n : ℕ) := c_1 * (descB n + 1) ^ k_1
  let st0B (n : ℕ) := c_t * (n + 1) ^ k_t
  let pkB (n : ℕ) := 2 * descB n + 4 * g0B n + 2 * g1B n + 6
  let stage1B (n : ℕ) := 2 * n + 4 * st0B n + 2 * pkB n + 6
  let deg₁ (n : ℕ) := c₁ * (stage1B n + 1) ^ k₁
  refine ⟨deg₁, by dsimp [deg₁, stage1B, pkB, st0B, g0B, g1B, descB]; fun_prop, ?_⟩
  intro n d hd idStar st₀ htar pk hpkd ⟨x, hxg⟩ ⟨y, hyp⟩
  have hdl : (P.G₀.encDesc d).length ≤ descB n := hs n d hd
  have hst0 : st₀.length ≤ st0B n := by
    have hlen := ht n (idStar, st₀) htar
    simp only [length_encProd, encBits_apply, encUnary_apply, List.length_replicate] at hlen ⊢
    dsimp [st0B]; omega
  have hpkl : (encPublicKey P pk).length ≤ pkB n := by
    have hx_le : pk.g₁Word.length ≤ g0B n := by
      rw [hxg]; exact (h0 d x).trans (Nat.mul_le_mul_left c_0
        (Nat.pow_le_pow_left (Nat.add_le_add_right hdl 1) k_0))
    have hy_le : pk.pkWord.length ≤ g1B n := by
      rw [hyp]; exact (h1 d y).trans (Nat.mul_le_mul_left c_1
        (Nat.pow_le_pow_left (Nat.add_le_add_right hdl 1) k_1))
    change (delimit (P.G₀.encDesc pk.desc) ++ (delimit pk.g₁Word ++ pk.pkWord)).length ≤ pkB n
    simp only [hpkd, List.length_append, length_delimit]
    dsimp [pkB]; omega
  have hstage1 : (encSelectiveStageIn (n, st₀, encPublicKey P pk)).length ≤ stage1B n := by
    simp only [encSelectiveStageIn, length_encProd, encUnary_apply, List.length_replicate,
      encBits_apply]
    dsimp [stage1B]; omega
  have ht1_le : t₁ (n, st₀, encPublicKey P pk) ≤ deg₁ n :=
    (hc₁ _).trans (Nat.mul_le_mul_left c₁
      (Nat.pow_le_pow_left (Nat.add_le_add_right hstage1 1) k₁))
  refine ⟨(hcomp₁.isQueryBounded (n, st₀, encPublicKey P pk)).mono ht1_le, ?_⟩
  intro O chOut s₁ hmem
  have hcl := hcomp₁.length_le (n, st₀, encPublicKey P pk) O ([], false) s₁ hmem
  simp only [encSelectiveChooseOut, length_encProd, encBits_apply] at hcl
  omega

private theorem exists_poly_query_bounds_guess (P : PairingGroupFamily)
    (setup : ℕ → PMF P.G₀.Desc) (A : SelectiveROMIBEAdversary) (hA : A.IsPPT)
    (hsetupLen : ∃ c k : ℕ, ∀ n, ∀ d ∈ (setup n).support,
      (P.G₀.encDesc d).length ≤ c * (n + 1) ^ k)
    (stBound : ℕ → ℕ) (hstPoly : PolynomiallyBounded stBound) :
    ∃ deg₂ : ℕ → ℕ, PolynomiallyBounded deg₂ ∧
      ∀ n, ∀ d ∈ (setup n).support, ∀ st₁ : List Bool, st₁.length ≤ stBound n →
        ∀ ct : CiphertextWord,
          (∃ u : P.G₁.Carrier d, ct.uWord = P.G₁.encode d u) →
          (∃ v : P.GT.Carrier d, ct.vWord = P.GT.encode d v) →
          (A.guess n st₁ (encCiphertextWord ct)).IsQueryBounded (deg₂ n) := by
  obtain ⟨c_s, k_s, hs⟩ := hsetupLen
  obtain ⟨c_1, k_1, h1⟩ := PrimeOrderGroupFamily.exists_length_encode_le P.G₁.toFamily
  obtain ⟨c_T, k_T, hT⟩ := PrimeOrderGroupFamily.exists_length_encode_le P.GT.toFamily
  obtain ⟨t₂, ht₂_poly, hcomp₂⟩ :=
    isOraclePPTOn_iff_exists_polyBounded_computesOracleInTimeOn.mp hA.guess
  obtain ⟨c₂, k₂, hc₂⟩ := ht₂_poly.exists_le
  let descB (n : ℕ) := c_s * (n + 1) ^ k_s
  let g1B (n : ℕ) := c_1 * (descB n + 1) ^ k_1
  let gTB (n : ℕ) := c_T * (descB n + 1) ^ k_T
  let ctB (n : ℕ) := 2 * g1B n + gTB n + 2
  let stage2B (n : ℕ) := 2 * n + 4 * stBound n + 2 * ctB n + 6
  let deg₂ (n : ℕ) := c₂ * (stage2B n + 1) ^ k₂
  refine ⟨deg₂, by dsimp [deg₂, stage2B, ctB, g1B, gTB, descB]; fun_prop, ?_⟩
  intro n d hd st₁ hst₁ ct ⟨u, hu⟩ ⟨v, hv⟩
  have hdl : (P.G₀.encDesc d).length ≤ descB n := hs n d hd
  have hu_le : ct.uWord.length ≤ g1B n := by
    rw [hu]; exact (h1 d u).trans (Nat.mul_le_mul_left c_1
      (Nat.pow_le_pow_left (Nat.add_le_add_right hdl 1) k_1))
  have hv_le : ct.vWord.length ≤ gTB n := by
    rw [hv]; exact (hT d v).trans (Nat.mul_le_mul_left c_T
      (Nat.pow_le_pow_left (Nat.add_le_add_right hdl 1) k_T))
  have hctl : (encCiphertextWord ct).length ≤ ctB n := by
    change (delimit ct.uWord ++ ct.vWord).length ≤ ctB n
    simp only [List.length_append, length_delimit]
    dsimp [ctB]; omega
  have hstage2 : (encSelectiveStageIn (n, st₁, encCiphertextWord ct)).length ≤ stage2B n := by
    simp only [encSelectiveStageIn, length_encProd, encUnary_apply, List.length_replicate,
      encBits_apply]
    dsimp [stage2B]; omega
  have ht2_le : t₂ (n, st₁, encCiphertextWord ct) ≤ deg₂ n :=
    (hc₂ _).trans (Nat.mul_le_mul_left c₂
      (Nat.pow_le_pow_left (Nat.add_le_add_right hstage2 1) k₂))
  exact (hcomp₂.isQueryBounded (n, st₁, encCiphertextWord ct)).mono ht2_le

private theorem exists_poly_query_bounds (P : PairingGroupFamily)
    (setup : ℕ → PMF P.G₀.Desc) (A : SelectiveROMIBEAdversary) (hA : A.IsPPT)
    (hsetupLen : ∃ c k : ℕ, ∀ n, ∀ d ∈ (setup n).support,
      (P.G₀.encDesc d).length ≤ c * (n + 1) ^ k) :
    ∃ (deg₁ deg₂ stBound : ℕ → ℕ),
      PolynomiallyBounded deg₁ ∧ PolynomiallyBounded deg₂ ∧
      (∀ n, ∀ d ∈ (setup n).support, ∀ idStar st₀,
        (idStar, st₀) ∈ (ProbComp.eval (A.target n)).support →
        ∀ pk : PublicKey P, pk.desc = d →
          (∃ x : P.G₀.Carrier d, pk.g₁Word = P.G₀.encode d x) →
          (∃ y : P.G₁.Carrier d, pk.pkWord = P.G₁.encode d y) →
          (A.choose n st₀ (encPublicKey P pk)).IsQueryBounded (deg₁ n) ∧
          ∀ (O : Bool × List Bool → StateT RealROMState PMF (List Bool)) chOut s₁,
            (chOut, s₁) ∈ (ProbOracleComp.runWith O (A.choose n st₀ (encPublicKey P pk))
              ([], false)).support → chOut.2.length ≤ stBound n) ∧
      (∀ n, ∀ d ∈ (setup n).support, ∀ st₁ : List Bool, st₁.length ≤ stBound n →
        ∀ ct : CiphertextWord,
          (∃ u : P.G₁.Carrier d, ct.uWord = P.G₁.encode d u) →
          (∃ v : P.GT.Carrier d, ct.vWord = P.GT.encode d v) →
          (A.guess n st₁ (encCiphertextWord ct)).IsQueryBounded (deg₂ n)) := by
  obtain ⟨deg₁, hp₁, hq₁⟩ := exists_poly_query_bounds_choose P setup A hA hsetupLen
  obtain ⟨deg₂, hp₂, hq₂⟩ := exists_poly_query_bounds_guess P setup A hA hsetupLen deg₁ hp₁
  exact ⟨deg₁, deg₂, deg₁, hp₁, hp₂, hq₁, hq₂⟩

/-- Under `DecisionBDHIHard`, any polynomially sized parameter setup whose prime order `q` has
negligible reciprocal `1 / qMin n` gives selective-ID ROM `IND-sID-CPA` security
(`SKSelectiveROMSecure`) for word-level Sakai–Kasahara IBE. -/
theorem DecisionBDHIHard.skSelectiveROMSecure (P : PairingGroupFamily)
    (setup : ℕ → PMF P.G₀.Desc) (hbdhi : DecisionBDHIHard P setup)
    (hsetupLen : ∃ c k : ℕ, ∀ n, ∀ d ∈ (setup n).support,
      (P.G₀.encDesc d).length ≤ c * (n + 1) ^ k)
    (qMin : ℕ → ℝ≥0) (hqMinPos : ∀ n, 0 < qMin n) (hqMinNeg : Negligible fun n => 1 / qMin n)
    (horder : ∀ n, ∀ d ∈ (setup n).support, qMin n ≤ (P.G₀.order d : ℝ≥0)) :
    SKSelectiveROMSecure P setup := by
  intro A hA
  obtain ⟨deg₁, deg₂, stBound, hp₁, hp₂, hq₁, hq₂⟩ :=
    exists_poly_query_bounds P setup A hA hsetupLen
  exact hbdhi.skSelectiveROMSecure_bounded P setup A hA deg₁ deg₂ stBound hp₁ hp₂
    qMin hqMinPos hqMinNeg horder hq₁ hq₂

/-- Corollary of `DecisionBDHIHard.skSelectiveROMSecure` for setups with `2 ^ n ≤ P.G₀.order d`. -/
theorem DecisionBDHIHard.skSelectiveROMSecure_of_pow_le (P : PairingGroupFamily)
    (setup : ℕ → PMF P.G₀.Desc) (hbdhi : DecisionBDHIHard P setup)
    (hsetupLen : ∃ c k : ℕ, ∀ n, ∀ d ∈ (setup n).support,
      (P.G₀.encDesc d).length ≤ c * (n + 1) ^ k)
    (hpow : ∀ n, ∀ d ∈ (setup n).support, 2 ^ n ≤ P.G₀.order d) :
    SKSelectiveROMSecure P setup := by
  refine hbdhi.skSelectiveROMSecure P setup hsetupLen (fun n => (2 : ℝ≥0) ^ n)
    (fun n => by positivity) ?_ fun n d hd => ?_
  · have h : Negligible fun n : ℕ => ((1 / 2 : ℝ≥0) ^ n) :=
      negligible_geometric (by norm_num : (1 / 2 : ℝ≥0) < 1)
    simpa only [one_div_pow] using h
  · exact_mod_cast hpow n d hd

end Cslib.Crypto.SakaiKasaharaIBE
