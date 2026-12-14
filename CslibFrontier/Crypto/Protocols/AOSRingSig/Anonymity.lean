/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.AOSRingSig.Scheme
public import CslibFrontier.Crypto.Computational.DiscreteLog.Extract
public import CslibFrontier.Crypto.Computational.Signature.WordRandomOracle
public import CslibFrontier.Crypto.Game.CloseTo.RandomOracle
import CslibFrontier.Foundations.Data.ZMod.NatCast
import CslibFrontier.Computability.Probabilistic.PPT.PairCapture
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.Presample
import CslibFrontier.Languages.Probabilistic.RandomOracle.Programming
import CslibFrontier.Languages.Probabilistic.RandomOracle.Represented
import CslibFrontier.Languages.Probabilistic.UntilBad
import CslibFrontier.Languages.Probabilistic.UntilBad.Flag
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Probability.Product.Resample
import CslibFrontier.Probability.PMF.Union
import CslibFrontier.Probability.StatisticalDistance.Product
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PPT

/-!
# Word-Level ROM Games and Signer Anonymity of CDS-Style and AOS Ring Signatures

This module defines the word-level ROM EUF-CMA (`RingEUFCMA`) and adaptive full-key-exposure
signer anonymity (`RingAnonymous`) security games for `cdsRingSign`/`cdsRingVerify` and
`aosRingSign`/`aosRingVerify`, together with shared ideal-signing / game helpers and unconditional
adaptive signer anonymity proofs (`cdsRingAnonymous` and `aosRingAnonymous`).

## Scope

This module models **fixed-ring** ROM unforgeability (`RingEUFCMA`) and adaptive full-key-exposure
signer anonymity (`RingAnonymous`) over an honestly generated homogeneous Schnorr ring `ringKeyGen`:
no `Corrupt` oracle is exposed in `ringEufCmaGame`, and neither game models chosen subrings,
adversarially generated public keys, or heterogeneous RSA/discrete-log rings (in contrast to
Abe–Ohkubo–Suzuki, ASIACRYPT 2002, and Bender–Katz–Morselli 2006).

## Main definitions

* `Cslib.Crypto.Protocols.AOSRingSig.ringEufCmaGame`,
  `Cslib.Crypto.Protocols.AOSRingSig.RingEUFCMA`: word-level ROM existential unforgeability game
  and asymptotic security predicate.
* `Cslib.Crypto.Protocols.AOSRingSig.ringAnonGame`,
  `Cslib.Crypto.Protocols.AOSRingSig.RingAnonymous`: word-level full-key-exposure ROM signer
  anonymity game and asymptotic indistinguishability predicate.

## Main results

* `Cslib.Crypto.Protocols.AOSRingSig.cdsRingAnonymous`: CDS-style word-ROM signer anonymity.
* `Cslib.Crypto.Protocols.AOSRingSig.aosRingAnonymous`: homogeneous Schnorr AOS word-ROM signer
  anonymity.
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.AOSRingSig

open Turing.MultiTapeTM
open Cslib.Crypto
open Cslib.Crypto.Game
open Cslib.Crypto.Protocols.ROMSignature
open Cslib.OracleComp
open Cslib.Probability
open Cslib.RandomOracle
open scoped NNReal

section WordGames

variable (F : PrimeOrderGroupFamily)

/-- Evaluate a `FunctionOracleComp Unit` algorithm inside a lazy `w`-bit oracle cache
`List (List Bool × BitString w)`. -/
noncomputable def wordCacheRunWith {α : Type} (w : ℕ) (prog : FunctionOracleComp Unit α)
    (cache : List (List Bool × BitString w)) :
    PMF (α × List (List Bool × BitString w)) :=
  ProbOracleComp.runWith
    (fun (q : Unit × List Bool) st =>
      (memoize (fun _ => PMF.uniformOfFintype (BitString w)) q.2 st).map
        (Prod.map List.ofFn id))
    prog cache

/-- Word-level ring-signature EUF-CMA oracle step: `true` queries query the lazy `w`-bit random
oracle; `false` queries decode `RingSignQuery` and run `signAlg` for `signer < ringW.length`,
logging `msg`. -/
noncomputable def ringEufCmaStep
    (signAlg : ℕ → F.Desc → ℕ → List (List Bool) → ℕ → List Bool → List Bool →
      FunctionOracleComp Unit (List Bool))
    (n : ℕ) (d : F.Desc) (w : ℕ) (ringW skWords : List (List Bool))
    (req : Bool × List Bool)
    (state : List (List Bool × BitString w) × List (List Bool)) :
    PMF (List Bool × (List (List Bool × BitString w) × List (List Bool))) :=
  if req.1 then
    (memoize (fun _ => PMF.uniformOfFintype (BitString w)) req.2 state.1).map
      fun (ans, cache') => (List.ofFn ans, (cache', state.2))
  else
    let q := decoderRingSignQuery.decode req.2
    if (encRingSignQuery q == req.2) && (q.signer < ringW.length) then
      (wordCacheRunWith w (signAlg n d w ringW q.signer (skWords.getD q.signer []) q.msg)
        state.1).map fun (sigWord, cache') => (sigWord, (cache', q.msg :: state.2))
    else
      PMF.pure ([], state)

/-- Word-level ROM EUF-CMA game for ring signatures (`ringKeyGen` + chosen-signer signing
oracle + lazy `w`-bit RO). A forger receives `(n, encProd F.encDesc (encList encBits) (d, ringW))`
and wins when `verifyAlg` accepts `(msg, sigWord)` and `msg` was never queried to the signing
oracle. -/
noncomputable def ringEufCmaGame
    (signAlg : ℕ → F.Desc → ℕ → List (List Bool) → ℕ → List Bool → List Bool →
      FunctionOracleComp Unit (List Bool))
    (verifyAlg : F.Desc → ℕ → List (List Bool) → List Bool → List Bool →
      FunctionOracleComp Unit Bool)
    (setup : ℕ → ProbComp F.Desc) (w ringSize : ℕ → ℕ)
    (forger : ℕ → List Bool → FunctionOracleComp Bool (List Bool × List Bool)) (n : ℕ) : Game := do
  let d ← ProbComp.eval (setup n)
  let (ringW, skWords) ← ProbComp.eval (ringKeyGen F n d (ringSize n))
  let inputWord := encProd F.encDesc (encList encBits) (d, ringW)
  let ((msg, sigWord), cache', signedMsgs) ←
    ProbOracleComp.runWith (ringEufCmaStep F signAlg n d (w n) ringW skWords)
      (forger n inputWord) ([], [])
  let (ok, _) ← wordCacheRunWith (w n) (verifyAlg d (w n) ringW msg sigWord) cache'
  return ok && !signedMsgs.contains msg

/-- Fixed-ring asymptotic word-ROM existential unforgeability under chosen-message,
chosen-signer attack for `(signAlg, verifyAlg)` over an honestly sampled `ringKeyGen` ring
(no corruption oracle or chosen subrings). -/
def RingEUFCMA
    (signAlg : ℕ → F.Desc → ℕ → List (List Bool) → ℕ → List Bool → List Bool →
      FunctionOracleComp Unit (List Bool))
    (verifyAlg : F.Desc → ℕ → List (List Bool) → List Bool → List Bool →
      FunctionOracleComp Unit Bool)
    (setup : ℕ → ProbComp F.Desc) (w ringSize : ℕ → ℕ) : Prop :=
  Game.Indistinguishable (ringEufCmaGame F signAlg verifyAlg setup w ringSize)
    (fun _ _ => PMF.pure false) (IsOraclePPT (encProd encBits encBits))

/-- Word-level full-key-exposure ring-signature anonymity oracle step: `true` queries query the
lazy `w`-bit RO; `false` queries decode `RingAnonQuery` (`i0, i1, msg`) and sign `msg` under
signer `if b then i1 else i0` when both indices lie in `Fin ringW.length`. -/
noncomputable def ringAnonStep
    (signAlg : ℕ → F.Desc → ℕ → List (List Bool) → ℕ → List Bool → List Bool →
      FunctionOracleComp Unit (List Bool))
    (n : ℕ) (d : F.Desc) (w : ℕ) (ringW skWords : List (List Bool)) (b : Bool)
    (req : Bool × List Bool) (cache : List (List Bool × BitString w)) :
    PMF (List Bool × List (List Bool × BitString w)) :=
  if req.1 then
    (memoize (fun _ => PMF.uniformOfFintype (BitString w)) req.2 cache).map
      fun (ans, cache') => (List.ofFn ans, cache')
  else
    let q := decoderRingAnonQuery.decode req.2
    if (encRingAnonQuery q == req.2) && (q.i0 < ringW.length) && (q.i1 < ringW.length) then
      let idx := if b then q.i1 else q.i0
      wordCacheRunWith w (signAlg n d w ringW idx (skWords.getD idx []) q.msg) cache
    else
      PMF.pure ([], cache)

/-- Word-level ROM signer anonymity game against full key exposure: the distinguisher receives all
secret keys `(d, ringW, skWords)` and adaptive access to `(ringAnonStep ... b, RO)` for a hidden
uniform bit `b`, and wins when its guess `b'` equals `b`. -/
noncomputable def ringAnonGame
    (signAlg : ℕ → F.Desc → ℕ → List (List Bool) → ℕ → List Bool → List Bool →
      FunctionOracleComp Unit (List Bool))
    (setup : ℕ → ProbComp F.Desc) (w ringSize : ℕ → ℕ)
    (distinguisher : ℕ → List Bool → FunctionOracleComp Bool Bool) (n : ℕ) : Game := do
  let d ← ProbComp.eval (setup n)
  let (ringW, skWords) ← ProbComp.eval (ringKeyGen F n d (ringSize n))
  let b ← PMF.uniformOfFintype Bool
  let inputWord := encProd F.encDesc (encProd (encList encBits) (encList encBits))
    (d, ringW, skWords)
  let (guess, _) ←
    ProbOracleComp.runWith (ringAnonStep F signAlg n d (w n) ringW skWords b)
      (distinguisher n inputWord) []
  return decide (guess = b)

/-- Fixed-ring asymptotic word-ROM full-key-exposure signer anonymity for `signAlg` over an
honestly sampled `ringKeyGen` ring (challenge queries `RingAnonQuery` pick `(i0, i1, msg)`). -/
def RingAnonymous
    (signAlg : ℕ → F.Desc → ℕ → List (List Bool) → ℕ → List Bool → List Bool →
      FunctionOracleComp Unit (List Bool))
    (setup : ℕ → ProbComp F.Desc) (w ringSize : ℕ → ℕ) : Prop :=
  Game.Indistinguishable (ringAnonGame F signAlg setup w ringSize)
    (fun _ _ => PMF.uniformOfFintype Bool) (IsOraclePPT encBool)

end WordGames

section Helpers

variable (F : PrimeOrderGroupFamily)

/-- Embed a single discrete-log challenge `y : F.Carrier d` at position `jStar : Fin m` inside an
`m`-member encoded ring, generating independent secret keys `skRest` at all other indices. -/
def embedDL {d : F.Desc} {m : ℕ} (y : F.Carrier d) (jStar : Fin m)
    (skRest : Fin m → ZMod (F.order d)) : List (List Bool) :=
  List.ofFn fun i : Fin m =>
    if i = jStar then F.encode d y else F.encode d (skRest i • F.generator d)

private lemma uniform_bind_update_eq (d : F.Desc) {m : ℕ} (jStar : Fin m) :
    (PMF.uniformOfFintype (ZMod (F.order d))).bind (fun α =>
      (PMF.uniformOfFintype (Fin m → ZMod (F.order d))).map fun skRest =>
        Function.update skRest jStar α) =
      PMF.uniformOfFintype (Fin m → ZMod (F.order d)) := by
  have hpi : (PMF.pi fun _ : Fin m => PMF.uniformOfFintype (ZMod (F.order d))) =
      PMF.uniformOfFintype (Fin m → ZMod (F.order d)) :=
    Probability.PMF.pi_uniformOfFintype
  rw [← hpi]
  simp_rw [← PMF.bind_pure_comp, Function.comp_def]
  refine (Probability.PMF.bind_pi_function_update
    (fun _ : Fin m => PMF.uniformOfFintype (ZMod (F.order d))) jStar
    (PMF.uniformOfFintype (ZMod (F.order d))) PMF.pure).trans ?_
  have hu : Function.update (fun _ : Fin m => PMF.uniformOfFintype (ZMod (F.order d)))
      jStar (PMF.uniformOfFintype (ZMod (F.order d))) =
      fun _ => PMF.uniformOfFintype (ZMod (F.order d)) := by
    funext i; by_cases hi : i = jStar <;> simp [hi]
  rw [hu, PMF.bind_pure]

/-- Replacing the `jStar`-th key in `embedDL (α • g)` with `α` induces a uniform `m`-key ring
independent of `jStar`. -/
lemma eval_embedDL_eq_ideal (d : F.Desc) (m : ℕ) [NeZero m] :
    (do
      let α ← PMF.uniformOfFintype (ZMod (F.order d))
      let jStar ← PMF.uniformOfFintype (Fin m)
      let skRest ← PMF.uniformOfFintype (Fin m → ZMod (F.order d))
      return (jStar, embedDL F (α • F.generator d) jStar skRest)) =
      (do
        let jStar ← PMF.uniformOfFintype (Fin m)
        let keys ← ringIdealKeyGen F d m
        return (jStar, keys.1)) := by
  simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
  rw [PMF.bind_comm]
  congr 1; funext jStar
  have hpi : (PMF.uniformOfFintype (ZMod (F.order d))).bind (fun α =>
      (PMF.uniformOfFintype (Fin m → ZMod (F.order d))).bind fun skRest =>
        PMF.pure (jStar, embedDL F (α • F.generator d) jStar skRest)) =
      (PMF.uniformOfFintype (Fin m → ZMod (F.order d))).bind fun sks =>
        PMF.pure (jStar, List.ofFn fun i => F.encode d (sks i • F.generator d)) := by
    conv_rhs => rw [← uniform_bind_update_eq F d jStar]
    simp only [PMF.bind_bind, PMF.bind_map]
    refine PMF.bind_congr_on_support _ _ _ fun α _ =>
      PMF.bind_congr_on_support _ _ _ fun skRest _ => ?_
    unfold embedDL
    congr 2
    exact congrArg List.ofFn (funext fun i => by by_cases hi : i = jStar <;> simp [hi])
  rw [hpi]
  simp only [ringIdealKeyGen, PrimeOrderGroupFamily.schnorrIdealKeyGen,
    PMF.iid_map, PMF.iid_eq_pi, PMF.pi_uniformOfFintype, PMF.bind_map]
  refine PMF.bind_congr_on_support _ _ _ fun sks _ => ?_
  simp [List.map_ofFn, Function.comp_def]

/-- Independence of `jStar` from any event `f` that only inspects `ringW`. -/
lemma prob_eq_jStar_of_indep {d : F.Desc} {m : ℕ} [NeZero m] {α : Type}
    (μ : List (List Bool) → PMF α) (idx : List (List Bool) → α → Option (Fin m)) :
    ((do
      let jStar ← PMF.uniformOfFintype (Fin m)
      let keys ← ringIdealKeyGen F d m
      let a ← μ keys.1
      return decide (idx keys.1 a = some jStar) : PMF Bool) true).toReal =
    ((do
      let keys ← ringIdealKeyGen F d m
      let a ← μ keys.1
      return (idx keys.1 a).isSome : PMF Bool) true).toReal / m := by
  have hbind :
      (do
        let jStar ← PMF.uniformOfFintype (Fin m)
        let keys ← ringIdealKeyGen F d m
        let a ← μ keys.1
        return decide (idx keys.1 a = some jStar) : PMF Bool) =
      ((ringIdealKeyGen F d m).bind fun keys => (μ keys.1).bind fun a =>
        (PMF.uniformOfFintype (Fin m)).map fun jStar =>
          decide (idx keys.1 a = some jStar)) := by
    simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, ← PMF.bind_pure_comp,
      Function.comp_def]
    rw [PMF.bind_comm]
    refine PMF.bind_congr_on_support _ _ _ fun keys _ => ?_
    exact PMF.bind_comm _ _ _
  have heval :
      ((ringIdealKeyGen F d m).bind fun keys => (μ keys.1).bind fun a =>
        (PMF.uniformOfFintype (Fin m)).map fun jStar =>
          decide (idx keys.1 a = some jStar)) true =
      ((do
        let keys ← ringIdealKeyGen F d m
        let a ← μ keys.1
        return (idx keys.1 a).isSome : PMF Bool) true) * (m : ENNReal)⁻¹ := by
    simp only [PMF.bind_apply, PMF.map_apply, PMF.pure_apply, PMF.monad_bind_eq_bind,
      PMF.monad_pure_eq_pure, ← ENNReal.tsum_mul_right]
    refine tsum_congr fun keys => ?_
    rw [mul_assoc]
    refine congrArg ((ringIdealKeyGen F d m) keys * ·) ?_
    rw [← ENNReal.tsum_mul_right]
    refine tsum_congr fun a => ?_
    rw [mul_assoc, tsum_fintype]
    cases h : idx keys.1 a with
    | none => simp
    | some k =>
      rw [Finset.sum_eq_single k (fun b _ hbk => by simp [Ne.symm hbk]) (by simp)]
      simp [PMF.uniformOfFintype_apply]
  rw [hbind, heval, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, div_eq_mul_inv]

end Helpers

section IdealSigning

variable (F : PrimeOrderGroupFamily)

/-- Shared query-bounded `CloseTo` induction: replacing one stateful handler `h₁` by a
`δ`-close handler `h₂` over a `Q`-query-bounded program costs at most `Q * δ`. -/
lemma closeTo_runWith_of_isQueryBounded {ι σ α : Type} {spec : ι → Type}
    (h₁ h₂ : (q : ι) → StateT σ PMF (spec q)) {δ : ℝ≥0}
    (hstep : ∀ q s, CloseTo (h₁ q s) (h₂ q s) δ)
    {prog : OracleComp spec α} {Q : ℕ} (hb : IsQueryBounded prog Q) (s : σ) :
    CloseTo ((interpret h₁ prog).run s) ((interpret h₂ prog).run s) ((Q : ℝ≥0) * δ) := by
  induction hb generalizing s with
  | pure _ n =>
    simp only [run_interpret_pure]
    exact (CloseTo.refl _).mono bot_le
  | liftBind q cont n _ ih =>
    simp only [run_interpret_bind, run_interpret_query, Probability.PMF.monad_bind_eq_bind]
    have h := (hstep q s).bind fun y _ => ih y.1 y.2
    refine h.mono ?_
    simp only [Nat.cast_add, Nat.cast_one, ENNReal.coe_add, ENNReal.coe_one]
    rw [add_mul, one_mul, add_comm]

/-- Ideal-nonce word-level CDS ring signing: identical to `cdsRingSign`, except every nonce
is drawn uniformly in `ZMod (F.order d)` instead of `F.sampleExp n d`. -/
noncomputable def cdsRingSignIdeal (d : F.Desc) (w : ℕ) (ring : List (List Bool)) (π : ℕ)
    (sk msg : List Bool) : FunctionOracleComp Unit (List Bool) :=
  if ring.length == 0 || !(π < ring.length) then pure []
  else do
    let r ← ProbOracleComp.sample (ProbComp.uniform (ZMod (F.order d)))
    let cs ← ProbOracleComp.sample (OracleComp.replicate ring.length
      (ProbComp.uniform (ZMod (F.order d))))
    let ss ← ProbOracleComp.sample (OracleComp.replicate ring.length
      (ProbComp.uniform (ZMod (F.order d))))
    let cNats := cs.map ZMod.val
    let sNats := ss.map ZMod.val
    let commits := cdsCommitList F d (F.encode d (F.generator d)) ring π r.val cNats sNats
    let hBits ← List.take w <$> ProbOracleComp.query
      ((), encRingHashInput ⟨ring, msg, encList encBits commits⟩)
    return cdsFinishSig (F.order d) π (ofBits sk) r.val commits cNats sNats hBits

/-- Ideal-nonce word-level AOS ring signing: identical to `aosRingSign`, except nonces are drawn
uniformly in `ZMod (F.order d)`. -/
noncomputable def aosRingSignIdeal (d : F.Desc) (w : ℕ) (ring : List (List Bool)) (π : ℕ)
    (sk msg : List Bool) : FunctionOracleComp Unit (List Bool) :=
  if ring.length == 0 || !(π < ring.length) then pure []
  else do
    let r ← ProbOracleComp.sample (ProbComp.uniform (ZMod (F.order d)))
    let ss ← ProbOracleComp.sample (OracleComp.replicate ring.length
      (ProbComp.uniform (ZMod (F.order d))))
    let resps0 := ss.map fun s => (s.val % F.order d).bits
    let rPoint := F.schnorrCommitBits (d, (r.val % F.order d).bits)
    let cSucc ← List.take w <$> ProbOracleComp.query
      ((), encRingHashInput ⟨ring, msg, rPoint⟩)
    let stTail ← OracleComp.iterate (ring.length - 1 - π)
      (aosWalkStep F d w ring msg resps0) (π + 1, cSucc)
    let c0 := stTail.2
    let stHead ← OracleComp.iterate π (aosWalkStep F d w ring msg resps0) (0, c0)
    let sPi := F.schnorrRespondBits (d, sk, (r.val % F.order d).bits, stHead.2)
    return encAOSRingSigWord ⟨c0, resps0.zipIdx.map fun (s, i) => if i == π then sPi else s⟩

private lemma closeTo_sampleExp_mod_uniform (n : ℕ) (d : F.Desc) :
    CloseTo ((ProbComp.eval (F.sampleExp n d)).map fun k => (k % F.order d : ℕ))
      ((ProbComp.eval (ProbComp.uniform (ZMod (F.order d)))).map ZMod.val)
      (1 / 2 ^ n : ℝ≥0) := by
  have h := (F.closeTo_uniform_sampleExp n d).symm.map ZMod.val
  simpa only [PMF.map_comp, Function.comp_def, ZMod.val_natCast, ProbComp.eval_uniform,
    one_div] using h

lemma closeTo_replicate_sampleExp_mod_uniform (n : ℕ) (d : F.Desc) (k : ℕ) :
    CloseTo ((ProbComp.eval (OracleComp.replicate k (F.sampleExp n d))).map
        (List.map (· % F.order d)))
      ((ProbComp.eval (OracleComp.replicate k (ProbComp.uniform (ZMod (F.order d))))).map
        (List.map ZMod.val))
      ((k : ℝ≥0) * (1 / 2 ^ n : ℝ≥0)) := by
  rw [ProbComp.eval_replicate_iid, ProbComp.eval_replicate_iid]
  have hraw := ((CloseTo.piFin fun _ : Fin k => (F.closeTo_uniform_sampleExp n d).symm).map
    List.ofFn).map (List.map ZMod.val)
  simpa only [PMF.piFin_const, PMF.map_comp, Function.comp_def, PMF.iid_map, List.map_ofFn,
    ZMod.val_natCast, ProbComp.eval_uniform, ENNReal.coe_mul, ENNReal.coe_natCast] using hraw

lemma cdsOtherSum_map_mod (q π : ℕ) (cs : List ℕ) :
    cdsOtherSum q π (cs.map (· % q)) = cdsOtherSum q π cs := by
  by_cases hq : q = 0
  · subst hq; simp [cdsOtherSum]
  have hqf : (q == 0) = false := beq_false_of_ne hq
  have hsum : ∀ (l : List (ℕ × ℕ)) (acc : ℕ),
      (l.map (Prod.map (· % q) id)).foldl
        (fun acc x => if (x.2 == π) = true then acc % q else (acc + x.1) % q) acc =
      l.foldl
        (fun acc x => if (x.2 == π) = true then acc % q else (acc + x.1) % q) acc := by
    intro l
    induction l with
    | nil => intro acc; rfl
    | cons x l ih =>
      intro acc
      obtain ⟨c, i⟩ := x
      simp only [List.map_cons, List.foldl_cons, Prod.map_apply, id_eq]
      by_cases hi : i == π
      · simp only [hi, ↓reduceIte]; exact ih _
      · simp only [hi, Bool.false_eq_true, ↓reduceIte]
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; exact ih _
  simp only [cdsOtherSum, List.zipIdx_map, hqf, Bool.false_eq_true, ↓reduceIte]
  congr 1; simpa only [List.zipIdx_eq_zip_range'] using hsum cs.zipIdx 0

private lemma smul_mod_order (d : F.Desc) (a : ℕ) (x : F.Carrier d) :
    F.smul (d, a % F.order d, F.encode d x) = F.smul (d, a, F.encode d x) := by
  simp only [F.smul_encode, ZMod.natCast_mod]

private lemma cdsCommitList_mod (d : F.Desc) (ring : List (List Bool))
    (hring : ∀ pk ∈ ring, ∃ x : F.Carrier d, pk = F.encode d x)
    (π r : ℕ) (cs ss : List ℕ) :
    cdsCommitList F d (F.encode d (F.generator d)) ring π (r % F.order d)
        (cs.map (· % F.order d)) (ss.map (· % F.order d)) =
      cdsCommitList F d (F.encode d (F.generator d)) ring π r cs ss := by
  simp only [cdsCommitList]
  refine List.map_congr_left fun x hx => ?_
  by_cases hi : x.2 == π
  · simp only [hi, ↓reduceIte, smul_mod_order]
  · have hx1 : x.1 ∈ ring := (List.of_mem_zip (List.zipIdx_eq_zip_range' ▸ hx)).1
    obtain ⟨y, hy⟩ := hring x.1 hx1
    have hcs : (cs.map (· % F.order d)).getD x.2 0 % F.order d = cs.getD x.2 0 % F.order d := by
      cases h : cs[x.2]? <;> simp [List.getD_eq_getElem?_getD, h]
    have hss : F.smul (d, (ss.map (· % F.order d)).getD x.2 0, F.encode d (F.generator d)) =
        F.smul (d, ss.getD x.2 0, F.encode d (F.generator d)) := by
      rw [← smul_mod_order]
      have hm : (ss.map (· % F.order d)).getD x.2 0 % F.order d = ss.getD x.2 0 % F.order d := by
        cases h : ss[x.2]? <;> simp [List.getD_eq_getElem?_getD, h]
      rw [hm, smul_mod_order]
    simp only [hi, Bool.false_eq_true, ↓reduceIte, hy, hcs, hss]

private lemma cdsFinishSig_mod (q π sk r : ℕ) (commits : List (List Bool))
    (cs ss : List ℕ) (hBits : List Bool) :
    cdsFinishSig q π sk (r % q) commits (cs.map (· % q)) (ss.map (· % q)) hBits =
      cdsFinishSig q π sk r commits cs ss hBits := by
  simp only [cdsFinishSig, List.zipIdx_map, List.map_map]
  congr 1; congr 1
  · refine List.map_congr_left fun ⟨c, i⟩ _ => ?_
    by_cases hi : i == π
    · simp only [Function.comp_apply, Prod.map_apply, id_eq, hi, ↓reduceIte, cdsOtherSum_map_mod]
    · simp only [Function.comp_apply, Prod.map_apply, id_eq, hi, Bool.false_eq_true, ↓reduceIte,
        Nat.mod_mod]
  · refine List.map_congr_left fun ⟨s, i⟩ _ => ?_
    by_cases hi : i == π
    · simp only [Function.comp_apply, Prod.map_apply, id_eq, hi, ↓reduceIte, cdsOtherSum_map_mod]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    · simp only [Function.comp_apply, Prod.map_apply, id_eq, hi, Bool.false_eq_true, ↓reduceIte,
        Nat.mod_mod]

/-- Replacing `F.sampleExp n d` nonces in `cdsRingSign` with ideal uniform `ZMod (F.order d)`
nonces changes the output/cache law by at most `(2 * ring.length + 1) / 2 ^ n` whenever all ring
keys are valid encoded group elements. -/
lemma closeTo_wordCacheRunWith_cdsRingSign (n : ℕ) (d : F.Desc) (w : ℕ)
    (ring : List (List Bool)) (hring : ∀ pk ∈ ring, ∃ x : F.Carrier d, pk = F.encode d x)
    (π : ℕ) (sk msg : List Bool) (cache : List (List Bool × BitString w)) :
    CloseTo (wordCacheRunWith w (cdsRingSign F n d w ring π sk msg) cache)
      (wordCacheRunWith w (cdsRingSignIdeal F d w ring π sk msg) cache)
      (((2 * ring.length + 1 : ℕ) : ℝ≥0) * (1 / 2 ^ n : ℝ≥0)) := by
  by_cases hcond : ring.length == 0 || !(π < ring.length)
  · rw [cdsRingSign, cdsRingSignIdeal, ite_eq_left_of_eq_true _ _ (eq_true hcond),
      ite_eq_left_of_eq_true _ _ (eq_true hcond)]
    exact (CloseTo.refl _).mono bot_le
  have h1 := (closeTo_sampleExp_mod_uniform F n d).bind fun r _ =>
    (closeTo_replicate_sampleExp_mod_uniform F n d ring.length).bind fun cs _ =>
      (closeTo_replicate_sampleExp_mod_uniform F n d ring.length).bind fun ss _ =>
        CloseTo.refl (wordCacheRunWith w (do
          let commits := cdsCommitList F d (F.encode d (F.generator d)) ring π r cs ss
          let hBits ← List.take w <$> ProbOracleComp.query
            ((), encRingHashInput ⟨ring, msg, encList encBits commits⟩)
          return cdsFinishSig (F.order d) π (ofBits sk) r commits cs ss hBits) cache)
  have hL : ((ProbComp.eval (F.sampleExp n d)).map fun k => (k % F.order d : ℕ)).bind
      (fun r => ((ProbComp.eval (OracleComp.replicate ring.length (F.sampleExp n d))).map
        (List.map (· % F.order d))).bind fun cs =>
          ((ProbComp.eval (OracleComp.replicate ring.length (F.sampleExp n d))).map
            (List.map (· % F.order d))).bind fun ss =>
              wordCacheRunWith w (do
                let commits := cdsCommitList F d (F.encode d (F.generator d)) ring π r cs ss
                let hBits ← List.take w <$> ProbOracleComp.query
                  ((), encRingHashInput ⟨ring, msg, encList encBits commits⟩)
                return cdsFinishSig (F.order d) π (ofBits sk) r commits cs ss hBits) cache) =
      wordCacheRunWith w (cdsRingSign F n d w ring π sk msg) cache := by
    rw [cdsRingSign, ite_eq_right_of_eq_false _ _ (eq_false hcond)]
    simp only [wordCacheRunWith, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
      PMF.bind_map, Function.comp_def, cdsCommitList_mod F d ring hring, cdsFinishSig_mod]
  have hR : ((ProbComp.eval (ProbComp.uniform (ZMod (F.order d)))).map ZMod.val).bind
      (fun r => ((ProbComp.eval (OracleComp.replicate ring.length
        (ProbComp.uniform (ZMod (F.order d))))).map (List.map ZMod.val)).bind fun cs =>
          ((ProbComp.eval (OracleComp.replicate ring.length
            (ProbComp.uniform (ZMod (F.order d))))).map (List.map ZMod.val)).bind fun ss =>
              wordCacheRunWith w (do
                let commits := cdsCommitList F d (F.encode d (F.generator d)) ring π r cs ss
                let hBits ← List.take w <$> ProbOracleComp.query
                  ((), encRingHashInput ⟨ring, msg, encList encBits commits⟩)
                return cdsFinishSig (F.order d) π (ofBits sk) r commits cs ss hBits) cache) =
      wordCacheRunWith w (cdsRingSignIdeal F d w ring π sk msg) cache := by
    rw [cdsRingSignIdeal, ite_eq_right_of_eq_false _ _ (eq_false hcond)]
    simp only [wordCacheRunWith, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
      PMF.bind_map, Function.comp_def]
  rw [hL, hR] at h1
  refine h1.mono (ENNReal.coe_le_coe.mpr ?_)
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, add_zero]
  ring_nf; exact le_rfl

/-- Replacing `F.sampleExp n d` nonces in `aosRingSign` with ideal uniform `ZMod (F.order d)`
nonces changes the output/cache law by at most `(ring.length + 1) / 2 ^ n`. -/
lemma closeTo_wordCacheRunWith_aosRingSign (n : ℕ) (d : F.Desc) (w : ℕ)
    (ring : List (List Bool)) (π : ℕ) (sk msg : List Bool)
    (cache : List (List Bool × BitString w)) :
    CloseTo (wordCacheRunWith w (aosRingSign F n d w ring π sk msg) cache)
      (wordCacheRunWith w (aosRingSignIdeal F d w ring π sk msg) cache)
      (((ring.length + 1 : ℕ) : ℝ≥0) * (1 / 2 ^ n : ℝ≥0)) := by
  by_cases hcond : ring.length == 0 || !(π < ring.length)
  · rw [aosRingSign, aosRingSignIdeal, ite_eq_left_of_eq_true _ _ (eq_true hcond),
      ite_eq_left_of_eq_true _ _ (eq_true hcond)]
    exact (CloseTo.refl _).mono bot_le
  have h1 := (closeTo_sampleExp_mod_uniform F n d).bind fun r _ =>
    (closeTo_replicate_sampleExp_mod_uniform F n d ring.length).bind fun ss _ =>
      CloseTo.refl (wordCacheRunWith w (do
        let resps0 := ss.map fun s => (s % F.order d).bits
        let rPoint := F.schnorrCommitBits (d, (r % F.order d).bits)
        let cSucc ← List.take w <$> ProbOracleComp.query
          ((), encRingHashInput ⟨ring, msg, rPoint⟩)
        let stTail ← OracleComp.iterate (ring.length - 1 - π)
          (aosWalkStep F d w ring msg resps0) (π + 1, cSucc)
        let stHead ← OracleComp.iterate π (aosWalkStep F d w ring msg resps0) (0, stTail.2)
        let sPi := F.schnorrRespondBits (d, sk, (r % F.order d).bits, stHead.2)
        return encAOSRingSigWord ⟨stTail.2, resps0.zipIdx.map fun (s, i) =>
          if i == π then sPi else s⟩) cache)
  have hL : ((ProbComp.eval (F.sampleExp n d)).map fun k => (k % F.order d : ℕ)).bind
      (fun r => ((ProbComp.eval (OracleComp.replicate ring.length (F.sampleExp n d))).map
        (List.map (· % F.order d))).bind fun ss =>
          wordCacheRunWith w (do
            let resps0 := ss.map fun s => (s % F.order d).bits
            let rPoint := F.schnorrCommitBits (d, (r % F.order d).bits)
            let cSucc ← List.take w <$> ProbOracleComp.query
              ((), encRingHashInput ⟨ring, msg, rPoint⟩)
            let stTail ← OracleComp.iterate (ring.length - 1 - π)
              (aosWalkStep F d w ring msg resps0) (π + 1, cSucc)
            let stHead ← OracleComp.iterate π (aosWalkStep F d w ring msg resps0) (0, stTail.2)
            let sPi := F.schnorrRespondBits (d, sk, (r % F.order d).bits, stHead.2)
            return encAOSRingSigWord ⟨stTail.2, resps0.zipIdx.map fun (s, i) =>
              if i == π then sPi else s⟩) cache) =
      wordCacheRunWith w (aosRingSign F n d w ring π sk msg) cache := by
    rw [aosRingSign, ite_eq_right_of_eq_false _ _ (eq_false hcond)]
    simp only [wordCacheRunWith, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
      PMF.bind_map, Function.comp_def, List.map_map, Nat.mod_mod]
  have hR : ((ProbComp.eval (ProbComp.uniform (ZMod (F.order d)))).map ZMod.val).bind
      (fun r => ((ProbComp.eval (OracleComp.replicate ring.length
        (ProbComp.uniform (ZMod (F.order d))))).map (List.map ZMod.val)).bind fun ss =>
          wordCacheRunWith w (do
            let resps0 := ss.map fun s => (s % F.order d).bits
            let rPoint := F.schnorrCommitBits (d, (r % F.order d).bits)
            let cSucc ← List.take w <$> ProbOracleComp.query
              ((), encRingHashInput ⟨ring, msg, rPoint⟩)
            let stTail ← OracleComp.iterate (ring.length - 1 - π)
              (aosWalkStep F d w ring msg resps0) (π + 1, cSucc)
            let stHead ← OracleComp.iterate π (aosWalkStep F d w ring msg resps0) (0, stTail.2)
            let sPi := F.schnorrRespondBits (d, sk, (r % F.order d).bits, stHead.2)
            return encAOSRingSigWord ⟨stTail.2, resps0.zipIdx.map fun (s, i) =>
              if i == π then sPi else s⟩) cache) =
      wordCacheRunWith w (aosRingSignIdeal F d w ring π sk msg) cache := by
    rw [aosRingSignIdeal, ite_eq_right_of_eq_false _ _ (eq_false hcond)]
    simp only [wordCacheRunWith, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
      PMF.bind_map, Function.comp_def, List.map_map, Nat.mod_eq_of_lt (ZMod.val_lt _)]
  rw [hL, hR] at h1
  refine h1.mono (ENNReal.coe_le_coe.mpr ?_)
  simp only [Nat.cast_add, Nat.cast_one, add_zero]
  ring_nf; exact le_rfl

end IdealSigning

section AdaptiveHelpers

/-- Injects fixed-width `BitString w` into `List Bool` via `List.ofFn`. -/
def ofFnEmb (w : ℕ) : BitString w ↪ List Bool :=
  ⟨List.ofFn, List.ofFn_injective⟩

/-- Convert a natural number to a fixed-width `BitString w` by taking its low `w` bits. -/
def toBitString (w n : ℕ) : BitString w :=
  fun i => n.testBit i.val

lemma toBitString_ofBits (w : ℕ) (h : BitString w) :
    toBitString w (ofBits (List.ofFn h)) = h := by
  have hlt : ofBits (List.ofFn h) < 2 ^ w := by
    simpa only [List.length_ofFn] using ofBits_lt_two_pow (List.ofFn h)
  have heq : toBitString w (ofBits (List.ofFn h)) =
      (BitString.equivFin w).symm ⟨ofBits (List.ofFn h), hlt⟩ := by
    funext i
    exact (BitString.equivFin_symm_apply ⟨ofBits (List.ofFn h), hlt⟩ i).symm
  rw [heq]
  have hfin : (⟨ofBits (List.ofFn h), hlt⟩ : Fin (2 ^ w)) = BitString.equivFin w h :=
    Fin.ext (ofBits_ofFn h)
  rw [hfin, Equiv.symm_apply_apply]

lemma pmf_map_inj_on_fst_le {α β γ : Type} [Fintype α] [Nonempty α]
    (μ : PMF β) (f : α → β → γ)
    (hinj : ∀ b a₁ a₂, f a₁ b = f a₂ b → a₁ = a₂) (y : γ) :
    ((PMF.uniformOfFintype α).bind fun a => μ.map fun b => f a b) y ≤
      (Fintype.card α : ENNReal)⁻¹ := by
  classical
  simp_rw [← PMF.bind_pure_comp, Function.comp_def]
  rw [PMF.bind_comm]
  simp only [PMF.bind_apply, PMF.pure_apply]
  have hrow : ∀ b, (∑' a : α, (PMF.uniformOfFintype α) a * if y = f a b then (1 : ENNReal) else 0) ≤
      (Fintype.card α : ENNReal)⁻¹ := by
    intro b
    rw [tsum_fintype]
    by_cases hex : ∃ a₀ : α, y = f a₀ b
    · obtain ⟨a₀, ha₀⟩ := hex
      rw [Finset.sum_eq_single a₀]
      · simp [ha₀, PMF.uniformOfFintype_apply]
      · intro a _ hne
        have hneq : y ≠ f a b := fun h => hne (hinj b a₀ a (ha₀.symm.trans h)).symm
        simp [hneq]
      · intro hnot; exact absurd (Finset.mem_univ a₀) hnot
    · simp only [not_exists] at hex
      have h0 : ∀ a : α, (if y = f a b then (Fintype.card α : ENNReal)⁻¹ else 0) = 0 :=
        fun a => ite_eq_right_iff.mpr fun h => absurd h (hex a)
      simp [PMF.uniformOfFintype_apply, h0]
  have hsum : (∑' b : β, μ b *
      ∑' a : α, (PMF.uniformOfFintype α) a * if y = f a b then (1 : ENNReal) else 0) ≤
      ∑' b : β, μ b * (Fintype.card α : ENNReal)⁻¹ :=
    tsum_le_tsum fun b => mul_le_mul_right (hrow b) _
  exact hsum.trans_eq (by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul])

private lemma pmf_bind_uniform_decide_eq (ν : PMF Bool) :
    ((PMF.uniformOfFintype Bool).bind fun b => ν.map fun g => decide (g = b)) true =
      (2 : ENNReal)⁻¹ := by
  simp_rw [← PMF.bind_pure_comp, Function.comp_def]
  rw [PMF.bind_comm]
  simp only [PMF.bind_apply, PMF.pure_apply, tsum_bool, PMF.uniformOfFintype_apply,
    Fintype.card_bool, Nat.cast_ofNat, decide_true, decide_false, ↓reduceIte,
    Bool.false_eq_true, Bool.true_eq_false, mul_one, mul_zero, add_zero, zero_add]
  rw [← add_mul]
  have hsum : ν false + ν true = 1 := by simpa only [tsum_bool] using PMF.tsum_coe ν
  rw [hsum, one_mul]

private lemma pmf_bind_uniform_decide_eq_uniform (ν : PMF Bool) :
    ((PMF.uniformOfFintype Bool).bind fun b => ν.map fun g => decide (g = b)) =
      PMF.uniformOfFintype Bool := by
  ext b0; cases b0 with
  | true =>
    rw [pmf_bind_uniform_decide_eq ν]
    simp [PMF.uniformOfFintype_apply, Fintype.card_bool]
  | false =>
    have hsum1 := PMF.tsum_coe
      ((PMF.uniformOfFintype Bool).bind fun b => ν.map fun g => decide (g = b))
    have hsum2 := PMF.tsum_coe (PMF.uniformOfFintype Bool)
    simp only [tsum_bool, pmf_bind_uniform_decide_eq] at hsum1 hsum2
    have hu : (PMF.uniformOfFintype Bool) true = (2 : ENNReal)⁻¹ := by
      simp [PMF.uniformOfFintype_apply, Fintype.card_bool]
    rw [hu] at hsum2
    exact (ENNReal.add_right_inj (by simp : ((2 : ENNReal)⁻¹) ≠ ⊤)).mp (by
      rw [add_comm ((2 : ENNReal)⁻¹), add_comm ((2 : ENNReal)⁻¹)]
      exact hsum1.trans hsum2.symm)

lemma closeTo_runWith_of_probQueryBounded {Query σ α : Type} {spec : Query → Type}
    (h₁ h₂ : (q : Query) → StateT σ PMF (spec q)) {δ : ℝ≥0}
    (hstep : ∀ q s, CloseTo (h₁ q s) (h₂ q s) δ)
    {prog : ProbOracleComp spec α} {Q : ℕ} (hb : ProbOracleComp.IsQueryBounded prog Q) (s : σ) :
    CloseTo (ProbOracleComp.runWith h₁ prog s) (ProbOracleComp.runWith h₂ prog s)
      ((Q : ℝ≥0) * δ) := by
  rw [ProbOracleComp.runWith_eq_run_interpret, ProbOracleComp.runWith_eq_run_interpret]
  induction hb generalizing s with
  | pure _ n =>
    simp only [run_interpret_pure]
    exact (CloseTo.refl _).mono bot_le
  | liftBind q cont n _ ih =>
    simp only [run_interpret_bind, run_interpret_query, Probability.PMF.monad_bind_eq_bind]
    rcases q with k | q
    · have h := (CloseTo.refl (StateT.lift (ProbComp.unifOracle k) s)).bind fun y _ =>
        ih y.1 y.2
      simpa only [OracleComp.sumHandler, Sum.elim_inl, add_zero, zero_add] using h
    · have h := (hstep q s).bind fun y _ => ih y.1 y.2
      refine h.mono ?_
      simp only [Sum.elim_inr, Nat.cast_add, Nat.cast_one, ENNReal.coe_add, ENNReal.coe_one]
      rw [add_mul, one_mul, add_comm]

/-- Any `IsPPTOn` generator of `(ringW, skWords)` composed with a polynomially bounded setup and
ring size produces ring-key and full-key-exposure words of polynomially bounded length. -/
private lemma exists_poly_length_ringKeyGen (F : PrimeOrderGroupFamily)
    {setup : ℕ → ProbComp F.Desc}
    (hsetup : ∃ c₀ e₀, ∀ n d, d ∈ (ProbComp.eval (setup n)).support →
      (F.encDesc d).length ≤ c₀ * (n + 1) ^ e₀)
    {ringSize : ℕ → ℕ} (hringPoly : PolynomiallyBounded ringSize) :
    ∃ keyC keyD, ∀ n d keys,
      d ∈ (ProbComp.eval (setup n)).support →
      keys ∈ (ProbComp.eval (ringKeyGen F n d (ringSize n))).support →
      (encProd F.encDesc (encList encBits) (d, keys.1)).length ≤ keyC * (n + 1) ^ keyD ∧
      (encProd F.encDesc (encProd (encList encBits) (encList encBits))
        (d, keys.1, keys.2)).length ≤ keyC * (n + 1) ^ keyD := by
  obtain ⟨c₀, e₀, hdesc⟩ := hsetup
  obtain ⟨cr, dr, hr⟩ := polynomiallyBounded_iff_le.mp hringPoly
  obtain ⟨ck, dk, hkeys⟩ := (isPPTOn_ringKeyGen F).length_le
  set e := max 1 (max e₀ dr)
  set ce := 2 * c₀ + cr + 5
  refine ⟨2 * c₀ + ck * ce ^ dk + 2, max e₀ (dk * e + dk), fun n d keys hd hk => ?_⟩
  have hklen := hkeys (n, d, ringSize n) keys hk
  have hdlen := hdesc n d hd
  have hrlen := hr n
  have hin : (encProd encUnary (encProd F.encDesc encUnary) (n, d, ringSize n)).length + 1 ≤
      ce * (n + 1) ^ e := by
    simp only [length_encProd, encUnary_apply, List.length_replicate]
    have hepos : 0 < e := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
    have hpow1 : n + 1 ≤ (n + 1) ^ e := Nat.le_self_pow (Nat.ne_zero_of_lt hepos) (n + 1)
    have h1 : n ≤ (n + 1) ^ e := (Nat.le_succ n).trans hpow1
    have h2 : (F.encDesc d).length ≤ c₀ * (n + 1) ^ e :=
      hdlen.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos n)
        (le_trans (le_max_left _ _) (le_max_right _ _))))
    have h3 : ringSize n ≤ cr * (n + 1) ^ e :=
      hrlen.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos n)
        (le_trans (le_max_right _ _) (le_max_right _ _))))
    have hn1 : 1 ≤ (n + 1) ^ e := Nat.one_le_pow _ _ (Nat.succ_pos n)
    dsimp only [ce]; nlinarith
  have hprod : (encProd (encList encBits) (encList encBits) keys).length ≤
      ck * ce ^ dk * (n + 1) ^ (dk * e) := by
    have hpow : (ce * (n + 1) ^ e) ^ dk = ce ^ dk * (n + 1) ^ (dk * e) := by
      rw [mul_pow, ← pow_mul, mul_comm e dk]
    calc (encProd (encList encBits) (encList encBits) keys).length
        ≤ ck * ((encProd encUnary (encProd F.encDesc encUnary) (n, d, ringSize n)).length + 1) ^
            dk := hklen
      _ ≤ ck * (ce * (n + 1) ^ e) ^ dk :=
          Nat.mul_le_mul_left ck (Nat.pow_le_pow_left hin dk)
      _ = ck * ce ^ dk * (n + 1) ^ (dk * e) := by rw [hpow, mul_assoc]
  have hd_le : (F.encDesc d).length ≤ c₀ * (n + 1) ^ max e₀ (dk * e + dk) :=
    hdlen.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos n) (le_max_left _ _)))
  have hprod_le : (encProd (encList encBits) (encList encBits) keys).length ≤
      ck * ce ^ dk * (n + 1) ^ max e₀ (dk * e + dk) :=
    hprod.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos n)
      (le_trans (Nat.le_add_right _ _) (le_max_right _ _))))
  have hp3 : 1 ≤ (n + 1) ^ max e₀ (dk * e + dk) := Nat.one_le_pow _ _ (Nat.succ_pos n)
  have hl1 : (encList encBits keys.1).length ≤
      (encProd (encList encBits) (encList encBits) keys).length :=
    length_le_encProd_left (encList encBits) (encList encBits) keys
  simp only [length_encProd] at hprod_le ⊢
  constructor <;> linarith

end AdaptiveHelpers

section CDSSimulator

variable (F : PrimeOrderGroupFamily)

/-- Every supported key pair from `ringIdealKeyGen` has `m` valid group/scalar pairs. -/
lemma mem_support_ringIdealKeyGen {d : F.Desc} {m : ℕ}
    {res : List (List Bool) × List (List Bool)}
    (h : res ∈ (ringIdealKeyGen F d m).support) :
    res.1.length = m ∧ res.2.length = m ∧
      ∀ i : Fin m, ∃ sk : ZMod (F.order d),
        res.1[i.val]? = some (F.encode d (sk • F.generator d)) ∧
        res.2[i.val]? = some (F.encScalar d sk) := by
  simp only [ringIdealKeyGen, PMF.mem_support_map_iff] at h
  obtain ⟨pairs, hp, rfl⟩ := h
  refine ⟨by simp, by simp, fun i => ?_⟩
  have hpi : pairs i ∈ (F.schnorrIdealKeyGen d).support := by
    rw [PMF.mem_support_iff, PMF.iid_apply, Finset.prod_ne_zero_iff] at hp
    simpa [PMF.mem_support_iff] using hp i (Finset.mem_univ i)
  simp only [PrimeOrderGroupFamily.schnorrIdealKeyGen, PMF.mem_support_map_iff] at hpi
  obtain ⟨sk, _, hsk⟩ := hpi
  exact ⟨sk, by simp [← hsk]⟩

private lemma uniformOfFintype_restrict_ne (q : ℕ) [NeZero q] {m : ℕ} (π : Fin m) :
    (PMF.uniformOfFintype (Fin m → ZMod q)).map
        (fun f (i : {j : Fin m // j ≠ π}) => f i.val) =
      PMF.uniformOfFintype ({j : Fin m // j ≠ π} → ZMod q) := by
  classical
  let e : (Fin m → ZMod q) ≃ (ZMod q × ({j : Fin m // j ≠ π} → ZMod q)) :=
    { toFun := fun f => (f π, fun i => f i.val)
      invFun := fun p j => if hj : j = π then p.1 else p.2 ⟨j, hj⟩
      left_inv := fun f => funext fun j => by by_cases hj : j = π <;> simp [hj]
      right_inv := fun p => Prod.ext (by simp) (funext fun i => by simp [i.property]) }
  have he : (PMF.uniformOfFintype (Fin m → ZMod q)).map e =
      PMF.uniformOfFintype (ZMod q × ({j : Fin m // j ≠ π} → ZMod q)) :=
    Probability.PMF.uniformOfFintype_map_equiv e
  have hproj : (PMF.uniformOfFintype (ZMod q × ({j : Fin m // j ≠ π} → ZMod q))).map Prod.snd =
      PMF.uniformOfFintype ({j : Fin m // j ≠ π} → ZMod q) := by
    ext g
    rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type, Finset.sum_comm]
    simp only [PMF.uniformOfFintype_apply, Fintype.card_prod]
    rw [Finset.sum_eq_single g (fun b _ hbg => by simp [Ne.symm hbg]) (by simp)]
    simp only [↓reduceIte, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_mul]
    have hne1 : (Fintype.card (ZMod q) : ENNReal) ≠ 0 :=
      Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hne2 : (Fintype.card (ZMod q) : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
    rw [ENNReal.mul_inv (Or.inl hne1) (Or.inl hne2), ← mul_assoc,
      ENNReal.mul_inv_cancel hne1 hne2, one_mul]
  rw [← he, PMF.map_comp] at hproj
  simpa [Function.comp_def, e] using hproj

private lemma cdsOtherSum_fold_cast (q π : ℕ) [NeZero q] (l : List (ℕ × ℕ)) (init : ℕ) :
    ((l.foldl (fun acc (c, i) =>
        if q == 0 then 0 else if i == π then acc % q else (acc + c) % q) init : ℕ) : ZMod q) =
      (init : ZMod q) +
        (l.map fun (c, i) => if i == π then (0 : ZMod q) else (c : ZMod q)).sum := by
  have hq : (q == 0) = false := beq_false_of_ne (NeZero.ne q)
  induction l generalizing init with
  | nil => simp
  | cons x l ih =>
    obtain ⟨c, i⟩ := x
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, hq, Bool.false_eq_true,
      ↓reduceIte] at ih ⊢
    by_cases hi : i == π
    · simp only [hi, ↓reduceIte, zero_add]
      rw [ih (init % q), ZMod.natCast_mod]
    · simp only [hi, Bool.false_eq_true, ↓reduceIte]
      rw [ih ((init + c) % q), ZMod.natCast_mod, Nat.cast_add, add_assoc]

lemma cdsOtherSum_ofFn_cast (q : ℕ) [NeZero q] {m : ℕ} (π : Fin m)
    (cs : Fin m → ZMod q) :
    (cdsOtherSum q π.val (List.ofFn fun i : Fin m => (cs i).val) : ZMod q) =
      ∑ j : {j : Fin m // j ≠ π}, cs j.val := by
  have h1 : (cdsOtherSum q π.val (List.ofFn fun i : Fin m => (cs i).val) : ZMod q) =
      ((List.ofFn fun i : Fin m => (cs i).val).zipIdx.map
        fun (c, i) => if i == π.val then (0 : ZMod q) else (c : ZMod q)).sum := by
    simp only [cdsOtherSum, ZMod.natCast_mod, cdsOtherSum_fold_cast, Nat.cast_zero, zero_add]
  have h2 : ((List.ofFn fun i : Fin m => (cs i).val).zipIdx.map
        fun (c, i) => if i == π.val then (0 : ZMod q) else (c : ZMod q)) =
      List.ofFn fun i : Fin m => if i = π then (0 : ZMod q) else cs i := by
    refine List.ext_getElem (by simp) fun k hk₁ hk₂ => ?_
    have hkm : k < m := by simpa using hk₁
    simp only [List.getElem_map, List.getElem_zipIdx, List.getElem_ofFn, zero_add]
    by_cases hkpi : k = π.val
    · have hik : (⟨k, hkm⟩ : Fin m) = π := Fin.ext hkpi
      simp [hkpi]
    · have hik : (⟨k, hkm⟩ : Fin m) ≠ π := fun h => hkpi (congrArg Fin.val h)
      simp [hkpi, hik]
  have hsub : (∑ i : Fin m, if i = π then (0 : ZMod q) else cs i) =
      ∑ i ∈ Finset.univ.filter (· ≠ π), cs i := by
    simp [Finset.sum_filter]
  rw [h1, h2, List.sum_ofFn, hsub, ← Finset.sum_subtype (Finset.univ.filter (· ≠ π))
    (fun _ => by simp)]

private lemma cdsCommitList_ofFn_eq_sign {d : F.Desc} {m : ℕ}
    (ring : Fin m → F.Carrier d) (π : Fin m) (r : ZMod (F.order d))
    (cs ss : Fin m → ZMod (F.order d)) :
    let H : (Fin m → F.Carrier d) → List Bool → (Fin m → F.Carrier d) → ZMod (F.order d) :=
      fun _ _ _ => 0
    let sig := AOSRingSig.sign (F.generator d) H ring ([] : List Bool) π 0 r
      (fun j => cs j.val) (fun j => ss j.val)
    cdsCommitList F d (F.encode d (F.generator d)) (List.ofFn fun i => F.encode d (ring i))
      π.val r.val (List.ofFn fun i => (cs i).val) (List.ofFn fun i => (ss i).val) =
      List.ofFn fun i : Fin m => F.encode d (sig.commit i) := by
  refine List.ext_getElem (by simp [cdsCommitList]) fun k hk₁ hk₂ => ?_
  have hkm : k < m := by simpa [cdsCommitList] using hk₁
  simp only [cdsCommitList, List.getElem_map, List.getElem_zipIdx, List.getElem_ofFn, zero_add,
    AOSRingSig.sign]
  by_cases hkpi : k = π.val
  · have hik : (⟨k, hkm⟩ : Fin m) = π := Fin.ext hkpi
    subst hik
    simp [AOSRingSig.signCommit, F.smul_encode]
  · have hik : (⟨k, hkm⟩ : Fin m) ≠ π := fun h => hkpi (congrArg Fin.val h)
    have hq : 0 < F.order d := (F.prime_order d).pos
    simp only [beq_false_of_ne hkpi, Bool.false_eq_true, ↓reduceIte, List.getD_eq_getElem?_getD,
      List.getElem?_ofFn, hkm, dite_true, Option.getD_some, AOSRingSig.signCommit,
      dite_eq_right_iff.mpr (fun h => absurd h hik), F.smul_encode, F.add_encode]
    rw [Nat.mod_eq_of_lt (ZMod.val_lt _), ZMod.natCast_mod,
      Nat.cast_sub (le_of_lt (ZMod.val_lt _)), ZMod.natCast_self,
      ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, zero_sub, neg_smul, ← sub_eq_add_neg]

private lemma cdsFinishSig_ofFn_eq_sign {d : F.Desc} {w m : ℕ}
    (ring : Fin m → F.Carrier d) (π : Fin m) (msg : List Bool)
    (sk r : ZMod (F.order d)) (cs ss : Fin m → ZMod (F.order d)) (h : BitString w) :
    let H : (Fin m → F.Carrier d) → List Bool → (Fin m → F.Carrier d) → ZMod (F.order d) :=
      fun _ _ _ => (ofBits (List.ofFn h) : ZMod (F.order d))
    let sig := AOSRingSig.sign (F.generator d) H ring msg π sk r
      (fun j => cs j.val) (fun j => ss j.val)
    let commits := cdsCommitList F d (F.encode d (F.generator d))
      (List.ofFn fun i => F.encode d (ring i)) π.val r.val
      (List.ofFn fun i => (cs i).val) (List.ofFn fun i => (ss i).val)
    cdsFinishSig (F.order d) π.val sk.val r.val commits
      (List.ofFn fun i => (cs i).val) (List.ofFn fun i => (ss i).val) (List.ofFn h) =
      encCDSRingSigWord ⟨commits, List.ofFn fun i => F.encScalar d (sig.chal i),
        List.ofFn fun i => F.encScalar d (sig.resp i)⟩ := by
  dsimp only [cdsFinishSig]; congr 1; congr 1
  · refine List.ext_getElem (by simp) fun k hk₁ hk₂ => ?_
    have hkm : k < m := by simpa using hk₁
    simp only [List.getElem_map, List.getElem_zipIdx, List.getElem_ofFn, zero_add,
      PrimeOrderGroupFamily.encScalar, Function.Embedding.coeFn_mk, encNat_apply, AOSRingSig.sign]
    by_cases hkpi : k = π.val
    · have hik : (⟨k, hkm⟩ : Fin m) = π := Fin.ext hkpi
      simp only [hkpi, beq_self_eq_true, ↓reduceIte, AOSRingSig.signChalPi,
        dite_eq_left_iff.mpr (fun h => absurd hik h)]
      congr 1; rw [← ZMod.val_natCast_of_lt (Nat.mod_lt _ (F.prime_order d).pos)]; congr 1
      rw [ZMod.natCast_mod, Nat.cast_sub ((Nat.mod_lt _ (F.prime_order d).pos).le.trans
        (Nat.le_add_left _ _)), Nat.cast_add, ZMod.natCast_self, add_zero, ZMod.natCast_mod,
        cdsOtherSum_ofFn_cast]
    · have hik : (⟨k, hkm⟩ : Fin m) ≠ π := fun h => hkpi (congrArg Fin.val h)
      simp [hkpi, hik, Nat.mod_eq_of_lt (ZMod.val_lt _)]
  · refine List.ext_getElem (by simp) fun k hk₁ hk₂ => ?_
    have hkm : k < m := by simpa using hk₁
    simp only [List.getElem_map, List.getElem_zipIdx, List.getElem_ofFn, zero_add,
      PrimeOrderGroupFamily.encScalar, Function.Embedding.coeFn_mk, encNat_apply, AOSRingSig.sign]
    by_cases hkpi : k = π.val
    · have hik : (⟨k, hkm⟩ : Fin m) = π := Fin.ext hkpi
      simp only [hkpi, beq_self_eq_true, ↓reduceIte, AOSRingSig.signChalPi, dite_true]
      congr 1; rw [← ZMod.val_natCast_of_lt (Nat.mod_lt _ (F.prime_order d).pos)]; congr 1
      rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val,
        ZMod.natCast_zmod_val, ZMod.natCast_mod,
        Nat.cast_sub ((Nat.mod_lt _ (F.prime_order d).pos).le.trans (Nat.le_add_left _ _)),
        Nat.cast_add, ZMod.natCast_self, add_zero, ZMod.natCast_mod, cdsOtherSum_ofFn_cast]
    · have hik : (⟨k, hkm⟩ : Fin m) ≠ π := fun h => hkpi (congrArg Fin.val h)
      simp [hkpi, hik, Nat.mod_eq_of_lt (ZMod.val_lt _)]

private def cdsAnonActive (ringLen : ℕ) (req : List Bool) : Bool :=
  let q := decoderRingAnonQuery.decode req
  (encRingAnonQuery q == req) && (q.i0 < ringLen) && (q.i1 < ringLen)

/-- Uniform pre-sampling distribution `(r, cs, ss)` for the CDS anonymity RO overwrite
simulator. -/
noncomputable def cdsAnonSamplePre (d : F.Desc) (m : ℕ) :
    List Bool → PMF (ZMod (F.order d) × (Fin m → ZMod (F.order d)) × (Fin m → ZMod (F.order d))) :=
  fun _ => PMF.uniformOfFintype _

private noncomputable def cdsAnonPoint (d : F.Desc) (ringW : List (List Bool)) (b : Bool)
    (req : List Bool)
    (c : ZMod (F.order d) × (Fin ringW.length → ZMod (F.order d)) ×
      (Fin ringW.length → ZMod (F.order d))) : List Bool :=
  let q := decoderRingAnonQuery.decode req
  let idx := if b then q.i1 else q.i0
  let commits := cdsCommitList F d (F.encode d (F.generator d)) ringW idx c.1.val
    (List.ofFn fun i => (c.2.1 i).val) (List.ofFn fun i => (c.2.2 i).val)
  encRingHashInput ⟨ringW, q.msg, encList encBits commits⟩

private noncomputable def cdsAnonFinish (d : F.Desc) (w : ℕ) (ringW skWords : List (List Bool))
    (b : Bool) (req : List Bool)
    (c : ZMod (F.order d) × (Fin ringW.length → ZMod (F.order d)) ×
      (Fin ringW.length → ZMod (F.order d)))
    (h : BitString w) (_ : PUnit) : List Bool × PUnit :=
  let q := decoderRingAnonQuery.decode req
  let idx := if b then q.i1 else q.i0
  let commits := cdsCommitList F d (F.encode d (F.generator d)) ringW idx c.1.val
    (List.ofFn fun i => (c.2.1 i).val) (List.ofFn fun i => (c.2.2 i).val)
  (cdsFinishSig (F.order d) idx (ofBits (skWords.getD idx [])) c.1.val commits
    (List.ofFn fun i => (c.2.1 i).val) (List.ofFn fun i => (c.2.2 i).val) (List.ofFn h),
    PUnit.unit)

private lemma cdsAnonPoint_inj (d : F.Desc) (ringW : List (List Bool)) (b : Bool) (req : List Bool)
    (hact : cdsAnonActive ringW.length req = true)
    (cs ss : Fin ringW.length → ZMod (F.order d)) (r₁ r₂ : ZMod (F.order d))
    (h : cdsAnonPoint F d ringW b req (r₁, cs, ss) =
      cdsAnonPoint F d ringW b req (r₂, cs, ss)) : r₁ = r₂ := by
  dsimp only [cdsAnonPoint] at h
  have h1 := congrArg (·.point) (encRingHashInput.injective h)
  have h2 := (encList encBits).injective h1
  set idx := if b then (decoderRingAnonQuery.decode req).i1
    else (decoderRingAnonQuery.decode req).i0
  have hidx : idx < ringW.length := by
    simp only [cdsAnonActive, Bool.and_eq_true, decide_eq_true_eq] at hact
    cases b <;> simp [idx, hact.1.2, hact.2]
  have hget := congrArg (·[idx]?) h2
  simp only [cdsCommitList, List.getElem?_map, List.getElem?_zipIdx,
    List.getElem?_eq_getElem hidx, Option.map_some, zero_add, beq_self_eq_true, ↓reduceIte,
    Option.some.injEq, F.smul_encode, ZMod.natCast_zmod_val] at hget
  exact F.smul_generator_injective d (F.encode_injective d hget)

private lemma cdsAnonStep_eq_lazy_active (n : ℕ) (d : F.Desc) (w : ℕ)
    (ringW skWords : List (List Bool)) (b : Bool) (req : List Bool)
    (c : List (List Bool × BitString w)) (hact : cdsAnonActive ringW.length req = true) :
    (ringAnonStep F (fun _ => cdsRingSignIdeal F) n d w ringW skWords b
        (false, req) c).map (fun (a, c') => (a, (c', PUnit.unit))) =
      OracleComp.interpret
        (RandomOracle.lazyProgramHandler (PMF.uniformOfFintype (BitString w))
          (cdsAnonActive ringW.length) (fun _ _ _ => PMF.pure ([], PUnit.unit))
          (cdsAnonSamplePre F d ringW.length) (cdsAnonPoint F d ringW b)
          (cdsAnonFinish F d w ringW skWords b))
        (ROMSignature.wordQuery (ofFnEmb w) false req) (c, PUnit.unit) := by
  have hact' := hact
  simp only [cdsAnonActive, Bool.and_eq_true, decide_eq_true_eq] at hact'
  have hidx : (if b then (decoderRingAnonQuery.decode req).i1 else
      (decoderRingAnonQuery.decode req).i0) < ringW.length := by
    cases b <;> simp [hact'.1.2, hact'.2]
  have hcond : (ringW.length == 0 ||
      !decide ((if b then (decoderRingAnonQuery.decode req).i1 else
        (decoderRingAnonQuery.decode req).i0) < ringW.length)) = false := by
    have : 0 < ringW.length := Nat.lt_of_le_of_lt (Nat.zero_le _) hidx
    simp [Nat.ne_of_gt this, hidx]
  simp only [ringAnonStep, hact'.1.1, hact'.1.2, hact'.2, decide_true, Bool.true_and, ↓reduceIte,
    wordCacheRunWith, cdsRingSignIdeal, hcond, Bool.false_eq_true, ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_sample, ProbOracleComp.runWith_pure, ProbOracleComp.runWith_map,
    ProbOracleComp.runWith_query, PMF.map_bind, ProbComp.eval_uniform, ProbComp.eval_replicate_iid]
  rw [PMF.iid_eq_pi, Probability.PMF.pi_uniformOfFintype]
  simp only [PMF.map_comp, Function.comp_def, PMF.bind_map, List.map_ofFn]
  simp only [ROMSignature.wordQuery, RandomOracle.lazyProgramHandler, hact, dite_true,
    OracleComp.interpret_query, cdsAnonSamplePre, cdsAnonPoint, cdsAnonFinish]
  rw [← Probability.PMF.uniformOfFintype_prod, ← Probability.PMF.uniformOfFintype_prod]
  simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.bind_map,
    Function.comp_def]
  refine congrArg (PMF.bind _) (funext fun r => congrArg (PMF.bind _) (funext fun cs =>
    congrArg (PMF.bind _) (funext fun ss => congrArg (PMF.bind _) (funext fun res => ?_))))
  simp only [PMF.map, PMF.pure_bind, Prod.map,
    List.take_of_length_le (by simp : (List.ofFn res.1).length ≤ w)]
  rfl

private lemma cdsAnonStep_eq_lazy {α : Type} (n : ℕ) (d : F.Desc) (w : ℕ)
    (ringW skWords : List (List Bool)) (b : Bool) (prog : FunctionOracleComp Bool α)
    (cache : List (List Bool × BitString w)) :
    (ProbOracleComp.runWith (ringAnonStep F (fun _ => cdsRingSignIdeal F) n d w ringW skWords b)
        prog cache).map (fun (a, c) => (a, (c, PUnit.unit))) =
      ProbOracleComp.runWith
        (RandomOracle.lazyProgramHandler (PMF.uniformOfFintype (BitString w))
          (cdsAnonActive ringW.length) (fun _ _ _ => PMF.pure ([], PUnit.unit))
          (cdsAnonSamplePre F d ringW.length) (cdsAnonPoint F d ringW b)
          (cdsAnonFinish F d w ringW skWords b))
        (ROMSignature.routeWordProgram (ofFnEmb w) prog) (cache, PUnit.unit) := by
  have hstep : ∀ (q : Bool × List Bool) (c : List (List Bool × BitString w)),
      (ringAnonStep F (fun _ => cdsRingSignIdeal F) n d w ringW skWords b q c).map
          (fun (a, c') => (a, (c', PUnit.unit))) =
        OracleComp.interpret
          (RandomOracle.lazyProgramHandler (PMF.uniformOfFintype (BitString w))
            (cdsAnonActive ringW.length) (fun _ _ _ => PMF.pure ([], PUnit.unit))
            (cdsAnonSamplePre F d ringW.length) (cdsAnonPoint F d ringW b)
            (cdsAnonFinish F d w ringW skWords b))
          (ROMSignature.wordQuery (ofFnEmb w) q.1 q.2) (c, PUnit.unit) := by
    rintro ⟨op, req⟩ c
    cases op with
    | true =>
      dsimp only [ringAnonStep, ROMSignature.wordQuery]
      rw [ite_eq_left_iff.mpr (fun h => absurd rfl h), OracleComp.interpret_map,
        OracleComp.interpret_query]
      change PMF.map _ _ = StateT.run (⇑(ofFnEmb w) <$> _) (c, PUnit.unit)
      rw [StateT.run_map]
      simp only [RandomOracle.lazyProgramHandler, ofFnEmb, Function.Embedding.coeFn_mk,
        StateT.run, PMF.monad_map_eq_map, PMF.map_comp, Function.comp_def]
    | false =>
      by_cases hact : cdsAnonActive ringW.length req = true
      · exact cdsAnonStep_eq_lazy_active F n d w ringW skWords b req c hact
      · have hact' : ((encRingAnonQuery (decoderRingAnonQuery.decode req) == req) &&
            ((decoderRingAnonQuery.decode req).i0 < ringW.length) &&
            ((decoderRingAnonQuery.decode req).i1 < ringW.length)) = false :=
          Bool.eq_false_iff.mpr (by simpa only [cdsAnonActive, decide_eq_true_eq] using hact)
        simp only [ringAnonStep, hact', Bool.false_eq_true, ↓reduceIte, ROMSignature.wordQuery,
          RandomOracle.lazyProgramHandler, hact, dite_false, OracleComp.interpret_query,
          PMF.map, PMF.pure_bind]
        rfl
  rw [ROMSignature.run_interpret_routeWordProgram, ProbOracleComp.runWith_eq_run_interpret,
    ProbOracleComp.runWith_eq_run_interpret,
    ProbOracleComp.run_interpret_map_state _ _ (fun c => (c, PUnit.unit))]
  · intro q c; exact hstep q c

private lemma cdsOverwrite_eq_signDist {d : F.Desc} {w m : ℕ}
    (ringElems : Fin m → F.Carrier d) (ringW skWords : List (List Bool))
    (hringW : ringW = List.ofFn fun i : Fin m => F.encode d (ringElems i))
    (π : Fin m) (sk : ZMod (F.order d))
    (hsk : ofBits (skWords.getD π.val []) = sk.val) (msg : List Bool)
    (h : BitString w) (cache : List (List Bool × BitString w)) :
    let H : (Fin m → F.Carrier d) → List Bool → (Fin m → F.Carrier d) → ZMod (F.order d) :=
      fun _ _ _ => (ofBits (List.ofFn h) : ZMod (F.order d))
    let pack : AOSRingSig.RingSig (F.Carrier d) (F.order d) m →
        List Bool × List (List Bool × BitString w) × PUnit := fun sig =>
      let commits := List.ofFn fun i : Fin m => F.encode d (sig.commit i)
      let sigW := encCDSRingSigWord ⟨commits,
        List.ofFn fun i => F.encScalar d (sig.chal i),
        List.ofFn fun i => F.encScalar d (sig.resp i)⟩
      (sigW, (encRingHashInput ⟨ringW, msg, encList encBits commits⟩, h) :: cache, PUnit.unit)
    ((PMF.uniformOfFintype (ZMod (F.order d) × (Fin m → ZMod (F.order d)) ×
        (Fin m → ZMod (F.order d)))).map fun c =>
      let commits := cdsCommitList F d (F.encode d (F.generator d)) ringW π.val c.1.val
        (List.ofFn fun i => (c.2.1 i).val) (List.ofFn fun i => (c.2.2 i).val)
      (cdsFinishSig (F.order d) π.val (ofBits (skWords.getD π.val [])) c.1.val commits
        (List.ofFn fun i => (c.2.1 i).val) (List.ofFn fun i => (c.2.2 i).val) (List.ofFn h),
        (encRingHashInput ⟨ringW, msg, encList encBits commits⟩, h) :: cache, PUnit.unit)) =
      (AOSRingSig.signDist (F.generator d) H ringElems msg π sk).map pack := by
  dsimp only
  rw [← Probability.PMF.uniformOfFintype_prod, PMF.map_bind]
  conv_lhs =>
    arg 2; ext r
    rw [PMF.map_comp, ← Probability.PMF.uniformOfFintype_prod, PMF.map_bind]
  simp only [AOSRingSig.signDist, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
    ← PMF.bind_pure_comp, Function.comp_def, PMF.bind_bind, PMF.pure_bind]
  refine congrArg (PMF.bind _) (funext fun r => ?_)
  rw [← uniformOfFintype_restrict_ne (F.order d) π, PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun cs => ?_)
  dsimp only [Function.comp_def]
  rw [PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun ss => ?_)
  dsimp only [Function.comp_def]
  rw [hringW, hsk, cdsFinishSig_ofFn_eq_sign F ringElems π msg sk r cs ss h,
    cdsCommitList_ofFn_eq_sign F ringElems π r cs ss]
  rfl

private lemma cdsOverwriteStep_eq_of_bool {d : F.Desc} {w m : ℕ} [NeZero m]
    (keys : List (List Bool) × List (List Bool)) (hk : keys ∈ (ringIdealKeyGen F d m).support)
    (b : Bool) :
    RandomOracle.overwriteProgramHandler (PMF.uniformOfFintype (BitString w))
        (cdsAnonActive keys.1.length) (fun _ _ _ => PMF.pure ([], PUnit.unit))
        (cdsAnonSamplePre F d keys.1.length) (cdsAnonPoint F d keys.1 b)
        (cdsAnonFinish F d w keys.1 keys.2 b) =
      RandomOracle.overwriteProgramHandler (PMF.uniformOfFintype (BitString w))
        (cdsAnonActive keys.1.length) (fun _ _ _ => PMF.pure ([], PUnit.unit))
        (cdsAnonSamplePre F d keys.1.length) (cdsAnonPoint F d keys.1 false)
        (cdsAnonFinish F d w keys.1 keys.2 false) := by
  obtain ⟨hlen1, _, hmem⟩ := mem_support_ringIdealKeyGen F hk
  have : NeZero keys.1.length := ⟨hlen1.symm ▸ NeZero.ne m⟩
  choose sks0 hsk0 using hmem
  let g := F.generator d
  let sks : Fin keys.1.length → ZMod (F.order d) := fun i => sks0 ⟨i.val, hlen1 ▸ i.isLt⟩
  let ringElems : Fin keys.1.length → F.Carrier d := fun i => sks i • g
  have hringW : keys.1 = List.ofFn fun i : Fin keys.1.length => F.encode d (ringElems i) :=
    List.ext_getElem (by simp) fun k hk1 hk2 => by
      have hk' := (hsk0 ⟨k, hlen1 ▸ hk1⟩).1
      simpa [Option.some.injEq, sks, ringElems, g] using
        (List.getElem?_eq_getElem hk1).symm.trans hk'
  have hskD : ∀ π : Fin keys.1.length, ofBits (keys.2.getD π.val []) = (sks π).val := fun π => by
    have hk' := (hsk0 ⟨π.val, hlen1 ▸ π.isLt⟩).2
    simp [List.getD_eq_getElem?_getD, hk', PrimeOrderGroupFamily.encScalar, sks]
  funext q ⟨cache, _⟩
  rcases q with req | roWord
  · by_cases hact : cdsAnonActive keys.1.length req = true
    · simp only [RandomOracle.overwriteProgramHandler, hact, dite_true, cdsAnonSamplePre,
        PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
      rw [PMF.bind_comm]; conv_rhs => rw [PMF.bind_comm]
      refine congrArg (PMF.bind _) (funext fun h => ?_)
      have hact' := hact
      simp only [cdsAnonActive, Bool.and_eq_true, decide_eq_true_eq] at hact'
      let idxB : Fin keys.1.length := ⟨if b then (decoderRingAnonQuery.decode req).i1 else
        (decoderRingAnonQuery.decode req).i0, by cases b <;> simp [hact'.1.2, hact'.2]⟩
      let idx0 : Fin keys.1.length := ⟨(decoderRingAnonQuery.decode req).i0, hact'.1.2⟩
      have heqB := cdsOverwrite_eq_signDist F ringElems keys.1 keys.2 hringW idxB (sks idxB)
        (hskD idxB) (decoderRingAnonQuery.decode req).msg h cache
      have heq0 := cdsOverwrite_eq_signDist F ringElems keys.1 keys.2 hringW idx0 (sks idx0)
        (hskD idx0) (decoderRingAnonQuery.decode req).msg h cache
      have hsig := AOSRingSig.signDist_eq g (fun _ _ _ => (ofBits (List.ofFn h) : ZMod (F.order d)))
        ringElems (decoderRingAnonQuery.decode req).msg idxB idx0 rfl rfl
      simpa only [← PMF.bind_pure_comp, Function.comp_def, cdsAnonFinish, cdsAnonPoint,
        idxB, idx0, Bool.false_eq_true, ↓reduceIte] using
        (heqB.trans (congrArg (fun ν => PMF.map _ ν) hsig)).trans heq0.symm
    · simp [RandomOracle.overwriteProgramHandler, hact]
  · rfl

private lemma cdsRingSignIdeal_step_closeTo {n : ℕ} {d : F.Desc} {w m : ℕ}
    (ringW skWords : List (List Bool)) (hring : ∀ pk ∈ ringW, ∃ x : F.Carrier d, pk = F.encode d x)
    (hlen : ringW.length = m) (b : Bool) (q : Bool × List Bool)
    (cache : List (List Bool × BitString w)) :
    CloseTo (ringAnonStep F (cdsRingSign F) n d w ringW skWords b q cache)
      (ringAnonStep F (fun _ => cdsRingSignIdeal F) n d w ringW skWords b q cache)
      (((2 * m + 1 : ℕ) : ℝ≥0) * (1 / 2 ^ n : ℝ≥0)) := by
  cases hq : q.1 with
  | true =>
    simp only [ringAnonStep, hq, ↓reduceIte]
    exact (CloseTo.refl _).mono bot_le
  | false =>
    simp only [ringAnonStep, hq, Bool.false_eq_true, ↓reduceIte]
    by_cases hcond : ((encRingAnonQuery (decoderRingAnonQuery.decode q.2) == q.2) &&
        ((decoderRingAnonQuery.decode q.2).i0 < ringW.length) &&
        ((decoderRingAnonQuery.decode q.2).i1 < ringW.length)) = true
    · simp only [hcond, ↓reduceIte]
      rw [← hlen]
      cases b <;> exact closeTo_wordCacheRunWith_cdsRingSign F n d w ringW hring _ _ _ cache
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
      exact (CloseTo.refl _).mono bot_le

lemma isCostBounded_routeWord {Query α : Type} (emb : Query ↪ List Bool)
    {prog : FunctionOracleComp Bool α} {B : ℕ} (hb : ProbOracleComp.IsQueryBounded prog B) :
    (ROMSignature.routeWordProgram emb prog).IsCostBounded
        (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 1) (fun _ => 0))) B ∧
      (ROMSignature.routeWordProgram emb prog).IsCostBounded
        (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) (fun _ => 1))) B := by
  have hc : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (fun _ => 1)) prog B := hb
  clear hb
  constructor
  · induction hc with
    | pure a n => exact .pure _ _
    | liftBind q cont n hq ih =>
      rcases q with k | ⟨op, word⟩
      · exact ((OracleComp.IsCostBounded.query (Sum.inl k)).bind fun _ => ih _).mono (by simp)
      · cases op
        · exact ((OracleComp.IsCostBounded.query (Sum.inr (Sum.inl word))).bind fun _ =>
            ih _).mono (by simp [add_comm])
        · simp only [ROMSignature.routeWordProgram, ROMSignature.wordQuery]
          exact ((OracleComp.IsCostBounded.query (Sum.inr (Sum.inr word))).bind fun _ =>
            ih _).mono (by simp)
  · induction hc with
    | pure a n => exact .pure _ _
    | liftBind q cont n hq ih =>
      rcases q with k | ⟨op, word⟩
      · exact ((OracleComp.IsCostBounded.query (Sum.inl k)).bind fun _ => ih _).mono (by simp)
      · cases op
        · exact ((OracleComp.IsCostBounded.query (Sum.inr (Sum.inl word))).bind fun _ =>
            ih _).mono (by simp)
        · simp only [ROMSignature.routeWordProgram, ROMSignature.wordQuery]
          exact ((OracleComp.IsCostBounded.query (Sum.inr (Sum.inr word))).bind fun _ =>
            ih _).mono (by simp [add_comm])

private lemma cdsAnon_ideal_to_overwrite {n : ℕ} {d : F.Desc} {w m B : ℕ}
    (dist : (List (List Bool) × List (List Bool)) → FunctionOracleComp Bool Bool)
    (hb : ∀ keys, ProbOracleComp.IsQueryBounded (dist keys) B) :
    Game.advantage
      ((ringIdealKeyGen F d m).bind fun keys => (PMF.uniformOfFintype Bool).bind fun b =>
        (ProbOracleComp.runWith
          (ringAnonStep F (fun _ => cdsRingSignIdeal F) n d w keys.1 keys.2 b)
          (dist keys) []).bind fun (g, _) => PMF.pure (decide (g = b)))
      ((ringIdealKeyGen F d m).bind fun keys => (PMF.uniformOfFintype Bool).bind fun b =>
        (ProbOracleComp.runWith
          (RandomOracle.overwriteProgramHandler (PMF.uniformOfFintype (BitString w))
            (cdsAnonActive keys.1.length) (fun _ _ _ => PMF.pure ([], PUnit.unit))
            (cdsAnonSamplePre F d keys.1.length) (cdsAnonPoint F d keys.1 b)
            (cdsAnonFinish F d w keys.1 keys.2 b))
          (ROMSignature.routeWordProgram (ofFnEmb w) (dist keys)) ([], PUnit.unit)).bind
          fun (g, _) => PMF.pure (decide (g = b))) ≤
      ((B * B + B.choose 2 : ℕ) : ℝ≥0) * (1 / F.order d : ℝ≥0) := by
  refine Game.advantage_bind_le_of_support _ _ _ fun keys hk =>
    Game.advantage_bind_le_of_support _ _ _ fun b _ => ?_
  have hlazy : ((ProbOracleComp.runWith
      (ringAnonStep F (fun _ => cdsRingSignIdeal F) n d w keys.1 keys.2 b)
      (dist keys) []).bind fun (gw, _) => PMF.pure (decide (gw = b))) =
      ((ProbOracleComp.runWith (RandomOracle.lazyProgramHandler (PMF.uniformOfFintype (BitString w))
        (cdsAnonActive keys.1.length) (fun _ _ _ => PMF.pure ([], PUnit.unit))
        (cdsAnonSamplePre F d keys.1.length) (cdsAnonPoint F d keys.1 b)
        (cdsAnonFinish F d w keys.1 keys.2 b))
        (ROMSignature.routeWordProgram (ofFnEmb w) (dist keys)) ([], PUnit.unit)).bind
        fun (gw, _) => PMF.pure (decide (gw = b))) := by
    rw [← cdsAnonStep_eq_lazy, PMF.bind_map]; rfl
  rw [hlazy]
  obtain ⟨hqS, hqH⟩ := isCostBounded_routeWord (ofFnEmb w) (hb keys)
  have hadv :=
    RandomOracle.advantage_runWith_lazyProgramHandler_overwriteProgramHandler_choose_two_le
    (PMF.uniformOfFintype (BitString w)) (cdsAnonActive keys.1.length)
    (fun _ _ _ => PMF.pure ([], PUnit.unit)) (cdsAnonSamplePre F d keys.1.length)
    (cdsAnonPoint F d keys.1 b) (cdsAnonFinish F d w keys.1 keys.2 b)
    (δ := (1 / F.order d : ℝ≥0))
    (fun req hact y => by
      have h := pmf_map_inj_on_fst_le
        (PMF.uniformOfFintype ((Fin keys.1.length → ZMod (F.order d)) ×
          (Fin keys.1.length → ZMod (F.order d))))
        (fun r p => cdsAnonPoint F d keys.1 b req (r, p.1, p.2))
        (fun p r₁ r₂ heq => cdsAnonPoint_inj F d keys.1 b req hact p.1 p.2 r₁ r₂ heq) y
      have hprod : ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun r =>
          (PMF.uniformOfFintype ((Fin keys.1.length → ZMod (F.order d)) ×
            (Fin keys.1.length → ZMod (F.order d)))).map fun p =>
            cdsAnonPoint F d keys.1 b req (r, p.1, p.2)) =
          (cdsAnonSamplePre F d keys.1.length req).map (cdsAnonPoint F d keys.1 b req) := by
        rw [cdsAnonSamplePre]
        conv_rhs =>
          rw [← Probability.PMF.uniformOfFintype_prod, PMF.map_bind]
          simp only [PMF.map_comp, Function.comp_def]
      rw [hprod] at h
      simpa [ZMod.card, one_div] using h)
    hqS hqH [] PUnit.unit (fun (gw, _) => PMF.pure (decide (gw = b)))
  refine hadv.trans (NNReal.coe_le_coe.mp ?_)
  simp only [List.length_nil, mul_zero, zero_add, Nat.cast_add, Nat.cast_mul, NNReal.coe_mul,
    one_div]
  have hp : (0 : ℝ) ≤ ((F.order d : ℝ)⁻¹) := by positivity
  nlinarith

private lemma cdsAnon_real_to_ideal {n : ℕ} {d : F.Desc} {w m B : ℕ}
    (dist : (List (List Bool) × List (List Bool)) → FunctionOracleComp Bool Bool)
    (hb : ∀ keys, ProbOracleComp.IsQueryBounded (dist keys) B) :
    Game.advantage
      ((ringIdealKeyGen F d m).bind fun keys => (PMF.uniformOfFintype Bool).bind fun b =>
        (ProbOracleComp.runWith (ringAnonStep F (cdsRingSign F) n d w keys.1 keys.2 b)
          (dist keys) []).bind fun (g, _) => PMF.pure (decide (g = b)))
      ((ringIdealKeyGen F d m).bind fun keys => (PMF.uniformOfFintype Bool).bind fun b =>
        (ProbOracleComp.runWith
          (ringAnonStep F (fun _ => cdsRingSignIdeal F) n d w keys.1 keys.2 b)
          (dist keys) []).bind fun (g, _) => PMF.pure (decide (g = b))) ≤
      (B : ℝ≥0) * (((2 * m + 1 : ℕ) : ℝ≥0) * (1 / 2 ^ n : ℝ≥0)) := by
  refine Game.advantage_bind_le_of_support _ _ _ fun keys hk =>
    Game.advantage_bind_le_of_support _ _ _ fun b _ => ?_
  obtain ⟨hlen, _, hmem⟩ := mem_support_ringIdealKeyGen F hk
  have hring : ∀ pk ∈ keys.1, ∃ x : F.Carrier d, pk = F.encode d x := fun pk hpk => by
    obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp hpk
    obtain ⟨sk, hsk, _⟩ := hmem ⟨i, hlen ▸ hi⟩
    rw [← heq]; exact ⟨sk • F.generator d, by simpa [List.getElem?_eq_getElem hi] using hsk⟩
  have hstep := closeTo_runWith_of_probQueryBounded
    (ringAnonStep F (cdsRingSign F) n d w keys.1 keys.2 b)
    (ringAnonStep F (fun _ => cdsRingSignIdeal F) n d w keys.1 keys.2 b)
    (fun q s => cdsRingSignIdeal_step_closeTo F keys.1 keys.2 hring hlen b q s)
    (hb keys) []
  exact Game.advantage_bind_le_of_closeTo hstep _

private lemma cdsAnon_overwrite_eq_uniform {d : F.Desc} {w m : ℕ} [NeZero m]
    (dist : (List (List Bool) × List (List Bool)) → FunctionOracleComp Bool Bool) :
    ((ringIdealKeyGen F d m).bind fun keys => (PMF.uniformOfFintype Bool).bind fun b =>
      (ProbOracleComp.runWith
        (RandomOracle.overwriteProgramHandler (PMF.uniformOfFintype (BitString w))
          (cdsAnonActive keys.1.length) (fun _ _ _ => PMF.pure ([], PUnit.unit))
          (cdsAnonSamplePre F d keys.1.length) (cdsAnonPoint F d keys.1 b)
          (cdsAnonFinish F d w keys.1 keys.2 b))
        (ROMSignature.routeWordProgram (ofFnEmb w) (dist keys)) ([], PUnit.unit)).bind
        fun (g, _) => PMF.pure (decide (g = b))) =
      PMF.uniformOfFintype Bool := by
  have hbind : ((ringIdealKeyGen F d m).bind fun keys => (PMF.uniformOfFintype Bool).bind fun b =>
      (ProbOracleComp.runWith
        (RandomOracle.overwriteProgramHandler (PMF.uniformOfFintype (BitString w))
          (cdsAnonActive keys.1.length) (fun _ _ _ => PMF.pure ([], PUnit.unit))
          (cdsAnonSamplePre F d keys.1.length) (cdsAnonPoint F d keys.1 b)
          (cdsAnonFinish F d w keys.1 keys.2 b))
        (ROMSignature.routeWordProgram (ofFnEmb w) (dist keys)) ([], PUnit.unit)).bind
        fun (g, _) => PMF.pure (decide (g = b))) =
      (ringIdealKeyGen F d m).bind fun _ => PMF.uniformOfFintype Bool := by
    refine PMF.bind_congr_on_support _ _ _ fun keys hk => ?_
    let ν : PMF Bool := (ProbOracleComp.runWith
      (RandomOracle.overwriteProgramHandler (PMF.uniformOfFintype (BitString w))
        (cdsAnonActive keys.1.length) (fun _ _ _ => PMF.pure ([], PUnit.unit))
        (cdsAnonSamplePre F d keys.1.length) (cdsAnonPoint F d keys.1 false)
        (cdsAnonFinish F d w keys.1 keys.2 false))
      (ROMSignature.routeWordProgram (ofFnEmb w) (dist keys)) ([], PUnit.unit)).map Prod.fst
    have hinner : ((PMF.uniformOfFintype Bool).bind fun b =>
        (ProbOracleComp.runWith
          (RandomOracle.overwriteProgramHandler (PMF.uniformOfFintype (BitString w))
            (cdsAnonActive keys.1.length) (fun _ _ _ => PMF.pure ([], PUnit.unit))
            (cdsAnonSamplePre F d keys.1.length) (cdsAnonPoint F d keys.1 b)
            (cdsAnonFinish F d w keys.1 keys.2 b))
          (ROMSignature.routeWordProgram (ofFnEmb w) (dist keys)) ([], PUnit.unit)).bind
          fun (g, _) => PMF.pure (decide (g = b))) =
        (PMF.uniformOfFintype Bool).bind fun b => ν.map fun g => decide (g = b) := by
      refine congrArg (PMF.bind _) (funext fun b => ?_)
      rw [cdsOverwriteStep_eq_of_bool F keys hk b]
      simp [ν, ← PMF.bind_pure_comp, Function.comp_def, PMF.bind_bind]
    rw [hinner]
    exact pmf_bind_uniform_decide_eq_uniform ν
  rw [hbind, PMF.bind_const]

private lemma cdsAnonGame_bound_of_bounded {n : ℕ} {d : F.Desc} {w m B : ℕ} [NeZero m]
    (dist : (List (List Bool) × List (List Bool)) → FunctionOracleComp Bool Bool)
    (hb : ∀ keys, ProbOracleComp.IsQueryBounded (dist keys) B) :
    Game.advantage
      (do
        let keys ← ProbComp.eval (ringKeyGen F n d m)
        let b ← PMF.uniformOfFintype Bool
        let (guess, _) ← ProbOracleComp.runWith
          (ringAnonStep F (cdsRingSign F) n d w keys.1 keys.2 b) (dist keys) []
        return decide (guess = b))
      (PMF.uniformOfFintype Bool) ≤
      (m : ℝ≥0) * (1 / 2 ^ n : ℝ≥0) +
        (B : ℝ≥0) * (((2 * m + 1 : ℕ) : ℝ≥0) * (1 / 2 ^ n : ℝ≥0)) +
        ((B * B + B.choose 2 : ℕ) : ℝ≥0) * (1 / F.order d : ℝ≥0) := by
  let g0 : Game := (ProbComp.eval (ringKeyGen F n d m)).bind fun keys =>
    (PMF.uniformOfFintype Bool).bind fun b =>
      (ProbOracleComp.runWith (ringAnonStep F (cdsRingSign F) n d w keys.1 keys.2 b)
        (dist keys) []).bind fun (g, _) => PMF.pure (decide (g = b))
  let g1 : Game := (ringIdealKeyGen F d m).bind fun keys =>
    (PMF.uniformOfFintype Bool).bind fun b =>
      (ProbOracleComp.runWith (ringAnonStep F (cdsRingSign F) n d w keys.1 keys.2 b)
        (dist keys) []).bind fun (g, _) => PMF.pure (decide (g = b))
  let g2 : Game := (ringIdealKeyGen F d m).bind fun keys =>
    (PMF.uniformOfFintype Bool).bind fun b =>
      (ProbOracleComp.runWith
        (ringAnonStep F (fun _ => cdsRingSignIdeal F) n d w keys.1 keys.2 b)
        (dist keys) []).bind fun (g, _) => PMF.pure (decide (g = b))
  let g3 : Game := (ringIdealKeyGen F d m).bind fun keys =>
    (PMF.uniformOfFintype Bool).bind fun b =>
      (ProbOracleComp.runWith
        (RandomOracle.overwriteProgramHandler (PMF.uniformOfFintype (BitString w))
          (cdsAnonActive keys.1.length) (fun _ _ _ => PMF.pure ([], PUnit.unit))
          (cdsAnonSamplePre F d keys.1.length) (cdsAnonPoint F d keys.1 b)
          (cdsAnonFinish F d w keys.1 keys.2 b))
        (ROMSignature.routeWordProgram (ofFnEmb w) (dist keys)) ([], PUnit.unit)).bind
        fun (g, _) => PMF.pure (decide (g = b))
  have h1 : Game.advantage g0 g1 ≤ (m : ℝ≥0) * (1 / 2 ^ n : ℝ≥0) :=
    Game.closeTo_iff_advantage_le.mp
      (Game.closeTo_iff_advantage_le.mpr
        (Game.advantage_bind_le_of_closeTo (closeTo_ringKeyGen F n d m) _)).symm
  have h2 := cdsAnon_real_to_ideal F (n := n) (d := d) (w := w) (m := m) dist hb
  have h3 := cdsAnon_ideal_to_overwrite F (n := n) (d := d) (w := w) (m := m) dist hb
  have hg3 : g3 = PMF.uniformOfFintype Bool := cdsAnon_overwrite_eq_uniform F dist
  rw [← hg3]
  have hc1 := Game.closeTo_iff_advantage_le.mpr h1
  have hc2 := Game.closeTo_iff_advantage_le.mpr h2
  have hc3 := Game.closeTo_iff_advantage_le.mpr h3
  have htri : Game.advantage g0 g3 ≤
      (m : ℝ≥0) * (1 / 2 ^ n : ℝ≥0) +
        (B : ℝ≥0) * (((2 * m + 1 : ℕ) : ℝ≥0) * (1 / 2 ^ n : ℝ≥0)) +
        ((B * B + B.choose 2 : ℕ) : ℝ≥0) * (1 / F.order d : ℝ≥0) := by
    simpa only [add_assoc] using Game.closeTo_iff_advantage_le.mp ((hc1.trans hc2).trans hc3)
  simpa only [hg3, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure] using htri

private lemma cdsRingAnon_replay {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ)
    {dist : ℕ → List Bool → FunctionOracleComp Bool Bool}
    (hreplay : ∀ n pk, pk.length ≤ keyC * (n + 1) ^ keyD →
      ∀ (Store : Type) (oracle : Bool × List Bool → StateT Store PMF (List Bool)) s,
        ProbOracleComp.runWith oracle (encBool <$> dist n pk) s =
          (BitString.uniformList (savedCoinBudget c e keyC keyD n)).bind
            fun coins => ProbOracleComp.runWith oracle
              (machine.runCoins (fun op word => ProbOracleComp.query (op, word))
                (coins.take (c * ((encProd encUnary encBits (n, pk)).length + 1) ^ e))
                (encProd encUnary encBits (n, pk))) s)
    (signAlg : ℕ → F.Desc → ℕ → List (List Bool) → ℕ → List Bool → List Bool →
      FunctionOracleComp Unit (List Bool))
    (n : ℕ) (d : F.Desc) (w m : ℕ)
    (hlen : ∀ keys ∈ (ProbComp.eval (ringKeyGen F n d m)).support,
      (encProd F.encDesc (encProd (encList encBits) (encList encBits))
        (d, keys.1, keys.2)).length ≤ keyC * (n + 1) ^ keyD) :
    (do
      let keys ← ProbComp.eval (ringKeyGen F n d m)
      let b ← PMF.uniformOfFintype Bool
      let (g, _) ← ProbOracleComp.runWith (ringAnonStep F signAlg n d w keys.1 keys.2 b)
        (dist n (encProd F.encDesc (encProd (encList encBits) (encList encBits))
          (d, keys.1, keys.2))) []
      return decide (g = b)) =
    (BitString.uniformList (savedCoinBudget c e keyC keyD n)).bind fun coins => do
      let keys ← ProbComp.eval (ringKeyGen F n d m)
      let b ← PMF.uniformOfFintype Bool
      let (g, _) ← ProbOracleComp.runWith (ringAnonStep F signAlg n d w keys.1 keys.2 b)
        (let pk := encProd F.encDesc (encProd (encList encBits) (encList encBits))
          (d, keys.1, keys.2)
         if pk.length ≤ keyC * (n + 1) ^ keyD then
           Decoder.bool.decode <$> machine.runCoins (fun op word => ProbOracleComp.query (op, word))
             (coins.take (c * ((encProd encUnary encBits (n, pk)).length + 1) ^ e))
             (encProd encUnary encBits (n, pk))
         else pure false) []
      return decide (g = b) := by
  have h1 : (do
      let keys ← ProbComp.eval (ringKeyGen F n d m)
      let b ← PMF.uniformOfFintype Bool
      let (g, _) ← ProbOracleComp.runWith (ringAnonStep F signAlg n d w keys.1 keys.2 b)
        (dist n (encProd F.encDesc (encProd (encList encBits) (encList encBits))
          (d, keys.1, keys.2))) []
      return decide (g = b)) =
      (ProbComp.eval (ringKeyGen F n d m)).bind fun keys =>
        (BitString.uniformList (savedCoinBudget c e keyC keyD n)).bind fun coins =>
          (PMF.uniformOfFintype Bool).bind fun b =>
            (ProbOracleComp.runWith (ringAnonStep F signAlg n d w keys.1 keys.2 b)
              (let pk := encProd F.encDesc (encProd (encList encBits) (encList encBits))
                (d, keys.1, keys.2)
               if pk.length ≤ keyC * (n + 1) ^ keyD then
                 Decoder.bool.decode <$> machine.runCoins
                   (fun op word => ProbOracleComp.query (op, word))
                   (coins.take (c * ((encProd encUnary encBits (n, pk)).length + 1) ^ e))
                   (encProd encUnary encBits (n, pk))
               else pure false) []).bind fun (g, _) => PMF.pure (decide (g = b)) := by
    refine PMF.bind_congr_on_support _ _ _ fun keys hk => ?_
    have hpk := hlen keys hk
    simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
    rw [PMF.bind_comm]
    refine congrArg (PMF.bind _) (funext fun b => ?_)
    have hdec : (ProbOracleComp.runWith (ringAnonStep F signAlg n d w keys.1 keys.2 b)
        (dist n (encProd F.encDesc (encProd (encList encBits) (encList encBits))
          (d, keys.1, keys.2))) []) =
        (ProbOracleComp.runWith (ringAnonStep F signAlg n d w keys.1 keys.2 b)
          (encBool <$> dist n (encProd F.encDesc (encProd (encList encBits) (encList encBits))
            (d, keys.1, keys.2))) []).map (Prod.map Decoder.bool.decode id) := by
      rw [ProbOracleComp.runWith_map, PMF.map_comp]
      have hid : Prod.map Decoder.bool.decode (id : List (List Bool × BitString w) → _) ∘
          Prod.map encBool id = id := by
        have hb0 : Decoder.bool.decode (encBool false) = false := by decide
        have hb1 : Decoder.bool.decode (encBool true) = true := by decide
        ext ⟨b', c'⟩
        · cases b'
          · exact hb0
          · exact hb1
        · rfl
      rw [hid, PMF.map_id]
    rw [hdec, hreplay n _ hpk, PMF.map_bind, PMF.bind_bind]
    refine congrArg (PMF.bind _) (funext fun coins => ?_)
    rw [← ProbOracleComp.runWith_map]
    rw [ite_eq_left_iff.mpr (fun hn => absurd hpk hn)]
  rw [h1]
  simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
  exact PMF.bind_comm _ _ _

lemma isQueryBounded_runCoins {k : ℕ} {Control Operation : Type} [DecidableEq Operation]
    (machine : _root_.Turing.MultiTapePTM k Bool Control Operation)
    (coins input : List Bool) :
    ProbOracleComp.IsQueryBounded
      (machine.runCoins
        (fun op word => ProbOracleComp.query (spec := fun _ : Operation × List Bool => List Bool)
          (op, word))
        coins input)
      coins.length := by
  have hstep : ∀ (bit : Bool)
      (cfg : _root_.Turing.MultiTapeMachine.Config k Bool Control Operation input),
      ProbOracleComp.IsQueryBounded
        (machine.runConfigFrom (pure bit)
          (fun op word => ProbOracleComp.query (spec := fun _ : Operation × List Bool => List Bool)
            (op, word))
          1 cfg) 1 := by
    intro bit cfg
    cases hs : cfg.tapes.state with
    | none =>
      simp only [_root_.Turing.MultiTapePTM.runConfigFrom,
        _root_.Turing.MultiTapeMachine.runConfigFrom, hs]
      exact (OracleComp.IsCostBounded.pure _ _).mono (Nat.zero_le 1)
    | some st =>
      simp only [_root_.Turing.MultiTapePTM.runConfigFrom,
        _root_.Turing.MultiTapeMachine.runConfigFrom, hs, map_pure, pure_bind]
      cases ht : machine.tr st cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols
          cfg.answerSymbols bit with
      | step _ _ _ => exact (OracleComp.IsCostBounded.pure _ _).mono (Nat.zero_le 1)
      | query op next =>
        exact ((OracleComp.IsCostBounded.query
          (Sum.inr (op, (cfg.channels op).queryBuffer))).bind fun _ =>
            OracleComp.IsCostBounded.pure _ 0).mono (by simp)
  have hfold : ∀ (cs : List Bool)
      (cfg : _root_.Turing.MultiTapeMachine.Config k Bool Control Operation input),
      ProbOracleComp.IsQueryBounded
        (machine.runConfigFromCoins
          (fun op word => ProbOracleComp.query (spec := fun _ : Operation × List Bool => List Bool)
            (op, word))
          cs cfg) cs.length := by
    intro cs cfg
    induction cs generalizing cfg with
    | nil => exact OracleComp.IsCostBounded.pure _ _
    | cons bit cs ih =>
      rw [_root_.Turing.MultiTapePTM.runConfigFromCoins_cons, List.length_cons, add_comm]
      exact (hstep bit cfg).bind fun cfg' => ih cfg'
  exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (hfold coins (machine.initialConfig input))

private lemma ringAnon_replay_bound {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ)
    (signAlg : ℕ → F.Desc → ℕ → List (List Bool) → ℕ → List Bool → List Bool →
      FunctionOracleComp Unit (List Bool))
    {dist : ℕ → List Bool → FunctionOracleComp Bool Bool}
    (hclk : ∀ n pk, pk.length ≤ keyC * (n + 1) ^ keyD →
      c * ((encProd encUnary encBits (n, pk)).length + 1) ^ e ≤
        savedCoinBudget c e keyC keyD n)
    (hreplay : ∀ n pk, pk.length ≤ keyC * (n + 1) ^ keyD →
      ∀ (Store : Type) (oracle : Bool × List Bool → StateT Store PMF (List Bool)) s,
        ProbOracleComp.runWith oracle (encBool <$> dist n pk) s =
          (BitString.uniformList (savedCoinBudget c e keyC keyD n)).bind
            fun coins => ProbOracleComp.runWith oracle
              (machine.runCoins (fun op word => ProbOracleComp.query (op, word))
                (coins.take (c * ((encProd encUnary encBits (n, pk)).length + 1) ^ e))
                (encProd encUnary encBits (n, pk))) s)
    (n : ℕ) (d : F.Desc) (w m : ℕ)
    (hlen : ∀ keys ∈ (ProbComp.eval (ringKeyGen F n d m)).support,
      (encProd F.encDesc (encProd (encList encBits) (encList encBits))
        (d, keys.1, keys.2)).length ≤ keyC * (n + 1) ^ keyD)
    (bound : ℝ≥0)
    (hstep : ∀ rdist : (List (List Bool) × List (List Bool)) → FunctionOracleComp Bool Bool,
      (∀ keys, ProbOracleComp.IsQueryBounded (rdist keys) (savedCoinBudget c e keyC keyD n)) →
      Game.advantage (do
        let keys ← ProbComp.eval (ringKeyGen F n d m)
        let b ← PMF.uniformOfFintype Bool
        let (guess, _) ← ProbOracleComp.runWith
          (ringAnonStep F signAlg n d w keys.1 keys.2 b) (rdist keys) []
        return decide (guess = b)) (PMF.uniformOfFintype Bool) ≤ bound) :
    Game.advantage (do
      let keys ← ProbComp.eval (ringKeyGen F n d m)
      let b ← PMF.uniformOfFintype Bool
      let (g, _) ← ProbOracleComp.runWith
        (ringAnonStep F signAlg n d w keys.1 keys.2 b)
        (dist n (encProd F.encDesc (encProd (encList encBits) (encList encBits))
          (d, keys.1, keys.2))) []
      return decide (g = b)) (PMF.uniformOfFintype Bool) ≤ bound := by
  let replayDist (coins : List Bool) (keys : List (List Bool) × List (List Bool)) :
      FunctionOracleComp Bool Bool :=
    let pk := encProd F.encDesc (encProd (encList encBits) (encList encBits)) (d, keys.1, keys.2)
    if pk.length ≤ keyC * (n + 1) ^ keyD then
      Decoder.bool.decode <$> machine.runCoins (fun op word => ProbOracleComp.query (op, word))
        (coins.take (c * ((encProd encUnary encBits (n, pk)).length + 1) ^ e))
        (encProd encUnary encBits (n, pk))
    else pure false
  have hb : ∀ coins keys,
      ProbOracleComp.IsQueryBounded (replayDist coins keys) (savedCoinBudget c e keyC keyD n) :=
    fun coins keys => by
      dsimp only [replayDist]
      split_ifs with hlen'
      · refine (OracleComp.isCostBounded_map_iff _ _ _).mpr
          ((isQueryBounded_runCoins machine _ _).mono ?_)
        simpa only [List.length_take] using (Nat.min_le_left _ _).trans (hclk n _ hlen')
      · exact (OracleComp.IsCostBounded.pure _ _).mono (Nat.zero_le _)
  rw [cdsRingAnon_replay F machine c e keyC keyD hreplay signAlg n d w m hlen]
  simpa only [PMF.bind_const] using Game.advantage_bind_le_of_support
    (BitString.uniformList (savedCoinBudget c e keyC keyD n))
    (fun coins => do
      let keys ← ProbComp.eval (ringKeyGen F n d m)
      let b ← PMF.uniformOfFintype Bool
      let (g, _) ← ProbOracleComp.runWith
        (ringAnonStep F signAlg n d w keys.1 keys.2 b) (replayDist coins keys) []
      return decide (g = b))
    (fun _ => PMF.uniformOfFintype Bool) fun coins _ => hstep (replayDist coins) (hb coins)

private lemma cdsAnon_replay_bound {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ)
    {dist : ℕ → List Bool → FunctionOracleComp Bool Bool}
    (hclk : ∀ n pk, pk.length ≤ keyC * (n + 1) ^ keyD →
      c * ((encProd encUnary encBits (n, pk)).length + 1) ^ e ≤
        savedCoinBudget c e keyC keyD n)
    (hreplay : ∀ n pk, pk.length ≤ keyC * (n + 1) ^ keyD →
      ∀ (Store : Type) (oracle : Bool × List Bool → StateT Store PMF (List Bool)) s,
        ProbOracleComp.runWith oracle (encBool <$> dist n pk) s =
          (BitString.uniformList (savedCoinBudget c e keyC keyD n)).bind
            fun coins => ProbOracleComp.runWith oracle
              (machine.runCoins (fun op word => ProbOracleComp.query (op, word))
                (coins.take (c * ((encProd encUnary encBits (n, pk)).length + 1) ^ e))
                (encProd encUnary encBits (n, pk))) s)
    (n : ℕ) (d : F.Desc) (w m : ℕ) [NeZero m] (hwq : 2 ^ w ≤ F.order d)
    (hlen : ∀ keys ∈ (ProbComp.eval (ringKeyGen F n d m)).support,
      (encProd F.encDesc (encProd (encList encBits) (encList encBits))
        (d, keys.1, keys.2)).length ≤ keyC * (n + 1) ^ keyD) :
    let budget := savedCoinBudget c e keyC keyD
    Game.advantage (do
      let keys ← ProbComp.eval (ringKeyGen F n d m)
      let b ← PMF.uniformOfFintype Bool
      let (g, _) ← ProbOracleComp.runWith
        (ringAnonStep F (cdsRingSign F) n d w keys.1 keys.2 b)
        (dist n (encProd F.encDesc (encProd (encList encBits) (encList encBits))
          (d, keys.1, keys.2))) []
      return decide (g = b)) (PMF.uniformOfFintype Bool) ≤
      ((m : ℝ≥0) * (1 / 2 ^ n : ℝ≥0) +
        (budget n : ℝ≥0) * (((2 * m + 1 : ℕ) : ℝ≥0) * (1 / 2 ^ n : ℝ≥0)) +
        ((budget n * budget n + (budget n).choose 2 : ℕ) : ℝ≥0) * (1 / 2 ^ w : ℝ≥0)) :=
  ringAnon_replay_bound F machine c e keyC keyD (cdsRingSign F) hclk hreplay n d w m hlen _
    fun rdist hrb => (cdsAnonGame_bound_of_bounded F rdist hrb).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (one_div_le_one_div_of_le (by positivity : (0 : ℝ≥0) < 2 ^ w) (by exact_mod_cast hwq))
        bot_le))

/-- **Unconditional adaptive fixed-ring word-ROM signer anonymity of CDS ring signatures**: even
when given all secret keys `(d, ringW, skWords)` of the honestly sampled ring and adaptive
challenge signing oracle `(i0, i1, msg)`, no uniform oracle-PPT distinguisher can gain
non-negligible advantage over `1/2`, bridging `AOSRingSig.signDist_eq` through the adaptive lazy
random oracle. -/
theorem cdsRingAnonymous {setup : ℕ → ProbComp F.Desc}
    (hsetup : ∃ c₀ e₀, ∀ n d, d ∈ (ProbComp.eval (setup n)).support →
      (F.encDesc d).length ≤ c₀ * (n + 1) ^ e₀)
    {w ringSize : ℕ → ℕ}
    (hwq : ∀ n d, d ∈ (ProbComp.eval (setup n)).support → 2 ^ w n ≤ F.order d)
    (hchallenge : Negligible fun n => (1 / 2 ^ w n : ℝ≥0))
    (hringPos : ∀ n, 0 < ringSize n) (hringPoly : PolynomiallyBounded ringSize) :
    RingAnonymous F (cdsRingSign F) setup w ringSize := by
  intro dist hdist
  obtain ⟨keyC, keyD, hkeyLen⟩ := exists_poly_length_ringKeyGen F hsetup hringPoly
  obtain ⟨k, Control, hfinite, machine, c, e, -, hclk, hreplay⟩ :=
    hdist.exists_savedCoins_of_length_le keyC keyD
  let budget := savedCoinBudget c e keyC keyD
  have hbound : ∀ n, (Game.advantage (ringAnonGame F (cdsRingSign F) setup w ringSize dist n)
      (PMF.uniformOfFintype Bool) : ℝ) ≤
      (ringSize n : ℝ) * (1 / 2 ^ n : ℝ) +
        (budget n : ℝ) * (((2 * ringSize n + 1 : ℕ) : ℝ) * (1 / 2 ^ n : ℝ)) +
        ((budget n * budget n + (budget n).choose 2 : ℕ) : ℝ) * (1 / 2 ^ w n : ℝ) := by
    intro n
    have : NeZero (ringSize n) := ⟨Nat.ne_of_gt (hringPos n)⟩
    have havg := Game.advantage_bind_le_of_support (ProbComp.eval (setup n)) _ _ fun d hd =>
      cdsAnon_replay_bound F machine c e keyC keyD hclk hreplay n d (w n) (ringSize n)
        (hwq n d hd) (fun keys hk => (hkeyLen n d keys hd hk).2)
    have havg' : Game.advantage (ringAnonGame F (cdsRingSign F) setup w ringSize dist n)
        (PMF.uniformOfFintype Bool) ≤
        ((ringSize n : ℝ≥0) * (1 / 2 ^ n : ℝ≥0) +
          (budget n : ℝ≥0) * (((2 * ringSize n + 1 : ℕ) : ℝ≥0) * (1 / 2 ^ n : ℝ≥0)) +
          ((budget n * budget n + (budget n).choose 2 : ℕ) : ℝ≥0) * (1 / 2 ^ w n : ℝ≥0)) := by
      simpa only [ringAnonGame, PMF.bind_const, PMF.monad_bind_eq_bind,
        PMF.monad_pure_eq_pure] using havg
    exact (NNReal.coe_le_coe.mpr havg').trans_eq (by push_cast; rfl)
  negligible using hbound

end CDSSimulator

section AOSSimulator

variable (F : PrimeOrderGroupFamily)

/-- Finite-domain RO table state tracking queried points and their assigned bitstrings. -/
abbrev AOSTblState (w : ℕ) :=
  { s : (List Bool → Option (BitString w)) × Finset (List Bool) //
    ∀ k, (s.1 k).isSome → k ∈ s.2 }

/-- Inserts `(k, v)` into an `AOSTblState` while maintaining its domain membership invariant. -/
def aosTblInsert {w : ℕ} (st : AOSTblState w) (k : List Bool) (v : BitString w) :
    AOSTblState w :=
  ⟨(fun x => if x == k then some v else st.val.1 x, insert k st.val.2), fun x hx => by
    by_cases hxk : x == k
    · rw [beq_iff_eq.mp hxk]; exact Finset.mem_insert_self _ _
    · rw [Finset.mem_insert]; right; exact st.property x (by simpa [hxk] using hx)⟩

private lemma aosTblInsert_comm {w : ℕ} (st : AOSTblState w) {k₁ k₂ : List Bool}
    (hne : k₁ ≠ k₂) (v₁ v₂ : BitString w) :
    aosTblInsert (aosTblInsert st k₁ v₁) k₂ v₂ =
      aosTblInsert (aosTblInsert st k₂ v₂) k₁ v₁ := by
  refine Subtype.ext (Prod.ext (funext fun x => ?_) (Finset.insert_comm _ _ _))
  dsimp only [aosTblInsert]
  by_cases h1 : x = k₁
  · subst h1; simp [beq_false_of_ne hne]
  · by_cases h2 : x = k₂
    · subst h2; simp [beq_false_of_ne h1]
    · simp [beq_false_of_ne h1, beq_false_of_ne h2]

lemma aosTblInsert_card_le {w : ℕ} (st : AOSTblState w) (k : List Bool) (v : BitString w) :
    (aosTblInsert st k v).val.2.card ≤ st.val.2.card + 1 :=
  Finset.card_insert_le _ _

/-- Converts an association-list RO cache into an `AOSTblState`. -/
def toAOSTbl (w : ℕ) (cache : List (List Bool × BitString w)) : AOSTblState w :=
  ⟨(fun k => List.lookup k cache, (cache.map Prod.fst).toFinset), fun k hk => by
    obtain ⟨p, hp, heq⟩ := List.lookup_isSome_iff.mp hk
    rw [List.mem_toFinset]
    exact List.mem_map.mpr ⟨p, hp, (eq_of_beq heq).symm⟩⟩

lemma toAOSTbl_cons {w : ℕ} (k : List Bool) (v : BitString w)
    (cache : List (List Bool × BitString w)) :
    toAOSTbl w ((k, v) :: cache) = aosTblInsert (toAOSTbl w cache) k v := by
  refine Subtype.ext (Prod.ext (funext fun x => ?_) (by simp [toAOSTbl, aosTblInsert]))
  dsimp only [toAOSTbl, aosTblInsert, List.lookup]
  by_cases hkx : x = k
  · subst hkx; simp
  · simp [beq_false_of_ne hkx]

private lemma aosTblInsert_foldl_perm {w : ℕ} {α : Type}
    (f : α → List Bool × BitString w) {l₁ l₂ : List α} (hp : l₁.Perm l₂)
    (hnodup : (l₁.map (fun x => (f x).1)).Nodup) (st : AOSTblState w) :
    l₁.foldl (fun s x => aosTblInsert s (f x).1 (f x).2) st =
      l₂.foldl (fun s x => aosTblInsert s (f x).1 (f x).2) st := by
  induction hp generalizing st with
  | nil => rfl
  | cons x _ ih =>
    exact ih (List.nodup_cons.mp hnodup).2 (aosTblInsert st (f x).1 (f x).2)
  | swap x y l =>
    have hxy : (f y).1 ≠ (f x).1 := fun heq => by
      have hd := (List.nodup_cons.mp hnodup).1
      exact hd (by simp [heq])
    simp [List.foldl_cons, aosTblInsert_comm _ hxy]
  | @trans l₁ l₂ l₃ h₁₂ h₂₃ ih₁ ih₂ =>
    have hn₂ : (l₂.map (fun x => (f x).1)).Nodup := (h₁₂.map _).nodup_iff.mp hnodup
    exact (ih₁ hnodup st).trans (ih₂ hn₂ st)

/-- Flagged lazy RO query on `AOSTblState w × Bool`, setting the collision flag on a hit. -/
noncomputable def aosQueryFlag (w : ℕ) (pt : List Bool)
    (st : AOSTblState w × Bool) : PMF (BitString w × AOSTblState w × Bool) :=
  match st.1.val.1 pt with
  | some ans => PMF.pure (ans, st.1, true)
  | none => (PMF.uniformOfFintype (BitString w)).map fun ans =>
      (ans, aosTblInsert st.1 pt ans, st.2)

/-- Iterates flagged lazy RO queries along a list of point-computing step functions. -/
noncomputable def aosWalkPtsFlag (w : ℕ) :
    List (List Bool → List Bool) → List Bool → AOSTblState w × Bool →
      PMF (List Bool × AOSTblState w × Bool)
  | [], c, st => PMF.pure (c, st)
  | f :: fs, c, st =>
    (aosQueryFlag w (f c) st).bind fun (ans, st') =>
      aosWalkPtsFlag w fs (List.ofFn ans) st'

private def aosWalkPtsDet {w : ℕ} :
    List (List Bool → List Bool) → List (BitString w) → List Bool → AOSTblState w × Bool →
      List Bool × AOSTblState w × Bool
  | [], _, c, st => (c, st)
  | _, [], c, st => (c, st)
  | f :: fs, h :: hs, c, st =>
    let pt := f c
    let bad' := st.2 || (st.1.val.1 pt).isSome
    let st' := if (st.1.val.1 pt).isSome then st.1 else aosTblInsert st.1 pt h
    aosWalkPtsDet fs hs (List.ofFn h) (st', bad')

private lemma aosQueryFlag_absorb {w : ℕ} (pt : List Bool) (st : AOSTblState w)
    {x : BitString w × AOSTblState w × Bool} (hx : x ∈ (aosQueryFlag w pt (st, true)).support) :
    x.2.2 = true := by
  dsimp only [aosQueryFlag] at hx
  cases h : st.val.1 pt with
  | none =>
    simp only [h, PMF.mem_support_map_iff] at hx
    rcases hx with ⟨_, _, rfl⟩; rfl
  | some _ =>
    simp only [h, PMF.mem_support_pure_iff] at hx
    rcases hx with rfl; rfl

private lemma aosWalkPtsFlag_bad_absorb {w : ℕ} (fs : List (List Bool → List Bool))
    (c : List Bool) (st : AOSTblState w) {x : List Bool × AOSTblState w × Bool}
    (hx : x ∈ (aosWalkPtsFlag w fs c (st, true)).support) : x.2.2 = true := by
  induction fs generalizing c st with
  | nil =>
    simp only [aosWalkPtsFlag, PMF.mem_support_pure_iff] at hx
    rcases hx with rfl; rfl
  | cons f fs ih =>
    simp only [aosWalkPtsFlag, PMF.mem_support_bind_iff] at hx
    rcases hx with ⟨⟨ans, st', b'⟩, hq, htail⟩
    have hb : b' = true := aosQueryFlag_absorb (f c) st hq
    subst hb
    exact ih _ st' htail

private lemma aosWalkPtsDet_bad_absorb {w : ℕ} (fs : List (List Bool → List Bool))
    (hs : List (BitString w)) (c : List Bool) (st : AOSTblState w) :
    (aosWalkPtsDet fs hs c (st, true)).2.2 = true := by
  induction fs generalizing hs c st with
  | nil => rfl
  | cons f fs ih =>
    cases hs with
    | nil => rfl
    | cons h hs => exact ih hs (List.ofFn h) _

lemma uniformOfFintype_map_equiv {α β : Type*} [Fintype α] [Fintype β]
    [Nonempty α] [Nonempty β] (e : α ≃ β) :
    (PMF.uniformOfFintype α).map e = PMF.uniformOfFintype β := by
  ext b
  rw [PMF.map_apply, PMF.uniformOfFintype_apply, tsum_eq_single (e.symm b)
    (fun a ha => by
      split_ifs with h
      · exact absurd (e.eq_symm_apply.mpr h.symm) ha
      · rfl)]
  simp [PMF.uniformOfFintype_apply, Fintype.card_congr e]

private lemma uniformOfFintype_fin_succ {α : Type*} [Fintype α] [Nonempty α] (k : ℕ) :
    PMF.uniformOfFintype (Fin (k + 1) → α) =
      (PMF.uniformOfFintype α).bind fun a =>
        (PMF.uniformOfFintype (Fin k → α)).map fun f => Fin.cons a f := by
  ext f
  rw [PMF.bind_apply, PMF.uniformOfFintype_apply, Fintype.card_fun, Fintype.card_fin]
  have hsingle : (∑' a : α, PMF.uniformOfFintype α a *
      (PMF.uniformOfFintype (Fin k → α)).map (Fin.cons a) f) =
      PMF.uniformOfFintype α (f 0) *
        (PMF.uniformOfFintype (Fin k → α)).map (Fin.cons (f 0)) f := by
    refine tsum_eq_single (f 0) fun a ha => ?_
    have h0 : (PMF.uniformOfFintype (Fin k → α)).map (Fin.cons a) f = 0 := by
      rw [PMF.apply_eq_zero_iff, PMF.mem_support_map_iff]; rintro ⟨g, -, hg⟩
      exact ha (by simpa using congrFun hg 0)
    simp [h0]
  rw [hsingle, PMF.map_apply, tsum_eq_single (Fin.tail f) (fun g hg => by
    have hne : f ≠ Fin.cons (f 0) g := fun h => hg (by
      ext i; exact (by simpa using congrFun h i.succ : f i.succ = g i).symm)
    simp [hne])]
  simp only [PMF.uniformOfFintype_apply, Fintype.card_fun, Fintype.card_fin, Fin.cons_self_tail,
    ite_true, pow_succ']
  rw [Nat.cast_mul, ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
    (Or.inl (ENNReal.natCast_ne_top _))]

private lemma aosWalkPtsFlag_eq_det_good {w : ℕ} (fs : List (List Bool → List Bool))
    (c : List Bool) (st : AOSTblState w × Bool) (cOut : List Bool) (stOut : AOSTblState w) :
    aosWalkPtsFlag w fs c st (cOut, stOut, false) =
      ((PMF.uniformOfFintype (Fin fs.length → BitString w)).map fun hs =>
        aosWalkPtsDet fs (List.ofFn hs) c st) (cOut, stOut, false) := by
  induction fs generalizing c st with
  | nil => simp [aosWalkPtsFlag, aosWalkPtsDet, PMF.pure_apply]
  | cons f fs ih =>
    rcases st with ⟨st0, b0⟩
    cases b0
    · by_cases hlk : (st0.val.1 (f c)).isSome
      · obtain ⟨ans, hans⟩ := Option.isSome_iff_exists.mp hlk
        have hL : aosWalkPtsFlag w (f :: fs) c (st0, false) (cOut, stOut, false) = 0 := by
          rw [PMF.apply_eq_zero_iff]; intro hmem
          simp only [aosWalkPtsFlag, aosQueryFlag, hans, PMF.pure_bind] at hmem
          exact Bool.false_ne_true (aosWalkPtsFlag_bad_absorb fs _ st0 hmem)
        have hR : ((PMF.uniformOfFintype (Fin (f :: fs).length → BitString w)).map fun hs =>
            aosWalkPtsDet (f :: fs) (List.ofFn hs) c (st0, false)) (cOut, stOut, false) = 0 := by
          rw [PMF.apply_eq_zero_iff, PMF.mem_support_map_iff]; rintro ⟨hs, -, hhs⟩
          simp only [List.ofFn_succ, aosWalkPtsDet, hlk, Bool.false_or, ite_true] at hhs
          have hbad := aosWalkPtsDet_bad_absorb fs (List.ofFn fun i => hs i.succ)
            (List.ofFn (hs 0)) st0
          rw [hhs] at hbad; exact Bool.false_ne_true hbad
        exact hL.trans hR.symm
      · have hnone : st0.val.1 (f c) = none := by cases h : st0.val.1 (f c) <;> simp_all
        simp only [List.length_cons, uniformOfFintype_fin_succ, PMF.map_bind, PMF.map_comp,
          Function.comp_def, aosWalkPtsFlag, aosQueryFlag, hnone, PMF.bind_map]
        rw [PMF.bind_apply]; conv_rhs => rw [PMF.bind_apply]
        refine tsum_congr fun h => congrArg (_ * ·) ?_
        rw [ih (List.ofFn h) (aosTblInsert st0 (f c) h, false), PMF.map_apply]
        conv_rhs => rw [PMF.map_apply]
        apply tsum_congr; intro g
        have hsucc : List.ofFn (Fin.cons h g) = h :: List.ofFn g := by simp
        rw [hsucc]
        rw [show aosWalkPtsDet (f :: fs) (h :: List.ofFn g) c (st0, false) =
            aosWalkPtsDet fs (List.ofFn g) (List.ofFn h) (aosTblInsert st0 (f c) h, false) by
          dsimp only [aosWalkPtsDet]; rw [hnone]; simp]
    · have hL : aosWalkPtsFlag w (f :: fs) c (st0, true) (cOut, stOut, false) = 0 := by
        rw [PMF.apply_eq_zero_iff]; intro hmem
        exact Bool.false_ne_true (aosWalkPtsFlag_bad_absorb (f :: fs) c st0 hmem)
      have hR : ((PMF.uniformOfFintype (Fin (f :: fs).length → BitString w)).map fun hs =>
          aosWalkPtsDet (f :: fs) (List.ofFn hs) c (st0, true)) (cOut, stOut, false) = 0 := by
        rw [PMF.apply_eq_zero_iff, PMF.mem_support_map_iff]; rintro ⟨hs, -, hhs⟩
        have hbad := aosWalkPtsDet_bad_absorb (f :: fs) (List.ofFn hs) c st0
        rw [hhs] at hbad; exact Bool.false_ne_true hbad
      exact hL.trans hR.symm

private lemma aosWalkPtsFlag_bind_good_zero {w : ℕ} {α : Type}
    (fs₁ fs₂ : List (List Bool → List Bool)) (c : List Bool) (st0 : AOSTblState w)
    (g : List Bool → List Bool → AOSTblState w → α) (aOut : α) (stOut : AOSTblState w) :
    ((aosWalkPtsFlag w fs₁ c (st0, true)).bind fun (c1, st1) =>
        (aosWalkPtsFlag w fs₂ c1 st1).map fun (c2, st2) => (g c1 c2 st2.1, st2))
        (aOut, (stOut, false)) = 0 := by
  rw [PMF.apply_eq_zero_iff]; intro hmem
  simp only [PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hmem
  rcases hmem with ⟨⟨_, st1⟩, h1, ⟨_, st2⟩, h2, h3⟩
  have hb1 : st1.2 = true := aosWalkPtsFlag_bad_absorb fs₁ _ st0 h1
  have hb2 : st2.2 = true := by
    rw [show st1 = (st1.1, true) from Prod.ext rfl hb1] at h2
    exact aosWalkPtsFlag_bad_absorb fs₂ _ st1.1 h2
  have h3' := congrArg (fun p => p.2.2) h3
  simp only at h3'; rw [hb2] at h3'; exact Bool.false_ne_true h3'.symm

private lemma aosWalkPtsDet_bind_good_zero {w : ℕ} {α : Type}
    (fs₁ fs₂ : List (List Bool → List Bool)) (c : List Bool) (st0 : AOSTblState w)
    (g : List Bool → List Bool → AOSTblState w → α) (aOut : α) (stOut : AOSTblState w) :
    ((PMF.uniformOfFintype (Fin (fs₁.length + fs₂.length) → BitString w)).map fun hs =>
      let r1 := aosWalkPtsDet fs₁ ((List.ofFn hs).take fs₁.length) c (st0, true)
      let r2 := aosWalkPtsDet fs₂ ((List.ofFn hs).drop fs₁.length) r1.1 r1.2
      (g r1.1 r2.1 r2.2.1, r2.2)) (aOut, (stOut, false)) = 0 := by
  rw [PMF.apply_eq_zero_iff, PMF.mem_support_map_iff]; rintro ⟨hs, -, hhs⟩
  have hbad1 := aosWalkPtsDet_bad_absorb fs₁ ((List.ofFn hs).take fs₁.length) c st0
  set r1 := aosWalkPtsDet fs₁ ((List.ofFn hs).take fs₁.length) c (st0, true)
  have hbad2 := aosWalkPtsDet_bad_absorb fs₂ ((List.ofFn hs).drop fs₁.length) r1.1 r1.2.1
  have hhs' := congrArg (fun p => p.2.2) hhs
  dsimp only at hhs'
  rw [show r1.2 = (r1.2.1, true) from Prod.ext rfl hbad1, hbad2] at hhs'
  exact Bool.false_ne_true hhs'.symm

private lemma aosWalkPtsFlag_bind_eq_det_good_nil {w : ℕ} {α : Type}
    (fs₂ : List (List Bool → List Bool)) (c : List Bool) (st : AOSTblState w × Bool)
    (g : List Bool → List Bool → AOSTblState w → α) (aOut : α) (stOut : AOSTblState w) :
    ((aosWalkPtsFlag w [] c st).bind fun (c1, st1) =>
        (aosWalkPtsFlag w fs₂ c1 st1).map fun (c2, st2) => (g c1 c2 st2.1, st2))
        (aOut, (stOut, false)) =
      ((PMF.uniformOfFintype (Fin (0 + fs₂.length) → BitString w)).map fun hs =>
        let hL := (List.ofFn hs).take 0
        let hR := (List.ofFn hs).drop 0
        let r1 := aosWalkPtsDet [] hL c st
        let r2 := aosWalkPtsDet fs₂ hR r1.1 r1.2
        (g r1.1 r2.1 r2.2.1, r2.2)) (aOut, (stOut, false)) := by
  simp only [aosWalkPtsFlag, PMF.pure_bind, List.drop_zero, aosWalkPtsDet]
  let e0 : (Fin (0 + fs₂.length) → BitString w) ≃ (Fin fs₂.length → BitString w) :=
    Equiv.piCongrLeft' (fun _ => BitString w) (finCongr (zero_add _))
  have hmap : (fun hs : Fin (0 + fs₂.length) → BitString w =>
        let r2 := aosWalkPtsDet fs₂ (List.ofFn hs) c st; (g c r2.1 r2.2.1, r2.2)) =
      (fun r2 : List Bool × AOSTblState w × Bool => (g c r2.1 r2.2.1, r2.2)) ∘
        (fun hs : Fin fs₂.length → BitString w => aosWalkPtsDet fs₂ (List.ofFn hs) c st) ∘ e0 := by
    refine funext fun hs => ?_
    have hfn : List.ofFn hs = List.ofFn (e0 hs) :=
      List.ext_getElem (by simp [zero_add]) fun i hi _ => by
        simp only [List.getElem_ofFn, e0, Equiv.piCongrLeft'_apply]
        exact congrArg hs (Fin.ext rfl)
    dsimp only [Function.comp_def]; rw [hfn]
  rw [hmap, ← PMF.map_comp, ← PMF.map_comp, uniformOfFintype_map_equiv e0]
  have hLmap2 : ((aosWalkPtsFlag w fs₂ c st).map fun (c2, st2) => (g c c2 st2.1, st2)) =
      (aosWalkPtsFlag w fs₂ c st).map fun r2 => (g c r2.1 r2.2.1, r2.2) := rfl
  rw [hLmap2, PMF.map_apply, PMF.map_apply]
  refine tsum_congr fun y => ?_
  by_cases hy : y.2 = (stOut, false)
  · rcases y with ⟨c2, st2, b2⟩; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hy
    simp only [aosWalkPtsFlag_eq_det_good]
  · have hne : (aOut, stOut, false) ≠ (g c y.1 y.2.1, y.2) := fun h =>
      hy (congrArg Prod.snd h).symm
    simp [hne]

private lemma aosWalkPtsFlag_bind_eq_det_good_hlk {w : ℕ} {α : Type}
    (f : List Bool → List Bool) (fs₁ fs₂ : List (List Bool → List Bool)) (c : List Bool)
    (st0 : AOSTblState w) (g : List Bool → List Bool → AOSTblState w → α)
    (aOut : α) (stOut : AOSTblState w) (hlk : (st0.val.1 (f c)).isSome) :
    ((aosWalkPtsFlag w (f :: fs₁) c (st0, false)).bind fun (c1, st1) =>
        (aosWalkPtsFlag w fs₂ c1 st1).map fun (c2, st2) => (g c1 c2 st2.1, st2))
        (aOut, stOut, false) =
      ((PMF.uniformOfFintype (Fin ((f :: fs₁).length + fs₂.length) → BitString w)).map fun hs =>
        let hL := (List.ofFn hs).take (f :: fs₁).length
        let hR := (List.ofFn hs).drop (f :: fs₁).length
        let r1 := aosWalkPtsDet (f :: fs₁) hL c (st0, false)
        let r2 := aosWalkPtsDet fs₂ hR r1.1 r1.2
        (g r1.1 r2.1 r2.2.1, r2.2)) (aOut, stOut, false) := by
  obtain ⟨ans, hans⟩ := Option.isSome_iff_exists.mp hlk
  have hL : ((aosWalkPtsFlag w (f :: fs₁) c (st0, false)).bind fun (c1, st1) =>
      (aosWalkPtsFlag w fs₂ c1 st1).map fun (c2, st2) => (g c1 c2 st2.1, st2))
      (aOut, stOut, false) = 0 := by
    simpa [aosWalkPtsFlag, aosQueryFlag, hans, PMF.pure_bind] using
      aosWalkPtsFlag_bind_good_zero fs₁ fs₂ (List.ofFn ans) st0 g aOut stOut
  have hR : ((PMF.uniformOfFintype (Fin ((f :: fs₁).length + fs₂.length) →
      BitString w)).map (fun hs =>
        let hL := (List.ofFn hs).take (f :: fs₁).length
        let hR := (List.ofFn hs).drop (f :: fs₁).length
        let r1 := aosWalkPtsDet (f :: fs₁) hL c (st0, false)
        let r2 := aosWalkPtsDet fs₂ hR r1.1 r1.2
        (g r1.1 r2.1 r2.2.1, r2.2))) (aOut, stOut, false) = 0 := by
    rw [PMF.apply_eq_zero_iff, PMF.mem_support_map_iff]; rintro ⟨hs, -, hhs⟩
    have hsucc : List.ofFn hs = hs 0 :: List.ofFn fun i : Fin (fs₁.length + fs₂.length) =>
        hs ⟨i.val + 1, by simp only [List.length_cons]; omega⟩ := by
      refine List.ext_getElem (by simp [List.length_cons]; omega) fun i hi _ => ?_
      cases i <;> simp
    simp only [hsucc, List.length_cons, List.take_succ_cons, List.drop_succ_cons,
      aosWalkPtsDet, hlk, Bool.false_or, ite_true] at hhs
    have hb1 := aosWalkPtsDet_bad_absorb fs₁
      ((List.ofFn fun i : Fin (fs₁.length + fs₂.length) =>
        hs ⟨i.val + 1, by simp only [List.length_cons]; omega⟩).take fs₁.length)
      (List.ofFn (hs 0)) st0
    set r1 := aosWalkPtsDet fs₁
      ((List.ofFn fun i : Fin (fs₁.length + fs₂.length) =>
        hs ⟨i.val + 1, by simp only [List.length_cons]; omega⟩).take fs₁.length)
      (List.ofFn (hs 0)) (st0, true)
    have hb2 := aosWalkPtsDet_bad_absorb fs₂
      ((List.ofFn fun i : Fin (fs₁.length + fs₂.length) =>
        hs ⟨i.val + 1, by simp only [List.length_cons]; omega⟩).drop fs₁.length)
      r1.1 r1.2.1
    have hhs' := congrArg (fun p => p.2.2) hhs; dsimp only at hhs'
    rw [show r1.2 = (r1.2.1, true) from Prod.ext rfl hb1, hb2] at hhs'
    exact Bool.false_ne_true hhs'.symm
  exact hL.trans hR.symm

private lemma aosWalkPtsFlag_bind_eq_det_good_det {w : ℕ} {α : Type}
    (f : List Bool → List Bool) (fs₁ fs₂ : List (List Bool → List Bool)) (c : List Bool)
    (st0 : AOSTblState w) (hnone : st0.val.1 (f c) = none)
    (g : List Bool → List Bool → AOSTblState w → α)
    (e1 : (Fin ((fs₁.length + fs₂.length) + 1) → BitString w) ≃
      (Fin ((f :: fs₁).length + fs₂.length) → BitString w))
    (he1 : ∀ (h : BitString w) (gs : Fin (fs₁.length + fs₂.length) → BitString w),
      List.ofFn (e1 (Fin.cons h gs)) = h :: List.ofFn gs)
    (h : BitString w) (gs : Fin (fs₁.length + fs₂.length) → BitString w) :
    (let hL := List.take fs₁.length (List.ofFn gs)
     let hR := List.drop fs₁.length (List.ofFn gs)
     let r1 := aosWalkPtsDet fs₁ hL (List.ofFn h) (aosTblInsert st0 (f c) h, false)
     let r2 := aosWalkPtsDet fs₂ hR r1.1 r1.2
     (g r1.1 r2.1 r2.2.1, r2.2)) =
    (let hL := List.take (f :: fs₁).length (List.ofFn (e1 (Fin.cons h gs)))
     let hR := List.drop (f :: fs₁).length (List.ofFn (e1 (Fin.cons h gs)))
     let r1 := aosWalkPtsDet (f :: fs₁) hL c (st0, false)
     let r2 := aosWalkPtsDet fs₂ hR r1.1 r1.2
     (g r1.1 r2.1 r2.2.1, r2.2)) := by
  rw [he1 h gs]
  simp only [List.length_cons, List.take_succ_cons, List.drop_succ_cons]
  dsimp only [aosWalkPtsDet]; rw [hnone]; simp

private lemma aosWalkPtsFlag_bind_eq_det_good {w : ℕ} {α : Type}
    (fs₁ fs₂ : List (List Bool → List Bool)) (c : List Bool) (st : AOSTblState w × Bool)
    (g : List Bool → List Bool → AOSTblState w → α) (aOut : α) (stOut : AOSTblState w) :
    ((aosWalkPtsFlag w fs₁ c st).bind fun (c1, st1) =>
        (aosWalkPtsFlag w fs₂ c1 st1).map fun (c2, st2) => (g c1 c2 st2.1, st2))
        (aOut, (stOut, false)) =
      ((PMF.uniformOfFintype (Fin (fs₁.length + fs₂.length) → BitString w)).map fun hs =>
        let hL := (List.ofFn hs).take fs₁.length
        let hR := (List.ofFn hs).drop fs₁.length
        let r1 := aosWalkPtsDet fs₁ hL c st
        let r2 := aosWalkPtsDet fs₂ hR r1.1 r1.2
        (g r1.1 r2.1 r2.2.1, r2.2)) (aOut, (stOut, false)) := by
  induction fs₁ generalizing c st with
  | nil => simpa [List.length_nil] using aosWalkPtsFlag_bind_eq_det_good_nil fs₂ c st g aOut stOut
  | cons f fs₁ ih =>
    rcases st with ⟨st0, b0⟩
    cases b0
    · by_cases hlk : (st0.val.1 (f c)).isSome
      · exact aosWalkPtsFlag_bind_eq_det_good_hlk f fs₁ fs₂ c st0 g aOut stOut hlk
      · have hnone : st0.val.1 (f c) = none := by cases h : st0.val.1 (f c) <;> simp_all
        let e1 : (Fin ((fs₁.length + fs₂.length) + 1) → BitString w) ≃
            (Fin ((f :: fs₁).length + fs₂.length) → BitString w) :=
          Equiv.piCongrLeft' (fun _ => BitString w)
            (finCongr (by simp only [List.length_cons]; omega))
        have he1 : ∀ h gs, List.ofFn (e1 (Fin.cons h gs)) = h :: List.ofFn gs := by
          intro h gs
          refine List.ext_getElem (by simp; omega) fun i hi _ => ?_
          cases i with
          | zero => simp [e1, Equiv.piCongrLeft'_apply]
          | succ k =>
            have hk : k < fs₁.length + fs₂.length := by
              simp only [List.length_ofFn, List.length_cons] at hi; omega
            simp only [List.getElem_ofFn, e1, Equiv.piCongrLeft'_apply, List.getElem_cons_succ]
            rw [← Fin.cons_succ (α := fun _ => BitString w) h gs ⟨k, hk⟩]
            exact congrArg (Fin.cons h gs) (Fin.ext (by simp))
        rw [← uniformOfFintype_map_equiv e1, PMF.map_comp, uniformOfFintype_fin_succ]
        simp only [PMF.bind_map, PMF.map_bind, PMF.map_comp, Function.comp_def, aosWalkPtsFlag,
          aosQueryFlag, hnone, PMF.bind_bind]
        rw [PMF.bind_apply]; conv_rhs => rw [PMF.bind_apply]
        refine tsum_congr fun h => congrArg (_ * ·) ?_
        rw [ih (List.ofFn h) (aosTblInsert st0 (f c) h, false), PMF.map_apply]
        conv_rhs => rw [PMF.map_apply]
        refine tsum_congr fun gs => ?_
        rw [aosWalkPtsFlag_bind_eq_det_good_det f fs₁ fs₂ c st0 hnone g e1 he1 h gs]
    · exact (aosWalkPtsFlag_bind_good_zero (f :: fs₁) fs₂ c st0 g aOut stOut).trans
        (aosWalkPtsDet_bind_good_zero (f :: fs₁) fs₂ c st0 g aOut stOut).symm

/-- Single AOS cyclic-chain RO point map for ring index `i` and incoming challenge `c`. -/
def aosStepPt (d : F.Desc) (ringW : List (List Bool)) (msg : List Bool)
    (resps : List (List Bool)) (i : ℕ) (c : List Bool) : List Bool :=
  encRingHashInput ⟨ringW, msg,
    F.schnorrRecoverCommitBits (d, ringW.getD i [], c, resps.getD i [])⟩

/-- Builds the sequence of AOS cyclic-chain RO point maps along ring indices `idxs`. -/
def aosChainStepFns (d : F.Desc) (ringW : List (List Bool)) (msg : List Bool)
    (resps : List (List Bool)) (idxs : List ℕ) : List (List Bool → List Bool) :=
  idxs.map (aosStepPt F d ringW msg resps)

private noncomputable def aosQueryUnflagged (w : ℕ) (pt : List Bool)
    (st : AOSTblState w) : PMF (BitString w × AOSTblState w) :=
  match st.val.1 pt with
  | some ans => PMF.pure (ans, st)
  | none => (PMF.uniformOfFintype (BitString w)).map fun ans => (ans, aosTblInsert st pt ans)

private noncomputable def aosWalkPtsUnflagged (w : ℕ) :
    List (List Bool → List Bool) → List Bool → AOSTblState w → PMF (List Bool × AOSTblState w)
  | [], c, st => PMF.pure (c, st)
  | f :: fs, c, st =>
    (aosQueryUnflagged w (f c) st).bind fun (ans, st') =>
      aosWalkPtsUnflagged w fs (List.ofFn ans) st'

private lemma aosWalkPtsFlag_map_fst {w : ℕ} (fs : List (List Bool → List Bool))
    (c : List Bool) (st : AOSTblState w) (flag : Bool) :
    (aosWalkPtsFlag w fs c (st, flag)).map (Prod.map id Prod.fst) =
      aosWalkPtsUnflagged w fs c st := by
  induction fs generalizing c st flag with
  | nil => simp [aosWalkPtsFlag, aosWalkPtsUnflagged]
  | cons f fs ih =>
    simp only [aosWalkPtsFlag, aosWalkPtsUnflagged, PMF.map_bind]
    dsimp only [aosQueryFlag, aosQueryUnflagged]
    cases st.val.1 (f c) with
    | some ans => simpa [PMF.pure_bind] using ih (List.ofFn ans) st true
    | none =>
      simp only [PMF.bind_map]
      exact congrArg (PMF.bind _)
        (funext fun ans => ih (List.ofFn ans) (aosTblInsert st (f c) ans) flag)

private lemma aosWalkStep_iterate_bind_tbl {w : ℕ} {β : Type} (d : F.Desc)
    (ringW : List (List Bool)) (msg : List Bool) (resps : List (List Bool))
    (count start : ℕ) (c0 : List Bool) (cache : List (List Bool × BitString w))
    (cont : List Bool → AOSTblState w → PMF β) :
    ((wordCacheRunWith w (OracleComp.iterate count (aosWalkStep F d w ringW msg resps)
        (start, c0)) cache).bind fun ((_, c), cache') => cont c (toAOSTbl w cache')) =
      (aosWalkPtsUnflagged w
        (aosChainStepFns F d ringW msg resps ((List.range count).map (start + ·)))
        c0 (toAOSTbl w cache)).bind fun (c, st') => cont c st' := by
  induction count generalizing start c0 cache with
  | zero =>
    simp [OracleComp.iterate_zero, aosWalkPtsUnflagged, wordCacheRunWith,
      ProbOracleComp.runWith_pure, aosChainStepFns]
  | succ count ih =>
    rw [OracleComp.iterate_succ_bind]
    simp only [wordCacheRunWith, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
      ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, PMF.bind_bind, PMF.pure_bind,
      aosWalkStep, aosChainStepFns, aosStepPt, List.range_succ_eq_map, List.map_cons,
      aosWalkPtsUnflagged, List.map_map, memoize, aosQueryUnflagged, add_zero]
    rcases hlk : cache.lookup (encRingHashInput ⟨ringW, msg,
        F.schnorrRecoverCommitBits (d, ringW.getD start [], c0, resps.getD start [])⟩) with
      _ | ans
    · have hlk' : (toAOSTbl w cache).val.1 _ = none := hlk
      simp only [hlk', PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, ← PMF.bind_pure_comp,
        Function.comp_def, PMF.bind_bind, PMF.pure_bind, Prod.map_apply, id_eq]
      refine congrArg (PMF.bind (PMF.uniformOfFintype (BitString w))) (funext fun ans => ?_)
      rw [List.take_of_length_le (by simp), ← toAOSTbl_cons]
      simpa [wordCacheRunWith, memoize, aosChainStepFns, aosStepPt, List.map_map,
        Function.comp_def, ← PMF.bind_pure_comp, add_assoc, add_comm 1] using
        ih (start + 1) (List.ofFn ans) ((encRingHashInput ⟨ringW, msg,
          F.schnorrRecoverCommitBits (d, ringW.getD start [], c0, resps.getD start [])⟩,
          ans) :: cache)
    · have hlk' : (toAOSTbl w cache).val.1 _ = some ans := hlk
      simp only [hlk', PMF.monad_pure_eq_pure, ← PMF.bind_pure_comp, Function.comp_def,
        PMF.pure_bind, Prod.map_apply, id_eq]
      rw [List.take_of_length_le (by simp)]
      simpa [wordCacheRunWith, memoize, aosChainStepFns, aosStepPt, List.map_map,
        Function.comp_def, ← PMF.bind_pure_comp, add_assoc, add_comm 1] using
        ih (start + 1) (List.ofFn ans) cache

private noncomputable def aosIdealTblKernel (d : F.Desc) (w : ℕ) (ringW skWords : List (List Bool))
    (b : Bool) (req : Bool × List Bool) (st : AOSTblState w) :
    PMF (List Bool × AOSTblState w × Bool) :=
  if req.1 then
    match st.val.1 req.2 with
    | some ans => PMF.pure (List.ofFn ans, st, false)
    | none => (PMF.uniformOfFintype (BitString w)).map fun ans =>
        (List.ofFn ans, aosTblInsert st req.2 ans, false)
  else
    let q := decoderRingAnonQuery.decode req.2
    let m := ringW.length
    if (encRingAnonQuery q == req.2) && (q.i0 < m) && (q.i1 < m) then
      let π := if b then q.i1 else q.i0
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun r =>
        (PMF.uniformOfFintype (Fin m → ZMod (F.order d))).bind fun ss =>
          let resps0 := List.ofFn fun i : Fin m => (ss i).val.bits
          let pt0 := encRingHashInput ⟨ringW, q.msg, F.schnorrCommitBits (d, r.val.bits)⟩
          let tailIdxs := (List.range (m - 1 - π)).map (π + 1 + ·)
          let headIdxs := (List.range π).map (0 + ·)
          (aosWalkPtsFlag w ((fun _ => pt0) :: aosChainStepFns F d ringW q.msg resps0 tailIdxs)
              [] (st, false)).bind fun (c0, st2) =>
            (aosWalkPtsFlag w (aosChainStepFns F d ringW q.msg resps0 headIdxs) c0 st2).map
              fun (cPi, st3) =>
                let sPi := F.schnorrRespondBits (d, skWords.getD π [], r.val.bits, cPi)
                let resps := resps0.zipIdx.map fun (s, i) => if i == π then sPi else s
                (encAOSRingSigWord ⟨c0, resps⟩, st3)
    else PMF.pure ([], st, false)

lemma aosIdealTblKernel_map_fst_cont (d : F.Desc) (w : ℕ)
    (ringW : List (List Bool)) (msg : List Bool) (resps0 : List (List Bool)) (πVal : ℕ)
    (mkSig : List Bool → List Bool → List Bool)
    (ans0 : BitString w) (cache1 : List (List Bool × BitString w)) (fl1 : Bool) :
    let tailIdxs := (List.range (ringW.length - 1 - πVal)).map (πVal + 1 + ·)
    let headIdxs := (List.range πVal).map (0 + ·)
    let tailFns := aosChainStepFns F d ringW msg resps0 tailIdxs
    let headFns := aosChainStepFns F d ringW msg resps0 headIdxs
    ((wordCacheRunWith w (OracleComp.iterate (ringW.length - 1 - πVal)
        (aosWalkStep F d w ringW msg resps0) (πVal + 1, List.ofFn ans0))
        cache1).bind fun ((_, c0), cache2) =>
      (wordCacheRunWith w (OracleComp.iterate πVal
        (aosWalkStep F d w ringW msg resps0) (0, c0))
        cache2).bind fun ((_, cPi), cache3) => PMF.pure (mkSig c0 cPi, toAOSTbl w cache3)) =
      (aosWalkPtsFlag w tailFns (List.ofFn ans0) (toAOSTbl w cache1, fl1)).bind
        fun (c0, st2) =>
          ((aosWalkPtsFlag w headFns c0 st2).map fun (cPi, st3) =>
            (mkSig c0 cPi, st3)).map (Prod.map id Prod.fst) := by
  intro tailIdxs headIdxs tailFns headFns
  have hLHS :
      ((wordCacheRunWith w (OracleComp.iterate (ringW.length - 1 - πVal)
          (aosWalkStep F d w ringW msg resps0) (πVal + 1, List.ofFn ans0))
          cache1).bind fun ((_, c0), cache2) =>
        (wordCacheRunWith w (OracleComp.iterate πVal
          (aosWalkStep F d w ringW msg resps0) (0, c0))
          cache2).bind fun ((_, cPi), cache3) => PMF.pure (mkSig c0 cPi, toAOSTbl w cache3)) =
        (aosWalkPtsUnflagged w tailFns (List.ofFn ans0) (toAOSTbl w cache1)).bind
          fun (c0, st2) => (aosWalkPtsUnflagged w headFns c0 st2).bind fun (cPi, st3) =>
            PMF.pure (mkSig c0 cPi, st3) := by
    have h2 : ∀ c0 cache2,
        ((wordCacheRunWith w (OracleComp.iterate πVal
            (aosWalkStep F d w ringW msg resps0) (0, c0))
            cache2).bind fun ((_, cPi), cache3) => PMF.pure (mkSig c0 cPi, toAOSTbl w cache3)) =
          (aosWalkPtsUnflagged w headFns c0 (toAOSTbl w cache2)).bind fun (cPi, st3) =>
            PMF.pure (mkSig c0 cPi, st3) := fun c0 cache2 => by
      have h := aosWalkStep_iterate_bind_tbl F d ringW msg resps0 πVal 0 c0 cache2
        (fun cPi st3 => PMF.pure (mkSig c0 cPi, st3))
      simpa only [headFns, headIdxs, Nat.zero_add] using h
    simp_rw [h2]
    exact aosWalkStep_iterate_bind_tbl F d ringW msg resps0 (ringW.length - 1 - πVal)
      (πVal + 1) (List.ofFn ans0) cache1
      (fun c0 st2 => (aosWalkPtsUnflagged w headFns c0 st2).bind fun (cPi, st3) =>
        PMF.pure (mkSig c0 cPi, st3))
  have hRHS :
      ((aosWalkPtsFlag w tailFns (List.ofFn ans0) (toAOSTbl w cache1, fl1)).bind
          fun (c0, st2) =>
        ((aosWalkPtsFlag w headFns c0 st2).map fun (cPi, st3) =>
          (mkSig c0 cPi, st3)).map (Prod.map id Prod.fst)) =
        (aosWalkPtsUnflagged w tailFns (List.ofFn ans0) (toAOSTbl w cache1)).bind
          fun (c0, st2) => (aosWalkPtsUnflagged w headFns c0 st2).bind fun (cPi, st3) =>
            PMF.pure (mkSig c0 cPi, st3) := by
    have hstep : ∀ (st2 : AOSTblState w × Bool) (c0 : List Bool),
        ((aosWalkPtsFlag w headFns c0 st2).map fun x => (mkSig c0 x.1, x.2)).map
            (Prod.map id Prod.fst) =
          (aosWalkPtsUnflagged w headFns c0 st2.1).bind fun (cPi, st3) =>
            PMF.pure (mkSig c0 cPi, st3) := fun st2 c0 => by
      rw [PMF.map_comp, show (Prod.map id Prod.fst ∘ fun x : List Bool × AOSTblState w × Bool =>
          (mkSig c0 x.1, x.2)) = (fun x => (mkSig c0 x.1, x.2)) ∘ Prod.map id Prod.fst from rfl,
        ← PMF.map_comp, aosWalkPtsFlag_map_fst headFns c0 st2.1 st2.2, ← PMF.bind_pure_comp]
      rfl
    simp_rw [hstep]
    rw [← aosWalkPtsFlag_map_fst tailFns (List.ofFn ans0) (toAOSTbl w cache1) fl1,
      PMF.bind_map]
    rfl
  exact hLHS.trans hRHS.symm

private lemma aosIdealTblKernel_map_fst_sign_valid (d : F.Desc) (w : ℕ)
    (ringW skWords : List (List Bool)) (b : Bool) (word : List Bool)
    (cache : List (List Bool × BitString w))
    (hcond : ((encRingAnonQuery (decoderRingAnonQuery.decode word) == word) &&
      ((decoderRingAnonQuery.decode word).i0 < ringW.length) &&
      ((decoderRingAnonQuery.decode word).i1 < ringW.length)) = true) :
    (ringAnonStep F (fun _ => aosRingSignIdeal F) 0 d w ringW skWords b (false, word) cache).map
        (Prod.map id (toAOSTbl w)) =
      (aosIdealTblKernel F d w ringW skWords b (false, word) (toAOSTbl w cache)).map
        (Prod.map id Prod.fst) := by
  simp only [ringAnonStep, aosIdealTblKernel, Bool.false_eq_true, ↓reduceIte, hcond]
  have hlt0 : (decoderRingAnonQuery.decode word).i0 < ringW.length := by
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond; exact hcond.1.2
  have hm0 : (ringW.length == 0) = false :=
    beq_false_of_ne (lt_of_le_of_lt (Nat.zero_le _) hlt0).ne'
  have hpi : (!(decide ((if b then (decoderRingAnonQuery.decode word).i1 else
      (decoderRingAnonQuery.decode word).i0) < ringW.length))) = false := by
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    cases b <;> simp [hcond.1.2, hcond.2]
  rw [aosRingSignIdeal, ite_eq_right_of_eq_false _ _ (by simp [hm0, hpi])]
  conv_lhs => rw [wordCacheRunWith]
  simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
    ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure,
    PMF.map_bind, PMF.pure_map, Function.comp_def, ProbComp.eval_uniform,
    ProbComp.eval_replicate_iid, PMF.iid_eq_pi, PMF.pi_uniformOfFintype, PMF.bind_map,
    Prod.map_apply, id_eq]
  refine congrArg (PMF.bind (PMF.uniformOfFintype (ZMod (F.order d)))) (funext fun r => ?_)
  refine congrArg (PMF.bind (PMF.uniformOfFintype (Fin ringW.length → ZMod (F.order d))))
    (funext fun ss => ?_)
  have hmod1 : r.val % F.order d = r.val := Nat.mod_eq_of_lt (ZMod.val_lt r)
  have hresps : (List.ofFn ss).map (fun s => (s.val % F.order d).bits) =
      List.ofFn fun i : Fin ringW.length => (ss i).val.bits := by
    simp [List.map_ofFn, Function.comp_def, Nat.mod_eq_of_lt (ZMod.val_lt _)]
  rw [hmod1, hresps]
  simp only [memoize, aosWalkPtsFlag]
  let q := decoderRingAnonQuery.decode word
  let πVal := if b then q.i1 else q.i0
  let resps0 := List.ofFn fun i : Fin ringW.length => (ss i).val.bits
  let mkSig : List Bool → List Bool → List Bool := fun c0 cPi =>
    encAOSRingSigWord ⟨c0, resps0.zipIdx.map fun (s, i) =>
      if i == πVal then F.schnorrRespondBits (d, skWords.getD πVal [], r.val.bits, cPi) else s⟩
  rcases hlk : cache.lookup (encRingHashInput ⟨ringW, q.msg,
      F.schnorrCommitBits (d, r.val.bits)⟩) with _ | ans0
  · have hlk' : (toAOSTbl w cache).val.1 (encRingHashInput ⟨ringW,
        (decoderRingAnonQuery.decode word).msg, F.schnorrCommitBits (d, r.val.bits)⟩) = none := hlk
    simp only [aosQueryFlag, hlk', PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
      PMF.bind_bind, PMF.pure_bind, PMF.bind_map, Function.comp_def, Prod.map_apply, id_eq]
    refine congrArg (PMF.bind _) (funext fun ans0 => ?_)
    rw [← toAOSTbl_cons, List.take_of_length_le (by simp : (List.ofFn ans0).length ≤ w)]
    exact aosIdealTblKernel_map_fst_cont F d w ringW q.msg resps0 πVal mkSig ans0
      ((encRingHashInput ⟨ringW, q.msg, F.schnorrCommitBits (d, r.val.bits)⟩, ans0) :: cache)
      false
  · have hlk' : (toAOSTbl w cache).val.1 (encRingHashInput ⟨ringW,
        (decoderRingAnonQuery.decode word).msg, F.schnorrCommitBits (d, r.val.bits)⟩) =
        some ans0 := hlk
    simp only [aosQueryFlag, hlk', PMF.monad_pure_eq_pure, PMF.pure_bind,
      Prod.map_apply, id_eq, List.take_of_length_le (by simp : (List.ofFn ans0).length ≤ w)]
    exact aosIdealTblKernel_map_fst_cont F d w ringW q.msg resps0 πVal mkSig ans0 cache true

private lemma aosIdealTblKernel_map_fst_sign (n : ℕ) (d : F.Desc) (w : ℕ)
    (ringW skWords : List (List Bool)) (b : Bool) (word : List Bool)
    (cache : List (List Bool × BitString w)) :
    (ringAnonStep F (fun _ => aosRingSignIdeal F) n d w ringW skWords b (false, word) cache).map
        (Prod.map id (toAOSTbl w)) =
      (aosIdealTblKernel F d w ringW skWords b (false, word) (toAOSTbl w cache)).map
        (Prod.map id Prod.fst) := by
  by_cases hcond : ((encRingAnonQuery (decoderRingAnonQuery.decode word) == word) &&
      ((decoderRingAnonQuery.decode word).i0 < ringW.length) &&
      ((decoderRingAnonQuery.decode word).i1 < ringW.length)) = true
  · simpa [ringAnonStep] using
      aosIdealTblKernel_map_fst_sign_valid F d w ringW skWords b word cache hcond
  · simp only [ringAnonStep, aosIdealTblKernel, Bool.false_eq_true, ↓reduceIte,
      ite_eq_right_of_eq_false _ _ (eq_false hcond), PMF.pure_map]
    rfl

private lemma aosIdealTblKernel_map_fst (n : ℕ) (d : F.Desc) (w : ℕ)
    (ringW skWords : List (List Bool)) (b : Bool) (req : Bool × List Bool)
    (cache : List (List Bool × BitString w)) :
    (ringAnonStep F (fun _ => aosRingSignIdeal F) n d w ringW skWords b req cache).map
        (Prod.map id (toAOSTbl w)) =
      (aosIdealTblKernel F d w ringW skWords b req (toAOSTbl w cache)).map
        (Prod.map id Prod.fst) := by
  rcases req with ⟨op, word⟩
  cases op with
  | true =>
    simp only [ringAnonStep, aosIdealTblKernel, ↓reduceIte, memoize]
    rcases hlk : cache.lookup word with _ | ans
    · have hlk' : (toAOSTbl w cache).val.1 word = none := hlk
      simp only [hlk', Function.comp_def, ← PMF.bind_pure_comp, PMF.bind_bind]
      simp [toAOSTbl_cons]
    · have hlk' : (toAOSTbl w cache).val.1 word = some ans := hlk
      simp [hlk', PMF.pure_map]
  | false => exact aosIdealTblKernel_map_fst_sign F n d w ringW skWords b word cache

/-- Entering `w`-bit RO challenge for ring member `i` derived from output vector `hs`. -/
def aosSimChallengeIn (d : F.Desc) {w m : ℕ} [NeZero m]
    (hs : Fin m → BitString w) (i : Fin m) : ZMod (F.order d) :=
  ofBits (List.ofFn (hs ⟨(i.val + m - 1) % m, Nat.mod_lt _ (NeZero.pos m)⟩))

/-- Ideal-simulation RO hash input at ring member `i` for AOS anonymity. -/
def aosSimPt (d : F.Desc) {w m : ℕ} [NeZero m] (ringW : List (List Bool))
    (ringElems : Fin m → F.Carrier d) (msg : List Bool) (hs : Fin m → BitString w)
    (ss : Fin m → ZMod (F.order d)) (i : Fin m) : List Bool :=
  encRingHashInput ⟨ringW, msg,
    F.encode d (ss i • F.generator d - aosSimChallengeIn F d hs i • ringElems i)⟩

/-- Collision predicate for the AOS anonymity simulator: checks table hits or duplicate chain
points. -/
def aosSimBad {w m : ℕ} (st : AOSTblState w) (pts : Fin m → List Bool) : Bool :=
  decide (∃ i : Fin m, (st.val.1 (pts i)).isSome) ||
    decide (∃ i j : Fin m, i ≠ j ∧ pts i = pts j)

private noncomputable def aosSimTblKernel (d : F.Desc) (w : ℕ) {m : ℕ} [NeZero m]
    (ringW : List (List Bool)) (ringElems : Fin m → F.Carrier d)
    (req : Bool × List Bool) (st : AOSTblState w) :
    PMF (List Bool × AOSTblState w × Bool) :=
  if req.1 then
    match st.val.1 req.2 with
    | some ans => PMF.pure (List.ofFn ans, st, false)
    | none => (PMF.uniformOfFintype (BitString w)).map fun ans =>
        (List.ofFn ans, aosTblInsert st req.2 ans, false)
  else
    let q := decoderRingAnonQuery.decode req.2
    if (encRingAnonQuery q == req.2) && (q.i0 < ringW.length) && (q.i1 < ringW.length) then
      (PMF.uniformOfFintype (Fin m → ZMod (F.order d))).bind fun ss =>
        (PMF.uniformOfFintype (Fin m → BitString w)).map fun hs =>
          let pts := aosSimPt F d ringW ringElems q.msg hs ss
          let bad := aosSimBad st pts
          let st' := (List.finRange m).foldl (fun s i => aosTblInsert s (pts i) (hs i)) st
          let c0 := List.ofFn (hs ⟨m - 1, Nat.sub_lt (NeZero.pos m) Nat.zero_lt_one⟩)
          let sigW := encAOSRingSigWord ⟨c0, List.ofFn fun i => F.encScalar d (ss i)⟩
          (sigW, st', bad)
    else PMF.pure ([], st, false)

private lemma aosChainStepFns_eval_idx (d : F.Desc) {w m : ℕ} [NeZero m]
    (ringW : List (List Bool)) (ringElems : Fin m → F.Carrier d)
    (hringW : ringW = List.ofFn fun i => F.encode d (ringElems i))
    (msg : List Bool) (hs : Fin m → BitString w) (ss : Fin m → ZMod (F.order d))
    (resps0 : List (List Bool)) (i : Fin m)
    (hresp : resps0.getD i.val [] = (ss i).val.bits) :
    aosStepPt F d ringW msg resps0 i.val
        (List.ofFn (hs ⟨(i.val + m - 1) % m, Nat.mod_lt _ (NeZero.pos m)⟩)) =
      aosSimPt F d ringW ringElems msg hs ss i := by
  dsimp only [aosStepPt]
  have : NeZero (F.order d) := ⟨(F.prime_order d).ne_zero⟩
  have hpk : ringW.getD i.val [] = F.encode d (ringElems i) := by
    simp [hringW, List.getD_eq_getElem?_getD, i.isLt]
  rw [hpk, hresp, F.schnorrRecoverCommitBits_encode]
  simp [aosSimPt, aosSimChallengeIn, ofBits_bits]

private lemma aosTblInsert_ne_lookup_none {w : ℕ} (st : AOSTblState w) (k₀ k : List Bool)
    (v : BitString w) :
    (aosTblInsert st k₀ v).val.1 k = none ↔ st.val.1 k = none ∧ k₀ ≠ k := by
  dsimp only [aosTblInsert]
  by_cases h : k = k₀
  · subst h; simp
  · simp [beq_false_of_ne h, ne_comm.mpr h]

private lemma aosWalkPtsDet_chain_spec (d : F.Desc) {w m : ℕ} [NeZero m]
    (ringW : List (List Bool)) (ringElems : Fin m → F.Carrier d)
    (hringW : ringW = List.ofFn fun i => F.encode d (ringElems i))
    (msg : List Bool) (hs : Fin m → BitString w) (ss : Fin m → ZMod (F.order d))
    (resps0 : List (List Bool)) (count start : ℕ) (hst : start + count ≤ m)
    (hresps : ∀ i ∈ (List.range count).map (start + ·),
      resps0.getD i [] = (ss ⟨i % m, Nat.mod_lt _ (NeZero.pos m)⟩).val.bits)
    (st : AOSTblState w) :
    let idxs := (List.range count).map (start + ·)
    let ansList := idxs.map fun i => hs ⟨i % m, Nat.mod_lt _ (NeZero.pos m)⟩
    let cInit := List.ofFn (hs ⟨(start + m - 1) % m, Nat.mod_lt _ (NeZero.pos m)⟩)
    let cOut := List.ofFn (hs ⟨(start + count + m - 1) % m, Nat.mod_lt _ (NeZero.pos m)⟩)
    let pts := fun i =>
      aosSimPt F d ringW ringElems msg hs ss ⟨i % m, Nat.mod_lt _ (NeZero.pos m)⟩
    let res := aosWalkPtsDet (aosChainStepFns F d ringW msg resps0 idxs) ansList cInit (st, false)
    (res.2.2 = false ↔ (∀ i ∈ idxs, st.val.1 (pts i) = none) ∧ (idxs.map pts).Nodup) ∧
      (res.2.2 = false → res.1 = cOut ∧
        res.2.1 = idxs.foldl (fun s i =>
          aosTblInsert s (pts i) (hs ⟨i % m, Nat.mod_lt _ (NeZero.pos m)⟩)) st) := by
  induction count generalizing start st with
  | zero => simp [aosChainStepFns, aosWalkPtsDet]
  | succ count ih =>
    have hstLt : start < m := by omega
    have hmem0 : start ∈ (List.range (count + 1)).map (start + ·) :=
      List.mem_map.mpr ⟨0, List.mem_range.mpr (Nat.zero_lt_succ count), Nat.add_zero start⟩
    have hresp0 := hresps start hmem0
    have hfin0 : (⟨start % m, Nat.mod_lt _ (NeZero.pos m)⟩ : Fin m) = ⟨start, hstLt⟩ :=
      Fin.ext (Nat.mod_eq_of_lt hstLt)
    rw [hfin0] at hresp0
    have hpt := aosChainStepFns_eval_idx F d ringW ringElems hringW msg hs ss resps0
      ⟨start, hstLt⟩ hresp0
    rw [List.range_succ_eq_map]
    simp only [List.map_cons, aosChainStepFns, aosWalkPtsDet, List.map_map, Function.comp_def,
      add_zero]
    rw [hpt]
    cases hlk : st.val.1 (aosSimPt F d ringW ringElems msg hs ss ⟨start, hstLt⟩) with
    | some _ =>
      have habs := aosWalkPtsDet_bad_absorb (aosChainStepFns F d ringW msg resps0
        ((List.range count).map fun x => start + x + 1))
        ((List.range count).map fun x => hs ⟨(start + x + 1) % m, Nat.mod_lt _ (NeZero.pos m)⟩)
        (List.ofFn (hs ⟨start, hstLt⟩)) st
      simp only [aosChainStepFns, List.map_map, Function.comp_def] at habs
      simp only [Option.isSome_some, ↓reduceIte, Bool.or_true, Nat.mod_eq_of_lt hstLt,
        Nat.succ_eq_add_one, ← Nat.add_assoc]
      rw [habs]
      simp only [Bool.true_eq_false, false_iff, not_and, List.mem_cons, forall_eq_or_imp]
      simp only [Nat.mod_eq_of_lt hstLt, hlk]
      simp
    | none =>
      have hnextC : (⟨start, hstLt⟩ : Fin m) = ⟨(start + 1 + m - 1) % m,
          Nat.mod_lt _ (NeZero.pos m)⟩ := Fin.ext (by simp [Nat.mod_eq_of_lt hstLt])
      have ih1 := ih (start + 1) (by omega) (fun i hi => by
        rcases List.mem_map.mp hi with ⟨x, hx, rfl⟩
        exact hresps _ (List.mem_map.mpr ⟨x + 1, List.mem_range.mpr (by
          have := List.mem_range.mp hx; omega), by omega⟩))
        (aosTblInsert st (aosSimPt F d ringW ringElems msg hs ss ⟨start, hstLt⟩)
          (hs ⟨start, hstLt⟩))
      rw [← hnextC] at ih1
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Bool.or_false,
        Nat.succ_eq_add_one, ← Nat.add_assoc, add_right_comm start 1] at ih1 ⊢
      simp only [aosChainStepFns, List.map_map, Function.comp_def, List.nodup_cons,
        List.mem_cons, forall_eq_or_imp, hlk, true_and, aosTblInsert_ne_lookup_none,
        List.foldl_cons, Nat.mod_eq_of_lt hstLt] at ih1 ⊢
      refine ⟨?_, fun hg => ih1.2 hg⟩
      rw [ih1.1]
      exact ⟨fun ⟨h1, h2⟩ => ⟨fun t ht => (h1 t ht).1, fun hmem => by
          rcases List.mem_map.mp hmem with ⟨x, hx, heq⟩
          exact (h1 (start + (x + 1)) (List.mem_map.mpr ⟨x, hx, rfl⟩)).2 heq.symm, h2⟩,
        fun ⟨h1, h2, h3⟩ => ⟨fun t ht => ⟨h1 t ht, fun heq => by
          rcases List.mem_map.mp ht with ⟨x, hx, rfl⟩
          exact h2 (List.mem_map.mpr ⟨x, hx, heq.symm⟩)⟩, h3⟩⟩

private lemma aosTblInsert_foldl_lookup_none {w : ℕ} {α : Type} (f : α → List Bool × BitString w)
    (l : List α) (st : AOSTblState w) (k : List Bool) :
    (l.foldl (fun s x => aosTblInsert s (f x).1 (f x).2) st).val.1 k = none ↔
      st.val.1 k = none ∧ k ∉ l.map (fun x => (f x).1) := by
  induction l generalizing st with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons, List.map_cons, List.mem_cons, not_or, ih, aosTblInsert_ne_lookup_none]
    tauto

private def aosRotEquiv {m : ℕ} (π : Fin m) : Fin m ≃ Fin m where
  toFun t := ⟨(π.val + t.val) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt π.isLt)⟩
  invFun i := ⟨(i.val + m - π.val) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt π.isLt)⟩
  left_inv t := Fin.ext (by
    dsimp only
    have ht := t.isLt; have hp := π.isLt
    by_cases h : π.val + t.val < m
    · have hsum : π.val + t.val + m - π.val = t.val + m := by omega
      rw [Nat.mod_eq_of_lt h, hsum, Nat.add_mod_right, Nat.mod_eq_of_lt ht]
    · have hsub : (π.val + t.val) % m = π.val + t.val - m := by
        have hadd : π.val + t.val = (π.val + t.val - m) + m := by omega
        have hlt : π.val + t.val - m < m := by omega
        conv_lhs => rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
      have hlt2 : π.val + t.val - m + m - π.val < m := by omega
      rw [hsub, Nat.mod_eq_of_lt hlt2]; omega)
  right_inv i := Fin.ext (by
    dsimp only
    have hi := i.isLt; have hp := π.isLt
    by_cases h : i.val < π.val
    · have hlt1 : i.val + m - π.val < m := by omega
      have hsum : π.val + (i.val + m - π.val) = i.val + m := by omega
      rw [Nat.mod_eq_of_lt hlt1, hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
    · have hsub : (i.val + m - π.val) % m = i.val - π.val := by
        have hadd : i.val + m - π.val = (i.val - π.val) + m := by omega
        have hlt : i.val - π.val < m := by omega
        conv_lhs => rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
      have hlt2 : π.val + (i.val - π.val) < m := by omega
      rw [hsub, Nat.mod_eq_of_lt hlt2]; omega)

private def aosRespEquiv (q m : ℕ) (π : Fin m) (sk cPi : ZMod q) :
    (ZMod q × (Fin m → ZMod q)) ≃ (ZMod q × (Fin m → ZMod q)) where
  toFun p := (p.2 π, Function.update p.2 π (p.1 + cPi * sk))
  invFun p := (p.2 π - cPi * sk, Function.update p.2 π p.1)
  left_inv p := Prod.ext (by simp) (by ext i; by_cases hi : i = π <;> simp [hi])
  right_inv p := Prod.ext (by simp) (by ext i; by_cases hi : i = π <;> simp [hi])

private lemma aosRotEquiv_take_drop {w m : ℕ} (π : Fin m) (hs : Fin m → BitString w) :
    let tailLen := m - 1 - π.val
    let hVec : Fin ((1 + tailLen) + π.val) → BitString w :=
      fun t => hs (aosRotEquiv π ⟨t.val, by omega⟩)
    (List.ofFn hVec).take (1 + tailLen) =
        hs π :: ((List.range tailLen).map (π.val + 1 + ·)).map
          (fun i => hs ⟨i % m, Nat.mod_lt _ (Nat.zero_lt_of_lt π.isLt)⟩) ∧
      (List.ofFn hVec).drop (1 + tailLen) =
        ((List.range π.val).map (0 + ·)).map
          (fun i => hs ⟨i % m, Nat.mod_lt _ (Nat.zero_lt_of_lt π.isLt)⟩) := by
  have hp := π.isLt
  constructor
  · refine List.ext_getElem (by simp; omega) fun i hi1 hi2 => ?_
    cases i with
    | zero => simp [aosRotEquiv, Nat.mod_eq_of_lt hp]
    | succ k =>
      have hk : k < m - 1 - π.val := by
        simpa [List.length_cons, List.length_map, List.length_range] using hi2
      simp only [List.getElem_take, List.getElem_ofFn, List.getElem_cons_succ, List.getElem_map,
        List.getElem_range]
      refine congrArg hs (Fin.ext ?_); dsimp only [aosRotEquiv, Equiv.coe_fn_mk]
      have hlt1 : π.val + (k + 1) < m := by omega
      have hlt2 : π.val + 1 + k < m := by omega
      rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2]; omega
  · refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
    have hi : i < π.val := by simpa using hi2
    simp only [List.getElem_drop, List.getElem_ofFn, List.getElem_map, List.getElem_range]
    refine congrArg hs (Fin.ext ?_)
    dsimp only [aosRotEquiv, Equiv.coe_fn_mk]; simp only [Nat.zero_add]
    have hsum : π.val + (1 + (m - 1 - π.val) + i) = m + i := by omega
    rw [hsum, Nat.add_mod_left, Nat.mod_eq_of_lt (lt_trans hi hp)]

private lemma aosDetPack_rotIdxs_perm {m : ℕ} (π : Fin m) :
    let tailIdxs := (List.range (m - 1 - π.val)).map (π.val + 1 + ·)
    let headIdxs := (List.range π.val).map (0 + ·)
    (π :: (tailIdxs ++ headIdxs).map
      (fun i => (⟨i % m, Nat.mod_lt _ (Nat.zero_lt_of_lt π.isLt)⟩ : Fin m))).Perm
      (List.finRange m) := by
  intro tailIdxs headIdxs
  have hp := π.isLt
  have hlist : (π :: (tailIdxs ++ headIdxs).map
      (fun i => (⟨i % m, Nat.mod_lt _ (Nat.zero_lt_of_lt π.isLt)⟩ : Fin m))) =
      List.ofFn (aosRotEquiv π) := by
    refine List.ext_getElem (by simp [tailIdxs, headIdxs]; omega) fun i hi1 hi2 => ?_
    cases i with
    | zero => simp [aosRotEquiv, Nat.mod_eq_of_lt hp]
    | succ k =>
      have hklt : k < (m - 1 - π.val) + π.val := by
        simpa [tailIdxs, headIdxs] using hi1
      simp only [List.getElem_cons_succ, List.getElem_map, List.getElem_ofFn]
      by_cases hk : k < m - 1 - π.val
      · have htl : k < tailIdxs.length := by simpa [tailIdxs] using hk
        rw [List.getElem_append_left htl]
        ext; dsimp [aosRotEquiv, Equiv.coe_fn_mk, tailIdxs]
        simp only [List.getElem_map, List.getElem_range]
        have hlt1 : π.val + 1 + k < m := by omega
        have hlt2 : π.val + (k + 1) < m := by omega
        rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2]; omega
      · have htl : ¬(k < tailIdxs.length) := by simpa [tailIdxs] using hk
        rw [List.getElem_append_right (Nat.le_of_not_lt htl)]
        ext; simp only [aosRotEquiv, Equiv.coe_fn_mk, tailIdxs, headIdxs, List.getElem_map,
          List.getElem_range, List.length_map, List.length_range, Nat.zero_add]
        have hsum : π.val + (k + 1) = m + (k - (m - 1 - π.val)) := by omega
        have hlt3 : k - (m - 1 - π.val) < m := by omega
        rw [hsum, Nat.add_mod_left, Nat.mod_eq_of_lt hlt3]
  rw [hlist]
  refine List.perm_iff_count.mpr fun x => ?_
  have hcard : (Finset.univ.filter fun i : Fin m => aosRotEquiv π i = x).card = 1 :=
    Finset.card_eq_one.mpr ⟨(aosRotEquiv π).symm x, Finset.ext fun y => by
      simp [← Equiv.eq_symm_apply]⟩
  simp [List.count_ofFn, List.count_finRange, hcard]

private lemma aosDetPack_badS_iff {w m : ℕ} (st : AOSTblState w) (pts : Fin m → List Bool) :
    aosSimBad st pts = false ↔
      (∀ i : Fin m, st.val.1 (pts i) = none) ∧ Function.Injective pts := by
  have hnone : ∀ o : Option (BitString w), ¬o.isSome = true ↔ o = none :=
    fun o => by cases o <;> simp
  simp only [aosSimBad, Bool.or_eq_false_eq_eq_false_and_eq_false, decide_eq_false_iff_not,
    not_exists, hnone, not_and]
  exact ⟨fun ⟨h1, h2⟩ => ⟨h1, fun i j hij => by_contra fun hne => h2 i j hne hij⟩,
    fun ⟨h1, hinj⟩ => ⟨h1, fun i j hne hij => hne (hinj hij)⟩⟩

private lemma aosDetPack_good_iff {w m : ℕ} [NeZero m] (π : Fin m) (st : AOSTblState w)
    (hs : Fin m → BitString w) (pts : Fin m → List Bool)
    (hlk0 : st.val.1 (pts π) = none)
    (h1 : ∀ i ∈ (List.range (m - 1 - π.val)).map (π.val + 1 + ·),
      (aosTblInsert st (pts π) (hs π)).val.1
        (pts ⟨i % m, Nat.mod_lt _ (NeZero.pos m)⟩) = none)
    (hnd1 : (((List.range (m - 1 - π.val)).map (π.val + 1 + ·)).map
      fun i => pts ⟨i % m, Nat.mod_lt _ (NeZero.pos m)⟩).Nodup) :
    let tailIdxs := (List.range (m - 1 - π.val)).map (π.val + 1 + ·)
    let headIdxs := (List.range π.val).map (0 + ·)
    let st1 := tailIdxs.foldl (fun s i =>
      aosTblInsert s (pts ⟨i % m, Nat.mod_lt _ (NeZero.pos m)⟩)
        (hs ⟨i % m, Nat.mod_lt _ (NeZero.pos m)⟩)) (aosTblInsert st (pts π) (hs π))
    ((∀ i ∈ headIdxs, st1.val.1 (pts ⟨i % m, Nat.mod_lt _ (NeZero.pos m)⟩) = none) ∧
        (headIdxs.map fun i => pts ⟨i % m, Nat.mod_lt _ (NeZero.pos m)⟩).Nodup) ↔
      aosSimBad st pts = false := by
  intro tailIdxs headIdxs st1
  have hperm := ((aosDetPack_rotIdxs_perm π).map pts).nodup_iff
  have hfr : (List.finRange m).map pts = List.ofFn pts :=
    List.ext_getElem (by simp) fun i hi _ => by simp
  rw [hfr] at hperm
  have hst1_none : ∀ j, st1.val.1 (pts ⟨j % m, Nat.mod_lt _ (NeZero.pos m)⟩) = none ↔
      (st.val.1 (pts ⟨j % m, Nat.mod_lt _ (NeZero.pos m)⟩) = none ∧
        pts π ≠ pts ⟨j % m, Nat.mod_lt _ (NeZero.pos m)⟩) ∧
        pts ⟨j % m, Nat.mod_lt _ (NeZero.pos m)⟩ ∉
          tailIdxs.map (fun i => pts ⟨i % m, Nat.mod_lt _ (NeZero.pos m)⟩) := fun j => by
    dsimp only [st1]
    rw [aosTblInsert_foldl_lookup_none (f := fun i => (pts ⟨i % m, Nat.mod_lt _ (NeZero.pos m)⟩,
      hs ⟨i % m, Nat.mod_lt _ (NeZero.pos m)⟩)), aosTblInsert_ne_lookup_none]
  have hpermNodup : (List.ofFn pts).Nodup ↔
      pts π ∉ (tailIdxs.map fun i => pts ⟨i % m, Nat.mod_lt _ (NeZero.pos m)⟩) ++
        (headIdxs.map fun i => pts ⟨i % m, Nat.mod_lt _ (NeZero.pos m)⟩) ∧
      (tailIdxs.map fun i => pts ⟨i % m, Nat.mod_lt _ (NeZero.pos m)⟩).Nodup ∧
      (headIdxs.map fun i => pts ⟨i % m, Nat.mod_lt _ (NeZero.pos m)⟩).Nodup ∧
      ∀ a ∈ tailIdxs.map (fun i => pts ⟨i % m, Nat.mod_lt _ (NeZero.pos m)⟩),
        ∀ b ∈ headIdxs.map (fun i => pts ⟨i % m, Nat.mod_lt _ (NeZero.pos m)⟩), a ≠ b := by
    rw [← hperm]
    simp only [tailIdxs, headIdxs, List.map_cons, List.nodup_cons, List.map_append,
      List.nodup_append, List.map_map, Function.comp_def]
  rw [aosDetPack_badS_iff, ← List.nodup_ofFn, hpermNodup]
  constructor
  · rintro ⟨hnone, hnd2⟩
    refine ⟨fun i => ?_, ?_, hnd1, hnd2, ?_⟩
    · have hfin : (⟨i.val % m, Nat.mod_lt _ (NeZero.pos m)⟩ : Fin m) = i :=
        Fin.ext (Nat.mod_eq_of_lt i.isLt)
      by_cases hiπ : i = π
      · subst hiπ; exact hlk0
      · have hmem : i.val ∈ tailIdxs ∨ i.val ∈ headIdxs := by
          simp only [tailIdxs, headIdxs, List.mem_map, List.mem_range]
          rcases lt_trichotomy i.val π.val with h | h | h
          · exact Or.inr ⟨i.val, h, Nat.zero_add _⟩
          · exact absurd (Fin.ext h) hiπ
          · exact Or.inl ⟨i.val - π.val - 1, by omega, by omega⟩
        rcases hmem with ht | hh
        · rw [← hfin]; exact (aosTblInsert_ne_lookup_none st (pts π) _ (hs π)).mp (h1 i.val ht) |>.1
        · rw [← hfin]; exact ((hst1_none i.val).mp (hnone i.val hh)).1.1
    · simp only [List.mem_append, List.mem_map]
      rintro (⟨k, hk, heq⟩ | ⟨k, hk, heq⟩)
      · exact ((aosTblInsert_ne_lookup_none st (pts π) _ (hs π)).mp (h1 k hk)).2 heq.symm
      · exact ((hst1_none k).mp (hnone k hk)).1.2 heq.symm
    · intro a ha b hb heq
      rcases List.mem_map.mp hb with ⟨j, hj, rfl⟩
      exact ((hst1_none j).mp (hnone j hj)).2 (heq ▸ ha)
  · rintro ⟨hall, hpiMem, -, hnd2', hdisj⟩
    simp only [List.mem_append, List.mem_map, not_or, not_exists, not_and] at hpiMem
    refine ⟨fun j hj => (hst1_none j).mpr ⟨⟨hall _, fun heq => hpiMem.2 j hj heq.symm⟩, ?_⟩,
      hnd2'⟩
    intro hmem
    exact hdisj _ hmem _ (List.mem_map.mpr ⟨j, hj, rfl⟩) rfl

private lemma aosDetPack_bad_of_fail1 {d : F.Desc} {w m : ℕ} [NeZero m]
    (ringElems : Fin m → F.Carrier d) (msg : List Bool) (π : Fin m) (st : AOSTblState w)
    (hs : Fin m → BitString w) (ss : Fin m → ZMod (F.order d))
    (hfail : ¬(∀ i ∈ (List.range (m - 1 - π.val)).map (π.val + 1 + ·),
      (aosTblInsert st (aosSimPt F d (List.ofFn fun j => F.encode d (ringElems j))
          ringElems msg hs ss π) (hs π)).val.1
        (aosSimPt F d (List.ofFn fun j => F.encode d (ringElems j))
          ringElems msg hs ss ⟨i % m, Nat.mod_lt _ (NeZero.pos m)⟩) = none) ∨
      ¬(((List.range (m - 1 - π.val)).map (π.val + 1 + ·)).map fun i =>
        aosSimPt F d (List.ofFn fun j => F.encode d (ringElems j))
          ringElems msg hs ss ⟨i % m, Nat.mod_lt _ (NeZero.pos m)⟩).Nodup) :
    aosSimBad st (aosSimPt F d (List.ofFn fun j => F.encode d (ringElems j))
      ringElems msg hs ss) = true := by
  let ringW := List.ofFn fun j => F.encode d (ringElems j)
  let pts := aosSimPt F d ringW ringElems msg hs ss
  let tailIdxs := (List.range (m - 1 - π.val)).map (π.val + 1 + ·)
  by_contra hbf
  have hspec := (aosDetPack_badS_iff st pts).mp (Bool.eq_false_of_not_eq_true hbf)
  have h1 : ∀ i ∈ tailIdxs, (aosTblInsert st (pts π) (hs π)).val.1
      (pts ⟨i % m, Nat.mod_lt _ (NeZero.pos m)⟩) = none := fun i hi => by
    rw [aosTblInsert_ne_lookup_none]
    refine ⟨hspec.1 _, fun heq => ?_⟩
    have him : i < m := by simp only [tailIdxs, List.mem_map, List.mem_range] at hi; omega
    have hfin : (⟨i % m, Nat.mod_lt _ (NeZero.pos m)⟩ : Fin m) = π := hspec.2 heq.symm
    have hv : i % m = π.val := congrArg Fin.val hfin
    rw [Nat.mod_eq_of_lt him] at hv
    simp only [tailIdxs, List.mem_map, List.mem_range] at hi; omega
  have hnd : (tailIdxs.map fun i => pts ⟨i % m, Nat.mod_lt _ (NeZero.pos m)⟩).Nodup := by
    have hperm := ((aosDetPack_rotIdxs_perm π).map pts).nodup_iff.mpr
      ((List.nodup_finRange m).map hspec.2)
    simp only [List.map_cons, List.nodup_cons, List.map_append, List.nodup_append] at hperm
    simpa only [tailIdxs, List.map_map, Function.comp_def] using hperm.2.1
  rcases hfail with hf | hf <;> exact hf (by first | exact h1 | exact hnd)

private lemma aosDetPack_resps_eq {d : F.Desc} {w m : ℕ} [NeZero m]
    (_ringElems : Fin m → F.Carrier d) (sks : Fin m → ZMod (F.order d))
    (π : Fin m) (hs : Fin m → BitString w) (sUnused : ZMod (F.order d))
    (ss : Fin m → ZMod (F.order d)) :
    let skWords := List.ofFn fun i => F.encScalar d (sks i)
    let cPi := aosSimChallengeIn F d hs π
    let r : ZMod (F.order d) := ss π - cPi * sks π
    let resps0 := List.ofFn fun i : Fin m => (Function.update ss π sUnused i).val.bits
    let sPi := F.schnorrRespondBits (d, skWords.getD π.val [], r.val.bits,
      List.ofFn (hs ⟨(π.val + m - 1) % m, Nat.mod_lt _ (NeZero.pos m)⟩))
    let resps := resps0.zipIdx.map fun (s, i) => if i == π.val then sPi else s
    resps = List.ofFn fun i => F.encScalar d (ss i) := by
  intro skWords cPi r resps0 sPi resps
  refine List.ext_getElem (by simp [resps, resps0]) fun i hi1 _ => ?_
  have him : i < m := by simpa [resps, resps0] using hi1
  simp only [resps, List.getElem_map, List.getElem_zipIdx, List.getElem_ofFn, zero_add]
  by_cases hip : i = π.val
  · subst hip
    simp only [beq_self_eq_true, ↓reduceIte, sPi, skWords, List.getD_eq_getElem?_getD,
      List.getElem?_ofFn, π.isLt, ↓reduceDIte, Option.getD_some,
      PrimeOrderGroupFamily.schnorrRespondBits, PrimeOrderGroupFamily.encScalar,
      Function.Embedding.coeFn_mk, encNat_apply, ofBits_bits]
    congr 1; rw [← ZMod.val_natCast (n := F.order d)]
    simp [r, cPi, aosSimChallengeIn]
  · simp only [beq_false_of_ne hip, Bool.false_eq_true, ↓reduceIte, resps0, List.getElem_ofFn,
      Function.update_of_ne (show (⟨i, him⟩ : Fin m) ≠ π from fun h => hip (congrArg Fin.val h)),
      PrimeOrderGroupFamily.encScalar, Function.Embedding.coeFn_mk, encNat_apply]

private lemma aosDetPack_eq_simPack_good_core {d : F.Desc} {w m : ℕ} [NeZero m]
    (ringElems : Fin m → F.Carrier d) (sks : Fin m → ZMod (F.order d))
    (msg : List Bool) (π : Fin m) (st : AOSTblState w) (hs : Fin m → BitString w)
    (sUnused : ZMod (F.order d)) (ss : Fin m → ZMod (F.order d))
    (c1 c2 : List Bool) (st1 st2 : AOSTblState w)
    (hc1 : c1 = List.ofFn (hs ⟨m - 1, Nat.sub_lt (NeZero.pos m) Nat.zero_lt_one⟩))
    (hc2 : c2 = List.ofFn (hs ⟨(π.val + m - 1) % m, Nat.mod_lt _ (NeZero.pos m)⟩))
    (hst1 : st1 = ((List.range (m - 1 - π.val)).map (π.val + 1 + ·)).foldl (fun s i =>
      aosTblInsert s (aosSimPt F d (List.ofFn fun j => F.encode d (ringElems j)) ringElems msg hs
        ss ⟨i % m, Nat.mod_lt _ (NeZero.pos m)⟩) (hs ⟨i % m, Nat.mod_lt _ (NeZero.pos m)⟩))
      (aosTblInsert st (aosSimPt F d (List.ofFn fun j => F.encode d (ringElems j)) ringElems msg hs
        ss π) (hs π)))
    (hst2 : st2 = ((List.range π.val).map (0 + ·)).foldl (fun s i =>
      aosTblInsert s (aosSimPt F d (List.ofFn fun j => F.encode d (ringElems j)) ringElems msg hs
        ss ⟨i % m, Nat.mod_lt _ (NeZero.pos m)⟩) (hs ⟨i % m, Nat.mod_lt _ (NeZero.pos m)⟩)) st1)
    (hinj : Function.Injective
      (aosSimPt F d (List.ofFn fun j => F.encode d (ringElems j)) ringElems msg hs ss)) :
    let skWords := List.ofFn fun i => F.encScalar d (sks i)
    let r : ZMod (F.order d) := ss π - aosSimChallengeIn F d hs π * sks π
    let ss0 := Function.update ss π sUnused
    let resps0 := List.ofFn fun i : Fin m => (ss0 i).val.bits
    let sPi := F.schnorrRespondBits (d, skWords.getD π.val [], r.val.bits, c2)
    let resps := resps0.zipIdx.map fun (s, i) => if i == π.val then sPi else s
    (encAOSRingSigWord ⟨c1, resps⟩, st2) =
      (encAOSRingSigWord ⟨List.ofFn (hs ⟨m - 1, Nat.sub_lt (NeZero.pos m) Nat.zero_lt_one⟩),
        List.ofFn fun i => F.encScalar d (ss i)⟩,
        (List.finRange m).foldl (fun s i => aosTblInsert s
          (aosSimPt F d (List.ofFn fun j => F.encode d (ringElems j)) ringElems msg hs ss i)
          (hs i)) st) := by
  intro skWords r ss0 resps0 sPi resps
  have hresps_eq : resps = List.ofFn fun i : Fin m => F.encScalar d (ss i) := by
    dsimp only [resps, sPi]; rw [hc2]; exact aosDetPack_resps_eq F ringElems sks π hs sUnused ss
  have hst_eq : st2 = (List.finRange m).foldl (fun s i => aosTblInsert s
      (aosSimPt F d (List.ofFn fun j => F.encode d (ringElems j)) ringElems msg hs ss i)
      (hs i)) st := by
    rw [hst2, hst1]
    have hnd : ((List.finRange m).map (aosSimPt F d
        (List.ofFn fun j => F.encode d (ringElems j)) ringElems msg hs ss)).Nodup := by
      have hfr : (List.finRange m).map (aosSimPt F d
            (List.ofFn fun j => F.encode d (ringElems j)) ringElems msg hs ss) =
          List.ofFn (aosSimPt F d
            (List.ofFn fun j => F.encode d (ringElems j)) ringElems msg hs ss) :=
        List.ext_getElem (by simp) fun i hi _ => by simp
      rw [hfr]; exact List.nodup_ofFn.mpr hinj
    have hperm := (aosDetPack_rotIdxs_perm π).symm
    have hfr : (List.finRange m).map
        (aosSimPt F d (List.ofFn fun j => F.encode d (ringElems j)) ringElems msg hs ss) =
        List.ofFn
          (aosSimPt F d (List.ofFn fun j => F.encode d (ringElems j)) ringElems msg hs ss) :=
      List.ext_getElem (by simp) fun i hi _ => by simp
    have hndRot : ((π :: ((List.range (m - 1 - π.val)).map (π.val + 1 + ·) ++
        (List.range π.val).map (0 + ·)).map fun i =>
          (⟨i % m, Nat.mod_lt _ (NeZero.pos m)⟩ : Fin m)).map
        (aosSimPt F d (List.ofFn fun j => F.encode d (ringElems j)) ringElems msg hs ss)).Nodup :=
      (hperm.map _).nodup_iff.mp (hfr ▸ hnd)
    simpa [List.foldl_cons, List.foldl_append, List.foldl_map] using
      (aosTblInsert_foldl_perm (fun i : Fin m =>
        (aosSimPt F d (List.ofFn fun j => F.encode d (ringElems j)) ringElems msg hs ss i, hs i))
        hperm hnd st).symm
  exact Prod.ext (congrArg encAOSRingSigWord (by simp [hc1, hresps_eq])) hst_eq

private lemma aosDetPack_eq_simPack_good_branch {d : F.Desc} {w m : ℕ} [NeZero m]
    (ringElems : Fin m → F.Carrier d) (sks : Fin m → ZMod (F.order d))
    (msg : List Bool) (π : Fin m) (st : AOSTblState w) (hs : Fin m → BitString w)
    (sUnused : ZMod (F.order d)) (ss : Fin m → ZMod (F.order d))
    (hresps_ne : ∀ i, i ∈ (List.range π.val).map (0 + ·) →
      (List.ofFn fun j : Fin m => (Function.update ss π sUnused j).val.bits).getD i [] =
        (ss ⟨i % m, Nat.mod_lt _ (NeZero.pos m)⟩).val.bits)
    (r1 : List Bool × AOSTblState w × Bool)
    (r2 : List Bool × AOSTblState w × Bool)
    (hlk0' : st.val.1 (aosSimPt F d (List.ofFn fun i => F.encode d (ringElems i))
      ringElems msg hs ss π) = none)
    (h1b : r1.2.2 = false)
    (h1spec : (∀ i ∈ (List.range (m - 1 - π.val)).map (π.val + 1 + ·),
        (aosTblInsert st (aosSimPt F d (List.ofFn fun j => F.encode d (ringElems j))
          ringElems msg hs ss π) (hs π)).val.1
          (aosSimPt F d (List.ofFn fun j => F.encode d (ringElems j))
            ringElems msg hs ss ⟨i % m, Nat.mod_lt _ (NeZero.pos m)⟩) = none) ∧
      (((List.range (m - 1 - π.val)).map (π.val + 1 + ·)).map fun i =>
        aosSimPt F d (List.ofFn fun j => F.encode d (ringElems j))
          ringElems msg hs ss ⟨i % m, Nat.mod_lt _ (NeZero.pos m)⟩).Nodup)
    (hc1 : r1.1 = List.ofFn (hs ⟨m - 1, Nat.sub_lt (NeZero.pos m) Nat.zero_lt_one⟩))
    (hst1 : r1.2.1 = ((List.range (m - 1 - π.val)).map (π.val + 1 + ·)).foldl
      (fun s i => aosTblInsert s (aosSimPt F d (List.ofFn fun j => F.encode d (ringElems j))
        ringElems msg hs ss ⟨i % m, Nat.mod_lt _ (NeZero.pos m)⟩)
        (hs ⟨i % m, Nat.mod_lt _ (NeZero.pos m)⟩))
      (aosTblInsert st (aosSimPt F d (List.ofFn fun j => F.encode d (ringElems j))
        ringElems msg hs ss π) (hs π)))
    (hr2_eq : r2 = aosWalkPtsDet
      (aosChainStepFns F d (List.ofFn fun i => F.encode d (ringElems i)) msg
        (List.ofFn fun i : Fin m => (Function.update ss π sUnused i).val.bits)
        ((List.range π.val).map (0 + ·)))
      (((List.range π.val).map (0 + ·)).map fun i => hs ⟨i % m, Nat.mod_lt _ (NeZero.pos m)⟩)
      r1.1 r1.2) :
    let ringW := List.ofFn fun i => F.encode d (ringElems i)
    let skWords := List.ofFn fun i => F.encScalar d (sks i)
    let cPi := aosSimChallengeIn F d hs π
    let r : ZMod (F.order d) := ss π - cPi * sks π
    let resps0 := List.ofFn fun i : Fin m => (Function.update ss π sUnused i).val.bits
    let sPi := F.schnorrRespondBits (d, skWords.getD π.val [], r.val.bits, r2.1)
    let sigI := encAOSRingSigWord
      ⟨r1.1, resps0.zipIdx.map fun (s, i) => if i == π.val then sPi else s⟩
    let pts := aosSimPt F d ringW ringElems msg hs ss
    let stS := (List.finRange m).foldl (fun s i => aosTblInsert s (pts i) (hs i)) st
    let sigS := encAOSRingSigWord
      ⟨List.ofFn (hs ⟨m - 1, Nat.sub_lt (NeZero.pos m) Nat.zero_lt_one⟩),
        List.ofFn fun i => F.encScalar d (ss i)⟩
    (r2.2.2 = false → (sigI, r2.2.1) = (sigS, stS)) ∧ (r2.2.2 = aosSimBad st pts) := by
  have : NeZero (F.order d) := ⟨(F.prime_order d).ne_zero⟩
  have hmPos := NeZero.pos m
  let ringW := List.ofFn fun i => F.encode d (ringElems i)
  let resps0 := List.ofFn fun i : Fin m => (Function.update ss π sUnused i).val.bits
  let headIdxs := (List.range π.val).map (0 + ·)
  let pts := aosSimPt F d ringW ringElems msg hs ss
  have hmodC : (0 + m - 1) % m = m - 1 := by rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
  have hmodD : (0 + π.val + m - 1) % m = (π.val + m - 1) % m := by rw [Nat.zero_add]
  have hmodM1 : (m - 1) % m = m - 1 := Nat.mod_eq_of_lt (Nat.sub_lt hmPos Nat.zero_lt_one)
  have hsp2 := aosWalkPtsDet_chain_spec F d ringW ringElems rfl msg hs ss resps0
    π.val 0 (by simp) hresps_ne r1.2.1
  have hsp2' :
      (r2.2.2 = false ↔
        (∀ i ∈ headIdxs, r1.2.1.val.1 (pts ⟨i % m, Nat.mod_lt _ hmPos⟩) = none) ∧
        (headIdxs.map fun i => pts ⟨i % m, Nat.mod_lt _ hmPos⟩).Nodup) ∧
      (r2.2.2 = false →
        r2.1 = List.ofFn (hs ⟨(π.val + m - 1) % m, Nat.mod_lt _ hmPos⟩) ∧
        r2.2.1 = headIdxs.foldl (fun s i => aosTblInsert s
          (pts ⟨i % m, Nat.mod_lt _ hmPos⟩) (hs ⟨i % m, Nat.mod_lt _ hmPos⟩)) r1.2.1) := by
    obtain ⟨st1, b1, hr1_pair⟩ : ∃ st1 b1, r1.2 = (st1, b1) := ⟨r1.2.1, r1.2.2, rfl⟩
    have hb1 : b1 = false := by rw [← h1b, hr1_pair]
    subst hb1
    simpa only [hr2_eq, headIdxs, List.map_map, Function.comp_def, Nat.zero_add,
      hc1, hmodC, hmodD, hmodM1, hr1_pair, List.mem_map, List.mem_range,
      forall_exists_index, and_imp, forall_apply_eq_imp_iff₂] using hsp2
  have hgood : r2.2.2 = false ↔ aosSimBad st pts = false :=
    hsp2'.1.trans (hst1 ▸ aosDetPack_good_iff π st hs pts hlk0' h1spec.1 h1spec.2)
  refine ⟨fun hr2 => ?_, Bool.eq_iff_iff.mpr (by simpa using hgood)⟩
  obtain ⟨hc2, hst2⟩ := hsp2'.2 hr2
  exact aosDetPack_eq_simPack_good_core F ringElems sks msg π st hs sUnused ss
    r1.1 r2.1 r1.2.1 r2.2.1 hc1 hc2 hst1 hst2 ((aosDetPack_badS_iff st pts).mp (hgood.mp hr2)).2

private lemma aosDetPack_eq_simPack_hr1 {d : F.Desc} {w m : ℕ} [NeZero m]
    (ringElems : Fin m → F.Carrier d) (sks : Fin m → ZMod (F.order d))
    (hkeys : ∀ i, ringElems i = sks i • F.generator d)
    (msg : List Bool) (π : Fin m) (st : AOSTblState w)
    (hs : Fin m → BitString w) (sUnused : ZMod (F.order d)) (ss : Fin m → ZMod (F.order d)) :
    let ringW := List.ofFn fun i => F.encode d (ringElems i)
    let cPi := aosSimChallengeIn F d hs π
    let r : ZMod (F.order d) := ss π - cPi * sks π
    let ss0 : Fin m → ZMod (F.order d) := Function.update ss π sUnused
    let resps0 := List.ofFn fun i : Fin m => (ss0 i).val.bits
    let pt0 := encRingHashInput ⟨ringW, msg, F.schnorrCommitBits (d, r.val.bits)⟩
    let tailIdxs := (List.range (m - 1 - π.val)).map (π.val + 1 + ·)
    let headIdxs := (List.range π.val).map (0 + ·)
    let fs₁ := (fun _ => pt0) :: aosChainStepFns F d ringW msg resps0 tailIdxs
    let fs₂ := aosChainStepFns F d ringW msg resps0 headIdxs
    let hVec : Fin (fs₁.length + fs₂.length) → BitString w :=
      fun t => hs (aosRotEquiv π ⟨t.val, by
        have ht := t.isLt; have := π.isLt
        simp only [fs₁, fs₂, tailIdxs, headIdxs, aosChainStepFns, List.length_cons,
          List.length_map, List.length_range] at ht
        omega⟩)
    let r1 := aosWalkPtsDet fs₁ ((List.ofFn hVec).take fs₁.length) [] (st, false)
    let r2 := aosWalkPtsDet fs₂ ((List.ofFn hVec).drop fs₁.length) r1.1 r1.2
    let pts := aosSimPt F d ringW ringElems msg hs ss
    (r1 = if (st.val.1 (pts π)).isSome then
        aosWalkPtsDet (aosChainStepFns F d ringW msg resps0 tailIdxs)
          (tailIdxs.map fun i => hs ⟨i % m, Nat.mod_lt _ (NeZero.pos m)⟩)
          (List.ofFn (hs π)) (st, true)
      else aosWalkPtsDet (aosChainStepFns F d ringW msg resps0 tailIdxs)
        (tailIdxs.map fun i => hs ⟨i % m, Nat.mod_lt _ (NeZero.pos m)⟩) (List.ofFn (hs π))
        (aosTblInsert st (pts π) (hs π), false)) ∧
    (r2 = aosWalkPtsDet fs₂
      (headIdxs.map fun i => hs ⟨i % m, Nat.mod_lt _ (NeZero.pos m)⟩) r1.1 r1.2) := by
  intro ringW cPi r ss0 resps0 pt0 tailIdxs headIdxs fs₁ fs₂ hVec r1 r2 pts
  have : NeZero (F.order d) := ⟨(F.prime_order d).ne_zero⟩
  have hpt0 : pt0 = pts π := by
    have hc : F.schnorrCommitBits (d, r.val.bits) = F.encode d (r • F.generator d) := by
      simpa [PrimeOrderGroupFamily.encScalar] using F.schnorrCommitBits_encScalar d r
    simp only [pt0, pts, aosSimPt, hc, hkeys π]; congr 2; congr 1
    dsimp only [r]; rw [sub_smul, mul_smul]
  have htd := aosRotEquiv_take_drop π hs
  have hlen1 : fs₁.length = 1 + (m - 1 - π.val) := by
    simp only [fs₁, tailIdxs, aosChainStepFns, List.length_cons, List.length_map, List.length_range]
    omega
  have hvecEq : List.ofFn hVec =
      List.ofFn (fun t : Fin ((1 + (m - 1 - π.val)) + π.val) =>
        hs (aosRotEquiv π ⟨t.val, by omega⟩)) :=
    List.ext_getElem (by
        simp only [List.length_ofFn, fs₁, fs₂, tailIdxs, headIdxs, aosChainStepFns,
          List.length_cons, List.length_map, List.length_range]
        omega)
      fun i hi1 hi2 => by simp [hVec]
  refine ⟨?_, by dsimp only [r2]; rw [hvecEq, hlen1, htd.2]⟩
  dsimp only [r1, fs₁]
  rw [hvecEq, hlen1, htd.1, aosWalkPtsDet, hpt0]
  cases h : (st.val.1 (pts π)).isSome <;> simp [h, tailIdxs]

private lemma aosDetPack_hsp1 {d : F.Desc} {w m : ℕ} [NeZero m]
    (ringElems : Fin m → F.Carrier d) (msg : List Bool) (π : Fin m)
    (st : AOSTblState w) (hs : Fin m → BitString w) (sUnused : ZMod (F.order d))
    (ss : Fin m → ZMod (F.order d))
    (hresps_ne : ∀ i, i ∈ (List.range (m - 1 - π.val)).map (π.val + 1 + ·) →
      (List.ofFn fun j : Fin m => (Function.update ss π sUnused j).val.bits).getD i [] =
        (ss ⟨i % m, Nat.mod_lt _ (NeZero.pos m)⟩).val.bits) :
    let ringW := List.ofFn fun i => F.encode d (ringElems i)
    let resps0 := List.ofFn fun j : Fin m => (Function.update ss π sUnused j).val.bits
    let tailIdxs := (List.range (m - 1 - π.val)).map (π.val + 1 + ·)
    let pts := aosSimPt F d ringW ringElems msg hs ss
    let r1 := aosWalkPtsDet (aosChainStepFns F d ringW msg resps0 tailIdxs)
      (tailIdxs.map fun i => hs ⟨i % m, Nat.mod_lt _ (NeZero.pos m)⟩) (List.ofFn (hs π))
      (aosTblInsert st (pts π) (hs π), false)
    (r1.2.2 = false ↔
      (∀ i ∈ tailIdxs, (aosTblInsert st (pts π) (hs π)).val.1
        (pts ⟨i % m, Nat.mod_lt _ (NeZero.pos m)⟩) = none) ∧
      (tailIdxs.map fun i => pts ⟨i % m, Nat.mod_lt _ (NeZero.pos m)⟩).Nodup) ∧
    (r1.2.2 = false →
      r1.1 = List.ofFn (hs ⟨m - 1, Nat.sub_lt (NeZero.pos m) Nat.zero_lt_one⟩) ∧
      r1.2.1 = tailIdxs.foldl (fun s i => aosTblInsert s
        (pts ⟨i % m, Nat.mod_lt _ (NeZero.pos m)⟩) (hs ⟨i % m, Nat.mod_lt _ (NeZero.pos m)⟩))
        (aosTblInsert st (pts π) (hs π))) := by
  intro ringW resps0 tailIdxs pts r1
  have hmPos := NeZero.pos m; have hpLt := π.isLt
  have hmodA : (π.val + 1 + (m - 1 - π.val) + m - 1) % m = m - 1 := by
    rw [show π.val + 1 + (m - 1 - π.val) + m - 1 = m + (m - 1) by omega,
      Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  have hmodB : (π.val + 1 + m - 1) % m = π.val := by
    rw [show π.val + 1 + m - 1 = m + π.val by omega, Nat.add_mod_left, Nat.mod_eq_of_lt hpLt]
  have hsp1 := aosWalkPtsDet_chain_spec F d ringW ringElems rfl msg hs ss resps0
    (m - 1 - π.val) (π.val + 1) (by omega) hresps_ne (aosTblInsert st (pts π) (hs π))
  simpa only [r1, tailIdxs, List.map_map, Function.comp_def, Nat.mod_eq_of_lt hpLt,
    hmodA, hmodB, List.mem_map, List.mem_range, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂] using hsp1

private lemma aosDetPack_eq_simPack {d : F.Desc} {w m : ℕ} [NeZero m]
    (ringElems : Fin m → F.Carrier d) (sks : Fin m → ZMod (F.order d))
    (hkeys : ∀ i, ringElems i = sks i • F.generator d)
    (msg : List Bool) (π : Fin m) (st : AOSTblState w)
    (hs : Fin m → BitString w) (sUnused : ZMod (F.order d)) (ss : Fin m → ZMod (F.order d)) :
    let ringW := List.ofFn fun i => F.encode d (ringElems i)
    let skWords := List.ofFn fun i => F.encScalar d (sks i)
    let cPi := aosSimChallengeIn F d hs π
    let r : ZMod (F.order d) := ss π - cPi * sks π
    let ss0 : Fin m → ZMod (F.order d) := Function.update ss π sUnused
    let resps0 := List.ofFn fun i : Fin m => (ss0 i).val.bits
    let pt0 := encRingHashInput ⟨ringW, msg, F.schnorrCommitBits (d, r.val.bits)⟩
    let tailIdxs := (List.range (m - 1 - π.val)).map (π.val + 1 + ·)
    let headIdxs := (List.range π.val).map (0 + ·)
    let fs₁ := (fun _ => pt0) :: aosChainStepFns F d ringW msg resps0 tailIdxs
    let fs₂ := aosChainStepFns F d ringW msg resps0 headIdxs
    let hVec : Fin (fs₁.length + fs₂.length) → BitString w :=
      fun t => hs (aosRotEquiv π ⟨t.val, by
        have ht := t.isLt; have := π.isLt
        simp only [fs₁, fs₂, tailIdxs, headIdxs, aosChainStepFns, List.length_cons,
          List.length_map, List.length_range] at ht
        omega⟩)
    let r1 := aosWalkPtsDet fs₁ ((List.ofFn hVec).take fs₁.length) [] (st, false)
    let r2 := aosWalkPtsDet fs₂ ((List.ofFn hVec).drop fs₁.length) r1.1 r1.2
    let sPi := F.schnorrRespondBits (d, skWords.getD π.val [], r.val.bits, r2.1)
    let resps := resps0.zipIdx.map fun (s, i) => if i == π.val then sPi else s
    let sigI := encAOSRingSigWord ⟨r1.1, resps⟩
    let pts := aosSimPt F d ringW ringElems msg hs ss
    let badS := aosSimBad st pts
    let stS := (List.finRange m).foldl (fun s i => aosTblInsert s (pts i) (hs i)) st
    let c0S := List.ofFn (hs ⟨m - 1, Nat.sub_lt (NeZero.pos m) Nat.zero_lt_one⟩)
    let sigS := encAOSRingSigWord ⟨c0S, List.ofFn fun i => F.encScalar d (ss i)⟩
    (r2.2.2 = false → (sigI, r2.2.1) = (sigS, stS)) ∧ (r2.2.2 = badS) := by
  intro ringW skWords cPi r ss0 resps0 pt0 tailIdxs headIdxs fs₁ fs₂ hVec r1 r2 sPi resps
    sigI pts badS stS c0S sigS
  have : NeZero (F.order d) := ⟨(F.prime_order d).ne_zero⟩
  have hresps_ne : ∀ i, i ∈ tailIdxs ∨ i ∈ headIdxs →
      resps0.getD i [] = (ss ⟨i % m, Nat.mod_lt _ (NeZero.pos m)⟩).val.bits := fun i hi => by
    have him : i < m := by
      rcases hi with h | h <;>
        simp only [tailIdxs, headIdxs, List.mem_map, List.mem_range] at h <;> omega
    have hne : (⟨i, him⟩ : Fin m) ≠ π := fun heq => by
      have hv : i = π.val := congrArg Fin.val heq
      rcases hi with h | h <;>
        simp only [tailIdxs, headIdxs, List.mem_map, List.mem_range] at h <;> omega
    simp only [resps0, List.getD_eq_getElem?_getD, List.getElem?_ofFn, him, ↓reduceDIte,
      Option.getD_some, ss0, Function.update_of_ne hne]
    exact congrArg (fun k => (ss k).val.bits) (Fin.ext (by simp [Nat.mod_eq_of_lt him]))
  obtain ⟨hr1_eq, hr2_eq⟩ := aosDetPack_eq_simPack_hr1 F ringElems sks hkeys msg π st hs sUnused ss
  have hr1_eq' : r1 = if (st.val.1 (pts π)).isSome then
      aosWalkPtsDet (aosChainStepFns F d ringW msg resps0 tailIdxs)
        (tailIdxs.map fun i => hs ⟨i % m, Nat.mod_lt _ (NeZero.pos m)⟩)
        (List.ofFn (hs π)) (st, true)
    else aosWalkPtsDet (aosChainStepFns F d ringW msg resps0 tailIdxs)
      (tailIdxs.map fun i => hs ⟨i % m, Nat.mod_lt _ (NeZero.pos m)⟩) (List.ofFn (hs π))
      (aosTblInsert st (pts π) (hs π), false) := hr1_eq
  have hr2_eq' : r2 = aosWalkPtsDet fs₂
      (headIdxs.map fun i => hs ⟨i % m, Nat.mod_lt _ (NeZero.pos m)⟩) r1.1 r1.2 := hr2_eq
  cases hlk0 : (st.val.1 (pts π)).isSome
  · have hlk0' : st.val.1 (pts π) = none := by cases h : st.val.1 (pts π) <;> simp_all
    have hr1_val : r1 = aosWalkPtsDet (aosChainStepFns F d ringW msg resps0 tailIdxs)
        (tailIdxs.map fun i => hs ⟨i % m, Nat.mod_lt _ (NeZero.pos m)⟩) (List.ofFn (hs π))
        (aosTblInsert st (pts π) (hs π), false) := by
      rw [hr1_eq', hlk0, ite_eq_right_of_eq_false _ _ (by simp)]
    have hsp1' := aosDetPack_hsp1 F ringElems msg π st hs sUnused ss
      (fun i hi => hresps_ne i (Or.inl hi))
    dsimp only at hsp1'; rw [← hr1_val] at hsp1'
    by_cases h1b : r1.2.2 = false
    · have h1spec := hsp1'.1.mp h1b; obtain ⟨hc1, hst1⟩ := hsp1'.2 h1b
      exact aosDetPack_eq_simPack_good_branch F ringElems sks msg π st hs sUnused ss
        (fun i hi => hresps_ne i (Or.inr hi)) r1 r2 hlk0' h1b h1spec hc1 hst1 hr2_eq'
    · have hr1p : r1.2 = (r1.2.1, true) := Prod.ext rfl (Bool.eq_true_of_not_eq_false h1b)
      have hr2t : r2.2.2 = true := by
        dsimp only [r2]; rw [hr1p]
        exact aosWalkPtsDet_bad_absorb fs₂ (List.drop fs₁.length (List.ofFn hVec)) r1.1 r1.2.1
      have hbadS : badS = true := aosDetPack_bad_of_fail1 F ringElems msg π st hs ss
        (not_and_or.mp fun h => h1b (hsp1'.1.mpr h))
      exact ⟨fun h => absurd h (by simp [hr2t]), hr2t.trans hbadS.symm⟩
  · have hr1t : r1.2.2 = true := by
      rw [hr1_eq', hlk0, ite_eq_left_of_eq_true _ _ (by simp)]
      exact aosWalkPtsDet_bad_absorb _ _ _ st
    have hr1p : r1.2 = (r1.2.1, true) := Prod.ext rfl hr1t
    have hr2t : r2.2.2 = true := by
      dsimp only [r2]; rw [hr1p]
      exact aosWalkPtsDet_bad_absorb fs₂ (List.drop fs₁.length (List.ofFn hVec)) r1.1 r1.2.1
    exact ⟨fun h => absurd h (by simp [hr2t]),
      hr2t.trans (Eq.symm (by
        simp only [badS, aosSimBad, Bool.or_eq_true, decide_eq_true_eq]
        exact Or.inl ⟨π, hlk0⟩))⟩

private lemma pmf_map_apply_tsum {α β : Type*} [DecidableEq β] (p : PMF α) (f : α → β) (y : β) :
    (p.map f) y = ∑' x : α, p x * if f x = y then 1 else 0 := by
  rw [PMF.map_apply]
  refine tsum_congr fun x => ?_
  by_cases h : f x = y <;> simp [h, Ne.symm]

private lemma aosDetPack_eq_simPack_iff {w : ℕ} {α : Type} {aOut : α} {stOut : AOSTblState w}
    {sigI sigS : α} {stI stS : AOSTblState w} {bI bS : Bool}
    (h : (bI = false → (sigI, stI) = (sigS, stS)) ∧ bI = bS) :
    (sigI, stI, bI) = (aOut, stOut, false) ↔ (sigS, stS, bS) = (aOut, stOut, false) := by
  rcases h with ⟨hg, hb⟩
  constructor <;> rintro h'
  · rcases Prod.mk.inj h' with ⟨rfl, h''⟩; rcases Prod.mk.inj h'' with ⟨rfl, h0⟩
    have hst := hg h0; cases Prod.mk.inj hst with | intro hs1 hs2 => simp [hs1, hs2, ← hb, h0]
  · rcases Prod.mk.inj h' with ⟨rfl, h''⟩; rcases Prod.mk.inj h'' with ⟨rfl, h0⟩
    have hst := hg (hb ▸ h0); cases Prod.mk.inj hst with | intro hs1 hs2 => simp [hs1, hs2, hb, h0]

open Classical in
private lemma aosIdealTblKernel_eq_sim_rot {d : F.Desc} {w m : ℕ}
    (ringW skWords : List (List Bool)) (msg : List Bool) (π : Fin m) (st : AOSTblState w)
    (aOut : List Bool) (stOut : AOSTblState w)
    (r : ZMod (F.order d)) (ss : Fin m → ZMod (F.order d)) :
    let uHS := PMF.uniformOfFintype (Fin m → BitString w)
    let fs₁ := (fun _ => encRingHashInput ⟨ringW, msg, F.schnorrCommitBits (d, r.val.bits)⟩) ::
      aosChainStepFns F d ringW msg (List.ofFn fun i : Fin m => (ss i).val.bits)
        ((List.range (m - 1 - π.val)).map (π.val + 1 + ·))
    let fs₂ := aosChainStepFns F d ringW msg (List.ofFn fun i : Fin m => (ss i).val.bits)
      ((List.range π.val).map (0 + ·))
    ((PMF.uniformOfFintype (Fin (fs₁.length + fs₂.length) → BitString w)).map fun hs =>
        let hL := (List.ofFn hs).take fs₁.length
        let hR := (List.ofFn hs).drop fs₁.length
        let r1 := aosWalkPtsDet fs₁ hL [] (st, false)
        let r2 := aosWalkPtsDet fs₂ hR r1.1 r1.2
        (encAOSRingSigWord ⟨r1.1, (List.ofFn fun i : Fin m => (ss i).val.bits).zipIdx.map
          fun (s, i) => if i == π.val then
            F.schnorrRespondBits (d, skWords.getD π.val [], r.val.bits, r2.1) else s⟩,
          r2.2)) (aOut, stOut, false) =
      ∑' hs : Fin m → BitString w, uHS hs * if
        (let rotHs := List.ofFn fun i : Fin m => hs (aosRotEquiv π i)
         let hL := rotHs.take (1 + (m - 1 - π.val))
         let hR := rotHs.drop (1 + (m - 1 - π.val))
         let r1 := aosWalkPtsDet fs₁ hL [] (st, false)
         let r2 := aosWalkPtsDet fs₂ hR r1.1 r1.2
         (encAOSRingSigWord ⟨r1.1, (List.ofFn fun i : Fin m => (ss i).val.bits).zipIdx.map
           fun (s, i) => if i == π.val then
             F.schnorrRespondBits (d, skWords.getD π.val [], r.val.bits, r2.1) else s⟩,
           r2.2)) = (aOut, stOut, false) then 1 else 0 := by
  intro uHS fs₁ fs₂
  have hlenWalk : fs₁.length + fs₂.length = (1 + (m - 1 - π.val)) + π.val := by
    simp [fs₁, fs₂, aosChainStepFns]; omega
  have hmEq : m = fs₁.length + fs₂.length := by rw [hlenWalk]; omega
  let eF : (Fin m → BitString w) ≃ (Fin (fs₁.length + fs₂.length) → BitString w) :=
    Equiv.piCongrLeft' (fun _ => BitString w) ((aosRotEquiv π).symm.trans (finCongr hmEq))
  have hlen1 : fs₁.length = 1 + (m - 1 - π.val) := by
    simp only [fs₁, aosChainStepFns, List.length_cons, List.length_map, List.length_range]; omega
  have hrot : ∀ hs : Fin m → BitString w, List.ofFn (eF hs) =
      List.ofFn fun i : Fin m => hs (aosRotEquiv π i) := fun hs =>
    List.ext_getElem (by simp only [List.length_ofFn, hlenWalk]; omega) fun i hi _ => by
      simp only [List.getElem_ofFn, eF, Equiv.piCongrLeft'_apply, Equiv.symm_trans_apply,
        Equiv.symm_symm, finCongr_symm]; rfl
  rw [← uniformOfFintype_map_equiv eF, PMF.map_comp, pmf_map_apply_tsum]
  simp only [Function.comp_def]
  refine tsum_congr fun hs => congrArg (uHS hs * ·) ?_
  refine ite_congr ?_ (fun _ => rfl) (fun _ => rfl)
  rw [hrot hs, hlen1]

open Classical in
private lemma aosIdealTblKernel_eq_sim_reparam {d : F.Desc} {w m : ℕ} [NeZero m]
    (ringElems : Fin m → F.Carrier d) (sks : Fin m → ZMod (F.order d))
    (hkeys : ∀ i, ringElems i = sks i • F.generator d)
    (msg : List Bool) (π : Fin m) (st : AOSTblState w)
    (aOut : List Bool) (stOut : AOSTblState w) (hs : Fin m → BitString w) :
    let ringW := List.ofFn fun i => F.encode d (ringElems i)
    let skWords := List.ofFn fun i => F.encScalar d (sks i)
    let uQ := PMF.uniformOfFintype (ZMod (F.order d))
    let uSS := PMF.uniformOfFintype (Fin m → ZMod (F.order d))
    let uHS := PMF.uniformOfFintype (Fin m → BitString w)
    let fs₁ := fun (r : ZMod (F.order d)) (ss : Fin m → ZMod (F.order d)) =>
      (fun _ => encRingHashInput ⟨ringW, msg, F.schnorrCommitBits (d, r.val.bits)⟩) ::
        aosChainStepFns F d ringW msg (List.ofFn fun i : Fin m => (ss i).val.bits)
          ((List.range (m - 1 - π.val)).map (π.val + 1 + ·))
    let fs₂ := fun (ss : Fin m → ZMod (F.order d)) =>
      aosChainStepFns F d ringW msg (List.ofFn fun i : Fin m => (ss i).val.bits)
        ((List.range π.val).map (0 + ·))
    (∑' r : ZMod (F.order d), ∑' ss : Fin m → ZMod (F.order d), uQ r * (uSS ss * (uHS hs * if
        (let rotHs := List.ofFn fun i : Fin m => hs (aosRotEquiv π i)
         let hL := rotHs.take (1 + (m - 1 - π.val))
         let hR := rotHs.drop (1 + (m - 1 - π.val))
         let r1 := aosWalkPtsDet (fs₁ r ss) hL [] (st, false)
         let r2 := aosWalkPtsDet (fs₂ ss) hR r1.1 r1.2
         (encAOSRingSigWord ⟨r1.1, (List.ofFn fun i : Fin m => (ss i).val.bits).zipIdx.map
           fun (s, i) => if i == π.val then
             F.schnorrRespondBits (d, skWords.getD π.val [], r.val.bits, r2.1) else s⟩,
           r2.2)) = (aOut, stOut, false) then 1 else 0))) =
      ∑' ss' : Fin m → ZMod (F.order d), uSS ss' * (uHS hs * if
        (encAOSRingSigWord
          ⟨List.ofFn (hs ⟨m - 1, Nat.sub_lt (NeZero.pos m) Nat.zero_lt_one⟩),
            List.ofFn fun i => F.encScalar d (ss' i)⟩,
          (List.finRange m).foldl (fun s i => aosTblInsert s
            (aosSimPt F d ringW ringElems msg hs ss' i) (hs i)) st,
          aosSimBad st (aosSimPt F d ringW ringElems msg hs ss')) =
            (aOut, stOut, false) then 1 else 0) := by
  classical
  intro ringW skWords uQ uSS uHS fs₁ fs₂
  simp only [tsum_eq_sum (s := Finset.univ) fun _ h => absurd (Finset.mem_univ _) h]
  refine (Fintype.sum_prod_type (fun p : ZMod (F.order d) × (Fin m → ZMod (F.order d)) =>
    uQ p.1 * (uSS p.2 * (uHS hs * if
      (let rotHs := List.ofFn fun i : Fin m => hs (aosRotEquiv π i)
       let hL := rotHs.take (1 + (m - 1 - π.val))
       let hR := rotHs.drop (1 + (m - 1 - π.val))
       let r1 := aosWalkPtsDet (fs₁ p.1 p.2) hL [] (st, false)
       let r2 := aosWalkPtsDet (fs₂ p.2) hR r1.1 r1.2
       (encAOSRingSigWord ⟨r1.1, (List.ofFn fun i : Fin m => (p.2 i).val.bits).zipIdx.map
         fun (s, i) => if i == π.val then
           F.schnorrRespondBits (d, skWords.getD π.val [], p.1.val.bits, r2.1) else s⟩,
         r2.2)) = (aOut, stOut, false) then 1 else 0)))).symm.trans ?_
  refine (Equiv.sum_comp (aosRespEquiv (F.order d) m π (sks π)
    (aosSimChallengeIn F d hs π)).symm _).symm.trans ?_
  rw [Fintype.sum_prod_type]
  trans (∑ sU : ZMod (F.order d), uQ sU * (∑ ss' : Fin m → ZMod (F.order d),
    uSS ss' * (uHS hs * if
      (encAOSRingSigWord
        ⟨List.ofFn (hs ⟨m - 1, Nat.sub_lt (NeZero.pos m) Nat.zero_lt_one⟩),
          List.ofFn fun i => F.encScalar d (ss' i)⟩,
        (List.finRange m).foldl (fun s i => aosTblInsert s
          (aosSimPt F d ringW ringElems msg hs ss' i) (hs i)) st,
        aosSimBad st (aosSimPt F d ringW ringElems msg hs ss')) =
          (aOut, stOut, false) then 1 else 0)))
  · refine Finset.sum_congr rfl fun sU _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ss' _ => ?_
    have hconstQ : uQ (ss' π - aosSimChallengeIn F d hs π * sks π) = uQ sU := by simp [uQ]
    have hconstSS : uSS (Function.update ss' π sU) = uSS ss' := by simp [uSS]
    have hraw := aosDetPack_eq_simPack_iff (aOut := aOut) (stOut := stOut)
      (aosDetPack_eq_simPack F ringElems sks hkeys msg π st hs sU ss')
    dsimp only at hraw
    have hrot : ∀ (n' : ℕ) (f' : Fin n' → BitString w) (hn : n' = m)
        (hf : ∀ i : Fin n', f' i = hs (aosRotEquiv π ⟨i.val, hn ▸ i.isLt⟩)),
        List.ofFn f' = List.ofFn fun i : Fin m => hs (aosRotEquiv π i) :=
      fun n' f' hn hf => List.ext_getElem (by simp [hn]) fun i hi _ => by
        simpa [hn] using hf ⟨i, by simpa using hi⟩
    rw [hrot _ _ (by simp only [aosChainStepFns, List.length_cons, List.length_map,
        List.length_range]; omega) (fun _ => rfl)] at hraw
    have hlen1' : ((fun _ => encRingHashInput ⟨List.ofFn fun i => F.encode d (ringElems i),
          msg, F.schnorrCommitBits (d, (ss' π -
            aosSimChallengeIn F d hs π * sks π).val.bits)⟩) ::
        aosChainStepFns F d (List.ofFn fun i => F.encode d (ringElems i)) msg
          (List.ofFn fun i => (Function.update ss' π sU i).val.bits)
          ((List.range (m - 1 - π.val)).map (π.val + 1 + ·))).length =
        1 + (m - 1 - π.val) := by
      simp only [aosChainStepFns, List.length_cons, List.length_map, List.length_range]; omega
    rw [hlen1'] at hraw
    simp only [aosRespEquiv, Equiv.coe_fn_symm_mk, hconstQ, hconstSS]
    refine congrArg (fun x => uQ sU * (uSS ss' * (uHS hs * x))) ?_
    exact ite_congr (propext (by simpa only [Prod.mk.eta, fs₁, fs₂, ringW, skWords] using hraw))
      (fun _ => rfl) (fun _ => rfl)
  · have hqsum : (∑ _sU : ZMod (F.order d), uQ _sU) = 1 := by
      simp only [uQ, PMF.uniformOfFintype_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
        (ENNReal.natCast_ne_top _)
    rw [← Finset.sum_mul, hqsum, one_mul]

open Classical in
private lemma aosIdealTblKernel_eq_sim_bindL {d : F.Desc} {w m : ℕ}
    (ringW skWords : List (List Bool)) (msg : List Bool) (π : Fin m) (st : AOSTblState w)
    (aOut : List Bool) (stOut : AOSTblState w) :
    let uQ := PMF.uniformOfFintype (ZMod (F.order d))
    let uSS := PMF.uniformOfFintype (Fin m → ZMod (F.order d))
    let uHS := PMF.uniformOfFintype (Fin m → BitString w)
    let fs₁ := fun (r : ZMod (F.order d)) (ss : Fin m → ZMod (F.order d)) =>
      (fun _ => encRingHashInput ⟨ringW, msg, F.schnorrCommitBits (d, r.val.bits)⟩) ::
        aosChainStepFns F d ringW msg (List.ofFn fun i : Fin m => (ss i).val.bits)
          ((List.range (m - 1 - π.val)).map (π.val + 1 + ·))
    let fs₂ := fun (ss : Fin m → ZMod (F.order d)) =>
      aosChainStepFns F d ringW msg (List.ofFn fun i : Fin m => (ss i).val.bits)
        ((List.range π.val).map (0 + ·))
    (∑' r : ZMod (F.order d), uQ r * ((uSS.bind fun ss =>
        (aosWalkPtsFlag w (fs₁ r ss) [] (st, false)).bind fun (c0, st2) =>
          (aosWalkPtsFlag w (fs₂ ss) c0 st2).map fun (cPi, st3) =>
            (encAOSRingSigWord ⟨c0, (List.ofFn fun i : Fin m => (ss i).val.bits).zipIdx.map
              fun (s, i) => if i == π.val then
                F.schnorrRespondBits (d, skWords.getD π.val [], r.val.bits, cPi) else s⟩,
              st3)) (aOut, stOut, false))) =
      ∑' r, ∑' ss, ∑' hs : Fin m → BitString w, uQ r * (uSS ss * (uHS hs * if
        (let rotHs := List.ofFn fun i : Fin m => hs (aosRotEquiv π i)
         let hL := rotHs.take (1 + (m - 1 - π.val))
         let hR := rotHs.drop (1 + (m - 1 - π.val))
         let r1 := aosWalkPtsDet (fs₁ r ss) hL [] (st, false)
         let r2 := aosWalkPtsDet (fs₂ ss) hR r1.1 r1.2
         (encAOSRingSigWord ⟨r1.1, (List.ofFn fun i : Fin m => (ss i).val.bits).zipIdx.map
           fun (s, i) => if i == π.val then
             F.schnorrRespondBits (d, skWords.getD π.val [], r.val.bits, r2.1) else s⟩,
           r2.2)) = (aOut, stOut, false) then 1 else 0)) := by
  intro uQ uSS uHS fs₁ fs₂
  refine tsum_congr fun r => ?_
  rw [PMF.bind_apply]
  have hinner : ∀ ss : Fin m → ZMod (F.order d),
      uSS ss * ((aosWalkPtsFlag w (fs₁ r ss) [] (st, false)).bind fun (c0, st2) =>
        (aosWalkPtsFlag w (fs₂ ss) c0 st2).map fun (cPi, st3) =>
          (encAOSRingSigWord ⟨c0, (List.ofFn fun i : Fin m => (ss i).val.bits).zipIdx.map
            fun (s, i) => if i == π.val then
              F.schnorrRespondBits (d, skWords.getD π.val [], r.val.bits, cPi) else s⟩,
            st3)) (aOut, stOut, false) =
        ∑' hs : Fin m → BitString w, uSS ss * (uHS hs * if
          (let rotHs := List.ofFn fun i : Fin m => hs (aosRotEquiv π i)
           let hL := rotHs.take (1 + (m - 1 - π.val))
           let hR := rotHs.drop (1 + (m - 1 - π.val))
           let r1 := aosWalkPtsDet (fs₁ r ss) hL [] (st, false)
           let r2 := aosWalkPtsDet (fs₂ ss) hR r1.1 r1.2
           (encAOSRingSigWord ⟨r1.1, (List.ofFn fun i : Fin m => (ss i).val.bits).zipIdx.map
             fun (s, i) => if i == π.val then
               F.schnorrRespondBits (d, skWords.getD π.val [], r.val.bits, r2.1) else s⟩,
             r2.2)) = (aOut, stOut, false) then 1 else 0) := fun ss => by
    rw [aosWalkPtsFlag_bind_eq_det_good (w := w) (fs₁ r ss) (fs₂ ss) [] (st, false)
        (fun c0 cPi (_ : AOSTblState w) => encAOSRingSigWord ⟨c0,
          (List.ofFn fun i : Fin m => (ss i).val.bits).zipIdx.map fun (s, i) =>
            if i == π.val then F.schnorrRespondBits (d, skWords.getD π.val [], r.val.bits, cPi)
            else s⟩) aOut stOut,
      aosIdealTblKernel_eq_sim_rot F ringW skWords msg π st aOut stOut r ss,
      ENNReal.tsum_mul_left]
  simp_rw [hinner, ENNReal.tsum_mul_left]

open Classical in
lemma aosIdealTblKernel_eq_sim_core {d : F.Desc} {w m : ℕ} [NeZero m]
    (ringElems : Fin m → F.Carrier d) (sks : Fin m → ZMod (F.order d))
    (hkeys : ∀ i, ringElems i = sks i • F.generator d)
    (msg : List Bool) (π : Fin m) (st s1 : AOSTblState w) (aOut : List Bool) :
    let ringW := List.ofFn fun i => F.encode d (ringElems i)
    let skWords := List.ofFn fun i => F.encScalar d (sks i)
    (∑' r : ZMod (F.order d), PMF.uniformOfFintype (ZMod (F.order d)) r *
      (((PMF.uniformOfFintype (Fin m → ZMod (F.order d))).bind fun ss =>
        (aosWalkPtsFlag w
            ((fun _ => encRingHashInput ⟨ringW, msg, F.schnorrCommitBits (d, r.val.bits)⟩) ::
              aosChainStepFns F d ringW msg (List.ofFn fun i : Fin m => (ss i).val.bits)
                ((List.range (m - 1 - π.val)).map (π.val + 1 + ·)))
            [] (st, false)).bind fun (c0, st2) =>
          (aosWalkPtsFlag w
            (aosChainStepFns F d ringW msg (List.ofFn fun i : Fin m => (ss i).val.bits)
              ((List.range π.val).map (0 + ·)))
            c0 st2).map fun (cPi, st3) =>
            (encAOSRingSigWord ⟨c0, (List.ofFn fun i : Fin m => (ss i).val.bits).zipIdx.map
              fun (s, i) => if i == π.val then
                F.schnorrRespondBits (d, skWords.getD π.val [], r.val.bits, cPi) else s⟩,
              st3)) (aOut, s1, false))) =
      ((PMF.uniformOfFintype (Fin m → ZMod (F.order d))).bind fun ss =>
        (PMF.uniformOfFintype (Fin m → BitString w)).map fun hs =>
          let pts := aosSimPt F d ringW ringElems msg hs ss
          let st' := (List.finRange m).foldl (fun s i => aosTblInsert s (pts i) (hs i)) st
          let c0 := List.ofFn (hs ⟨m - 1, Nat.sub_lt (NeZero.pos m) Nat.zero_lt_one⟩)
          (encAOSRingSigWord ⟨c0, List.ofFn fun i => F.encScalar d (ss i)⟩,
            st', aosSimBad st pts)) (aOut, s1, false) := by
  intro ringW skWords
  rw [aosIdealTblKernel_eq_sim_bindL F ringW skWords msg π st aOut s1,
    tsum_congr fun r => tsum_comm, tsum_comm]
  refine (tsum_congr fun hs =>
    aosIdealTblKernel_eq_sim_reparam F ringElems sks hkeys msg π st aOut s1 hs).trans ?_
  rw [PMF.bind_apply, tsum_comm]
  refine tsum_congr fun ss' => ?_
  rw [ENNReal.tsum_mul_left]
  exact congrArg (PMF.uniformOfFintype (Fin m → ZMod (F.order d)) ss' * ·)
    (pmf_map_apply_tsum (PMF.uniformOfFintype (Fin m → BitString w)) _ (aOut, s1, false)).symm

private lemma aosIdealTblKernel_eq_sim_valid {d : F.Desc} {w m : ℕ} [NeZero m]
    (ringElems : Fin m → F.Carrier d) (sks : Fin m → ZMod (F.order d))
    (hkeys : ∀ i, ringElems i = sks i • F.generator d)
    (b : Bool) (word : List Bool) (st : AOSTblState w)
    (aOut : List Bool) (stOut : AOSTblState w)
    (hcond : ((encRingAnonQuery (decoderRingAnonQuery.decode word) == word) &&
      ((decoderRingAnonQuery.decode word).i0 < m) &&
      ((decoderRingAnonQuery.decode word).i1 < m)) = true) :
    let ringW := List.ofFn fun i => F.encode d (ringElems i)
    let skWords := List.ofFn fun i => F.encScalar d (sks i)
    aosIdealTblKernel F d w ringW skWords b (false, word) st (aOut, stOut, false) =
      aosSimTblKernel F d w ringW ringElems (false, word) st (aOut, stOut, false) := by
  classical
  intro ringW skWords
  simp only [aosIdealTblKernel, aosSimTblKernel, Bool.false_eq_true, ↓reduceIte]
  set q := decoderRingAnonQuery.decode word
  have hlen : ringW.length = m := by simp [ringW]
  let eSS : (Fin ringW.length → ZMod (F.order d)) ≃ (Fin m → ZMod (F.order d)) :=
    Equiv.piCongrLeft' (fun _ => ZMod (F.order d)) (finCongr hlen)
  have hssCast : PMF.uniformOfFintype (Fin ringW.length → ZMod (F.order d)) =
      (PMF.uniformOfFintype (Fin m → ZMod (F.order d))).map eSS.symm :=
    (uniformOfFintype_map_equiv eSS.symm).symm
  have hcond' : ((encRingAnonQuery q == word) && (q.i0 < ringW.length) &&
      (q.i1 < ringW.length)) = true := hlen ▸ hcond
  rw [ite_eq_left_of_eq_true _ _ (eq_true hcond')]
  simp only [hssCast, PMF.bind_map, Function.comp_def]
  let π : Fin m := ⟨if b then q.i1 else q.i0, by
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    cases b <;> simp [hcond.1.2, hcond.2]⟩
  let uQ := PMF.uniformOfFintype (ZMod (F.order d))
  let uSS := PMF.uniformOfFintype (Fin m → ZMod (F.order d))
  let uHS := PMF.uniformOfFintype (Fin m → BitString w)
  have hofFnCast : ∀ ss : Fin m → ZMod (F.order d),
      (List.ofFn fun i : Fin ringW.length => (eSS.symm ss i).val.bits) =
        List.ofFn fun i : Fin m => (ss i).val.bits := fun ss =>
    List.ext_getElem (by simp [hlen]) fun i hi _ => by simp [eSS, Equiv.piCongrLeft'_apply]
  simp_rw [show (if b then q.i1 else q.i0) = π.val from rfl, hofFnCast, hlen]
  rw [PMF.bind_apply, ite_eq_left_of_eq_true _ _ (eq_true hcond)]
  exact aosIdealTblKernel_eq_sim_core F ringElems sks hkeys q.msg π st stOut aOut

private lemma aosIdealTblKernel_eq_sim_good {d : F.Desc} {w m : ℕ} [NeZero m]
    (ringElems : Fin m → F.Carrier d) (sks : Fin m → ZMod (F.order d))
    (hkeys : ∀ i, ringElems i = sks i • F.generator d)
    (b : Bool) (req : Bool × List Bool) (st : AOSTblState w)
    (aOut : List Bool) (stOut : AOSTblState w) :
    let ringW := List.ofFn fun i => F.encode d (ringElems i)
    let skWords := List.ofFn fun i => F.encScalar d (sks i)
    aosIdealTblKernel F d w ringW skWords b req st (aOut, stOut, false) =
      aosSimTblKernel F d w ringW ringElems req st (aOut, stOut, false) := by
  intro ringW skWords
  rcases req with ⟨op, word⟩
  cases op with
  | true => simp [aosIdealTblKernel, aosSimTblKernel]
  | false =>
    have hlen : ringW.length = m := by simp [ringW]
    by_cases hcond : ((encRingAnonQuery (decoderRingAnonQuery.decode word) == word) &&
        ((decoderRingAnonQuery.decode word).i0 < m) &&
        ((decoderRingAnonQuery.decode word).i1 < m)) = true
    · exact aosIdealTblKernel_eq_sim_valid F ringElems sks hkeys b word st aOut stOut hcond
    · simp only [aosIdealTblKernel, aosSimTblKernel, Bool.false_eq_true, ↓reduceIte, hlen, hcond]

private lemma uniform_pi_toOuterMeasure_le_inv {α β : Type*} [Fintype α] [Fintype β]
    [Nonempty β] [DecidableEq α] (i : α) (P : (α → β) → Prop)
    (hinj : ∀ f₁ f₂ : α → β, P f₁ → P f₂ →
      Function.update f₁ i (Classical.arbitrary β) =
        Function.update f₂ i (Classical.arbitrary β) → f₁ = f₂) :
    (PMF.uniformOfFintype (α → β)).toOuterMeasure {f | P f} ≤ (Fintype.card β : ENNReal)⁻¹ := by
  classical
  let b₀ : β := Classical.arbitrary β
  let S₀ : Finset (α → β) := Finset.univ.filter fun f => f i = b₀
  have heq : (β × {f : α → β // f ∈ S₀}) ≃ (α → β) :=
    { toFun := fun ⟨b, f, _⟩ => Function.update f i b
      invFun := fun f => (f i, ⟨Function.update f i b₀, by simp [S₀]⟩)
      left_inv := fun ⟨b, f, hf⟩ => Prod.ext (by simp) (Subtype.ext (by
        have hfi : f i = b₀ := (Finset.mem_filter.mp hf).2
        ext j; by_cases hj : j = i <;> simp [hj, hfi]))
      right_inv := fun f => by ext j; by_cases hj : j = i <;> simp [hj] }
  have hcardEq : Fintype.card (α → β) = Fintype.card β * S₀.card := by
    simpa [Fintype.card_prod, Fintype.card_coe] using (Fintype.card_congr heq).symm
  have hcardLe : (Finset.univ.filter P).card ≤ S₀.card :=
    Finset.card_le_card_of_injOn (fun f => Function.update f i b₀)
      (fun f _ => by simp [S₀])
      (fun f₁ h₁ f₂ h₂ h => hinj f₁ f₂ (Finset.mem_filter.mp h₁).2 (Finset.mem_filter.mp h₂).2 h)
  have hS0pos : 0 < S₀.card := Finset.card_pos.mpr ⟨fun _ => b₀, by simp [S₀]⟩
  rw [PMF.toOuterMeasure_apply]
  have hsum : (∑' f : α → β, ({f : α → β | P f}.indicator (PMF.uniformOfFintype (α → β))) f) =
      ((Finset.univ.filter P).card : ENNReal) * (Fintype.card (α → β) : ENNReal)⁻¹ := by
    rw [tsum_fintype]
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, PMF.uniformOfFintype_apply]
    simp [Finset.sum_ite, nsmul_eq_mul]
  rw [hsum, hcardEq, Nat.cast_mul,
    ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
      (Or.inr (Nat.cast_ne_zero.mpr hS0pos.ne'))]
  calc
    ((Finset.univ.filter P).card : ENNReal) *
        ((Fintype.card β : ENNReal)⁻¹ * (S₀.card : ENNReal)⁻¹)
      = ((Fintype.card β : ENNReal)⁻¹) *
          (((Finset.univ.filter P).card : ENNReal) * (S₀.card : ENNReal)⁻¹) := by ring
    _ ≤ (Fintype.card β : ENNReal)⁻¹ * 1 := by
        refine mul_le_mul_of_nonneg_left ?_ bot_le
        rw [ENNReal.mul_inv_le_iff (Nat.cast_ne_zero.mpr hS0pos.ne') (ENNReal.natCast_ne_top _)]
        simpa using (Nat.cast_le (α := ENNReal)).mpr hcardLe
    _ = (Fintype.card β : ENNReal)⁻¹ := mul_one _

private lemma aosSimPt_coord_inj {d : F.Desc} {w m : ℕ} [NeZero m]
    (ringW : List (List Bool)) (ringElems : Fin m → F.Carrier d) (msg : List Bool)
    (hs : Fin m → BitString w) (i : Fin m) {ss₁ ss₂ : Fin m → ZMod (F.order d)}
    (h : aosSimPt F d ringW ringElems msg hs ss₁ i =
      aosSimPt F d ringW ringElems msg hs ss₂ i) : ss₁ i = ss₂ i := by
  have h1 := congrArg RingHashInput.point (encRingHashInput.injective h)
  have h2 := F.encode_injective d h1
  exact F.smul_generator_injective d (sub_left_injective h2)

private lemma aosSimTbl_bad_per_hs_pairs {d : F.Desc} {w m : ℕ} [NeZero m]
    (ringW : List (List Bool)) (ringElems : Fin m → F.Carrier d) (msg : List Bool)
    (hs : Fin m → BitString w) :
    (PMF.uniformOfFintype (Fin m → ZMod (F.order d))).toOuterMeasure
        {ss | ∃ i ∈ Finset.univ, ∃ j ∈ Finset.univ, i ≠ j ∧
          aosSimPt F d ringW ringElems msg hs ss i =
            aosSimPt F d ringW ringElems msg hs ss j} ≤
      (m.choose 2 : ℕ) * (F.order d : ENNReal)⁻¹ := by
  have : NeZero (F.order d) := ⟨(F.prime_order d).ne_zero⟩
  simpa using PMF.toOuterMeasure_exists_pair_le
    (PMF.uniformOfFintype (Fin m → ZMod (F.order d))) (Finset.univ : Finset (Fin m))
    (fun ss i j => aosSimPt F d ringW ringElems msg hs ss i =
      aosSimPt F d ringW ringElems msg hs ss j)
    (fun _ _ _ h => h.symm) fun i _ j _ hne =>
      (uniform_pi_toOuterMeasure_le_inv i
        (fun ss => aosSimPt F d ringW ringElems msg hs ss i =
          aosSimPt F d ringW ringElems msg hs ss j) fun ss₁ ss₂ h₁ h₂ hup => by
          have hj : ss₁ j = ss₂ j := by simpa [hne.symm] using congrFun hup j
          have hptj : aosSimPt F d ringW ringElems msg hs ss₁ j =
              aosSimPt F d ringW ringElems msg hs ss₂ j := by simp [aosSimPt, hj]
          have hi : ss₁ i = ss₂ i :=
            aosSimPt_coord_inj F ringW ringElems msg hs i ((h₁.trans hptj).trans h₂.symm)
          ext k; by_cases hk : k = i
          · subst hk; exact hi
          · exact by simpa [hk] using congrFun hup k).trans_eq (by simp [ZMod.card])

lemma aosSimTbl_bad_per_hs {d : F.Desc} {w m : ℕ} [NeZero m]
    (ringW : List (List Bool)) (ringElems : Fin m → F.Carrier d) (msg : List Bool)
    (st0 : AOSTblState w) (hs : Fin m → BitString w) :
    (PMF.uniformOfFintype (Fin m → ZMod (F.order d))).toOuterMeasure
        {ss | aosSimBad st0 (aosSimPt F d ringW ringElems msg hs ss) = true} ≤
      (m * st0.val.2.card + m.choose 2 : ℕ) * (F.order d : ENNReal)⁻¹ := by
  have : NeZero (F.order d) := ⟨(F.prime_order d).ne_zero⟩
  let uSS := PMF.uniformOfFintype (Fin m → ZMod (F.order d))
  have hsub : {ss | aosSimBad st0 (aosSimPt F d ringW ringElems msg hs ss) = true} ⊆
      (⋃ i : Fin m, {ss | aosSimPt F d ringW ringElems msg hs ss i ∈ st0.val.2.toList}) ∪
        {ss | ∃ i ∈ Finset.univ, ∃ j ∈ Finset.univ, i ≠ j ∧
          aosSimPt F d ringW ringElems msg hs ss i =
            aosSimPt F d ringW ringElems msg hs ss j} := by
    intro ss hss
    simp only [aosSimBad, Bool.or_eq_true, decide_eq_true_eq, Set.mem_ofPred_eq] at hss
    rcases hss with ⟨i, hi⟩ | ⟨i, j, hne, heq⟩
    · exact Or.inl (Set.mem_iUnion.mpr ⟨i, Finset.mem_toList.mpr (st0.property _ hi)⟩)
    · exact Or.inr ⟨i, Finset.mem_univ _, j, Finset.mem_univ _, hne, heq⟩
  have hpoint : ∀ (i : Fin m) (pt : List Bool),
      uSS.toOuterMeasure {ss | aosSimPt F d ringW ringElems msg hs ss i = pt} ≤
        (F.order d : ENNReal)⁻¹ := fun i pt =>
    (uniform_pi_toOuterMeasure_le_inv i (fun ss => aosSimPt F d ringW ringElems msg hs ss i = pt)
      fun ss₁ ss₂ h₁ h₂ hup => by
        ext k; by_cases hk : k = i
        · subst hk; exact aosSimPt_coord_inj F ringW ringElems msg hs k (h₁.trans h₂.symm)
        · exact by simpa [hk] using congrFun hup k).trans_eq (by simp [ZMod.card])
  have h1 : uSS.toOuterMeasure
      (⋃ i : Fin m, {ss | aosSimPt F d ringW ringElems msg hs ss i ∈ st0.val.2.toList}) ≤
      (m * st0.val.2.card : ℕ) * (F.order d : ENNReal)⁻¹ := by
    refine (MeasureTheory.measure_iUnion_le _).trans ?_
    rw [tsum_fintype]
    calc ∑ i : Fin m, uSS.toOuterMeasure
          {ss | aosSimPt F d ringW ringElems msg hs ss i ∈ st0.val.2.toList}
        ≤ ∑ _i : Fin m, (st0.val.2.toList.length : ENNReal) * (F.order d : ENNReal)⁻¹ :=
          Finset.sum_le_sum fun i _ => PMF.toOuterMeasure_mem_list_le uSS _ (hpoint i) _
      _ = (m * st0.val.2.card : ℕ) * (F.order d : ENNReal)⁻¹ := by
          simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
  calc uSS.toOuterMeasure _
      ≤ uSS.toOuterMeasure
          ((⋃ i : Fin m, {ss | aosSimPt F d ringW ringElems msg hs ss i ∈ st0.val.2.toList}) ∪
            {ss | ∃ i ∈ Finset.univ, ∃ j ∈ Finset.univ, i ≠ j ∧
              aosSimPt F d ringW ringElems msg hs ss i =
                aosSimPt F d ringW ringElems msg hs ss j}) := uSS.toOuterMeasure.mono hsub
    _ ≤ _ + _ := MeasureTheory.measure_union_le _ _
    _ ≤ (m * st0.val.2.card : ℕ) * (F.order d : ENNReal)⁻¹ +
          (m.choose 2 : ℕ) * (F.order d : ENNReal)⁻¹ :=
        add_le_add h1 (aosSimTbl_bad_per_hs_pairs F ringW ringElems msg hs)
    _ = (m * st0.val.2.card + m.choose 2 : ℕ) * (F.order d : ENNReal)⁻¹ := by
        rw [← add_mul, Nat.cast_add]

private lemma aosSimTbl_bad_step_true {d : F.Desc} {w m : ℕ} [NeZero m]
    (ringW : List (List Bool)) (ringElems : Fin m → F.Carrier d)
    (word : List Bool) (st0 : AOSTblState w) :
    (OracleComp.withBadFlag (aosSimTblKernel F d w ringW ringElems) (true, word)
        (st0, false)).toOuterMeasure {x | OracleComp.FlagBad x.2} = 0 := by
  rw [PMF.toOuterMeasure_apply, tsum_eq_zero_iff]
  rintro ⟨a1, st1, b1⟩
  cases b1 with
  | false => simp [OracleComp.FlagBad]
  | true =>
    simp only [OracleComp.FlagBad, Set.mem_ofPred_eq, ↓reduceIte, Set.indicator_of_mem,
      PMF.apply_eq_zero_iff, OracleComp.withBadFlag, aosSimTblKernel, PMF.mem_support_map_iff]
    rintro ⟨⟨_, _, _⟩, hx1, -, _, hfl⟩
    cases hlk : st0.val.1 word <;> simp_all

lemma aosSimTbl_bad_bind_true_le {d : F.Desc} {w m : ℕ} [NeZero m]
    (ringW : List (List Bool)) (ringElems : Fin m → F.Carrier d)
    (msg : List Bool) (st0 : AOSTblState w) :
    ((PMF.uniformOfFintype (Fin m → ZMod (F.order d))).bind fun ss =>
      (PMF.uniformOfFintype (Fin m → BitString w)).map fun hs =>
        aosSimBad st0 (aosSimPt F d ringW ringElems msg hs ss)) true ≤
      (m * st0.val.2.card + m.choose 2 : ℕ) * (F.order d : ENNReal)⁻¹ := by
  let uHS := PMF.uniformOfFintype (Fin m → BitString w)
  simp_rw [← PMF.bind_pure_comp, Function.comp_def]
  rw [PMF.bind_comm]
  simp only [PMF.bind_apply]
  have hsum : (∑' hs : Fin m → BitString w, uHS hs *
      (∑' ss : Fin m → ZMod (F.order d),
        PMF.uniformOfFintype (Fin m → ZMod (F.order d)) ss *
          PMF.pure (aosSimBad st0 (aosSimPt F d ringW ringElems msg hs ss)) true)) =
      ∑' hs : Fin m → BitString w, uHS hs *
        (PMF.uniformOfFintype (Fin m → ZMod (F.order d))).toOuterMeasure
          {ss | aosSimBad st0 (aosSimPt F d ringW ringElems msg hs ss) = true} := by
    refine tsum_congr fun hs => congrArg (uHS hs * ·) ?_
    rw [PMF.toOuterMeasure_apply]
    refine tsum_congr fun ss => ?_
    by_cases h : aosSimBad st0 (aosSimPt F d ringW ringElems msg hs ss) = true <;>
      simp [PMF.pure_apply, h]
  rw [hsum]
  calc ∑' hs, uHS hs * _
      ≤ ∑' hs, uHS hs * ((m * st0.val.2.card + m.choose 2 : ℕ) * (F.order d : ENNReal)⁻¹) :=
        tsum_le_tsum fun hs => mul_le_mul_of_nonneg_left
          (aosSimTbl_bad_per_hs F ringW ringElems msg st0 hs) bot_le
    _ = (m * st0.val.2.card + m.choose 2 : ℕ) * (F.order d : ENNReal)⁻¹ := by
        rw [ENNReal.tsum_mul_right, uHS.tsum_coe, one_mul]

private lemma aosSimTbl_bad_step_false_valid {d : F.Desc} {w m : ℕ} [NeZero m]
    (ringW : List (List Bool)) (ringElems : Fin m → F.Carrier d)
    (word : List Bool) (st0 : AOSTblState w)
    (hcond : ((encRingAnonQuery (decoderRingAnonQuery.decode word) == word) &&
      ((decoderRingAnonQuery.decode word).i0 < ringW.length) &&
      ((decoderRingAnonQuery.decode word).i1 < ringW.length)) = true) :
    (OracleComp.withBadFlag (aosSimTblKernel F d w ringW ringElems) (false, word)
        (st0, false)).toOuterMeasure {x | OracleComp.FlagBad x.2} ≤
      (m * st0.val.2.card + m.choose 2 : ℕ) * (F.order d : ENNReal)⁻¹ := by
  set q := decoderRingAnonQuery.decode word
  have hmap : (OracleComp.withBadFlag (aosSimTblKernel F d w ringW ringElems)
      (false, word) (st0, false)).toOuterMeasure {x | OracleComp.FlagBad x.2} =
      ((OracleComp.withBadFlag (aosSimTblKernel F d w ringW ringElems)
        (false, word) (st0, false)).map fun x => x.2.2) true := by
    rw [PMF.toOuterMeasure_apply, PMF.map_apply]
    exact tsum_congr fun x => by by_cases hx : x.2.2 = true <;> simp [OracleComp.FlagBad, hx]
  rw [hmap]
  simp only [OracleComp.withBadFlag, aosSimTblKernel, Bool.false_eq_true, ↓reduceIte,
    Bool.false_or]
  rw [ite_eq_left_of_eq_true _ _ (eq_true hcond)]
  simp only [PMF.map_comp, Function.comp_def, PMF.map_bind]
  exact aosSimTbl_bad_bind_true_le F ringW ringElems q.msg st0

private lemma aosSimTbl_bad_step_le {d : F.Desc} {w m : ℕ} [NeZero m]
    (ringW : List (List Bool)) (ringElems : Fin m → F.Carrier d)
    (req : Bool × List Bool) (st : AOSTblState w × Bool) (hst : ¬OracleComp.FlagBad st) :
    (OracleComp.withBadFlag (aosSimTblKernel F d w ringW ringElems) req st).toOuterMeasure
        {x | OracleComp.FlagBad x.2} ≤
      ((if req.1 then 0 else m) * st.1.val.2.card + (if req.1 then 0 else m).choose 2 : ℕ) *
        (F.order d : ENNReal)⁻¹ := by
  rcases st with ⟨st0, b0⟩
  have hb0 : b0 = false := by cases b0 <;> simp_all [OracleComp.FlagBad]
  subst hb0
  rcases req with ⟨op, word⟩
  cases op with
  | true => rw [aosSimTbl_bad_step_true]; exact bot_le
  | false =>
    dsimp only
    by_cases hcond : ((encRingAnonQuery (decoderRingAnonQuery.decode word) == word) &&
        ((decoderRingAnonQuery.decode word).i0 < ringW.length) &&
        ((decoderRingAnonQuery.decode word).i1 < ringW.length)) = true
    · exact aosSimTbl_bad_step_false_valid F ringW ringElems word st0 hcond
    · have hz : (OracleComp.withBadFlag (aosSimTblKernel F d w ringW ringElems) (false, word)
          (st0, false)).toOuterMeasure {x | OracleComp.FlagBad x.2} = 0 := by
        rw [PMF.toOuterMeasure_apply, tsum_eq_zero_iff]
        intro x
        simp only [OracleComp.withBadFlag, aosSimTblKernel, Bool.false_eq_true, ↓reduceIte,
          Bool.false_or]
        rw [ite_eq_right_of_eq_false _ _ (eq_false hcond)]
        by_cases hx : OracleComp.FlagBad x.2
        · have hne : x ≠ ([], st0, false) := fun heq => by
            rw [heq] at hx; exact absurd hx (by simp [OracleComp.FlagBad])
          simp [hne]
        · simp [hx]
      rw [hz]; exact bot_le

lemma isCostBounded_scale_elim {ι : Type} {spec : ι → Type} {α : Type}
    {prog : ProbOracleComp spec α} {B : ℕ} (hb : ProbOracleComp.IsQueryBounded prog B)
    (c : ℕ) (cost : ι → ℕ) (hc : ∀ q, cost q ≤ c) :
    OracleComp.IsCostBounded (Sum.elim (fun _ => 0) cost) prog (B * c) := by
  have hmul : ∀ {n : ℕ} {p : ProbOracleComp spec α},
      OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (fun _ => 1)) p n →
      OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (fun _ => c)) p (n * c) := by
    intro n p hp
    induction hp with
    | pure a n => exact OracleComp.IsCostBounded.pure a _
    | liftBind q cont n hcont ih =>
      cases q with
      | inl s => simpa using OracleComp.IsCostBounded.liftBind (Sum.inl s) cont (n * c) ih
      | inr q => simpa [add_mul] using OracleComp.IsCostBounded.liftBind (Sum.inr q) cont (n * c) ih
  exact (hmul hb).of_le fun q => by cases q <;> simp [hc]

lemma runWith_map_snd {Query : Type} {spec : Query → Type} {σ₁ σ₂ α : Type}
    (h₁ : (q : Query) → StateT σ₁ PMF (spec q))
    (h₂ : (q : Query) → StateT σ₂ PMF (spec q))
    (f : σ₁ → σ₂) (hf : ∀ q s, (h₁ q s).map (Prod.map id f) = h₂ q (f s))
    {prog : ProbOracleComp spec α} {B : ℕ} (hb : ProbOracleComp.IsQueryBounded prog B) (s : σ₁) :
    (ProbOracleComp.runWith h₁ prog s).map (Prod.map id f) =
      ProbOracleComp.runWith h₂ prog (f s) := by
  rw [ProbOracleComp.runWith_eq_run_interpret, ProbOracleComp.runWith_eq_run_interpret]
  induction hb generalizing s with
  | pure a _ => simp
  | liftBind q _ _ _ ih =>
    simp only [OracleComp.run_interpret_bind, OracleComp.run_interpret_query,
      OracleComp.sumHandler, Probability.PMF.monad_bind_eq_bind, PMF.map_bind]
    rcases q with k | q
    · dsimp only [StateT.lift]
      simp only [Probability.PMF.monad_bind_eq_bind, Probability.PMF.monad_pure_eq_pure,
        PMF.bind_bind, PMF.pure_bind]
      exact congrArg (PMF.bind (ProbComp.unifOracle k)) (funext fun r => ih r s)
    · dsimp only; rw [← hf q s, PMF.bind_map]
      exact congrArg (PMF.bind _) (funext fun p => ih p.1 p.2)

private lemma aosAnon_real_to_ideal {n : ℕ} {d : F.Desc} {w m B : ℕ}
    (dist : (List (List Bool) × List (List Bool)) → FunctionOracleComp Bool Bool)
    (hb : ∀ keys, ProbOracleComp.IsQueryBounded (dist keys) B) :
    Game.advantage
      ((ringIdealKeyGen F d m).bind fun keys => (PMF.uniformOfFintype Bool).bind fun b =>
        (ProbOracleComp.runWith (ringAnonStep F (aosRingSign F) n d w keys.1 keys.2 b)
          (dist keys) []).bind fun (g, _) => PMF.pure (decide (g = b)))
      ((ringIdealKeyGen F d m).bind fun keys => (PMF.uniformOfFintype Bool).bind fun b =>
        (ProbOracleComp.runWith
          (ringAnonStep F (fun _ => aosRingSignIdeal F) n d w keys.1 keys.2 b)
          (dist keys) []).bind fun (g, _) => PMF.pure (decide (g = b))) ≤
      (B : ℝ≥0) * (((m + 1 : ℕ) : ℝ≥0) * (1 / 2 ^ n : ℝ≥0)) := by
  refine Game.advantage_bind_le_of_support _ _ _ fun keys hk =>
    Game.advantage_bind_le_of_support _ _ _ fun b _ => ?_
  obtain ⟨hlen, _, _⟩ := mem_support_ringIdealKeyGen F hk
  have hstep : ∀ q s, CloseTo
      (ringAnonStep F (aosRingSign F) n d w keys.1 keys.2 b q s)
      (ringAnonStep F (fun _ => aosRingSignIdeal F) n d w keys.1 keys.2 b q s)
      (((m + 1 : ℕ) : ℝ≥0) * (1 / 2 ^ n : ℝ≥0)) := fun q s => by
    rcases q with ⟨op, word⟩
    cases op with
    | true => exact (CloseTo.refl _).mono (bot_le : (0 : ENNReal) ≤ _)
    | false =>
      simp only [ringAnonStep, Bool.false_eq_true, ↓reduceIte]
      by_cases hq : ((encRingAnonQuery (decoderRingAnonQuery.decode word) == word) &&
          ((decoderRingAnonQuery.decode word).i0 < keys.1.length) &&
          ((decoderRingAnonQuery.decode word).i1 < keys.1.length)) = true
      · simp only [hq, ↓reduceIte]
        simpa [hlen] using closeTo_wordCacheRunWith_aosRingSign F n d w keys.1 _ _ _ s
      · simp only [hq, Bool.false_eq_true, ↓reduceIte]
        exact (CloseTo.refl _).mono bot_le
  exact Game.advantage_bind_le_of_closeTo
    (closeTo_runWith_of_probQueryBounded _ _ hstep (hb keys) []) _

private lemma aosAnon_sim_eq_uniform {d : F.Desc} {w m : ℕ} [NeZero m]
    (ringW : List (List Bool)) (ringElems : Fin m → F.Carrier d)
    (prog : FunctionOracleComp Bool Bool) :
    ((PMF.uniformOfFintype Bool).bind fun b =>
      (ProbOracleComp.runWith
        (fun req st => (aosSimTblKernel F d w ringW ringElems req st).map (Prod.map id Prod.fst))
        prog (toAOSTbl w [])).bind fun (g, _) => PMF.pure (decide (g = b))) =
      PMF.uniformOfFintype Bool := by
  let ν : PMF Bool := (ProbOracleComp.runWith
    (fun req st => (aosSimTblKernel F d w ringW ringElems req st).map (Prod.map id Prod.fst))
    prog (toAOSTbl w [])).map Prod.fst
  have hinner : ((PMF.uniformOfFintype Bool).bind fun b =>
      (ProbOracleComp.runWith
        (fun req st => (aosSimTblKernel F d w ringW ringElems req st).map (Prod.map id Prod.fst))
        prog (toAOSTbl w [])).bind fun (g, _) => PMF.pure (decide (g = b))) =
      (PMF.uniformOfFintype Bool).bind fun b => ν.map fun g => decide (g = b) := by
    refine congrArg (PMF.bind _) (funext fun b => ?_)
    simp [ν, ← PMF.bind_pure_comp, Function.comp_def, PMF.bind_bind]
  rw [hinner]
  exact pmf_bind_uniform_decide_eq_uniform ν

private lemma aosSimTbl_bad_run_le {d : F.Desc} {w m B : ℕ} [NeZero m]
    (ringW : List (List Bool)) (ringElems : Fin m → F.Carrier d)
    (prog : FunctionOracleComp Bool Bool) (hb : ProbOracleComp.IsQueryBounded prog B) :
    (ProbOracleComp.runWith
      (OracleComp.withBadFlag (aosSimTblKernel F d w ringW ringElems))
      prog (toAOSTbl w [], false)).toOuterMeasure {x | OracleComp.FlagBad x.2} ≤
      ((B * m * B + (B * m).choose 2 : ℕ) : ENNReal) * (F.order d : ENNReal)⁻¹ := by
  have hgrow : ∀ req (st : AOSTblState w × Bool), ¬OracleComp.FlagBad st →
      ∀ x ∈ (OracleComp.withBadFlag (aosSimTblKernel F d w ringW ringElems) req st).support,
        ¬OracleComp.FlagBad x.2 → x.2.1.val.2.card ≤
          st.1.val.2.card + (if req.1 then 0 else m) + (if req.1 then 1 else 0) := by
    rintro ⟨op, word⟩ ⟨st0, b0⟩ hst ⟨a, st', b'⟩ hx hgood
    have hb0 : b0 = false := by cases b0 <;> simp_all [OracleComp.FlagBad]
    subst hb0
    cases op with
    | true =>
      simp only [OracleComp.withBadFlag, aosSimTblKernel, ↓reduceIte, Bool.false_or,
        PMF.mem_support_map_iff] at hx
      rcases hx with ⟨⟨_, st1, _⟩, hx1, hx2⟩
      simp only [Prod.map_apply, id_eq] at hx2
      rcases Prod.mk.inj hx2 with ⟨rfl, hx3⟩; rcases Prod.mk.inj hx3 with ⟨rfl, rfl⟩
      cases hlk : st0.val.1 word <;> simp only [hlk, PMF.mem_support_pure_iff,
        PMF.mem_support_map_iff, Prod.mk.injEq] at hx1
      · rcases hx1 with ⟨ans, -, rfl, rfl, _⟩
        simp only [↓reduceIte, add_zero]
        exact aosTblInsert_card_le st0 word ans
      · rcases hx1 with ⟨-, rfl, -⟩; simp only [↓reduceIte, add_zero]; omega
    | false =>
      simp only [OracleComp.withBadFlag, aosSimTblKernel, Bool.false_eq_true, ↓reduceIte,
        Bool.false_or, PMF.mem_support_map_iff] at hx
      rcases hx with ⟨⟨_, st1, _⟩, hx1, hx2⟩
      simp only [Prod.map_apply, id_eq] at hx2
      rcases Prod.mk.inj hx2 with ⟨rfl, hx3⟩; rcases Prod.mk.inj hx3 with ⟨rfl, rfl⟩
      by_cases hcond : ((encRingAnonQuery (decoderRingAnonQuery.decode word) == word) &&
          ((decoderRingAnonQuery.decode word).i0 < ringW.length) &&
          ((decoderRingAnonQuery.decode word).i1 < ringW.length)) = true
      · simp only [hcond, ↓reduceIte, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hx1
        rcases hx1 with ⟨ss, _, hs, _, _, rfl, _⟩
        have hfold : ∀ (l : List (Fin m)) (s : AOSTblState w),
            (l.foldl (fun acc i => aosTblInsert acc
              (aosSimPt F d ringW ringElems (decoderRingAnonQuery.decode word).msg hs ss i)
              (hs i)) s).val.2.card ≤ s.val.2.card + l.length := fun l s => by
          induction l generalizing s with
          | nil => simp
          | cons i is ih =>
            have hadd := Nat.add_le_add_right
              (aosTblInsert_card_le s
                (aosSimPt F d ringW ringElems (decoderRingAnonQuery.decode word).msg hs ss i)
                (hs i)) is.length
            exact (ih _).trans (by
              simpa [List.length_cons, Nat.add_assoc, Nat.add_comm 1 is.length] using hadd)
        simpa [Bool.false_eq_true, ↓reduceIte, add_zero] using
          (hfold (List.finRange m) st0).trans (by simp)
      · simp only [hcond, Bool.false_eq_true, ↓reduceIte, PMF.mem_support_pure_iff,
          Prod.mk.injEq] at hx1
        rcases hx1 with ⟨-, rfl, -⟩; simp only [Bool.false_eq_true, ↓reduceIte, add_zero]; omega
  have hle := ProbOracleComp.toOuterMeasure_bad_choose_two_cost_le
    (handler := OracleComp.withBadFlag (aosSimTblKernel F d w ringW ringElems))
    (bad := fun x : AOSTblState w × Bool => OracleComp.FlagBad x)
    (fun req => if req.1 then 0 else m) (fun req => if req.1 then 1 else 0)
    (fun s => s.1.val.2.card) (F.order d : ENNReal)⁻¹
    (aosSimTbl_bad_step_le F ringW ringElems) hgrow
    (isCostBounded_scale_elim hb m _ (fun q => by cases q.1 <;> simp))
    (by simpa [mul_one] using isCostBounded_scale_elim hb 1 _ (fun q => by cases q.1 <;> simp))
    (s := (toAOSTbl w [], false)) (by simp [OracleComp.FlagBad])
  simpa [toAOSTbl] using hle

private lemma aosAnon_ideal_to_sim_key_bit {n : ℕ} {d : F.Desc} {w m B : ℕ} [NeZero m]
    (ringElems : Fin m → F.Carrier d) (sks : Fin m → ZMod (F.order d))
    (hkeys : ∀ i, ringElems i = sks i • F.generator d)
    (b : Bool) (prog : FunctionOracleComp Bool Bool) (hb : ProbOracleComp.IsQueryBounded prog B) :
    Game.advantage
      ((ProbOracleComp.runWith
        (ringAnonStep F (fun _ => aosRingSignIdeal F) n d w
          (List.ofFn fun i => F.encode d (ringElems i))
          (List.ofFn fun i => F.encScalar d (sks i)) b) prog []).bind
          fun (g, _) => PMF.pure (decide (g = b)))
      ((ProbOracleComp.runWith
        (fun req st => (aosSimTblKernel F d w
          (List.ofFn fun i => F.encode d (ringElems i)) ringElems req st).map
            (Prod.map id Prod.fst)) prog (toAOSTbl w [])).bind
          fun (g, _) => PMF.pure (decide (g = b))) ≤
      ((B * m * B + (B * m).choose 2 : ℕ) : ℝ≥0) * (1 / F.order d : ℝ≥0) := by
  have hL : (ProbOracleComp.runWith
      (ringAnonStep F (fun _ => aosRingSignIdeal F) n d w
        (List.ofFn fun i => F.encode d (ringElems i))
        (List.ofFn fun i => F.encScalar d (sks i)) b) prog []).bind
        (fun (g, _) => PMF.pure (decide (g = b))) =
      (ProbOracleComp.runWith
        (OracleComp.withBadFlag (aosIdealTblKernel F d w
          (List.ofFn fun i => F.encode d (ringElems i))
          (List.ofFn fun i => F.encScalar d (sks i)) b))
        prog (toAOSTbl w [], false)).bind fun (g, _) => PMF.pure (decide (g = b)) := by
    have hm := runWith_map_snd
      (ringAnonStep F (fun _ => aosRingSignIdeal F) n d w
        (List.ofFn fun i => F.encode d (ringElems i))
        (List.ofFn fun i => F.encScalar d (sks i)) b)
      (fun req st => (aosIdealTblKernel F d w
        (List.ofFn fun i => F.encode d (ringElems i))
        (List.ofFn fun i => F.encScalar d (sks i)) b req st).map (Prod.map id Prod.fst))
      (toAOSTbl w) (aosIdealTblKernel_map_fst F n d w
        (List.ofFn fun i => F.encode d (ringElems i))
        (List.ofFn fun i => F.encScalar d (sks i)) b) hb []
    rw [← ProbOracleComp.runWith_withBadFlag_map_fst
      (aosIdealTblKernel F d w (List.ofFn fun i => F.encode d (ringElems i))
        (List.ofFn fun i => F.encScalar d (sks i)) b)
      _ (fun _ _ => rfl) prog (toAOSTbl w []) false] at hm
    simp only [← PMF.bind_pure_comp, Function.comp_def] at hm
    have hm1 := congrArg (fun p => p.bind fun (g, _) => PMF.pure (decide (g = b))) hm
    simpa [PMF.bind_bind] using hm1
  have hR : (ProbOracleComp.runWith
      (fun req st => (aosSimTblKernel F d w (List.ofFn fun i => F.encode d (ringElems i))
        ringElems req st).map (Prod.map id Prod.fst)) prog (toAOSTbl w [])).bind
        (fun (g, _) => PMF.pure (decide (g = b))) =
      (ProbOracleComp.runWith
        (OracleComp.withBadFlag (aosSimTblKernel F d w
          (List.ofFn fun i => F.encode d (ringElems i)) ringElems))
        prog (toAOSTbl w [], false)).bind fun (g, _) => PMF.pure (decide (g = b)) := by
    rw [← ProbOracleComp.runWith_withBadFlag_map_fst
      (aosSimTblKernel F d w (List.ofFn fun i => F.encode d (ringElems i)) ringElems)
      _ (fun _ _ => rfl) prog (toAOSTbl w []) false, PMF.bind_map]
    simp [Function.comp_def]
  rw [hL, hR]
  have hIU := ProbOracleComp.identicalUntilBad_withBadFlag
    (aosIdealTblKernel F d w (List.ofFn fun i => F.encode d (ringElems i))
      (List.ofFn fun i => F.encScalar d (sks i)) b)
    (aosSimTblKernel F d w (List.ofFn fun i => F.encode d (ringElems i)) ringElems)
    (fun req st aOut stOut =>
      aosIdealTblKernel_eq_sim_good F ringElems sks hkeys b req st aOut stOut)
  have hc := Game.closeTo_iff_coe_advantage_le.mp
    (hIU.closeTo_bind prog (toAOSTbl w [], false) (fun (g, _) => PMF.pure (decide (g = b))))
  rw [hIU.bad_eq] at hc
  refine ENNReal.coe_le_coe.mp (hc.trans ((aosSimTbl_bad_run_le F
    (List.ofFn fun i => F.encode d (ringElems i)) ringElems prog hb).trans_eq ?_))
  simp [one_div]

private lemma aosAnon_ideal_to_sim_key {n : ℕ} {d : F.Desc} {w m B : ℕ} [NeZero m]
    (ringElems : Fin m → F.Carrier d) (sks : Fin m → ZMod (F.order d))
    (hkeys : ∀ i, ringElems i = sks i • F.generator d)
    (ringW skWords : List (List Bool))
    (hrW : ringW = List.ofFn fun i => F.encode d (ringElems i))
    (hskW : skWords = List.ofFn fun i => F.encScalar d (sks i))
    (prog : FunctionOracleComp Bool Bool) (hb : ProbOracleComp.IsQueryBounded prog B) :
    Game.advantage
      ((PMF.uniformOfFintype Bool).bind fun b =>
        (ProbOracleComp.runWith
          (ringAnonStep F (fun _ => aosRingSignIdeal F) n d w ringW skWords b)
          prog []).bind fun (g, _) => PMF.pure (decide (g = b)))
      (PMF.uniformOfFintype Bool) ≤
      ((B * m * B + (B * m).choose 2 : ℕ) : ℝ≥0) * (1 / F.order d : ℝ≥0) := by
  subst hrW; subst hskW
  have hU := aosAnon_sim_eq_uniform F (w := w)
    (List.ofFn fun i => F.encode d (ringElems i)) ringElems prog
  conv => lhs; rhs; rw [← hU]
  exact Game.advantage_bind_le_of_support _ _ _ fun b _ =>
    aosAnon_ideal_to_sim_key_bit F ringElems sks hkeys b prog hb

private lemma aosAnon_ideal_to_sim {n : ℕ} {d : F.Desc} {w m B : ℕ} [NeZero m]
    (dist : (List (List Bool) × List (List Bool)) → FunctionOracleComp Bool Bool)
    (hb : ∀ keys, ProbOracleComp.IsQueryBounded (dist keys) B) :
    Game.advantage
      ((ringIdealKeyGen F d m).bind fun keys => (PMF.uniformOfFintype Bool).bind fun b =>
        (ProbOracleComp.runWith
          (ringAnonStep F (fun _ => aosRingSignIdeal F) n d w keys.1 keys.2 b)
          (dist keys) []).bind fun (g, _) => PMF.pure (decide (g = b)))
      (PMF.uniformOfFintype Bool) ≤
      ((B * m * B + (B * m).choose 2 : ℕ) : ℝ≥0) * (1 / F.order d : ℝ≥0) := by
  conv => lhs; rhs; rw [← PMF.bind_const (ringIdealKeyGen F d m) (PMF.uniformOfFintype Bool)]
  refine Game.advantage_bind_le_of_support _ _ _ fun keys hk => ?_
  obtain ⟨hlen, hlen2, hmem⟩ := mem_support_ringIdealKeyGen F hk
  let sks : Fin m → ZMod (F.order d) := fun i => Classical.choose (hmem i)
  have hrW : keys.1 = List.ofFn fun i => F.encode d (sks i • F.generator d) := by
    refine List.ext_getElem (by simp [hlen]) fun i hi _ => ?_
    have hsp : keys.1[i]? = some (F.encode d (sks ⟨i, hlen ▸ hi⟩ • F.generator d)) :=
      (Classical.choose_spec (hmem ⟨i, hlen ▸ hi⟩)).1
    exact Option.some.inj (by simpa [List.getElem?_eq_getElem hi] using hsp)
  have hskW : keys.2 = List.ofFn fun i => F.encScalar d (sks i) := by
    refine List.ext_getElem (by simp [hlen2]) fun i hi _ => ?_
    have hsp : keys.2[i]? = some (F.encScalar d (sks ⟨i, hlen2 ▸ hi⟩)) :=
      (Classical.choose_spec (hmem ⟨i, hlen2 ▸ hi⟩)).2
    exact Option.some.inj (by simpa [List.getElem?_eq_getElem hi] using hsp)
  exact aosAnon_ideal_to_sim_key F (fun i => sks i • F.generator d) sks (fun _ => rfl)
    keys.1 keys.2 hrW hskW (dist keys) (hb keys)

private lemma aosAnonGame_bound_of_bounded {n : ℕ} {d : F.Desc} {w m B : ℕ} [NeZero m]
    (dist : (List (List Bool) × List (List Bool)) → FunctionOracleComp Bool Bool)
    (hb : ∀ keys, ProbOracleComp.IsQueryBounded (dist keys) B) :
    Game.advantage
      (do
        let keys ← ProbComp.eval (ringKeyGen F n d m)
        let b ← PMF.uniformOfFintype Bool
        let (guess, _) ← ProbOracleComp.runWith
          (ringAnonStep F (aosRingSign F) n d w keys.1 keys.2 b) (dist keys) []
        return decide (guess = b))
      (PMF.uniformOfFintype Bool) ≤
      (m : ℝ≥0) * (1 / 2 ^ n : ℝ≥0) +
        (B : ℝ≥0) * (((m + 1 : ℕ) : ℝ≥0) * (1 / 2 ^ n : ℝ≥0)) +
        ((B * m * B + (B * m).choose 2 : ℕ) : ℝ≥0) * (1 / F.order d : ℝ≥0) := by
  let g0 : Game := (ProbComp.eval (ringKeyGen F n d m)).bind fun keys =>
    (PMF.uniformOfFintype Bool).bind fun b =>
      (ProbOracleComp.runWith (ringAnonStep F (aosRingSign F) n d w keys.1 keys.2 b)
        (dist keys) []).bind fun (g, _) => PMF.pure (decide (g = b))
  let g1 : Game := (ringIdealKeyGen F d m).bind fun keys =>
    (PMF.uniformOfFintype Bool).bind fun b =>
      (ProbOracleComp.runWith (ringAnonStep F (aosRingSign F) n d w keys.1 keys.2 b)
        (dist keys) []).bind fun (g, _) => PMF.pure (decide (g = b))
  let g2 : Game := (ringIdealKeyGen F d m).bind fun keys =>
    (PMF.uniformOfFintype Bool).bind fun b =>
      (ProbOracleComp.runWith
        (ringAnonStep F (fun _ => aosRingSignIdeal F) n d w keys.1 keys.2 b)
        (dist keys) []).bind fun (g, _) => PMF.pure (decide (g = b))
  have h1 : Game.advantage g0 g1 ≤ (m : ℝ≥0) * (1 / 2 ^ n : ℝ≥0) :=
    Game.closeTo_iff_advantage_le.mp
      (Game.closeTo_iff_advantage_le.mpr
        (Game.advantage_bind_le_of_closeTo (closeTo_ringKeyGen F n d m) _)).symm
  have hc1 := Game.closeTo_iff_advantage_le.mpr h1
  have hc2 := Game.closeTo_iff_advantage_le.mpr
    (aosAnon_real_to_ideal F (n := n) (d := d) (w := w) (m := m) dist hb)
  have hc3 := Game.closeTo_iff_advantage_le.mpr
    (aosAnon_ideal_to_sim F (n := n) (d := d) (w := w) (m := m) dist hb)
  simpa only [g0, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, add_assoc] using
    Game.closeTo_iff_advantage_le.mp ((hc1.trans hc2).trans hc3)

private lemma aosAnon_replay_bound {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ)
    {dist : ℕ → List Bool → FunctionOracleComp Bool Bool}
    (hclk : ∀ n pk, pk.length ≤ keyC * (n + 1) ^ keyD →
      c * ((encProd encUnary encBits (n, pk)).length + 1) ^ e ≤
        savedCoinBudget c e keyC keyD n)
    (hreplay : ∀ n pk, pk.length ≤ keyC * (n + 1) ^ keyD →
      ∀ (Store : Type) (oracle : Bool × List Bool → StateT Store PMF (List Bool)) s,
        ProbOracleComp.runWith oracle (encBool <$> dist n pk) s =
          (BitString.uniformList (savedCoinBudget c e keyC keyD n)).bind
            fun coins => ProbOracleComp.runWith oracle
              (machine.runCoins (fun op word => ProbOracleComp.query (op, word))
                (coins.take (c * ((encProd encUnary encBits (n, pk)).length + 1) ^ e))
                (encProd encUnary encBits (n, pk))) s)
    (n : ℕ) (d : F.Desc) (w m : ℕ) [NeZero m] (hwq : 2 ^ w ≤ F.order d)
    (hlen : ∀ keys ∈ (ProbComp.eval (ringKeyGen F n d m)).support,
      (encProd F.encDesc (encProd (encList encBits) (encList encBits))
        (d, keys.1, keys.2)).length ≤ keyC * (n + 1) ^ keyD) :
    let budget := savedCoinBudget c e keyC keyD
    Game.advantage (do
      let keys ← ProbComp.eval (ringKeyGen F n d m)
      let b ← PMF.uniformOfFintype Bool
      let (g, _) ← ProbOracleComp.runWith
        (ringAnonStep F (aosRingSign F) n d w keys.1 keys.2 b)
        (dist n (encProd F.encDesc (encProd (encList encBits) (encList encBits))
          (d, keys.1, keys.2))) []
      return decide (g = b)) (PMF.uniformOfFintype Bool) ≤
      ((m : ℝ≥0) * (1 / 2 ^ n : ℝ≥0) +
        (budget n : ℝ≥0) * (((m + 1 : ℕ) : ℝ≥0) * (1 / 2 ^ n : ℝ≥0)) +
        ((budget n * m * budget n + (budget n * m).choose 2 : ℕ) : ℝ≥0) * (1 / 2 ^ w : ℝ≥0)) :=
  ringAnon_replay_bound F machine c e keyC keyD (aosRingSign F) hclk hreplay n d w m hlen _
    fun rdist hrb => (aosAnonGame_bound_of_bounded F rdist hrb).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (one_div_le_one_div_of_le (by positivity : (0 : ℝ≥0) < 2 ^ w) (by exact_mod_cast hwq))
        bot_le))

/-- **Unconditional adaptive fixed-ring word-ROM signer anonymity of homogeneous Schnorr AOS ring
signatures**: even when given all secret keys `(d, ringW, skWords)` of the honestly sampled ring
and adaptive challenge signing oracle `(i0, i1, msg)`, no uniform oracle-PPT distinguisher can gain
non-negligible advantage over `1/2`, bridging `AOSRingSig.aosSignDist_eq` through the adaptive lazy
random oracle via `UntilBad.Flag`. -/
theorem aosRingAnonymous {setup : ℕ → ProbComp F.Desc}
    (hsetup : ∃ c₀ e₀, ∀ n d, d ∈ (ProbComp.eval (setup n)).support →
      (F.encDesc d).length ≤ c₀ * (n + 1) ^ e₀)
    {w ringSize : ℕ → ℕ}
    (hwq : ∀ n d, d ∈ (ProbComp.eval (setup n)).support → 2 ^ w n ≤ F.order d)
    (hchallenge : Negligible fun n => (1 / 2 ^ w n : ℝ≥0))
    (hringPos : ∀ n, 0 < ringSize n) (hringPoly : PolynomiallyBounded ringSize) :
    RingAnonymous F (aosRingSign F) setup w ringSize := by
  intro dist hdist
  obtain ⟨keyC, keyD, hkeyLen⟩ := exists_poly_length_ringKeyGen F hsetup hringPoly
  obtain ⟨k, Control, hfinite, machine, c, e, -, hclk, hreplay⟩ :=
    hdist.exists_savedCoins_of_length_le keyC keyD
  let budget := savedCoinBudget c e keyC keyD
  have hbound : ∀ n, (Game.advantage (ringAnonGame F (aosRingSign F) setup w ringSize dist n)
      (PMF.uniformOfFintype Bool) : ℝ) ≤
      (ringSize n : ℝ) * (1 / 2 ^ n : ℝ) +
        (budget n : ℝ) * (((ringSize n + 1 : ℕ) : ℝ) * (1 / 2 ^ n : ℝ)) +
        ((budget n * ringSize n * budget n + (budget n * ringSize n).choose 2 : ℕ) : ℝ) *
          (1 / 2 ^ w n : ℝ) := fun n => by
    have : NeZero (ringSize n) := ⟨(hringPos n).ne'⟩
    have hadv := Game.advantage_bind_le_of_support (ProbComp.eval (setup n)) _ _ fun d hd =>
      aosAnon_replay_bound F machine c e keyC keyD hclk hreplay n d (w n)
        (ringSize n) (hwq n d hd) fun keys hk => (hkeyLen n d keys hd hk).2
    have hadv' : Game.advantage (ringAnonGame F (aosRingSign F) setup w ringSize dist n)
        (PMF.uniformOfFintype Bool) ≤
        ((ringSize n : ℝ≥0) * (1 / 2 ^ n : ℝ≥0) +
          (budget n : ℝ≥0) * (((ringSize n + 1 : ℕ) : ℝ≥0) * (1 / 2 ^ n : ℝ≥0)) +
          ((budget n * ringSize n * budget n + (budget n * ringSize n).choose 2 : ℕ) : ℝ≥0) *
            (1 / 2 ^ w n : ℝ≥0)) := by
      simpa only [ringAnonGame, PMF.bind_const, PMF.monad_bind_eq_bind,
        PMF.monad_pure_eq_pure] using hadv
    exact (NNReal.coe_le_coe.mpr hadv').trans_eq (by push_cast; rfl)
  negligible using hbound

end AOSSimulator

end Cslib.Crypto.Protocols.AOSRingSig
