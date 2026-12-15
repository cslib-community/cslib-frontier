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
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.CoinTape.QueryBounds
import CslibFrontier.Crypto.Game.HiddenBit
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation.CloseTo
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.UniformBound
import CslibFrontier.Probability.Product.Resample
import CslibFrontier.Probability.StatisticalDistance.Product
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PMFSwap

/-!
# Word-Level ROM Games and CDS Signer Anonymity

This module defines the word-level ROM EUF-CMA (`RingEUFCMA`) and adaptive full-key-exposure
signer anonymity (`RingAnonymous`) games together with ideal signing helpers and the CDS-style
word-ROM signer anonymity theorem `cdsRingAnonymous`.

## Main definitions

* `Cslib.Crypto.Protocols.AOSRingSig.ringEufCmaGame`,
  `Cslib.Crypto.Protocols.AOSRingSig.RingEUFCMA`: fixed-ring word-ROM EUF-CMA predicate.
* `Cslib.Crypto.Protocols.AOSRingSig.ringAnonGame`,
  `Cslib.Crypto.Protocols.AOSRingSig.RingAnonymous`: fixed-ring signer anonymity predicate.
* `Cslib.Crypto.Protocols.AOSRingSig.embedDL`: discrete-logarithm ring embedding helper.
* `Cslib.Crypto.Protocols.AOSRingSig.cdsRingSignIdeal`,
  `Cslib.Crypto.Protocols.AOSRingSig.aosRingSignIdeal`: ideal signing distributions.

## Main results

* `Cslib.Crypto.Protocols.AOSRingSig.cdsRingAnonymous`: CDS-style word-ROM signer anonymity.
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
  trans ((PMF.uniformOfFintype (Fin m)).bind fun jStar =>
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun α =>
        (PMF.uniformOfFintype (Fin m → ZMod (F.order d))).bind fun skRest =>
          PMF.pure (jStar, embedDL F (α • F.generator d) jStar skRest))
  · pmf_swap
  congr 1; funext jStar
  have hpi : (PMF.uniformOfFintype (ZMod (F.order d))).bind (fun α =>
      (PMF.uniformOfFintype (Fin m → ZMod (F.order d))).bind fun skRest =>
        PMF.pure (jStar, embedDL F (α • F.generator d) jStar skRest)) =
      (PMF.uniformOfFintype (Fin m → ZMod (F.order d))).bind fun sks =>
        PMF.pure (jStar, List.ofFn fun i => F.encode d (sks i • F.generator d)) := by
    conv_rhs => rw [← uniform_bind_update_eq F d jStar]
    simp only [pmf_norm]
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
  rw [hbind, heval, div_eq_mul_inv]
  ennreal_to_real

end Helpers

section IdealSigning

variable (F : PrimeOrderGroupFamily)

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

/-- Any `IsPPTOn` generator of `(ringW, skWords)` composed with a polynomially bounded setup and
ring size produces ring-key and full-key-exposure words of polynomially bounded length. -/
theorem exists_poly_length_ringKeyGen (F : PrimeOrderGroupFamily)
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
    (h : BitString w) (_ : Unit) : List Bool × Unit :=
  let q := decoderRingAnonQuery.decode req
  let idx := if b then q.i1 else q.i0
  let commits := cdsCommitList F d (F.encode d (F.generator d)) ringW idx c.1.val
    (List.ofFn fun i => (c.2.1 i).val) (List.ofFn fun i => (c.2.2 i).val)
  (cdsFinishSig (F.order d) idx (ofBits (skWords.getD idx [])) c.1.val commits
    (List.ofFn fun i => (c.2.1 i).val) (List.ofFn fun i => (c.2.2 i).val) (List.ofFn h), ())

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
        (false, req) c).map (fun (a, c') => (a, (c', ()))) =
      OracleComp.interpret
        (RandomOracle.lazyProgramHandler (PMF.uniformOfFintype (BitString w))
          (cdsAnonActive ringW.length) (fun _ _ _ => PMF.pure ([], (() : Unit)))
          (cdsAnonSamplePre F d ringW.length) (cdsAnonPoint F d ringW b)
          (cdsAnonFinish F d w ringW skWords b))
        (ROMSignature.wordQuery (encBitString w) false req) (c, ()) := by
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
  simp only [pmf_norm, Function.comp_def]
  refine congrArg (PMF.bind _) (funext fun r => congrArg (PMF.bind _) (funext fun cs =>
    congrArg (PMF.bind _) (funext fun ss => congrArg (PMF.bind _) (funext fun res => ?_))))
  simp only [Prod.map, List.take_of_length_le (by simp : (List.ofFn res.1).length ≤ w)]
  rfl

private lemma cdsAnonStep_eq_lazy {α : Type} (n : ℕ) (d : F.Desc) (w : ℕ)
    (ringW skWords : List (List Bool)) (b : Bool) (prog : FunctionOracleComp Bool α)
    (cache : List (List Bool × BitString w)) :
    (ProbOracleComp.runWith (ringAnonStep F (fun _ => cdsRingSignIdeal F) n d w ringW skWords b)
        prog cache).map (fun (a, c) => (a, (c, ()))) =
      ProbOracleComp.runWith
        (RandomOracle.lazyProgramHandler (PMF.uniformOfFintype (BitString w))
          (cdsAnonActive ringW.length) (fun _ _ _ => PMF.pure ([], (() : Unit)))
          (cdsAnonSamplePre F d ringW.length) (cdsAnonPoint F d ringW b)
          (cdsAnonFinish F d w ringW skWords b))
        (ROMSignature.routeWordProgram (encBitString w) prog) (cache, ()) := by
  have hstep : ∀ (q : Bool × List Bool) (c : List (List Bool × BitString w)),
      (ringAnonStep F (fun _ => cdsRingSignIdeal F) n d w ringW skWords b q c).map
          (fun (a, c') => (a, (c', ()))) =
        OracleComp.interpret
          (RandomOracle.lazyProgramHandler (PMF.uniformOfFintype (BitString w))
            (cdsAnonActive ringW.length) (fun _ _ _ => PMF.pure ([], (() : Unit)))
            (cdsAnonSamplePre F d ringW.length) (cdsAnonPoint F d ringW b)
            (cdsAnonFinish F d w ringW skWords b))
          (ROMSignature.wordQuery (encBitString w) q.1 q.2) (c, ()) := by
    rintro ⟨op, req⟩ c
    cases op with
    | true =>
      dsimp only [ringAnonStep, ROMSignature.wordQuery]
      rw [ite_eq_left_iff.mpr (fun h => absurd rfl h), OracleComp.interpret_map,
        OracleComp.interpret_query]
      change PMF.map _ _ = StateT.run (⇑(encBitString w) <$> _) (c, ())
      rw [StateT.run_map]
      simp only [RandomOracle.lazyProgramHandler, encBitString_apply,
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
    ProbOracleComp.run_interpret_map_state _ _ (fun c => (c, ()))]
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
        List Bool × List (List Bool × BitString w) × Unit := fun sig =>
      let commits := List.ofFn fun i : Fin m => F.encode d (sig.commit i)
      let sigW := encCDSRingSigWord ⟨commits,
        List.ofFn fun i => F.encScalar d (sig.chal i),
        List.ofFn fun i => F.encScalar d (sig.resp i)⟩
      (sigW, (encRingHashInput ⟨ringW, msg, encList encBits commits⟩, h) :: cache, ())
    ((PMF.uniformOfFintype (ZMod (F.order d) × (Fin m → ZMod (F.order d)) ×
        (Fin m → ZMod (F.order d)))).map fun c =>
      let commits := cdsCommitList F d (F.encode d (F.generator d)) ringW π.val c.1.val
        (List.ofFn fun i => (c.2.1 i).val) (List.ofFn fun i => (c.2.2 i).val)
      (cdsFinishSig (F.order d) π.val (ofBits (skWords.getD π.val [])) c.1.val commits
        (List.ofFn fun i => (c.2.1 i).val) (List.ofFn fun i => (c.2.2 i).val) (List.ofFn h),
        (encRingHashInput ⟨ringW, msg, encList encBits commits⟩, h) :: cache, ())) =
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
        (cdsAnonActive keys.1.length) (fun _ _ _ => PMF.pure ([], (() : Unit)))
        (cdsAnonSamplePre F d keys.1.length) (cdsAnonPoint F d keys.1 b)
        (cdsAnonFinish F d w keys.1 keys.2 b) =
      RandomOracle.overwriteProgramHandler (PMF.uniformOfFintype (BitString w))
        (cdsAnonActive keys.1.length) (fun _ _ _ => PMF.pure ([], (() : Unit)))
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
      have hsw (b0 : Bool) :
          ((PMF.uniformOfFintype (ZMod (F.order d) × (Fin keys.1.length → ZMod (F.order d)) ×
              (Fin keys.1.length → ZMod (F.order d)))).bind fun c =>
            (PMF.uniformOfFintype (BitString w)).bind fun h =>
              PMF.pure ((cdsAnonFinish F d w keys.1 keys.2 b0 req c h ()).1,
                (cdsAnonPoint F d keys.1 b0 req c, h) :: cache, ())) =
            ((PMF.uniformOfFintype (BitString w)).bind fun h =>
              (PMF.uniformOfFintype (ZMod (F.order d) × (Fin keys.1.length → ZMod (F.order d)) ×
                (Fin keys.1.length → ZMod (F.order d)))).bind fun c =>
                PMF.pure ((cdsAnonFinish F d w keys.1 keys.2 b0 req c h ()).1,
                  (cdsAnonPoint F d keys.1 b0 req c, h) :: cache, ())) := by
        pmf_swap
      rw [hsw b, hsw false]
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
            (cdsAnonActive keys.1.length) (fun _ _ _ => PMF.pure ([], (() : Unit)))
            (cdsAnonSamplePre F d keys.1.length) (cdsAnonPoint F d keys.1 b)
            (cdsAnonFinish F d w keys.1 keys.2 b))
          (ROMSignature.routeWordProgram (encBitString w) (dist keys)) ([], ())).bind
          fun (g, _) => PMF.pure (decide (g = b))) ≤
      ((B * B + B.choose 2 : ℕ) : ℝ≥0) * (1 / F.order d : ℝ≥0) := by
  refine Game.advantage_bind_le_of_support _ _ _ fun keys hk =>
    Game.advantage_bind_le_of_support _ _ _ fun b _ => ?_
  have hlazy : ((ProbOracleComp.runWith
      (ringAnonStep F (fun _ => cdsRingSignIdeal F) n d w keys.1 keys.2 b)
      (dist keys) []).bind fun (gw, _) => PMF.pure (decide (gw = b))) =
      ((ProbOracleComp.runWith (RandomOracle.lazyProgramHandler (PMF.uniformOfFintype (BitString w))
        (cdsAnonActive keys.1.length) (fun _ _ _ => PMF.pure ([], (() : Unit)))
        (cdsAnonSamplePre F d keys.1.length) (cdsAnonPoint F d keys.1 b)
        (cdsAnonFinish F d w keys.1 keys.2 b))
        (ROMSignature.routeWordProgram (encBitString w) (dist keys)) ([], ())).bind
        fun (gw, _) => PMF.pure (decide (gw = b))) := by
    rw [← cdsAnonStep_eq_lazy, PMF.bind_map]; rfl
  rw [hlazy]
  obtain ⟨hqS, hqH⟩ := ROMSignature.isCostBounded_routeWord (encBitString w) (hb keys)
  have hadv :=
    RandomOracle.advantage_runWith_lazyProgramHandler_overwriteProgramHandler_choose_two_le
    (PMF.uniformOfFintype (BitString w)) (cdsAnonActive keys.1.length)
    (fun _ _ _ => PMF.pure ([], (() : Unit))) (cdsAnonSamplePre F d keys.1.length)
    (cdsAnonPoint F d keys.1 b) (cdsAnonFinish F d w keys.1 keys.2 b)
    (δ := (1 / F.order d : ℝ≥0))
    (fun req hact y => by
      have h := Probability.PMF.uniformOfFintype_bind_map_le_inv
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
  have hstep := ProbOracleComp.closeTo_runWith_of_isQueryBounded
    (o₁ := ringAnonStep F (cdsRingSign F) n d w keys.1 keys.2 b)
    (o₂ := ringAnonStep F (fun _ => cdsRingSignIdeal F) n d w keys.1 keys.2 b)
    (fun q s => cdsRingSignIdeal_step_closeTo F keys.1 keys.2 hring hlen b q s)
    (hb keys) []
  exact Game.advantage_bind_le_of_closeTo (by simpa [ENNReal.coe_mul] using hstep) _

private lemma cdsAnon_overwrite_eq_uniform {d : F.Desc} {w m : ℕ} [NeZero m]
    (dist : (List (List Bool) × List (List Bool)) → FunctionOracleComp Bool Bool) :
    ((ringIdealKeyGen F d m).bind fun keys => (PMF.uniformOfFintype Bool).bind fun b =>
      (ProbOracleComp.runWith
        (RandomOracle.overwriteProgramHandler (PMF.uniformOfFintype (BitString w))
          (cdsAnonActive keys.1.length) (fun _ _ _ => PMF.pure ([], (() : Unit)))
          (cdsAnonSamplePre F d keys.1.length) (cdsAnonPoint F d keys.1 b)
          (cdsAnonFinish F d w keys.1 keys.2 b))
        (ROMSignature.routeWordProgram (encBitString w) (dist keys)) ([], ())).bind
        fun (g, _) => PMF.pure (decide (g = b))) =
      PMF.uniformOfFintype Bool := by
  have hbind : ((ringIdealKeyGen F d m).bind fun keys => (PMF.uniformOfFintype Bool).bind fun b =>
      (ProbOracleComp.runWith
        (RandomOracle.overwriteProgramHandler (PMF.uniformOfFintype (BitString w))
          (cdsAnonActive keys.1.length) (fun _ _ _ => PMF.pure ([], (() : Unit)))
          (cdsAnonSamplePre F d keys.1.length) (cdsAnonPoint F d keys.1 b)
          (cdsAnonFinish F d w keys.1 keys.2 b))
        (ROMSignature.routeWordProgram (encBitString w) (dist keys)) ([], ())).bind
        fun (g, _) => PMF.pure (decide (g = b))) =
      (ringIdealKeyGen F d m).bind fun _ => PMF.uniformOfFintype Bool := by
    refine PMF.bind_congr_on_support _ _ _ fun keys hk => ?_
    let ν : PMF Bool := (ProbOracleComp.runWith
      (RandomOracle.overwriteProgramHandler (PMF.uniformOfFintype (BitString w))
        (cdsAnonActive keys.1.length) (fun _ _ _ => PMF.pure ([], (() : Unit)))
        (cdsAnonSamplePre F d keys.1.length) (cdsAnonPoint F d keys.1 false)
        (cdsAnonFinish F d w keys.1 keys.2 false))
      (ROMSignature.routeWordProgram (encBitString w) (dist keys)) ([], ())).map Prod.fst
    have hinner : ((PMF.uniformOfFintype Bool).bind fun b =>
        (ProbOracleComp.runWith
          (RandomOracle.overwriteProgramHandler (PMF.uniformOfFintype (BitString w))
            (cdsAnonActive keys.1.length) (fun _ _ _ => PMF.pure ([], (() : Unit)))
            (cdsAnonSamplePre F d keys.1.length) (cdsAnonPoint F d keys.1 b)
            (cdsAnonFinish F d w keys.1 keys.2 b))
          (ROMSignature.routeWordProgram (encBitString w) (dist keys)) ([], ())).bind
          fun (g, _) => PMF.pure (decide (g = b))) =
        (PMF.uniformOfFintype Bool).bind fun b => ν.map fun g => (g == b) := by
      refine congrArg (PMF.bind _) (funext fun b => ?_)
      rw [cdsOverwriteStep_eq_of_bool F keys hk b]
      simp [ν, ← PMF.bind_pure_comp, Function.comp_def, PMF.bind_bind, Bool.beq_eq_decide_eq]
    rw [hinner]
    exact Game.uniform_bool_bind_map_beq_const ν
  rw [hbind, PMF.bind_const]

/-- Replacing real `ringKeyGen` by uniform `ringIdealKeyGen` in `ringAnonGame` adds advantage at
most `m * (1 / 2 ^ n)`. -/
lemma advantage_ringAnonStep_ringKeyGen_ideal {n : ℕ} {d : F.Desc} {w m : ℕ}
    (signAlg : ℕ → F.Desc → ℕ → List (List Bool) → ℕ → List Bool → List Bool →
      FunctionOracleComp Unit (List Bool))
    (dist : (List (List Bool) × List (List Bool)) → FunctionOracleComp Bool Bool) :
    Game.advantage
      ((ProbComp.eval (ringKeyGen F n d m)).bind fun keys =>
        (PMF.uniformOfFintype Bool).bind fun b =>
          (ProbOracleComp.runWith (ringAnonStep F signAlg n d w keys.1 keys.2 b)
            (dist keys) []).bind fun (g, _) => PMF.pure (decide (g = b)))
      ((ringIdealKeyGen F d m).bind fun keys =>
        (PMF.uniformOfFintype Bool).bind fun b =>
          (ProbOracleComp.runWith (ringAnonStep F signAlg n d w keys.1 keys.2 b)
            (dist keys) []).bind fun (g, _) => PMF.pure (decide (g = b))) ≤
      (m : ℝ≥0) * (1 / 2 ^ n : ℝ≥0) :=
  Game.closeTo_iff_advantage_le.mp
    (Game.closeTo_iff_advantage_le.mpr
      (Game.advantage_bind_le_of_closeTo (closeTo_ringKeyGen F n d m) _)).symm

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
  have h1 := advantage_ringAnonStep_ringKeyGen_ideal F (n := n) (d := d) (w := w) (m := m)
    (cdsRingSign F) dist
  have h2 := cdsAnon_real_to_ideal F (n := n) (d := d) (w := w) (m := m) dist hb
  have h3 := cdsAnon_ideal_to_overwrite F (n := n) (d := d) (w := w) (m := m) dist hb
  have hg3 := cdsAnon_overwrite_eq_uniform F (d := d) (w := w) (m := m) dist
  have htri : Game.advantage
      ((ProbComp.eval (ringKeyGen F n d m)).bind fun keys =>
        (PMF.uniformOfFintype Bool).bind fun b =>
          (ProbOracleComp.runWith (ringAnonStep F (cdsRingSign F) n d w keys.1 keys.2 b)
            (dist keys) []).bind fun (g, _) => PMF.pure (decide (g = b)))
      (PMF.uniformOfFintype Bool) ≤
      (m : ℝ≥0) * (1 / 2 ^ n : ℝ≥0) +
        ((B : ℝ≥0) * (((2 * m + 1 : ℕ) : ℝ≥0) * (1 / 2 ^ n : ℝ≥0)) +
          ((B * B + B.choose 2 : ℕ) : ℝ≥0) * (1 / F.order d : ℝ≥0)) := by
    conv_lhs => arg 2; rw [← hg3]
    game_trans using [h1, h2, h3]
  simpa only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, add_assoc] using htri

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
    have hinner (b : Bool) :
        ((ProbOracleComp.runWith (ringAnonStep F signAlg n d w keys.1 keys.2 b)
            (dist n (encProd F.encDesc (encProd (encList encBits) (encList encBits))
              (d, keys.1, keys.2))) []).bind fun (g, _) => PMF.pure (decide (g = b))) =
          (BitString.uniformList (savedCoinBudget c e keyC keyD n)).bind fun coins =>
            (ProbOracleComp.runWith (ringAnonStep F signAlg n d w keys.1 keys.2 b)
              (let pk := encProd F.encDesc (encProd (encList encBits) (encList encBits))
                (d, keys.1, keys.2)
               if pk.length ≤ keyC * (n + 1) ^ keyD then
                 Decoder.bool.decode <$> machine.runCoins
                   (fun op word => ProbOracleComp.query (op, word))
                   (coins.take (c * ((encProd encUnary encBits (n, pk)).length + 1) ^ e))
                   (encProd encUnary encBits (n, pk))
               else pure false) []).bind fun (g, _) => PMF.pure (decide (g = b)) := by
      have hdec : (ProbOracleComp.runWith (ringAnonStep F signAlg n d w keys.1 keys.2 b)
          (dist n (encProd F.encDesc (encProd (encList encBits) (encList encBits))
            (d, keys.1, keys.2))) []) =
          (ProbOracleComp.runWith (ringAnonStep F signAlg n d w keys.1 keys.2 b)
            (encBool <$> dist n (encProd F.encDesc (encProd (encList encBits) (encList encBits))
              (d, keys.1, keys.2))) []).map (Prod.map Decoder.bool.decode id) := by
        rw [ProbOracleComp.runWith_map, PMF.map_comp]
        have hid : Prod.map Decoder.bool.decode (id : List (List Bool × BitString w) → _) ∘
            Prod.map encBool id = id := by
          ext ⟨b', c'⟩ <;> [exact Decoder.bool.decode_enc b'; rfl]
        rw [hid, PMF.map_id]
      rw [hdec, hreplay n _ hpk, PMF.map_bind, PMF.bind_bind]
      refine congrArg (PMF.bind _) (funext fun coins => ?_)
      rw [← ProbOracleComp.runWith_map]
      rw [ite_eq_left_iff.mpr (fun hn => absurd hpk hn)]
    simp_rw [hinner]
    pmf_swap
  rw [h1]
  simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
  pmf_swap

/-- Replay-based distance bound between the real and uniform anonymity games. -/
theorem ringAnon_replay_bound {k : ℕ} {Control : Type}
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
          ((machine.isCostBounded_runCoins
            (fun op word => (ProbOracleComp.query (op, word) :
              FunctionOracleComp Bool (List Bool)))
            1 (fun op word => ProbOracleComp.isCostBounded_query (fun _ => 1) (op, word))
            _ _).mono ?_)
        simpa only [Nat.mul_one, List.length_take] using
          (Nat.min_le_left _ _).trans (hclk n _ hlen')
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

end Cslib.Crypto.Protocols.AOSRingSig
