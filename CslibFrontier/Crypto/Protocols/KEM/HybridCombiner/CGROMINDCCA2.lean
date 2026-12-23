/-
Copyright (c) 2026 Chris Wood, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Wood, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.KEM.HybridCombiner.INDCCA2
public import CslibFrontier.Crypto.Protocols.KEM.HybridCombiner.UGROMINDCCA2
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.Oracle.SubstitutionGrowth
import CslibFrontier.Crypto.Computational.DiffieHellman.SampleExp
import CslibFrontier.Crypto.Game.UniformGuess
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT

/-!
# Traditional-Leg Pre+Post-Challenge ROM IND-CCA2 Security for CG

This module proves the traditional-leg pre- and post-challenge random-oracle IND-CCA2 security
theorem for the compact nominal-group hybrid KEM combiner CG (`c2priWordContext label`) under
`EncodedGapDH` of the traditional group family and computational `C2PRI` of the post-quantum KEM
([ConnollyBarnesGrubbs2026], Sections 5.5, 6.1.2, 6.1.3, and 6.2.1; PR `#130` Section 6.1.3).

Unlike UG (`qsfWordContext`), CG omits `ct_PQ` from the KDF context and therefore permits a
Phase-2 decapsulation query `(ct_PQ', ct_T*)` with `ct_PQ' ≠ ct_PQ*` to collide with the challenge
KDF input `q*` whenever `kemPQ.decaps n skPQ ct_PQ' = some ss_PQ*`. Reusing the DDH-oracle
simulation machinery of `UGROMINDCCA2.lean` and the shared parameterized lazy-ROM simulator and
averaging theorem of `ROMINDCCA2.lean`, `romSim_phase2_hit_cases` splits any challenge-query hit
into three mutually covering events:
1. a direct `.kdf` query exposing `ss_T*` (solved deterministically by `hybridROMToEncodedGapDH`),
2. a Phase-1 `.decaps` collision on `ct_T*` (bounded by `Q₁(n) / F.order d`), or
3. a Phase-2 `.decaps` query on `(ct_PQ', ct_T*)` with `ct_PQ' ≠ ct_PQ*` and
   `kemPQ.decaps n skPQ ct_PQ' = some ss_PQ*` (captured by the uniform strict-PPT `C2PRI`
   reduction `cgROMToPQC2PRI`).

## Main definitions

* `Cslib.Crypto.Protocols.KEM.HybridCombiner.cgROMToPQC2PRI`: explicit uniform strict-PPT
  reduction from a CG random-oracle adversary to `WordKEM.C2PRI` of the post-quantum component.

## Main results

* `Cslib.Crypto.Protocols.KEM.HybridCombiner.isPPTOn_cgROMToPQC2PRI`: uniform strict-PPT
  certificate for `cgROMToPQC2PRI`.
* `Cslib.Crypto.Protocols.KEM.HybridCombiner.EncodedGapDH.cgROMINDCCA2`: traditional-leg
  pre+post-challenge `HybridROMINDCCA2` security of CG (`c2priWordContext label`) from
  `EncodedGapDH` of the traditional group family and `WordKEM.C2PRI` of the post-quantum KEM.

## References

* [D. Connolly, R. Barnes, P. Grubbs, *Hybrid PQ/T Key Encapsulation
  Mechanisms*][ConnollyBarnesGrubbs2026], Sections 5.5, 6.1.2, 6.1.3, and 6.2.1 (commit
  `7f5e2c605c22`) and PR `#130` Section 6.1.3 (commit `f66e61012992`).
-/

public section

namespace Cslib.Crypto.Protocols.KEM.HybridCombiner

open Cslib Cslib.Crypto Probability Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### Section 1: Uniform Strict-PPT Reduction `cgROMToPQC2PRI` & Certificate -/

private theorem contextBindsTradCT_c2pri (kemPQ : WordKEM) (label : ℕ → List Bool) :
    ContextBindsTradCT kemPQ (c2priWordContext label) := by
  intro n pkPQ pkT ctPQ₁ ctPQ₂ ctT₁ ctT₂ _ _ heq
  simp only [c2priWordContext, List.append_assoc] at heq
  exact List.append_cancel_right heq

/-- Phase-2 decapsulation collision-recording hook passed to `hybridROMLazyHandler` and
`hybridROMFlaggedOracleHandler`. -/
private def cgRecordColl (ctPQStar ssPQStar ctTStar : List Bool)
    (ct : HybridCiphertext (List Bool) (List Bool)) (ssPQ : List Bool)
    (found : Option (List Bool)) : Option (List Bool) :=
  if (ct.trad == ctTStar) && (ssPQ == ssPQStar) && !(ct.pq == ctPQStar) then
    some ct.pq
  else found

/-- Phase-1 caller input for `cgC2PRIPhase1Run`. -/
private structure CGC2PRIPhase1Caller (F : PrimeOrderGroupFamily) where
  chal : C2PRIChallenge
  groupParameters : F.Desc
  bNat : ℕ
  pkT : List Bool

private enc_structure encCGC2PRIPhase1Caller (F : PrimeOrderGroupFamily) :
    CGC2PRIPhase1Caller F where
  chal : encC2PRIChallenge, groupParameters : F.encDesc, bNat : encNat, pkT : encBits

/-- Phase-2 caller input for `cgC2PRIPhase2Run`. -/
private structure CGC2PRIPhase2Caller (F : PrimeOrderGroupFamily) where
  chal : C2PRIChallenge
  groupParameters : F.Desc
  bNat : ℕ
  pkT : List Bool
  ctT : List Bool
  stA : List Bool
  state₁ : Option (List Bool) × List (List Bool × List Bool)
  kStar : List Bool

private enc_structure encCGC2PRIPhase2Caller (F : PrimeOrderGroupFamily) :
    CGC2PRIPhase2Caller F where
  chal : encC2PRIChallenge, groupParameters : F.encDesc, bNat : encNat, pkT : encBits,
  ctT : encBits, stA : encBits,
  state₁ : (encProd (encSilentOption encBits) (encMemoCache encBits encBits)),
  kStar : encBits

/-- Phase-1 lazy-ROM simulation runner inside `cgROMToPQC2PRI`. -/
private noncomputable def cgC2PRIPhase1Run (F : DecodablePrimeOrderGroupFamily)
    (elemToSS : F.Desc × List Bool → Option (List Bool))
    (kemPQ : WordKEM) (ctx : ContextInput → List Bool) (outLen : ℕ → ℕ)
    (A : HybridROMCCA2Adversary F.toPrimeOrderGroupFamily)
    (c : CGC2PRIPhase1Caller F.toPrimeOrderGroupFamily) :
    ProbComp (List Bool × (Option (List Bool) × List (List Bool × List Bool))) :=
  let env : HybridROMLazyEnv F.toPrimeOrderGroupFamily :=
    ⟨c.chal.secParam, c.groupParameters, c.bNat, c.chal.pk, c.chal.sk, c.pkT, none⟩
  (OracleComp.interpret
    (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
      (hybridROMLazyHandler F elemToSS kemPQ ctx outLen (fun _ _ f => f) env))
    (A.phase1 ⟨c.chal.secParam, c.groupParameters, c.chal.pk, c.pkT⟩)).run (none, [])

/-- Phase-2 lazy-ROM simulation runner inside `cgROMToPQC2PRI`. -/
private noncomputable def cgC2PRIPhase2Run (F : DecodablePrimeOrderGroupFamily)
    (elemToSS : F.Desc × List Bool → Option (List Bool))
    (kemPQ : WordKEM) (ctx : ContextInput → List Bool) (outLen : ℕ → ℕ)
    (A : HybridROMCCA2Adversary F.toPrimeOrderGroupFamily)
    (c : CGC2PRIPhase2Caller F.toPrimeOrderGroupFamily) :
    ProbComp (Bool × (Option (List Bool) × List (List Bool × List Bool))) :=
  let env : HybridROMLazyEnv F.toPrimeOrderGroupFamily :=
    ⟨c.chal.secParam, c.groupParameters, c.bNat, c.chal.pk, c.chal.sk, c.pkT,
      some (encHybridCiphertext ⟨c.chal.ct, c.ctT⟩)⟩
  (OracleComp.interpret
    (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
      (hybridROMLazyHandler F elemToSS kemPQ ctx outLen
        (cgRecordColl c.chal.ct c.chal.ss c.ctT) env))
    (A.phase2 ⟨c.chal.secParam, c.stA,
      ⟨c.groupParameters, c.chal.pk, c.pkT, c.chal.ct, c.ctT, c.kStar⟩⟩)).run c.state₁

/-- Explicit uniform strict-PPT `C2PRI` reduction against `kemPQ` extracted from a
`HybridROMCCA2Adversary` against CG: samples `d ← setupProb n`, `aNat, bNat ← F.sampleExp n d`,
simulates the KDF random oracle and hybrid decapsulation lazily using `bNat` and `elemToSS`, and
outputs any Phase-2 colliding PQ ciphertext `ct_PQ' ≠ ct_PQ*` decapsulating to `ss_PQ*`. -/
noncomputable def cgROMToPQC2PRI (F : DecodablePrimeOrderGroupFamily)
    (setupProb : ℕ → ProbComp F.Desc)
    (elemToSS : F.Desc × List Bool → Option (List Bool))
    (kemPQ : WordKEM) (ctx : ContextInput → List Bool) (outLen : ℕ → ℕ)
    (A : HybridROMCCA2Adversary F.toPrimeOrderGroupFamily)
    (chal : C2PRIChallenge) : ProbComp (List Bool) := do
  let d ← setupProb chal.secParam
  let aNat ← F.sampleExp chal.secParam d
  let bNat ← F.sampleExp chal.secParam d
  let gWord := F.encode d (F.generator d)
  let pkT := F.smul (d, bNat, gWord)
  let ctT := F.smul (d, aNat, gWord)
  let (stA, state₁) ← cgC2PRIPhase1Run F elemToSS kemPQ ctx outLen A ⟨chal, d, bNat, pkT⟩
  let kStar ← BitString.sampleList (outLen chal.secParam)
  let (_, state₂) ← cgC2PRIPhase2Run F elemToSS kemPQ ctx outLen A
    ⟨chal, d, bNat, pkT, ctT, stA, state₁, kStar⟩
  return state₂.1.getD []

private theorem isPPTOn_cgC2PRIPhase1Run {F : DecodablePrimeOrderGroupFamily}
    {elemToSS : F.Desc × List Bool → Option (List Bool)}
    {kemPQ : WordKEM} {ctx : ContextInput → List Bool} {outLen : ℕ → ℕ}
    (helem : ComputableInPolyTime elemToSS (encProd F.encDesc encBits) (encSilentOption encBits))
    (hEffPQ : kemPQ.Efficient) (hctx : ComputableInPolyTime ctx encContextInput encBits)
    (houtLen : ComputableInPolyTime outLen encUnary encUnary)
    {A : HybridROMCCA2Adversary F.toPrimeOrderGroupFamily} (hA : A.IsPPT) :
    IsPPTOn (encCGC2PRIPhase1Caller F.toPrimeOrderGroupFamily)
      (encProd encBits (encProd (encSilentOption encBits) (encMemoCache encBits encBits)))
      (cgC2PRIPhase1Run F elemToSS kemPQ ctx outLen A) := by
  let mkEnv (c : CGC2PRIPhase1Caller F.toPrimeOrderGroupFamily) :
      HybridROMLazyEnv F.toPrimeOrderGroupFamily :=
    ⟨c.chal.secParam, c.groupParameters, c.bNat, c.chal.pk, c.chal.sk, c.pkT, none⟩
  have hmk : ComputableInPolyTime mkEnv (encCGC2PRIPhase1Caller F.toPrimeOrderGroupFamily)
      (encHybridROMLazyEnv F.toPrimeOrderGroupFamily) := by realize_ppt [mkEnv]
  obtain ⟨g, hgPoly, hg⟩ := hybridROMLazyHandler_growth (encAux := encSilentOption encBits)
    (onDecaps := fun _ _ _ (f : Option (List Bool)) => f) (auxGrowth := fun _ _ => 0)
    hmk ⟨fun _ => 0, by fun_prop, fun _ => le_rfl⟩ (fun _ _ _ _ _ => Nat.le_add_right _ _)
    helem hEffPQ hctx houtLen
  unfold cgC2PRIPhase1Run
  exact hA.phase1.run_interpret_preprocess_of_bounded_growth
    (input := encCGC2PRIPhase1Caller F.toPrimeOrderGroupFamily)
    (operationEncoding := encFinEnum HybridROMOp)
    (stateEncoding := encProd (encSilentOption encBits) (encMemoCache encBits encBits))
    (prepare := fun c => ⟨c.chal.secParam, c.groupParameters, c.chal.pk, c.pkT⟩)
    (handler := fun c req st => hybridROMLazyHandler F elemToSS kemPQ ctx outLen
      (fun _ _ (f : Option (List Bool)) => f) (mkEnv c) req st)
    (initial := fun _ => (none, [])) (by realize_ppt)
    (isPPTOn_hybridROMLazyHandler (encAux := encSilentOption encBits) hmk
      (onDecaps := fun _ _ _ (f : Option (List Bool)) => f) (by realize_ppt)
      helem hEffPQ hctx houtLen)
    (ComputableInPolyTime.const (none, [])) (fun _ _ => True) (fun _ => trivial) hgPoly
    (fun c req st _ res hres => ⟨trivial, hg c req st res hres⟩)

private theorem isPPTOn_cgC2PRIPhase2Run {F : DecodablePrimeOrderGroupFamily}
    {elemToSS : F.Desc × List Bool → Option (List Bool)}
    {kemPQ : WordKEM} {ctx : ContextInput → List Bool} {outLen : ℕ → ℕ}
    (helem : ComputableInPolyTime elemToSS (encProd F.encDesc encBits) (encSilentOption encBits))
    (hEffPQ : kemPQ.Efficient) (hctx : ComputableInPolyTime ctx encContextInput encBits)
    (houtLen : ComputableInPolyTime outLen encUnary encUnary)
    {A : HybridROMCCA2Adversary F.toPrimeOrderGroupFamily} (hA : A.IsPPT) :
    IsPPTOn (encCGC2PRIPhase2Caller F.toPrimeOrderGroupFamily)
      (encProd encBool (encProd (encSilentOption encBits) (encMemoCache encBits encBits)))
      (cgC2PRIPhase2Run F elemToSS kemPQ ctx outLen A) := by
  let mkEnv (c : CGC2PRIPhase2Caller F.toPrimeOrderGroupFamily) :
      HybridROMLazyEnv F.toPrimeOrderGroupFamily :=
    ⟨c.chal.secParam, c.groupParameters, c.bNat, c.chal.pk, c.chal.sk, c.pkT,
      some (encHybridCiphertext ⟨c.chal.ct, c.ctT⟩)⟩
  have hmk : ComputableInPolyTime mkEnv (encCGC2PRIPhase2Caller F.toPrimeOrderGroupFamily)
      (encHybridROMLazyEnv F.toPrimeOrderGroupFamily) := by realize_ppt [mkEnv]
  have hcoll : ComputableInPolyTime
      (fun q : ((List Bool × List Bool × List Bool) ×
          HybridCiphertext (List Bool) (List Bool)) × List Bool × Option (List Bool) =>
        cgRecordColl q.1.1.1 q.1.1.2.1 q.1.1.2.2 q.1.2 q.2.1 q.2.2)
      (encProd (encProd (encProd encBits (encProd encBits encBits)) encHybridCiphertext)
        (encProd encBits (encSilentOption encBits)))
      (encSilentOption encBits) := by realize_ppt [cgRecordColl]
  have hon : ComputableInPolyTime
      (fun p : CGC2PRIPhase2Caller F.toPrimeOrderGroupFamily ×
          HybridCiphertext (List Bool) (List Bool) × List Bool × Option (List Bool) =>
        cgRecordColl p.1.chal.ct p.1.chal.ss p.1.ctT p.2.1 p.2.2.1 p.2.2.2)
      (encProd (encCGC2PRIPhase2Caller F.toPrimeOrderGroupFamily)
        (encProd encHybridCiphertext (encProd encBits (encSilentOption encBits))))
      (encSilentOption encBits) :=
    hcoll.comp
      (g := fun p : CGC2PRIPhase2Caller F.toPrimeOrderGroupFamily ×
          HybridCiphertext (List Bool) (List Bool) × List Bool × Option (List Bool) =>
        (((p.1.chal.ct, p.1.chal.ss, p.1.ctT), p.2.1), p.2.2.1, p.2.2.2))
      (by realize_ppt)
  have hauxPoly : PolyBounded
      (fun p : CGC2PRIPhase2Caller F.toPrimeOrderGroupFamily × List Bool =>
        (encProd (encCGC2PRIPhase2Caller F.toPrimeOrderGroupFamily) encBits p).length)
      (fun p => p.2.length + 1) :=
    ⟨fun m => m + 1, by fun_prop, fun p => Nat.add_le_add_right (by enc_len) 1⟩
  obtain ⟨g, hgPoly, hg⟩ := hybridROMLazyHandler_growth (encAux := encSilentOption encBits)
    (onDecaps := fun c => cgRecordColl c.chal.ct c.chal.ss c.ctT)
    (auxGrowth := fun _ w => w.length + 1) hmk hauxPoly (fun _ w _ aux hcan => by
      unfold cgRecordColl; split_ifs
      · have hpq : (decHybridCiphertext.decode w).pq.length ≤ w.length := by
          conv_rhs => rw [(beq_iff_eq.mp hcan).symm]
          enc_len [encHybridCiphertext_apply]
        simp only [encSilentOption_some, encBits_apply, List.length_cons]
        omega
      · omega) helem hEffPQ hctx houtLen
  have hHandler := isPPTOn_hybridROMLazyHandler (encAux := encSilentOption encBits)
    (onDecaps := fun c => cgRecordColl c.chal.ct c.chal.ss c.ctT) hmk hon helem hEffPQ hctx houtLen
  have hRes := hA.phase2.run_interpret_preprocess_of_bounded_growth
    (input := encCGC2PRIPhase2Caller F.toPrimeOrderGroupFamily)
    (operationEncoding := encFinEnum HybridROMOp)
    (stateEncoding := encProd (encSilentOption encBits) (encMemoCache encBits encBits))
    (prepare := fun c => ⟨c.chal.secParam, c.stA,
      ⟨c.groupParameters, c.chal.pk, c.pkT, c.chal.ct, c.ctT, c.kStar⟩⟩)
    (handler := fun c req st => hybridROMLazyHandler F elemToSS kemPQ ctx outLen
      (cgRecordColl c.chal.ct c.chal.ss c.ctT) (mkEnv c) req st)
    (initial := fun c => c.state₁) (by realize_ppt) hHandler
    (encCGC2PRIPhase2Caller_state₁_polyTime F.toPrimeOrderGroupFamily ComputableInPolyTime.id')
    (fun _ _ => True) (fun _ => trivial) hgPoly
    (fun c req st _ res hres => ⟨trivial, hg c req st res hres⟩)
  unfold cgC2PRIPhase2Run
  exact hRes

/-- **Uniform strict-PPT certificate** for `cgROMToPQC2PRI`. -/
theorem isPPTOn_cgROMToPQC2PRI {F : DecodablePrimeOrderGroupFamily}
    {setupProb : ℕ → ProbComp F.Desc} (hsetup : IsPPTOn encUnary F.encDesc setupProb)
    {elemToSS : F.Desc × List Bool → Option (List Bool)}
    (helem : ComputableInPolyTime elemToSS (encProd F.encDesc encBits) (encSilentOption encBits))
    {kemPQ : WordKEM} (hEffPQ : kemPQ.Efficient)
    {ctx : ContextInput → List Bool} (hctx : ComputableInPolyTime ctx encContextInput encBits)
    {outLen : ℕ → ℕ} (houtLen : ComputableInPolyTime outLen encUnary encUnary)
    {A : HybridROMCCA2Adversary F.toPrimeOrderGroupFamily} (hA : A.IsPPT) :
    IsPPTOn encC2PRIChallenge encBits
      (cgROMToPQC2PRI F setupProb elemToSS kemPQ ctx outLen A) := by
  have _ := F.computableInPolyTime_generator; have _ := F.computableInPolyTime_smul
  have _ := isPPTOn_cgC2PRIPhase1Run helem hEffPQ hctx houtLen hA
  have _ := isPPTOn_cgC2PRIPhase2Run helem hEffPQ hctx houtLen hA
  unfold cgROMToPQC2PRI
  realize_ppt

/-! ### Section 2: Flagged ROM Bridge & Coupled Phase-2 Simulation -/

/-- Deterministic Phase-2 collision-flag update shared by `cgPairSimHandler` and
`cgFlaggedROMHandler`. -/
private def cgNextFound (F : DecodablePrimeOrderGroupFamily) (kemPQ : WordKEM)
    (n : ℕ) (d : F.Desc) (skPQ ctPQStar ssPQStar ctTStar : List Bool)
    (req : HybridROMOp × List Bool) (found : Option (List Bool)) : Option (List Bool) :=
  match req.1 with
  | .kdf => found
  | .decaps =>
    let ct := decHybridCiphertext.decode req.2
    if (req.2 == encHybridCiphertext ⟨ctPQStar, ctTStar⟩) ||
        !(isCanonicalHybridCT req.2 && kemPQ.ctSpace n ct.pq) then found
    else
      match kemPQ.decaps n skPQ ct.pq with
      | none => found
      | some ssPQ =>
        if F.isElem (d, ct.trad) && (ct.trad == ctTStar) && (ssPQ == ssPQStar) &&
            !(ct.pq == ctPQStar) then
          some ct.pq
        else found

/-- Coupled Phase-2 simulation handler on `Option (List Bool) × List HybridROMSimEntry`: runs
`hybridROMSimHandler` on the table while updating `found` via `cgNextFound`. -/
private noncomputable def cgPairSimHandler (F : DecodablePrimeOrderGroupFamily)
    (E : SharedSecretEncoding F) (elemToSS : F.Desc × List Bool → Option (List Bool))
    (kemPQ : WordKEM) (ctx : ContextInput → List Bool) (outLen : ℕ → ℕ)
    (n : ℕ) (d : F.Desc) (pkPQ skPQ pkT ctPQStar ssPQStar ctTStar : List Bool)
    (b : ZMod (F.order d))
    (req : HybridROMOp × List Bool) (st : Option (List Bool) × List HybridROMSimEntry) :
    PMF (List Bool × (Option (List Bool) × List HybridROMSimEntry)) :=
  let found' := cgNextFound F kemPQ n d skPQ ctPQStar ssPQStar ctTStar req st.1
  (ProbComp.eval ((hybridROMSimHandler F elemToSS kemPQ ctx outLen n d pkPQ skPQ pkT
      (some (encHybridCiphertext ⟨ctPQStar, ctTStar⟩)) req st.2).run
    fun q => pure (encodedDDHFunctionOracle F E d b q.2))).map fun (r, t') => (r, (found', t'))

private theorem cgNextFound_preserves_win {F : DecodablePrimeOrderGroupFamily} {kemPQ : WordKEM}
    {n : ℕ} {d : F.Desc} {skPQ ctPQStar ssPQStar ctTStar : List Bool}
    {req : HybridROMOp × List Bool} {found : Option (List Bool)}
    (hprev : ∀ ct', found = some ct' → isC2PRIWin (kemPQ.toKEM n) skPQ ctPQStar ssPQStar ct' = true)
    {ct' : List Bool} (hct' : cgNextFound F kemPQ n d skPQ ctPQStar ssPQStar ctTStar req found =
      some ct') :
    isC2PRIWin (kemPQ.toKEM n) skPQ ctPQStar ssPQStar ct' = true := by
  rcases req with ⟨op, w⟩
  cases op with
  | kdf => exact hprev ct' hct'
  | decaps =>
    dsimp only [cgNextFound] at hct'
    split_ifs at hct' with hbad
    · exact hprev ct' hct'
    · cases hdPQ : kemPQ.decaps n skPQ (decHybridCiphertext.decode w).pq with
      | none => simp only [hdPQ] at hct'; exact hprev ct' hct'
      | some ssPQ =>
        simp only [hdPQ] at hct'
        split_ifs at hct' with hhit
        · obtain rfl := Option.some.inj hct'
          simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true',
            beq_eq_false_iff_ne] at hhit
          simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, not_or] at hbad
          have hsp : kemPQ.ctSpace n (decHybridCiphertext.decode w).pq = true :=
            Bool.eq_true_of_not_eq_false hbad.2.2
          simp [isC2PRIWin, WordKEM.toKEM, hsp, hdPQ, hhit.1.2, hhit.2]
        · exact hprev ct' hct'

private theorem cgNextFound_isSome_mono {F : DecodablePrimeOrderGroupFamily} {kemPQ : WordKEM}
    {n : ℕ} {d : F.Desc} {skPQ ctPQStar ssPQStar ctTStar : List Bool}
    (req : HybridROMOp × List Bool) {found : Option (List Bool)} (hs : found.isSome = true) :
    (cgNextFound F kemPQ n d skPQ ctPQStar ssPQStar ctTStar req found).isSome = true := by
  rcases req with ⟨op, w⟩
  cases op with
  | kdf => exact hs
  | decaps =>
    dsimp only [cgNextFound]
    split_ifs
    · exact hs
    · cases kemPQ.decaps n skPQ (decHybridCiphertext.decode w).pq with
      | none => exact hs
      | some ssPQ => dsimp only; split_ifs <;> simp [hs]

private theorem cgPairSimHandler_map_cache {F : DecodablePrimeOrderGroupFamily}
    {E : SharedSecretEncoding F} {elemToSS : F.Desc × List Bool → Option (List Bool)}
    {kemPQ : WordKEM} {ctx : ContextInput → List Bool} {outLen : ℕ → ℕ}
    (helem_eq : ∀ d (P : F.Carrier d), elemToSS (d, F.encode d P) = E.toSharedSecret d P)
    (hNonzero : ∀ d (P : F.Carrier d), P ≠ 0 → (E.toSharedSecret d P).isSome)
    (hWF : kemPQ.WellFormed) (hBind : ContextBindsTradCT kemPQ ctx)
    {n : ℕ} {d : F.Desc} {pkPQ skPQ pkT ctPQStar ssPQStar : List Bool}
    {a b : ZMod (F.order d)} (ha : a ≠ 0) (hb : b ≠ 0)
    (req : HybridROMOp × List Bool) (st : Option (List Bool) × List HybridROMSimEntry)
    (hvalid : ∀ e ∈ st.2, ValidROMSimEntry F E kemPQ ctx n d pkPQ skPQ pkT b e) :
    (cgPairSimHandler F E elemToSS kemPQ ctx outLen n d pkPQ skPQ pkT ctPQStar ssPQStar
        (F.encode d (a • F.generator d)) b req st).map
      (Prod.map id fun p => (p.1, simTableToCache F E d b p.2)) =
    hybridROMFlaggedOracleHandler F E kemPQ ctx outLen
      (cgRecordColl ctPQStar ssPQStar (F.encode d (a • F.generator d))) n d pkPQ skPQ pkT b
      (some (encHybridCiphertext ⟨ctPQStar, F.encode d (a • F.generator d)⟩)) req
      (st.1, simTableToCache F E d b st.2) := by
  let ctTStar := F.encode d (a • F.generator d)
  let found' := cgNextFound F kemPQ n d skPQ ctPQStar ssPQStar ctTStar req st.1
  have hstep := congrArg (PMF.map fun p : List Bool ×
      RandomOracle.Cache (fun _ : List Bool => List Bool) => (p.1, (found', p.2)))
    (hybridROMSimHandler_step_sim (outLen := outLen) helem_eq hNonzero hWF hBind hb
      (some (encHybridCiphertext ⟨ctPQStar, ctTStar⟩)) req st.2 hvalid)
  have hLHS : (cgPairSimHandler F E elemToSS kemPQ ctx outLen n d pkPQ skPQ pkT ctPQStar ssPQStar
      ctTStar b req st).map (Prod.map id fun p => (p.1, simTableToCache F E d b p.2)) =
      (hybridROMOracleHandler F E kemPQ ctx outLen n d pkPQ skPQ pkT b
        (some (encHybridCiphertext ⟨ctPQStar, ctTStar⟩)) req (simTableToCache F E d b st.2)).map
        (fun p => (p.1, (found', p.2))) := by
    simpa only [cgPairSimHandler, found', PMF.map_comp, Function.comp_def, Prod.map_apply,
      id_eq] using hstep
  rw [hLHS]
  rcases req with ⟨op, w⟩
  cases op with
  | kdf =>
    simp only [hybridROMFlaggedOracleHandler, hybridROMOracleHandler, routeHybridROMQuery, found',
      cgNextFound, ProbOracleComp.runWith_query]
  | decaps =>
    dsimp only [hybridROMFlaggedOracleHandler, hybridROMOracleHandler, routeHybridROMQuery, found',
      cgNextFound, cgRecordColl]
    by_cases hchal : w = encHybridCiphertext ⟨ctPQStar, ctTStar⟩
    · subst w; simp [ctTStar]
    · have hne1 : (w == encHybridCiphertext ⟨ctPQStar, F.encode d (a • F.generator d)⟩) = false :=
        beq_false_of_ne hchal
      have hne2 : (some (encHybridCiphertext ⟨ctPQStar, F.encode d (a • F.generator d)⟩) ==
          some w) = false := beq_false_of_ne (fun h => hchal (Option.some.inj h).symm)
      simp only [ctTStar, hne1, hne2, Bool.false_or]
      by_cases hok : (isCanonicalHybridCT w && kemPQ.ctSpace n (decHybridCiphertext.decode w).pq) =
          true
      · simp only [hok, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        cases kemPQ.decaps n skPQ (decHybridCiphertext.decode w).pq with
        | none => simp
        | some ssPQ =>
          cases hdec : F.decode d (decHybridCiphertext.decode w).trad with
          | none => simp [DecodablePrimeOrderGroupFamily.isElem, hdec]
          | some U =>
            have hUenc := F.encode_eq_of_decode_eq_some hdec
            have his : F.isElem (d, (decHybridCiphertext.decode w).trad) = true := by
              simp [DecodablePrimeOrderGroupFamily.isElem, hdec]
            simp only [Option.bind_some, his, Bool.true_and, Bool.and_self, Bool.not_true,
              Bool.false_eq_true, ↓reduceIte]
            cases hssT : E.toSharedSecret d (b • U) with
            | none =>
              have hUne : (decHybridCiphertext.decode w).trad ≠ ctTStar := fun heq => by
                have hUa : U = a • F.generator d := F.encode_injective d (hUenc.symm.trans heq)
                have hsome := hNonzero d _
                  (F.toPrimeOrderGroupFamily.smul_ne_zero_of_ne_zero d hb
                    (F.toPrimeOrderGroupFamily.smul_ne_zero_of_ne_zero d ha
                      (F.generator_ne_zero d)))
                simp [← hUa, hssT] at hsome
              dsimp only [ctTStar] at hUne
              simp [beq_false_of_ne hUne]
            | some ssT =>
              simp only [ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, PMF.map_comp,
                Function.comp_def]
              rfl
      · simp [hok]

private theorem cgPairSimHandler_preserves {F : DecodablePrimeOrderGroupFamily}
    {E : SharedSecretEncoding F} {elemToSS : F.Desc × List Bool → Option (List Bool)}
    {kemPQ : WordKEM} {ctx : ContextInput → List Bool} {outLen : ℕ → ℕ}
    (hNonzero : ∀ d (P : F.Carrier d), P ≠ 0 → (E.toSharedSecret d P).isSome)
    {n : ℕ} {d : F.Desc} {pkPQ skPQ pkT ctPQStar ssPQStar ctTStar : List Bool}
    {b : ZMod (F.order d)} (hb : b ≠ 0) (t₁ : List HybridROMSimEntry)
    (req : HybridROMOp × List Bool) (st : Option (List Bool) × List HybridROMSimEntry)
    (hinv : (∀ e ∈ st.2, ValidROMSimEntry F E kemPQ ctx n d pkPQ skPQ pkT b e) ∧
      (∀ ct', st.1 = some ct' → isC2PRIWin (kemPQ.toKEM n) skPQ ctPQStar ssPQStar ct' = true) ∧
      (∀ e ∈ st.2, e ∉ t₁ → e.isDecaps = true → e.wordA = ssPQStar → e.wordB = ctTStar →
        st.1.isSome = true))
    (r : List Bool) (st' : Option (List Bool) × List HybridROMSimEntry)
    (hm : (r, st') ∈ (cgPairSimHandler F E elemToSS kemPQ ctx outLen n d pkPQ skPQ pkT
      ctPQStar ssPQStar ctTStar b req st).support) :
    (∀ e ∈ st'.2, ValidROMSimEntry F E kemPQ ctx n d pkPQ skPQ pkT b e) ∧
      (∀ ct', st'.1 = some ct' → isC2PRIWin (kemPQ.toKEM n) skPQ ctPQStar ssPQStar ct' = true) ∧
      (∀ e ∈ st'.2, e ∉ t₁ → e.isDecaps = true → e.wordA = ssPQStar → e.wordB = ctTStar →
        st'.1.isSome = true) := by
  simp only [cgPairSimHandler, PMF.mem_support_map_iff] at hm
  obtain ⟨⟨r₀, t'⟩, hsim, hEq⟩ := hm
  have hst1 : st'.1 = cgNextFound F kemPQ n d skPQ ctPQStar ssPQStar ctTStar req st.1 := by
    injection hEq with _ h
    exact (Prod.mk.inj h).1.symm
  have hst2 : st'.2 = t' := by
    injection hEq with _ h
    exact (Prod.mk.inj h).2.symm
  have hval' := hst2 ▸ hybridROMSimHandler_preserves_valid hNonzero hb _ req st.2 hinv.1
    (r₀, t') hsim
  have hwin' : ∀ ct', st'.1 = some ct' →
      isC2PRIWin (kemPQ.toKEM n) skPQ ctPQStar ssPQStar ct' = true :=
    fun ct' h => cgNextFound_preserves_win hinv.2.1 (hst1 ▸ h)
  have hmono : st.1.isSome = true → st'.1.isSome = true :=
    fun hs => hst1 ▸ cgNextFound_isSome_mono req hs
  refine ⟨hval', hwin', fun e he hnt1 hdec hA hB => ?_⟩
  rcases hybridROMSimHandler_table_cases (ProbOracleComp.mem_support_of_eval_run_pure hsim) with
    heq | ⟨_, _, ⟨_, heq⟩ | ⟨hop, hne, hcan, hsp, his, ssPQ, hdPQ, ⟨_, _, _, heq⟩ | ⟨_, heq⟩⟩⟩
  · dsimp only at heq
    exact hmono (hinv.2.2 e (heq ▸ hst2 ▸ he) hnt1 hdec hA hB)
  · dsimp only at heq
    rcases List.mem_cons.mp (heq ▸ hst2 ▸ he) with rfl | hm'
    · exact nomatch hdec
    · exact hmono (hinv.2.2 e hm' hnt1 hdec hA hB)
  · dsimp only at heq
    rcases List.mem_cons.mp (heq ▸ hst2 ▸ he) with rfl | hm'
    · exact nomatch hdec
    · exact hmono (hinv.2.2 e hm' hnt1 hdec hA hB)
  · dsimp only at heq
    rcases List.mem_cons.mp (heq ▸ hst2 ▸ he) with rfl | hm'
    · dsimp only at hA hB
      have hneW : req.2 ≠ encHybridCiphertext ⟨ctPQStar, ctTStar⟩ :=
        fun h => hne (congrArg some h.symm)
      have hnePQ : (decHybridCiphertext.decode req.2).pq ≠ ctPQStar := fun hpq => by
        have hct : decHybridCiphertext.decode req.2 = ⟨ctPQStar, ctTStar⟩ := by
          cases hd : decHybridCiphertext.decode req.2
          simp_all
        exact hneW ((beq_iff_eq.mp hcan).symm.trans (congrArg encHybridCiphertext hct))
      rcases req with ⟨op, w⟩
      cases hop
      rw [hB] at his
      rw [hst1]
      dsimp only [cgNextFound]
      simp only [beq_false_of_ne hneW, hcan, hsp, hdPQ, his, hA, hB, beq_false_of_ne hnePQ,
        beq_self_eq_true, Bool.false_or, Bool.and_self, Bool.not_true, Bool.not_false,
        Bool.false_eq_true, ↓reduceIte, Option.isSome_some]
    · exact hmono (hinv.2.2 e hm' hnt1 hdec hA hB)

/-! ### Section 3: CG Traditional-Leg ROM IND-CCA2 Theorem -/

/-- `C2PRI` win distribution of `cgROMToPQC2PRI` at fixed `(n, d, a, b)`, expressed using
`hybridROMFlaggedOracleHandler`. -/
private noncomputable def cgC2PRIAt (F : DecodablePrimeOrderGroupFamily)
    (E : SharedSecretEncoding F) (kemPQ : WordKEM) (ctx : ContextInput → List Bool)
    (outLen : ℕ → ℕ) (A : HybridROMCCA2Adversary F.toPrimeOrderGroupFamily)
    (n : ℕ) (d : F.Desc) (a b : ZMod (F.order d)) : Game :=
  (ProbComp.eval (kemPQ.keyGen n)).bind fun kPQ =>
  (ProbComp.eval (kemPQ.encaps n kPQ.1)).bind fun ePQ =>
  let pkT := F.encode d (b • F.generator d)
  let ctTStar := F.encode d (a • F.generator d)
  (ProbOracleComp.runWith
    (hybridROMFlaggedOracleHandler F E kemPQ ctx outLen (fun _ _ f => f) n d kPQ.1 kPQ.2 pkT b none)
    (A.phase1 ⟨n, d, kPQ.1, pkT⟩) (none, fun _ => none)).bind fun (stA, st₁) =>
  (BitString.uniformList (outLen n)).bind fun kStar =>
  (ProbOracleComp.runWith
    (hybridROMFlaggedOracleHandler F E kemPQ ctx outLen (cgRecordColl ePQ.2 ePQ.1 ctTStar) n d
      kPQ.1 kPQ.2 pkT b (some (encHybridCiphertext ⟨ePQ.2, ctTStar⟩)))
    (A.phase2 ⟨n, stA, ⟨d, kPQ.1, pkT, ePQ.2, ctTStar, kStar⟩⟩) st₁).map
    fun (_, st₂) => isC2PRIWin (kemPQ.toKEM n) kPQ.2 ePQ.2 ePQ.1 (st₂.1.getD [])

private theorem eval_c2priGame_cgROMToPQC2PRI_eq {F : DecodablePrimeOrderGroupFamily}
    {E : SharedSecretEncoding F} {setup : ℕ → PMF F.Desc} {setupProb : ℕ → ProbComp F.Desc}
    (hsetupEq : ∀ n, ProbComp.eval (setupProb n) = setup n)
    {elemToSS : F.Desc × List Bool → Option (List Bool)}
    (helem_eq : ∀ d (P : F.Carrier d), elemToSS (d, F.encode d P) = E.toSharedSecret d P)
    {kemPQ : WordKEM} {ctx : ContextInput → List Bool} {outLen : ℕ → ℕ}
    (A : HybridROMCCA2Adversary F.toPrimeOrderGroupFamily) (n : ℕ) :
    ProbComp.eval (c2priGame kemPQ
        (cgROMToPQC2PRI F setupProb elemToSS kemPQ ctx outLen A) n) =
      (setup n).bind fun d =>
      (ProbComp.eval (F.sampleExp n d)).bind fun aNat =>
      (ProbComp.eval (F.sampleExp n d)).bind fun bNat =>
        cgC2PRIAt F E kemPQ ctx outLen A n d (aNat : ZMod (F.order d))
          (bNat : ZMod (F.order d)) := by
  simp only [c2priGame, cgROMToPQC2PRI, cgC2PRIAt, ProbComp.eval_bind, ProbComp.eval_pure,
    hsetupEq, PMF.bind_bind, PMF.pure_bind]
  refine (Probability.PMF.bind_congr_on_support _ _ _ fun kPQ _ =>
    Probability.PMF.bind_congr_on_support _ _ _ fun ePQ _ =>
    Probability.PMF.bind_congr_on_support _ _ _ fun d _ =>
    Probability.PMF.bind_congr_on_support _ _ _ fun aNat _ =>
    Probability.PMF.bind_congr_on_support _ _ _ fun bNat _ => ?_).trans (by pmf_swap)
  let pkT := F.encode d ((bNat : ZMod (F.order d)) • F.generator d)
  let ctTStar := F.encode d ((aNat : ZMod (F.order d)) • F.generator d)
  simp only [F.smul_encode, cgC2PRIPhase1Run, cgC2PRIPhase2Run,
    ProbOracleComp.eval_run_interpret_eq_runWith, BitString.eval_sampleList]
  have h1 := ProbOracleComp.runWith_map_state _
    (hybridROMFlaggedOracleHandler F E kemPQ ctx outLen (fun _ _ (f : Option (List Bool)) => f)
      n d kPQ.1 kPQ.2 pkT (bNat : ZMod (F.order d)) none)
    (Prod.map (id : Option (List Bool) → Option (List Bool)) RandomOracle.ofList)
    (fun req st => hybridROMLazyHandler_step_map (fun _ _ (f : Option (List Bool)) => f)
      helem_eq req st)
    (A.phase1 ⟨n, d, kPQ.1, pkT⟩) (none, [])
  have hnil : RandomOracle.ofList ([] : List (List Bool × List Bool)) = fun _ => none := rfl
  simp only [Prod.map_apply, id_eq, hnil] at h1
  dsimp only [pkT] at h1
  rw [← h1, PMF.bind_map]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun (stA, state₁) _ =>
    Probability.PMF.bind_congr_on_support _ _ _ fun kStar _ => ?_
  have h2 := ProbOracleComp.runWith_map_state _
    (hybridROMFlaggedOracleHandler F E kemPQ ctx outLen (cgRecordColl ePQ.2 ePQ.1 ctTStar) n d
      kPQ.1 kPQ.2 pkT (bNat : ZMod (F.order d)) (some (encHybridCiphertext ⟨ePQ.2, ctTStar⟩)))
    (Prod.map id RandomOracle.ofList)
    (fun req st => hybridROMLazyHandler_step_map (cgRecordColl ePQ.2 ePQ.1 ctTStar) helem_eq req st)
    (A.phase2 ⟨n, stA, ⟨d, kPQ.1, pkT, ePQ.2, ctTStar, kStar⟩⟩) state₁
  dsimp only [pkT, ctTStar] at h2
  rw [← h2, PMF.map_comp, PMF.map]
  rfl

/-- Phase-2 pointwise 3-way bad-event bound from a fixed Phase-1 table `t₁` satisfying validity. -/
private theorem cg_phase2_pointwise_le {F : DecodablePrimeOrderGroupFamily}
    {E : SharedSecretEncoding F} {elemToSS : F.Desc × List Bool → Option (List Bool)}
    {kemPQ : WordKEM} {ctx : ContextInput → List Bool} (outLen : ℕ → ℕ)
    (helem_eq : ∀ d (P : F.Carrier d), elemToSS (d, F.encode d P) = E.toSharedSecret d P)
    (hNonzero : ∀ d (P : F.Carrier d), P ≠ 0 → (E.toSharedSecret d P).isSome)
    (hWF : kemPQ.WellFormed) (hBind : ContextBindsTradCT kemPQ ctx)
    (A : HybridROMCCA2Adversary F.toPrimeOrderGroupFamily)
    (n : ℕ) (d : F.Desc) {a b : ZMod (F.order d)} (ha : a ≠ 0) (hb : b ≠ 0)
    {kPQ ePQ : List Bool × List Bool} (hctLen : ePQ.2.length = kemPQ.ctLen n)
    {ssTStar : List Bool} (hss : E.toSharedSecret d ((a * b) • F.generator d) = some ssTStar)
    (stA kStar : List Bool) {t₁ : List HybridROMSimEntry}
    (hval1 : ∀ e ∈ t₁, ValidROMSimEntry F E kemPQ ctx n d kPQ.1 kPQ.2
      (F.encode d (b • F.generator d)) b e) :
    let pkT := F.encode d (b • F.generator d)
    let ctTStar := F.encode d (a • F.generator d)
    let qStar := encKDFInput ⟨ePQ.1, ssTStar, ctx ⟨n, ePQ.2, ctTStar, kPQ.1, pkT⟩⟩
    let simO := fun req t => ProbComp.eval ((hybridROMSimHandler F elemToSS kemPQ ctx outLen n d
      kPQ.1 kPQ.2 pkT (some (encHybridCiphertext ⟨ePQ.2, ctTStar⟩)) req t).run
      fun q => pure (encodedDDHFunctionOracle F E d b q.2))
    ((ProbOracleComp.runWith
        (hybridROMOracleHandler F E kemPQ ctx outLen n d kPQ.1 kPQ.2 pkT b
          (some (encHybridCiphertext ⟨ePQ.2, ctTStar⟩)))
        (A.phase2 ⟨n, stA, ⟨d, kPQ.1, pkT, ePQ.2, ctTStar, kStar⟩⟩)
        (simTableToCache F E d b t₁)).map
      fun (_, c₂) => decide (c₂ qStar ≠ none)) true ≤
    ((ProbOracleComp.runWith simO
        (A.phase2 ⟨n, stA, ⟨d, kPQ.1, pkT, ePQ.2, ctTStar, kStar⟩⟩) t₁).bind fun (_, t₂) =>
      (ProbComp.eval ((extractEncodedDHWord ctTStar t₂).run
        fun req => pure (encodedDDHFunctionOracle F E d b req.2))).map
        fun guess => decide (E.toSharedSecret d ((a * b) • F.generator d) = some guess)) true +
    (if ∃ e ∈ t₁, e.wordB = ctTStar then 1 else 0) +
    ((ProbOracleComp.runWith
        (hybridROMFlaggedOracleHandler F E kemPQ ctx outLen (cgRecordColl ePQ.2 ePQ.1 ctTStar) n d
          kPQ.1 kPQ.2 pkT b (some (encHybridCiphertext ⟨ePQ.2, ctTStar⟩)))
        (A.phase2 ⟨n, stA, ⟨d, kPQ.1, pkT, ePQ.2, ctTStar, kStar⟩⟩)
        (none, simTableToCache F E d b t₁)).map
      fun (_, st₂) => isC2PRIWin (kemPQ.toKEM n) kPQ.2 ePQ.2 ePQ.1 (st₂.1.getD [])) true := by
  intro pkT ctTStar qStar simO
  let pairO := cgPairSimHandler F E elemToSS kemPQ ctx outLen n d kPQ.1 kPQ.2 pkT
    ePQ.2 ePQ.1 ctTStar b
  let prog := A.phase2 ⟨n, stA, ⟨d, kPQ.1, pkT, ePQ.2, ctTStar, kStar⟩⟩
  have hPairSnd : (ProbOracleComp.runWith pairO prog (none, t₁)).map (Prod.map id Prod.snd) =
      ProbOracleComp.runWith simO prog t₁ :=
    ProbOracleComp.runWith_map_state pairO simO Prod.snd (fun req st => by
      simp only [pairO, cgPairSimHandler, simO, PMF.map_comp, Function.comp_def]
      exact PMF.map_id _) prog (none, t₁)
  have hPairFlag : (ProbOracleComp.runWith pairO prog (none, t₁)).map
        (Prod.map id fun p => (p.1, simTableToCache F E d b p.2)) =
      ProbOracleComp.runWith
        (hybridROMFlaggedOracleHandler F E kemPQ ctx outLen (cgRecordColl ePQ.2 ePQ.1 ctTStar) n d
          kPQ.1 kPQ.2 pkT b (some (encHybridCiphertext ⟨ePQ.2, ctTStar⟩)))
        prog (none, simTableToCache F E d b t₁) :=
    ProbOracleComp.runWith_map_state_of_invariant pairO _
      (fun p => (p.1, simTableToCache F E d b p.2))
      (fun st => ∀ e ∈ st.2, ValidROMSimEntry F E kemPQ ctx n d kPQ.1 kPQ.2 pkT b e)
      (fun req st hst r st' hm => by
        simp only [pairO, cgPairSimHandler, PMF.mem_support_map_iff] at hm
        obtain ⟨⟨r₀, t'⟩, hsim, hEq⟩ := hm
        exact (congrArg Prod.snd (Prod.mk.inj hEq).2) ▸
          hybridROMSimHandler_preserves_valid hNonzero hb _ req st.2 hst (r₀, t') hsim)
      (fun req st hst => cgPairSimHandler_map_cache helem_eq hNonzero hWF hBind ha hb req st hst)
      prog (none, t₁) hval1
  rw [← run_romSim_map_cache helem_eq hNonzero hWF hBind hb _ _ t₁ hval1,
    eval_romSimRun_eq_runWith, ← hPairSnd, ← hPairFlag]
  simp only [PMF.map_comp, PMF.bind_map, Function.comp_def]
  rw [PMF.map, PMF.map, PMF.bind_apply, PMF.bind_apply, PMF.bind_apply]
  rw [show (if ∃ e ∈ t₁, e.wordB = ctTStar then (1 : ℝ≥0∞) else 0) =
      ∑' y, (ProbOracleComp.runWith pairO prog (none, t₁)) y *
        (if ∃ e ∈ t₁, e.wordB = ctTStar then 1 else 0) by
    rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul], ← tsum_add, ← tsum_add]
  refine tsum_le_tsum fun ⟨bOut, found, t₂⟩ => ?_
  rw [← mul_add, ← mul_add]
  by_cases hy : (bOut, found, t₂) ∈ (ProbOracleComp.runWith pairO prog (none, t₁)).support
  · refine mul_le_mul_of_nonneg_left ?_ zero_le
    dsimp only [Function.comp_apply, Prod.map_apply, id_eq]
    by_cases hhit : simTableToCache F E d b t₂ qStar ≠ none
    · have hinv := ProbOracleComp.runWith_invariant pairO _
        (fun req st hs r st' hm => cgPairSimHandler_preserves hNonzero hb t₁ req st hs r st' hm)
        prog (none, t₁) ⟨hval1, (fun _ h => nomatch h), fun _ he hnt1 => absurd he hnt1⟩
        bOut (found, t₂) hy
      have hph2 := ProbOracleComp.runWith_invariant simO _
        (fun req t ht r t' hm => hybridROMSimHandler_phase2_entry _ t₁ req t ht r t' hm)
        prog t₁ (fun _ hm => Or.inl hm) bOut t₂
        (hPairSnd ▸ (PMF.mem_support_map_iff _ _ _).mpr ⟨(bOut, found, t₂), hy, rfl⟩)
      rcases romSim_phase2_hit_cases hWF hBind hctLen hinv.1 hph2 hhit with
        hKdf | hP1 | ⟨e, hem, hnt1, hdec, hA, hB, _⟩
      · rw [congrArg (· true) (eval_extractEncodedDHWord_of_mem hss hKdf), PMF.pure_apply_self]
        exact le_add_of_le_left (le_add_right (PMF.coe_le_one _ _))
      · simp only [hP1, ↓reduceIte]
        exact le_add_of_le_left (le_add_left (PMF.coe_le_one _ _))
      · obtain ⟨ct', hct'⟩ := Option.isSome_iff_exists.mp (hinv.2.2 e hem hnt1 hdec hA hB)
        dsimp only at hct'
        simp only [hct', Option.getD_some, hinv.2.1 ct' hct', PMF.pure_apply_self]
        exact le_add_left (PMF.coe_le_one _ _)
    · simp [hhit, PMF.pure_apply]
  · simp only [PMF.mem_support_iff, not_not] at hy
    simp [hy]

/-- Pointwise CG bad-event bound at fixed `(d, a, b, kPQ, ePQ)` with `a ≠ 0` and `b ≠ 0`. -/
private theorem cg_pointwise_bad_le {F : DecodablePrimeOrderGroupFamily}
    {E : SharedSecretEncoding F} {elemToSS : F.Desc × List Bool → Option (List Bool)}
    {kemPQ : WordKEM} {ctx : ContextInput → List Bool} (outLen : ℕ → ℕ)
    (helem_eq : ∀ d (P : F.Carrier d), elemToSS (d, F.encode d P) = E.toSharedSecret d P)
    (hNonzero : ∀ d (P : F.Carrier d), P ≠ 0 → (E.toSharedSecret d P).isSome)
    (hWF : kemPQ.WellFormed) (hBind : ContextBindsTradCT kemPQ ctx)
    (A : HybridROMCCA2Adversary F.toPrimeOrderGroupFamily)
    (n : ℕ) (d : F.Desc) {a b : ZMod (F.order d)} (ha : a ≠ 0) (hb : b ≠ 0)
    {kPQ : List Bool × List Bool} (hkPQ : kPQ ∈ (ProbComp.eval (kemPQ.keyGen n)).support)
    {ePQ : List Bool × List Bool} (hePQ : ePQ ∈ (ProbComp.eval (kemPQ.encaps n kPQ.1)).support) :
    let pkT := F.encode d (b • F.generator d)
    let ctTStar := F.encode d (a • F.generator d)
    let simO (ctChal? : Option (List Bool)) :=
      fun req t => ProbComp.eval ((hybridROMSimHandler F elemToSS kemPQ ctx outLen n d
        kPQ.1 kPQ.2 pkT ctChal? req t).run
        fun q => pure (encodedDDHFunctionOracle F E d b q.2))
    (match E.toSharedSecret d ((a * b) • F.generator d) with
    | none => PMF.pure false
    | some ssTStar =>
      let qStar := encKDFInput ⟨ePQ.1, ssTStar, ctx ⟨n, ePQ.2, ctTStar, kPQ.1, pkT⟩⟩
      (BitString.uniformList (outLen n)).bind fun kStar =>
      (ProbOracleComp.runWith
        (hybridROMOracleHandler F E kemPQ ctx outLen n d kPQ.1 kPQ.2 pkT b none)
        (A.phase1 ⟨n, d, kPQ.1, pkT⟩) (fun _ => none)).bind fun (stA, c₁) =>
      (ProbOracleComp.runWith
        (hybridROMOracleHandler F E kemPQ ctx outLen n d kPQ.1 kPQ.2 pkT b
          (some (encHybridCiphertext ⟨ePQ.2, ctTStar⟩)))
        (A.phase2 ⟨n, stA, ⟨d, kPQ.1, pkT, ePQ.2, ctTStar, kStar⟩⟩) c₁).map
        fun ((_ : Bool), (c₂ : RandomOracle.Cache fun _ : List Bool => List Bool)) =>
          decide (c₂ qStar ≠ none)) true ≤
    ((ProbOracleComp.runWith (simO none) (A.phase1 ⟨n, d, kPQ.1, pkT⟩) []).bind fun (stA, t₁) =>
      (BitString.uniformList (outLen n)).bind fun kStar =>
      (ProbOracleComp.runWith (simO (some (encHybridCiphertext ⟨ePQ.2, ctTStar⟩)))
        (A.phase2 ⟨n, stA, ⟨d, kPQ.1, pkT, ePQ.2, ctTStar, kStar⟩⟩) t₁).bind fun (_, t₂) =>
      (ProbComp.eval ((extractEncodedDHWord ctTStar t₂).run
        fun req => pure (encodedDDHFunctionOracle F E d b req.2))).map
        fun guess => decide (E.toSharedSecret d ((a * b) • F.generator d) = some guess)) true +
    ((ProbOracleComp.runWith (simO none) (A.phase1 ⟨n, d, kPQ.1, pkT⟩) []).map
      fun (_, t₁) => decide (∃ e ∈ t₁, e.wordB = ctTStar)) true +
    ((ProbOracleComp.runWith
        (hybridROMFlaggedOracleHandler F E kemPQ ctx outLen (fun _ _ f => f) n d kPQ.1 kPQ.2 pkT b
          none)
        (A.phase1 ⟨n, d, kPQ.1, pkT⟩) (none, fun _ => none)).bind fun (stA, st₁) =>
      (BitString.uniformList (outLen n)).bind fun kStar =>
      (ProbOracleComp.runWith
        (hybridROMFlaggedOracleHandler F E kemPQ ctx outLen (cgRecordColl ePQ.2 ePQ.1 ctTStar) n d
          kPQ.1 kPQ.2 pkT b (some (encHybridCiphertext ⟨ePQ.2, ctTStar⟩)))
        (A.phase2 ⟨n, stA, ⟨d, kPQ.1, pkT, ePQ.2, ctTStar, kStar⟩⟩) st₁).map
        fun (_, st₂) => isC2PRIWin (kemPQ.toKEM n) kPQ.2 ePQ.2 ePQ.1 (st₂.1.getD [])) true := by
  intro pkT ctTStar simO
  obtain ⟨ssTStar, hss⟩ := Option.isSome_iff_exists.mp
    (hNonzero d _ (F.toPrimeOrderGroupFamily.smul_ne_zero_of_ne_zero d
      (mul_ne_zero ha hb) (F.generator_ne_zero d)))
  rw [hss]; dsimp only
  have hctLen : ePQ.2.length = kemPQ.ctLen n :=
    (hWF.encaps_length n kPQ.1 ePQ (hWF.pk_length n kPQ hkPQ) hePQ).2
  have hnil : (fun _ : List Bool => (none : Option (List Bool))) =
      simTableToCache F E d b [] := by funext _; simp [simTableToCache]
  have hLift : ProbOracleComp.runWith
        (hybridROMFlaggedOracleHandler F E kemPQ ctx outLen (fun _ _ (f : Option (List Bool)) => f)
          n d kPQ.1 kPQ.2 pkT b none)
        (A.phase1 ⟨n, d, kPQ.1, pkT⟩) (none, fun _ => none) =
      (ProbOracleComp.runWith (simO none) (A.phase1 ⟨n, d, kPQ.1, pkT⟩) []).map
        (Prod.map id fun t => (none, simTableToCache F E d b t)) := by
    have hL := (ProbOracleComp.runWith_map_state
      (hybridROMOracleHandler F E kemPQ ctx outLen n d kPQ.1 kPQ.2 pkT b none)
      (hybridROMFlaggedOracleHandler F E kemPQ ctx outLen (fun _ _ (f : Option (List Bool)) => f)
        n d kPQ.1 kPQ.2 pkT b none)
      (fun c => ((none : Option (List Bool)), c))
      (fun req c => hybridROMFlaggedOracleHandler_lift_const (none : Option (List Bool)) req c)
      (A.phase1 ⟨n, d, kPQ.1, pkT⟩) (fun _ => none)).symm
    rw [hL, hnil, ← run_romSim_map_cache helem_eq hNonzero hWF hBind hb none _ [] (by simp),
      eval_romSimRun_eq_runWith, PMF.map_comp]; rfl
  rw [hLift, hnil, ← run_romSim_map_cache helem_eq hNonzero hWF hBind hb none _ [] (by simp),
    eval_romSimRun_eq_runWith]
  simp only [PMF.bind_map, Function.comp_def]
  rw [PMF.bind_comm (BitString.uniformList (outLen n)), PMF.map, PMF.bind_apply, PMF.bind_apply,
    PMF.bind_apply, PMF.bind_apply, ← tsum_add, ← tsum_add]
  refine tsum_le_tsum fun ⟨stA, t₁⟩ => ?_
  dsimp only [Function.comp_apply, Prod.map_apply, id_eq]
  rw [← mul_add, ← mul_add]
  by_cases hx : (stA, t₁) ∈ (ProbOracleComp.runWith (simO none)
      (A.phase1 ⟨n, d, kPQ.1, pkT⟩) []).support
  · refine mul_le_mul_of_nonneg_left ?_ zero_le
    have hval1 : ∀ e ∈ t₁, ValidROMSimEntry F E kemPQ ctx n d kPQ.1 kPQ.2 pkT b e :=
      ProbOracleComp.runWith_invariant (simO none) _
        (fun req t ht r t' hm => hybridROMSimHandler_preserves_valid hNonzero hb none req t ht
          (r, t') hm) _ [] (by simp) stA t₁ hx
    rw [PMF.bind_apply, PMF.bind_apply, PMF.bind_apply]
    have hkc : (PMF.pure (decide (∃ e ∈ t₁, e.wordB = ctTStar))) true =
        ∑' kStar, (BitString.uniformList (outLen n)) kStar *
          (if ∃ e ∈ t₁, e.wordB = ctTStar then 1 else 0) := by
      rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
      by_cases h : ∃ e ∈ t₁, e.wordB = ctTStar <;> simp [h]
    rw [hkc, ← tsum_add, ← tsum_add]
    refine tsum_le_tsum fun kStar => ?_
    rw [← mul_add, ← mul_add]
    have hp2 := cg_phase2_pointwise_le outLen helem_eq hNonzero hWF hBind A n d
      ha hb hctLen hss stA kStar hval1
    exact mul_le_mul_of_nonneg_left (by simpa only [hss] using hp2) zero_le
  · rw [PMF.mem_support_iff, not_not] at hx
    have hx' := hx
    dsimp only [simO] at hx'
    simp only [hx', hx, zero_mul, zero_le]

/-- Averaging `cg_pointwise_bad_le` over `(a, kPQ, ePQ)` at fixed `(d, b)` with `b ≠ 0`. -/
private theorem cg_fixed_db_bad_le {F : DecodablePrimeOrderGroupFamily}
    {E : SharedSecretEncoding F} {elemToSS : F.Desc × List Bool → Option (List Bool)}
    {kemPQ : WordKEM} {ctx : ContextInput → List Bool} {outLen : ℕ → ℕ}
    (helem_eq : ∀ d (P : F.Carrier d), elemToSS (d, F.encode d P) = E.toSharedSecret d P)
    (hNonzero : ∀ d (P : F.Carrier d), P ≠ 0 → (E.toSharedSecret d P).isSome)
    (hWF : kemPQ.WellFormed) (hBind : ContextBindsTradCT kemPQ ctx)
    (A : HybridROMCCA2Adversary F.toPrimeOrderGroupFamily)
    (n : ℕ) (d : F.Desc) {b : ZMod (F.order d)} (hb : b ≠ 0) {q₁ : ℕ}
    (hQ₁ : ∀ kPQ ∈ (ProbComp.eval (kemPQ.keyGen n)).support,
      (A.phase1 ⟨n, d, kPQ.1, F.encode d (b • F.generator d)⟩).IsQueryBounded q₁) :
    Game.succProbability ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun a =>
        hybridROMBadAt F E kemPQ ctx outLen A n d a b) ≤
      Game.succProbability ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun a =>
        (ProbComp.eval ((hybridROMToEncodedGapDH F elemToSS kemPQ ctx outLen A
          ⟨n, d, F.encode d (a • F.generator d), F.encode d (b • F.generator d)⟩).run
          fun req => pure (encodedDDHFunctionOracle F E d b req.2))).map
          fun guess => decide (E.toSharedSecret d ((a * b) • F.generator d) = some guess)) +
      Game.succProbability ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun a =>
        cgC2PRIAt F E kemPQ ctx outLen A n d a b) +
      ((q₁ + 1 : ℕ) : ℝ≥0) * (F.order d : ℝ≥0)⁻¹ := by
  have : NeZero (F.order d) := ⟨(F.prime_order d).ne_zero⟩
  have hbound : ∀ a : ZMod (F.order d), a ≠ 0 →
      Game.succProbability (hybridROMBadAt F E kemPQ ctx outLen A n d a b) ≤
        Game.succProbability ((ProbComp.eval ((hybridROMToEncodedGapDH F elemToSS kemPQ ctx outLen A
            ⟨n, d, F.encode d (a • F.generator d), F.encode d (b • F.generator d)⟩).run
            fun req => pure (encodedDDHFunctionOracle F E d b req.2))).map
            fun guess => decide (E.toSharedSecret d ((a * b) • F.generator d) = some guess)) +
        Game.succProbability ((ProbComp.eval (kemPQ.keyGen n)).bind fun kPQ =>
          (ProbComp.eval (kemPQ.encaps n kPQ.1)).bind fun _ =>
          (ProbOracleComp.runWith
            (fun req t => ProbComp.eval ((hybridROMSimHandler F elemToSS kemPQ ctx outLen n d
              kPQ.1 kPQ.2 (F.encode d (b • F.generator d)) none req t).run
              fun q => pure (encodedDDHFunctionOracle F E d b q.2)))
            (A.phase1 ⟨n, d, kPQ.1, F.encode d (b • F.generator d)⟩) []).map
            fun (_, t₁) => decide (∃ e ∈ t₁, e.wordB = F.encode d (a • F.generator d))) +
        Game.succProbability (cgC2PRIAt F E kemPQ ctx outLen A n d a b) := fun a ha => by
    rw [← ENNReal.coe_le_coe, ENNReal.coe_add, ENNReal.coe_add, Game.coe_succProbability_ennreal,
      Game.coe_succProbability_ennreal, Game.coe_succProbability_ennreal,
      Game.coe_succProbability_ennreal]
    simp only [hybridROMBadAt, eval_hybridROMToEncodedGapDH_eq_runWith, cgC2PRIAt]
    rw [PMF.bind_apply, PMF.bind_apply, PMF.bind_apply, PMF.bind_apply, ← tsum_add, ← tsum_add]
    refine tsum_le_tsum fun kPQ => ?_
    rw [← mul_add, ← mul_add]
    by_cases hk : kPQ ∈ (ProbComp.eval (kemPQ.keyGen n)).support
    · refine mul_le_mul_of_nonneg_left ?_ zero_le
      rw [PMF.bind_apply, PMF.bind_apply, PMF.bind_apply, PMF.bind_apply, ← tsum_add, ← tsum_add]
      refine tsum_le_tsum fun ePQ => ?_
      rw [← mul_add, ← mul_add]
      by_cases he : ePQ ∈ (ProbComp.eval (kemPQ.encaps n kPQ.1)).support
      · exact mul_le_mul_of_nonneg_left
          (cg_pointwise_bad_le outLen helem_eq hNonzero hWF hBind A n d ha hb hk he) zero_le
      · rw [PMF.mem_support_iff, not_not] at he; simp [he]
    · rw [PMF.mem_support_iff, not_not] at hk; simp [hk]
  refine (Game.succProbability_bind_uniform_le_inv_add _ _ hbound).trans ?_
  have hAvg (g : ZMod (F.order d) → Game) :
      (F.order d : ℝ≥0)⁻¹ * ∑ a : ZMod (F.order d), Game.succProbability (g a) =
      Game.succProbability ((PMF.uniformOfFintype (ZMod (F.order d))).bind g) := by
    simpa only [ZMod.card] using (Game.succProbability_bind_uniformOfFintype g).symm
  simp only [Finset.sum_add_distrib, mul_add, ZMod.card, hAvg]
  have hPh1 := phase1_hit_avg_le (E := E) (elemToSS := elemToSS) (ctx := ctx) (outLen := outLen)
    A n d b hQ₁
  rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
  calc (F.order d : ℝ≥0)⁻¹ + (Game.succProbability _ + Game.succProbability _ +
          Game.succProbability _)
      ≤ (F.order d : ℝ≥0)⁻¹ + (Game.succProbability _ + (q₁ : ℝ≥0) * (F.order d : ℝ≥0)⁻¹ +
          Game.succProbability _) := add_le_add le_rfl (add_le_add (add_le_add le_rfl hPh1) le_rfl)
    _ = _ := by ac_rfl

/-- **Traditional-leg pre+post-challenge ROM IND-CCA2 security for CG**
([ConnollyBarnesGrubbs2026], Sections 5.5, 6.1.2, 6.1.3, and 6.2.1): whenever `F` and `E` satisfy
`EncodedGapDH F E setup` (with efficiently sampleable `setupProb`, efficiently computable
`elemToSS` defined on non-identity elements) and `kemPQ` is efficient, well-formed, and
computationally `WordKEM.C2PRI`-secure, the compact nominal-group hybrid combiner using
`c2priWordContext label` achieves full pre- and post-challenge `HybridROMINDCCA2` security. -/
theorem EncodedGapDH.cgROMINDCCA2 {F : DecodablePrimeOrderGroupFamily}
    {E : SharedSecretEncoding F} {setup : ℕ → PMF F.Desc}
    {setupProb : ℕ → ProbComp F.Desc}
    (hsetup : IsPPTOn encUnary F.encDesc setupProb)
    (hsetupEq : ∀ n, ProbComp.eval (setupProb n) = setup n)
    (hEGDH : EncodedGapDH F E setup)
    {elemToSS : F.Desc × List Bool → Option (List Bool)}
    (helem : ComputableInPolyTime elemToSS (encProd F.encDesc encBits) (encSilentOption encBits))
    (helem_eq : ∀ d (P : F.Carrier d), elemToSS (d, F.encode d P) = E.toSharedSecret d P)
    (hNonzero : ∀ d (P : F.Carrier d), P ≠ 0 → (E.toSharedSecret d P).isSome)
    {kemPQ : WordKEM} (hEffPQ : kemPQ.Efficient) (hWF : kemPQ.WellFormed)
    (hC2PRI : kemPQ.C2PRI)
    (label : ℕ → List Bool) (hlabel : ComputableInPolyTime label encUnary encBits)
    {outLen : ℕ → ℕ} (houtLen : ComputableInPolyTime outLen encUnary encUnary) :
    HybridROMINDCCA2 F E setup kemPQ (c2priWordContext label) outLen := by
  have hctx : ComputableInPolyTime (c2priWordContext label) encContextInput encBits := by
    realize_ppt [c2priWordContext]
  have hDescBound : ∃ descBound : ℕ → ℕ, PolynomiallyBounded descBound ∧
      ∀ n d, d ∈ (setup n).support → (F.encDesc d).length ≤ descBound n := by
    obtain ⟨c, k, hlen⟩ := hsetup.length_le
    refine ⟨fun n => c * (n + 1) ^ k, by fun_prop, fun n d hd => ?_⟩
    simpa only [encUnary_apply, List.length_replicate] using hlen n d (hsetupEq n ▸ hd)
  intro A hA
  obtain ⟨Q₁, hQ₁Poly, hQ₁⟩ := exists_phase1_queryBound hA hEffPQ hDescBound
  let R := hybridROMToEncodedGapDH F elemToSS kemPQ (c2priWordContext label) outLen A
  let C := cgROMToPQC2PRI F setupProb elemToSS kemPQ (c2priWordContext label) outLen A
  have hRed := hEGDH R (isOraclePPTOn_hybridROMToEncodedGapDH helem hEffPQ hctx houtLen hA)
  have hC2 := hC2PRI C (isPPTOn_cgROMToPQC2PRI hsetup helem hEffPQ hctx houtLen hA)
  have hInv := hEGDH.negligible_expected_inv_order helem helem_eq hNonzero
  have hle : ∀ n, Game.advantage
      (hybridROMCCA2RealGame F E setup kemPQ (c2priWordContext label) outLen A n)
      (hybridROMCCA2IdealGame F E setup kemPQ (c2priWordContext label) outLen A n) ≤
      Game.succProbability (encodedGapDHWordGame F E setup R n) +
      Game.succProbability (ProbComp.eval (c2priGame kemPQ C n)) +
      ((Q₁ n + 2 : ℕ) : ℝ≥0) * F.toPrimeOrderGroupFamily.expectedInvOrder setup n +
      6 / 2 ^ n := fun n => by
    let uC2 := (setup n).bind fun d =>
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun a =>
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun b =>
        cgC2PRIAt F E kemPQ (c2priWordContext label) outLen A n d a b
    have hC2Hop : Game.succProbability uC2 ≤
        Game.succProbability (ProbComp.eval (c2priGame kemPQ C n)) + 2 / 2 ^ n := by
      have hadv : Game.advantage (ProbComp.eval (c2priGame kemPQ C n)) uC2 ≤ 2 / 2 ^ n := by
        rw [eval_c2priGame_cgROMToPQC2PRI_eq hsetupEq helem_eq]
        exact Game.advantage_bind_le_nnreal (setup n) _ _ fun d =>
          F.toPrimeOrderGroupFamily.advantage_bind_sampleExp_pair_le n d _
      rw [← NNReal.coe_le_coe, NNReal.coe_add]
      rw [← NNReal.coe_le_coe, Game.coe_advantage] at hadv
      linarith [neg_le_abs ((Game.succProbability (ProbComp.eval (c2priGame kemPQ C n)) : ℝ) -
        Game.succProbability uC2)]
    have hAvg := advantage_hybridROMCCA2_of_fixed_db_bad_le
      (F := F) (E := E) (setup := setup) (elemToSS := elemToSS) (kemPQ := kemPQ)
      (ctx := c2priWordContext label) (outLen := outLen) A n
      (fun d a b => cgC2PRIAt F E kemPQ (c2priWordContext label) outLen A n d a b)
      ((Q₁ n + 1 : ℕ) : ℝ≥0) fun d hd b hb =>
        cg_fixed_db_bad_le helem_eq hNonzero hWF (contextBindsTradCT_c2pri kemPQ label) A n d hb
          fun kPQ hkPQ => hQ₁ n d hd kPQ hkPQ b
    rw [← NNReal.coe_le_coe] at hAvg hC2Hop ⊢
    push_cast at hAvg hC2Hop ⊢
    have h2 : ((Q₁ n : ℝ) + 1 + 1) = (Q₁ n : ℝ) + 2 := by ring
    have h6 : (2 : ℝ) / 2 ^ n + 4 / 2 ^ n = 6 / 2 ^ n := by ring
    rw [h2] at hAvg
    linarith
  have hQ₁Add : PolynomiallyBounded (fun n => Q₁ n + 2) := by fun_prop
  negligible using hle

end Cslib.Crypto.Protocols.KEM.HybridCombiner
