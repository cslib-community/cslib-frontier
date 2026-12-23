/-
Copyright (c) 2026 Chris Wood, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Wood, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.Memoize
public import CslibFrontier.Crypto.Protocols.KEM.HybridCombiner.UGROMINDCCA2
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.Oracle.SubstitutionGrowth
import CslibFrontier.Crypto.Computational.DiffieHellman.SampleExp
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Traditional-Leg Pre+Post-Challenge ROM IND-CCA2 Security for CG

This module proves the traditional-leg pre- and post-challenge random-oracle IND-CCA2 security
theorem for the compact nominal-group hybrid KEM combiner CG (`c2priWordContext label`) under
`EncodedGapDH` of the traditional group family and computational `C2PRI` of the post-quantum KEM
([ConnollyBarnesGrubbs2026], Sections 5.5, 6.1.2, 6.1.3, and 6.2.1; PR `#130` Section 6.1.3).

Unlike UG (`qsfWordContext`), CG omits `ct_PQ` from the KDF context and therefore permits a
Phase-2 decapsulation query `(ct_PQ', ct_T*)` with `ct_PQ' ≠ ct_PQ*` to collide with the challenge
KDF input `q*` whenever `kemPQ.decaps n skPQ ct_PQ' = some ss_PQ*`. Reusing the DDH-oracle
simulation machinery of `UGROMINDCCA2.lean`, `romSim_phase2_hit_cases` splits any challenge-query
hit into three mutually covering events:
1. a direct `.kdf` query exposing `ss_T*` (solved deterministically by `hybridROMToEncodedGapDH`),
2. a Phase-1 `.decaps` collision on `ct_T*` (bounded by `Q₁(n) / F.order d`), or
3. a Phase-2 `.decaps` query on `(ct_PQ', ct_T*)` with `ct_PQ' ≠ ct_PQ*` and
   `kemPQ.decaps n skPQ ct_PQ' = some ss_PQ*` (captured by the uniform strict-PPT `C2PRI`
   reduction `cgROMToPQC2PRI`).

## Main definitions

* `Cslib.Crypto.Protocols.KEM.HybridCombiner.CGC2PRIState`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.encCGC2PRIState`: lazy KDF cache and candidate
  colliding ciphertext state carried during CG simulation.
* `Cslib.Crypto.Protocols.KEM.HybridCombiner.cgC2PRILazyHandler`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.cgC2PRIPhase1Run`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.cgC2PRIPhase2Run`: closed stateful handlers and
  phase runners for the CG reduction to post-quantum ciphertext second-preimage resistance.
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

@[expose] public section

namespace Cslib.Crypto.Protocols.KEM.HybridCombiner

open Cslib Cslib.Crypto Probability Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### Section 1: Uniform Strict-PPT Reduction `cgROMToPQC2PRI` & Certificate -/

/-- State carried by `cgC2PRILazyHandler`: latest detected colliding PQ ciphertext (`found`) and
association-list lazy KDF random-oracle cache (`cache`). -/
structure CGC2PRIState where
  /-- Candidate PQ ciphertext `ct_PQ' ≠ ct_PQ*` decapsulating to `ss_PQ*`. -/
  found : Option (List Bool)
  /-- Lazy KDF association-list cache. -/
  cache : List (List Bool × List Bool)
  deriving DecidableEq

/-- Framed encoding of `CGC2PRIState`. -/
enc_structure encCGC2PRIState : CGC2PRIState where
  found : (encSilentOption encBits), cache : (encMemoCache encBits encBits)

/-- Parameter bundle shared by both Phase-1 and Phase-2 invocations of `cgC2PRILazyHandler`. -/
structure CGC2PRIHandlerEnv (F : PrimeOrderGroupFamily) where
  /-- Security parameter `n`, encoded in unary. -/
  secParam : ℕ
  /-- Group description `d`. -/
  groupParameters : F.Desc
  /-- Sampled traditional secret scalar `bNat`. -/
  bNat : ℕ
  /-- Post-quantum public key `pk_PQ`. -/
  pkPQ : List Bool
  /-- Post-quantum secret key `sk_PQ`. -/
  skPQ : List Bool
  /-- Encoded traditional public key `pk_T = F.smul (d, bNat, F.encode d g)`. -/
  pkT : List Bool
  /-- Challenge PQ ciphertext `ct_PQ*` (active when `checkColl = true`). -/
  ctPQStar : List Bool
  /-- Challenge PQ shared secret `ss_PQ*` (active when `checkColl = true`). -/
  ssPQStar : List Bool
  /-- Challenge traditional ciphertext `ct_T*` (active when `checkColl = true`). -/
  ctTStar : List Bool
  /-- Whether Phase-2 challenge rejection and collision recording are active. -/
  checkColl : Bool

/-- Framed encoding of `CGC2PRIHandlerEnv F`. -/
enc_structure encCGC2PRIHandlerEnv (F : PrimeOrderGroupFamily) : CGC2PRIHandlerEnv F where
  secParam : encUnary, groupParameters : F.encDesc, bNat : encNat, pkPQ : encBits, skPQ : encBits,
  pkT : encBits, ctPQStar : encBits, ssPQStar : encBits, ctTStar : encBits, checkColl : encBool

/-- Closed stateful ROM+decapsulation handler for `cgROMToPQC2PRI`: answers `.kdf` and `.decaps`
queries via `Cslib.memoize` using known `bNat` and `elemToSS`, and records `ct.pq` in `st.found`
whenever `checkColl = true` and a valid non-challenge decapsulation query has `ct.trad = ctTStar`,
`ssPQ = ssPQStar`, and `ct.pq ≠ ctPQStar`. -/
noncomputable def cgC2PRILazyHandler (F : DecodablePrimeOrderGroupFamily)
    (elemToSS : F.Desc × List Bool → Option (List Bool))
    (kemPQ : WordKEM) (ctx : ContextInput → List Bool) (outLen : ℕ → ℕ)
    (env : CGC2PRIHandlerEnv F.toPrimeOrderGroupFamily)
    (req : HybridROMOp × List Bool) (st : CGC2PRIState) :
    ProbComp (List Bool × CGC2PRIState) :=
  if req.1 == .kdf then do
    let res ← Cslib.memoize (fun _ => BitString.sampleList (outLen env.secParam)) req.2 st.cache
    return (res.1, ⟨st.found, res.2⟩)
  else
    let ct := decHybridCiphertext.decode req.2
    let isChal := env.checkColl && (req.2 == encHybridCiphertext ⟨env.ctPQStar, env.ctTStar⟩)
    if isChal || !(isCanonicalHybridCT req.2 && kemPQ.ctSpace env.secParam ct.pq) then
      pure ([], st)
    else
      match kemPQ.decaps env.secParam env.skPQ ct.pq with
      | none => pure ([], st)
      | some ssPQ =>
        if !F.isElem (env.groupParameters, ct.trad) then
          pure ([], st)
        else
          match elemToSS (env.groupParameters, F.smul (env.groupParameters, env.bNat, ct.trad)) with
          | none => pure ([], st)
          | some ssT => do
            let found' :=
              if env.checkColl && (ct.trad == env.ctTStar) && (ssPQ == env.ssPQStar) &&
                  !(ct.pq == env.ctPQStar) then
                some ct.pq
              else st.found
            let q := encKDFInput ⟨ssPQ, ssT,
              ctx ⟨env.secParam, ct.pq, ct.trad, env.pkPQ, env.pkT⟩⟩
            let res ← Cslib.memoize (fun _ => BitString.sampleList (outLen env.secParam)) q st.cache
            return (encSilentOption encBits (some res.1), ⟨found', res.2⟩)

/-- Phase-1 caller input for `cgC2PRIPhase1Run`. -/
structure CGC2PRIPhase1Caller (F : PrimeOrderGroupFamily) where
  /-- Outer `C2PRI` challenge `(n, pkPQ, skPQ, ctPQ*, ssPQ*)`. -/
  chal : C2PRIChallenge
  /-- Sampled group description `d`. -/
  groupParameters : F.Desc
  /-- Sampled traditional secret scalar `bNat`. -/
  bNat : ℕ
  /-- Encoded traditional public key `pk_T`. -/
  pkT : List Bool

/-- Framed encoding of `CGC2PRIPhase1Caller F`. -/
enc_structure encCGC2PRIPhase1Caller (F : PrimeOrderGroupFamily) : CGC2PRIPhase1Caller F where
  chal : encC2PRIChallenge, groupParameters : F.encDesc, bNat : encNat, pkT : encBits

/-- Phase-2 caller input for `cgC2PRIPhase2Run`. -/
structure CGC2PRIPhase2Caller (F : PrimeOrderGroupFamily) where
  /-- Outer `C2PRI` challenge `(n, pkPQ, skPQ, ctPQ*, ssPQ*)`. -/
  chal : C2PRIChallenge
  /-- Sampled group description `d`. -/
  groupParameters : F.Desc
  /-- Sampled traditional secret scalar `bNat`. -/
  bNat : ℕ
  /-- Encoded traditional public key `pk_T`. -/
  pkT : List Bool
  /-- Challenge traditional ciphertext `ct_T*`. -/
  ctT : List Bool
  /-- Adversary state word produced by Phase 1. -/
  stA : List Bool
  /-- Initial Phase-2 lazy KDF cache state. -/
  state₁ : CGC2PRIState
  /-- Sampled uniform challenge symmetric key `k*`. -/
  kStar : List Bool

/-- Framed encoding of `CGC2PRIPhase2Caller F`. -/
enc_structure encCGC2PRIPhase2Caller (F : PrimeOrderGroupFamily) : CGC2PRIPhase2Caller F where
  chal : encC2PRIChallenge, groupParameters : F.encDesc, bNat : encNat, pkT : encBits,
  ctT : encBits, stA : encBits, state₁ : encCGC2PRIState, kStar : encBits

/-- Phase-1 lazy-ROM simulation runner inside `cgROMToPQC2PRI`. -/
noncomputable def cgC2PRIPhase1Run (F : DecodablePrimeOrderGroupFamily)
    (elemToSS : F.Desc × List Bool → Option (List Bool))
    (kemPQ : WordKEM) (ctx : ContextInput → List Bool) (outLen : ℕ → ℕ)
    (A : HybridROMCCA2Adversary F.toPrimeOrderGroupFamily)
    (c : CGC2PRIPhase1Caller F.toPrimeOrderGroupFamily) :
    ProbComp (List Bool × CGC2PRIState) :=
  let env : CGC2PRIHandlerEnv F.toPrimeOrderGroupFamily :=
    ⟨c.chal.secParam, c.groupParameters, c.bNat, c.chal.pk, c.chal.sk, c.pkT, [], [], [], false⟩
  (OracleComp.interpret
    (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
      (cgC2PRILazyHandler F elemToSS kemPQ ctx outLen env))
    (A.phase1 ⟨c.chal.secParam, c.groupParameters, c.chal.pk, c.pkT⟩)).run ⟨none, []⟩

/-- Phase-2 lazy-ROM simulation runner inside `cgROMToPQC2PRI`. -/
noncomputable def cgC2PRIPhase2Run (F : DecodablePrimeOrderGroupFamily)
    (elemToSS : F.Desc × List Bool → Option (List Bool))
    (kemPQ : WordKEM) (ctx : ContextInput → List Bool) (outLen : ℕ → ℕ)
    (A : HybridROMCCA2Adversary F.toPrimeOrderGroupFamily)
    (c : CGC2PRIPhase2Caller F.toPrimeOrderGroupFamily) :
    ProbComp (Bool × CGC2PRIState) :=
  let env : CGC2PRIHandlerEnv F.toPrimeOrderGroupFamily :=
    ⟨c.chal.secParam, c.groupParameters, c.bNat, c.chal.pk, c.chal.sk, c.pkT,
      c.chal.ct, c.chal.ss, c.ctT, true⟩
  (OracleComp.interpret
    (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
      (cgC2PRILazyHandler F elemToSS kemPQ ctx outLen env))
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
  return state₂.found.getD []

private theorem isPPTOn_cgC2PRILazyHandler {F : DecodablePrimeOrderGroupFamily}
    {elemToSS : F.Desc × List Bool → Option (List Bool)}
    {kemPQ : WordKEM} {ctx : ContextInput → List Bool} {outLen : ℕ → ℕ}
    {Caller : Type} {input : Caller ↪ List Bool}
    {mkEnv : Caller → CGC2PRIHandlerEnv F.toPrimeOrderGroupFamily}
    (hmk : ComputableInPolyTime mkEnv input (encCGC2PRIHandlerEnv F.toPrimeOrderGroupFamily))
    (helem : ComputableInPolyTime elemToSS (encProd F.encDesc encBits) (encSilentOption encBits))
    (hEffPQ : kemPQ.Efficient) (hctx : ComputableInPolyTime ctx encContextInput encBits)
    (houtLen : ComputableInPolyTime outLen encUnary encUnary) :
    IsPPTOn
      (encHandlerCall input (encFinEnum HybridROMOp) encCGC2PRIState)
      (encProd encBits encCGC2PRIState)
      (fun ⟨c, req, st⟩ => cgC2PRILazyHandler F elemToSS kemPQ ctx outLen (mkEnv c) req st) := by
  have _ := hEffPQ.ctSpace_poly; have _ := hEffPQ.decaps_poly
  have _ := F.computableInPolyTime_isElem; have _ := F.computableInPolyTime_smul
  have _ : ComputableInPolyTime (fun x : KDFInput => encKDFInput x) encKDFInput encBits :=
    ComputableInPolyTime.encoding_comp (ComputableInPolyTime.id' (encIn := encKDFInput))
  unfold cgC2PRILazyHandler
  realize_ppt [encHandlerCall]

private theorem cgC2PRILazyHandler_growth {F : DecodablePrimeOrderGroupFamily}
    {elemToSS : F.Desc × List Bool → Option (List Bool)}
    {kemPQ : WordKEM} {ctx : ContextInput → List Bool} {outLen : ℕ → ℕ}
    {Caller : Type} {input : Caller ↪ List Bool}
    {mkEnv : Caller → CGC2PRIHandlerEnv F.toPrimeOrderGroupFamily}
    (hmk : ComputableInPolyTime mkEnv input (encCGC2PRIHandlerEnv F.toPrimeOrderGroupFamily))
    (helem : ComputableInPolyTime elemToSS (encProd F.encDesc encBits) (encSilentOption encBits))
    (hEffPQ : kemPQ.Efficient) (hctx : ComputableInPolyTime ctx encContextInput encBits)
    (houtLen : ComputableInPolyTime outLen encUnary encUnary) :
    ∃ growth : Caller → List Bool → ℕ,
      PolyBounded (fun p : Caller × List Bool => (encProd input encBits p).length)
        (fun ⟨c, w⟩ => growth c w) ∧
      ∀ c req st, ∀ res ∈ (ProbComp.eval
          (cgC2PRILazyHandler F elemToSS kemPQ ctx outLen (mkEnv c) req st)).support,
        (encCGC2PRIState res.2).length ≤ (encCGC2PRIState st).length + growth c req.2 := by
  have _ := hEffPQ.decaps_poly
  have _ := F.computableInPolyTime_smul
  let qWord (p : Caller × List Bool) : List Bool :=
    let e := mkEnv p.1
    let ct := decHybridCiphertext.decode p.2
    (kemPQ.decaps e.secParam e.skPQ ct.pq).elim [] fun ssPQ =>
      (elemToSS (e.groupParameters, F.smul (e.groupParameters, e.bNat, ct.trad))).elim []
        fun ssT => encKDFInput ⟨ssPQ, ssT, ctx ⟨e.secParam, ct.pq, ct.trad, e.pkPQ, e.pkT⟩⟩
  have hq : ComputableInPolyTime qWord (encProd input encBits) encBits := by realize_ppt [qWord]
  have hqLen := by simpa only [encBits_apply] using hq.polyBounded_length
  let growth (c : Caller) (w : List Bool) : ℕ :=
    4 * w.length + 4 * (qWord (c, w)).length + 2 * outLen (mkEnv c).secParam + 6
  refine ⟨growth, ?_, fun c ⟨op, w⟩ st res hres => ?_⟩
  · unfold growth
    growth_poly
  set e := mkEnv c with he
  have htriv (h : res ∈ (ProbComp.eval (pure ([], st))).support) :
      (encCGC2PRIState res.2).length ≤ (encCGC2PRIState st).length + growth c w :=
    (by simpa [PMF.mem_support_pure_iff] using h : res = ([], st)) ▸ Nat.le_add_right _ _
  have hmemo q mres (hm : mres ∈ (ProbComp.eval (Cslib.memoize
      (fun _ => BitString.sampleList (outLen e.secParam)) q st.cache)).support) := by
    simpa only [encBits_apply, he] using memoize_cache_growth_le encBits encBits
      (fun _ => BitString.uniformList (outLen e.secParam)) q st.cache (outLen e.secParam)
      (fun _ hv => (BitString.length_of_mem_support_uniformList hv).le) mres
      (by simpa only [ProbComp.eval_memoize, BitString.eval_sampleList] using hm)
  cases op with
  | kdf =>
    simp only [cgC2PRILazyHandler, beq_self_eq_true, ↓reduceIte] at hres
    supp_cases hres with ⟨mres, hmres, rfl⟩
    have hcache := hmemo w mres hmres
    enc_len [encCGC2PRIState_apply, growth]
  | decaps =>
    simp only [cgC2PRILazyHandler, reduceCtorEq, beq_iff_eq, ↓reduceIte] at hres
    set ct := decHybridCiphertext.decode w
    split_ifs at hres with hbad hnelem
    · exact htriv hres
    · split at hres <;> exact htriv hres
    · rcases hdPQ : kemPQ.decaps e.secParam e.skPQ ct.pq with _ | ssPQ <;>
        simp only [hdPQ] at hres
      · exact htriv hres
      · rcases hdT : elemToSS (e.groupParameters, F.smul (e.groupParameters, e.bNat, ct.trad)) with
          _ | ssT <;> simp only [hdT] at hres
        · exact htriv hres
        · supp_cases hres with ⟨mres, hmres, rfl⟩
          have hpqLen : ct.pq.length ≤ w.length := by
            simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, not_or] at hbad
            conv_rhs => rw [(beq_iff_eq.mp (Bool.eq_true_of_not_eq_false hbad.2.1)).symm]
            enc_len [encHybridCiphertext_apply, ct]
          have hqeq : (encKDFInput ⟨ssPQ, ssT,
              ctx ⟨e.secParam, ct.pq, ct.trad, e.pkPQ, e.pkT⟩⟩).length = (qWord (c, w)).length := by
            simp only [qWord, e, ct, hdPQ, hdT, Option.elim_some]
          have hcache := hmemo _ mres hmres
          have hfound : (encSilentOption encBits (if (e.checkColl && ct.trad == e.ctTStar &&
              ssPQ == e.ssPQStar && !(ct.pq == e.ctPQStar)) then some ct.pq else st.found)).length ≤
              (encSilentOption encBits st.found).length + w.length + 1 := by
            split_ifs
            · simp only [encSilentOption_some, encBits_apply, List.length_cons]
              omega
            · omega
          enc_len [encCGC2PRIState_apply, growth, hqeq]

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
  let mkEnv1 (c : CGC2PRIPhase1Caller F.toPrimeOrderGroupFamily) :
      CGC2PRIHandlerEnv F.toPrimeOrderGroupFamily :=
    ⟨c.chal.secParam, c.groupParameters, c.bNat, c.chal.pk, c.chal.sk, c.pkT, [], [], [], false⟩
  let mkEnv2 (c : CGC2PRIPhase2Caller F.toPrimeOrderGroupFamily) :
      CGC2PRIHandlerEnv F.toPrimeOrderGroupFamily :=
    ⟨c.chal.secParam, c.groupParameters, c.bNat, c.chal.pk, c.chal.sk, c.pkT,
      c.chal.ct, c.chal.ss, c.ctT, true⟩
  have hmk1 : ComputableInPolyTime mkEnv1 (encCGC2PRIPhase1Caller F.toPrimeOrderGroupFamily)
      (encCGC2PRIHandlerEnv F.toPrimeOrderGroupFamily) := by realize_ppt [mkEnv1]
  have hmk2 : ComputableInPolyTime mkEnv2 (encCGC2PRIPhase2Caller F.toPrimeOrderGroupFamily)
      (encCGC2PRIHandlerEnv F.toPrimeOrderGroupFamily) := by realize_ppt [mkEnv2]
  obtain ⟨g1, hg1Poly, hg1⟩ := cgC2PRILazyHandler_growth hmk1 helem hEffPQ hctx houtLen
  obtain ⟨g2, hg2Poly, hg2⟩ := cgC2PRILazyHandler_growth hmk2 helem hEffPQ hctx houtLen
  have h1 : IsPPTOn (encCGC2PRIPhase1Caller F.toPrimeOrderGroupFamily)
      (encProd encBits encCGC2PRIState) (cgC2PRIPhase1Run F elemToSS kemPQ ctx outLen A) := by
    unfold cgC2PRIPhase1Run
    exact hA.phase1.run_interpret_preprocess_of_bounded_growth
      (input := encCGC2PRIPhase1Caller F.toPrimeOrderGroupFamily)
      (operationEncoding := encFinEnum HybridROMOp) (stateEncoding := encCGC2PRIState)
      (prepare := fun c => ⟨c.chal.secParam, c.groupParameters, c.chal.pk, c.pkT⟩)
      (handler := fun c req st => cgC2PRILazyHandler F elemToSS kemPQ ctx outLen (mkEnv1 c) req st)
      (initial := fun _ => ⟨none, []⟩) (by realize_ppt)
      (isPPTOn_cgC2PRILazyHandler hmk1 helem hEffPQ hctx houtLen) (by realize_ppt)
      (fun _ _ => True) (fun _ => trivial) hg1Poly
      (fun c req st _ res hres => ⟨trivial, hg1 c req st res hres⟩)
  have h2 : IsPPTOn (encCGC2PRIPhase2Caller F.toPrimeOrderGroupFamily)
      (encProd encBool encCGC2PRIState) (cgC2PRIPhase2Run F elemToSS kemPQ ctx outLen A) := by
    unfold cgC2PRIPhase2Run
    exact hA.phase2.run_interpret_preprocess_of_bounded_growth
      (input := encCGC2PRIPhase2Caller F.toPrimeOrderGroupFamily)
      (operationEncoding := encFinEnum HybridROMOp) (stateEncoding := encCGC2PRIState)
      (prepare := fun c => ⟨c.chal.secParam, c.stA,
        ⟨c.groupParameters, c.chal.pk, c.pkT, c.chal.ct, c.ctT, c.kStar⟩⟩)
      (handler := fun c req st => cgC2PRILazyHandler F elemToSS kemPQ ctx outLen (mkEnv2 c) req st)
      (initial := fun c => c.state₁) (by realize_ppt)
      (isPPTOn_cgC2PRILazyHandler hmk2 helem hEffPQ hctx houtLen) (by realize_ppt)
      (fun _ _ => True) (fun _ => trivial) hg2Poly
      (fun c req st _ res hres => ⟨trivial, hg2 c req st res hres⟩)
  unfold cgROMToPQC2PRI
  realize_ppt

/-! ### Section 2: Flagged ROM Bridge & Coupled Phase-2 Simulation -/

/-- Lazy KDF random-oracle handler augmented with `found : Option (List Bool)` matching
`cgC2PRILazyHandler` under `RandomOracle.ofList`. -/
private noncomputable def cgFlaggedROMHandler (F : DecodablePrimeOrderGroupFamily)
    (E : SharedSecretEncoding F) (kemPQ : WordKEM) (ctx : ContextInput → List Bool)
    (outLen : ℕ → ℕ) (n : ℕ) (d : F.Desc) (pkPQ skPQ pkT : List Bool) (b : ZMod (F.order d))
    (checkColl : Bool) (ctPQStar ssPQStar ctTStar : List Bool)
    (req : HybridROMOp × List Bool)
    (st : Option (List Bool) × RandomOracle.Cache (fun _ : List Bool => List Bool)) :
    PMF (List Bool × (Option (List Bool) × RandomOracle.Cache (fun _ : List Bool => List Bool))) :=
  match req.1 with
  | .kdf =>
    (RandomOracle.answer (fun _ => BitString.uniformList (outLen n)) req.2 st.2).map
      fun (r, c') => (r, (st.1, c'))
  | .decaps =>
    let ct := decHybridCiphertext.decode req.2
    let isChal := checkColl && (req.2 == encHybridCiphertext ⟨ctPQStar, ctTStar⟩)
    if isChal || !(isCanonicalHybridCT req.2 && kemPQ.ctSpace n ct.pq) then
      PMF.pure ([], st)
    else
      match kemPQ.decaps n skPQ ct.pq with
      | none => PMF.pure ([], st)
      | some ssPQ =>
        match F.decode d ct.trad with
        | none => PMF.pure ([], st)
        | some U =>
          match E.toSharedSecret d (b • U) with
          | none => PMF.pure ([], st)
          | some ssT =>
            let found' :=
              if checkColl && (ct.trad == ctTStar) && (ssPQ == ssPQStar) &&
                  !(ct.pq == ctPQStar) then
                some ct.pq
              else st.1
            let q := encKDFInput ⟨ssPQ, ssT, ctx ⟨n, ct.pq, ct.trad, pkPQ, pkT⟩⟩
            (RandomOracle.answer (fun _ => BitString.uniformList (outLen n)) q st.2).map
              fun (r, c') => (encSilentOption encBits (some r), (found', c'))

private theorem cgC2PRILazyHandler_step_map {F : DecodablePrimeOrderGroupFamily}
    {E : SharedSecretEncoding F} {elemToSS : F.Desc × List Bool → Option (List Bool)}
    {kemPQ : WordKEM} {ctx : ContextInput → List Bool} {outLen : ℕ → ℕ}
    (helem_eq : ∀ d (P : F.Carrier d), elemToSS (d, F.encode d P) = E.toSharedSecret d P)
    {n : ℕ} {d : F.Desc} {bNat : ℕ} {pkPQ skPQ pkT ctPQStar ssPQStar ctTStar : List Bool}
    {checkColl : Bool} (req : HybridROMOp × List Bool) (st : CGC2PRIState) :
    (ProbComp.eval (cgC2PRILazyHandler F elemToSS kemPQ ctx outLen
      ⟨n, d, bNat, pkPQ, skPQ, pkT, ctPQStar, ssPQStar, ctTStar, checkColl⟩ req st)).map
      (Prod.map id fun s => (s.found, RandomOracle.ofList s.cache)) =
    cgFlaggedROMHandler F E kemPQ ctx outLen n d pkPQ skPQ pkT (bNat : ZMod (F.order d))
      checkColl ctPQStar ssPQStar ctTStar req (st.found, RandomOracle.ofList st.cache) := by
  rcases req with ⟨op, w⟩
  cases op with
  | kdf =>
    have hmem := RandomOracle.memoize_map_ofList
      (fun _ : List Bool => BitString.uniformList (outLen n)) w st.cache
    have hpost := congrArg (PMF.map (fun p : List Bool ×
        RandomOracle.Cache (fun _ : List Bool => List Bool) => (p.1, (st.found, p.2)))) hmem
    simpa only [cgC2PRILazyHandler, cgFlaggedROMHandler, beq_self_eq_true, ↓reduceIte,
      ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_memoize, BitString.eval_sampleList,
      PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def, Prod.map_apply, id_eq] using hpost
  | decaps =>
    have hneq : (HybridROMOp.decaps == HybridROMOp.kdf) = false := rfl
    simp only [cgC2PRILazyHandler, cgFlaggedROMHandler, hneq, Bool.false_eq_true, ↓reduceIte]
    by_cases hbad : (checkColl && (w == encHybridCiphertext ⟨ctPQStar, ctTStar⟩) ||
        !(isCanonicalHybridCT w && kemPQ.ctSpace n (decHybridCiphertext.decode w).pq)) = true
    · simp only [hbad, ↓reduceIte, ProbComp.eval_pure, PMF.pure_map, Prod.map_apply, id_eq]
    · simp only [hbad, Bool.false_eq_true, ↓reduceIte]
      cases hdPQ : kemPQ.decaps n skPQ (decHybridCiphertext.decode w).pq with
      | none => simp only [ProbComp.eval_pure, PMF.pure_map, Prod.map_apply, id_eq]
      | some ssPQ =>
        cases hdecU : F.decode d (decHybridCiphertext.decode w).trad with
        | none =>
          have his : F.isElem (d, (decHybridCiphertext.decode w).trad) = false := by
            simp [DecodablePrimeOrderGroupFamily.isElem, hdecU]
          simp only [his, Bool.not_false, ↓reduceIte, ProbComp.eval_pure, PMF.pure_map,
            Prod.map_apply, id_eq]
        | some U =>
          have hUenc := F.encode_eq_of_decode_eq_some hdecU
          simp only [hUenc, F.isElem_encode, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
            F.smul_encode, helem_eq]
          cases hssT : E.toSharedSecret d ((bNat : ZMod (F.order d)) • U) with
          | none => simp only [ProbComp.eval_pure, PMF.pure_map, Prod.map_apply, id_eq]
          | some ssT =>
            have hmem := RandomOracle.memoize_map_ofList
              (fun _ : List Bool => BitString.uniformList (outLen n))
              (encKDFInput ⟨ssPQ, ssT, ctx ⟨n, (decHybridCiphertext.decode w).pq, F.encode d U,
                pkPQ, pkT⟩⟩) st.cache
            let found' := if checkColl && (F.encode d U == ctTStar) && (ssPQ == ssPQStar) &&
                !((decHybridCiphertext.decode w).pq == ctPQStar) then
              some (decHybridCiphertext.decode w).pq else st.found
            have hpost := congrArg (PMF.map (fun p : List Bool ×
                RandomOracle.Cache (fun _ : List Bool => List Bool) =>
              (encSilentOption encBits (some p.1), (found', p.2)))) hmem
            simpa only [found', ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_memoize,
              BitString.eval_sampleList, PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def,
              Prod.map_apply, id_eq] using hpost

/-- `cgFlaggedROMHandler` in Phase-1 mode (`checkColl = false`) is `hybridROMOracleHandler ... none`
lifted with a constant `none` flag. -/
private theorem cgFlaggedROMHandler_phase1_lift {F : DecodablePrimeOrderGroupFamily}
    {E : SharedSecretEncoding F} {kemPQ : WordKEM} {ctx : ContextInput → List Bool}
    {outLen : ℕ → ℕ} {n : ℕ} {d : F.Desc} {pkPQ skPQ pkT : List Bool} {b : ZMod (F.order d)}
    (req : HybridROMOp × List Bool) (c : RandomOracle.Cache (fun _ : List Bool => List Bool)) :
    (hybridROMOracleHandler F E kemPQ ctx outLen n d pkPQ skPQ pkT b none req c).map
      (Prod.map id fun c' => ((none : Option (List Bool)), c')) =
    cgFlaggedROMHandler F E kemPQ ctx outLen n d pkPQ skPQ pkT b false [] [] [] req (none, c) := by
  rcases req with ⟨op, w⟩
  cases op with
  | kdf =>
    simp only [cgFlaggedROMHandler, hybridROMOracleHandler, routeHybridROMQuery,
      ProbOracleComp.runWith_query]
    rfl
  | decaps =>
    dsimp only [cgFlaggedROMHandler, hybridROMOracleHandler, routeHybridROMQuery]
    simp only [Bool.false_and, Bool.false_or]
    by_cases hok : (isCanonicalHybridCT w && kemPQ.ctSpace n (decHybridCiphertext.decode w).pq) =
        true
    · simp only [hok, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases kemPQ.decaps n skPQ (decHybridCiphertext.decode w).pq with
      | none => simp
      | some ssPQ =>
        cases hdec : F.decode d (decHybridCiphertext.decode w).trad with
        | none => simp
        | some U =>
          have his : F.isElem (d, (decHybridCiphertext.decode w).trad) = true := by
            simp [DecodablePrimeOrderGroupFamily.isElem, hdec]
          have hne0 : (none == some w) = false := rfl
          simp only [Option.bind_some, his, hne0, Bool.and_self, Bool.not_true, Bool.false_or,
            Bool.false_eq_true, ↓reduceIte]
          cases E.toSharedSecret d (b • U) with
          | none => simp
          | some ssT =>
            simp only [ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, PMF.map_comp,
              Function.comp_def]
            rfl
    · simp [hok]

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
    cgFlaggedROMHandler F E kemPQ ctx outLen n d pkPQ skPQ pkT b true ctPQStar ssPQStar
      (F.encode d (a • F.generator d)) req (st.1, simTableToCache F E d b st.2) := by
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
    simp only [cgFlaggedROMHandler, hybridROMOracleHandler, routeHybridROMQuery, found',
      cgNextFound, ProbOracleComp.runWith_query]
  | decaps =>
    dsimp only [cgFlaggedROMHandler, hybridROMOracleHandler, routeHybridROMQuery, found',
      cgNextFound]
    simp only [Bool.true_and]
    by_cases hchal : w = encHybridCiphertext ⟨ctPQStar, ctTStar⟩
    · subst w
      simp [ctTStar]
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
                have hsome := hNonzero d _ (smul_ne_zero_of_ne_zero F.toPrimeOrderGroupFamily d hb
                  (smul_ne_zero_of_ne_zero F.toPrimeOrderGroupFamily d ha (F.generator_ne_zero d)))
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
  rcases hybridROMSimHandler_table_cases (mem_support_of_eval_run_pure hsim) with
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
`cgFlaggedROMHandler`. -/
private noncomputable def cgC2PRIAt (F : DecodablePrimeOrderGroupFamily)
    (E : SharedSecretEncoding F) (kemPQ : WordKEM) (ctx : ContextInput → List Bool)
    (outLen : ℕ → ℕ) (A : HybridROMCCA2Adversary F.toPrimeOrderGroupFamily)
    (n : ℕ) (d : F.Desc) (a b : ZMod (F.order d)) : Game :=
  (ProbComp.eval (kemPQ.keyGen n)).bind fun kPQ =>
  (ProbComp.eval (kemPQ.encaps n kPQ.1)).bind fun ePQ =>
  let pkT := F.encode d (b • F.generator d)
  let ctTStar := F.encode d (a • F.generator d)
  (ProbOracleComp.runWith
    (cgFlaggedROMHandler F E kemPQ ctx outLen n d kPQ.1 kPQ.2 pkT b false [] [] [])
    (A.phase1 ⟨n, d, kPQ.1, pkT⟩) (none, fun _ => none)).bind fun (stA, st₁) =>
  (BitString.uniformList (outLen n)).bind fun kStar =>
  (ProbOracleComp.runWith
    (cgFlaggedROMHandler F E kemPQ ctx outLen n d kPQ.1 kPQ.2 pkT b true ePQ.2 ePQ.1 ctTStar)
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
    (cgFlaggedROMHandler F E kemPQ ctx outLen n d kPQ.1 kPQ.2 pkT (bNat : ZMod (F.order d))
      false [] [] [])
    (fun s : CGC2PRIState => (s.found, RandomOracle.ofList s.cache))
    (fun req st => cgC2PRILazyHandler_step_map helem_eq req st)
    (A.phase1 ⟨n, d, kPQ.1, pkT⟩) ⟨none, []⟩
  have hnil : RandomOracle.ofList ([] : List (List Bool × List Bool)) = fun _ => none := rfl
  rw [hnil] at h1
  dsimp only [pkT] at h1
  rw [← h1, PMF.bind_map]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun (stA, state₁) _ =>
    Probability.PMF.bind_congr_on_support _ _ _ fun kStar _ => ?_
  have h2 := ProbOracleComp.runWith_map_state _
    (cgFlaggedROMHandler F E kemPQ ctx outLen n d kPQ.1 kPQ.2 pkT (bNat : ZMod (F.order d))
      true ePQ.2 ePQ.1 ctTStar)
    (fun s : CGC2PRIState => (s.found, RandomOracle.ofList s.cache))
    (fun req st => cgC2PRILazyHandler_step_map helem_eq req st)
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
        (cgFlaggedROMHandler F E kemPQ ctx outLen n d kPQ.1 kPQ.2 pkT b true ePQ.2 ePQ.1 ctTStar)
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
        (cgFlaggedROMHandler F E kemPQ ctx outLen n d kPQ.1 kPQ.2 pkT b true ePQ.2 ePQ.1 ctTStar)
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
        (cgFlaggedROMHandler F E kemPQ ctx outLen n d kPQ.1 kPQ.2 pkT b false [] [] [])
        (A.phase1 ⟨n, d, kPQ.1, pkT⟩) (none, fun _ => none)).bind fun (stA, st₁) =>
      (BitString.uniformList (outLen n)).bind fun kStar =>
      (ProbOracleComp.runWith
        (cgFlaggedROMHandler F E kemPQ ctx outLen n d kPQ.1 kPQ.2 pkT b true ePQ.2 ePQ.1 ctTStar)
        (A.phase2 ⟨n, stA, ⟨d, kPQ.1, pkT, ePQ.2, ctTStar, kStar⟩⟩) st₁).map
        fun (_, st₂) => isC2PRIWin (kemPQ.toKEM n) kPQ.2 ePQ.2 ePQ.1 (st₂.1.getD [])) true := by
  intro pkT ctTStar simO
  obtain ⟨ssTStar, hss⟩ := Option.isSome_iff_exists.mp
    (hNonzero d _ (smul_ne_zero_of_ne_zero F.toPrimeOrderGroupFamily d
      (mul_ne_zero ha hb) (F.generator_ne_zero d)))
  rw [hss]; dsimp only
  have hctLen : ePQ.2.length = kemPQ.ctLen n :=
    (hWF.encaps_length n kPQ.1 ePQ (hWF.pk_length n kPQ hkPQ) hePQ).2
  have hnil : (fun _ : List Bool => (none : Option (List Bool))) =
      simTableToCache F E d b [] := by funext _; simp [simTableToCache]
  have hLift : ProbOracleComp.runWith
        (cgFlaggedROMHandler F E kemPQ ctx outLen n d kPQ.1 kPQ.2 pkT b false [] [] [])
        (A.phase1 ⟨n, d, kPQ.1, pkT⟩) (none, fun _ => none) =
      (ProbOracleComp.runWith (simO none) (A.phase1 ⟨n, d, kPQ.1, pkT⟩) []).map
        (Prod.map id fun t => (none, simTableToCache F E d b t)) := by
    have hL := (ProbOracleComp.runWith_map_state
      (hybridROMOracleHandler F E kemPQ ctx outLen n d kPQ.1 kPQ.2 pkT b none)
      (cgFlaggedROMHandler F E kemPQ ctx outLen n d kPQ.1 kPQ.2 pkT b false [] [] [])
      (fun c => ((none : Option (List Bool)), c))
      (fun req c => cgFlaggedROMHandler_phase1_lift req c)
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
  refine (succProbability_bind_uniform_le_inv_add _ _ hbound).trans ?_
  simp only [Finset.sum_add_distrib, mul_add, ZMod.card, succProbability_bind_uniform_zmod]
  have hPh1 := phase1_hit_avg_le (E := E) (elemToSS := elemToSS) (ctx := ctx) (outLen := outLen)
    A n d b hQ₁
  rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
  calc (F.order d : ℝ≥0)⁻¹ + (Game.succProbability _ + Game.succProbability _ +
          Game.succProbability _)
      ≤ (F.order d : ℝ≥0)⁻¹ + (Game.succProbability _ + (q₁ : ℝ≥0) * (F.order d : ℝ≥0)⁻¹ +
          Game.succProbability _) := add_le_add le_rfl (add_le_add (add_le_add le_rfl hPh1) le_rfl)
    _ = _ := by ac_rfl

/-- Uniform-exponent CG advantage bound averaged over `d ← setup n`. -/
private theorem cg_uniform_advantage_le {F : DecodablePrimeOrderGroupFamily}
    {E : SharedSecretEncoding F} {setup : ℕ → PMF F.Desc}
    {elemToSS : F.Desc × List Bool → Option (List Bool)}
    {kemPQ : WordKEM} {ctx : ContextInput → List Bool} {outLen : ℕ → ℕ}
    (helem_eq : ∀ d (P : F.Carrier d), elemToSS (d, F.encode d P) = E.toSharedSecret d P)
    (hNonzero : ∀ d (P : F.Carrier d), P ≠ 0 → (E.toSharedSecret d P).isSome)
    (hWF : kemPQ.WellFormed) (hBind : ContextBindsTradCT kemPQ ctx)
    (A : HybridROMCCA2Adversary F.toPrimeOrderGroupFamily) (n : ℕ) {q₁ : ℕ}
    (hQ₁ : ∀ d ∈ (setup n).support, ∀ kPQ ∈ (ProbComp.eval (kemPQ.keyGen n)).support,
      ∀ b : ZMod (F.order d),
        (A.phase1 ⟨n, d, kPQ.1, F.encode d (b • F.generator d)⟩).IsQueryBounded q₁) :
    Game.advantage
        ((setup n).bind fun d =>
          (PMF.uniformOfFintype (ZMod (F.order d))).bind fun a =>
          (PMF.uniformOfFintype (ZMod (F.order d))).bind fun b =>
            hybridROMCCA2At F E kemPQ ctx outLen true A n d a b)
        ((setup n).bind fun d =>
          (PMF.uniformOfFintype (ZMod (F.order d))).bind fun a =>
          (PMF.uniformOfFintype (ZMod (F.order d))).bind fun b =>
            hybridROMCCA2At F E kemPQ ctx outLen false A n d a b) ≤
      Game.succProbability (encodedGapDHWordGame F E setup
        (hybridROMToEncodedGapDH F elemToSS kemPQ ctx outLen A) n) +
      Game.succProbability
        ((setup n).bind fun d =>
          (PMF.uniformOfFintype (ZMod (F.order d))).bind fun a =>
          (PMF.uniformOfFintype (ZMod (F.order d))).bind fun b =>
            cgC2PRIAt F E kemPQ ctx outLen A n d a b) +
      ((q₁ + 2 : ℕ) : ℝ≥0) * expectedInvOrder F.toPrimeOrderGroupFamily setup n := by
  have hPerD : ∀ d ∈ (setup n).support,
      Game.advantage
        ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun a =>
          (PMF.uniformOfFintype (ZMod (F.order d))).bind fun b =>
            hybridROMCCA2At F E kemPQ ctx outLen true A n d a b)
        ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun a =>
          (PMF.uniformOfFintype (ZMod (F.order d))).bind fun b =>
            hybridROMCCA2At F E kemPQ ctx outLen false A n d a b) ≤
      Game.succProbability (encodedGapDHWordGame F E (fun _ => PMF.pure d)
        (hybridROMToEncodedGapDH F elemToSS kemPQ ctx outLen A) n) +
      Game.succProbability ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun a =>
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun b =>
          cgC2PRIAt F E kemPQ ctx outLen A n d a b) +
      ((q₁ + 2 : ℕ) : ℝ≥0) * (F.order d : ℝ≥0)⁻¹ := fun d hd => by
    have : NeZero (F.order d) := ⟨(F.prime_order d).ne_zero⟩
    have hqne : (F.order d : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (F.prime_order d).ne_zero
    refine (advantage_hybridROMCCA2_uniform_le_bad A n d).trans
      ((succProbability_bind_uniform_le_inv_add _ _ fun b hb =>
        cg_fixed_db_bad_le helem_eq hNonzero hWF hBind A n d hb
          fun kPQ hkPQ => hQ₁ d hd kPQ hkPQ b).trans_eq ?_)
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_add, ZMod.card, succProbability_bind_uniform_zmod, ← mul_assoc,
      inv_mul_cancel₀ hqne, one_mul]
    have hEGDH : ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun b =>
          (PMF.uniformOfFintype (ZMod (F.order d))).bind fun a =>
            (ProbComp.eval ((hybridROMToEncodedGapDH F elemToSS kemPQ ctx outLen A
              ⟨n, d, F.encode d (a • F.generator d), F.encode d (b • F.generator d)⟩).run
              fun req => pure (encodedDDHFunctionOracle F E d b req.2))).map
              fun guess => decide (E.toSharedSecret d ((a * b) • F.generator d) = some guess)) =
        encodedGapDHWordGame F E (fun _ => PMF.pure d)
          (hybridROMToEncodedGapDH F elemToSS kemPQ ctx outLen A) n := by
      simp only [encodedGapDHWordGame, Game.withSetup, PMF.pure_bind, ProbComp.eval_bind,
        ProbComp.eval_pure, ProbComp.eval_uniform]
      rw [PMF.bind_comm (PMF.uniformOfFintype (ZMod (F.order d)))]
      rfl
    have hC2 : ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun b =>
          (PMF.uniformOfFintype (ZMod (F.order d))).bind fun a =>
            cgC2PRIAt F E kemPQ ctx outLen A n d a b) =
        ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun a =>
          (PMF.uniformOfFintype (ZMod (F.order d))).bind fun b =>
            cgC2PRIAt F E kemPQ ctx outLen A n d a b) :=
      PMF.bind_comm _ _ _
    rw [hEGDH, hC2]
    have h2 : ((q₁ + 2 : ℕ) : ℝ≥0) = ((q₁ + 1 : ℕ) : ℝ≥0) + 1 := by push_cast; ring
    rw [h2, add_mul, one_mul]; ac_rfl
  simpa only [encodedGapDHWordGame, Game.withSetup, PMF.pure_bind] using
    advantage_bind_setup_le_add_two_expectedInvOrder (F := F.toPrimeOrderGroupFamily) setup n _ _
      (fun d => encodedGapDHWordGame F E (fun _ => PMF.pure d)
        (hybridROMToEncodedGapDH F elemToSS kemPQ ctx outLen A) n)
      (fun d => (PMF.uniformOfFintype (ZMod (F.order d))).bind fun a =>
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun b =>
          cgC2PRIAt F E kemPQ ctx outLen A n d a b)
      ((q₁ + 2 : ℕ) : ℝ≥0) hPerD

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
    unfold c2priWordContext; realize_ppt
  have hDescBound : ∃ descBound : ℕ → ℕ, PolynomiallyBounded descBound ∧
      ∀ n d, d ∈ (setup n).support → (F.encDesc d).length ≤ descBound n := by
    obtain ⟨c, k, hlen⟩ := hsetup.length_le
    refine ⟨fun n => c * (n + 1) ^ k, by fun_prop, fun n d hd => ?_⟩
    simpa only [encUnary_apply, List.length_replicate] using hlen n d (hsetupEq n ▸ hd)
  intro A hA
  obtain ⟨Q₁, hQ₁Poly, hQ₁⟩ := exists_phase1_queryBound hA hEffPQ hDescBound
  have hRed := hEGDH (hybridROMToEncodedGapDH F elemToSS kemPQ (c2priWordContext label) outLen A)
    (isOraclePPTOn_hybridROMToEncodedGapDH helem hEffPQ hctx houtLen hA)
  have hC2 := hC2PRI (cgROMToPQC2PRI F setupProb elemToSS kemPQ (c2priWordContext label) outLen A)
    (isPPTOn_cgROMToPQC2PRI hsetup helem hEffPQ hctx houtLen hA)
  have hInv := hEGDH.negligible_expected_inv_order helem helem_eq hNonzero
  have hle : ∀ n, Game.advantage
      (hybridROMCCA2RealGame F E setup kemPQ (c2priWordContext label) outLen A n)
      (hybridROMCCA2IdealGame F E setup kemPQ (c2priWordContext label) outLen A n) ≤
      Game.succProbability (encodedGapDHWordGame F E setup
        (hybridROMToEncodedGapDH F elemToSS kemPQ (c2priWordContext label) outLen A) n) +
      Game.succProbability (ProbComp.eval (c2priGame kemPQ
        (cgROMToPQC2PRI F setupProb elemToSS kemPQ (c2priWordContext label) outLen A) n)) +
      ((Q₁ n + 2 : ℕ) : ℝ≥0) * expectedInvOrder F.toPrimeOrderGroupFamily setup n +
      6 / 2 ^ n := fun n => by
    have hC2Hop : Game.succProbability
        ((setup n).bind fun d =>
          (PMF.uniformOfFintype (ZMod (F.order d))).bind fun a =>
          (PMF.uniformOfFintype (ZMod (F.order d))).bind fun b =>
            cgC2PRIAt F E kemPQ (c2priWordContext label) outLen A n d a b) ≤
        Game.succProbability (ProbComp.eval (c2priGame kemPQ
          (cgROMToPQC2PRI F setupProb elemToSS kemPQ (c2priWordContext label) outLen A) n)) +
        2 / 2 ^ n := by
      have hadv : Game.advantage
          (ProbComp.eval (c2priGame kemPQ
            (cgROMToPQC2PRI F setupProb elemToSS kemPQ (c2priWordContext label) outLen A) n))
          ((setup n).bind fun d =>
            (PMF.uniformOfFintype (ZMod (F.order d))).bind fun a =>
            (PMF.uniformOfFintype (ZMod (F.order d))).bind fun b =>
              cgC2PRIAt F E kemPQ (c2priWordContext label) outLen A n d a b) ≤ 2 / 2 ^ n := by
        rw [eval_c2priGame_cgROMToPQC2PRI_eq hsetupEq helem_eq]
        exact Game.advantage_bind_le_nnreal (setup n) _ _ fun d =>
          F.toPrimeOrderGroupFamily.advantage_bind_sampleExp_pair_le n d _
      rw [← NNReal.coe_le_coe, NNReal.coe_add]
      rw [← NNReal.coe_le_coe, Game.coe_advantage] at hadv
      linarith [neg_le_abs ((Game.succProbability (ProbComp.eval (c2priGame kemPQ
        (cgROMToPQC2PRI F setupProb elemToSS kemPQ (c2priWordContext label) outLen A) n)) : ℝ) -
        Game.succProbability ((setup n).bind fun d =>
          (PMF.uniformOfFintype (ZMod (F.order d))).bind fun a =>
          (PMF.uniformOfFintype (ZMod (F.order d))).bind fun b =>
            cgC2PRIAt F E kemPQ (c2priWordContext label) outLen A n d a b))]
    have hUnif := cg_uniform_advantage_le (outLen := outLen) helem_eq hNonzero hWF
      (contextBindsTradCT_c2pri kemPQ label) A n (hQ₁ n)
    have hHop := hybridROMCCA2_uniform_hop (F := F) (E := E) (setup := setup) (kemPQ := kemPQ)
      (ctx := c2priWordContext label) (outLen := outLen) A n
    rw [← NNReal.coe_le_coe] at hHop hUnif hC2Hop ⊢
    push_cast at hHop hUnif hC2Hop ⊢
    have h6 : (2 : ℝ) / 2 ^ n + 4 / 2 ^ n = 6 / 2 ^ n := by ring
    linarith
  have hQ₁Add : PolynomiallyBounded (fun n => Q₁ n + 2) := by fun_prop
  negligible using hle

end Cslib.Crypto.Protocols.KEM.HybridCombiner
