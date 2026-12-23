/-
Copyright (c) 2026 Chris Wood, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Wood, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.PseudorandomGenerator
public import CslibFrontier.Crypto.Protocols.KEM.HybridCombiner.ROMINDCCA2
public import CslibFrontier.Crypto.Protocols.KEM.HybridCombiner.SharedSeed
import CslibFrontier.Crypto.Game.UniformListGuess
import CslibFrontier.Languages.Probabilistic.Norm -- shake: keep
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizeOraclePPT
import CslibFrontier.Tactic.RealizePPT

/-!
# Shared-Seed Key-Format ROM IND-CCA2 Transfer for Nominal-Group Combiners

This module proves the shared-seed vs. expanded-key random-oracle IND-CCA2 security transfer of
[ConnollyBarnesGrubbs2026], Section 5.2 and PR `#130` Section 6.4.1 (commit `f66e61012992`),
for nominal-group hybrid combiners (UG and CG under `HybridROMINDCCA2`).

Reusing the closed lazy-table KDF random-oracle simulator `hybridROMLazyHandler` from
`ROMINDCCA2.lean`, three uniform strict-PPT distinguishers transfer pre- and post-challenge ROM
IND-CCA2 security from independent expanded keys (`HybridROMINDCCA2`) to compact shared-seed keys
(`SharedSeedROMINDCCA2`):
1. `sharedSeedGToPRG`: reduces the PRG-output vs. uniform-seed hop to `PseudorandomGenerator`.
2. `sharedSeedGToPQDerive`: reduces PQ `DeriveKeyPair` vs. `GenerateKeyPair`.
3. `sharedSeedGToRandomScalar`: reduces traditional `RandomScalar` vs. group exponent sampling
   `PrimeOrderGroupFamily.sampleExp`.
4. `not_sharedSeedROMINDCCA2_constPRG`: checked negative witness refuting `SharedSeedROMINDCCA2`
   when the PRG hypothesis is dropped (constant seed expansion yields advantage `≥ 1 / 2`).

## Main definitions

* `Cslib.Crypto.Protocols.KEM.HybridCombiner.encRandomScalarInput`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.encRandomScalarDistInput`: canonical input encodings
  for `RandomScalar` and its distinguisher.
* `Cslib.Crypto.Protocols.KEM.HybridCombiner.hybridROMCCA2WithKey`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.sharedSeedROMCCA2Game`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.sharedSeedROMCCA2RealGame`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.sharedSeedROMCCA2IdealGame`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.SharedSeedROMINDCCA2`: pre+post-challenge
  shared-seed random-oracle IND-CCA2 games and security notion for nominal-group combiners.
* `Cslib.Crypto.Protocols.KEM.HybridCombiner.sharedSeedGToPRG`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.sharedSeedGToPQDerive`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.sharedSeedGToRandomScalar`: uniform strict-PPT
  distinguishers for the G-type shared-seed hybrid transfer.

## Main results

* `Cslib.Crypto.Protocols.KEM.HybridCombiner.isPPT_sharedSeedGToPRG`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.isPPT_sharedSeedGToPQDerive`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.isPPTOn_sharedSeedGToRandomScalar`: uniform strict-PPT
  certificates for the G-type shared-seed distinguishers.
* `Cslib.Crypto.Protocols.KEM.HybridCombiner.sharedSeedROMINDCCA2_of_expanded`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.sharedSeedROMINDCCA2_of_expanded_exact`:
  asymptotic shared-seed `SharedSeedROMINDCCA2` transfer for nominal-group combiners.
* `Cslib.Crypto.Protocols.KEM.HybridCombiner.not_sharedSeedROMINDCCA2_constPRG`: checked negative
  witness refuting `SharedSeedROMINDCCA2` under constant PRG expansion.

## References

* [D. Connolly, R. Barnes, P. Grubbs, *Hybrid PQ/T Key Encapsulation
  Mechanisms*][ConnollyBarnesGrubbs2026], Sections 4.1, 4.3, 5.1.1, 5.1.2, 5.2, and PR `#130`
  Sections 4.1, 5.7, and 6.4.1 (commits `7f5e2c605c22` and `f66e61012992`).
-/

public section

namespace Cslib.Crypto.Protocols.KEM.HybridCombiner

open Cslib Cslib.Crypto Cslib.Crypto.Encryption Probability Turing.MultiTapeTM
open scoped NNReal ENNReal

/-! ### Section 1: Shared-Seed Nominal-Group ROM IND-CCA2 Games -/

/-- Named encoding for `(n, d, seed)` inputs to `randomScalar`. -/
abbrev encRandomScalarInput (F : PrimeOrderGroupFamily) : (ℕ × F.Desc × List Bool) ↪ List Bool :=
  encProd encUnary (encProd F.encDesc encBits)

/-- Named encoding for `(n, d, bNat?)` inputs to `sharedSeedGToRandomScalar`. -/
abbrev encRandomScalarDistInput (F : PrimeOrderGroupFamily) : (ℕ × F.Desc × Option ℕ) ↪ List Bool :=
  encProd encUnary (encProd F.encDesc (encSilentOption encNat))

/-- Inner fixed-key body of `hybridROMCCA2At` for a given PQ key pair `(pkPQ, skPQ)` and
group exponents `(a, b)`. -/
-- negative-witness: not_sharedSeedROMINDCCA2_constPRG
@[expose] noncomputable def hybridROMCCA2WithKey (F : DecodablePrimeOrderGroupFamily)
    (E : SharedSecretEncoding F) (kemPQ : WordKEM) (ctx : ContextInput → List Bool)
    (outLen : ℕ → ℕ) (isReal : Bool)
    (A : HybridROMCCA2Adversary F.toPrimeOrderGroupFamily)
    (n : ℕ) (d : F.Desc) (pkPQ skPQ : List Bool) (a b : ZMod (F.order d)) : Game :=
  let pkT := F.encode d (b • F.generator d)
  let ctTStar := F.encode d (a • F.generator d)
  (ProbOracleComp.runWith
      (hybridROMOracleHandler F E kemPQ ctx outLen n d pkPQ skPQ pkT b none)
      (A.phase1 ⟨n, d, pkPQ, pkT⟩) (fun _ => none)).bind fun (stA, cache₁) =>
  (ProbComp.eval (kemPQ.encaps n pkPQ)).bind fun ePQ =>
  match E.toSharedSecret d ((a * b) • F.generator d) with
  | none => PMF.pure false
  | some ssTStar =>
    let qStar := encKDFInput ⟨ePQ.1, ssTStar, ctx ⟨n, ePQ.2, ctTStar, pkPQ, pkT⟩⟩
    let step : PMF (List Bool × RandomOracle.Cache (fun _ : List Bool => List Bool)) :=
      if isReal then
        RandomOracle.answer (fun _ => BitString.uniformList (outLen n)) qStar cache₁
      else
        (BitString.uniformList (outLen n)).map fun kStar => (kStar, cache₁)
    step.bind fun (kStar, cache₂) =>
    (ProbOracleComp.runWith
      (hybridROMOracleHandler F E kemPQ ctx outLen n d pkPQ skPQ pkT b
        (some (encHybridCiphertext ⟨ePQ.2, ctTStar⟩)))
      (A.phase2 ⟨n, stA, ⟨d, pkPQ, pkT, ePQ.2, ctTStar, kStar⟩⟩) cache₂).map Prod.fst

/-- Shared-seed pre+post-challenge ROM IND-CCA2 experiment (parameterized by `isReal : Bool`) for
nominal-group hybrid combiners (UG / CG, [ConnollyBarnesGrubbs2026], Section 5.2 and PR `#130`
Section 6.4.1): draws `d ← setup n` and `seed ← BitString.uniformList n`, expands `seed` via `prg`
into `(s₁, s₂)`, derives `(pkPQ, skPQ) := derivePQ n s₁` and `bNat := randomScalar n d s₂`, and
runs `hybridROMCCA2WithKey` (returning `false` if any derivation step fails). -/
-- negative-witness: not_sharedSeedROMINDCCA2_constPRG
@[expose] noncomputable def sharedSeedROMCCA2Game (F : DecodablePrimeOrderGroupFamily)
    (E : SharedSecretEncoding F) (setup : ℕ → PMF F.Desc) (kemPQ : WordKEM)
    (ctx : ContextInput → List Bool) (outLen : ℕ → ℕ) (prg : List Bool → List Bool)
    (seedPQLen seedTradLen : ℕ → ℕ)
    (derivePQ : ℕ → List Bool → Option (List Bool × List Bool))
    (randomScalar : ℕ → F.Desc → List Bool → Option ℕ) (isReal : Bool)
    (A : HybridROMCCA2Adversary F.toPrimeOrderGroupFamily) (n : ℕ) : Game :=
  (setup n).bind fun d =>
  (BitString.uniformList n).bind fun seed =>
    match (splitSeedBits (seedPQLen n) (seedTradLen n) (prg seed)).bind fun s =>
        (derivePQ n s.1).bind fun pq => (randomScalar n d s.2).map fun bNat => (pq, bNat) with
    | none => PMF.pure false
    | some (pq, bNat) =>
      (ProbComp.eval (F.sampleExp n d)).bind fun aNat =>
        hybridROMCCA2WithKey F E kemPQ ctx outLen isReal A n d pq.1 pq.2 aNat bNat

/-- Real pre+post-challenge shared-seed ROM IND-CCA2 game for nominal-group hybrid combiners. -/
noncomputable abbrev sharedSeedROMCCA2RealGame (F : DecodablePrimeOrderGroupFamily)
    (E : SharedSecretEncoding F) (setup : ℕ → PMF F.Desc) (kemPQ : WordKEM)
    (ctx : ContextInput → List Bool) (outLen : ℕ → ℕ) (prg : List Bool → List Bool)
    (seedPQLen seedTradLen : ℕ → ℕ)
    (derivePQ : ℕ → List Bool → Option (List Bool × List Bool))
    (randomScalar : ℕ → F.Desc → List Bool → Option ℕ)
    (A : HybridROMCCA2Adversary F.toPrimeOrderGroupFamily) (n : ℕ) : Game :=
  sharedSeedROMCCA2Game F E setup kemPQ ctx outLen prg seedPQLen seedTradLen derivePQ
    randomScalar true A n

/-- Ideal pre+post-challenge shared-seed ROM IND-CCA2 game for nominal-group hybrid combiners. -/
noncomputable abbrev sharedSeedROMCCA2IdealGame (F : DecodablePrimeOrderGroupFamily)
    (E : SharedSecretEncoding F) (setup : ℕ → PMF F.Desc) (kemPQ : WordKEM)
    (ctx : ContextInput → List Bool) (outLen : ℕ → ℕ) (prg : List Bool → List Bool)
    (seedPQLen seedTradLen : ℕ → ℕ)
    (derivePQ : ℕ → List Bool → Option (List Bool × List Bool))
    (randomScalar : ℕ → F.Desc → List Bool → Option ℕ)
    (A : HybridROMCCA2Adversary F.toPrimeOrderGroupFamily) (n : ℕ) : Game :=
  sharedSeedROMCCA2Game F E setup kemPQ ctx outLen prg seedPQLen seedTradLen derivePQ
    randomScalar false A n

/-- **Shared-seed pre+post-challenge ROM IND-CCA2 security** for nominal-group hybrid combiners
([ConnollyBarnesGrubbs2026], Section 5.2 and PR `#130` Section 6.4.1). -/
@[expose] def SharedSeedROMINDCCA2 (F : DecodablePrimeOrderGroupFamily)
    (E : SharedSecretEncoding F) (setup : ℕ → PMF F.Desc) (kemPQ : WordKEM)
    (ctx : ContextInput → List Bool) (outLen : ℕ → ℕ) (prg : List Bool → List Bool)
    (seedPQLen seedTradLen : ℕ → ℕ)
    (derivePQ : ℕ → List Bool → Option (List Bool × List Bool))
    (randomScalar : ℕ → F.Desc → List Bool → Option ℕ) : Prop :=
  Game.Indistinguishable
    (sharedSeedROMCCA2RealGame F E setup kemPQ ctx outLen prg seedPQLen seedTradLen derivePQ
      randomScalar)
    (sharedSeedROMCCA2IdealGame F E setup kemPQ ctx outLen prg seedPQLen seedTradLen derivePQ
      randomScalar)
    HybridROMCCA2Adversary.IsPPT

/-! ### Section 2: Lazy-ROM Simulator for G-Type Shared-Seed Distinguishers -/

/-- Caller context for Phase 1 of `sharedSeedGGameBody`. -/
private structure GPhase1Caller (F : PrimeOrderGroupFamily) where
  /-- Security parameter `n`. -/
  secParam : ℕ
  /-- Group description `d`. -/
  groupParameters : F.Desc
  /-- Traditional recipient scalar representative `bNat`. -/
  bNat : ℕ
  /-- Post-quantum public key `pk_PQ`. -/
  pkPQ : List Bool
  /-- Post-quantum secret key `sk_PQ`. -/
  skPQ : List Bool
  /-- Encoded traditional public key `pk_T`. -/
  pkT : List Bool

/-- Framed encoding of `GPhase1Caller F`. -/
private enc_structure encGPhase1Caller (F : PrimeOrderGroupFamily) : GPhase1Caller F where
  secParam : encUnary, groupParameters : F.encDesc, bNat : encNat, pkPQ : encBits,
  skPQ : encBits, pkT : encBits

/-- Caller context for Phase 2 of `sharedSeedGGameBody`. -/
private structure GPhase2Caller (F : PrimeOrderGroupFamily) where
  /-- Phase 1 caller context (`n, d, bNat, pk_PQ, sk_PQ, pk_T`). -/
  phase1 : GPhase1Caller F
  /-- Adversary Phase 1 saved state `stA`. -/
  advState : List Bool
  /-- Post-quantum challenge ciphertext `ct_PQ*`. -/
  ctPQ : List Bool
  /-- Traditional challenge ciphertext `ct_T*`. -/
  ctTrad : List Bool
  /-- Challenge symmetric key `k*`. -/
  key : List Bool
  /-- Lazy KDF random-oracle cache carried into Phase 2. -/
  cache : List (List Bool × List Bool)

/-- Framed encoding of `GPhase2Caller F`. -/
private enc_structure encGPhase2Caller (F : PrimeOrderGroupFamily) : GPhase2Caller F where
  phase1 : (encGPhase1Caller F), advState : encBits, ctPQ : encBits, ctTrad : encBits,
  key : encBits, cache : (encMemoCache encBits encBits)

/-- Closed lazy-ROM simulator for `hybridROMCCA2WithKey` at `(n, d, pq?, bNat?)`, delegating the
lazy KDF random oracle to `hybridROMLazyHandler` from `ROMINDCCA2.lean`. -/
private noncomputable def sharedSeedGGameBody (F : DecodablePrimeOrderGroupFamily)
    (elemToSS : F.Desc × List Bool → Option (List Bool))
    (kemPQ : WordKEM) (ctx : ContextInput → List Bool) (outLen : ℕ → ℕ) (isReal : Bool)
    (A : HybridROMCCA2Adversary F.toPrimeOrderGroupFamily)
    (n : ℕ) (d : F.Desc) (pq? : Option (List Bool × List Bool)) (bNat? : Option ℕ) :
    ProbComp Bool :=
  match pq?, bNat? with
  | some (pkPQ, skPQ), some bNat => do
    let gWord := F.encode d (F.generator d)
    let pkT := F.smul (d, bNat, gWord)
    let c1 : GPhase1Caller F.toPrimeOrderGroupFamily := ⟨n, d, bNat, pkPQ, skPQ, pkT⟩
    let env1 : HybridROMLazyEnv F.toPrimeOrderGroupFamily :=
      ⟨c1.secParam, c1.groupParameters, c1.bNat, c1.pkPQ, c1.skPQ, c1.pkT, none⟩
    let (stA, st₁) ← (OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
        (hybridROMLazyHandler F elemToSS kemPQ ctx outLen (fun _ _ (u : Unit) => u) env1))
      (A.phase1 ⟨c1.secParam, c1.groupParameters, c1.pkPQ, c1.pkT⟩)).run ((), [])
    let aNat ← F.sampleExp n d
    let ctTStar := F.smul (d, aNat, gWord)
    let ePQ ← kemPQ.encaps n pkPQ
    match elemToSS (d, F.smul (d, bNat, ctTStar)) with
    | none => pure false
    | some ssTStar => do
      let qStar := encKDFInput ⟨ePQ.1, ssTStar, ctx ⟨n, ePQ.2, ctTStar, pkPQ, pkT⟩⟩
      let step : ProbComp (List Bool × List (List Bool × List Bool)) :=
        if isReal then
          Cslib.memoize (fun _ => BitString.sampleList (outLen n)) qStar st₁.2
        else
          (fun k => (k, st₁.2)) <$> BitString.sampleList (outLen n)
      let (kStar, cache₂) ← step
      let c2 : GPhase2Caller F.toPrimeOrderGroupFamily :=
        ⟨c1, stA, ePQ.2, ctTStar, kStar, cache₂⟩
      let env2 : HybridROMLazyEnv F.toPrimeOrderGroupFamily :=
        ⟨c2.phase1.secParam, c2.phase1.groupParameters, c2.phase1.bNat, c2.phase1.pkPQ,
          c2.phase1.skPQ, c2.phase1.pkT, some (encHybridCiphertext ⟨c2.ctPQ, c2.ctTrad⟩)⟩
      let (bOut, _) ← (OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
          (hybridROMLazyHandler F elemToSS kemPQ ctx outLen (fun _ _ (u : Unit) => u) env2))
        (A.phase2 ⟨c2.phase1.secParam, c2.advState, ⟨c2.phase1.groupParameters, c2.phase1.pkPQ,
          c2.phase1.pkT, c2.ctPQ, c2.ctTrad, c2.key⟩⟩)).run ((), c2.cache)
      return bOut
  | _, _ => pure false

private theorem isPPTOn_sharedSeedGGameBody {F : DecodablePrimeOrderGroupFamily}
    {elemToSS : F.Desc × List Bool → Option (List Bool)}
    {kemPQ : WordKEM} {ctx : ContextInput → List Bool} {outLen : ℕ → ℕ}
    (helem : ComputableInPolyTime elemToSS (encProd F.encDesc encBits) (encSilentOption encBits))
    (hEffPQ : kemPQ.Efficient) (hctx : ComputableInPolyTime ctx encContextInput encBits)
    (houtLen : ComputableInPolyTime outLen encUnary encUnary)
    (isReal : Bool) {A : HybridROMCCA2Adversary F.toPrimeOrderGroupFamily} (hA : A.IsPPT) :
    IsPPTOn
      (encProd encUnary (encProd F.encDesc
        (encProd (encSilentOption (encProd encBits encBits)) (encSilentOption encNat))))
      encBool
      (fun p => sharedSeedGGameBody F elemToSS kemPQ ctx outLen isReal A p.1 p.2.1 p.2.2.1
        p.2.2.2) := by
  have _ := F.computableInPolyTime_generator; have _ := F.computableInPolyTime_smul
  have _ := hEffPQ.encaps_ppt
  have _ : ComputableInPolyTime (fun x : KDFInput => encKDFInput x) encKDFInput encBits :=
    ComputableInPolyTime.encoding_comp (ComputableInPolyTime.id' (encIn := encKDFInput))
  let mkEnv1 (c : GPhase1Caller F.toPrimeOrderGroupFamily) :
      HybridROMLazyEnv F.toPrimeOrderGroupFamily :=
    ⟨c.secParam, c.groupParameters, c.bNat, c.pkPQ, c.skPQ, c.pkT, none⟩
  have hmk1 : ComputableInPolyTime mkEnv1 (encGPhase1Caller F.toPrimeOrderGroupFamily)
      (encHybridROMLazyEnv F.toPrimeOrderGroupFamily) := by realize_ppt [mkEnv1]
  have hH1 := isPPTOn_hybridROMLazyHandler (encAux := encUnit)
    (onDecaps := fun _ _ _ (u : Unit) => u) hmk1 (by realize_ppt) helem hEffPQ hctx houtLen
  obtain ⟨_, hg1Poly, hg1⟩ := hybridROMLazyHandler_growth (encAux := encUnit)
    (onDecaps := fun _ _ _ (u : Unit) => u) (auxGrowth := fun _ _ => 0) hmk1
    ⟨fun _ => 0, by fun_prop, fun _ => le_rfl⟩ (fun _ _ _ _ _ => Nat.le_add_right _ _)
    helem hEffPQ hctx houtLen
  have _ := hA.phase1.run_interpret_preprocess_of_bounded_growth
    (input := encGPhase1Caller F.toPrimeOrderGroupFamily)
    (operationEncoding := encFinEnum HybridROMOp)
    (stateEncoding := encProd encUnit (encMemoCache encBits encBits))
    (prepare := fun c => ⟨c.secParam, c.groupParameters, c.pkPQ, c.pkT⟩)
    (handler := fun c req st =>
      hybridROMLazyHandler F elemToSS kemPQ ctx outLen (fun _ _ (u : Unit) => u)
        (mkEnv1 c) req st)
    (initial := fun _ => ((), [])) (by realize_ppt) hH1 (by realize_ppt)
    (fun _ _ => True) (fun _ => trivial) hg1Poly
    (fun c req st _ res hres => ⟨trivial, hg1 c req st res hres⟩)
  let mkEnv2 (c : GPhase2Caller F.toPrimeOrderGroupFamily) :
      HybridROMLazyEnv F.toPrimeOrderGroupFamily :=
    ⟨c.phase1.secParam, c.phase1.groupParameters, c.phase1.bNat, c.phase1.pkPQ, c.phase1.skPQ,
      c.phase1.pkT, some (encHybridCiphertext ⟨c.ctPQ, c.ctTrad⟩)⟩
  have hmk2 : ComputableInPolyTime mkEnv2 (encGPhase2Caller F.toPrimeOrderGroupFamily)
      (encHybridROMLazyEnv F.toPrimeOrderGroupFamily) := by realize_ppt [mkEnv2]
  have hH2 := isPPTOn_hybridROMLazyHandler (encAux := encUnit)
    (onDecaps := fun _ _ _ (u : Unit) => u) hmk2 (by realize_ppt) helem hEffPQ hctx houtLen
  obtain ⟨_, hg2Poly, hg2⟩ := hybridROMLazyHandler_growth (encAux := encUnit)
    (onDecaps := fun _ _ _ (u : Unit) => u) (auxGrowth := fun _ _ => 0) hmk2
    ⟨fun _ => 0, by fun_prop, fun _ => le_rfl⟩ (fun _ _ _ _ _ => Nat.le_add_right _ _)
    helem hEffPQ hctx houtLen
  have _ := hA.phase2.run_interpret_preprocess_of_bounded_growth
    (input := encGPhase2Caller F.toPrimeOrderGroupFamily)
    (operationEncoding := encFinEnum HybridROMOp)
    (stateEncoding := encProd encUnit (encMemoCache encBits encBits))
    (prepare := fun c => ⟨c.phase1.secParam, c.advState, ⟨c.phase1.groupParameters,
      c.phase1.pkPQ, c.phase1.pkT, c.ctPQ, c.ctTrad, c.key⟩⟩)
    (handler := fun c req st =>
      hybridROMLazyHandler F elemToSS kemPQ ctx outLen (fun _ _ (u : Unit) => u)
        (mkEnv2 c) req st)
    (initial := fun c => ((), c.cache)) (by realize_ppt) hH2 (by realize_ppt)
    (fun _ _ => True) (fun _ => trivial) hg2Poly
    (fun c req st _ res hres => ⟨trivial, hg2 c req st res hres⟩)
  unfold sharedSeedGGameBody
  realize_ppt

private theorem eval_sharedSeedGGameBody_eq {F : DecodablePrimeOrderGroupFamily}
    {E : SharedSecretEncoding F} {elemToSS : F.Desc × List Bool → Option (List Bool)}
    (helem_eq : ∀ d (P : F.Carrier d), elemToSS (d, F.encode d P) = E.toSharedSecret d P)
    {kemPQ : WordKEM} {ctx : ContextInput → List Bool} {outLen : ℕ → ℕ}
    (isReal : Bool) (A : HybridROMCCA2Adversary F.toPrimeOrderGroupFamily)
    (n : ℕ) (d : F.Desc) (pq? : Option (List Bool × List Bool)) (bNat? : Option ℕ) :
    ProbComp.eval (sharedSeedGGameBody F elemToSS kemPQ ctx outLen isReal A n d pq? bNat?) =
      match pq?, bNat? with
      | some (pkPQ, skPQ), some bNat =>
        (ProbComp.eval (F.sampleExp n d)).bind fun aNat =>
          hybridROMCCA2WithKey F E kemPQ ctx outLen isReal A n d pkPQ skPQ aNat bNat
      | _, _ => PMF.pure false := by
  rcases pq? with _ | ⟨pkPQ, skPQ⟩
  · simp [sharedSeedGGameBody]
  rcases bNat? with _ | bNat
  · simp [sharedSeedGGameBody]
  simp only [sharedSeedGGameBody, hybridROMCCA2WithKey, F.smul_encode, ProbComp.eval_bind,
    ProbOracleComp.eval_run_interpret_eq_runWith]
  let pkT := F.encode d ((bNat : ZMod (F.order d)) • F.generator d)
  have hrun {α : Type} (ctChal? : Option (List Bool)) (prog : FunctionOracleComp HybridROMOp α)
      (s₀ : Unit × List (List Bool × List Bool)) :=
    ProbOracleComp.runWith_map_state
      (fun req st => ProbComp.eval (hybridROMLazyHandler F elemToSS kemPQ ctx outLen
        (fun _ _ (u : Unit) => u) ⟨n, d, bNat, pkPQ, skPQ, pkT, ctChal?⟩ req st))
      (hybridROMOracleHandler F E kemPQ ctx outLen n d pkPQ skPQ pkT (bNat : ZMod (F.order d))
        ctChal?)
      (fun s => RandomOracle.ofList s.2)
      (fun req st => by
        rcases st with ⟨⟨⟩, cache⟩
        have h1 := congrArg (PMF.map (Prod.map id Prod.snd))
          (hybridROMLazyHandler_step_map (kemPQ := kemPQ) (ctx := ctx) (outLen := outLen)
            (n := n) (d := d) (bNat := bNat) (pkPQ := pkPQ) (skPQ := skPQ) (pkT := pkT)
            (ctChal? := ctChal?) (fun _ _ (u : Unit) => u) helem_eq req ((), cache))
        rw [← hybridROMFlaggedOracleHandler_lift_const () req (RandomOracle.ofList cache)] at h1
        simpa only [PMF.map_comp, Function.comp_def, Prod.map_def, Prod.mk.eta, id_eq,
          PMF.map_id'] using h1)
      prog s₀
  have h1 := hrun none (A.phase1 ⟨n, d, pkPQ, pkT⟩) ((), [])
  change _ = ProbOracleComp.runWith _ _ (fun _ => none) at h1
  rw [PMF.bind_comm (ProbComp.eval (F.sampleExp n d)), ← h1, PMF.bind_map]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun (stA, st₁) _ =>
    Probability.PMF.bind_congr_on_support _ _ _ fun aNat _ =>
    Probability.PMF.bind_congr_on_support _ _ _ fun ePQ _ => ?_
  rw [smul_smul, mul_comm (bNat : ZMod (F.order d)), helem_eq]
  cases hss : E.toSharedSecret d
      (((aNat : ZMod (F.order d)) * (bNat : ZMod (F.order d))) • F.generator d) with
  | none => simp
  | some ssTStar =>
    dsimp only
    let ctTStar := F.encode d ((aNat : ZMod (F.order d)) • F.generator d)
    let qStar := encKDFInput ⟨ePQ.1, ssTStar, ctx ⟨n, ePQ.2, ctTStar, pkPQ, pkT⟩⟩
    have hstep : (ProbComp.eval (if isReal then
          Cslib.memoize (fun _ => BitString.sampleList (outLen n)) qStar st₁.2
        else (fun k => (k, st₁.2)) <$> BitString.sampleList (outLen n))).map
          (Prod.map id RandomOracle.ofList) =
        if isReal then
          RandomOracle.answer (fun _ => BitString.uniformList (outLen n)) qStar
            (RandomOracle.ofList st₁.2)
        else
          (BitString.uniformList (outLen n)).map fun kStar =>
            (kStar, RandomOracle.ofList st₁.2) := by
      cases isReal
      · simp [ProbComp.eval_map, BitString.eval_sampleList, PMF.map_comp, Function.comp_def]
      · simpa only [↓reduceIte, ProbComp.eval_memoize, BitString.eval_sampleList, Prod.map_def,
          id_eq] using RandomOracle.memoize_map_ofList _ qStar st₁.2
    rw [ProbComp.eval_bind, ← hstep, PMF.bind_map]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun (kStar, cache₂) _ => ?_
    have h2 := hrun (some (encHybridCiphertext ⟨ePQ.2, ctTStar⟩))
      (A.phase2 ⟨n, stA, ⟨d, pkPQ, pkT, ePQ.2, ctTStar, kStar⟩⟩) ((), cache₂)
    simp only [Function.comp_def, Prod.map_apply, id_eq, ProbComp.eval_bind, ProbComp.eval_pure,
      ProbOracleComp.eval_run_interpret_eq_runWith, ← h2, pkT, ctTStar, PMF.map, PMF.bind_bind,
      PMF.pure_bind]

/-! ### Section 3: G-Type Shared-Seed Distinguishers & Transfer Theorems -/

/-- Uniform strict-PPT PRG distinguisher for the G-type shared-seed hybrid transfer
([ConnollyBarnesGrubbs2026], PR `#130` Section 6.4.1, Hop 1). -/
noncomputable def sharedSeedGToPRG (F : DecodablePrimeOrderGroupFamily)
    (setupProb : ℕ → ProbComp F.Desc) (elemToSS : F.Desc × List Bool → Option (List Bool))
    (kemPQ : WordKEM) (ctx : ContextInput → List Bool) (outLen : ℕ → ℕ)
    (seedPQLen seedTradLen : ℕ → ℕ)
    (derivePQ : ℕ → List Bool → Option (List Bool × List Bool))
    (randomScalar : ℕ → F.Desc → List Bool → Option ℕ) (isReal : Bool)
    (A : HybridROMCCA2Adversary F.toPrimeOrderGroupFamily) : Distinguisher :=
  fun n w => do
    let d ← setupProb n
    match splitSeedBits (seedPQLen n) (seedTradLen n) w with
    | none => pure false
    | some (s₁, s₂) =>
      sharedSeedGGameBody F elemToSS kemPQ ctx outLen isReal A n d (derivePQ n s₁)
        (randomScalar n d s₂)

/-- Uniform strict-PPT PQ `DeriveKeyPair` vs. `GenerateKeyPair` distinguisher for the G-type
shared-seed transfer ([ConnollyBarnesGrubbs2026], PR `#130` Section 6.4.1, Hop 2a). -/
noncomputable def sharedSeedGToPQDerive (F : DecodablePrimeOrderGroupFamily)
    (setupProb : ℕ → ProbComp F.Desc) (elemToSS : F.Desc × List Bool → Option (List Bool))
    (kemPQ : WordKEM) (ctx : ContextInput → List Bool) (outLen : ℕ → ℕ)
    (seedTradLen : ℕ → ℕ) (randomScalar : ℕ → F.Desc → List Bool → Option ℕ) (isReal : Bool)
    (A : HybridROMCCA2Adversary F.toPrimeOrderGroupFamily) : Distinguisher :=
  fun n w => do
    let d ← setupProb n
    let s₂ ← BitString.sampleList (seedTradLen n)
    sharedSeedGGameBody F elemToSS kemPQ ctx outLen isReal A n d
      ((Decoder.option (Decoder.pair Decoder.bits Decoder.bits)).decode w) (randomScalar n d s₂)

/-- Uniform strict-PPT `Group_T.RandomScalar` vs. `sampleExp` distinguisher for the G-type
shared-seed transfer ([ConnollyBarnesGrubbs2026], PR `#130` Section 6.4.1, Hop 2b). -/
noncomputable def sharedSeedGToRandomScalar (F : DecodablePrimeOrderGroupFamily)
    (elemToSS : F.Desc × List Bool → Option (List Bool))
    (kemPQ : WordKEM) (ctx : ContextInput → List Bool) (outLen : ℕ → ℕ) (isReal : Bool)
    (A : HybridROMCCA2Adversary F.toPrimeOrderGroupFamily)
    (p : ℕ × F.Desc × Option ℕ) : ProbComp Bool := do
  let (n, d, bNat?) := p
  let pq ← kemPQ.keyGen n
  sharedSeedGGameBody F elemToSS kemPQ ctx outLen isReal A n d (some pq) bNat?

/-- **Uniform strict-PPT certificate** for `sharedSeedGToPRG`. -/
theorem isPPT_sharedSeedGToPRG {F : DecodablePrimeOrderGroupFamily}
    {setupProb : ℕ → ProbComp F.Desc} (hsetup : IsPPTOn encUnary F.encDesc setupProb)
    {elemToSS : F.Desc × List Bool → Option (List Bool)}
    (helem : ComputableInPolyTime elemToSS (encProd F.encDesc encBits) (encSilentOption encBits))
    {kemPQ : WordKEM} (hEffPQ : kemPQ.Efficient)
    {ctx : ContextInput → List Bool} (hctx : ComputableInPolyTime ctx encContextInput encBits)
    {outLen : ℕ → ℕ} (houtLen : ComputableInPolyTime outLen encUnary encUnary)
    {seedPQLen seedTradLen : ℕ → ℕ}
    (hseedPQ : ComputableInPolyTime seedPQLen encUnary encUnary)
    (hseedTrad : ComputableInPolyTime seedTradLen encUnary encUnary)
    {derivePQ : ℕ → List Bool → Option (List Bool × List Bool)}
    (hderivePQ : ComputableInPolyTime (fun p : ℕ × List Bool => derivePQ p.1 p.2)
      (encProd encUnary encBits) encOptKeyPair)
    {randomScalar : ℕ → F.Desc → List Bool → Option ℕ}
    (hrand : ComputableInPolyTime (fun p : ℕ × F.Desc × List Bool => randomScalar p.1 p.2.1 p.2.2)
      (encRandomScalarInput F.toPrimeOrderGroupFamily) (encSilentOption encNat))
    (isReal : Bool) {A : HybridROMCCA2Adversary F.toPrimeOrderGroupFamily} (hA : A.IsPPT) :
    IsPPT encBool (sharedSeedGToPRG F setupProb elemToSS kemPQ ctx outLen seedPQLen seedTradLen
      derivePQ randomScalar isReal A) := by
  have _ := isPPTOn_sharedSeedGGameBody helem hEffPQ hctx houtLen isReal hA
  unfold sharedSeedGToPRG
  realize_ppt

/-- **Uniform strict-PPT certificate** for `sharedSeedGToPQDerive`. -/
theorem isPPT_sharedSeedGToPQDerive {F : DecodablePrimeOrderGroupFamily}
    {setupProb : ℕ → ProbComp F.Desc} (hsetup : IsPPTOn encUnary F.encDesc setupProb)
    {elemToSS : F.Desc × List Bool → Option (List Bool)}
    (helem : ComputableInPolyTime elemToSS (encProd F.encDesc encBits) (encSilentOption encBits))
    {kemPQ : WordKEM} (hEffPQ : kemPQ.Efficient)
    {ctx : ContextInput → List Bool} (hctx : ComputableInPolyTime ctx encContextInput encBits)
    {outLen : ℕ → ℕ} (houtLen : ComputableInPolyTime outLen encUnary encUnary)
    {seedTradLen : ℕ → ℕ} (hseedTrad : ComputableInPolyTime seedTradLen encUnary encUnary)
    {randomScalar : ℕ → F.Desc → List Bool → Option ℕ}
    (hrand : ComputableInPolyTime (fun p : ℕ × F.Desc × List Bool => randomScalar p.1 p.2.1 p.2.2)
      (encRandomScalarInput F.toPrimeOrderGroupFamily) (encSilentOption encNat))
    (isReal : Bool) {A : HybridROMCCA2Adversary F.toPrimeOrderGroupFamily} (hA : A.IsPPT) :
    IsPPT encBool (sharedSeedGToPQDerive F setupProb elemToSS kemPQ ctx outLen seedTradLen
      randomScalar isReal A) := by
  have _ := (Decoder.option (Decoder.pair Decoder.bits Decoder.bits)).computableInPolyTime
  have _ := isPPTOn_sharedSeedGGameBody helem hEffPQ hctx houtLen isReal hA
  unfold sharedSeedGToPQDerive
  realize_ppt

/-- **Uniform strict-PPT certificate** for `sharedSeedGToRandomScalar`. -/
theorem isPPTOn_sharedSeedGToRandomScalar {F : DecodablePrimeOrderGroupFamily}
    {elemToSS : F.Desc × List Bool → Option (List Bool)}
    (helem : ComputableInPolyTime elemToSS (encProd F.encDesc encBits) (encSilentOption encBits))
    {kemPQ : WordKEM} (hEffPQ : kemPQ.Efficient)
    {ctx : ContextInput → List Bool} (hctx : ComputableInPolyTime ctx encContextInput encBits)
    {outLen : ℕ → ℕ} (houtLen : ComputableInPolyTime outLen encUnary encUnary)
    (isReal : Bool) {A : HybridROMCCA2Adversary F.toPrimeOrderGroupFamily} (hA : A.IsPPT) :
    IsPPTOn (encRandomScalarDistInput F.toPrimeOrderGroupFamily) encBool
      (sharedSeedGToRandomScalar F elemToSS kemPQ ctx outLen isReal A) := by
  have _ := hEffPQ.keyGen_ppt
  have _ := isPPTOn_sharedSeedGGameBody helem hEffPQ hctx houtLen isReal hA
  unfold sharedSeedGToRandomScalar
  realize_ppt

private theorem advantage_sharedSeedG_single_side_le {F : DecodablePrimeOrderGroupFamily}
    {E : SharedSecretEncoding F} {setup : ℕ → PMF F.Desc} {setupProb : ℕ → ProbComp F.Desc}
    (hsetupEq : ∀ n, ProbComp.eval (setupProb n) = setup n)
    {elemToSS : F.Desc × List Bool → Option (List Bool)}
    (helem_eq : ∀ d (P : F.Carrier d), elemToSS (d, F.encode d P) = E.toSharedSecret d P)
    (kemPQ : WordKEM) (ctx : ContextInput → List Bool) (outLen : ℕ → ℕ)
    (prg : List Bool → List Bool) (seedPQLen seedTradLen : ℕ → ℕ)
    (derivePQ : ℕ → List Bool → Option (List Bool × List Bool))
    (randomScalar : ℕ → F.Desc → List Bool → Option ℕ) (isReal : Bool)
    (A : HybridROMCCA2Adversary F.toPrimeOrderGroupFamily) (n : ℕ) :
    Game.advantage
        (sharedSeedROMCCA2Game F E setup kemPQ ctx outLen prg seedPQLen seedTradLen derivePQ
          randomScalar isReal A n)
        (if isReal then hybridROMCCA2RealGame F E setup kemPQ ctx outLen A n
         else hybridROMCCA2IdealGame F E setup kemPQ ctx outLen A n) ≤
      Game.advantage
        (distinguishingGame (generatorEnsemble prg n)
          (sharedSeedGToPRG F setupProb elemToSS kemPQ ctx outLen seedPQLen seedTradLen
            derivePQ randomScalar isReal A n))
        (distinguishingGame (BitString.uniformList (seedPQLen n + seedTradLen n))
          (sharedSeedGToPRG F setupProb elemToSS kemPQ ctx outLen seedPQLen seedTradLen
            derivePQ randomScalar isReal A n)) +
      Game.advantage
        (distinguishingGame ((BitString.uniformList (seedPQLen n)).map fun s =>
          encOptKeyPair (derivePQ n s))
          (sharedSeedGToPQDerive F setupProb elemToSS kemPQ ctx outLen seedTradLen
            randomScalar isReal A n))
        (distinguishingGame ((ProbComp.eval (kemPQ.keyGen n)).map fun k => encOptKeyPair (some k))
          (sharedSeedGToPQDerive F setupProb elemToSS kemPQ ctx outLen seedTradLen
            randomScalar isReal A n)) +
      Game.advantage
        ((setup n).bind fun d => (BitString.uniformList (seedTradLen n)).bind fun s =>
          ProbComp.eval (sharedSeedGToRandomScalar F elemToSS kemPQ ctx outLen isReal A
            (n, d, randomScalar n d s)))
        ((setup n).bind fun d => (ProbComp.eval (F.sampleExp n d)).bind fun b =>
          ProbComp.eval (sharedSeedGToRandomScalar F elemToSS kemPQ ctx outLen isReal A
            (n, d, some b))) := by
  let body d pq? b? := ProbComp.eval
    (sharedSeedGGameBody F elemToSS kemPQ ctx outLen isReal A n d pq? b?)
  let dPRG := sharedSeedGToPRG F setupProb elemToSS kemPQ ctx outLen seedPQLen seedTradLen
    derivePQ randomScalar isReal A n
  let dPQ := sharedSeedGToPQDerive F setupProb elemToSS kemPQ ctx outLen seedTradLen
    randomScalar isReal A n
  let dSc := sharedSeedGToRandomScalar F elemToSS kemPQ ctx outLen isReal A
  have e0 : sharedSeedROMCCA2Game F E setup kemPQ ctx outLen prg seedPQLen seedTradLen derivePQ
        randomScalar isReal A n = distinguishingGame (generatorEnsemble prg n) dPRG := by
    simp only [sharedSeedROMCCA2Game, distinguishingGame_eq_bind, generatorEnsemble,
      dPRG, sharedSeedGToPRG, pmf_norm, hsetupEq, Function.comp_def]
    rw [PMF.bind_comm (setup n)]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun seed _ =>
      Probability.PMF.bind_congr_on_support _ _ _ fun d _ => ?_
    rcases splitSeedBits (seedPQLen n) (seedTradLen n) (prg seed) with _ | s
    · simp
    · rw [eval_sharedSeedGGameBody_eq helem_eq]
      cases h1 : derivePQ n s.1 <;> cases h2 : randomScalar n d s.2 <;> simp [h1, h2]
  have hPQDist {α} (μ : PMF α) (f : α → Option (List Bool × List Bool)) :
      distinguishingGame (μ.map fun x => encOptKeyPair (f x)) dPQ =
      (setup n).bind fun d => μ.bind fun x =>
        (BitString.uniformList (seedTradLen n)).bind fun s₂ =>
          body d (f x) (randomScalar n d s₂) := by
    simp only [distinguishingGame_eq_bind, dPQ, sharedSeedGToPQDerive, encOptKeyPair, body,
      pmf_norm, hsetupEq, BitString.eval_sampleList, Function.comp_def, Decoder.decode_enc]
    pmf_swap
  have e1 : distinguishingGame (BitString.uniformList (seedPQLen n + seedTradLen n)) dPRG =
      distinguishingGame ((BitString.uniformList (seedPQLen n)).map fun s =>
        encOptKeyPair (derivePQ n s)) dPQ := by
    rw [hPQDist _ (derivePQ n)]
    simp only [body, distinguishingGame_eq_bind, dPRG, sharedSeedGToPRG, pmf_norm, hsetupEq]
    rw [Probability.PMF.bind_congr_on_support _ _ (fun w => (setup n).bind fun d =>
          body d (derivePQ n (w.take (seedPQLen n))) (randomScalar n d (w.drop (seedPQLen n))))
        fun w hw => by simp [body, splitSeedBits, BitString.length_of_mem_support_uniformList hw],
      BitString.uniformList_bind_split (seedPQLen n) (seedTradLen n)
        (fun s₁ s₂ => (setup n).bind fun d => body d (derivePQ n s₁) (randomScalar n d s₂))]
    pmf_swap
  have e2 : distinguishingGame ((ProbComp.eval (kemPQ.keyGen n)).map fun k =>
        encOptKeyPair (some k)) dPQ =
      (setup n).bind fun d => (BitString.uniformList (seedTradLen n)).bind fun s =>
        ProbComp.eval (dSc (n, d, randomScalar n d s)) := by
    rw [hPQDist _ some]
    simp only [body, dSc, sharedSeedGToRandomScalar, ProbComp.eval_bind]
    exact Probability.PMF.bind_congr_on_support _ _ _ fun d _ => by pmf_swap
  have e3 : ((setup n).bind fun d => (ProbComp.eval (F.sampleExp n d)).bind fun b =>
        ProbComp.eval (dSc (n, d, some b))) =
      (if isReal then hybridROMCCA2RealGame F E setup kemPQ ctx outLen A n
       else hybridROMCCA2IdealGame F E setup kemPQ ctx outLen A n) := by
    cases isReal <;>
      simp only [Bool.false_eq_true, ↓reduceIte, hybridROMCCA2RealGame, hybridROMCCA2IdealGame,
        dSc, sharedSeedGToRandomScalar, ProbComp.eval_bind,
        eval_sharedSeedGGameBody_eq helem_eq] <;>
      exact Probability.PMF.bind_congr_on_support _ _ _ fun d _ =>
        (Probability.PMF.bind_congr_on_support _ _ _ fun _ _ => PMF.bind_comm _ _ _).trans
          (PMF.bind_comm _ _ _)
  rw [e0, ← e3]
  game_trans [distinguishingGame (BitString.uniformList (seedPQLen n + seedTradLen n)) dPRG,
    distinguishingGame ((ProbComp.eval (kemPQ.keyGen n)).map fun k => encOptKeyPair (some k)) dPQ]
    using [le_rfl, le_of_eq (congrArg (fun g => Game.advantage g _) e1),
      le_of_eq (congrArg (fun g => Game.advantage g _) e2)]

/-- **Shared-seed `SharedSeedROMINDCCA2` transfer (`UG` / `CG`)**
([ConnollyBarnesGrubbs2026], Section 5.2 and PR `#130` Section 6.4.1): if `prg` is a
`PseudorandomGenerator`, `derivePQ` is computationally indistinguishable from `kemPQ.keyGen`,
`randomScalar` is computationally indistinguishable from `F.sampleExp`, and the expanded-key
nominal-group combiner satisfies `HybridROMINDCCA2`, then the shared-seed combiner satisfies
`SharedSeedROMINDCCA2`. -/
theorem sharedSeedROMINDCCA2_of_expanded {F : DecodablePrimeOrderGroupFamily}
    {E : SharedSecretEncoding F} {setup : ℕ → PMF F.Desc} {setupProb : ℕ → ProbComp F.Desc}
    (hsetup : IsPPTOn encUnary F.encDesc setupProb)
    (hsetupEq : ∀ n, ProbComp.eval (setupProb n) = setup n)
    {elemToSS : F.Desc × List Bool → Option (List Bool)}
    (helem : ComputableInPolyTime elemToSS (encProd F.encDesc encBits) (encSilentOption encBits))
    (helem_eq : ∀ d (P : F.Carrier d), elemToSS (d, F.encode d P) = E.toSharedSecret d P)
    {kemPQ : WordKEM} (hEffPQ : kemPQ.Efficient)
    {ctx : ContextInput → List Bool} (hctx : ComputableInPolyTime ctx encContextInput encBits)
    {outLen : ℕ → ℕ} (houtLen : ComputableInPolyTime outLen encUnary encUnary)
    {prg : List Bool → List Bool} {seedPQLen seedTradLen : ℕ → ℕ}
    (hseedPQ : ComputableInPolyTime seedPQLen encUnary encUnary)
    (hseedTrad : ComputableInPolyTime seedTradLen encUnary encUnary)
    {derivePQ : ℕ → List Bool → Option (List Bool × List Bool)}
    (hderivePQ : ComputableInPolyTime (fun p : ℕ × List Bool => derivePQ p.1 p.2)
      (encProd encUnary encBits) encOptKeyPair)
    {randomScalar : ℕ → F.Desc → List Bool → Option ℕ}
    (hrand : ComputableInPolyTime (fun p : ℕ × F.Desc × List Bool => randomScalar p.1 p.2.1 p.2.2)
      (encRandomScalarInput F.toPrimeOrderGroupFamily) (encSilentOption encNat))
    (hPRG : PseudorandomGenerator prg (fun n => seedPQLen n + seedTradLen n))
    (hPQDerive : ComputationallyIndistinguishable
      (fun n => (BitString.uniformList (seedPQLen n)).map fun s => encOptKeyPair (derivePQ n s))
      (fun n => (ProbComp.eval (kemPQ.keyGen n)).map fun k => encOptKeyPair (some k)))
    (hRandScalar : Game.Indistinguishable
      (fun (D : ℕ × F.Desc × Option ℕ → ProbComp Bool) n =>
        (setup n).bind fun d => (BitString.uniformList (seedTradLen n)).bind fun s =>
          ProbComp.eval (D (n, d, randomScalar n d s)))
      (fun (D : ℕ × F.Desc × Option ℕ → ProbComp Bool) n =>
        (setup n).bind fun d => (ProbComp.eval (F.sampleExp n d)).bind fun b =>
          ProbComp.eval (D (n, d, some b)))
      (IsPPTOn (encRandomScalarDistInput F.toPrimeOrderGroupFamily) encBool))
    (hExpanded : HybridROMINDCCA2 F E setup kemPQ ctx outLen) :
    SharedSeedROMINDCCA2 F E setup kemPQ ctx outLen prg seedPQLen seedTradLen derivePQ
      randomScalar := by
  intro A hA
  have hPRG_r := hPRG.indistinguishable _ (isPPT_sharedSeedGToPRG hsetup helem hEffPQ hctx houtLen
    hseedPQ hseedTrad hderivePQ hrand true hA)
  have hPRG_i := hPRG.indistinguishable _ (isPPT_sharedSeedGToPRG hsetup helem hEffPQ hctx houtLen
    hseedPQ hseedTrad hderivePQ hrand false hA)
  have hPQ_r := hPQDerive _ (isPPT_sharedSeedGToPQDerive hsetup helem hEffPQ hctx houtLen
    hseedTrad hrand true hA)
  have hPQ_i := hPQDerive _ (isPPT_sharedSeedGToPQDerive hsetup helem hEffPQ hctx houtLen
    hseedTrad hrand false hA)
  have hSc_r := hRandScalar _ (isPPTOn_sharedSeedGToRandomScalar helem hEffPQ hctx houtLen true hA)
  have hSc_i := hRandScalar _ (isPPTOn_sharedSeedGToRandomScalar helem hEffPQ hctx houtLen false hA)
  have hExp := hExpanded A hA
  let dPQ₀ n := (BitString.uniformList (seedPQLen n)).map fun s => encOptKeyPair (derivePQ n s)
  let dPQ₁ n := (ProbComp.eval (kemPQ.keyGen n)).map fun k => encOptKeyPair (some k)
  let gSc₀ (flag : Bool) n := (setup n).bind fun d =>
    (BitString.uniformList (seedTradLen n)).bind fun s =>
      ProbComp.eval (sharedSeedGToRandomScalar F elemToSS kemPQ ctx outLen flag A
        (n, d, randomScalar n d s))
  let gSc₁ (flag : Bool) n := (setup n).bind fun d =>
    (ProbComp.eval (F.sampleExp n d)).bind fun b =>
      ProbComp.eval (sharedSeedGToRandomScalar F elemToSS kemPQ ctx outLen flag A (n, d, some b))
  have hle : ∀ n, Game.advantage
      (sharedSeedROMCCA2RealGame F E setup kemPQ ctx outLen prg seedPQLen seedTradLen derivePQ
        randomScalar A n)
      (sharedSeedROMCCA2IdealGame F E setup kemPQ ctx outLen prg seedPQLen seedTradLen derivePQ
        randomScalar A n) ≤
      (Game.advantage (distinguishingGame (generatorEnsemble prg n)
          (sharedSeedGToPRG F setupProb elemToSS kemPQ ctx outLen seedPQLen seedTradLen
            derivePQ randomScalar true A n))
        (distinguishingGame (BitString.uniformList (seedPQLen n + seedTradLen n))
          (sharedSeedGToPRG F setupProb elemToSS kemPQ ctx outLen seedPQLen seedTradLen
            derivePQ randomScalar true A n)) +
      Game.advantage (distinguishingGame (dPQ₀ n) (sharedSeedGToPQDerive F setupProb elemToSS kemPQ
          ctx outLen seedTradLen randomScalar true A n))
        (distinguishingGame (dPQ₁ n) (sharedSeedGToPQDerive F setupProb elemToSS kemPQ ctx outLen
          seedTradLen randomScalar true A n)) +
      Game.advantage (gSc₀ true n) (gSc₁ true n)) +
      Game.advantage (hybridROMCCA2RealGame F E setup kemPQ ctx outLen A n)
        (hybridROMCCA2IdealGame F E setup kemPQ ctx outLen A n) +
      (Game.advantage (distinguishingGame (generatorEnsemble prg n)
          (sharedSeedGToPRG F setupProb elemToSS kemPQ ctx outLen seedPQLen seedTradLen
            derivePQ randomScalar false A n))
        (distinguishingGame (BitString.uniformList (seedPQLen n + seedTradLen n))
          (sharedSeedGToPRG F setupProb elemToSS kemPQ ctx outLen seedPQLen seedTradLen
            derivePQ randomScalar false A n)) +
      Game.advantage (distinguishingGame (dPQ₀ n) (sharedSeedGToPQDerive F setupProb elemToSS kemPQ
          ctx outLen seedTradLen randomScalar false A n))
        (distinguishingGame (dPQ₁ n) (sharedSeedGToPQDerive F setupProb elemToSS kemPQ ctx outLen
          seedTradLen randomScalar false A n)) +
      Game.advantage (gSc₀ false n) (gSc₁ false n)) := fun n => by
    have hr := advantage_sharedSeedG_single_side_le hsetupEq helem_eq kemPQ ctx outLen prg
      seedPQLen seedTradLen derivePQ randomScalar true A n
    have hi := advantage_sharedSeedG_single_side_le hsetupEq helem_eq kemPQ ctx outLen prg
      seedPQLen seedTradLen derivePQ randomScalar false A n
    simp only [↓reduceIte, Bool.false_eq_true] at hr hi
    game_trans [hybridROMCCA2RealGame F E setup kemPQ ctx outLen A n,
      hybridROMCCA2IdealGame F E setup kemPQ ctx outLen A n]
      using [hr, le_rfl, (Game.advantage_comm _ _).trans_le hi]
  negligible using hle

/-- **Exact-derivation shared-seed `SharedSeedROMINDCCA2` transfer**: specialization of
`sharedSeedROMINDCCA2_of_expanded` when both `derivePQ` and `randomScalar` match the independent
component samplers exactly ([ConnollyBarnesGrubbs2026], PR `#130` Section 4.1). -/
theorem sharedSeedROMINDCCA2_of_expanded_exact {F : DecodablePrimeOrderGroupFamily}
    {E : SharedSecretEncoding F} {setup : ℕ → PMF F.Desc} {setupProb : ℕ → ProbComp F.Desc}
    (hsetup : IsPPTOn encUnary F.encDesc setupProb)
    (hsetupEq : ∀ n, ProbComp.eval (setupProb n) = setup n)
    {elemToSS : F.Desc × List Bool → Option (List Bool)}
    (helem : ComputableInPolyTime elemToSS (encProd F.encDesc encBits) (encSilentOption encBits))
    (helem_eq : ∀ d (P : F.Carrier d), elemToSS (d, F.encode d P) = E.toSharedSecret d P)
    {kemPQ : WordKEM} (hEffPQ : kemPQ.Efficient)
    {ctx : ContextInput → List Bool} (hctx : ComputableInPolyTime ctx encContextInput encBits)
    {outLen : ℕ → ℕ} (houtLen : ComputableInPolyTime outLen encUnary encUnary)
    {prg : List Bool → List Bool} {seedPQLen seedTradLen : ℕ → ℕ}
    (hseedPQ : ComputableInPolyTime seedPQLen encUnary encUnary)
    (hseedTrad : ComputableInPolyTime seedTradLen encUnary encUnary)
    {derivePQ : ℕ → List Bool → Option (List Bool × List Bool)}
    (hderivePQ : ComputableInPolyTime (fun p : ℕ × List Bool => derivePQ p.1 p.2)
      (encProd encUnary encBits) encOptKeyPair)
    {randomScalar : ℕ → F.Desc → List Bool → Option ℕ}
    (hrand : ComputableInPolyTime (fun p : ℕ × F.Desc × List Bool => randomScalar p.1 p.2.1 p.2.2)
      (encRandomScalarInput F.toPrimeOrderGroupFamily) (encSilentOption encNat))
    (hPRG : PseudorandomGenerator prg (fun n => seedPQLen n + seedTradLen n))
    (hPQExact : ∀ n, DeriveKeyPairDistEq ((kemPQ.toKEM n).toComponentKEM (derivePQ n))
      (BitString.sampleList (seedPQLen n)))
    (hScalarExact : ∀ n d, d ∈ (setup n).support →
      (BitString.uniformList (seedTradLen n)).map (randomScalar n d) =
        (ProbComp.eval (F.sampleExp n d)).map some)
    (hExpanded : HybridROMINDCCA2 F E setup kemPQ ctx outLen) :
    SharedSeedROMINDCCA2 F E setup kemPQ ctx outLen prg seedPQLen seedTradLen derivePQ
      randomScalar := by
  have hSc : Game.Indistinguishable
      (fun (D : ℕ × F.Desc × Option ℕ → ProbComp Bool) n =>
        (setup n).bind fun d => (BitString.uniformList (seedTradLen n)).bind fun s =>
          ProbComp.eval (D (n, d, randomScalar n d s)))
      (fun (D : ℕ × F.Desc × Option ℕ → ProbComp Bool) n =>
        (setup n).bind fun d => (ProbComp.eval (F.sampleExp n d)).bind fun b =>
          ProbComp.eval (D (n, d, some b)))
      (IsPPTOn (encRandomScalarDistInput F.toPrimeOrderGroupFamily) encBool) := by
    intro D _
    have h0 : (fun n => Game.advantage
        ((setup n).bind fun d => (BitString.uniformList (seedTradLen n)).bind fun s =>
          ProbComp.eval (D (n, d, randomScalar n d s)))
        ((setup n).bind fun d => (ProbComp.eval (F.sampleExp n d)).bind fun b =>
          ProbComp.eval (D (n, d, some b)))) = fun _ => 0 := by
      funext n
      have heq : ((setup n).bind fun d => (BitString.uniformList (seedTradLen n)).bind fun s =>
            ProbComp.eval (D (n, d, randomScalar n d s))) =
          ((setup n).bind fun d => (ProbComp.eval (F.sampleExp n d)).bind fun b =>
            ProbComp.eval (D (n, d, some b))) := by
        refine Probability.PMF.bind_congr_on_support _ _ _ fun d hd => ?_
        have h := congrArg (fun μ => μ.bind fun b? => ProbComp.eval (D (n, d, b?)))
          (hScalarExact n d hd)
        simpa only [PMF.bind_map, Function.comp_def] using h
      simp [heq]
    rw [h0]
    intro c; simp
  exact sharedSeedROMINDCCA2_of_expanded hsetup hsetupEq helem helem_eq hEffPQ hctx houtLen
    hseedPQ hseedTrad hderivePQ hrand hPRG
    (deriveKeyPair_indistinguishable_of_exact kemPQ seedPQLen derivePQ hPQExact) hSc hExpanded

/-! ### Section 4: Checked Negative Witness (Constant-PRG Attack) -/

/-- Uniform strict-PPT attack breaking `SharedSeedROMINDCCA2` when `prg` is constant (`false` bits)
and `randomScalar` returns `some 1`: recovers `ssPQ` via the fixed `skPQ`, recovers `ssT` via
`elemToSS (d, ctT)` (since `b = 1`), queries the `.kdf` random oracle on `q*`, and compares with
`challenge.key`. -/
private def constPRGSharedSeedGAttack (F : PrimeOrderGroupFamily)
    (elemToSS : F.Desc × List Bool → Option (List Bool))
    (kemPQ : WordKEM) (ctx : ContextInput → List Bool)
    (seedPQLen : ℕ → ℕ) (derivePQ : ℕ → List Bool → Option (List Bool × List Bool)) :
    HybridROMCCA2Adversary F where
  phase1 _ := pure []
  phase2 input :=
    let s₁ := List.replicate (seedPQLen input.secParam) false
    match derivePQ input.secParam s₁ with
    | none => pure false
    | some (_, skPQ) =>
      match kemPQ.decaps input.secParam skPQ input.challenge.ctPQ,
          elemToSS (input.challenge.groupParameters, input.challenge.ctTrad) with
      | some ssPQ, some ssT => do
        let q := encKDFInput ⟨ssPQ, ssT,
          ctx ⟨input.secParam, input.challenge.ctPQ, input.challenge.ctTrad,
            input.challenge.pkPQ, input.challenge.pkTrad⟩⟩
        let k ← List.take input.challenge.key.length <$> ProbOracleComp.query (HybridROMOp.kdf, q)
        return (input.challenge.key == k)
      | _, _ => pure false

private theorem isPPT_constPRGSharedSeedGAttack {F : DecodablePrimeOrderGroupFamily}
    {elemToSS : F.Desc × List Bool → Option (List Bool)}
    (helem : ComputableInPolyTime elemToSS (encProd F.encDesc encBits) (encSilentOption encBits))
    {kemPQ : WordKEM} (hEffPQ : kemPQ.Efficient)
    {ctx : ContextInput → List Bool} (hctx : ComputableInPolyTime ctx encContextInput encBits)
    {seedPQLen : ℕ → ℕ} (hseedPQ : ComputableInPolyTime seedPQLen encUnary encUnary)
    {derivePQ : ℕ → List Bool → Option (List Bool × List Bool)}
    (hderivePQ : ComputableInPolyTime (fun p : ℕ × List Bool => derivePQ p.1 p.2)
      (encProd encUnary encBits) encOptKeyPair) :
    (constPRGSharedSeedGAttack F.toPrimeOrderGroupFamily elemToSS kemPQ ctx seedPQLen
      derivePQ).IsPPT where
  phase1 := (ComputableInPolyTime.const ([] : List Bool)).isOraclePPTOn
  phase2 := by
    have _ := hEffPQ.decaps_poly
    have _ : ComputableInPolyTime (fun n : ℕ => List.replicate (seedPQLen n) false)
        encUnary encBits := by realize_ppt
    unfold constPRGSharedSeedGAttack
    dsimp only
    realize_oracle_ppt

/-- **Checked negative witness for `SharedSeedROMINDCCA2`**: replacing the PRG by a constant
all-zero bit string breaks `SharedSeedROMINDCCA2` with advantage `1 - (2 ^ outLen n)⁻¹ ≥ 1 / 2`
(for `outLen n ≥ 1`), showing the `PseudorandomGenerator` hypothesis cannot be dropped. -/
theorem not_sharedSeedROMINDCCA2_constPRG {F : DecodablePrimeOrderGroupFamily}
    {E : SharedSecretEncoding F} {setup : ℕ → PMF F.Desc}
    {elemToSS : F.Desc × List Bool → Option (List Bool)}
    (helem : ComputableInPolyTime elemToSS (encProd F.encDesc encBits) (encSilentOption encBits))
    (helem_eq : ∀ d (P : F.Carrier d), elemToSS (d, F.encode d P) = E.toSharedSecret d P)
    (hTotal : ∀ d (P : F.Carrier d), (E.toSharedSecret d P).isSome)
    {kemPQ : WordKEM} (hEffPQ : kemPQ.Efficient)
    {ctx : ContextInput → List Bool} (hctx : ComputableInPolyTime ctx encContextInput encBits)
    {outLen : ℕ → ℕ} (houtLen : ∀ n, 1 ≤ outLen n)
    {seedPQLen seedTradLen : ℕ → ℕ} (hseedPQ : ComputableInPolyTime seedPQLen encUnary encUnary)
    {derivePQ : ℕ → List Bool → Option (List Bool × List Bool)}
    (hderivePQ : ComputableInPolyTime (fun p : ℕ × List Bool => derivePQ p.1 p.2)
      (encProd encUnary encBits) encOptKeyPair)
    {randomScalar : ℕ → F.Desc → List Bool → Option ℕ}
    (hDeriveOK : ∀ n, ∃ pq,
      derivePQ n (List.replicate (seedPQLen n) false) = some pq ∧
      ∀ e ∈ (ProbComp.eval (kemPQ.encaps n pq.1)).support, kemPQ.decaps n pq.2 e.2 = some e.1)
    (hScalarOne : ∀ n d, d ∈ (setup n).support →
      randomScalar n d (List.replicate (seedTradLen n) false) = some 1) :
    ¬ SharedSeedROMINDCCA2 F E setup kemPQ ctx outLen
        (fun s => List.replicate (seedPQLen s.length + seedTradLen s.length) false)
        seedPQLen seedTradLen derivePQ randomScalar := by
  intro hSec
  let prg0 (s : List Bool) := List.replicate (seedPQLen s.length + seedTradLen s.length) false
  let A := constPRGSharedSeedGAttack F.toPrimeOrderGroupFamily elemToSS kemPQ ctx seedPQLen derivePQ
  have hNeg := hSec A (isPPT_constPRGSharedSeedGAttack helem hEffPQ hctx hseedPQ hderivePQ)
  have hAdv : ∀ n, (1 / 2 : ℝ≥0) ≤ Game.advantage
      (sharedSeedROMCCA2RealGame F E setup kemPQ ctx outLen prg0 seedPQLen seedTradLen derivePQ
        randomScalar A n)
      (sharedSeedROMCCA2IdealGame F E setup kemPQ ctx outLen prg0 seedPQLen seedTradLen derivePQ
        randomScalar A n) := fun n => by
    obtain ⟨pq, hpq, hcpq⟩ := hDeriveOK n
    have hGame (isReal : Bool) : sharedSeedROMCCA2Game F E setup kemPQ ctx outLen prg0
        seedPQLen seedTradLen derivePQ randomScalar isReal A n =
        if isReal then PMF.pure true
        else (BitString.uniformList (outLen n)).bind fun kStar =>
          (BitString.uniformList (outLen n)).bind fun k => PMF.pure (kStar == k) := by
      simp only [sharedSeedROMCCA2Game]
      refine (Probability.PMF.bind_congr_on_support _ _ _ fun d hd =>
        (Probability.PMF.bind_congr_on_support _ _ _ fun seed hseed => ?_).trans
          (PMF.bind_const _ _)).trans (PMF.bind_const _ _)
      simp only [prg0, splitSeedBits, BitString.length_of_mem_support_uniformList hseed,
        List.length_replicate, beq_self_eq_true, ↓reduceIte, List.take_replicate,
        List.drop_replicate, Nat.min_eq_left (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
        hpq, hScalarOne n d hd, Option.bind_some, Option.map_some, hybridROMCCA2WithKey, A,
        constPRGSharedSeedGAttack, ProbOracleComp.runWith_pure, PMF.pure_bind, Nat.cast_one,
        mul_one]
      refine (Probability.PMF.bind_congr_on_support _ _ _ fun aNat _ =>
        (Probability.PMF.bind_congr_on_support _ _ _ fun ePQ hePQ => ?_).trans
          (PMF.bind_const _ _)).trans (PMF.bind_const _ _)
      obtain ⟨_, hss⟩ := Option.isSome_iff_exists.mp
        (hTotal d ((aNat : ZMod (F.order d)) • F.generator d))
      cases isReal
      all_goals simp only [hss, hcpq ePQ hePQ, helem_eq, Bool.false_eq_true, ↓reduceIte,
        ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
        ProbOracleComp.runWith_pure, hybridROMOracleHandler, routeHybridROMQuery,
        RandomOracle.answer_of_none _ (fun _ => none) _ rfl, PMF.map_bind, PMF.bind_map,
        Function.comp_def, PMF.pure_map, Prod.map_apply]
      · refine Probability.PMF.bind_congr_on_support _ _ _ fun kStar hkStar =>
          Probability.PMF.bind_congr_on_support _ _ _ fun k hk => by
            simp only [BitString.length_of_mem_support_uniformList hkStar,
              ← BitString.length_of_mem_support_uniformList hk, List.take_length]
      · simp only [RandomOracle.answer_of_some _ _ _ _ (Function.update_self _ _ _),
          PMF.pure_bind, Prod.map_apply, List.take_length, beq_self_eq_true, PMF.bind_const]
    have hIdeal : Game.succProbability (sharedSeedROMCCA2IdealGame F E setup kemPQ ctx outLen prg0
        seedPQLen seedTradLen derivePQ randomScalar A n) ≤ 1 / 2 := by
      simp only [sharedSeedROMCCA2IdealGame, hGame false, Bool.false_eq_true, ↓reduceIte,
        Game.succProbability, ← ENNReal.coe_le_coe, ENNReal.coe_toNNReal (PMF.apply_ne_top _ _)]
      refine Probability.PMF.bind_apply_le_on_support _ fun kStar _ => ?_
      simpa only [Game.coe_succProbability_ennreal] using
        ENNReal.coe_le_coe.mpr (Game.uniformList_beq_true_le_half (houtLen n) kStar)
    have hReal : sharedSeedROMCCA2RealGame F E setup kemPQ ctx outLen prg0 seedPQLen seedTradLen
        derivePQ randomScalar A n = PMF.pure true := by
      simpa only [sharedSeedROMCCA2RealGame, ↓reduceIte] using hGame true
    rw [hReal, Game.advantage_pure_true_left, Game.failProbability_eq]
    exact le_tsub_of_add_le_left
      ((add_le_add_left hIdeal (1 / 2)).trans (by norm_num : (1 / 2 : ℝ≥0) + 1 / 2 ≤ 1))
  exact not_negligible_const (by norm_num : (1 / 2 : ℝ≥0) ≠ 0)
    (negligible_of_eventually_le hNeg (Filter.Eventually.of_forall hAdv))

end Cslib.Crypto.Protocols.KEM.HybridCombiner
