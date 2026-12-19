/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Interactive.RbrKnowledge.Basic
public import CslibFrontier.Crypto.Protocols.PolynomialCommitment.Basic
public import CslibFrontier.Crypto.Protocols.TwistShout.Shout
public import CslibFrontier.Crypto.Protocols.TwistShout.Twist
public import Mathlib.Basic.Real.Basic

import CslibFrontier.Computability.Interactive.RbrKnowledge
import CslibFrontier.Tactic.ENNRealToReal
import Mathlib.Tactic.Ring

/-!
# End-to-End Twist PIOP, Straight-Line RBR Knowledge Soundness, and PCS Compilation

This module completes the formalization of Setty, Thaler, and Zhu ([SettyThalerZhu2025], IACR
ePrint 2025/105) by composing `CslibFrontier.Crypto.Protocols.TwistShout.OneHot`,
`CslibFrontier.Crypto.Protocols.TwistShout.Shout`, and
`CslibFrontier.Crypto.Protocols.TwistShout.Twist` with
`Cslib.Interactive.Verifier.RbrKnowledgeSound` and `Cslib.Crypto.Protocols.PolyCommitScheme`:

1. **Twist multilinear oracle interface (`TwistQuery`, `twistMleOracleInterface`) and end-to-end
   Twist PIOP (`twistPIOP`, `twistVerifier`, `twistExtractor`)**:
   * Round 0 commits `tbl : TwistOracleTable F d c t` (read-address chunks `ra`, write-address
     chunks `wa`, and cycle increments `inc`) behind `twistMleOracleInterface F d c t`.
   * The body composes the shared `(d + d)`-chunk `oneHotCheckCore` (for `(ra, wa)`) with the
     4-stage `twistRWValCore` (Read-Write checking + `Val`-evaluation sumcheck).
   * `twistOracleCheck` makes `7 * d + 2` multilinear evaluation queries to verify all one-hot,
     read-write split, and `Val`-evaluation targets.
   * Proves perfect completeness (`twistPIOP_complete`), straight-line round-by-round knowledge
     soundness (`twistPIOP_rbrKnowledgeSound`, `twistPIOP_knowledgeSound`,
     `twistPIOP_knowledgeSound_le`), and language soundness (`twistPIOP_rbrSound`,
     `twistPIOP_sound_le`) with total error
     `((d + 2) * (d * c) + 5 * c + (2 * d + 10) * t + 3 : ℝ) / Fintype.card F` whenever
     `ringChar F = 0 ∨ 2 ^ c ≤ ringChar F`.
2. **Committed-witness `PolyCommitScheme` compilation (`shoutCommittedIOP`, `twistCommittedIOP`)**:
   * Replaces the final multilinear oracle queries of `shoutBody` and `twistBody` with a single
     round of `PolyCommitScheme` evaluation openings against pre-fixed honest commitments under
     `EvalComplete`, `OpenValueCorrect`, and `EvaluationBinding` (matching the pattern of
     `CslibFrontier.Crypto.Protocols.SpartanSumcheck`).
   * Proves witness independence (`shoutCommittedIOP_verifier_eq`, `twistCommittedIOP_verifier_eq`),
     perfect completeness (`shoutCommittedIOP_complete`, `twistCommittedIOP_complete`),
     round-by-round soundness (`shoutCommittedIOP_rbrSound`, `twistCommittedIOP_rbrSound`), and
     real-valued soundness bounds (`shoutCommittedIOP_sound_le`, `twistCommittedIOP_sound_le`)
     with zero additional soundness error from the PCS opening round.

## References

* S. Setty, J. Thaler, and M. Zhu, *Twist and Shout: Faster memory checking arguments via one-hot
  addressing and increments* ([SettyThalerZhu2025], IACR ePrint 2025/105).
-/

public section

namespace Cslib.Crypto.Protocols.TwistShout

open MvPolynomial Cslib Cslib.BitString Cslib.Interactive Cslib.Interactive.Spec
open Cslib.Crypto.Protocols Cslib.Probability
open scoped BigOperators ENNReal

/-! ### Section 1: Twist Multilinear Oracle Interface and End-to-End Twist PIOP -/

section TwistPIOP

/-- Query to the Round-0 Twist multilinear polynomial oracle: either evaluates one of the `d + d`
address chunk polynomials (`ra` on `Fin.castAdd d i`, `wa` on `Fin.natAdd d i`) at `F^(c + t)`,
or evaluates the cycle increment polynomial `inc̃` at `F^t`. -/
inductive TwistQuery (F : Type) (d c t : ℕ) where
  /-- Evaluate address chunk `i ∈ Fin (d + d)` at `point ∈ F^(c + t)`. -/
  | addrChunk (i : Fin (d + d)) (point : Fin (c + t) → F)
  /-- Evaluate the cycle increment polynomial `inc̃` at `point ∈ F^t`. -/
  | incCycle (point : Fin t → F)

/-- Multilinear evaluation oracle interface for `TwistOracleTable F d c t`. -/
@[expose] noncomputable def twistMleOracleInterface (F : Type) [CommRing F] (d c t : ℕ) :
    OracleInterface (TwistOracleTable F d c t) where
  Query := TwistQuery F d c t
  Response _ := F
  answer tbl q := match q with
    | .addrChunk i pt => eval pt (multilinearExtension (flatPairTable (tbl.addrChunks i)))
    | .incCycle pt => eval pt (multilinearExtension tbl.inc)

/-- Every query to `twistMleOracleInterface F d c t` returns a field element in `F`. -/
theorem twistRespEq (F : Type) [CommRing F] (d c t : ℕ)
    (q : (twistMleOracleInterface F d c t).Query) :
    (twistMleOracleInterface F d c t).Response q = F :=
  rfl

/-- Construct an address-chunk query with explicit `twistMleOracleInterface` query type. -/
@[expose] def mkTwistAddrQuery {F : Type} [CommRing F] {d c t : ℕ}
    (i : Fin (d + d)) (pt : Fin (c + t) → F) : (twistMleOracleInterface F d c t).Query :=
  TwistQuery.addrChunk i pt

/-- Construct an increment-cycle query with explicit `twistMleOracleInterface` query type. -/
@[expose] def mkTwistIncQuery {F : Type} [CommRing F] {d c t : ℕ}
    (pt : Fin t → F) : (twistMleOracleInterface F d c t).Query :=
  TwistQuery.incCycle pt

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {d c t : ℕ}

/-- Round specification of the Twist body (after Round-0 multilinear oracles): `(d + d)`-chunk
one-hot check followed by 4-stage Read-Write checking and `Val`-evaluation. -/
abbrev twistBodySpec (F : Type) [Semiring F] (d c t : ℕ) : Spec :=
  [] ++ (oneHotCheckSpec F (d + d) c t ++ twistRWValSpec F d c t)

/-- Complete round specification of `twistPIOP`: Round 0 sends `TwistOracleTable F d c t` behind
`twistMleOracleInterface F d c t`, followed by `twistBodySpec`. -/
noncomputable abbrev twistSpec (F : Type) [CommRing F] (d c t : ℕ) : Spec :=
  .prover (TwistOracleTable F d c t) (twistMleOracleInterface F d c t) :: twistBodySpec F d c t

/-- Output statement of the Twist body: one-hot evaluation targets paired with Read-Write and
`Val`-evaluation targets. -/
abbrev TwistBodyEnd (F : Type) (d c t : ℕ) : Type :=
  OneHotCheckEnd F (d + d) c t × TwistRWValEnd F d c t

/-- Combined algebraic invariant checked by the Twist body on `(tbl, inst)`. -/
@[expose] def TwistBodyRel (tbl : TwistOracleTable F d c t) (inst : TwistInstance F d c t) : Prop :=
  AllChunksOneHot tbl.addrChunks ∧ TwistReadConsistent inst tbl ∧ TwistWriteConsistent inst tbl

/-- Combined final evaluation target verified against the Round-0 Twist multilinear oracle. -/
@[expose] noncomputable def twistBodyTarget (tbl : TwistOracleTable F d c t)
    (out : TwistBodyEnd F d c t) : Prop :=
  oneHotCheckTarget tbl.addrChunks out.1 ∧ twistRWValTarget tbl out.2

/-- Zero-round adapter lifting `inst : TwistInstance F d c t` to `(((), ()), inst)` for
`seqProd`. -/
@[expose] def twistPairUnitStep (F : Type) (d c t : ℕ) :
    Reduction OracleSpec.empty OracleSpec.empty []
      (TwistInstance F d c t) Unit ((Unit × Unit) × TwistInstance F d c t)
      ((Unit × Unit) × Unit) where
  prover inst _ := pure ((((), ()), inst), (((), ()), ()))
  verifier :=
    { samplers := ()
      decide := fun inst _ => pure (some (((), ()), inst)) }

omit [Field F] [Fintype F] [DecidableEq F] in
private theorem twistPairUnitStep_complete (P : Prop) (Q : TwistInstance F d c t → Prop) :
    (twistPairUnitStep F d c t).Complete World.plain
      (fun inst _ => P ∧ Q inst)
      (relProd (fun (_ : Unit × Unit) (_ : Unit × Unit) => P)
        (fun (inst : TwistInstance F d c t) (_ : Unit) => Q inst)) 0 := by
  intro inst _ ⟨hP, hQ⟩
  rw [Reduction.run, World.plain_eval_execute, PMF.toOuterMeasure_map_apply]
  simp only [twistPairUnitStep, runStrategy, plainLaw_bind, plainLaw_pure, PMF.pure_bind]
  exact le_of_eq <| (PMF.toOuterMeasure_pure_apply _ _).trans <|
    ite_eq_right fun h => h ⟨rfl, ⟨hP, hQ⟩⟩

omit [Field F] [Fintype F] [DecidableEq F] in
private theorem twistPairUnitStep_rbrSound (P : Prop) (Q : TwistInstance F d c t → Prop) :
    (twistPairUnitStep F d c t).verifier.RbrSound
      {inst | P ∧ Q inst}
      ({_u : Unit × Unit | P} ×ˢ {inst | Q inst}) () := by
  refine ⟨fun inst _ => P ∧ Q inst, fun _ hx h => hx h, fun inst hS ⟨y, hy, hout⟩ => ?_⟩
  obtain rfl := Option.some.inj hout
  exact hS hy

/-- Witness-independent verifier for the Twist body. -/
@[expose] noncomputable def twistBodyVerifier (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (d c t : ℕ) :
    Verifier OracleSpec.empty (twistBodySpec F d c t)
      (TwistInstance F d c t) (TwistBodyEnd F d c t) :=
  (twistPairUnitStep F d c t).verifier.append
    ((oneHotCheckCoreVerifier F (d + d) c t).seqProd (twistRWValCoreVerifier F d c t))

/-- Twist body reduction parameterized by `tbl : TwistOracleTable F d c t`. -/
@[expose] noncomputable def twistBody (tbl : TwistOracleTable F d c t) :
    Reduction OracleSpec.empty OracleSpec.empty (twistBodySpec F d c t)
      (TwistInstance F d c t) Unit (TwistBodyEnd F d c t) ((Unit × Unit) × Unit) :=
  (twistPairUnitStep F d c t).append
    ((oneHotCheckCore tbl.addrChunks).seqProd (twistRWValCore tbl))

/-- The verifier of `twistBody tbl` is identically `twistBodyVerifier F d c t`. -/
theorem twistBody_verifier_eq (tbl : TwistOracleTable F d c t) :
    (twistBody tbl).verifier = twistBodyVerifier F d c t := by
  simp only [twistBody, twistBodyVerifier, Reduction.append, Reduction.seqProd, Verifier.seqProd,
    Reduction.liftFirst, Reduction.liftSecond,
    oneHotCheckCore_verifier_eq, twistRWValCore_verifier_eq]

/-- Final oracle check of `TwistBodyEnd`: makes `7 * d + 2` multilinear evaluation queries to
`twistMleOracleInterface F d c t` and verifies all one-hot, Read-Write split, and `Val`-evaluation
targets. -/
@[expose] noncomputable def twistOracleCheck (out : TwistBodyEnd F d c t) :
    OracleComp (OracleSpec.empty ⊕ₒ msgSpec (twistSpec F d c t)) Bool := do
  let ⟨⟨⟨boolParam, boolClaim⟩, ⟨hamParam, hamClaim⟩⟩, ⟨valParam, valClaim⟩⟩ := out
  let I := twistMleOracleInterface F d c t
  let evalBool ← queryOracleFin (bodySpec := twistBodySpec F d c t) (Resp := F) I
    (twistRespEq F d c t) (d + d) fun i => mkTwistAddrQuery i boolClaim.challenges
  let evalHam ← queryOracleFin (bodySpec := twistBodySpec F d c t) (Resp := F) I
    (twistRespEq F d c t) (d + d) fun i =>
      mkTwistAddrQuery i (Fin.append hamClaim.challenges hamParam.cyclePoint)
  let evalIncSplit ← queryOracleFin (bodySpec := twistBodySpec F d c t) (Resp := F) I
    (twistRespEq F d c t) 1 fun _ => mkTwistIncQuery valParam.cyclePoint
  let evalRaSplit ← queryOracleFin (bodySpec := twistBodySpec F d c t) (Resp := F) I
    (twistRespEq F d c t) d fun i =>
      mkTwistAddrQuery (Fin.castAdd d i)
        (Fin.append (unflatAddr valParam.addrPoint i) valParam.cyclePoint)
  let evalWaSplit ← queryOracleFin (bodySpec := twistBodySpec F d c t) (Resp := F) I
    (twistRespEq F d c t) d fun i =>
      mkTwistAddrQuery (Fin.natAdd d i)
        (Fin.append (unflatAddr valParam.addrPoint i) valParam.cyclePoint)
  let evalIncVal ← queryOracleFin (bodySpec := twistBodySpec F d c t) (Resp := F) I
    (twistRespEq F d c t) 1 fun _ => mkTwistIncQuery valClaim.challenges
  let evalWaVal ← queryOracleFin (bodySpec := twistBodySpec F d c t) (Resp := F) I
    (twistRespEq F d c t) d fun i =>
      mkTwistAddrQuery (Fin.natAdd d i)
        (Fin.append (unflatAddr valParam.addrPoint i) valClaim.challenges)
  let okBool : Bool :=
    decide (eval boolClaim.challenges (eqPoly boolParam.point) *
      ∑ i : Fin (d + d), boolParam.weights i * (evalBool i * (evalBool i - 1)) = boolClaim.value)
  let okHam : Bool :=
    decide (∑ i : Fin (d + d), hamParam.weights i * evalHam i = hamClaim.value)
  let okInc : Bool := decide (evalIncSplit 0 = valParam.vInc)
  let okRa : Bool := decide (∀ i : Fin d, evalRaSplit i = valParam.vRa i)
  let okWa : Bool := decide (∀ i : Fin d, evalWaSplit i = valParam.vWa i)
  let okVal : Bool :=
    decide (eval valClaim.challenges (ltPoly valParam.cyclePoint) * evalIncVal 0 *
      ∏ i : Fin d, evalWaVal i = valClaim.value)
  return okBool && okHam && okInc && okRa && okWa && okVal

omit [Fintype F] [DecidableEq F] in
private lemma cast_twistAddrAnswer (tbl : TwistOracleTable F d c t) (i : Fin (d + d))
    (pt : Fin (c + t) → F) :
    cast (twistRespEq F d c t (mkTwistAddrQuery i pt))
      ((twistMleOracleInterface F d c t).answer tbl (mkTwistAddrQuery i pt)) =
    eval pt (multilinearExtension (flatPairTable (tbl.addrChunks i))) :=
  rfl

omit [Fintype F] [DecidableEq F] in
private lemma cast_twistIncAnswer (tbl : TwistOracleTable F d c t) (pt : Fin t → F) :
    cast (twistRespEq F d c t (mkTwistIncQuery pt))
      ((twistMleOracleInterface F d c t).answer tbl (mkTwistIncQuery pt)) =
    eval pt (multilinearExtension tbl.inc) :=
  rfl

omit [Fintype F] in
private lemma interpret_twistOracleCheck_iff (tbl : TwistOracleTable F d c t)
    (τ : Transcript (twistBodySpec F d c t)) (out : TwistBodyEnd F d c t) :
    (OracleComp.interpret (m := Id)
        (answerProverOracle (twistMleOracleInterface F d c t) tbl τ)
        (twistOracleCheck out)).run = true ↔
      twistBodyTarget tbl out := by
  rcases out with ⟨⟨⟨boolParam, boolClaim⟩, ⟨hamParam, hamClaim⟩⟩, ⟨valParam, valClaim⟩⟩
  unfold twistOracleCheck
  dsimp only
  rw [OracleComp.interpret_bind (m := Id),
    interpret_queryOracleFin (twistMleOracleInterface F d c t) (Resp := F)
      (twistRespEq F d c t) tbl τ (d + d)]
  rw [Id.run_bind, OracleComp.interpret_bind (m := Id),
    interpret_queryOracleFin (twistMleOracleInterface F d c t) (Resp := F)
      (twistRespEq F d c t) tbl τ (d + d)]
  rw [Id.run_bind, OracleComp.interpret_bind (m := Id),
    interpret_queryOracleFin (twistMleOracleInterface F d c t) (Resp := F)
      (twistRespEq F d c t) tbl τ 1]
  rw [Id.run_bind, OracleComp.interpret_bind (m := Id),
    interpret_queryOracleFin (twistMleOracleInterface F d c t) (Resp := F)
      (twistRespEq F d c t) tbl τ d]
  rw [Id.run_bind, OracleComp.interpret_bind (m := Id),
    interpret_queryOracleFin (twistMleOracleInterface F d c t) (Resp := F)
      (twistRespEq F d c t) tbl τ d]
  rw [Id.run_bind, OracleComp.interpret_bind (m := Id),
    interpret_queryOracleFin (twistMleOracleInterface F d c t) (Resp := F)
      (twistRespEq F d c t) tbl τ 1]
  rw [Id.run_bind, OracleComp.interpret_bind (m := Id),
    interpret_queryOracleFin (twistMleOracleInterface F d c t) (Resp := F)
      (twistRespEq F d c t) tbl τ d]
  rw [Id.run_bind, OracleComp.interpret_pure (m := Id), Id.run_pure]
  simp only [Id.run, cast_twistAddrAnswer, cast_twistIncAnswer, TwistOracleTable.addrChunks,
    Fin.append_left, Fin.append_right, Bool.and_eq_true, twistBodyTarget, oneHotCheckTarget,
    boolCheckTarget, hammingCheckTarget, twistRWValTarget, and_assoc]
  exact and_congr decide_eq_true_iff (and_congr decide_eq_true_iff (and_congr decide_eq_true_iff
    (and_congr decide_eq_true_iff (and_congr decide_eq_true_iff decide_eq_true_iff))))

/-- **The `d`-dimensional Twist read/write memory-checking PIOP verifier**. -/
@[expose] noncomputable def twistVerifier (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (d c t : ℕ) :
    Verifier OracleSpec.empty (twistSpec F d c t) (TwistInstance F d c t) Unit :=
  withProverOracleVerifier (twistMleOracleInterface F d c t)
    (twistBodyVerifier F d c t) twistOracleCheck

/-- **The `d`-dimensional Twist read/write memory-checking PIOP**. -/
@[expose] noncomputable def twistPIOP (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (d c t : ℕ) :
    Reduction OracleSpec.empty OracleSpec.empty (twistSpec F d c t)
      (TwistInstance F d c t) (TwistWitness d c t) Unit Unit :=
  withProverOracle (twistMleOracleInterface F d c t)
    honestTwistTable twistBody (twistBodyVerifier F d c t) twistOracleCheck

/-- Straight-line witness extractor for `twistPIOP`: extracts both `readAddr` and `writeAddr`
sequences directly from the Round-0 Twist oracle table. -/
@[expose] noncomputable def twistExtractor (F : Type) [CommRing F] (d c t : ℕ) :
    TwistInstance F d c t → Transcript (twistSpec F d c t) → Unit → TwistWitness d c t :=
  fun _ τ _ => extractTwistWitness τ.1

/-- Per-challenge round-by-round soundness error profile of `twistPIOP`. -/
@[expose] noncomputable def twistRbrError (F : Type) [Field F] [Fintype F] (d c t : ℕ) :
    PerChallenge (fun _ => ℝ≥0∞) (twistSpec F d c t) :=
  PerChallenge.append [] (oneHotCheckSpec F (d + d) c t ++ twistRWValSpec F d c t) ()
    (PerChallenge.append _ _
      (oneHotCheckCoreRbrError F (d + d) c t) (twistRWValCoreRbrError F d c t))

omit [DecidableEq F] in
/-- Total per-challenge soundness error of `twistPIOP`:
`((d + 2) * (d * c) + 5 * c + (2 * d + 10) * t + 3) / |F|`. -/
theorem sum_twistRbrError :
    PerChallenge.sum (twistSpec F d c t) (twistRbrError F d c t) =
      (((d + 2) * (d * c) + 5 * c + (2 * d + 10) * t + 3 : ℕ) : ℝ≥0∞) / Fintype.card F := by
  change PerChallenge.sum (twistBodySpec F d c t) (twistRbrError F d c t) = _
  simp only [twistRbrError, PerChallenge.sum_append, PerChallenge.sum, zero_add,
    sum_oneHotCheckCoreRbrError, sum_twistRWValCoreRbrError]
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, div_eq_mul_inv]
  ring

private theorem twistBody_complete (tbl : TwistOracleTable F d c t) :
    (twistBody tbl).Complete World.plain
      (fun inst _ => TwistBodyRel tbl inst)
      (fun out _ => twistBodyTarget tbl out) 0 := by
  have h1 := twistPairUnitStep_complete (F := F) (d := d) (c := c) (t := t)
    (AllChunksOneHot tbl.addrChunks)
    (fun inst => TwistReadConsistent inst tbl ∧ TwistWriteConsistent inst tbl)
  have h2 := (oneHotCheckCore_complete tbl.addrChunks).seqProd (twistRWValCore_complete tbl)
  have h12 := h1.append h2
  simp only [add_zero] at h12
  exact h12

private theorem twistBody_rbrSound (hchar : ringChar F = 0 ∨ 2 ^ c ≤ ringChar F)
    (tbl : TwistOracleTable F d c t) :
    (twistBodyVerifier F d c t).RbrSound
      {inst | TwistBodyRel tbl inst} {out | twistBodyTarget tbl out}
      (twistRbrError F d c t) := by
  have h1 := twistPairUnitStep_rbrSound (F := F) (d := d) (c := c) (t := t)
    (AllChunksOneHot tbl.addrChunks)
    (fun inst => TwistReadConsistent inst tbl ∧ TwistWriteConsistent inst tbl)
  have h2 := (oneHotCheckCore_rbrSound hchar tbl.addrChunks).seqProd (twistRWValCore_rbrSound tbl)
  have hout : ({out : OneHotCheckEnd F (d + d) c t | oneHotCheckTarget tbl.addrChunks out} ×ˢ
        {out : TwistRWValEnd F d c t | twistRWValTarget tbl out}) =
      {out | twistBodyTarget tbl out} := by
    ext ⟨_, _⟩
    rfl
  unfold twistBodyVerifier twistRbrError
  simpa only [TwistBodyRel, hout] using h1.append h2

/-- **Perfect completeness of `twistPIOP`**: every valid read/write RAM trace convinces
`twistVerifier` with probability `1` (failure probability `0`). -/
theorem twistPIOP_complete :
    (twistPIOP F d c t).Complete World.plain TwistInstance.Valid Accept 0 :=
  withProverOracle_complete (twistMleOracleInterface F d c t)
    honestTwistTable twistBody (twistBodyVerifier F d c t) twistBody_verifier_eq
    twistOracleCheck TwistInstance.Valid TwistBodyRel twistBodyTarget
    (fun _ _ hval => honestTwistTable_invariants hval)
    (fun tbl τ out htgt => (interpret_twistOracleCheck_iff tbl τ out).mpr htgt)
    twistBody_complete

/-- **Straight-line round-by-round knowledge soundness of `twistVerifier`**: whenever
`ringChar F = 0 ∨ 2 ^ c ≤ ringChar F`, `twistExtractor` extracts a valid read/write RAM address
witness for every accepting execution outside `twistRbrError`. -/
theorem twistPIOP_rbrKnowledgeSound (hchar : ringChar F = 0 ∨ 2 ^ c ≤ ringChar F) :
    (twistVerifier F d c t).RbrKnowledgeSound TwistInstance.Valid Accept
      (twistExtractor F d c t) (twistRbrError F d c t) :=
  withProverOracle_rbrKnowledgeSound (twistMleOracleInterface F d c t)
    (twistBodyVerifier F d c t) twistOracleCheck TwistInstance.Valid TwistBodyRel twistBodyTarget
    extractTwistWitness
    (fun _ _ ⟨h1, h2, h3⟩ => twist_valid_of_invariants h1 h2 h3)
    (fun tbl τ out hchk => (interpret_twistOracleCheck_iff tbl τ out).mp hchk)
    (twistBody_rbrSound hchar)

/-- `ℝ≥0∞` straight-line knowledge soundness of `twistVerifier`. -/
theorem twistPIOP_knowledgeSound (hchar : ringChar F = 0 ∨ 2 ^ c ≤ ringChar F) :
    (twistVerifier F d c t).KnowledgeSound TwistInstance.Valid Accept
      (twistExtractor F d c t)
      ((((d + 2) * (d * c) + 5 * c + (2 * d + 10) * t + 3 : ℕ) : ℝ≥0∞) / Fintype.card F) := by
  rw [← sum_twistRbrError (F := F) (d := d) (c := c) (t := t)]
  exact (twistPIOP_rbrKnowledgeSound hchar).toKnowledgeSound

/-- Real-valued straight-line knowledge soundness bound for `twistVerifier`: against every
plain-model prover strategy, accepting without `twistExtractor` recovering a valid read/write RAM
witness occurs with probability at most
`((d + 2) * (d * c) + 5 * c + (2 * d + 10) * t + 3 : ℝ) / Fintype.card F`. -/
theorem twistPIOP_knowledgeSound_le (hchar : ringChar F = 0 ∨ 2 ^ c ≤ ringChar F)
    (inst : TwistInstance F d c t)
    (P : ProbOracleComp OracleSpec.empty
      (ProverStrategy (ProbOracleComp OracleSpec.empty) (twistSpec F d c t) Unit)) :
    ((World.plain.eval ((twistVerifier F d c t).execute inst P)).toOuterMeasure
      {r | r.output = some () ∧
        ¬ inst.Valid (twistExtractor F d c t inst r.transcript ())}).toReal ≤
      ((d + 2) * (d * c) + 5 * c + (2 * d + 10) * t + 3 : ℝ) / Fintype.card F := by
  have hks := twistPIOP_knowledgeSound hchar inst P
  have hset : {r : Execution (twistSpec F d c t) Unit Unit |
        r.output = some () ∧ ¬ inst.Valid (twistExtractor F d c t inst r.transcript ())} =
      {r | (∃ x', r.output = some x' ∧ Accept x' r.result) ∧
        ¬ inst.Valid (twistExtractor F d c t inst r.transcript r.result)} := by
    ext r
    simp only [Set.mem_ofPred_eq, Accept, and_true]
    exact ⟨fun ⟨h1, h2⟩ => ⟨⟨(), h1⟩, h2⟩, fun ⟨⟨⟨⟩, h1⟩, h2⟩ => ⟨h1, h2⟩⟩
  rw [hset]
  ennreal_to_real at hks
  exact hks.trans_eq (by push_cast; rfl)

/-- Round-by-round language soundness of `twistVerifier`. -/
theorem twistPIOP_rbrSound (hchar : ringChar F = 0 ∨ 2 ^ c ≤ ringChar F) :
    (twistVerifier F d c t).RbrSound (language TwistInstance.Valid) Set.univ
      (twistRbrError F d c t) := by
  have h := (twistPIOP_rbrKnowledgeSound (F := F) (d := d) (c := c) (t := t) hchar).toRbrSound
  have huniv : language (Accept : Unit → Unit → Prop) = Set.univ := by
    ext ⟨⟩
    exact ⟨fun _ => trivial, fun _ => ⟨(), trivial⟩⟩
  rwa [huniv] at h

omit [DecidableEq F] in
private lemma rbrSound_unit_sound_le {spec : Spec} {X α : Type}
    {V : Verifier OracleSpec.empty spec X Unit} {L : Set X}
    {err : PerChallenge (fun _ => ℝ≥0∞) spec} {num : ℕ}
    (hsnd : V.RbrSound L Set.univ err)
    (hsum : PerChallenge.sum spec err = (num : ℝ≥0∞) / Fintype.card F)
    {x : X} (hx : x ∉ L)
    (P : ProbOracleComp OracleSpec.empty
      (ProverStrategy (ProbOracleComp OracleSpec.empty) spec α)) :
    ((World.plain.eval (V.execute x P)).toOuterMeasure {r | r.output = some ()}).toReal ≤
      (num : ℝ) / Fintype.card F := by
  have h := hsnd.sound x hx α P
  rw [hsum] at h
  have hset : {r : Execution spec Unit α | r.output = some ()} =
      {r | ∃ x' ∈ (Set.univ : Set Unit), r.output = some x'} := by
    ext r
    exact ⟨fun hr => ⟨(), trivial, hr⟩, fun ⟨⟨⟩, _, hr⟩ => hr⟩
  rw [hset]
  ennreal_to_real at h
  exact h

/-- Real-valued language soundness bound for `twistVerifier`: if no read/write address witness
realizes `inst`, every plain-model prover convinces `twistVerifier` with probability at most
`((d + 2) * (d * c) + 5 * c + (2 * d + 10) * t + 3 : ℝ) / Fintype.card F`. -/
theorem twistPIOP_sound_le (hchar : ringChar F = 0 ∨ 2 ^ c ≤ ringChar F)
    {inst : TwistInstance F d c t} (hInvalid : ¬ ∃ w, inst.Valid w) {α : Type}
    (P : ProbOracleComp OracleSpec.empty
      (ProverStrategy (ProbOracleComp OracleSpec.empty) (twistSpec F d c t) α)) :
    ((World.plain.eval ((twistVerifier F d c t).execute inst P)).toOuterMeasure
      {r | r.output = some ()}).toReal ≤
      ((d + 2) * (d * c) + 5 * c + (2 * d + 10) * t + 3 : ℝ) / Fintype.card F := by
  have h := rbrSound_unit_sound_le (F := F) (twistPIOP_rbrSound hchar)
    (sum_twistRbrError (F := F) (d := d) (c := c) (t := t)) hInvalid P
  exact h.trans_eq (by push_cast; rfl)

end TwistPIOP

/-! ### Section 2: Committed-Witness `PolyCommitScheme` Compilation for Shout and Twist -/

section CommittedPCS

variable {F RandC CommitC ProofC RandI CommitI ProofI : Type}
  [Field F] [Fintype F] [DecidableEq F] {d c t : ℕ}

/-! #### Committed-witness Shout IOP -/

/-- Final opening message for committed-witness Shout: `3 * d` PCS openings (Booleanity,
Hamming-weight-1, and virtualization points for each of the `d` committed chunk MLEs). -/
structure ShoutPcsOpenMsg (F ProofC : Type) (d : ℕ) where
  /-- Openings at the Booleanity end point `boolClaim.challenges`. -/
  openBool : Fin d → PolyCommitScheme.Opening F ProofC
  /-- Openings at the Hamming end point `(hamClaim.challenges, hamParam.cyclePoint)`. -/
  openHam : Fin d → PolyCommitScheme.Opening F ProofC
  /-- Openings at the virtualization end point `(rK_i, readClaim.challenges)`. -/
  openRead : Fin d → PolyCommitScheme.Opening F ProofC

/-- Round specification for the Shout PCS opening stage. -/
abbrev shoutPcsOpenSpec (F ProofC : Type) (d : ℕ) : Spec :=
  [.prover (ShoutPcsOpenMsg F ProofC d) (OracleInterface.full (ShoutPcsOpenMsg F ProofC d))]

/-- Complete round specification of committed-witness Shout (`shoutCommittedIOP`). -/
abbrev shoutCommittedSpec (F ProofC : Type) [Semiring F] (d c t : ℕ) : Spec :=
  shoutBodySpec F d c t ++ shoutPcsOpenSpec F ProofC d

/-- Verifier acceptance predicate for the Shout PCS opening stage against commitments `cChunks`. -/
noncomputable abbrev shoutPcsOpenAccepts
    (PCS : PolyCommitScheme (MvPolynomial (Fin (c + t)) F) RandC (Fin (c + t) → F) F CommitC ProofC)
    (cChunks : Fin d → CommitC) (out : ShoutBodyEnd F d c t)
    (msg : ShoutPcsOpenMsg F ProofC d) : Prop :=
  let ⟨⟨⟨boolParam, boolClaim⟩, ⟨hamParam, hamClaim⟩⟩, ⟨virtParam, readClaim⟩⟩ := out
  (∀ i : Fin d,
    PCS.verifyEval (cChunks i) boolClaim.challenges
      (msg.openBool i).value (msg.openBool i).proof = true) ∧
  (∀ i : Fin d,
    PCS.verifyEval (cChunks i) (Fin.append hamClaim.challenges hamParam.cyclePoint)
      (msg.openHam i).value (msg.openHam i).proof = true) ∧
  (∀ i : Fin d,
    PCS.verifyEval (cChunks i)
      (Fin.append (unflatAddr virtParam.addrPoint i) readClaim.challenges)
      (msg.openRead i).value (msg.openRead i).proof = true) ∧
  eval boolClaim.challenges (eqPoly boolParam.point) *
    ∑ i : Fin d, boolParam.weights i *
      ((msg.openBool i).value * ((msg.openBool i).value - 1)) = boolClaim.value ∧
  ∑ i : Fin d, hamParam.weights i * (msg.openHam i).value = hamClaim.value ∧
  eval readClaim.challenges (eqPoly virtParam.cyclePoint) *
    ∏ i : Fin d, (msg.openRead i).value = readClaim.value

/-- Witness-independent verifier for the Shout PCS opening stage. -/
@[expose] noncomputable def shoutPcsOpenVerifier
    (PCS : PolyCommitScheme (MvPolynomial (Fin (c + t)) F) RandC (Fin (c + t) → F) F CommitC ProofC)
    (cChunks : Fin d → CommitC) :
    Verifier OracleSpec.empty (shoutPcsOpenSpec F ProofC d) (ShoutBodyEnd F d c t) Unit where
  samplers := ()
  decide out _ := do
    let msg ← OracleComp.query
      (spec := OracleSpec.empty ⊕ₒ msgSpec (shoutPcsOpenSpec F ProofC d)) (.inr (.inl ()))
    return if shoutPcsOpenAccepts PCS cChunks out msg then some () else none

/-- Final PCS opening stage for committed-witness Shout. -/
@[expose] noncomputable def shoutPcsOpenStep
    (PCS : PolyCommitScheme (MvPolynomial (Fin (c + t)) F) RandC (Fin (c + t) → F) F CommitC ProofC)
    (chunks : ChunkTable F d c t) (rands : Fin d → RandC) :
    Reduction OracleSpec.empty OracleSpec.empty (shoutPcsOpenSpec F ProofC d)
      (ShoutBodyEnd F d c t) ((Unit × Unit) × Unit) Unit Unit where
  prover out _ :=
    let ⟨⟨⟨_, boolClaim⟩, ⟨hamParam, hamClaim⟩⟩, ⟨virtParam, readClaim⟩⟩ := out
    let msg : ShoutPcsOpenMsg F ProofC d :=
      { openBool := fun i =>
          PCS.openEval (multilinearExtension (flatPairTable (chunks i))) (rands i)
            boolClaim.challenges
        openHam := fun i =>
          PCS.openEval (multilinearExtension (flatPairTable (chunks i))) (rands i)
            (Fin.append hamClaim.challenges hamParam.cyclePoint)
        openRead := fun i =>
          PCS.openEval (multilinearExtension (flatPairTable (chunks i))) (rands i)
            (Fin.append (unflatAddr virtParam.addrPoint i) readClaim.challenges) }
    pure (show ProbOracleComp OracleSpec.empty (ShoutPcsOpenMsg F ProofC d × (Unit × Unit)) from
      pure (msg, ((), ())))
  verifier := shoutPcsOpenVerifier PCS
    fun i => PCS.commit (multilinearExtension (flatPairTable (chunks i))) (rands i)

omit [Fintype F] in
/-- Perfect completeness of the Shout PCS opening stage `shoutPcsOpenStep`. -/
theorem shoutPcsOpenStep_complete
    (PCS : PolyCommitScheme (MvPolynomial (Fin (c + t)) F) RandC (Fin (c + t) → F) F CommitC ProofC)
    (hEval : ∀ p z, PCS.eval p z = MvPolynomial.eval z p)
    (hComp : PCS.EvalComplete) (hVal : PCS.OpenValueCorrect)
    (chunks : ChunkTable F d c t) (rands : Fin d → RandC)
    (hValid : ∀ i, PCS.ValidPoly (multilinearExtension (flatPairTable (chunks i)))) :
    (shoutPcsOpenStep PCS chunks rands).Complete World.plain
      (fun out _ => shoutBodyTarget chunks out) Accept 0 := by
  rintro ⟨⟨⟨boolParam, boolClaim⟩, ⟨hamParam, hamClaim⟩⟩, ⟨virtParam, readClaim⟩⟩ _
    ⟨⟨hBool, hHam⟩, hRead⟩
  let pC (i : Fin d) := multilinearExtension (flatPairTable (chunks i))
  have hval (i : Fin d) (pt : Fin (c + t) → F) :
      (PCS.openEval (pC i) (rands i) pt).value = eval pt (pC i) :=
    (hVal _ (rands i) pt (hValid i)).trans (hEval _ pt)
  have hvis (i : Fin d) (pt : Fin (c + t) → F) :
      PCS.verifyEval (PCS.commit (pC i) (rands i)) pt
        (PCS.openEval (pC i) (rands i) pt).value (PCS.openEval (pC i) (rands i) pt).proof = true :=
    hComp.verifyEval_openEval (hValid i) (rands i) pt
  have hacc : shoutPcsOpenAccepts PCS (fun i => PCS.commit (pC i) (rands i))
      ⟨⟨⟨boolParam, boolClaim⟩, ⟨hamParam, hamClaim⟩⟩, ⟨virtParam, readClaim⟩⟩
      ⟨fun i => PCS.openEval (pC i) (rands i) boolClaim.challenges,
       fun i => PCS.openEval (pC i) (rands i) (Fin.append hamClaim.challenges hamParam.cyclePoint),
       fun i => PCS.openEval (pC i) (rands i)
         (Fin.append (unflatAddr virtParam.addrPoint i) readClaim.challenges)⟩ := by
    refine ⟨fun i => hvis i _, fun i => hvis i _, fun i => hvis i _, ?_, ?_, ?_⟩
    · simpa only [hval, pC, boolCheckTarget] using hBool
    · simpa only [hval, pC, hammingCheckTarget] using hHam
    · simpa only [hval, pC, shoutReadTarget] using hRead
  rw [Reduction.run, World.plain_eval_execute, PMF.toOuterMeasure_map_apply]
  simp only [shoutPcsOpenStep, shoutPcsOpenVerifier, runStrategy, plainLaw_bind, plainLaw_pure,
    PMF.pure_bind]
  exact le_of_eq <| (PMF.toOuterMeasure_pure_apply _ _).trans <|
    ite_eq_right fun h => h ⟨ite_eq_left hacc, trivial⟩

omit [Fintype F] in
/-- Zero-error round-by-round soundness of `shoutPcsOpenVerifier` under `PCS.EvaluationBinding`. -/
theorem shoutPcsOpenStep_rbrSound
    (PCS : PolyCommitScheme (MvPolynomial (Fin (c + t)) F) RandC (Fin (c + t) → F) F CommitC ProofC)
    (hEval : ∀ p z, PCS.eval p z = MvPolynomial.eval z p)
    (hComp : PCS.EvalComplete) (hBind : PCS.EvaluationBinding)
    (chunks : ChunkTable F d c t) (rands : Fin d → RandC)
    (hValid : ∀ i, PCS.ValidPoly (multilinearExtension (flatPairTable (chunks i)))) :
    (shoutPcsOpenVerifier PCS
      fun i => PCS.commit (multilinearExtension (flatPairTable (chunks i))) (rands i)).RbrSound
      {out | shoutBodyTarget chunks out} Set.univ () := by
  refine ⟨fun out _ => shoutBodyTarget chunks out, fun _ hx h => hx h,
    fun out => ⟨fun hS _ h => hS h, fun msg hS ⟨_, _, hout⟩ => ?_⟩⟩
  rcases out with ⟨⟨⟨boolParam, boolClaim⟩, ⟨hamParam, hamClaim⟩⟩, ⟨virtParam, readClaim⟩⟩
  change (if shoutPcsOpenAccepts PCS _ _ msg then some () else none) = some _ at hout
  split_ifs at hout with hacc
  obtain ⟨hvB, hvH, hvR, hEqB, hEqH, hEqR⟩ := hacc
  have hb (i : Fin d) : (msg.openBool i).value =
      eval boolClaim.challenges (multilinearExtension (flatPairTable (chunks i))) :=
    (hBind.eq_eval_of_verifyEval hComp (hValid i) (rands i) _ (hvB i)).trans (hEval _ _)
  have hh (i : Fin d) : (msg.openHam i).value =
      eval (Fin.append hamClaim.challenges hamParam.cyclePoint)
        (multilinearExtension (flatPairTable (chunks i))) :=
    (hBind.eq_eval_of_verifyEval hComp (hValid i) (rands i) _ (hvH i)).trans (hEval _ _)
  have hr (i : Fin d) : (msg.openRead i).value =
      eval (Fin.append (unflatAddr virtParam.addrPoint i) readClaim.challenges)
        (multilinearExtension (flatPairTable (chunks i))) :=
    (hBind.eq_eval_of_verifyEval hComp (hValid i) (rands i) _ (hvR i)).trans (hEval _ _)
  apply hS
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · simpa only [boolCheckTarget, hb] using hEqB
  · simpa only [hammingCheckTarget, hh] using hEqH
  · simpa only [shoutReadTarget, hr] using hEqR

/-- Witness-independent verifier for committed-witness Shout against pre-fixed commitments
`cChunks`. -/
@[expose] noncomputable def shoutCommittedVerifier
    (PCS : PolyCommitScheme (MvPolynomial (Fin (c + t)) F) RandC (Fin (c + t) → F) F CommitC ProofC)
    (cChunks : Fin d → CommitC) :
    Verifier OracleSpec.empty (shoutCommittedSpec F ProofC d c t) (ShoutInstance F d c t) Unit :=
  (shoutBodyVerifier F d c t).append (shoutPcsOpenVerifier PCS cChunks)

/-- Committed-witness Shout polynomial IOP against pre-fixed honest PCS commitments to `chunks`. -/
@[expose] noncomputable def shoutCommittedIOP
    (PCS : PolyCommitScheme (MvPolynomial (Fin (c + t)) F) RandC (Fin (c + t) → F) F CommitC ProofC)
    (chunks : ChunkTable F d c t) (rands : Fin d → RandC) :
    Reduction OracleSpec.empty OracleSpec.empty (shoutCommittedSpec F ProofC d c t)
      (ShoutInstance F d c t) Unit Unit Unit :=
  (shoutBody chunks).append (shoutPcsOpenStep PCS chunks rands)

/-- Witness independence of `shoutCommittedIOP`'s verifier. -/
theorem shoutCommittedIOP_verifier_eq
    (PCS : PolyCommitScheme (MvPolynomial (Fin (c + t)) F) RandC (Fin (c + t) → F) F CommitC ProofC)
    (chunks : ChunkTable F d c t) (rands : Fin d → RandC) :
    (shoutCommittedIOP PCS chunks rands).verifier =
      shoutCommittedVerifier PCS
        (fun i => PCS.commit (multilinearExtension (flatPairTable (chunks i))) (rands i)) := by
  simp only [shoutCommittedIOP, shoutCommittedVerifier, Reduction.append, shoutBody,
    shoutBodyVerifier, shoutPcsOpenStep, Reduction.seqProd, Verifier.seqProd,
    Reduction.liftFirst, Reduction.liftSecond, oneHotCheckCore_verifier_eq,
    shoutReadCore_verifier_eq]

/-- Per-challenge soundness error profile of `shoutCommittedIOP`. -/
@[expose] noncomputable def shoutCommittedRbrError (F ProofC : Type) [Field F] [Fintype F]
    (d c t : ℕ) : PerChallenge (fun _ => ℝ≥0∞) (shoutCommittedSpec F ProofC d c t) :=
  PerChallenge.append (shoutBodySpec F d c t) (shoutPcsOpenSpec F ProofC d)
    (shoutRbrError F d c t) ()

/-- Perfect completeness of `shoutCommittedIOP` whenever `ShoutBodyRel chunks inst`. -/
theorem shoutCommittedIOP_complete
    (PCS : PolyCommitScheme (MvPolynomial (Fin (c + t)) F) RandC (Fin (c + t) → F) F CommitC ProofC)
    (hEval : ∀ p z, PCS.eval p z = MvPolynomial.eval z p)
    (hComp : PCS.EvalComplete) (hVal : PCS.OpenValueCorrect)
    (chunks : ChunkTable F d c t) (rands : Fin d → RandC)
    (hValid : ∀ i, PCS.ValidPoly (multilinearExtension (flatPairTable (chunks i)))) :
    (shoutCommittedIOP PCS chunks rands).Complete World.plain
      (fun inst _ => ShoutBodyRel chunks inst) Accept 0 := by
  have h1 : (shoutPairUnitStep F d c t).Complete World.plain
      (fun inst _ => AllChunksOneHot chunks ∧ ShoutReadConsistent inst chunks)
      (relProd (fun (_ : Unit × Unit) (_ : Unit × Unit) => AllChunksOneHot chunks)
        (fun (inst : ShoutInstance F d c t) (_ : Unit) => ShoutReadConsistent inst chunks)) 0 := by
    intro inst _ ⟨hP, hQ⟩
    rw [Reduction.run, World.plain_eval_execute, PMF.toOuterMeasure_map_apply]
    simp only [shoutPairUnitStep, runStrategy, plainLaw_bind, plainLaw_pure, PMF.pure_bind]
    exact le_of_eq <| (PMF.toOuterMeasure_pure_apply _ _).trans <|
      ite_eq_right fun h => h ⟨rfl, ⟨hP, hQ⟩⟩
  have h2 := (oneHotCheckCore_complete chunks).seqProd (shoutReadCore_complete chunks)
  have hbody : (shoutBody chunks).Complete World.plain
      (fun inst _ => ShoutBodyRel chunks inst)
      (fun out _ => shoutBodyTarget chunks out) 0 := by
    have h12 := h1.append h2
    simp only [add_zero] at h12
    exact h12
  unfold shoutCommittedIOP
  simpa only [add_zero] using
    hbody.append (shoutPcsOpenStep_complete PCS hEval hComp hVal chunks rands hValid)

/-- Round-by-round soundness of `shoutCommittedVerifier` under `PCS.EvaluationBinding`. -/
theorem shoutCommittedIOP_rbrSound (hchar : ringChar F = 0 ∨ 2 ^ c ≤ ringChar F)
    (PCS : PolyCommitScheme (MvPolynomial (Fin (c + t)) F) RandC (Fin (c + t) → F) F CommitC ProofC)
    (hEval : ∀ p z, PCS.eval p z = MvPolynomial.eval z p)
    (hComp : PCS.EvalComplete) (hBind : PCS.EvaluationBinding)
    (chunks : ChunkTable F d c t) (rands : Fin d → RandC)
    (hValid : ∀ i, PCS.ValidPoly (multilinearExtension (flatPairTable (chunks i)))) :
    (shoutCommittedVerifier PCS
      fun i => PCS.commit (multilinearExtension (flatPairTable (chunks i))) (rands i)).RbrSound
      {inst | ShoutBodyRel chunks inst} Set.univ (shoutCommittedRbrError F ProofC d c t) := by
  have h1 : (shoutPairUnitStep F d c t).verifier.RbrSound
      {inst | AllChunksOneHot chunks ∧ ShoutReadConsistent inst chunks}
      ({_u : Unit × Unit | AllChunksOneHot chunks} ×ˢ
        {inst | ShoutReadConsistent inst chunks}) () := by
    refine ⟨fun inst _ => AllChunksOneHot chunks ∧ ShoutReadConsistent inst chunks,
      fun _ hx h => hx h, fun _ hS ⟨_, hy, hout⟩ => ?_⟩
    obtain rfl := Option.some.inj hout
    exact hS hy
  have h2 := (oneHotCheckCore_rbrSound hchar chunks).seqProd (shoutReadCore_rbrSound chunks)
  have hout : ({out : OneHotCheckEnd F d c t | oneHotCheckTarget chunks out} ×ˢ
        {out : ShoutReadEnd F d c t | shoutReadTarget chunks out}) =
      {out | shoutBodyTarget chunks out} := by
    ext ⟨_, _⟩
    rfl
  have hbody : (shoutBodyVerifier F d c t).RbrSound
      {inst | ShoutBodyRel chunks inst} {out | shoutBodyTarget chunks out}
      (shoutRbrError F d c t) := by
    unfold shoutBodyVerifier shoutRbrError
    simpa only [ShoutBodyRel, hout] using h1.append h2
  exact hbody.append (shoutPcsOpenStep_rbrSound PCS hEval hComp hBind chunks rands hValid)

/-- Real-valued soundness bound for `shoutCommittedVerifier`: if `¬ ShoutBodyRel chunks inst`
(in particular if `inst` has no valid lookup witness), every plain-model prover convinces
`shoutCommittedVerifier` with probability at most
`(2 * (d * c) + 5 * c + (d + 7) * t + 2 : ℝ) / Fintype.card F`. -/
theorem shoutCommittedIOP_sound_le (hchar : ringChar F = 0 ∨ 2 ^ c ≤ ringChar F)
    (PCS : PolyCommitScheme (MvPolynomial (Fin (c + t)) F) RandC (Fin (c + t) → F) F CommitC ProofC)
    (hEval : ∀ p z, PCS.eval p z = MvPolynomial.eval z p)
    (hComp : PCS.EvalComplete) (hBind : PCS.EvaluationBinding)
    (chunks : ChunkTable F d c t) (rands : Fin d → RandC)
    (hValid : ∀ i, PCS.ValidPoly (multilinearExtension (flatPairTable (chunks i))))
    {inst : ShoutInstance F d c t} (hBad : ¬ ShoutBodyRel chunks inst) {α : Type}
    (P : ProbOracleComp OracleSpec.empty
      (ProverStrategy (ProbOracleComp OracleSpec.empty)
        (shoutCommittedSpec F ProofC d c t) α)) :
    ((World.plain.eval ((shoutCommittedVerifier PCS
        fun i => PCS.commit (multilinearExtension (flatPairTable (chunks i))) (rands i)).execute
        inst P)).toOuterMeasure {r | r.output = some ()}).toReal ≤
      (2 * (d * c) + 5 * c + (d + 7) * t + 2 : ℝ) / Fintype.card F := by
  have hsum : PerChallenge.sum (shoutCommittedSpec F ProofC d c t)
      (shoutCommittedRbrError F ProofC d c t) =
      ((2 * (d * c) + 5 * c + (d + 7) * t + 2 : ℕ) : ℝ≥0∞) / Fintype.card F := by
    simp only [shoutCommittedRbrError, PerChallenge.sum_append, PerChallenge.sum, add_zero]
    exact sum_shoutRbrError (F := F) (d := d) (c := c) (t := t)
  have h := rbrSound_unit_sound_le (F := F)
    (shoutCommittedIOP_rbrSound hchar PCS hEval hComp hBind chunks rands hValid) hsum hBad P
  exact h.trans_eq (by push_cast; rfl)

/-! #### Committed-witness Twist IOP -/

/-- Final opening message for committed-witness Twist: PCS openings for the `d + d` address chunks
and the increment polynomial `inc̃` at all Twist verification points. -/
structure TwistPcsOpenMsg (F ProofC ProofI : Type) (d : ℕ) where
  /-- Openings of `ra, wa` at the Booleanity end point. -/
  openBool : Fin (d + d) → PolyCommitScheme.Opening F ProofC
  /-- Openings of `ra, wa` at the Hamming-weight-1 end point. -/
  openHam : Fin (d + d) → PolyCommitScheme.Opening F ProofC
  /-- Opening of `inc̃` at the Stage-3 split cycle point `rJ'`. -/
  openIncSplit : PolyCommitScheme.Opening F ProofI
  /-- Openings of `ra` at `(rK'_i, rJ')`. -/
  openRaSplit : Fin d → PolyCommitScheme.Opening F ProofC
  /-- Openings of `wa` at `(rK'_i, rJ')`. -/
  openWaSplit : Fin d → PolyCommitScheme.Opening F ProofC
  /-- Opening of `inc̃` at the Stage-4 `Val`-evaluation point `rJ''`. -/
  openIncVal : PolyCommitScheme.Opening F ProofI
  /-- Openings of `wa` at `(rK'_i, rJ'')`. -/
  openWaVal : Fin d → PolyCommitScheme.Opening F ProofC

/-- Round specification for the Twist PCS opening stage. -/
abbrev twistPcsOpenSpec (F ProofC ProofI : Type) (d : ℕ) : Spec :=
  [.prover (TwistPcsOpenMsg F ProofC ProofI d)
    (OracleInterface.full (TwistPcsOpenMsg F ProofC ProofI d))]

/-- Complete round specification of committed-witness Twist (`twistCommittedIOP`). -/
abbrev twistCommittedSpec (F ProofC ProofI : Type) [Semiring F] (d c t : ℕ) : Spec :=
  twistBodySpec F d c t ++ twistPcsOpenSpec F ProofC ProofI d

/-- Verifier acceptance predicate for the Twist PCS opening stage against commitments
`(cAddr, cInc)`. -/
noncomputable abbrev twistPcsOpenAccepts
    (PCSC : PolyCommitScheme
      (MvPolynomial (Fin (c + t)) F) RandC (Fin (c + t) → F) F CommitC ProofC)
    (PCSI : PolyCommitScheme (MvPolynomial (Fin t) F) RandI (Fin t → F) F CommitI ProofI)
    (cAddr : Fin (d + d) → CommitC) (cInc : CommitI) (out : TwistBodyEnd F d c t)
    (msg : TwistPcsOpenMsg F ProofC ProofI d) : Prop :=
  let ⟨⟨⟨boolParam, boolClaim⟩, ⟨hamParam, hamClaim⟩⟩, ⟨valParam, valClaim⟩⟩ := out
  (∀ i : Fin (d + d),
    PCSC.verifyEval (cAddr i) boolClaim.challenges
      (msg.openBool i).value (msg.openBool i).proof = true) ∧
  (∀ i : Fin (d + d),
    PCSC.verifyEval (cAddr i) (Fin.append hamClaim.challenges hamParam.cyclePoint)
      (msg.openHam i).value (msg.openHam i).proof = true) ∧
  PCSI.verifyEval cInc valParam.cyclePoint msg.openIncSplit.value msg.openIncSplit.proof = true ∧
  (∀ i : Fin d,
    PCSC.verifyEval (cAddr (Fin.castAdd d i))
      (Fin.append (unflatAddr valParam.addrPoint i) valParam.cyclePoint)
      (msg.openRaSplit i).value (msg.openRaSplit i).proof = true) ∧
  (∀ i : Fin d,
    PCSC.verifyEval (cAddr (Fin.natAdd d i))
      (Fin.append (unflatAddr valParam.addrPoint i) valParam.cyclePoint)
      (msg.openWaSplit i).value (msg.openWaSplit i).proof = true) ∧
  PCSI.verifyEval cInc valClaim.challenges msg.openIncVal.value msg.openIncVal.proof = true ∧
  (∀ i : Fin d,
    PCSC.verifyEval (cAddr (Fin.natAdd d i))
      (Fin.append (unflatAddr valParam.addrPoint i) valClaim.challenges)
      (msg.openWaVal i).value (msg.openWaVal i).proof = true) ∧
  eval boolClaim.challenges (eqPoly boolParam.point) *
    ∑ i : Fin (d + d), boolParam.weights i *
      ((msg.openBool i).value * ((msg.openBool i).value - 1)) = boolClaim.value ∧
  ∑ i : Fin (d + d), hamParam.weights i * (msg.openHam i).value = hamClaim.value ∧
  msg.openIncSplit.value = valParam.vInc ∧
  (∀ i : Fin d, (msg.openRaSplit i).value = valParam.vRa i) ∧
  (∀ i : Fin d, (msg.openWaSplit i).value = valParam.vWa i) ∧
  eval valClaim.challenges (ltPoly valParam.cyclePoint) * msg.openIncVal.value *
    ∏ i : Fin d, (msg.openWaVal i).value = valClaim.value

/-- Witness-independent verifier for the Twist PCS opening stage. -/
@[expose] noncomputable def twistPcsOpenVerifier
    (PCSC : PolyCommitScheme
      (MvPolynomial (Fin (c + t)) F) RandC (Fin (c + t) → F) F CommitC ProofC)
    (PCSI : PolyCommitScheme (MvPolynomial (Fin t) F) RandI (Fin t → F) F CommitI ProofI)
    (cAddr : Fin (d + d) → CommitC) (cInc : CommitI) :
    Verifier OracleSpec.empty (twistPcsOpenSpec F ProofC ProofI d) (TwistBodyEnd F d c t) Unit where
  samplers := ()
  decide out _ := do
    let msg ← OracleComp.query
      (spec := OracleSpec.empty ⊕ₒ msgSpec (twistPcsOpenSpec F ProofC ProofI d)) (.inr (.inl ()))
    return if twistPcsOpenAccepts PCSC PCSI cAddr cInc out msg then some () else none

/-- Final PCS opening stage for committed-witness Twist. -/
@[expose] noncomputable def twistPcsOpenStep
    (PCSC : PolyCommitScheme
      (MvPolynomial (Fin (c + t)) F) RandC (Fin (c + t) → F) F CommitC ProofC)
    (PCSI : PolyCommitScheme (MvPolynomial (Fin t) F) RandI (Fin t → F) F CommitI ProofI)
    (tbl : TwistOracleTable F d c t) (randsC : Fin (d + d) → RandC) (randI : RandI) :
    Reduction OracleSpec.empty OracleSpec.empty (twistPcsOpenSpec F ProofC ProofI d)
      (TwistBodyEnd F d c t) ((Unit × Unit) × Unit) Unit Unit where
  prover out _ :=
    let ⟨⟨⟨_, boolClaim⟩, ⟨hamParam, hamClaim⟩⟩, ⟨valParam, valClaim⟩⟩ := out
    let msg : TwistPcsOpenMsg F ProofC ProofI d :=
      { openBool := fun i =>
          PCSC.openEval (multilinearExtension (flatPairTable (tbl.addrChunks i))) (randsC i)
            boolClaim.challenges
        openHam := fun i =>
          PCSC.openEval (multilinearExtension (flatPairTable (tbl.addrChunks i))) (randsC i)
            (Fin.append hamClaim.challenges hamParam.cyclePoint)
        openIncSplit := PCSI.openEval (multilinearExtension tbl.inc) randI valParam.cyclePoint
        openRaSplit := fun i =>
          PCSC.openEval (multilinearExtension (flatPairTable (tbl.addrChunks (Fin.castAdd d i))))
            (randsC (Fin.castAdd d i))
            (Fin.append (unflatAddr valParam.addrPoint i) valParam.cyclePoint)
        openWaSplit := fun i =>
          PCSC.openEval (multilinearExtension (flatPairTable (tbl.addrChunks (Fin.natAdd d i))))
            (randsC (Fin.natAdd d i))
            (Fin.append (unflatAddr valParam.addrPoint i) valParam.cyclePoint)
        openIncVal := PCSI.openEval (multilinearExtension tbl.inc) randI valClaim.challenges
        openWaVal := fun i =>
          PCSC.openEval (multilinearExtension (flatPairTable (tbl.addrChunks (Fin.natAdd d i))))
            (randsC (Fin.natAdd d i))
            (Fin.append (unflatAddr valParam.addrPoint i) valClaim.challenges) }
    pure (show ProbOracleComp OracleSpec.empty
        (TwistPcsOpenMsg F ProofC ProofI d × (Unit × Unit)) from
      pure (msg, ((), ())))
  verifier := twistPcsOpenVerifier PCSC PCSI
    (fun i => PCSC.commit (multilinearExtension (flatPairTable (tbl.addrChunks i))) (randsC i))
    (PCSI.commit (multilinearExtension tbl.inc) randI)

omit [Fintype F] in
/-- Perfect completeness of the Twist PCS opening stage `twistPcsOpenStep`. -/
theorem twistPcsOpenStep_complete
    (PCSC : PolyCommitScheme
      (MvPolynomial (Fin (c + t)) F) RandC (Fin (c + t) → F) F CommitC ProofC)
    (PCSI : PolyCommitScheme (MvPolynomial (Fin t) F) RandI (Fin t → F) F CommitI ProofI)
    (hEvalC : ∀ p z, PCSC.eval p z = MvPolynomial.eval z p)
    (hEvalI : ∀ p z, PCSI.eval p z = MvPolynomial.eval z p)
    (hCompC : PCSC.EvalComplete) (hValC : PCSC.OpenValueCorrect)
    (hCompI : PCSI.EvalComplete) (hValI : PCSI.OpenValueCorrect)
    (tbl : TwistOracleTable F d c t) (randsC : Fin (d + d) → RandC) (randI : RandI)
    (hValidC : ∀ i, PCSC.ValidPoly (multilinearExtension (flatPairTable (tbl.addrChunks i))))
    (hValidI : PCSI.ValidPoly (multilinearExtension tbl.inc)) :
    (twistPcsOpenStep PCSC PCSI tbl randsC randI).Complete World.plain
      (fun out _ => twistBodyTarget tbl out) Accept 0 := by
  rintro ⟨⟨⟨boolParam, boolClaim⟩, ⟨hamParam, hamClaim⟩⟩, ⟨valParam, valClaim⟩⟩ _
    ⟨⟨hBool, hHam⟩, hInc, hRa, hWa, hValEq⟩
  let pC (i : Fin (d + d)) := multilinearExtension (flatPairTable (tbl.addrChunks i))
  let pI := multilinearExtension tbl.inc
  have hvc (i : Fin (d + d)) (pt : Fin (c + t) → F) :
      (PCSC.openEval (pC i) (randsC i) pt).value = eval pt (pC i) :=
    (hValC _ (randsC i) pt (hValidC i)).trans (hEvalC _ pt)
  have hvi (pt : Fin t → F) : (PCSI.openEval pI randI pt).value = eval pt pI :=
    (hValI _ randI pt hValidI).trans (hEvalI _ pt)
  have hacc : twistPcsOpenAccepts PCSC PCSI
      (fun i => PCSC.commit (pC i) (randsC i)) (PCSI.commit pI randI)
      ⟨⟨⟨boolParam, boolClaim⟩, ⟨hamParam, hamClaim⟩⟩, ⟨valParam, valClaim⟩⟩
      ⟨fun i => PCSC.openEval (pC i) (randsC i) boolClaim.challenges,
       fun i => PCSC.openEval (pC i) (randsC i)
         (Fin.append hamClaim.challenges hamParam.cyclePoint),
       PCSI.openEval pI randI valParam.cyclePoint,
       fun i => PCSC.openEval (pC (Fin.castAdd d i)) (randsC (Fin.castAdd d i))
         (Fin.append (unflatAddr valParam.addrPoint i) valParam.cyclePoint),
       fun i => PCSC.openEval (pC (Fin.natAdd d i)) (randsC (Fin.natAdd d i))
         (Fin.append (unflatAddr valParam.addrPoint i) valParam.cyclePoint),
       PCSI.openEval pI randI valClaim.challenges,
       fun i => PCSC.openEval (pC (Fin.natAdd d i)) (randsC (Fin.natAdd d i))
         (Fin.append (unflatAddr valParam.addrPoint i) valClaim.challenges)⟩ := by
    refine ⟨fun i => hCompC.verifyEval_openEval (hValidC i) (randsC i) _,
      fun i => hCompC.verifyEval_openEval (hValidC i) (randsC i) _,
      hCompI.verifyEval_openEval hValidI randI _,
      fun i => hCompC.verifyEval_openEval (hValidC _) (randsC _) _,
      fun i => hCompC.verifyEval_openEval (hValidC _) (randsC _) _,
      hCompI.verifyEval_openEval hValidI randI _,
      fun i => hCompC.verifyEval_openEval (hValidC _) (randsC _) _,
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa only [hvc, pC, boolCheckTarget] using hBool
    · simpa only [hvc, pC, hammingCheckTarget] using hHam
    · simpa only [hvi] using hInc
    · intro i
      rw [hvc]
      simpa only [pC, TwistOracleTable.addrChunks, Fin.append_left] using hRa i
    · intro i
      rw [hvc]
      simpa only [pC, TwistOracleTable.addrChunks, Fin.append_right] using hWa i
    · simp_rw [hvi, hvc]
      simpa only [pC, pI, TwistOracleTable.addrChunks, Fin.append_right] using hValEq
  rw [Reduction.run, World.plain_eval_execute, PMF.toOuterMeasure_map_apply]
  simp only [twistPcsOpenStep, twistPcsOpenVerifier, runStrategy, plainLaw_bind, plainLaw_pure,
    PMF.pure_bind]
  exact le_of_eq <| (PMF.toOuterMeasure_pure_apply _ _).trans <|
    ite_eq_right fun h => h ⟨ite_eq_left hacc, trivial⟩

omit [Fintype F] in
/-- Zero-error round-by-round soundness of `twistPcsOpenVerifier` under `EvaluationBinding`. -/
theorem twistPcsOpenStep_rbrSound
    (PCSC : PolyCommitScheme
      (MvPolynomial (Fin (c + t)) F) RandC (Fin (c + t) → F) F CommitC ProofC)
    (PCSI : PolyCommitScheme (MvPolynomial (Fin t) F) RandI (Fin t → F) F CommitI ProofI)
    (hEvalC : ∀ p z, PCSC.eval p z = MvPolynomial.eval z p)
    (hEvalI : ∀ p z, PCSI.eval p z = MvPolynomial.eval z p)
    (hCompC : PCSC.EvalComplete) (hBindC : PCSC.EvaluationBinding)
    (hCompI : PCSI.EvalComplete) (hBindI : PCSI.EvaluationBinding)
    (tbl : TwistOracleTable F d c t) (randsC : Fin (d + d) → RandC) (randI : RandI)
    (hValidC : ∀ i, PCSC.ValidPoly (multilinearExtension (flatPairTable (tbl.addrChunks i))))
    (hValidI : PCSI.ValidPoly (multilinearExtension tbl.inc)) :
    (twistPcsOpenVerifier PCSC PCSI
      (fun i => PCSC.commit (multilinearExtension (flatPairTable (tbl.addrChunks i))) (randsC i))
      (PCSI.commit (multilinearExtension tbl.inc) randI)).RbrSound
      {out | twistBodyTarget tbl out} Set.univ () := by
  refine ⟨fun out _ => twistBodyTarget tbl out, fun _ hx h => hx h,
    fun out => ⟨fun hS _ h => hS h, fun msg hS ⟨_, _, hout⟩ => ?_⟩⟩
  rcases out with ⟨⟨⟨boolParam, boolClaim⟩, ⟨hamParam, hamClaim⟩⟩, ⟨valParam, valClaim⟩⟩
  change (if twistPcsOpenAccepts PCSC PCSI _ _ _ msg then some () else none) = some _ at hout
  split_ifs at hout with hacc
  obtain ⟨hvB, hvH, hvIS, hvRS, hvWS, hvIV, hvWV, hEqB, hEqH, hEqIS, hEqRS, hEqWS, hEqV⟩ := hacc
  have haddr (k : Fin (d + d)) (pt : Fin (c + t) → F) (o : PolyCommitScheme.Opening F ProofC)
      (hv : PCSC.verifyEval
        (PCSC.commit (multilinearExtension (flatPairTable (tbl.addrChunks k))) (randsC k))
        pt o.value o.proof = true) :
      o.value = eval pt (multilinearExtension (flatPairTable (tbl.addrChunks k))) :=
    (hBindC.eq_eval_of_verifyEval hCompC (hValidC k) (randsC k) _ hv).trans (hEvalC _ _)
  have hinc (pt : Fin t → F) (o : PolyCommitScheme.Opening F ProofI)
      (hv : PCSI.verifyEval (PCSI.commit (multilinearExtension tbl.inc) randI)
        pt o.value o.proof = true) :
      o.value = eval pt (multilinearExtension tbl.inc) :=
    (hBindI.eq_eval_of_verifyEval hCompI hValidI randI _ hv).trans (hEvalI _ _)
  apply hS
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · simpa only [boolCheckTarget, fun i => haddr i _ _ (hvB i)] using hEqB
  · simpa only [hammingCheckTarget, fun i => haddr i _ _ (hvH i)] using hEqH
  · simpa only [hinc _ _ hvIS] using hEqIS
  · intro i
    simpa only [haddr (Fin.castAdd d i) _ _ (hvRS i), TwistOracleTable.addrChunks,
      Fin.append_left] using hEqRS i
  · intro i
    simpa only [haddr (Fin.natAdd d i) _ _ (hvWS i), TwistOracleTable.addrChunks,
      Fin.append_right] using hEqWS i
  · simpa only [hinc _ _ hvIV, fun i => haddr (Fin.natAdd d i) _ _ (hvWV i),
      TwistOracleTable.addrChunks, Fin.append_right] using hEqV

/-- Witness-independent verifier for committed-witness Twist against pre-fixed commitments
`(cAddr, cInc)`. -/
@[expose] noncomputable def twistCommittedVerifier
    (PCSC : PolyCommitScheme
      (MvPolynomial (Fin (c + t)) F) RandC (Fin (c + t) → F) F CommitC ProofC)
    (PCSI : PolyCommitScheme (MvPolynomial (Fin t) F) RandI (Fin t → F) F CommitI ProofI)
    (cAddr : Fin (d + d) → CommitC) (cInc : CommitI) :
    Verifier OracleSpec.empty (twistCommittedSpec F ProofC ProofI d c t)
      (TwistInstance F d c t) Unit :=
  (twistBodyVerifier F d c t).append (twistPcsOpenVerifier PCSC PCSI cAddr cInc)

/-- Committed-witness Twist polynomial IOP against pre-fixed honest PCS commitments to `tbl`. -/
@[expose] noncomputable def twistCommittedIOP
    (PCSC : PolyCommitScheme
      (MvPolynomial (Fin (c + t)) F) RandC (Fin (c + t) → F) F CommitC ProofC)
    (PCSI : PolyCommitScheme (MvPolynomial (Fin t) F) RandI (Fin t → F) F CommitI ProofI)
    (tbl : TwistOracleTable F d c t) (randsC : Fin (d + d) → RandC) (randI : RandI) :
    Reduction OracleSpec.empty OracleSpec.empty (twistCommittedSpec F ProofC ProofI d c t)
      (TwistInstance F d c t) Unit Unit Unit :=
  (twistBody tbl).append (twistPcsOpenStep PCSC PCSI tbl randsC randI)

/-- Witness independence of `twistCommittedIOP`'s verifier. -/
theorem twistCommittedIOP_verifier_eq
    (PCSC : PolyCommitScheme
      (MvPolynomial (Fin (c + t)) F) RandC (Fin (c + t) → F) F CommitC ProofC)
    (PCSI : PolyCommitScheme (MvPolynomial (Fin t) F) RandI (Fin t → F) F CommitI ProofI)
    (tbl : TwistOracleTable F d c t) (randsC : Fin (d + d) → RandC) (randI : RandI) :
    (twistCommittedIOP PCSC PCSI tbl randsC randI).verifier =
      twistCommittedVerifier PCSC PCSI
        (fun i => PCSC.commit (multilinearExtension (flatPairTable (tbl.addrChunks i))) (randsC i))
        (PCSI.commit (multilinearExtension tbl.inc) randI) := by
  simp only [twistCommittedIOP, twistCommittedVerifier, Reduction.append, twistBody_verifier_eq,
    twistPcsOpenStep]

/-- Per-challenge soundness error profile of `twistCommittedIOP`. -/
@[expose] noncomputable def twistCommittedRbrError (F ProofC ProofI : Type) [Field F] [Fintype F]
    (d c t : ℕ) : PerChallenge (fun _ => ℝ≥0∞) (twistCommittedSpec F ProofC ProofI d c t) :=
  PerChallenge.append (twistBodySpec F d c t) (twistPcsOpenSpec F ProofC ProofI d)
    (twistRbrError F d c t) ()

/-- Perfect completeness of `twistCommittedIOP` whenever `TwistBodyRel tbl inst`. -/
theorem twistCommittedIOP_complete
    (PCSC : PolyCommitScheme
      (MvPolynomial (Fin (c + t)) F) RandC (Fin (c + t) → F) F CommitC ProofC)
    (PCSI : PolyCommitScheme (MvPolynomial (Fin t) F) RandI (Fin t → F) F CommitI ProofI)
    (hEvalC : ∀ p z, PCSC.eval p z = MvPolynomial.eval z p)
    (hEvalI : ∀ p z, PCSI.eval p z = MvPolynomial.eval z p)
    (hCompC : PCSC.EvalComplete) (hValC : PCSC.OpenValueCorrect)
    (hCompI : PCSI.EvalComplete) (hValI : PCSI.OpenValueCorrect)
    (tbl : TwistOracleTable F d c t) (randsC : Fin (d + d) → RandC) (randI : RandI)
    (hValidC : ∀ i, PCSC.ValidPoly (multilinearExtension (flatPairTable (tbl.addrChunks i))))
    (hValidI : PCSI.ValidPoly (multilinearExtension tbl.inc)) :
    (twistCommittedIOP PCSC PCSI tbl randsC randI).Complete World.plain
      (fun inst _ => TwistBodyRel tbl inst) Accept 0 := by
  unfold twistCommittedIOP
  simpa only [add_zero] using
    (twistBody_complete tbl).append
      (twistPcsOpenStep_complete PCSC PCSI hEvalC hEvalI hCompC hValC hCompI hValI
        tbl randsC randI hValidC hValidI)

/-- Round-by-round soundness of `twistCommittedVerifier` under `EvaluationBinding`. -/
theorem twistCommittedIOP_rbrSound (hchar : ringChar F = 0 ∨ 2 ^ c ≤ ringChar F)
    (PCSC : PolyCommitScheme
      (MvPolynomial (Fin (c + t)) F) RandC (Fin (c + t) → F) F CommitC ProofC)
    (PCSI : PolyCommitScheme (MvPolynomial (Fin t) F) RandI (Fin t → F) F CommitI ProofI)
    (hEvalC : ∀ p z, PCSC.eval p z = MvPolynomial.eval z p)
    (hEvalI : ∀ p z, PCSI.eval p z = MvPolynomial.eval z p)
    (hCompC : PCSC.EvalComplete) (hBindC : PCSC.EvaluationBinding)
    (hCompI : PCSI.EvalComplete) (hBindI : PCSI.EvaluationBinding)
    (tbl : TwistOracleTable F d c t) (randsC : Fin (d + d) → RandC) (randI : RandI)
    (hValidC : ∀ i, PCSC.ValidPoly (multilinearExtension (flatPairTable (tbl.addrChunks i))))
    (hValidI : PCSI.ValidPoly (multilinearExtension tbl.inc)) :
    (twistCommittedVerifier PCSC PCSI
      (fun i => PCSC.commit (multilinearExtension (flatPairTable (tbl.addrChunks i))) (randsC i))
      (PCSI.commit (multilinearExtension tbl.inc) randI)).RbrSound
      {inst | TwistBodyRel tbl inst} Set.univ (twistCommittedRbrError F ProofC ProofI d c t) :=
  (twistBody_rbrSound hchar tbl).append
    (twistPcsOpenStep_rbrSound PCSC PCSI hEvalC hEvalI hCompC hBindC hCompI hBindI
      tbl randsC randI hValidC hValidI)

/-- Real-valued soundness bound for `twistCommittedVerifier`: if `¬ TwistBodyRel tbl inst`, every
plain-model prover convinces `twistCommittedVerifier` with probability at most
`((d + 2) * (d * c) + 5 * c + (2 * d + 10) * t + 3 : ℝ) / Fintype.card F`. -/
theorem twistCommittedIOP_sound_le (hchar : ringChar F = 0 ∨ 2 ^ c ≤ ringChar F)
    (PCSC : PolyCommitScheme
      (MvPolynomial (Fin (c + t)) F) RandC (Fin (c + t) → F) F CommitC ProofC)
    (PCSI : PolyCommitScheme (MvPolynomial (Fin t) F) RandI (Fin t → F) F CommitI ProofI)
    (hEvalC : ∀ p z, PCSC.eval p z = MvPolynomial.eval z p)
    (hEvalI : ∀ p z, PCSI.eval p z = MvPolynomial.eval z p)
    (hCompC : PCSC.EvalComplete) (hBindC : PCSC.EvaluationBinding)
    (hCompI : PCSI.EvalComplete) (hBindI : PCSI.EvaluationBinding)
    (tbl : TwistOracleTable F d c t) (randsC : Fin (d + d) → RandC) (randI : RandI)
    (hValidC : ∀ i, PCSC.ValidPoly (multilinearExtension (flatPairTable (tbl.addrChunks i))))
    (hValidI : PCSI.ValidPoly (multilinearExtension tbl.inc))
    {inst : TwistInstance F d c t} (hBad : ¬ TwistBodyRel tbl inst) {α : Type}
    (P : ProbOracleComp OracleSpec.empty
      (ProverStrategy (ProbOracleComp OracleSpec.empty)
        (twistCommittedSpec F ProofC ProofI d c t) α)) :
    ((World.plain.eval ((twistCommittedVerifier PCSC PCSI
        (fun i => PCSC.commit (multilinearExtension (flatPairTable (tbl.addrChunks i))) (randsC i))
        (PCSI.commit (multilinearExtension tbl.inc) randI)).execute
        inst P)).toOuterMeasure {r | r.output = some ()}).toReal ≤
      ((d + 2) * (d * c) + 5 * c + (2 * d + 10) * t + 3 : ℝ) / Fintype.card F := by
  have hsum : PerChallenge.sum (twistCommittedSpec F ProofC ProofI d c t)
      (twistCommittedRbrError F ProofC ProofI d c t) =
      (((d + 2) * (d * c) + 5 * c + (2 * d + 10) * t + 3 : ℕ) : ℝ≥0∞) / Fintype.card F := by
    simp only [twistCommittedRbrError, PerChallenge.sum_append, PerChallenge.sum, add_zero]
    exact sum_twistRbrError (F := F) (d := d) (c := c) (t := t)
  have h := rbrSound_unit_sound_le (F := F)
    (twistCommittedIOP_rbrSound hchar PCSC PCSI hEvalC hEvalI hCompC hBindC hCompI hBindI
      tbl randsC randI hValidC hValidI) hsum hBad P
  exact h.trans_eq (by push_cast; rfl)

end CommittedPCS

end Cslib.Crypto.Protocols.TwistShout
