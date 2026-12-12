/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Interactive.RbrKnowledge
public import CslibFrontier.Computability.Interactive.Sumcheck
public import CslibFrontier.Crypto.Protocols.Spartan.Spark
public import CslibFrontier.Crypto.Protocols.SpartanSumcheck
public import CslibFrontier.Foundations.BooleanAnalysis.MultilinearExtension
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Basic.Real.Basic

import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.ENNRealToReal
import Mathlib.FieldTheory.Finite.Basic -- shake: keep
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# Sparse Affine Public-Input Spartan+Spark Polynomial IOP with Straight-Line Extraction

This module composes the affine public-input R1CS-to-Sumcheck reduction with three instances of
`Cslib.Crypto.Protocols.Spartan.sparkIOP` (from
`CslibFrontier.Crypto.Protocols.Spartan.Spark`) and a single-query multilinear witness polynomial
oracle (`mleOracleInterface`), obtaining a full round-by-round knowledge-sound polynomial IOP
(`spartanSparkIOP`) for sparse affine R1CS satisfiability (`SparseAffineInstance.Sat`), motivated
by Setty ([Setty2020], CRYPTO 2020; **not** the full Spartan zkSNARK/NIZK and **not** a
primary-source checked `register_result` theorem — see
`https://github.com/cslib-community/cslib-frontier/issues/13571`).

## Protocol overview

For hypercube dimension `s`, sparsity parameter `k`, and finite field `F`, a sparse affine R1CS
instance `x : SparseAffineInstance F s k` consists of three sparse `2^(s+1) × 2^(s+1)` matrices
`A, B, C : SparseMatrix F (s + 1) k` (each storing `2^k` entries) together with a public input
vector `io : PubInput F s` indexed by `PubIdx s = {b : Fin s → Bool // b ≠ fun _ => false}`. A
secret witness `w : (Fin s → Bool) → F` determines the affine assignment `Z = affineAssign io w`
on `{0, 1}^{s+1}`:
* on the public half (`b 0 = false`), `Z (Fin.cons false (fun _ => false)) = 1` (the constrained
  constant wire) and `Z (Fin.cons false b) = io b` for `b ≠ 0`;
* on the witness half (`b 0 = true`), `Z (Fin.cons true b) = w b`.

Because `Z (fun _ => false) = 1 ≠ 0` (`affineAssign_ne_zero`), the homogeneous `Z = 0` triviality
of `SpartanR1CS.Sat` is ruled out, and the multilinear extension splits cleanly via
`eval_multilinearExtension_affineAssign`:
`Z̃(r_y) = (1 - r_y 0) * pub̃(Fin.tail r_y) + r_y 0 * w̃(Fin.tail r_y)`.

The composed polynomial IOP `spartanSparkIOP` proceeds in seven stages:
0. **Witness polynomial oracle**: the prover sends `w : (Fin s → Bool) → F` behind
   `mleOracleInterface F s`, restricting verifier access to evaluation queries `w̃(r)`.
1. **Outer `τ`-sampling (`affineTauStep`)**: verifier samples `τ ← F^{s+1}`, reducing `x.Sat w`
   to `∑_{b ∈ {0,1}^{s+1}} outerPoly(b) = 0` with Schwartz–Zippel error `(s + 1) / |F|`.
2. **Outer sumcheck**: `s + 1` rounds of degree-3 `Sumcheck.bundleRounds` reduce the outer sum
   to an evaluation claim at `r_x ∈ F^{s+1}` with error `3 * (s + 1) / |F|`.
3. **Inner linear fold (`affineInnerFoldStep`)**: prover sends `(v_A, v_B, v_C)`; verifier checks
   `e_x = eqPoly τ (r_x) * (v_A * v_B - v_C)` and samples `r ← F^3` to batch the three claims
   with error `1 / |F|`.
4. **Inner sumcheck**: `s + 1` rounds of degree-2 `Sumcheck.bundleRounds` reduce the batched claim
   to an evaluation claim at `r_y ∈ F^{s+1}` with error `2 * (s + 1) / |F|`.
5. **Affine evaluation split (`affineEvalSplitStep`)**: prover sends `(m_A, m_B, m_C, v_w)`;
   verifier computes `pub̃(Fin.tail r_y)` directly from `x.io`, checks
   `e_y = (r 0 * m_A + r 1 * m_B + r 2 * m_C) * ((1 - r_y 0) * pub̃(Fin.tail r_y) + r_y 0 * v_w)`,
   and emits three `SparkStatement`s for `A, B, C` alongside `WitnessEvalClaim (Fin.tail r_y) v_w`.
6. **Three-way Spark verification (`sparkTripleClaimStep`)**: three sequential `sparkIOP`
   instances from `CslibFrontier.Crypto.Protocols.Spartan.Spark` verify `A.evalMLE r_x r_y = m_A`,
   `B.evalMLE r_x r_y = m_B`, and `C.evalMLE r_x r_y = m_C` with combined error
   `3 * (2 * (2^(s+1) + 2^k) + 3 * k) / |F|` whenever `2^k < ringChar F`.
7. **Single witness oracle query**: the verifier makes one query to `mleOracleInterface F s` at
   `Fin.tail r_y` and checks `w̃(Fin.tail r_y) = v_w`.

## Scope and model boundary

* **Witness oracle vs. cryptographic PCS**: the witness `w` is sent as an ideal multilinear
  polynomial oracle (`mleOracleInterface F s`, queried once at `Fin.tail r_y`), so straight-line
  extraction (`spartanSparkExtractor`) reads `w` directly from the PIOP transcript (`τ.1`).
  Compiling the witness oracle and Spark memory tables with a succinct cryptographic polynomial
  commitment scheme (e.g. Hyrax/DLOG or Ligero/BCS) to obtain a succinct argument with
  computational knowledge soundness remains tracked in
  `https://github.com/cslib-community/cslib-frontier/issues/13571`.
* **Spark subprotocol scope**: inherits `sparkIOP`'s `OracleInterface.full` memory-trace messages
  and the `2^k < ringChar F` characteristic condition from
  `CslibFrontier.Crypto.Protocols.Spartan.Spark`.
* **Not yet formalized**: zero-knowledge blinding (`HVZK`), Fiat–Shamir ROM compilation to a
  non-interactive SNARK, concrete prover/verifier asymptotic runtime bounds
  (`https://github.com/cslib-community/cslib-frontier/issues/5293`), and primary-source
  `register_result` registration (`#13571`).
* **Bibliography**: `[Setty2020]` metadata was checked via `references.bib` and the Springer LNCS
  DOI record; the full proceedings PDF was not locally inspected, so internal section or theorem
  numbers are not claimed.

## Main definitions

* `PubIdx`, `PubInput`, `pubVec`, `affineAssign`: constant-`1` public-input and witness assignment
  on `{0, 1}^{s+1}`.
* `SparseAffineR1CS`, `SparseAffineR1CS.toDense`, `SparseAffineR1CS.Sat`,
  `SparseAffineInstance`, `SparseAffineInstance.Sat`: sparse affine R1CS instances and relation.
* `mleOracleInterface`, `WitnessEvalClaim`, `EvalSplitMsg`: multilinear witness polynomial oracle
  interface and evaluation-split message.
* `evalSplitSpec`, `sparkTripleSpec`, `sparkTripleRbrError`, `spartanSparkBodySpec`,
  `spartanSparkSpec`, `spartanSparkIOP`, `spartanSparkVerifier`, `spartanSparkExtractor`,
  `spartanSparkRbrError`: the composed sparse affine Spartan+Spark polynomial IOP, verifier,
  straight-line extractor, and per-challenge error profile.

## Main results

* `eval_multilinearExtension_affineAssign`: exact public/witness split of `Z̃(r_y)`.
* `spartanSparkIOP_complete`: perfect completeness (`0` error) for `SparseAffineInstance.Sat`.
* `spartanSparkIOP_rbrKnowledgeSound`: round-by-round straight-line knowledge soundness
  (`Verifier.RbrKnowledgeSound`) under `2^k < ringChar F`.
* `spartanSparkIOP_knowledgeSound`, `spartanSparkIOP_knowledgeSound_le`: `ℝ≥0∞` and real-valued
  straight-line knowledge soundness bounds `(6*(s+1) + 1 + 3*(2*(2^(s+1) + 2^k) + 3*k)) / |F|`.
* `spartanSparkIOP_rbrSound`, `spartanSparkIOP_sound_le`: round-by-round and real-valued language
  soundness consequences for unsatisfiable affine instances.

## References

* S. Setty, *Spartan: Efficient and General-Purpose zkSNARKs Without Trusted Setup* ([Setty2020],
  CRYPTO 2020, doi:10.1007/978-3-030-56877-1_25).
-/

public section

namespace Cslib.Crypto.Protocols.Spartan

open MvPolynomial Cslib Cslib.BitString Cslib.Interactive Cslib.Interactive.Spec
open Cslib.Crypto.Protocols Cslib.Probability
open scoped BigOperators ENNReal

/-! ### Section 1: Affine Public-Input Assignment and Sparse Affine R1CS -/

section AffineR1CS

/-- Nonzero hypercube indices on `{0, 1}^s` carrying public inputs (index `0` is reserved for the
constant wire `1`). -/
abbrev PubIdx (s : ℕ) : Type := {b : Fin s → Bool // b ≠ fun _ => false}

/-- Public input vector for a dimension-`s` affine R1CS instance (assigning all `2^s - 1` public
wires other than the constant-`1` wire). -/
abbrev PubInput (F : Type) (s : ℕ) : Type := PubIdx s → F

/-- Public half of the affine assignment on `{0, 1}^s`: `1` at the all-`false` index and `io b`
elsewhere. -/
@[expose] def pubVec {F : Type} [One F] {s : ℕ} (io : PubInput F s) (b : Fin s → Bool) : F :=
  if h : b = fun _ => false then 1 else io ⟨b, h⟩

@[simp] theorem pubVec_false {F : Type} [One F] {s : ℕ} (io : PubInput F s) :
    pubVec io (fun _ => false) = 1 := by
  simp [pubVec]

@[simp] theorem pubVec_of_ne {F : Type} [One F] {s : ℕ} (io : PubInput F s) {b : Fin s → Bool}
    (hb : b ≠ fun _ => false) : pubVec io b = io ⟨b, hb⟩ := by
  simp [pubVec, hb]

/-- Full affine R1CS assignment `Z = (1, io, w)` on `{0, 1}^{s+1}`: leading bit `false` selects
`pubVec io` and leading bit `true` selects the secret witness `w`. -/
@[expose] def affineAssign {F : Type} [One F] {s : ℕ} (io : PubInput F s)
    (w : (Fin s → Bool) → F) (b : Fin (s + 1) → Bool) : F :=
  if b 0 then w (Fin.tail b) else pubVec io (Fin.tail b)

@[simp] theorem affineAssign_cons_false {F : Type} [One F] {s : ℕ} (io : PubInput F s)
    (w : (Fin s → Bool) → F) (b : Fin s → Bool) :
    affineAssign io w (Fin.cons false b) = pubVec io b := by
  simp [affineAssign]

@[simp] theorem affineAssign_cons_true {F : Type} [One F] {s : ℕ} (io : PubInput F s)
    (w : (Fin s → Bool) → F) (b : Fin s → Bool) :
    affineAssign io w (Fin.cons true b) = w b := by
  simp [affineAssign]

@[simp] theorem affineAssign_zero_eq_one {F : Type} [One F] {s : ℕ} (io : PubInput F s)
    (w : (Fin s → Bool) → F) :
    affineAssign io w (fun _ => false) = 1 := by
  change pubVec io (fun _ => false) = 1
  exact pubVec_false io

/-- Because the constant wire at `0` is fixed to `1`, `affineAssign io w` is never identically
zero over a nontrivial semiring. -/
theorem affineAssign_ne_zero {F : Type} [Semiring F] [Nontrivial F] {s : ℕ}
    (io : PubInput F s) (w : (Fin s → Bool) → F) :
    affineAssign io w ≠ 0 := by
  intro h0
  have h1 : affineAssign io w (fun _ => false) = 0 := congrFun h0 (fun _ => false)
  rw [affineAssign_zero_eq_one] at h1
  exact one_ne_zero h1

/-- Public/witness multilinear split: evaluating the multilinear extension of
`affineAssign io w` at `ry` combines the verifier-computable public MLE `pubVec io` and the
single witness oracle evaluation `w̃(Fin.tail ry)`. -/
theorem eval_multilinearExtension_affineAssign {F : Type} [CommRing F] {s : ℕ}
    (io : PubInput F s) (w : (Fin s → Bool) → F) (ry : Fin (s + 1) → F) :
    MvPolynomial.eval ry (multilinearExtension (affineAssign io w)) =
      (1 - ry 0) * MvPolynomial.eval (Fin.tail ry) (multilinearExtension (pubVec io)) +
        ry 0 * MvPolynomial.eval (Fin.tail ry) (multilinearExtension w) := by
  rw [eval_multilinearExtension_fin_succ]
  simp only [affineAssign_cons_false, affineAssign_cons_true]

/-- Sparse affine R1CS constraint system over `F`: three sparse `2^(s+1) × 2^(s+1)` matrices
`A, B, C` each with `2^k` stored entries. -/
structure SparseAffineR1CS (F : Type) (s k : ℕ) where
  /-- Left sparse constraint matrix `A`. -/
  A : SparseMatrix F (s + 1) k
  /-- Right sparse constraint matrix `B`. -/
  B : SparseMatrix F (s + 1) k
  /-- Output sparse constraint matrix `C`. -/
  C : SparseMatrix F (s + 1) k

/-- Dense `SpartanR1CS F (s + 1)` realized by a `SparseAffineR1CS F s k`. -/
@[expose] def SparseAffineR1CS.toDense {F : Type} [AddCommMonoid F] {s k : ℕ}
    (r1cs : SparseAffineR1CS F s k) : SpartanR1CS F (s + 1) where
  A := r1cs.A.toDense
  B := r1cs.B.toDense
  C := r1cs.C.toDense

/-- Affine R1CS satisfiability: `affineAssign io w` satisfies the dense R1CS realized by `r1cs`. -/
@[expose] def SparseAffineR1CS.Sat {F : Type} [CommRing F] {s k : ℕ}
    (r1cs : SparseAffineR1CS F s k) (io : PubInput F s) (w : (Fin s → Bool) → F) : Prop :=
  r1cs.toDense.Sat (affineAssign io w)

/-- Public statement for the sparse affine Spartan+Spark IOP: sparse R1CS matrices together with
public input `io`. -/
structure SparseAffineInstance (F : Type) (s k : ℕ) where
  /-- Sparse R1CS matrices `(A, B, C)`. -/
  r1cs : SparseAffineR1CS F s k
  /-- Public input assignment on nonzero public wires. -/
  io : PubInput F s

/-- Satisfiability relation of `SparseAffineInstance`: witness `w` satisfies `x.r1cs` on `x.io`. -/
@[expose] def SparseAffineInstance.Sat {F : Type} [CommRing F] {s k : ℕ}
    (x : SparseAffineInstance F s k) (w : (Fin s → Bool) → F) : Prop :=
  x.r1cs.Sat x.io w

private def SparseAffineR1CS.mat {F : Type} {s k : ℕ} (r1cs : SparseAffineR1CS F s k) :
    Fin 3 → SparseMatrix F (s + 1) k
  | ⟨0, _⟩ => r1cs.A
  | ⟨1, _⟩ => r1cs.B
  | ⟨2, _⟩ => r1cs.C

end AffineR1CS

/-! ### Section 2: Multilinear Witness Oracle Wrapper and Straight-Line Extraction -/

section WitnessOracle

/-- Polynomial evaluation oracle interface for a multilinear polynomial `w̃` represented by its
Boolean-hypercube table `w : (Fin s → Bool) → F`. The verifier can only query evaluations
`eval r (multilinearExtension w)` at points `r : Fin s → F`. -/
@[expose] noncomputable def mleOracleInterface (F : Type) [CommRing F] (s : ℕ) :
    OracleInterface ((Fin s → Bool) → F) where
  Query := Fin s → F
  Response _ := F
  answer w r := MvPolynomial.eval r (multilinearExtension w)

/-- Single evaluation claim against the witness oracle `w̃`: `w̃(point) = val`. -/
structure WitnessEvalClaim (F : Type) (s : ℕ) where
  /-- Evaluation point `r_w ∈ F^s`. -/
  point : Fin s → F
  /-- Claimed value `v_w ∈ F`. -/
  val : F

variable {F : Type} [CommRing F] {s : ℕ} {bodySpec : Spec} {Stmt : Type}

private noncomputable def liftBodyDecision {α : Type}
    (p : OracleComp (OracleSpec.empty ⊕ₒ msgSpec bodySpec) α) :
    OracleComp
      (OracleSpec.empty ⊕ₒ
        msgSpec (.prover ((Fin s → Bool) → F) (mleOracleInterface F s) :: bodySpec)) α :=
  OracleComp.interpret
    (OracleComp.sumHandler
      (fun q => OracleComp.query
        (spec := OracleSpec.empty ⊕ₒ
          msgSpec (.prover ((Fin s → Bool) → F) (mleOracleInterface F s) :: bodySpec)) (.inl q))
      (fun q => OracleComp.query
        (spec := OracleSpec.empty ⊕ₒ
          msgSpec (.prover ((Fin s → Bool) → F) (mleOracleInterface F s) :: bodySpec))
        (.inr (.inr q))))
    p

private theorem interpret_liftBodyDecision {α : Type}
    (w : (Fin s → Bool) → F) (τ : Transcript bodySpec)
    (p : OracleComp (OracleSpec.empty ⊕ₒ msgSpec bodySpec) α) :
    OracleComp.interpret (m := Id)
        (OracleComp.sumHandler (m := Id) (fun e : Empty => e.elim)
          (Transcript.answer (.prover ((Fin s → Bool) → F) (mleOracleInterface F s) :: bodySpec)
            (w, τ)))
        (liftBodyDecision (F := F) (s := s) p) =
      OracleComp.interpret (m := Id)
        (OracleComp.sumHandler (m := Id) (fun e : Empty => e.elim) (Transcript.answer bodySpec τ))
        p := by
  refine (OracleComp.interpret_interpret (m := Id) _ _ _).trans ?_
  refine congrArg (OracleComp.interpret · p) (funext fun q => ?_)
  rcases q with e | _
  · exact e.elim
  · rfl

private noncomputable def withWitnessOracleVerifier [DecidableEq F]
    (bodyV : Verifier OracleSpec.empty bodySpec Stmt (WitnessEvalClaim F s)) :
    Verifier OracleSpec.empty
      (.prover ((Fin s → Bool) → F) (mleOracleInterface F s) :: bodySpec) Stmt Unit where
  samplers := bodyV.samplers
  decide x c := do
    match ← liftBodyDecision (F := F) (s := s) (bodyV.decide x c) with
    | none => return none
    | some cl =>
      let evalW : F ← OracleComp.query
        (spec := OracleSpec.empty ⊕ₒ
          msgSpec (.prover ((Fin s → Bool) → F) (mleOracleInterface F s) :: bodySpec))
        (.inr (.inl cl.point))
      return if evalW = cl.val then some () else none

private theorem outputOn_withWitnessOracleVerifier [DecidableEq F]
    (bodyV : Verifier OracleSpec.empty bodySpec Stmt (WitnessEvalClaim F s))
    (x : Stmt) (w : (Fin s → Bool) → F) (τ : Transcript bodySpec) :
    (withWitnessOracleVerifier bodyV).outputOn x (w, τ) =
      match bodyV.outputOn x τ with
      | none => none
      | some cl =>
        if MvPolynomial.eval cl.point (multilinearExtension w) = cl.val then some () else none := by
  change OracleComp.interpret (m := Id) _ ((withWitnessOracleVerifier bodyV).decide x _) = _
  simp only [withWitnessOracleVerifier]
  refine (OracleComp.interpret_bind (m := Id) _ _ _).trans ?_
  rw [interpret_liftBodyDecision]
  have hdef : OracleComp.interpret (m := Id)
        (OracleComp.sumHandler (m := Id) (fun e : Empty => e.elim) (Transcript.answer bodySpec τ))
        (bodyV.decide x (Transcript.challenges bodySpec τ)) = bodyV.outputOn x τ := rfl
  change OracleComp.interpret (m := Id) _
      (match OracleComp.interpret (m := Id)
          (OracleComp.sumHandler (m := Id) (fun e : Empty => e.elim) (Transcript.answer bodySpec τ))
          (bodyV.decide x (Transcript.challenges bodySpec τ)) with
        | none => pure none
        | some cl => do
          let evalW : F ← OracleComp.query
            (spec := OracleSpec.empty ⊕ₒ
              msgSpec (.prover ((Fin s → Bool) → F) (mleOracleInterface F s) :: bodySpec))
            (.inr (.inl cl.point))
          pure (if evalW = cl.val then some () else none)) = _
  rw [hdef]
  cases bodyV.outputOn x τ with
  | none => rfl
  | some cl =>
    exact (OracleComp.interpret_bind (m := Id) _ _ _).trans rfl

private noncomputable def withWitnessOracle [DecidableEq F]
    (bodyR : ((Fin s → Bool) → F) →
      Reduction OracleSpec.empty OracleSpec.empty bodySpec Stmt Unit (WitnessEvalClaim F s) Unit)
    (bodyV : Verifier OracleSpec.empty bodySpec Stmt (WitnessEvalClaim F s)) :
    Reduction OracleSpec.empty OracleSpec.empty
      (.prover ((Fin s → Bool) → F) (mleOracleInterface F s) :: bodySpec)
      Stmt ((Fin s → Bool) → F) Unit Unit where
  prover x w :=
    pure (show ProbOracleComp OracleSpec.empty
        (((Fin s → Bool) → F) ×
          ProverStrategy (ProbOracleComp OracleSpec.empty) bodySpec (Unit × Unit)) from do
      let st ← (bodyR w).prover x ()
      let st' ← ProverStrategy.bindLeaf bodySpec st fun _ _ => pure ((), ())
      return (w, st'))
  verifier := withWitnessOracleVerifier bodyV

private theorem withWitnessOracle_complete [DecidableEq F]
    (bodyR : ((Fin s → Bool) → F) →
      Reduction OracleSpec.empty OracleSpec.empty bodySpec Stmt Unit (WitnessEvalClaim F s) Unit)
    (bodyV : Verifier OracleSpec.empty bodySpec Stmt (WitnessEvalClaim F s))
    (hV : ∀ w, (bodyR w).verifier = bodyV)
    (rel : Stmt → ((Fin s → Bool) → F) → Prop)
    (hComp : ∀ w, (bodyR w).Complete World.plain (fun x _ => rel x w)
      (fun cl _ => MvPolynomial.eval cl.point (multilinearExtension w) = cl.val) 0) :
    (withWitnessOracle bodyR bodyV).Complete World.plain rel Accept 0 := by
  intro x w hxw
  have hlaw :
      plainLaw ((withWitnessOracle bodyR bodyV).prover x w >>=
          runStrategy (.prover ((Fin s → Bool) → F) (mleOracleInterface F s) :: bodySpec)
            bodyV.samplers) =
        (plainLaw ((bodyR w).prover x () >>= runStrategy bodySpec (bodyR w).verifier.samplers)).map
          fun r => ((w, r.1), ((), ())) := by
    rw [hV w]
    simp only [withWitnessOracle, runStrategy, plainLaw_bind, plainLaw_pure, PMF.pure_bind,
      PMF.bind_bind, PMF.map_bind]
    congr 1
    funext st
    rw [← PMF.bind_bind, ← plainLaw_bind, plainLaw_bindLeaf_pure_run]
    simp only [PMF.map, PMF.bind_bind, Function.comp_apply, PMF.pure_bind]
    rfl
  have hbody := hComp w x () hxw
  rw [Reduction.run, World.plain_eval_execute, PMF.toOuterMeasure_map_apply] at hbody ⊢
  change (plainLaw ((withWitnessOracle bodyR bodyV).prover x w >>=
      runStrategy _ bodyV.samplers)).toOuterMeasure _ ≤ 0
  rw [hlaw, PMF.toOuterMeasure_map_apply]
  refine le_trans (MeasureTheory.OuterMeasure.mono _ ?_) hbody
  rintro r hr ⟨hout, heval⟩
  dsimp only at hout heval
  rw [hV w] at hout
  apply hr
  refine ⟨?_, trivial⟩
  change (withWitnessOracleVerifier bodyV).outputOn x (w, r.1) = some ()
  rw [outputOn_withWitnessOracleVerifier, hout]
  dsimp only
  rw [ite_eq_left heval]

private theorem withWitnessOracle_rbrKnowledgeSound [DecidableEq F]
    (bodyV : Verifier OracleSpec.empty bodySpec Stmt (WitnessEvalClaim F s))
    (rel : Stmt → ((Fin s → Bool) → F) → Prop)
    {ε : PerChallenge (fun _ => ℝ≥0∞) bodySpec}
    (hRbr : ∀ w, bodyV.RbrSound {x | rel x w}
      {cl | MvPolynomial.eval cl.point (multilinearExtension w) = cl.val} ε) :
    (withWitnessOracleVerifier bodyV).RbrKnowledgeSound rel Accept (fun _ τ _ => τ.1) ε := by
  choose S hinit hround using hRbr
  unfold Verifier.RbrKnowledgeSound
  refine ⟨fun x p => match p with
      | none => False
      | some (w, pb) => ¬ rel x w ∧ S w x pb,
    fun _ => not_false, fun x => ⟨fun _ w ⟨hnrel, hS⟩ => hinit w x hnrel hS, fun w => ?_⟩⟩
  by_cases hrel : rel x w
  · refine RbrFrom.congr (fun _ => by simp [hrel]) (fun τ => ?_)
      (rbrFrom_false bodySpec bodyV.samplers ε)
    exact ⟨False.elim, fun ⟨_, _, _, _, hnot⟩ => hnot hrel⟩
  · refine RbrFrom.congr (fun _ => by simp [hrel]) (fun _ => Iff.rfl)
      (RbrFrom.mono_wins ?_ (hround w x))
    rintro τ ⟨_, _, hout, _, _⟩
    rw [outputOn_withWitnessOracleVerifier] at hout
    cases hb : bodyV.outputOn x τ with
    | none =>
      rw [hb] at hout
      cases hout
    | some cl =>
      rw [hb] at hout
      dsimp only at hout
      split_ifs at hout with heval
      exact ⟨cl, heval, rfl⟩

end WitnessOracle

/-! ### Section 3: Sparse Affine Sumcheck Polynomials and Stage Identities -/

section AffinePolynomials

variable {F : Type} [CommRing F] {s k : ℕ}

private structure AffineOuterParam (F : Type) (s k : ℕ) where
  inst : SparseAffineInstance F s k
  tau : Fin (s + 1) → F

private structure AffineInnerParam (F : Type) (s k : ℕ) where
  inst : SparseAffineInstance F s k
  rx : Fin (s + 1) → F
  r : Fin 3 → F

private def affineResid (x : SparseAffineInstance F s k) (w : (Fin s → Bool) → F)
    (b : Fin (s + 1) → Bool) : F :=
  let Z := affineAssign x.io w
  matVec x.r1cs.A.toDense Z b * matVec x.r1cs.B.toDense Z b - matVec x.r1cs.C.toDense Z b

private lemma sat_iff_affineResid_eq_zero (x : SparseAffineInstance F s k)
    (w : (Fin s → Bool) → F) :
    x.Sat w ↔ ∀ b : Fin (s + 1) → Bool, affineResid x w b = 0 := by
  simp only [SparseAffineInstance.Sat, SparseAffineR1CS.Sat, SparseAffineR1CS.toDense,
    SpartanR1CS.Sat, affineResid, sub_eq_zero]

private noncomputable def sparsePartialMLE (M : SparseMatrix F (s + 1) k)
    (rx : Fin (s + 1) → F) : MvPolynomial (Fin (s + 1)) F :=
  multilinearExtension fun y =>
    MvPolynomial.eval rx (multilinearExtension fun x => M.toDense x y)

private lemma eval_sparsePartialMLE (M : SparseMatrix F (s + 1) k) (rx ry : Fin (s + 1) → F) :
    MvPolynomial.eval ry (sparsePartialMLE M rx) = M.evalMLE rx ry :=
  rfl

private lemma sum_sparsePartialMLE_mul_mle (M : SparseMatrix F (s + 1) k)
    (Z : (Fin (s + 1) → Bool) → F) (rx : Fin (s + 1) → F) :
    ∑ y : Fin (s + 1) → Bool,
        MvPolynomial.eval (bitPoint (R := F) y)
          (sparsePartialMLE M rx * multilinearExtension Z) =
      MvPolynomial.eval rx (multilinearExtension (matVec M.toDense Z)) := by
  simp only [map_mul, sparsePartialMLE, eval_multilinearExtension]
  simp only [eval_multilinearExtension_eq_sum, matVec]
  calc ∑ y : Fin (s + 1) → Bool,
        (∑ x : Fin (s + 1) → Bool, M.toDense x y * MvPolynomial.eval rx (indicatorPoly x)) * Z y
      = ∑ y : Fin (s + 1) → Bool, ∑ x : Fin (s + 1) → Bool,
          M.toDense x y * Z y * MvPolynomial.eval rx (indicatorPoly x) := by
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun x _ => by ring
    _ = ∑ x : Fin (s + 1) → Bool, ∑ y : Fin (s + 1) → Bool,
          M.toDense x y * Z y * MvPolynomial.eval rx (indicatorPoly x) := Finset.sum_comm
    _ = ∑ x : Fin (s + 1) → Bool,
          (∑ y : Fin (s + 1) → Bool, M.toDense x y * Z y) *
            MvPolynomial.eval rx (indicatorPoly x) := by
        exact Finset.sum_congr rfl fun x _ => (Finset.sum_mul _ _ _).symm

private noncomputable def affineOuterPoly (w : (Fin s → Bool) → F)
    (θ : AffineOuterParam F s k) : MvPolynomial (Fin (s + 1)) F :=
  let Z := affineAssign θ.inst.io w
  eqPoly θ.tau *
    (multilinearExtension (matVec θ.inst.r1cs.A.toDense Z) *
      multilinearExtension (matVec θ.inst.r1cs.B.toDense Z) -
      multilinearExtension (matVec θ.inst.r1cs.C.toDense Z))

private lemma degreeOf_affineOuterPoly_le (w : (Fin s → Bool) → F)
    (θ : AffineOuterParam F s k) (i : Fin (s + 1)) :
    (affineOuterPoly w θ).degreeOf i ≤ 3 := by
  have heq := degreeOf_eqPoly_le_one θ.tau i
  have hA := degreeOf_multilinearExtension_le_one
    (matVec θ.inst.r1cs.A.toDense (affineAssign θ.inst.io w)) i
  have hB := degreeOf_multilinearExtension_le_one
    (matVec θ.inst.r1cs.B.toDense (affineAssign θ.inst.io w)) i
  have hC := degreeOf_multilinearExtension_le_one
    (matVec θ.inst.r1cs.C.toDense (affineAssign θ.inst.io w)) i
  have hAB : (multilinearExtension (matVec θ.inst.r1cs.A.toDense (affineAssign θ.inst.io w)) *
      multilinearExtension (matVec θ.inst.r1cs.B.toDense (affineAssign θ.inst.io w))).degreeOf i ≤
      2 := (degreeOf_mul_le i _ _).trans (by omega)
  have hsub : (multilinearExtension (matVec θ.inst.r1cs.A.toDense (affineAssign θ.inst.io w)) *
      multilinearExtension (matVec θ.inst.r1cs.B.toDense (affineAssign θ.inst.io w)) -
      multilinearExtension (matVec θ.inst.r1cs.C.toDense (affineAssign θ.inst.io w))).degreeOf i ≤
      2 := (degreeOf_sub_le i _ _).trans (max_le hAB (by omega))
  exact (degreeOf_mul_le i _ _).trans (by omega)

private lemma sum_eval_affineOuterPoly (w : (Fin s → Bool) → F) (θ : AffineOuterParam F s k) :
    ∑ b : Fin (s + 1) → Bool,
        MvPolynomial.eval (bitPoint (R := F) b) (affineOuterPoly w θ) =
      MvPolynomial.eval θ.tau (multilinearExtension (affineResid θ.inst w)) := by
  rw [eval_multilinearExtension_eq_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [affineOuterPoly, map_mul, map_sub, eval_multilinearExtension, eval_eqPoly_bitPoint,
    affineResid, mul_comm]

private noncomputable def affineInnerPoly (w : (Fin s → Bool) → F)
    (θ : AffineInnerParam F s k) : MvPolynomial (Fin (s + 1)) F :=
  (C (θ.r 0) * sparsePartialMLE θ.inst.r1cs.A θ.rx +
    C (θ.r 1) * sparsePartialMLE θ.inst.r1cs.B θ.rx +
    C (θ.r 2) * sparsePartialMLE θ.inst.r1cs.C θ.rx) *
    multilinearExtension (affineAssign θ.inst.io w)

private lemma degreeOf_affineInnerPoly_le (w : (Fin s → Bool) → F)
    (θ : AffineInnerParam F s k) (i : Fin (s + 1)) :
    (affineInnerPoly w θ).degreeOf i ≤ 2 := by
  have hA : (C (θ.r 0) * sparsePartialMLE θ.inst.r1cs.A θ.rx).degreeOf i ≤ 1 :=
    (degreeOf_C_mul_le _ _ _).trans (degreeOf_multilinearExtension_le_one _ i)
  have hB : (C (θ.r 1) * sparsePartialMLE θ.inst.r1cs.B θ.rx).degreeOf i ≤ 1 :=
    (degreeOf_C_mul_le _ _ _).trans (degreeOf_multilinearExtension_le_one _ i)
  have hC : (C (θ.r 2) * sparsePartialMLE θ.inst.r1cs.C θ.rx).degreeOf i ≤ 1 :=
    (degreeOf_C_mul_le _ _ _).trans (degreeOf_multilinearExtension_le_one _ i)
  have hlin : (C (θ.r 0) * sparsePartialMLE θ.inst.r1cs.A θ.rx +
      C (θ.r 1) * sparsePartialMLE θ.inst.r1cs.B θ.rx +
      C (θ.r 2) * sparsePartialMLE θ.inst.r1cs.C θ.rx).degreeOf i ≤ 1 :=
    (degreeOf_add_le i _ _).trans (max_le ((degreeOf_add_le i _ _).trans (max_le hA hB)) hC)
  have hZ := degreeOf_multilinearExtension_le_one (affineAssign θ.inst.io w) i
  exact (degreeOf_mul_le i _ _).trans (by omega)

private lemma sum_eval_affineInnerPoly (w : (Fin s → Bool) → F) (θ : AffineInnerParam F s k) :
    ∑ y : Fin (s + 1) → Bool,
        MvPolynomial.eval (bitPoint (R := F) y) (affineInnerPoly w θ) =
      ∑ i : Fin 3, θ.r i *
        MvPolynomial.eval θ.rx
          (multilinearExtension
            (matVec (θ.inst.r1cs.mat i).toDense (affineAssign θ.inst.io w))) := by
  let Z := affineAssign θ.inst.io w
  have hexp (y : Fin (s + 1) → Bool) :
      MvPolynomial.eval (bitPoint (R := F) y) (affineInnerPoly w θ) =
        θ.r 0 * MvPolynomial.eval (bitPoint (R := F) y)
            (sparsePartialMLE θ.inst.r1cs.A θ.rx * multilinearExtension Z) +
        θ.r 1 * MvPolynomial.eval (bitPoint (R := F) y)
            (sparsePartialMLE θ.inst.r1cs.B θ.rx * multilinearExtension Z) +
        θ.r 2 * MvPolynomial.eval (bitPoint (R := F) y)
            (sparsePartialMLE θ.inst.r1cs.C θ.rx * multilinearExtension Z) := by
    simp only [affineInnerPoly, Z, map_mul, map_add, eval_C]
    ring
  simp only [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, sum_sparsePartialMLE_mul_mle,
    Fin.sum_univ_three, SparseAffineR1CS.mat, Z]

end AffinePolynomials

/-! ### Section 4: The 6-Stage Body Reduction and Full Composed Spartan+Spark IOP -/

section SpartanSparkIOP

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {s k : ℕ}

private abbrev AffineOuterStart (F : Type) (s k : ℕ) : Type :=
  Σ _ : AffineOuterParam F s k, Sumcheck.Claim F 0

private abbrev AffineOuterEnd (F : Type) (s k : ℕ) : Type :=
  Σ _ : AffineOuterParam F s k, Sumcheck.Claim F (s + 1)

private abbrev AffineInnerStart (F : Type) (s k : ℕ) : Type :=
  Σ _ : AffineInnerParam F s k, Sumcheck.Claim F 0

private abbrev AffineInnerEnd (F : Type) (s k : ℕ) : Type :=
  Σ _ : AffineInnerParam F s k, Sumcheck.Claim F (s + 1)

private def affineOuterStartLang (w : (Fin s → Bool) → F) : Set (AffineOuterStart F s k) :=
  {x | x.2 ∈ language (Sumcheck.rel (affineOuterPoly w x.1) 0)}

private def affineOuterEndLang (w : (Fin s → Bool) → F) : Set (AffineOuterEnd F s k) :=
  {x | x.2 ∈ language (Sumcheck.rel (affineOuterPoly w x.1) (s + 1))}

private def affineInnerStartLang (w : (Fin s → Bool) → F) : Set (AffineInnerStart F s k) :=
  {x | x.2 ∈ language (Sumcheck.rel (affineInnerPoly w x.1) 0)}

private def affineInnerEndLang (w : (Fin s → Bool) → F) : Set (AffineInnerEnd F s k) :=
  {x | x.2 ∈ language (Sumcheck.rel (affineInnerPoly w x.1) (s + 1))}

/-! #### Stage 1: Outer `τ`-sampling -/

private noncomputable def affineTauStep (F : Type) [Field F] [Fintype F] (s k : ℕ) :
    Reduction OracleSpec.empty OracleSpec.empty (tauSpec F (s + 1))
      (SparseAffineInstance F s k) Unit (AffineOuterStart F s k) Unit where
  prover x _ :=
    pure (show (Fin (s + 1) → F) → ProbOracleComp OracleSpec.empty (AffineOuterStart F s k × Unit)
      from fun τ => pure (⟨⟨x, τ⟩, ⟨Fin.elim0, 0⟩⟩, ()))
  verifier :=
    { samplers := (ProbComp.uniform (Fin (s + 1) → F), ())
      decide := fun x c => pure (some ⟨⟨x, c.1⟩, ⟨Fin.elim0, 0⟩⟩) }

omit [DecidableEq F] in
private theorem affineTauStep_complete (w : (Fin s → Bool) → F) :
    (affineTauStep F s k).Complete World.plain (fun x _ => x.Sat w)
      (fun y _ => y ∈ affineOuterStartLang w) 0 := by
  intro x _ hSat
  rw [Reduction.run, World.plain_eval_execute, PMF.toOuterMeasure_map_apply]
  simp only [affineTauStep, runStrategy, plainLaw_bind, plainLaw_pure, plainLaw_sample,
    PMF.pure_bind, PMF.toOuterMeasure_bind_apply]
  refine Probability.PMF.tsum_mul_le_of_forall_le _ fun τ => le_of_eq <|
    (PMF.toOuterMeasure_pure_apply _ _).trans <| ite_eq_right fun h => h ⟨rfl, ⟨(), ?_⟩⟩
  change Sumcheck.partialSum (affineOuterPoly w ⟨x, τ⟩) Fin.elim0 = 0
  rw [Sumcheck.partialSum_zero_eq_sum, sum_eval_affineOuterPoly]
  have hzero : ∀ b : Fin (s + 1) → Bool, affineResid x w b = 0 :=
    (sat_iff_affineResid_eq_zero x w).mp hSat
  simp [multilinearExtension, hzero]

omit [DecidableEq F] in
private theorem affineTauStep_rbrSound (w : (Fin s → Bool) → F) :
    (affineTauStep F s k).verifier.RbrSound {x | x.Sat w} (affineOuterStartLang w)
      (((s + 1 : ℕ) : ℝ≥0∞) / Fintype.card F, ()) := by
  refine ⟨fun x p => match p with
      | none => x.Sat w
      | some (τ, _) => Sumcheck.partialSum (affineOuterPoly w ⟨x, τ⟩) Fin.elim0 = 0,
    fun _ hx h => hx h, fun x => ⟨fun hUnsat => ?_, fun τ hS ⟨y, ⟨_, hy⟩, hout⟩ => ?_⟩⟩
  · have hne : multilinearExtension (affineResid x w) ≠ 0 := fun h0 =>
      hUnsat ((sat_iff_affineResid_eq_zero x w).mpr fun b => by
        simpa only [eval_multilinearExtension, map_zero] using
          congrArg (MvPolynomial.eval (bitPoint (R := F) b)) h0)
    have hset :
        {τ : Fin (s + 1) → F | Sumcheck.partialSum (affineOuterPoly w ⟨x, τ⟩) Fin.elim0 = 0} =
        {τ : Fin (s + 1) → F | MvPolynomial.eval τ (multilinearExtension (affineResid x w)) = 0} :=
      Set.ext fun τ => by
        simp only [Set.mem_ofPred_eq, Sumcheck.partialSum_zero_eq_sum, sum_eval_affineOuterPoly]
    rw [hset]
    exact Sumcheck.toOuterMeasure_eval_eq_zero_le hne
      ((totalDegree_multilinearExtension_le _).trans_eq (Fintype.card_fin (s + 1)))
  · obtain rfl := Option.some.inj hout
    exact hS hy

/-! #### Stage 3: Outer-to-inner claim check and random linear fold -/

private abbrev affineFoldAccepts (x : AffineOuterEnd F s k) (v : Fin 3 → F) : Prop :=
  x.2.value = MvPolynomial.eval x.2.challenges (eqPoly x.1.tau) * (v 0 * v 1 - v 2)

private noncomputable def affineHonestMatEvals (x : SparseAffineInstance F s k)
    (w : (Fin s → Bool) → F) (rx : Fin (s + 1) → F) (i : Fin 3) : F :=
  MvPolynomial.eval rx
    (multilinearExtension (matVec (x.r1cs.mat i).toDense (affineAssign x.io w)))

private noncomputable def affineInnerFoldVerifier (F : Type) [Field F] [Fintype F]
    [DecidableEq F] (s k : ℕ) :
    Verifier OracleSpec.empty (innerFoldSpec F)
      (AffineOuterEnd F s k) (AffineInnerStart F s k) where
  samplers := (ProbComp.uniform (Fin 3 → F), ())
  decide x c := do
    let v ← OracleComp.query
      (spec := OracleSpec.empty ⊕ₒ msgSpec (innerFoldSpec F)) (.inr (.inl ()))
    return if affineFoldAccepts x v
      then some ⟨⟨x.1.inst, x.2.challenges, c.1⟩, ⟨Fin.elim0, ∑ i : Fin 3, c.1 i * v i⟩⟩
      else none

private noncomputable def affineInnerFoldStep (w : (Fin s → Bool) → F) :
    Reduction OracleSpec.empty OracleSpec.empty (innerFoldSpec F)
      (AffineOuterEnd F s k) Unit (AffineInnerStart F s k) Unit where
  prover x _ :=
    let v := affineHonestMatEvals x.1.inst w x.2.challenges
    pure (show ProbOracleComp OracleSpec.empty
        ((Fin 3 → F) × ((Fin 3 → F) → ProbOracleComp OracleSpec.empty _)) from
      pure (v, fun r =>
        pure (⟨⟨x.1.inst, x.2.challenges, r⟩, ⟨Fin.elim0, ∑ i : Fin 3, r i * v i⟩⟩, ())))
  verifier := affineInnerFoldVerifier F s k

private theorem affineInnerFoldStep_complete (w : (Fin s → Bool) → F) :
    (affineInnerFoldStep (F := F) (s := s) (k := k) w).Complete World.plain
      (fun x _ => x ∈ affineOuterEndLang w) (fun y _ => y ∈ affineInnerStartLang w) 0 := by
  intro x _ hx
  obtain ⟨_, hx'⟩ := hx
  rw [Sumcheck.rel, Sumcheck.partialSum_self] at hx'
  have hacc : affineFoldAccepts x (affineHonestMatEvals x.1.inst w x.2.challenges) := by
    rw [affineFoldAccepts, ← hx']
    simp only [affineOuterPoly, affineHonestMatEvals, SparseAffineR1CS.mat, map_mul, map_sub]
  rw [Reduction.run, World.plain_eval_execute, PMF.toOuterMeasure_map_apply]
  simp only [affineInnerFoldStep, affineInnerFoldVerifier, runStrategy, plainLaw_bind,
    plainLaw_pure, plainLaw_sample, PMF.pure_bind, PMF.bind_bind, PMF.toOuterMeasure_bind_apply]
  refine Probability.PMF.tsum_mul_le_of_forall_le _ fun r => le_of_eq <|
    (PMF.toOuterMeasure_pure_apply _ _).trans <|
      ite_eq_right fun h => h ⟨ite_eq_left hacc, ⟨(), ?_⟩⟩
  change Sumcheck.partialSum (affineInnerPoly w ⟨x.1.inst, x.2.challenges, r⟩) Fin.elim0 =
    ∑ i : Fin 3, r i * affineHonestMatEvals x.1.inst w x.2.challenges i
  rw [Sumcheck.partialSum_zero_eq_sum, sum_eval_affineInnerPoly]
  rfl

private theorem affineInnerFoldStep_rbrSound (w : (Fin s → Bool) → F) :
    (affineInnerFoldVerifier F s k).RbrSound
      (affineOuterEndLang w) (affineInnerStartLang w) (1 / (Fintype.card F : ℝ≥0∞), ()) := by
  refine ⟨fun x p => match p with
      | none => x ∈ affineOuterEndLang w
      | some (v, none) =>
          affineFoldAccepts x v ∧
          ∀ i : Fin 3, affineHonestMatEvals x.1.inst w x.2.challenges i = v i
      | some (v, some (r, _)) =>
          affineFoldAccepts x v ∧
          ∑ i : Fin 3, r i * affineHonestMatEvals x.1.inst w x.2.challenges i =
            ∑ i : Fin 3, r i * v i,
    fun _ hx h => hx h, fun x => ⟨fun hS v ⟨hacc, hveq⟩ => ?_, fun v => ⟨fun hS => ?_,
      fun r hS ⟨y, ⟨_, hy⟩, hout⟩ => ?_⟩⟩⟩
  · apply hS
    refine ⟨(), ?_⟩
    rw [Sumcheck.rel, Sumcheck.partialSum_self, hacc]
    simp only [affineOuterPoly, map_mul, map_sub, ← hveq 0, ← hveq 1, ← hveq 2,
      affineHonestMatEvals, SparseAffineR1CS.mat]
  · change (ProbComp.eval (ProbComp.uniform (Fin 3 → F))).toOuterMeasure
        {r | affineFoldAccepts x v ∧
          ∑ i : Fin 3, r i * affineHonestMatEvals x.1.inst w x.2.challenges i =
            ∑ i : Fin 3, r i * v i} ≤
      1 / (Fintype.card F : ℝ≥0∞)
    by_cases hacc : affineFoldAccepts x v
    · obtain ⟨i₀, hi₀⟩ := not_forall.mp fun hall => hS ⟨hacc, hall⟩
      have hset : {r : Fin 3 → F | affineFoldAccepts x v ∧
            ∑ i : Fin 3, r i * affineHonestMatEvals x.1.inst w x.2.challenges i =
              ∑ i : Fin 3, r i * v i} =
          {r : Fin 3 → F |
            ∑ i : Fin 3, r i * affineHonestMatEvals x.1.inst w x.2.challenges i =
              ∑ i : Fin 3, r i * v i} :=
        Set.ext fun _ => ⟨fun h => h.2, fun h => ⟨hacc, h⟩⟩
      rw [hset, ProbComp.eval_uniform]
      exact le_of_eq (toOuterMeasure_batchEval_eq
        (eval := fun (p : MvPolynomial (Fin (s + 1)) F) z => MvPolynomial.eval z p)
        (fun i : Fin 3 =>
          multilinearExtension (matVec (x.1.inst.r1cs.mat i).toDense (affineAssign x.1.inst.io w)))
        x.2.challenges v hi₀)
    · have hempty : {r : Fin 3 → F | affineFoldAccepts x v ∧
            ∑ i : Fin 3, r i * affineHonestMatEvals x.1.inst w x.2.challenges i =
              ∑ i : Fin 3, r i * v i} = ∅ := Set.ext fun _ => ⟨fun h => hacc h.1, False.elim⟩
      simp [hempty]
  · change (if affineFoldAccepts x v
      then some ⟨⟨x.1.inst, x.2.challenges, r⟩, ⟨Fin.elim0, ∑ i : Fin 3, r i * v i⟩⟩ else none) =
      some y at hout
    split_ifs at hout with hacc
    obtain rfl := Option.some.inj hout
    change Sumcheck.partialSum (affineInnerPoly w ⟨x.1.inst, x.2.challenges, r⟩) Fin.elim0 =
      ∑ i : Fin 3, r i * v i at hy
    rw [Sumcheck.partialSum_zero_eq_sum, sum_eval_affineInnerPoly] at hy
    exact hS ⟨hacc, hy⟩

/-! #### Stage 5: Affine Evaluation Split to Witness Oracle + Three Spark Statements -/

/-- Stage-5 prover message: claimed sparse matrix MLE evaluations `(valA, valB, valC)` at
`(r_x, r_y)` and claimed witness MLE evaluation `valW = w̃(Fin.tail r_y)`. -/
structure EvalSplitMsg (F : Type) where
  /-- Claimed value `A.evalMLE r_x r_y`. -/
  valA : F
  /-- Claimed value `B.evalMLE r_x r_y`. -/
  valB : F
  /-- Claimed value `C.evalMLE r_x r_y`. -/
  valC : F
  /-- Claimed witness evaluation `w̃(Fin.tail r_y)`. -/
  valW : F

/-- Round specification for Stage 5: prover sends `EvalSplitMsg F`. -/
abbrev evalSplitSpec (F : Type) : Spec :=
  [.prover (EvalSplitMsg F) (OracleInterface.full (EvalSplitMsg F))]

private abbrev SparkTripleStmt (F : Type) (s k : ℕ) : Type :=
  SparkStatement F (s + 1) k × (SparkStatement F (s + 1) k × SparkStatement F (s + 1) k)

private abbrev SplitOut (F : Type) (s k : ℕ) : Type :=
  WitnessEvalClaim F s × SparkTripleStmt F s k

private def splitOutLang (w : (Fin s → Bool) → F) : Set (SplitOut F s k) :=
  {out | let ⟨cl, ⟨stA, stB, stC⟩⟩ := out
    MvPolynomial.eval cl.point (multilinearExtension w) = cl.val ∧
      stA.Holds ∧ stB.Holds ∧ stC.Holds}

private noncomputable abbrev evalSplitCheck (x : AffineInnerEnd F s k)
    (msg : EvalSplitMsg F) : Prop :=
  let ry := x.2.challenges
  let pubEval := MvPolynomial.eval (Fin.tail ry) (multilinearExtension (pubVec x.1.inst.io))
  let zEval := (1 - ry 0) * pubEval + ry 0 * msg.valW
  x.2.value = (x.1.r 0 * msg.valA + x.1.r 1 * msg.valB + x.1.r 2 * msg.valC) * zEval

private noncomputable def mkSplitOut (x : AffineInnerEnd F s k) (msg : EvalSplitMsg F) :
    SplitOut F s k :=
  (⟨Fin.tail x.2.challenges, msg.valW⟩,
   (⟨x.1.inst.r1cs.A, x.1.rx, x.2.challenges, msg.valA⟩,
    ⟨x.1.inst.r1cs.B, x.1.rx, x.2.challenges, msg.valB⟩,
    ⟨x.1.inst.r1cs.C, x.1.rx, x.2.challenges, msg.valC⟩))

private noncomputable def affineEvalSplitVerifier (F : Type) [Field F] [DecidableEq F] (s k : ℕ) :
    Verifier OracleSpec.empty (evalSplitSpec F) (AffineInnerEnd F s k) (SplitOut F s k) where
  samplers := ()
  decide x _ := do
    let msg ← OracleComp.query (spec := OracleSpec.empty ⊕ₒ msgSpec (evalSplitSpec F))
      (.inr (.inl ()))
    return if evalSplitCheck x msg then some (mkSplitOut x msg) else none

private noncomputable def affineEvalSplitStep (w : (Fin s → Bool) → F) :
    Reduction OracleSpec.empty OracleSpec.empty (evalSplitSpec F)
      (AffineInnerEnd F s k) Unit (SplitOut F s k) Unit where
  prover x _ :=
    let ry := x.2.challenges
    let msg : EvalSplitMsg F :=
      { valA := x.1.inst.r1cs.A.evalMLE x.1.rx ry
        valB := x.1.inst.r1cs.B.evalMLE x.1.rx ry
        valC := x.1.inst.r1cs.C.evalMLE x.1.rx ry
        valW := MvPolynomial.eval (Fin.tail ry) (multilinearExtension w) }
    pure (show ProbOracleComp OracleSpec.empty (EvalSplitMsg F × (SplitOut F s k × Unit)) from
      pure (msg, (mkSplitOut x msg, ())))
  verifier := affineEvalSplitVerifier F s k

omit [Fintype F] [DecidableEq F] in
private lemma eval_affineInnerPoly_eq (w : (Fin s → Bool) → F) (θ : AffineInnerParam F s k)
    (ry : Fin (s + 1) → F) :
    MvPolynomial.eval ry (affineInnerPoly w θ) =
      (θ.r 0 * θ.inst.r1cs.A.evalMLE θ.rx ry +
        θ.r 1 * θ.inst.r1cs.B.evalMLE θ.rx ry +
        θ.r 2 * θ.inst.r1cs.C.evalMLE θ.rx ry) *
      ((1 - ry 0) * MvPolynomial.eval (Fin.tail ry) (multilinearExtension (pubVec θ.inst.io)) +
        ry 0 * MvPolynomial.eval (Fin.tail ry) (multilinearExtension w)) := by
  simp only [affineInnerPoly, map_mul, map_add, eval_C, eval_sparsePartialMLE,
    eval_multilinearExtension_affineAssign]

omit [Fintype F] in
private theorem affineEvalSplitStep_complete (w : (Fin s → Bool) → F) :
    (affineEvalSplitStep (F := F) (s := s) (k := k) w).Complete World.plain
      (fun x _ => x ∈ affineInnerEndLang w) (fun y _ => y ∈ splitOutLang w) 0 := by
  intro x _ hx
  obtain ⟨_, hrel⟩ := hx
  rw [Sumcheck.rel, Sumcheck.partialSum_self, eval_affineInnerPoly_eq] at hrel
  have hchk : evalSplitCheck x
      ⟨x.1.inst.r1cs.A.evalMLE x.1.rx x.2.challenges,
        x.1.inst.r1cs.B.evalMLE x.1.rx x.2.challenges,
        x.1.inst.r1cs.C.evalMLE x.1.rx x.2.challenges,
        MvPolynomial.eval (Fin.tail x.2.challenges) (multilinearExtension w)⟩ := hrel.symm
  rw [Reduction.run, World.plain_eval_execute, PMF.toOuterMeasure_map_apply]
  simp only [affineEvalSplitStep, affineEvalSplitVerifier, runStrategy, plainLaw_bind,
    plainLaw_pure, PMF.pure_bind]
  exact le_of_eq <| (PMF.toOuterMeasure_pure_apply _ _).trans <|
    ite_eq_right fun h => h ⟨ite_eq_left hchk, ⟨rfl, rfl, rfl, rfl⟩⟩

omit [Fintype F] in
private theorem affineEvalSplitStep_rbrSound (w : (Fin s → Bool) → F) :
    (affineEvalSplitVerifier F s k).RbrSound (affineInnerEndLang w) (splitOutLang w) () := by
  refine ⟨fun x _ => x ∈ affineInnerEndLang w, fun _ hx h => hx h,
    fun x => ⟨fun hS _ h => hS h, fun msg hS ⟨y, hy, hout⟩ => ?_⟩⟩
  change (if evalSplitCheck x msg then some (mkSplitOut x msg) else none) = some y at hout
  split_ifs at hout with hchk
  obtain rfl := Option.some.inj hout
  obtain ⟨hW, hA, hB, hC⟩ := hy
  apply hS
  refine ⟨(), ?_⟩
  rw [Sumcheck.rel, Sumcheck.partialSum_self, eval_affineInnerPoly_eq]
  rw [show x.1.inst.r1cs.A.evalMLE x.1.rx x.2.challenges = msg.valA from hA,
    show x.1.inst.r1cs.B.evalMLE x.1.rx x.2.challenges = msg.valB from hB,
    show x.1.inst.r1cs.C.evalMLE x.1.rx x.2.challenges = msg.valC from hC,
    show MvPolynomial.eval (Fin.tail x.2.challenges) (multilinearExtension w) = msg.valW from hW]
  exact hchk.symm

/-! #### Stage 6: Three-Way Spark Subprotocol Carrying `WitnessEvalClaim` -/

/-- Round specification for three sequential Spark sparse multilinear evaluation checks (one each
for `A`, `B`, and `C`). -/
abbrev sparkTripleSpec (F : Type) [Semiring F] (s k : ℕ) : Spec :=
  sparkSpec F (s + 1) k ++ (sparkSpec F (s + 1) k ++ sparkSpec F (s + 1) k)

private noncomputable def sparkTripleIOP (k : ℕ) (addrEnc : (Fin (s + 1) → Bool) ↪ F) :
    Reduction OracleSpec.empty OracleSpec.empty (sparkTripleSpec F s k)
      (SparkTripleStmt F s k) (Unit × (Unit × Unit))
      (Unit × (Unit × Unit)) (Unit × (Unit × Unit)) :=
  (sparkIOP k addrEnc).seqProd ((sparkIOP k addrEnc).seqProd (sparkIOP k addrEnc))

private noncomputable def sparkTripleClaimStep (k : ℕ) (addrEnc : (Fin (s + 1) → Bool) ↪ F) :
    Reduction OracleSpec.empty OracleSpec.empty (sparkTripleSpec F s k)
      (SplitOut F s k) Unit (WitnessEvalClaim F s) Unit where
  prover out _ := do
    let st ← (sparkTripleIOP k addrEnc).prover out.2 ((), ((), ()))
    ProverStrategy.bindLeaf (sparkTripleSpec F s k) st fun _ _ => pure (out.1, ())
  verifier :=
    { samplers := (sparkTripleIOP k addrEnc).verifier.samplers
      decide := fun out c =>
        (fun o => o.map fun _ => out.1) <$> (sparkTripleIOP k addrEnc).verifier.decide out.2 c }

private theorem outputOn_sparkTripleClaimStep (k : ℕ) (addrEnc : (Fin (s + 1) → Bool) ↪ F)
    (out : SplitOut F s k) (τ : Transcript (sparkTripleSpec F s k)) :
    (sparkTripleClaimStep k addrEnc).verifier.outputOn out τ =
      ((sparkTripleIOP k addrEnc).verifier.outputOn out.2 τ).map fun _ => out.1 := by
  simp only [Verifier.outputOn, sparkTripleClaimStep]
  exact OracleComp.interpret_map (m := Id) _ _ _

private theorem sparkTripleClaimStep_complete (k : ℕ) (addrEnc : (Fin (s + 1) → Bool) ↪ F)
    (w : (Fin s → Bool) → F) :
    (sparkTripleClaimStep k addrEnc).Complete World.plain
      (fun out _ => out ∈ splitOutLang w)
      (fun cl _ => MvPolynomial.eval cl.point (multilinearExtension w) = cl.val) 0 := by
  rintro ⟨cl, ⟨stA, stB, stC⟩⟩ _ ⟨hW, hA, hB, hC⟩
  have h1 := sparkIOP_complete (F := F) (s := s + 1) k addrEnc
  have h3 := h1.seqProd (h1.seqProd h1)
  have h3run := h3 (stA, (stB, stC)) ((), ((), ())) ⟨hA, hB, hC⟩
  simp only [add_zero] at h3run
  have hlaw :
      plainLaw ((sparkTripleClaimStep k addrEnc).prover (cl, (stA, (stB, stC))) () >>=
          runStrategy (sparkTripleSpec F s k) (sparkTripleClaimStep k addrEnc).verifier.samplers) =
        (plainLaw ((sparkTripleIOP k addrEnc).prover (stA, (stB, stC)) ((), ((), ())) >>=
          runStrategy (sparkTripleSpec F s k) (sparkTripleIOP k addrEnc).verifier.samplers)).map
          fun r => (r.1, (cl, ())) := by
    simp only [sparkTripleClaimStep, bind_assoc, plainLaw_bind, PMF.map_bind]
    congr 1 with st : 1
    rw [← plainLaw_bind, plainLaw_bindLeaf_pure_run]
  rw [Reduction.run, World.plain_eval_execute, PMF.toOuterMeasure_map_apply] at h3run ⊢
  rw [hlaw, PMF.toOuterMeasure_map_apply]
  refine le_trans (MeasureTheory.OuterMeasure.mono _ ?_) h3run
  rintro r hr ⟨hout, _⟩
  dsimp only at hout
  change (sparkTripleIOP k addrEnc).verifier.outputOn (stA, (stB, stC)) r.1 = some r.2.1 at hout
  apply hr
  refine ⟨?_, hW⟩
  change (sparkTripleClaimStep k addrEnc).verifier.outputOn (cl, (stA, (stB, stC))) r.1 = some cl
  rw [outputOn_sparkTripleClaimStep]
  dsimp only
  rw [hout]
  rfl

/-- Per-challenge round-by-round soundness error profile of the three-way Spark stage. -/
@[expose] noncomputable def sparkTripleRbrError (F : Type) [Field F] [Fintype F] (s k : ℕ) :
    PerChallenge (fun _ => ℝ≥0∞) (sparkTripleSpec F s k) :=
  PerChallenge.append _ _ (sparkRbrError F (s + 1) k)
    (PerChallenge.append _ _ (sparkRbrError F (s + 1) k) (sparkRbrError F (s + 1) k))

private theorem sparkTripleClaimStep_rbrSound (k : ℕ) (addrEnc : (Fin (s + 1) → Bool) ↪ F)
    (hk : 2 ^ k < ringChar F) (w : (Fin s → Bool) → F) :
    (sparkTripleClaimStep k addrEnc).verifier.RbrSound (splitOutLang w)
      {cl | MvPolynomial.eval cl.point (multilinearExtension w) = cl.val}
      (sparkTripleRbrError F s k) := by
  have h1 := sparkIOP_rbrSound (F := F) (s := s + 1) k addrEnc hk
  have h3 : (sparkTripleIOP k addrEnc).verifier.RbrSound
      ({st | st.Holds} ×ˢ ({st | st.Holds} ×ˢ {st | st.Holds}))
      (Set.univ ×ˢ (Set.univ ×ˢ Set.univ)) (sparkTripleRbrError F s k) :=
    h1.seqProd (h1.seqProd h1)
  obtain ⟨S3, hinit3, hround3⟩ := h3
  refine ⟨fun out p =>
      MvPolynomial.eval out.1.point (multilinearExtension w) = out.1.val ∧ S3 out.2 p,
    fun out hout ⟨hW, hS⟩ => ?_, fun out => ?_⟩
  · rcases out with ⟨cl, ⟨stA, stB, stC⟩⟩
    exact hinit3 (stA, (stB, stC)) (fun ⟨hA, hB, hC⟩ => hout ⟨hW, hA, hB, hC⟩) hS
  · by_cases hW : MvPolynomial.eval out.1.point (multilinearExtension w) = out.1.val
    · refine RbrFrom.congr (fun _ => by simp [hW]) (fun _ => Iff.rfl)
        (RbrFrom.mono_wins ?_ (hround3 out.2))
      rintro τ ⟨cl', _, hout⟩
      rw [outputOn_sparkTripleClaimStep] at hout
      cases hb : (sparkTripleIOP k addrEnc).verifier.outputOn out.2 τ with
      | none =>
        rw [hb] at hout
        cases hout
      | some u => exact ⟨u, ⟨trivial, trivial, trivial⟩, rfl⟩
    · refine RbrFrom.congr (fun _ => by simp [hW]) (fun τ => ?_)
        (rbrFrom_false (sparkTripleSpec F s k) (sparkTripleIOP k addrEnc).verifier.samplers
          (sparkTripleRbrError F s k))
      refine ⟨False.elim, fun ⟨cl', hcl', hout⟩ => ?_⟩
      rw [outputOn_sparkTripleClaimStep] at hout
      cases hb : (sparkTripleIOP k addrEnc).verifier.outputOn out.2 τ with
      | none =>
        rw [hb] at hout
        cases hout
      | some _ =>
        rw [hb, Option.map_some] at hout
        obtain rfl := Option.some.inj hout
        exact hW hcl'

/-! #### End-to-End Composed Sparse Affine Spartan+Spark Polynomial IOP -/

/-- Round specification for the 6-stage body reduction (Stages 1–6) after the witness oracle is
sent in Round 0. -/
abbrev spartanSparkBodySpec (F : Type) [Semiring F] (s k : ℕ) : Spec :=
  (tauSpec F (s + 1) ++ sumcheckIterSpec F (s + 1)) ++
    ((innerFoldSpec F ++ sumcheckIterSpec F (s + 1)) ++
      (evalSplitSpec F ++ sparkTripleSpec F s k))

/-- Complete round specification of `spartanSparkIOP`: Round 0 sends the witness polynomial `w`
behind `mleOracleInterface F s`, followed by the 6-stage Spartan+Spark body. -/
noncomputable abbrev spartanSparkSpec (F : Type) [CommRing F] (s k : ℕ) : Spec :=
  .prover ((Fin s → Bool) → F) (mleOracleInterface F s) :: spartanSparkBodySpec F s k

private noncomputable def spartanSparkBody (k : ℕ) (addrEnc : (Fin (s + 1) → Bool) ↪ F)
    (w : (Fin s → Bool) → F) :
    Reduction OracleSpec.empty OracleSpec.empty (spartanSparkBodySpec F s k)
      (SparseAffineInstance F s k) Unit (WitnessEvalClaim F s) Unit :=
  ((affineTauStep F s k).append (Sumcheck.bundleRounds 3 (affineOuterPoly w) (s + 1))).append
    (((affineInnerFoldStep w).append (Sumcheck.bundleRounds 2 (affineInnerPoly w) (s + 1))).append
      ((affineEvalSplitStep w).append (sparkTripleClaimStep k addrEnc)))

private noncomputable def spartanSparkBodyVerifier (k : ℕ) (addrEnc : (Fin (s + 1) → Bool) ↪ F) :
    Verifier OracleSpec.empty (spartanSparkBodySpec F s k)
      (SparseAffineInstance F s k) (WitnessEvalClaim F s) :=
  ((affineTauStep F s k).verifier.append
      (Sumcheck.bundleVerifier F (AffineOuterParam F s k) 3 (s + 1))).append
    (((affineInnerFoldVerifier F s k).append
        (Sumcheck.bundleVerifier F (AffineInnerParam F s k) 2 (s + 1))).append
      ((affineEvalSplitVerifier F s k).append (sparkTripleClaimStep k addrEnc).verifier))

private theorem spartanSparkBody_verifier_eq (k : ℕ) (addrEnc : (Fin (s + 1) → Bool) ↪ F)
    (w : (Fin s → Bool) → F) :
    (spartanSparkBody k addrEnc w).verifier = spartanSparkBodyVerifier k addrEnc := by
  simp only [spartanSparkBody, spartanSparkBodyVerifier, Reduction.append,
    affineInnerFoldStep, affineEvalSplitStep, Sumcheck.bundleRounds_verifier]

/-- Sparse affine Spartan+Spark polynomial IOP (motivated by [Setty2020]): prover sends the
secret witness `w` behind the single-query multilinear oracle `mleOracleInterface F s`, runs the
affine outer/inner Spartan sumchecks with verifier-computed public input `pubVec io`, proves all
three sparse matrix MLE evaluations `(A, B, C)` via `sparkIOP`, and answers one final witness
oracle query at `Fin.tail r_y`. -/
noncomputable def spartanSparkIOP (k : ℕ) (addrEnc : (Fin (s + 1) → Bool) ↪ F) :
    Reduction OracleSpec.empty OracleSpec.empty (spartanSparkSpec F s k)
      (SparseAffineInstance F s k) ((Fin s → Bool) → F) Unit Unit :=
  withWitnessOracle (spartanSparkBody k addrEnc) (spartanSparkBodyVerifier k addrEnc)

/-- Universal verifier of `spartanSparkIOP`: accesses the Round-0 witness oracle exclusively via
a single evaluation query at `Fin.tail r_y`. -/
@[expose] noncomputable def spartanSparkVerifier (k : ℕ) (addrEnc : (Fin (s + 1) → Bool) ↪ F) :
    Verifier OracleSpec.empty (spartanSparkSpec F s k) (SparseAffineInstance F s k) Unit :=
  (spartanSparkIOP k addrEnc).verifier

/-- Straight-line knowledge extractor for `spartanSparkIOP`: reads the Round-0 multilinear witness
oracle directly from the PIOP transcript. -/
@[expose] noncomputable def spartanSparkExtractor {F : Type} [CommRing F] {s k : ℕ} :
    SparseAffineInstance F s k → Transcript (spartanSparkSpec F s k) → Unit →
      ((Fin s → Bool) → F) :=
  fun _ τ _ => τ.1

/-- Per-challenge round-by-round knowledge soundness error profile of `spartanSparkIOP`. -/
@[expose] noncomputable def spartanSparkRbrError (F : Type) [Field F] [Fintype F] (s k : ℕ) :
    PerChallenge (fun _ => ℝ≥0∞) (spartanSparkSpec F s k) :=
  PerChallenge.append _ _
    (PerChallenge.append _ _
      (((s + 1 : ℕ) : ℝ≥0∞) / Fintype.card F, ())
      (PerChallenge.iterate (fun _ => ((3 : ℝ≥0∞) / Fintype.card F, ())) (s + 1)))
    (PerChallenge.append _ _
      (PerChallenge.append _ _
        (1 / (Fintype.card F : ℝ≥0∞), ())
        (PerChallenge.iterate (fun _ => ((2 : ℝ≥0∞) / Fintype.card F, ())) (s + 1)))
      (PerChallenge.append _ _ () (sparkTripleRbrError F s k)))

omit [DecidableEq F] in
private lemma sum_sparkRbrError_body :
    PerChallenge.sum (sparkSpec F (s + 1) k) (sparkRbrError F (s + 1) k) =
      ((2 * (2 ^ (s + 1) + 2 ^ k) + 3 * k : ℕ) : ℝ≥0∞) / Fintype.card F := by
  simp only [sparkRbrError, PerChallenge.sum_append, PerChallenge.sum_iterate, PerChallenge.sum,
    add_zero, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, div_eq_mul_inv]
  ring

omit [DecidableEq F] in
private lemma sum_spartanSparkRbrError :
    PerChallenge.sum (spartanSparkSpec F s k) (spartanSparkRbrError F s k) =
      ((6 * (s + 1) + 1 + 3 * (2 * (2 ^ (s + 1) + 2 ^ k) + 3 * k) : ℕ) : ℝ≥0∞) /
        Fintype.card F := by
  change PerChallenge.sum (spartanSparkBodySpec F s k) (spartanSparkRbrError F s k) = _
  simp only [spartanSparkRbrError, sparkTripleRbrError, PerChallenge.sum_append,
    PerChallenge.sum_iterate, PerChallenge.sum, sum_sparkRbrError_body,
    add_zero, zero_add, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, div_eq_mul_inv]
  ring

/-- Perfect completeness of `spartanSparkIOP`: for every sparse affine R1CS instance `x` and
witness `w` with `x.Sat w`, the honest prover convinces `spartanSparkVerifier k addrEnc` with
probability `1` (failure probability `0`). -/
theorem spartanSparkIOP_complete (k : ℕ) (addrEnc : (Fin (s + 1) → Bool) ↪ F) :
    (spartanSparkIOP k addrEnc).Complete World.plain SparseAffineInstance.Sat Accept 0 := by
  refine withWitnessOracle_complete (spartanSparkBody k addrEnc)
    (spartanSparkBodyVerifier k addrEnc) (spartanSparkBody_verifier_eq k addrEnc)
    SparseAffineInstance.Sat fun w => ?_
  unfold spartanSparkBody
  simpa only [add_zero] using
    ((affineTauStep_complete (F := F) (s := s) (k := k) w).append
      (Sumcheck.bundleRounds_complete 3 (le_rfl (a := s + 1))
        (affineOuterPoly (k := k) w) (degreeOf_affineOuterPoly_le (k := k) w))).append
      (((affineInnerFoldStep_complete (F := F) (s := s) (k := k) w).append
        (Sumcheck.bundleRounds_complete 2 (le_rfl (a := s + 1))
          (affineInnerPoly (k := k) w) (degreeOf_affineInnerPoly_le (k := k) w))).append
        ((affineEvalSplitStep_complete (F := F) (s := s) (k := k) w).append
          (sparkTripleClaimStep_complete (F := F) (s := s) k addrEnc w)))

/-- Round-by-round knowledge soundness of `spartanSparkVerifier`: whenever
`2^k < ringChar F`, `spartanSparkVerifier k addrEnc` is round-by-round knowledge sound for
`SparseAffineInstance.Sat` with straight-line extractor `spartanSparkExtractor` and per-challenge
errors `spartanSparkRbrError F s k`. -/
theorem spartanSparkIOP_rbrKnowledgeSound (k : ℕ) (addrEnc : (Fin (s + 1) → Bool) ↪ F)
    (hk : 2 ^ k < ringChar F) :
    (spartanSparkVerifier k addrEnc).RbrKnowledgeSound
      SparseAffineInstance.Sat Accept spartanSparkExtractor (spartanSparkRbrError F s k) := by
  refine withWitnessOracle_rbrKnowledgeSound (spartanSparkBodyVerifier k addrEnc)
    SparseAffineInstance.Sat fun w => ?_
  rw [← spartanSparkBody_verifier_eq k addrEnc w]
  exact ((affineTauStep_rbrSound (F := F) (s := s) (k := k) w).append
      (Sumcheck.bundleRounds_rbrSound 3 (le_rfl (a := s + 1))
        (affineOuterPoly (k := k) w) (degreeOf_affineOuterPoly_le (k := k) w))).append
    (((affineInnerFoldStep_rbrSound (F := F) (s := s) (k := k) w).append
      (Sumcheck.bundleRounds_rbrSound 2 (le_rfl (a := s + 1))
        (affineInnerPoly (k := k) w) (degreeOf_affineInnerPoly_le (k := k) w))).append
      ((affineEvalSplitStep_rbrSound (F := F) (s := s) (k := k) w).append
        (sparkTripleClaimStep_rbrSound (F := F) (s := s) k addrEnc hk w)))

/-- Unconditional `ℝ≥0∞` straight-line knowledge soundness of `spartanSparkVerifier`: whenever
`2^k < ringChar F`, every plain-model prover strategy convinces `spartanSparkVerifier k addrEnc`
without `spartanSparkExtractor` recovering a valid witness with probability at most
`(6*(s+1) + 1 + 3*(2*(2^(s+1) + 2^k) + 3*k)) / |F|`. -/
theorem spartanSparkIOP_knowledgeSound (k : ℕ) (addrEnc : (Fin (s + 1) → Bool) ↪ F)
    (hk : 2 ^ k < ringChar F) :
    (spartanSparkVerifier k addrEnc).KnowledgeSound
      SparseAffineInstance.Sat Accept spartanSparkExtractor
      (((6 * (s + 1) + 1 + 3 * (2 * (2 ^ (s + 1) + 2 ^ k) + 3 * k) : ℕ) : ℝ≥0∞) /
        Fintype.card F) := by
  rw [← sum_spartanSparkRbrError (F := F) (s := s) (k := k)]
  exact (spartanSparkIOP_rbrKnowledgeSound k addrEnc hk).toKnowledgeSound

/-- Real-valued straight-line knowledge soundness bound for `spartanSparkVerifier`: whenever
`2^k < ringChar F`, for every sparse affine instance `x` and every plain-model prover strategy
`P`, the probability that the verifier accepts while the straight-line extracted witness
`spartanSparkExtractor x r.transcript ()` fails `x.Sat` is at most
`(6*(s+1) + 1 + 3*(2*(2^(s+1) + 2^k) + 3*k)) / |F|`. -/
theorem spartanSparkIOP_knowledgeSound_le (k : ℕ) (addrEnc : (Fin (s + 1) → Bool) ↪ F)
    (hk : 2 ^ k < ringChar F) (x : SparseAffineInstance F s k)
    (P : ProbOracleComp OracleSpec.empty
      (ProverStrategy (ProbOracleComp OracleSpec.empty) (spartanSparkSpec F s k) Unit)) :
    ((World.plain.eval ((spartanSparkVerifier k addrEnc).execute x P)).toOuterMeasure
        {r | r.output = some () ∧ ¬ x.Sat (spartanSparkExtractor x r.transcript ())}).toReal ≤
      (6 * (s + 1) + 1 + 3 * (2 * (2 ^ (s + 1) + 2 ^ k) + 3 * k) : ℝ) / Fintype.card F := by
  have hks := spartanSparkIOP_knowledgeSound k addrEnc hk x P
  have hset :
      {r : Execution (spartanSparkSpec F s k) Unit Unit |
        r.output = some () ∧ ¬ x.Sat (spartanSparkExtractor x r.transcript ())} =
      {r | (∃ x', r.output = some x' ∧ Accept x' r.result) ∧
        ¬ x.Sat (spartanSparkExtractor x r.transcript r.result)} := by
    ext r
    exact ⟨fun ⟨ho, hn⟩ => ⟨⟨(), ho, trivial⟩, hn⟩, fun ⟨⟨⟨⟩, ho, _⟩, hn⟩ => ⟨ho, hn⟩⟩
  rw [hset]
  ennreal_to_real at hks
  refine hks.trans_eq ?_
  push_cast
  rfl

/-- Round-by-round language soundness of `spartanSparkVerifier`, directly deduced from
`spartanSparkIOP_rbrKnowledgeSound`. -/
theorem spartanSparkIOP_rbrSound (k : ℕ) (addrEnc : (Fin (s + 1) → Bool) ↪ F)
    (hk : 2 ^ k < ringChar F) :
    (spartanSparkVerifier k addrEnc).RbrSound
      (language (SparseAffineInstance.Sat (F := F) (s := s) (k := k))) Set.univ
      (spartanSparkRbrError F s k) := by
  have h := (spartanSparkIOP_rbrKnowledgeSound k addrEnc hk).toRbrSound
  have huniv : language Accept = (Set.univ : Set Unit) := Set.ext fun _ => ⟨fun _ => trivial,
    fun _ => ⟨(), trivial⟩⟩
  rwa [huniv] at h

/-- Real-valued language soundness bound for `spartanSparkVerifier`: whenever
`2^k < ringChar F` and an affine instance `x` has no satisfying witness (`∀ w, ¬ x.Sat w`), every
plain-model prover strategy is accepted with probability at most
`(6*(s+1) + 1 + 3*(2*(2^(s+1) + 2^k) + 3*k)) / |F|`. -/
theorem spartanSparkIOP_sound_le (k : ℕ) (addrEnc : (Fin (s + 1) → Bool) ↪ F)
    (hk : 2 ^ k < ringChar F) {x : SparseAffineInstance F s k}
    (hUnsat : ∀ w, ¬ x.Sat w) {α : Type}
    (P : ProbOracleComp OracleSpec.empty
      (ProverStrategy (ProbOracleComp OracleSpec.empty) (spartanSparkSpec F s k) α)) :
    ((World.plain.eval ((spartanSparkVerifier k addrEnc).execute x P)).toOuterMeasure
        {r | r.output = some ()}).toReal ≤
      (6 * (s + 1) + 1 + 3 * (2 * (2 ^ (s + 1) + 2 ^ k) + 3 * k) : ℝ) / Fintype.card F := by
  have hsnd := (spartanSparkIOP_rbrSound k addrEnc hk).sound x (fun ⟨w, hw⟩ => hUnsat w hw) α P
  rw [sum_spartanSparkRbrError] at hsnd
  have hset : {r : Execution (spartanSparkSpec F s k) Unit α | r.output = some ()} =
      {r | ∃ x' ∈ (Set.univ : Set Unit), r.output = some x'} := by
    ext r
    exact ⟨fun h => ⟨(), trivial, h⟩, fun ⟨⟨⟩, _, h⟩ => h⟩
  rw [hset]
  ennreal_to_real at hsnd
  refine hsnd.trans_eq ?_
  push_cast
  rfl

end SpartanSparkIOP

/-! ### Section 5: Concrete Non-Vacuity and Affine Unsatisfiability Witness (`ZMod 101`) -/

/- Concrete `4 × 4` sparse affine R1CS (`s = 1`, `k = 1`) over `ZMod 101` encoding the affine
quadratic equation `w_0^2 = 1 + io`:
* At `io = 3` (`w_0^2 = 4`), `w = fun _ => 2` satisfies `Sat` while the zero witness `w = 0` fails
  (refuting the homogeneous `Z = 0` triviality).
* At `io = 1` (`w_0^2 = 2`), no witness exists (`2` is a quadratic non-residue mod `101`).
* Both `spartanSparkIOP_complete`, `spartanSparkIOP_knowledgeSound_le`, and
  `spartanSparkIOP_sound_le` hold with explicit non-trivial error `58 / 101 < 1`. -/
private example :
    have : Fact (Nat.Prime 101) := ⟨by norm_num⟩
    let hs : ringChar (ZMod 101) = 0 ∨ 2 ^ (1 + 1) ≤ ringChar (ZMod 101) :=
      Or.inr (by
        rw [ZMod.ringChar_zmod_n]
        norm_num)
    let addrEnc := addrEncBits (s := 1 + 1) (F := ZMod 101) hs
    let zeroRow : Fin 2 → Bool := ![false, false]
    let mA : SparseMatrix (ZMod 101) 2 1 :=
      { row := fun _ => zeroRow
        col := fun _ => ![true, false]
        val := fun j => if j 0 then 0 else 1 }
    let mC : SparseMatrix (ZMod 101) 2 1 :=
      { row := fun _ => zeroRow
        col := fun j => if j 0 then ![false, true] else ![false, false]
        val := fun _ => 1 }
    let r1cs : SparseAffineR1CS (ZMod 101) 1 1 := ⟨mA, mA, mC⟩
    let instSat : SparseAffineInstance (ZMod 101) 1 1 := ⟨r1cs, fun _ => 3⟩
    let instUnsat : SparseAffineInstance (ZMod 101) 1 1 := ⟨r1cs, fun _ => 1⟩
    instSat.Sat (fun _ => 2) ∧ ¬ instSat.Sat (fun _ => 0) ∧ (∀ w, ¬ instUnsat.Sat w) ∧
      (spartanSparkIOP 1 addrEnc).Complete World.plain SparseAffineInstance.Sat Accept 0 ∧
      (∀ P : ProbOracleComp OracleSpec.empty
          (ProverStrategy (ProbOracleComp OracleSpec.empty)
            (spartanSparkSpec (ZMod 101) 1 1) Unit),
        ((World.plain.eval
          ((spartanSparkVerifier 1 addrEnc).execute instSat P)).toOuterMeasure
          {r | r.output = some () ∧
            ¬ instSat.Sat (spartanSparkExtractor instSat r.transcript ())}).toReal ≤
        (58 : ℝ) / 101) ∧
      (∀ {α : Type} (P : ProbOracleComp OracleSpec.empty
          (ProverStrategy (ProbOracleComp OracleSpec.empty) (spartanSparkSpec (ZMod 101) 1 1) α)),
        ((World.plain.eval ((spartanSparkVerifier 1 addrEnc).execute instUnsat P)).toOuterMeasure
          {r | r.output = some ()}).toReal ≤ (58 : ℝ) / 101) ∧
      ((58 : ℝ) / 101 < 1) := by
  intro _ hs addrEnc zeroRow mA mC r1cs instSat instUnsat
  have hk : 2 ^ 1 < ringChar (ZMod 101) := by
    rw [ZMod.ringChar_zmod_n]
    norm_num
  have hSat : instSat.Sat (fun _ => 2) := by
    intro x
    fin_cases x <;> decide
  have hZeroFails : ¬ instSat.Sat (fun _ => 0) := by
    intro h
    have h0 := h zeroRow
    revert h0
    decide
  have hUnsat : ∀ w, ¬ instUnsat.Sat w := by
    have hmA : ∀ y : Fin 2 → Bool,
        mA.toDense zeroRow y = if y = ![true, false] then 1 else 0 := by
      intro y
      fin_cases y <;> decide
    have hmC : ∀ y : Fin 2 → Bool,
        mC.toDense zeroRow y = if y = ![false, false] ∨ y = ![false, true] then 1 else 0 := by
      intro y
      fin_cases y <;> decide
    intro w h
    have hA : matVec mA.toDense (affineAssign instUnsat.io w) zeroRow = w ![false] := by
      simp only [matVec, hmA, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
        ite_true]
      rfl
    have hC : matVec mC.toDense (affineAssign instUnsat.io w) zeroRow = 2 := by
      rw [matVec, Finset.sum_congr rfl fun y _ => by rw [hmC y]]
      rw [Finset.sum_eq_add (![false, false] : Fin 2 → Bool) (![false, true] : Fin 2 → Bool)
        (by decide) (fun y _ ⟨hy1, hy2⟩ => by simp [hy1, hy2])
        (fun h => absurd (Finset.mem_univ _) h) (fun h => absurd (Finset.mem_univ _) h)]
      have h1 : affineAssign instUnsat.io w ![false, false] = 1 :=
        affineAssign_zero_eq_one instUnsat.io w
      have h2 : affineAssign instUnsat.io w ![false, true] = 1 := by
        simp only [affineAssign, instUnsat, pubVec, Matrix.cons_val_zero, Bool.false_eq_true,
          ite_false]
        split_ifs <;> rfl
      simp only [true_or, or_true, ite_true, one_mul, h1, h2]
      norm_num
    have h0 := h zeroRow
    change matVec mA.toDense (affineAssign instUnsat.io w) zeroRow *
        matVec mA.toDense (affineAssign instUnsat.io w) zeroRow =
      matVec mC.toDense (affineAssign instUnsat.io w) zeroRow at h0
    rw [hA, hC] at h0
    have hno : ∀ a : ZMod 101, a * a ≠ 2 := by decide
    exact hno (w ![false]) h0
  refine ⟨hSat, hZeroFails, hUnsat, spartanSparkIOP_complete 1 addrEnc, fun P => ?_,
    fun P => ?_, by norm_num⟩
  · have h := spartanSparkIOP_knowledgeSound_le 1 addrEnc hk instSat P
    refine h.trans_eq ?_
    rw [ZMod.card 101]
    norm_num
  · have h := spartanSparkIOP_sound_le 1 addrEnc hk hUnsat P
    refine h.trans_eq ?_
    rw [ZMod.card 101]
    norm_num

end Cslib.Crypto.Protocols.Spartan
