/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.SuccinctVerifier
public import CslibFrontier.Computability.Circuit.Boolean.Unbounded.Encoding
public import CslibFrontier.Computability.Circuit.InnerSize
public import CslibFrontier.Computability.Circuit.SatCount
public import CslibFrontier.Computability.Complexity.Classes.Oracle.WitnessBit
public import CslibFrontier.Computability.Complexity.Classes.Time
public import CslibFrontier.Computability.Languages.Slice
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Partial
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Computability.Circuit.CompositionDepth
import CslibFrontier.Computability.Circuit.Encoding.Check
import CslibFrontier.Computability.Circuit.Encoding.Combinators
import CslibFrontier.Computability.Circuit.Encoding.EvaluationTime
import CslibFrontier.Computability.Circuit.Encoding.PartialDecoder
import CslibFrontier.Computability.Circuit.Encoding.PolyTime
import CslibFrontier.Computability.Circuit.FanIn
import CslibFrontier.Computability.Circuit.MapLines
import CslibFrontier.Computability.Circuit.MapOp
import CslibFrontier.Computability.Circuit.Simulation
import CslibFrontier.Computability.Complexity.Classes.Hierarchy.FineNondeterministicExponentialTime
import CslibFrontier.Computability.Complexity.Classes.Hierarchy.NondeterministicExponentialTime
import CslibFrontier.Computability.Complexity.Classes.MIP.Arithmetization
import CslibFrontier.Computability.Complexity.Classes.Time.Verifier
import CslibFrontier.Computability.Complexity.FineGrained.CircuitLowerBoundBudget
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.TwoPow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.NthRoot
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.SqrtLog.Budget
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.ReplayVerdict
import CslibFrontier.Foundations.Analysis.SpecialFunctions.NthRoot
import CslibFrontier.Foundations.Data.List.Fold
import CslibFrontier.Foundations.Data.Nat.Bits
import CslibFrontier.Foundations.Data.Nat.LogRpow
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import CslibFrontier.Foundations.Data.Nat.SqrtLog.LowerBound
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Signature-parametric Williams witness-circuit pipeline and `E^NP` witness transfer

This module develops the reusable signature-parametric witness-verification, `NTIME` hierarchy
transfer, linear succinct tableau decoding, and `E^NP` canonical witness bit-extraction pipeline
underlying Williams's algorithmic method ([Williams2010], Lemma 3.2, Theorem 3.2, Theorem 6.1;
[Williams2014], Theorem 3.2).

## Main definitions

* `Cslib.Complexity.WilliamsWitnessPipeline.encWithBits`,
  `Cslib.Complexity.WilliamsWitnessPipeline.encBitsPair`,
  `Cslib.Complexity.WilliamsWitnessPipeline.encWithCircuit`: named encodings pairing an instance
  with a certificate bit string, another bit string, or a single-output circuit.
* `Cslib.Complexity.WilliamsWitnessPipeline.DeMorganEmbed`: 1-to-1 gate-preserving embedding of the
  De Morgan basis into an arbitrary Boolean signature `(σ, I)`, with canonical instances for
  `Boolean.signature`, `fullSignature 2 Bool`, `thresholdSignature W`, `Unbounded.extSignature`,
  and any meaning-preserving `Boolean.signature.Hom σ`.
* `Cslib.Complexity.WilliamsWitnessPipeline.clauseI`,
  `Cslib.Complexity.WilliamsWitnessPipeline.toCNFI`,
  `Cslib.Complexity.WilliamsWitnessPipeline.badClauseI`: succinct 3-CNF expansion and bad-clause
  verifier circuit over `(σ, I)`.
* `Cslib.Complexity.WilliamsWitnessPipeline.partialDecoderOfFinite`,
  `Cslib.Complexity.WilliamsWitnessPipeline.partialDecoderExtOp`,
  `Cslib.Complexity.WilliamsWitnessPipeline.decodeWitness`,
  `Cslib.Complexity.WilliamsWitnessPipeline.certificateCircuitI`,
  `Cslib.Complexity.WilliamsWitnessPipeline.padInputsI`: total certificate decoding,
  violated-clause compilation, and input padding parameterized by a polynomial-time
  witness-admissibility predicate.
* `Cslib.Complexity.WilliamsWitnessPipeline.smallWitnessLanguage`,
  `Cslib.Complexity.WilliamsWitnessPipeline.paddedCertificateQuery`: small-witness decision
  problem and input-padded verifier query.
* `Cslib.Complexity.WilliamsWitnessPipeline.toNatCNF`,
  `Cslib.Complexity.WilliamsWitnessPipeline.canonicalAssignment`,
  `Cslib.Complexity.WilliamsWitnessPipeline.witnessLanguage`,
  `Cslib.Complexity.WilliamsWitnessPipeline.hardwirePrefix`: `CNF ℕ` renaming, `SAT.witnessBit`
  canonical assignment, `E^NP` canonical witness language, and constant-prefix hardwiring.

## Main results

* `Cslib.Complexity.WilliamsWitnessPipeline.DeMorganEmbed.size_embedCircuit`,
  `Cslib.Complexity.WilliamsWitnessPipeline.DeMorganEmbed.depth_embedCircuit`,
  `Cslib.Complexity.WilliamsWitnessPipeline.DeMorganEmbed.eval_embedCircuit`,
  `Cslib.Complexity.WilliamsWitnessPipeline.DeMorganEmbed.computableInPolyTime_embedCode`:
  exact gate count, depth, semantics, and polynomial-time code translation for `DeMorganEmbed`.
* `Cslib.Complexity.WilliamsWitnessPipeline.size_badClauseI`,
  `Cslib.Complexity.WilliamsWitnessPipeline.depth_badClauseI_le`,
  `Cslib.Complexity.WilliamsWitnessPipeline.satCount_badClauseI`,
  `Cslib.Complexity.WilliamsWitnessPipeline.not_mem_SignatureCircuitSAT_badClauseI_iff`:
  gate count, depth, exact violated-clause `satCount`, and unsatisfiability characterization of
  `badClauseI`.
* `Cslib.Complexity.WilliamsWitnessPipeline.length_encCode_le_of_fanInAtMost`,
  `Cslib.Complexity.WilliamsWitnessPipeline.exists_cert_satCount_eq_zero_iff`,
  `Cslib.Complexity.WilliamsWitnessPipeline.computableInPolyTime_certificateCircuitI`,
  `Cslib.Complexity.WilliamsWitnessPipeline.computableInPolyTime_padCertificateCircuitI`:
  `O((s + 1) log(r + s + 2))` binary-wire code-length bound, certificate witness equivalence, and
  native `MultiTapeTM` polynomial-time compilation.
* `Cslib.Complexity.WilliamsWitnessPipeline.exists_poly_mem_NTIME_of_eventual_gapUnsat`,
  `Cslib.Complexity.WilliamsWitnessPipeline.exists_ge_hard_witness_of_gapUnsat`,
  `Cslib.Complexity.WilliamsWitnessPipeline.exists_hard_witness_of_subexp_unsat_quasilinear`,
  `Cslib.Complexity.WilliamsWitnessPipeline.exists_linear_succinctDecoder_of_mem_NTIME_two_pow`:
  unified eventual gap-UNSAT/`CAPP`/`CircuitSAT`/`#CircuitSAT` `NTIME` simulation, infinitely-often
  hard-witness transfer, Žák fine subexponential hierarchy transfer, and unconditional linear
  `O(n)` succinct 3-CNF decoding for `NTIME(2 ^ (a * n))`.
* `Cslib.Complexity.WilliamsWitnessPipeline.eval_canonicalAssignment`,
  `Cslib.Complexity.WilliamsWitnessPipeline.witnessLanguage_mem_ENP_of_evalOutputs`,
  `Cslib.Complexity.WilliamsWitnessPipeline.witnessLanguage_mem_ENP_of_finite`,
  `Cslib.Complexity.WilliamsWitnessPipeline.frequently_slice_hard_of_hard_witness`:
  `E^NP` canonical witness bit-extraction bridge and slice lower-bound transfer preserving `size`,
  `depth`, `multiarySize`, and `Circuit.totalFanIn`.

## References

* [R. Williams, *Improving exhaustive search implies superpolynomial lower bounds*][Williams2010]
* [R. Williams, *Non-uniform ACC Circuit Lower Bounds*][Williams2014]
* [S. Žák, *A Turing machine time hierarchy*][Zak1983]
-/

public section

namespace Cslib.Complexity.WilliamsWitnessPipeline

open Turing.MultiTapeTM Cslib.Circuits Cslib.Circuits.Boolean
open Cslib.Logic.PL Filter

/-! ### Named compound encodings -/

/-- An instance encoded by `enc` (framed), followed by a raw bit string (`encBits`). -/
abbrev encWithBits {α : Type} (enc : α ↪ List Bool) : α × List Bool ↪ List Bool :=
  encProd enc encBits

/-- Two bit strings paired by framing the first (`encProd encBits encBits`). -/
abbrev encBitsPair : List Bool × List Bool ↪ List Bool :=
  encProd encBits encBits

/-- An instance encoded by `enc` (framed), followed by an encoded single-output `σ`-circuit
(`Circuit.encCircuit encOp 1`). -/
abbrev encWithCircuit {α : Type} {σ : Signature} (enc : α ↪ List Bool)
    (encOp : σ.Op ↪ List Bool) : α × (Σ n, Circuit σ n 1) ↪ List Bool :=
  encProd enc (Circuit.encCircuit encOp 1)

/-! ### 1. Parametric De Morgan gate embedding and bad-clause verifier -/

section DeMorganEmbed

universe v

/-- Witness that a Boolean interpretation `I : Interpretation σ Bool` implements the De Morgan
operations (`false`, `true`, `NOT`, `AND`, `OR`) with one `σ`-gate per De Morgan gate. Requiring
`notOp` to negate repeated copies of a single input wire (`1 ≤ σ.Arity notOp`) covers both
signatures with unary `NOT` (`Boolean.signature`, `Unbounded.extSignature`) and binary-only full
bases (`fullSignature 2 Bool`, `thresholdSignature W`) where `Signature.Hom` does not apply. -/
structure DeMorganEmbed {σ : Signature.{v}} (I : Interpretation σ Bool) where
  /-- Nullary operation symbol computing the Boolean constant `b`. -/
  constOp : Bool → σ.Op
  /-- Operation symbol computing negation when fed repeated copies of a wire. -/
  notOp : σ.Op
  /-- Binary operation symbol computing conjunction. -/
  andOp : σ.Op
  /-- Binary operation symbol computing disjunction. -/
  orOp : σ.Op
  /-- Each constant gate has arity `0`. -/
  arity_constOp : ∀ b, σ.Arity (constOp b) = 0
  /-- `notOp` has positive arity so wire depth is preserved. -/
  one_le_arity_notOp : 1 ≤ σ.Arity notOp
  /-- `andOp` has arity `2`. -/
  arity_andOp : σ.Arity andOp = 2
  /-- `orOp` has arity `2`. -/
  arity_orOp : σ.Arity orOp = 2
  /-- `constOp b` evaluates to `b`. -/
  eval_constOp : ∀ b args, I (constOp b) args = b
  /-- `notOp` negates any bit repeated across all of its inputs. -/
  eval_notOp : ∀ b, I notOp (fun _ => b) = !b
  /-- `andOp` evaluates to binary conjunction. -/
  eval_andOp : ∀ args,
    I andOp args =
      (args (Fin.cast arity_andOp.symm 0) && args (Fin.cast arity_andOp.symm 1))
  /-- `orOp` evaluates to binary disjunction. -/
  eval_orOp : ∀ args,
    I orOp args =
      (args (Fin.cast arity_orOp.symm 0) || args (Fin.cast arity_orOp.symm 1))

namespace DeMorganEmbed

/-- Identity De Morgan embedding on `Boolean.interpretation`. -/
def boolean : DeMorganEmbed Boolean.interpretation where
  constOp := .const
  notOp := .not
  andOp := .and
  orOp := .or
  arity_constOp _ := rfl
  one_le_arity_notOp := le_rfl
  arity_andOp := rfl
  arity_orOp := rfl
  eval_constOp _ _ := rfl
  eval_notOp _ := rfl
  eval_andOp _ := rfl
  eval_orOp _ := rfl

/-- Canonical 1-to-1 De Morgan embedding into the binary full basis `fullSignature 2 Bool`,
realizing `NOT` by the binary gate `t ↦ !t 0` reading its input wire twice. -/
def fullBinary : DeMorganEmbed (fullInterpretation (k := 2) (Carrier := Bool)) where
  constOp := .con
  notOp := .fn fun t => !t 0
  andOp := .fn fun t => t 0 && t 1
  orOp := .fn fun t => t 0 || t 1
  arity_constOp _ := rfl
  one_le_arity_notOp := by decide
  arity_andOp := rfl
  arity_orOp := rfl
  eval_constOp _ _ := rfl
  eval_notOp _ := rfl
  eval_andOp _ := rfl
  eval_orOp _ := rfl

/-- Canonical 1-to-1 De Morgan embedding from any meaning-preserving `Boolean.signature.Hom σ`. -/
def ofSignatureHom {σ : Signature.{v}} {I : Interpretation σ Bool}
    (φ : Boolean.signature.Hom σ) [hφ : φ.Preserves Boolean.interpretation I] :
    DeMorganEmbed I where
  constOp b := φ (.const b)
  notOp := φ .not
  andOp := φ .and
  orOp := φ .or
  arity_constOp b := φ.arity_eq (.const b)
  one_le_arity_notOp := (φ.arity_eq .not).symm.le
  arity_andOp := φ.arity_eq .and
  arity_orOp := φ.arity_eq .or
  eval_constOp b args := by
    have h := hφ.interpret_eq (.const b) (fun i => args (Fin.cast (φ.arity_eq (.const b)).symm i))
    simpa only [Fin.cast_cast, Fin.cast_eq_self, Boolean.interpretation] using h
  eval_notOp b := by
    have h := hφ.interpret_eq .not (fun _ => b)
    simpa only [Boolean.interpretation] using h
  eval_andOp args := by
    have h := hφ.interpret_eq .and (fun i => args (Fin.cast (φ.arity_eq .and).symm i))
    simpa only [Fin.cast_cast, Fin.cast_eq_self, Boolean.interpretation] using h
  eval_orOp args := by
    have h := hφ.interpret_eq .or (fun i => args (Fin.cast (φ.arity_eq .or).symm i))
    simpa only [Fin.cast_cast, Fin.cast_eq_self, Boolean.interpretation] using h

/-- Canonical 1-to-1 De Morgan embedding into `Unbounded.extSignature` for any extra gate family
`g : ∀ m, BooleanFunction m` (covering both `ACC⁰[q]` and `TC⁰`). -/
def ext (g : ∀ m, BooleanFunction m) :
    DeMorganEmbed (Unbounded.extInterpretation g) :=
  haveI : (Unbounded.toExt.comp Unbounded.deMorganToUnbounded).Preserves
      Boolean.interpretation (Unbounded.extInterpretation g) :=
    Signature.Hom.Preserves.comp (Unbounded.preserves_toExt g)
      Unbounded.preserves_deMorganToUnbounded
  ofSignatureHom (Unbounded.toExt.comp Unbounded.deMorganToUnbounded)

/-- Canonical 1-to-1 De Morgan embedding into `thresholdSignature W`
(`B₂ ∪ SYM ∪ LTF_W ∪ ETHR_W`). -/
def threshold (W : ℕ) : DeMorganEmbed (thresholdInterpretation W) where
  constOp := .con
  notOp := .bin fun t => !t 0
  andOp := .bin fun t => t 0 && t 1
  orOp := .bin fun t => t 0 || t 1
  arity_constOp _ := rfl
  one_le_arity_notOp := (show 1 ≤ 2 by decide)
  arity_andOp := rfl
  arity_orOp := rfl
  eval_constOp _ _ := rfl
  eval_notOp _ := rfl
  eval_andOp _ := rfl
  eval_orOp _ := rfl

section Translate

variable {σ : Signature.{v}} {I : Interpretation σ Bool}

/-- Translate a single De Morgan program line into `σ`. -/
def embedLine (E : DeMorganEmbed I) {n g : ℕ} : Line Boolean.signature n g → Line σ n g
  | ⟨.const b, _⟩ =>
    ⟨E.constOp b, fun a => absurd (a.isLt.trans_eq (E.arity_constOp b)) (Nat.not_lt_zero _)⟩
  | ⟨.not, wires⟩ =>
    ⟨E.notOp, fun _ => wires 0⟩
  | ⟨.and, wires⟩ =>
    ⟨E.andOp, fun a => wires (Fin.cast E.arity_andOp a)⟩
  | ⟨.or, wires⟩ =>
    ⟨E.orOp, fun a => wires (Fin.cast E.arity_orOp a)⟩

private theorem eval_embedLine (E : DeMorganEmbed I) {n g : ℕ}
    (line : Line Boolean.signature n g) (x : Fin n → Bool) (gates : Fin g → Bool) :
    (E.embedLine line).eval I x gates = line.eval Boolean.interpretation x gates := by
  rcases line with ⟨op, wires⟩
  cases op with
  | const b =>
    exact E.eval_constOp b _
  | not =>
    exact E.eval_notOp (Wire.elim x gates (wires 0))
  | and =>
    have h := E.eval_andOp fun a => Wire.elim x gates (wires (Fin.cast E.arity_andOp a))
    simpa only [embedLine, Line.eval, Function.comp_def, Boolean.interpretation, Fin.cast_cast,
      Fin.cast_eq_self] using h
  | or =>
    have h := E.eval_orOp fun a => Wire.elim x gates (wires (Fin.cast E.arity_orOp a))
    simpa only [embedLine, Line.eval, Function.comp_def, Boolean.interpretation, Fin.cast_cast,
      Fin.cast_eq_self] using h

private theorem line_depth_le_of_forall.{w} {σ₁ : Signature.{v}} {σ₂ : Signature.{w}} {n g : ℕ}
    (l₁ : Line σ₁ n g) (l₂ : Line σ₂ n g) (depths : Wire n g → ℕ)
    (h : ∀ a : Fin (σ₁.Arity l₁.op), ∃ b : Fin (σ₂.Arity l₂.op), l₁.wires a = l₂.wires b) :
    l₁.depth depths ≤ l₂.depth depths := by
  have hpos := l₂.depth_pos depths
  have heq : l₂.depth depths = (l₂.depth depths - 1) + 1 := (Nat.sub_add_cancel hpos).symm
  rw [heq, Line.depth_le_add_one_iff]
  intro a
  obtain ⟨b, hb⟩ := h a
  rw [hb]
  have hlt := l₂.wireDepth_lt_depth depths b
  omega

private theorem depth_embedLine (E : DeMorganEmbed I) {n g : ℕ}
    (line : Line Boolean.signature n g) (depths : Wire n g → ℕ) :
    (E.embedLine line).depth depths = line.depth depths := by
  rcases line with ⟨op, wires⟩
  refine le_antisymm
    (line_depth_le_of_forall (E.embedLine ⟨op, wires⟩) ⟨op, wires⟩ depths ?_)
    (line_depth_le_of_forall ⟨op, wires⟩ (E.embedLine ⟨op, wires⟩) depths ?_)
  · cases op with
    | const b =>
      intro a
      exact absurd (a.isLt.trans_eq (E.arity_constOp b)) (Nat.not_lt_zero _)
    | not => exact fun _ => ⟨0, rfl⟩
    | and => exact fun a => ⟨Fin.cast E.arity_andOp a, rfl⟩
    | or => exact fun a => ⟨Fin.cast E.arity_orOp a, rfl⟩
  · cases op with
    | const b =>
      intro a
      exact nomatch a
    | not =>
      intro i
      have hi : i = 0 := Subsingleton.elim i 0
      subst hi
      exact ⟨⟨0, E.one_le_arity_notOp⟩, rfl⟩
    | and =>
      intro a
      exact ⟨Fin.cast E.arity_andOp.symm a,
        by simp only [embedLine, Fin.cast_cast, Fin.cast_eq_self]⟩
    | or =>
      intro a
      exact ⟨Fin.cast E.arity_orOp.symm a,
        by simp only [embedLine, Fin.cast_cast, Fin.cast_eq_self]⟩

/-- Embed a De Morgan circuit into `σ` line by line with zero gate or depth overhead. -/
def embedCircuit (E : DeMorganEmbed I) {n m : ℕ} (c : Circuit Boolean.signature n m) :
    Circuit σ n m :=
  c.mapLines E.embedLine

/-- `embedCircuit` preserves exact gate count. -/
@[simp] theorem size_embedCircuit (E : DeMorganEmbed I) {n m : ℕ}
    (c : Circuit Boolean.signature n m) :
    (E.embedCircuit c).size = c.size :=
  c.size_mapLines

/-- `embedCircuit` preserves exact circuit depth. -/
@[simp] theorem depth_embedCircuit (E : DeMorganEmbed I) {n m : ℕ}
    (c : Circuit Boolean.signature n m) :
    (E.embedCircuit c).depth = c.depth :=
  c.depth_mapLines E.depth_embedLine

/-- `embedCircuit` computes the exact same function under `I` as `c` under
`Boolean.interpretation`. -/
@[simp] theorem eval_embedCircuit (E : DeMorganEmbed I) {n m : ℕ}
    (c : Circuit Boolean.signature n m) (x : Fin n → Bool) :
    (E.embedCircuit c).eval I x = c.eval Boolean.interpretation x :=
  congrFun (c.eval_mapLines E.eval_embedLine) x

private def embedGateCode (E : DeMorganEmbed I) (g : Boolean.Op × List ℕ) : σ.Op × List ℕ :=
  match g.1 with
  | .const b => (E.constOp b, [])
  | .not => (E.notOp, List.replicate (σ.Arity E.notOp) (g.2.getD 0 0))
  | .and => (E.andOp, g.2)
  | .or => (E.orOp, g.2)

/-- Raw circuit-code translation corresponding to `embedCircuit`. -/
def embedCode (E : DeMorganEmbed I) (code : List (Boolean.Op × List ℕ) × List ℕ) :
    List (σ.Op × List ℕ) × List ℕ :=
  (code.1.map E.embedGateCode, code.2)

private theorem code_embedLine (E : DeMorganEmbed I) {n g : ℕ}
    (line : Line Boolean.signature n g) :
    (E.embedLine line).code = E.embedGateCode line.code := by
  rcases line with ⟨op, wires⟩
  cases op with
  | const b =>
    refine Prod.ext rfl (List.eq_nil_iff_forall_not_mem.mpr fun x hx => ?_)
    obtain ⟨a, rfl⟩ := List.mem_ofFn.mp hx
    exact absurd (a.isLt.trans_eq (E.arity_constOp b)) (Nat.not_lt_zero _)
  | not =>
    refine Prod.ext rfl ?_
    dsimp only [embedLine, Line.code, embedGateCode]
    rw [List.ofFn_succ, List.ofFn_zero, List.getD_cons_zero]
    exact List.ext_getElem (by simp only [List.length_ofFn, List.length_replicate]) fun i _ _ => by
      simp only [List.getElem_ofFn, List.getElem_replicate]
  | and =>
    refine Prod.ext rfl ?_
    dsimp only [embedLine, Line.code, embedGateCode]
    exact List.ext_getElem (by simp only [List.length_ofFn, E.arity_andOp]) fun i _ _ => by
      simp only [List.getElem_ofFn]
      rfl
  | or =>
    refine Prod.ext rfl ?_
    dsimp only [embedLine, Line.code, embedGateCode]
    exact List.ext_getElem (by simp only [List.length_ofFn, E.arity_orOp]) fun i _ _ => by
      simp only [List.getElem_ofFn]
      rfl

private theorem code_mapLines_embedLine (E : DeMorganEmbed I) {n g : ℕ}
    (p : Program Boolean.signature n g) :
    (p.mapLines E.embedLine).code = p.code.map E.embedGateCode := by
  induction p with
  | empty => rfl
  | gate p line ih =>
    simp only [Program.mapLines_gate, Program.code_gate, ih, List.map_append, List.map_cons,
      List.map_nil, code_embedLine]

/-- The serialized code of `E.embedCircuit c` equals `E.embedCode c.code`. -/
theorem code_embedCircuit (E : DeMorganEmbed I) {n m : ℕ} (c : Circuit Boolean.signature n m) :
    (E.embedCircuit c).code = E.embedCode c.code :=
  Prod.ext (E.code_mapLines_embedLine c.program) rfl

end Translate

/-- **Uniform polynomial-time translation of De Morgan circuit codes** into any signature `σ`
equipped with `E : DeMorganEmbed I` and an operation encoding `encOp : σ.Op ↪ List Bool` (with no
finiteness requirement on `σ.Op`). -/
theorem computableInPolyTime_embedCode {σ : Signature} {I : Interpretation σ Bool}
    (E : DeMorganEmbed I) (encOp : σ.Op ↪ List Bool) {α : Type} {enc : α ↪ List Bool}
    {code : α → List (Boolean.Op × List ℕ) × List ℕ}
    (hcode : ComputableInPolyTime code enc Boolean.encCode) :
    ComputableInPolyTime (fun a => E.embedCode (code a)) enc (Circuit.encCode encOp) := by
  open ComputableInPolyTime in
  have hgate : ComputableInPolyTime E.embedGateCode Boolean.encGate (Circuit.encGate encOp) := by
    have htag : ComputableInPolyTime Prod.fst Boolean.encGate Boolean.encOp := fst _ _
    have hargs : ComputableInPolyTime Prod.snd Boolean.encGate (encList encNat) := snd _ _
    have hw0 : ComputableInPolyTime (fun g : Boolean.Op × List ℕ => g.2.getD 0 0)
        Boolean.encGate encNat :=
      listGetD_binary 0 hargs (const 0)
    have hrep (k : ℕ) : ComputableInPolyTime
        (fun g : Boolean.Op × List ℕ => List.replicate k (g.2.getD 0 0))
        Boolean.encGate (encList encNat) := by
      induction k with
      | zero => exact const []
      | succ k ih => exact hw0.cons' ih
    refine (finite_cases (tagEncoding := Boolean.encOp)
      (branch := fun op (g : Boolean.Op × List ℕ) =>
        match op with
        | .const b => (E.constOp b, [])
        | .not => (E.notOp, List.replicate (σ.Arity E.notOp) (g.2.getD 0 0))
        | .and => (E.andOp, g.2)
        | .or => (E.orOp, g.2))
      htag fun op => ?_).of_enc_eq fun _ => rfl
    cases op with
    | const b => exact (const (E.constOp b)).prod (const [])
    | not => exact (const E.notOp).prod (hrep (σ.Arity E.notOp))
    | and => exact (const E.andOp).prod hargs
    | or => exact (const E.orOp).prod hargs
  exact (hgate.map.comp hcode.fst').prod hcode.snd'

end DeMorganEmbed

end DeMorganEmbed

/-! ### Succinct 3-CNF expansion and bad-clause circuit over `(σ, I)` -/

section BadClause

universe v

variable {σ : Signature.{v}} (I : Interpretation σ Bool) {q r : ℕ}

/-- The 3-literal clause at address `idx` decoded by a `σ`-circuit `D` on `q` inputs under `I`,
using the interleaved `(address, sign)` layout of `SuccinctVerifier`. -/
@[expose] def clauseI (D : Circuit σ q (3 * (r + 1))) (idx : BitString q) :
    Clause (BitString r) :=
  List.ofFn fun j : Fin 3 =>
    (fun i => D.eval I idx (SuccinctVerifier.addressWire r j i),
      D.eval I idx (SuccinctVerifier.signWire r j))

/-- Expand all `2 ^ q` clause addresses of a `σ`-decoder `D` into a 3-CNF over `BitString r`. -/
@[expose] def toCNFI (D : Circuit σ q (3 * (r + 1))) : CNF (BitString r) :=
  (BitString.enum q).map (clauseI I D)

/-- Every decoded clause has length `3`. -/
@[simp] theorem length_clauseI (D : Circuit σ q (3 * (r + 1))) (idx : BitString q) :
    (clauseI I D idx).length = 3 := by
  simp only [clauseI, List.length_ofFn]

/-- `toCNFI I D` holds under `a` iff every clause address is satisfied. -/
theorem eval_toCNFI_eq_true_iff (D : Circuit σ q (3 * (r + 1))) (a : BitString r → Bool) :
    (toCNFI I D).eval a = true ↔ ∀ idx : BitString q, (clauseI I D idx).eval a = true := by
  simp only [toCNFI, CNF.eval_map_eq_true_iff, BitString.mem_enum, forall_const]

/-- On an embedded De Morgan decoder `E.embedCircuit D₀`, `toCNFI` agrees identically with
`SuccinctVerifier.toCNF D₀`. -/
@[simp] theorem toCNFI_embedCircuit (E : DeMorganEmbed I)
    (D₀ : Circuit Boolean.signature q (3 * (r + 1))) :
    toCNFI I (E.embedCircuit D₀) = SuccinctVerifier.toCNF D₀ := by
  simp only [toCNFI, SuccinctVerifier.toCNF, List.map_inj_left]
  intro idx _
  simp only [clauseI, SuccinctVerifier.clause, E.eval_embedCircuit]

variable {I}

/-- Fixed 17-gate, depth-`≤ 5` three-literal violation gadget lifted into `σ` via `E`. -/
private def violationGadget (E : DeMorganEmbed I) : Circuit σ 6 1 :=
  E.embedCircuit SuccinctVerifier.violationTest.toCircuit

private theorem size_violationGadget (E : DeMorganEmbed I) : (violationGadget E).size = 17 := by
  simp only [violationGadget, DeMorganEmbed.size_embedCircuit, Formula.size_toCircuit,
    SuccinctVerifier.size_violationTest]

private theorem depth_violationGadget_le (E : DeMorganEmbed I) :
    (violationGadget E).depth ≤ 5 := by
  rw [violationGadget, DeMorganEmbed.depth_embedCircuit]
  exact SuccinctVerifier.violationTest.depth_toCircuit_le.trans (by decide)

private theorem eval_violationGadget (E : DeMorganEmbed I) (values signs : Fin 3 → Bool) :
    (violationGadget E).eval I (Fin.append values signs) 0 =
      ((values 0 ^^ signs 0) && ((values 1 ^^ signs 1) && (values 2 ^^ signs 2))) := by
  rw [violationGadget, E.eval_embedCircuit, Formula.eval_toCircuit]
  exact SuccinctVerifier.eval_violationTest values signs

/-- **Parametric bad-clause circuit** over `(σ, I)`: runs the decoder `D` once, evaluates three
copies of the witness circuit `W` on the decoded variable addresses, and tests whether all three
literals are violated. -/
def badClauseI (E : DeMorganEmbed I) (D : Circuit σ q (3 * (r + 1))) (W : Circuit σ r 1) :
    Circuit σ q 1 :=
  ((violationGadget E).comp
    ((Circuit.pi fun j : Fin 3 =>
        W.comp (Circuit.wiring σ (SuccinctVerifier.addressWire r j))).append
      (Circuit.wiring σ (SuccinctVerifier.signWire r)))).comp D

/-- **Exact gate count of `badClauseI`.** -/
@[simp] theorem size_badClauseI (E : DeMorganEmbed I) (D : Circuit σ q (3 * (r + 1)))
    (W : Circuit σ r 1) :
    (badClauseI E D W).size = D.size + 3 * W.size + 17 := by
  simp only [badClauseI, Circuit.size_comp, Circuit.size_append, Circuit.size_pi,
    Circuit.size_wiring, add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, size_violationGadget]
  omega

/-- **Additive depth bound of `badClauseI`.** -/
theorem depth_badClauseI_le (E : DeMorganEmbed I) (D : Circuit σ q (3 * (r + 1)))
    (W : Circuit σ r 1) :
    (badClauseI E D W).depth ≤ D.depth + W.depth + 5 := by
  unfold badClauseI
  let wAddr (j : Fin 3) := Circuit.wiring σ (SuccinctVerifier.addressWire r j)
  let wSign := Circuit.wiring σ (SuccinctVerifier.signWire r)
  let piC := Circuit.pi fun j : Fin 3 => W.comp (wAddr j)
  have hpi : piC.depth ≤ W.depth :=
    Circuit.depth_pi_le _ fun j => by
      simpa only [wAddr, Circuit.depth_wiring, add_zero] using Circuit.depth_comp_le W (wAddr j)
  have happ : (piC.append wSign).depth ≤ W.depth :=
    hpi.trans' (by simpa only [wSign, Circuit.depth_wiring, Nat.max_zero] using
      Circuit.depth_append_le piC wSign)
  have houter := Circuit.depth_comp_le ((violationGadget E).comp (piC.append wSign)) D
  have hmid := Circuit.depth_comp_le (violationGadget E) (piC.append wSign)
  have hv := depth_violationGadget_le E
  change (((violationGadget E).comp (piC.append wSign)).comp D).depth ≤ _
  omega

/-- **Pointwise semantics of `badClauseI`**: outputs `true` on `idx` iff `W`'s truth table falsifies
`clauseI I D idx`. -/
theorem eval_badClauseI (E : DeMorganEmbed I) (D : Circuit σ q (3 * (r + 1)))
    (W : Circuit σ r 1) (idx : BitString q) :
    (badClauseI E D W).eval I idx 0 =
      !(clauseI I D idx).eval (fun y => W.eval I y 0) := by
  simp only [badClauseI, Circuit.eval_comp, Circuit.eval_append, Circuit.eval_pi,
    Circuit.eval_wiring, eval_violationGadget, Function.comp_def]
  simp only [clauseI, List.ofFn_succ, List.ofFn_zero, Clause.eval_cons, Clause.eval_nil,
    Literal.eval_mk, Bool.or_false]
  simp only [← Bool.bne_eq_xor, bne, Bool.not_or, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]

/-- **Exact `satCount` of `badClauseI`**: equals the number of clause addresses violated by `W`'s
truth table. -/
theorem satCount_badClauseI (E : DeMorganEmbed I) (D : Circuit σ q (3 * (r + 1)))
    (W : Circuit σ r 1) :
    (badClauseI E D W).satCount I =
      (Finset.univ.filter fun idx : BitString q =>
        (clauseI I D idx).eval (fun y => W.eval I y 0) = false).card := by
  simp only [Circuit.satCount, eval_badClauseI, Bool.not_eq_true']

/-- `badClauseI E D W` has zero satisfying inputs iff `W`'s truth table satisfies `toCNFI I D`. -/
theorem satCount_badClauseI_eq_zero_iff (E : DeMorganEmbed I) (D : Circuit σ q (3 * (r + 1)))
    (W : Circuit σ r 1) :
    (badClauseI E D W).satCount I = 0 ↔
      (toCNFI I D).eval (fun y => W.eval I y 0) = true := by
  rw [satCount_badClauseI, Finset.card_eq_zero, Finset.filter_eq_empty_iff, eval_toCNFI_eq_true_iff]
  simp only [Finset.mem_univ, forall_const, Bool.not_eq_false]

/-- `badClauseI E D W` is unsatisfiable (`∉ SignatureCircuitSAT I`) iff `W`'s truth table satisfies
`toCNFI I D`. -/
theorem not_mem_SignatureCircuitSAT_badClauseI_iff (E : DeMorganEmbed I)
    (D : Circuit σ q (3 * (r + 1))) (W : Circuit σ r 1) :
    (⟨q, badClauseI E D W⟩ ∉ SignatureCircuitSAT I) ↔
      (toCNFI I D).eval (fun y => W.eval I y 0) = true := by
  rw [← satCount_badClauseI_eq_zero_iff E D W, mem_SignatureCircuitSAT, ← Circuit.satCount_pos_iff,
    Nat.pos_iff_ne_zero, Classical.not_not]

end BadClause

/-! ### 2. Parametric certificate decoding and uniform polynomial-time compiler -/

section CertCompiler

/-- **Strict polynomial-time `PartialDecoder` for any finite type** under any injective bit-word
encoding `enc : α ↪ List Bool`, scanning the fixed finite list of elements of `α`. -/
noncomputable def partialDecoderOfFinite {α : Type} [Finite α] (enc : α ↪ List Bool) :
    PartialDecoder enc := by
  classical
  let _ := Fintype.ofFinite α
  let elems : List α := Finset.univ.toList
  let cand : List Bool → Option α := fun w =>
    elems.foldr (fun a rest => if enc a = w then some a else rest) none
  have hcand_enc (v : α) : cand (enc v) = some v := by
    have hmem : v ∈ elems := Finset.mem_toList.mpr (Finset.mem_univ v)
    suffices ∀ l : List α, v ∈ l →
        l.foldr (fun a rest => if enc a = enc v then some a else rest) none = some v from
      this elems hmem
    intro l hl
    induction l with
    | nil => nomatch hl
    | cons a l ih =>
      simp only [List.foldr_cons]
      by_cases hav : a = v
      · subst hav; simp only [↓reduceIte]
      · have hne : enc a ≠ enc v := fun h => hav (enc.injective h)
        simp only [hne, ↓reduceIte]
        exact ih (List.mem_of_ne_of_mem (Ne.symm hav) hl)
  have hcomp : ComputableInPolyTime cand encBits (encOption enc) := by
    suffices ∀ l : List α, ComputableInPolyTime
        (fun w => l.foldr (fun a rest => if enc a = w then some a else rest) none)
        encBits (encOption enc) from this elems
    intro l
    induction l with
    | nil => exact ComputableInPolyTime.const none
    | cons a l ih =>
      simpa only [List.foldr_cons, decide_eq_true_eq] using
        ((ComputableInPolyTime.const (enc a)).decide_eq' ComputableInPolyTime.id').ite
          (ComputableInPolyTime.const (some a)) ih
  exact PartialDecoder.checked cand hcand_enc hcomp

private def extOpOfNat : ℕ → Unbounded.ExtOp
  | 0 => .ac .not
  | n + 1 =>
    match n % 3 with
    | 0 => .ac (.and (n / 3))
    | 1 => .ac (.or (n / 3))
    | _ => .gate (n / 3)

private theorem extOpOfNat_toNat (op : Unbounded.ExtOp) : extOpOfNat op.toNat = op := by
  rcases op with (_ | m | m) | m <;> simp only [Unbounded.ExtOp.toNat, extOpOfNat]
  · rw [show 3 * m % 3 = 0 by omega, show 3 * m / 3 = m by omega]; rfl
  · rw [show (3 * m + 1) % 3 = 1 by omega, show (3 * m + 1) / 3 = m by omega]; rfl
  · rw [show (3 * m + 2) % 3 = 2 by omega, show (3 * m + 2) / 3 = m by omega]; rfl

private theorem toNat_extOpOfNat (k : ℕ) : (extOpOfNat k).toNat = k := by
  rcases k with _ | n
  · rfl
  · simp only [extOpOfNat]
    have := Nat.div_add_mod n 3
    have := Nat.mod_lt n (by decide : 0 < 3)
    rcases hm : n % 3 with _ | _ | _ | _ <;> simp only [Unbounded.ExtOp.toNat] <;> omega

/-- Strict polynomial-time `PartialDecoder` for `Unbounded.encExtOp` (`ACC⁰[m]`). -/
def partialDecoderExtOp : PartialDecoder Unbounded.encExtOp :=
  PartialDecoder.ofDecoder
    (Decoder.map Decoder.unary extOpOfNat Unbounded.ExtOp.toNat extOpOfNat_toNat fun k =>
      congrArg encUnary (toNat_extOpOfNat k))

/-- **Logarithmic-wire code-length bound (`O((s + 1) log(r + s + 2))`)**: any single-output circuit
`W : Circuit σ r 1` of gate count `W.size ≤ s`, fan-in `W.FanInAtMost k`, and per-gate operation
encoding length at most `B_op` has canonical `Circuit.encCode encOp` bit length at most
`(s + 1) * (8 * B_op + (8 * k + 6) * (Nat.size (r + s) + 1))`. -/
theorem length_encCode_le_of_fanInAtMost {σ : Signature} (encOp : σ.Op ↪ List Bool)
    {r s k B_op : ℕ} (W : Circuit σ r 1) (hs : W.size ≤ s) (hfan : W.FanInAtMost k)
    (hop : ∀ g ∈ W.code.1, (encOp g.1).length ≤ B_op) :
    (Circuit.encCode encOp W.code).length ≤
      (s + 1) * (8 * B_op + (8 * k + 6) * (Nat.size (r + s) + 1)) := by
  have hwf : Program.IsCodeFrom σ r 0 W.code.1 ∧ W.code.2.length = 1 ∧
      ∀ i ∈ W.code.2, i < r + W.code.1.length :=
    Circuit.isSome_ofCode_iff.mp (by simp only [Circuit.ofCode_code, Option.isSome_some])
  rcases hwf with ⟨hisCode, hout_len, hout_lt⟩
  have hlen_fst : W.code.1.length = W.size := Circuit.length_code_fst W
  set L_w := Nat.size (r + s) with hLw
  have hwire_len {w : ℕ} (hw : w < r + W.size) : (encNat w).length ≤ L_w := by
    rw [length_encNat_eq_size]
    exact Nat.size_le_size (by omega)
  have hgate_len (j : ℕ) (hj : j < W.code.1.length) :
      (delimit (Circuit.encGate encOp W.code.1[j])).length ≤
        2 * (2 * B_op + 1 + k * (2 * L_w + 1)) + 1 := by
    obtain ⟨har, hwires⟩ := hisCode.getElem j hj
    have hg_mem : W.code.1[j] ∈ W.code.1 := List.getElem_mem hj
    have hop_j : (encOp W.code.1[j].1).length ≤ B_op := hop _ hg_mem
    have har_le : W.code.1[j].2.length ≤ k := by
      rw [har]
      have hj' : j < W.size := hlen_fst ▸ hj
      have hcode_eq := Program.code_eq_ofFn_lines W.program
      have hget : W.code.1[j] = (W.program.lines ⟨j, hj'⟩).code := by
        change W.program.code[j] = _
        simp only [hcode_eq, List.getElem_ofFn]
      rw [hget, Line.code_fst]
      exact Program.fanInAtMost_iff.mp hfan ⟨j, hj'⟩
    have hw_list : (encList encNat W.code.1[j].2).length ≤ k * (2 * L_w + 1) := by
      rw [length_encList]
      calc (W.code.1[j].2.map fun w => 2 * (encNat w).length + 1).sum
          ≤ (W.code.1[j].2.map fun _ => 2 * L_w + 1).sum := by
            refine List.sum_le_sum fun w hw => ?_
            have := hwire_len ((hwires w hw).trans_le (by omega))
            omega
        _ = W.code.1[j].2.length * (2 * L_w + 1) := by
            simp only [List.map_const', List.sum_replicate, smul_eq_mul]
        _ ≤ k * (2 * L_w + 1) := Nat.mul_le_mul_right _ har_le
    rw [length_delimit, Circuit.encGate, length_encProd]
    omega
  have hgates_sum : (encList (Circuit.encGate encOp) W.code.1).length ≤
      s * (2 * (2 * B_op + 1 + k * (2 * L_w + 1)) + 1) := by
    rw [length_encList]
    calc (W.code.1.map fun g => 2 * (Circuit.encGate encOp g).length + 1).sum
        ≤ (W.code.1.map fun _ => 2 * (2 * B_op + 1 + k * (2 * L_w + 1)) + 1).sum := by
          refine List.sum_le_sum fun g hg => ?_
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hg
          simpa only [length_delimit] using hgate_len j hj
      _ = W.code.1.length * (2 * (2 * B_op + 1 + k * (2 * L_w + 1)) + 1) := by
          simp only [List.map_const', List.sum_replicate, smul_eq_mul]
      _ ≤ s * (2 * (2 * B_op + 1 + k * (2 * L_w + 1)) + 1) :=
          Nat.mul_le_mul_right _ (hlen_fst ▸ hs)
  have hout_sum : (encList encNat W.code.2).length ≤ 2 * L_w + 1 := by
    obtain ⟨o, ho⟩ := List.length_eq_one_iff.mp hout_len
    rw [ho, encList_cons, encList_nil, List.append_nil, length_delimit]
    have ho_lt : o < r + W.size :=
      hlen_fst ▸ hout_lt o (by rw [ho]; exact List.mem_singleton_self o)
    have := hwire_len ho_lt
    omega
  rw [Circuit.encCode, length_encProd]
  have h1 : 2 * (encList (Circuit.encGate encOp) W.code.1).length + 1 +
      (encList encNat W.code.2).length ≤
      2 * (s * (2 * (2 * B_op + 1 + k * (2 * L_w + 1)) + 1)) + 1 + (2 * L_w + 1) := by
    omega
  refine h1.trans ?_
  nlinarith [Nat.zero_le (s * k), Nat.zero_le (s * L_w), Nat.zero_le (k * L_w)]

/-- Decode a certificate bit string `w` into an admissible `r x`-input single-output `σ`-circuit
`W` satisfying `ok (x, ⟨r x, W⟩) = true`, reading the framed canonical code `unframe w`. Returns
`none` on non-canonical words, invalid wire references, wrong output count, or inadmissible
circuits. -/
def decodeWitness {σ : Signature} {encOp : σ.Op ↪ List Bool}
    (decOp : PartialDecoder encOp) {α : Type} (ok : α × (Σ n, Circuit σ n 1) → Bool)
    (r : α → ℕ) (x : α) (w : List Bool) : Option (Circuit σ (r x) 1) :=
  match (Circuit.partialDecoderCode decOp).decode (undelimit w) with
  | none => none
  | some code =>
    match Circuit.ofCode (σ := σ) (r x) 1 code with
    | none => none
    | some W => if ok (x, ⟨r x, W⟩) then some W else none

/-- Decoding a framed canonical code of an admissible circuit recovers `W` regardless of trailing
padding bits. -/
theorem decodeWitness_frame_append {σ : Signature} {encOp : σ.Op ↪ List Bool}
    (decOp : PartialDecoder encOp) {α : Type} (ok : α × (Σ n, Circuit σ n 1) → Bool)
    (r : α → ℕ) (x : α) (W : Circuit σ (r x) 1) (hok : ok (x, ⟨r x, W⟩) = true)
    (pad : List Bool) :
    decodeWitness decOp ok r x (delimit (Circuit.encCode encOp W.code) ++ pad) = some W := by
  simp only [decodeWitness, undelimit_delimit_append, PartialDecoder.decode_enc,
    Circuit.ofCode_code, hok, ↓reduceIte]

/-- Every circuit accepted by `decodeWitness` satisfies `ok` and has canonical `encCode` bit length
at most `w.length / 2`. -/
theorem spec_of_decodeWitness_eq_some {σ : Signature} {encOp : σ.Op ↪ List Bool}
    {decOp : PartialDecoder encOp} {α : Type} {ok : α × (Σ n, Circuit σ n 1) → Bool}
    {r : α → ℕ} {x : α} {w : List Bool} {W : Circuit σ (r x) 1}
    (h : decodeWitness decOp ok r x w = some W) :
    ok (x, ⟨r x, W⟩) = true ∧ 2 * (Circuit.encCode encOp W.code).length ≤ w.length := by
  unfold decodeWitness at h
  rcases hdec : (Circuit.partialDecoderCode decOp).decode (undelimit w) with _ | code
  · simp only [hdec] at h; cases h
  · simp only [hdec] at h
    rcases hof : Circuit.ofCode (σ := σ) (r x) 1 code with _ | W'
    · simp only [hof] at h; cases h
    · simp only [hof] at h
      split_ifs at h with hok
      obtain rfl := Option.some.inj h
      have hcan :=
        ((Circuit.partialDecoderCode decOp).decode_eq_some_iff (undelimit w) code).mp hdec
      rw [Circuit.code_of_ofCode_eq_some hof, hcan]
      have := length_undelimit_add_dropDelimited_le w
      exact ⟨hok, by omega⟩

/-- Constant-`true` 1-gate `σ`-circuit on `q` inputs built from `E : DeMorganEmbed I`. -/
private def constTrueI {σ : Signature} {I : Interpretation σ Bool} (E : DeMorganEmbed I)
    (q : ℕ) : Circuit σ q 1 :=
  Circuit.oneGate (E.constOp true) fun a =>
    absurd (a.isLt.trans_eq (E.arity_constOp true)) (Nat.not_lt_zero _)

@[simp] private theorem size_constTrueI {σ : Signature} {I : Interpretation σ Bool}
    (E : DeMorganEmbed I) (q : ℕ) : (constTrueI E q).size = 1 :=
  rfl

private theorem depth_constTrueI_le {σ : Signature} {I : Interpretation σ Bool}
    (E : DeMorganEmbed I) (q : ℕ) : (constTrueI E q).depth ≤ 1 := by
  simp only [constTrueI, Circuit.depth_oneGate]
  exact le_rfl

private theorem eval_constTrueI {σ : Signature} {I : Interpretation σ Bool}
    (E : DeMorganEmbed I) (q : ℕ) (idx : BitString q) :
    (constTrueI E q).eval I idx 0 = true := by
  simp only [constTrueI, Circuit.eval_oneGate]
  exact E.eval_constOp true _

private theorem satCount_constTrueI {σ : Signature} {I : Interpretation σ Bool}
    (E : DeMorganEmbed I) (q : ℕ) :
    (constTrueI E q).satCount I = 2 ^ q := by
  simp only [Circuit.satCount, eval_constTrueI, Finset.filter_true_of_mem, implies_true,
    Finset.card_univ, Fintype.card_pi, Fintype.card_bool, Finset.prod_const, Fintype.card_fin]

private theorem code_constTrueI {σ : Signature} {I : Interpretation σ Bool}
    (E : DeMorganEmbed I) (q : ℕ) :
    (constTrueI E q).code = ([(E.constOp true, [])], [q]) := by
  rw [constTrueI, Circuit.code_oneGate]
  refine Prod.ext (congrArg (· :: []) (Prod.ext rfl ?_)) rfl
  exact List.eq_nil_iff_forall_not_mem.mpr fun x hx => by
    obtain ⟨a, rfl⟩ := List.mem_ofFn.mp hx
    exact absurd (a.isLt.trans_eq (E.arity_constOp true)) (Nat.not_lt_zero _)

/-- **Total parametric certificate-verifier circuit**: decodes `w` via `decodeWitness` and emits
`badClauseI E (D x) W`; if `w` is malformed or rejected by `ok`, emits `constTrueI E (q x)` whose
`satCount` is `2 ^ q x` so both exact `CircuitSAT` and gap-UNSAT / `CAPP` verifiers reject `w`. -/
def certificateCircuitI {σ : Signature} {I : Interpretation σ Bool}
    (E : DeMorganEmbed I) {encOp : σ.Op ↪ List Bool} (decOp : PartialDecoder encOp)
    {α : Type} {q r : α → ℕ} (D : ∀ x, Circuit σ (q x) (3 * (r x + 1)))
    (ok : α × (Σ n, Circuit σ n 1) → Bool) (x : α) (w : List Bool) :
    Circuit σ (q x) 1 :=
  match decodeWitness decOp ok r x w with
  | some W => badClauseI E (D x) W
  | none => constTrueI E (q x)

/-- Size and depth cases of `certificateCircuitI` (`constTrueI` or `badClauseI`). -/
theorem size_depth_certificateCircuitI {σ : Signature} {I : Interpretation σ Bool}
    (E : DeMorganEmbed I) {encOp : σ.Op ↪ List Bool} (decOp : PartialDecoder encOp)
    {α : Type} {q r : α → ℕ} (D : ∀ x, Circuit σ (q x) (3 * (r x + 1)))
    (ok : α × (Σ n, Circuit σ n 1) → Bool) (x : α) (w : List Bool) :
    let c := certificateCircuitI E decOp D ok x w
    (c.size = 1 ∧ c.depth ≤ 1) ∨
      ∃ W : Circuit σ (r x) 1, ok (x, ⟨r x, W⟩) = true ∧
        c.size = (D x).size + 3 * W.size + 17 ∧ c.depth ≤ (D x).depth + W.depth + 5 := by
  intro c; dsimp only [c]; unfold certificateCircuitI
  cases h : decodeWitness decOp ok r x w with
  | none => exact Or.inl ⟨size_constTrueI E (q x), depth_constTrueI_le E (q x)⟩
  | some W => exact Or.inr ⟨W, (spec_of_decodeWitness_eq_some h).1,
      size_badClauseI E (D x) W, depth_badClauseI_le E (D x) W⟩

/-- `certificateCircuitI` size bound when `ok` enforces `W.size ≤ s x`. -/
theorem size_certificateCircuitI_le {σ : Signature} {I : Interpretation σ Bool}
    (E : DeMorganEmbed I) {encOp : σ.Op ↪ List Bool} (decOp : PartialDecoder encOp)
    {α : Type} {q r s : α → ℕ} (D : ∀ x, Circuit σ (q x) (3 * (r x + 1)))
    {ok : α × (Σ n, Circuit σ n 1) → Bool}
    (hsize : ∀ x (W : Circuit σ (r x) 1), ok (x, ⟨r x, W⟩) = true → W.size ≤ s x)
    (x : α) (w : List Bool) :
    (certificateCircuitI E decOp D ok x w).size ≤ (D x).size + 3 * s x + 17 := by
  rcases size_depth_certificateCircuitI E decOp D ok x w with ⟨hs, _⟩ | ⟨W, hok, hs, _⟩
  · omega
  · have := hsize x W hok; omega

/-- `certificateCircuitI` depth bound when `ok` enforces `W.depth ≤ dW x`. -/
theorem depth_certificateCircuitI_le {σ : Signature} {I : Interpretation σ Bool}
    (E : DeMorganEmbed I) {encOp : σ.Op ↪ List Bool} (decOp : PartialDecoder encOp)
    {α : Type} {q r dW : α → ℕ} (D : ∀ x, Circuit σ (q x) (3 * (r x + 1)))
    {ok : α × (Σ n, Circuit σ n 1) → Bool}
    (hdepth : ∀ x (W : Circuit σ (r x) 1), ok (x, ⟨r x, W⟩) = true → W.depth ≤ dW x)
    (x : α) (w : List Bool) :
    (certificateCircuitI E decOp D ok x w).depth ≤ (D x).depth + dW x + 5 := by
  rcases size_depth_certificateCircuitI E decOp D ok x w with ⟨_, hd⟩ | ⟨W, hok, _, hd⟩
  · omega
  · have := hdepth x W hok; omega

/-- Any malformed or `ok`-rejected certificate produces `satCount = 2 ^ q x`. -/
theorem satCount_certificateCircuitI_of_decode_eq_none {σ : Signature} {I : Interpretation σ Bool}
    (E : DeMorganEmbed I) {encOp : σ.Op ↪ List Bool} (decOp : PartialDecoder encOp)
    {α : Type} {q r : α → ℕ} (D : ∀ x, Circuit σ (q x) (3 * (r x + 1)))
    (ok : α × (Σ n, Circuit σ n 1) → Bool) {x : α} {w : List Bool}
    (h : decodeWitness decOp ok r x w = none) :
    (certificateCircuitI E decOp D ok x w).satCount I = 2 ^ q x := by
  simp only [certificateCircuitI, h, satCount_constTrueI]

/-- Any certificate decoding to `W` has `satCount` equal to `(badClauseI E (D x) W).satCount I`. -/
theorem satCount_certificateCircuitI_of_decode_eq_some {σ : Signature} {I : Interpretation σ Bool}
    (E : DeMorganEmbed I) {encOp : σ.Op ↪ List Bool} (decOp : PartialDecoder encOp)
    {α : Type} {q r : α → ℕ} (D : ∀ x, Circuit σ (q x) (3 * (r x + 1)))
    (ok : α × (Σ n, Circuit σ n 1) → Bool) {x : α} {w : List Bool} {W : Circuit σ (r x) 1}
    (h : decodeWitness decOp ok r x w = some W) :
    (certificateCircuitI E decOp D ok x w).satCount I = (badClauseI E (D x) W).satCount I := by
  simp only [certificateCircuitI, h]

/-- `certificateCircuitI` has `satCount = 0` iff `w` decodes to an admissible witness circuit `W`
whose truth table satisfies `toCNFI I (D x)`. -/
theorem satCount_certificateCircuitI_eq_zero_iff {σ : Signature} {I : Interpretation σ Bool}
    (E : DeMorganEmbed I) {encOp : σ.Op ↪ List Bool} (decOp : PartialDecoder encOp)
    {α : Type} {q r : α → ℕ} (D : ∀ x, Circuit σ (q x) (3 * (r x + 1)))
    (ok : α × (Σ n, Circuit σ n 1) → Bool) (x : α) (w : List Bool) :
    (certificateCircuitI E decOp D ok x w).satCount I = 0 ↔
      ∃ W : Circuit σ (r x) 1, decodeWitness decOp ok r x w = some W ∧
        (toCNFI I (D x)).eval (fun y => W.eval I y 0) = true := by
  unfold certificateCircuitI
  cases h : decodeWitness decOp ok r x w with
  | none =>
    simp only [satCount_constTrueI, Nat.pow_eq_zero, OfNat.ofNat_ne_zero, false_and,
      reduceCtorEq, exists_false]
  | some W =>
    simp only [Option.some.injEq, exists_eq_left']
    exact satCount_badClauseI_eq_zero_iff E (D x) W

/-- **Exact-length certificate witness equivalence (`satCount = 0` form)**: there exists a
certificate `w` of exact length `2 * L + 1` with `satCount = 0` iff there exists an `ok`-admissible
witness circuit `W` of canonical code length at most `L` satisfying `toCNFI I (D x)`. -/
theorem exists_cert_satCount_eq_zero_iff {σ : Signature} {I : Interpretation σ Bool}
    (E : DeMorganEmbed I) {encOp : σ.Op ↪ List Bool} (decOp : PartialDecoder encOp)
    {α : Type} {q r : α → ℕ} (D : ∀ x, Circuit σ (q x) (3 * (r x + 1)))
    (ok : α × (Σ n, Circuit σ n 1) → Bool) (x : α) (L : ℕ) :
    (∃ w : List Bool, w.length = 2 * L + 1 ∧
      (certificateCircuitI E decOp D ok x w).satCount I = 0) ↔
    ∃ W : Circuit σ (r x) 1, ok (x, ⟨r x, W⟩) = true ∧
      (Circuit.encCode encOp W.code).length ≤ L ∧
      (toCNFI I (D x)).eval (fun y => W.eval I y 0) = true := by
  constructor
  · rintro ⟨w, hwlen, hzero⟩
    obtain ⟨W, hdec, hsat⟩ := (satCount_certificateCircuitI_eq_zero_iff E decOp D ok x w).mp hzero
    obtain ⟨hok, hlen⟩ := spec_of_decodeWitness_eq_some hdec
    exact ⟨W, hok, by omega, hsat⟩
  · rintro ⟨W, hok, hlen, hsat⟩
    set u := Circuit.encCode encOp W.code
    set w := delimit u ++ List.replicate (2 * L + 1 - (delimit u).length) false
    have hflen : (delimit u).length ≤ 2 * L + 1 := by rw [length_delimit]; omega
    refine ⟨w, ?_, (satCount_certificateCircuitI_eq_zero_iff E decOp D ok x w).mpr
      ⟨W, decodeWitness_frame_append decOp ok r x W hok _, hsat⟩⟩
    simp only [w, List.length_append, List.length_replicate]
    omega

/-- Raw code builder matching `(badClauseI E D W).code`. -/
private def badClauseICode {σ : Signature} {I : Interpretation σ Bool} (E : DeMorganEmbed I)
    (q r : ℕ) (Dcode Wcode : List (σ.Op × List ℕ) × List ℕ) :
    List (σ.Op × List ℕ) × List ℕ :=
  let nMid := 3 * (r + 1)
  let c0 := Circuit.compCode nMid Wcode ([], (List.range r).map fun i => 0 * (r + 1) + i)
  let c1 := Circuit.compCode nMid Wcode ([], (List.range r).map fun i => 1 * (r + 1) + i)
  let c2 := Circuit.compCode nMid Wcode ([], (List.range r).map fun i => 2 * (r + 1) + i)
  let piCode := Circuit.appendCodes nMid [c0, c1, c2]
  let signCode : List (σ.Op × List ℕ) × List ℕ :=
    ([], [0 * (r + 1) + r, 1 * (r + 1) + r, 2 * (r + 1) + r])
  let appCode := Circuit.appendCode nMid piCode signCode
  let midCode := Circuit.compCode nMid (violationGadget E).code appCode
  Circuit.compCode q midCode Dcode

private theorem code_badClauseI {σ : Signature} {I : Interpretation σ Bool}
    (E : DeMorganEmbed I) {q r : ℕ} (D : Circuit σ q (3 * (r + 1))) (W : Circuit σ r 1) :
    (badClauseI E D W).code = badClauseICode E q r D.code W.code := by
  have haddr (j : Fin 3) :
      (Circuit.wiring σ (SuccinctVerifier.addressWire r j)).code =
        ([], (List.range r).map fun i => j.val * (r + 1) + i) :=
    Circuit.code_wiring_eq_map fun _ => rfl
  have hsign : (Circuit.wiring σ (SuccinctVerifier.signWire r)).code =
      ([], [0 * (r + 1) + r, 1 * (r + 1) + r, 2 * (r + 1) + r]) := by
    simp only [Circuit.code_wiring, List.ofFn_succ, List.ofFn_zero, SuccinctVerifier.signWire,
      Fin.val_zero, Fin.succ_zero_eq_one, Fin.val_one, Fin.succ_one_eq_two, Fin.val_two]
  unfold badClauseI badClauseICode
  simp only [Circuit.code_comp, Circuit.code_append, Circuit.code_pi, hsign,
    List.ofFn_succ, List.ofFn_zero, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, haddr,
    Fin.val_zero, Fin.val_one, Fin.val_two]

private theorem validRawCode_iff {σ : Signature} (r : ℕ)
    (code : List (σ.Op × List ℕ) × List ℕ) :
    (codeCheck σ r code.1 && decide (code.2.length = 1) &&
        decide (code.2.getD 0 0 < r + code.1.length)) = true ↔
      (Circuit.ofCode (σ := σ) r 1 code).isSome := by
  rw [Circuit.isSome_ofCode_iff, Bool.and_eq_true, Bool.and_eq_true, codeCheck_eq_true_iff]
  rcases code.2 with _ | ⟨a, _ | _⟩ <;> simp

private theorem computableInPolyTime_badClauseICode {σ : Signature} {I : Interpretation σ Bool}
    (E : DeMorganEmbed I) (encOp : σ.Op ↪ List Bool) {γ : Type} {encIn : γ ↪ List Bool}
    {q r : γ → ℕ} {Dcode Wcode : γ → List (σ.Op × List ℕ) × List ℕ}
    (hq : ComputableInPolyTime q encIn encUnary)
    (hr : ComputableInPolyTime r encIn encUnary)
    (hD : ComputableInPolyTime Dcode encIn (Circuit.encCode encOp))
    (hW : ComputableInPolyTime Wcode encIn (Circuit.encCode encOp)) :
    ComputableInPolyTime (fun a => badClauseICode E (q a) (r a) (Dcode a) (Wcode a))
      encIn (Circuit.encCode encOp) := by
  open ComputableInPolyTime in
  have hqBin : ComputableInPolyTime q encIn encNat := unary_to_binary.comp hq
  have hnMid : ComputableInPolyTime (fun a => 3 * (r a + 1)) encIn encUnary := by fun_prop
  have hnMidBin : ComputableInPolyTime (fun a => 3 * (r a + 1)) encIn encNat :=
    unary_to_binary.comp hnMid
  have haddr (k : ℕ) : ComputableInPolyTime
      (fun a => (([] : List (σ.Op × List ℕ)), (List.range (r a)).map fun i => k * (r a + 1) + i))
      encIn (Circuit.encCode encOp) :=
    (const []).prod <|
      mapWithInput (range.comp hr)
        (unary_to_binary.comp
          (show ComputableInPolyTime (fun p : γ × ℕ => k * (r p.1 + 1) + p.2)
            (encProd encIn encUnary) encUnary by
            have hrp : ComputableInPolyTime (fun p : γ × ℕ => r p.1)
                (encProd encIn encUnary) encUnary := hr.comp (fst encIn encUnary)
            exact unary_add' (unary_mul' (const k) (unary_add' hrp (const 1)))
              (snd encIn encUnary)))
  have hc (k : ℕ) := Circuit.computableInPolyTime_compCode hnMidBin hW (haddr k)
  have hpi := Circuit.computableInPolyTime_appendCodes hnMidBin
    ((hc 0).cons' ((hc 1).cons' ((hc 2).cons' (const []))))
  have hs (k : ℕ) : ComputableInPolyTime (fun a => k * (r a + 1) + r a) encIn encNat :=
    unary_to_binary.comp (by fun_prop)
  have hsign : ComputableInPolyTime
      (fun a => (([] : List (σ.Op × List ℕ)),
        [0 * (r a + 1) + r a, 1 * (r a + 1) + r a, 2 * (r a + 1) + r a]))
      encIn (Circuit.encCode encOp) :=
    (const []).prod ((hs 0).cons' ((hs 1).cons' ((hs 2).cons' (const []))))
  exact Circuit.computableInPolyTime_compCode hqBin
    (Circuit.computableInPolyTime_compCode hnMidBin (const (violationGadget E).code)
      (Circuit.computableInPolyTime_appendCode hnMidBin hpi hsign)) hD

/-- **Native `MultiTapeTM` polynomial-time compilation of `certificateCircuitI`** over any
signature `σ` equipped with `E : DeMorganEmbed I`, `decOp : PartialDecoder encOp`, binary arity
certificate `harity`, and polynomial-time witness-admissibility test `ok`. -/
theorem computableInPolyTime_certificateCircuitI {σ : Signature} {I : Interpretation σ Bool}
    (E : DeMorganEmbed I) {encOp : σ.Op ↪ List Bool} (decOp : PartialDecoder encOp)
    (harity : ComputableInPolyTime σ.Arity encOp encNat)
    {α : Type} {enc : α ↪ List Bool} {q r : α → ℕ}
    (D : ∀ x, Circuit σ (q x) (3 * (r x + 1)))
    {ok : α × (Σ n, Circuit σ n 1) → Bool}
    (hq : ComputableInPolyTime q enc encUnary)
    (hr : ComputableInPolyTime r enc encUnary)
    (hD : ComputableInPolyTime (fun x => (D x).code) enc (Circuit.encCode encOp))
    (hok : ComputableInPolyTime ok (encWithCircuit enc encOp) encBool) :
    ComputableInPolyTime
      (fun p : α × List Bool =>
        (⟨q p.1, certificateCircuitI E decOp D ok p.1 p.2⟩ : Σ n, Circuit σ n 1))
      (encWithBits enc) (Circuit.encCircuit encOp 1) := by
  open ComputableInPolyTime in
  let P := α × List Bool
  let encP := encWithBits enc
  let Code := List (σ.Op × List ℕ) × List ℕ
  let encC := Circuit.encCode encOp
  let encRaw := encProd encUnary encC
  let encCirc := Circuit.encCircuit encOp 1
  have hqP : ComputableInPolyTime (fun p : P => q p.1) encP encUnary := hq.comp (fst enc encBits)
  have hrP : ComputableInPolyTime (fun p : P => r p.1) encP encUnary := hr.comp (fst enc encBits)
  have hDP : ComputableInPolyTime (fun p : P => (D p.1).code) encP encC :=
    hD.comp (fst enc encBits)
  have hu : ComputableInPolyTime (fun p : P => undelimit p.2) encP encBits :=
    Internal.DecoderWords.undelimit_degree.computableInPolyTime.comp (snd enc encBits)
  have hdecOpt : ComputableInPolyTime
      (fun p : P => (Circuit.partialDecoderCode decOp).decode (undelimit p.2))
      encP (encOption encC) :=
    (Circuit.partialDecoderCode decOp).computable.comp hu
  -- Validate a decoded raw `code : Code` against `Circuit.ofCode (r p.1) 1`
  let Q := P × Code
  let encQ := encProd encP encC
  have hrQ : ComputableInPolyTime (fun s : Q => r s.1.1) encQ encUnary := hrP.comp (fst encP encC)
  have hcodeQ : ComputableInPolyTime (fun s : Q => s.2) encQ encC := snd encP encC
  have hck := Circuits.computableInPolyTime_codeCheck harity hrQ hcodeQ.fst'
  have hlen1 : ComputableInPolyTime (fun s : Q => decide (s.2.2.length = 1)) encQ encBool :=
    decide_eq' ((length encNat).comp hcodeQ.snd') (const 1)
  have hhead0 : ComputableInPolyTime (fun s : Q => s.2.2.getD 0 0) encQ encNat :=
    listGetD_binary 0 hcodeQ.snd' (const 0)
  have houtLt : ComputableInPolyTime
      (fun s : Q => decide (s.2.2.getD 0 0 < r s.1.1 + s.2.1.length)) encQ encBool :=
    binary_lt' hhead0
      (unary_to_binary.comp (unary_add' hrQ ((length (Circuit.encGate encOp)).comp hcodeQ.fst')))
  have hvalidQ := bool_and' (bool_and' hck hlen1) houtLt
  let typedBody (s : Q) : Option (Σ n, Circuit σ n 1) :=
    (Circuit.ofCode (σ := σ) (r s.1.1) 1 s.2).map fun W => ⟨r s.1.1, W⟩
  have htypedBody : ComputableInPolyTime typedBody encQ (encOption encCirc) := by
    refine (hvalidQ.ite ((optionSome encRaw).comp (hrQ.prod hcodeQ)) (const none)).of_enc_eq
      fun s => ?_
    dsimp only [typedBody, Function.comp_apply, encCirc, encRaw, encC]
    have hval : (codeCheck σ (r s.1.1) s.2.1 && decide (s.2.2.length = 1) &&
        decide (s.2.2.getD 0 0 < r s.1.1 + s.2.1.length)) =
        (Circuit.ofCode (σ := σ) (r s.1.1) 1 s.2).isSome :=
      Bool.eq_iff_iff.mpr (validRawCode_iff (r s.1.1) s.2)
    rw [hval]
    rcases hof : Circuit.ofCode (σ := σ) (r s.1.1) 1 s.2 with _ | W
    · rfl
    · simp only [Option.isSome_some, ↓reduceIte, Option.map_some, encOption_some,
        Circuit.encCircuit_apply, Circuit.code_of_ofCode_eq_some hof, encProd_apply]
  let rawOpt (p : P) : Option (Σ n, Circuit σ n 1) :=
    ((Circuit.partialDecoderCode decOp).decode (undelimit p.2)).elim none fun code =>
      typedBody (p, code)
  have hrawOpt : ComputableInPolyTime rawOpt encP (encOption encCirc) :=
    hdecOpt.optionElimWithInput (body := fun p code => typedBody (p, code)) (const none) htypedBody
  let witnessOpt (p : P) : Option (Σ n, Circuit σ n 1) :=
    (decodeWitness decOp ok r p.1 p.2).map fun W => ⟨r p.1, W⟩
  have hwitnessOpt : ComputableInPolyTime witnessOpt encP (encOption encCirc) := by
    have hpairOk : ComputableInPolyTime
        (fun t : P × (Σ n, Circuit σ n 1) => ok (t.1.1, t.2))
        (encProd encP encCirc) encBool :=
      hok.comp (((fst enc encBits).comp (fst encP encCirc)).prod (snd encP encCirc))
    have hokBody : ComputableInPolyTime
        (fun t : P × (Σ n, Circuit σ n 1) => if ok (t.1.1, t.2) then some t.2 else none)
        (encProd encP encCirc) (encOption encCirc) :=
      hpairOk.ite ((optionSome encCirc).comp (snd encP encCirc)) (const none)
    refine (hrawOpt.optionElimWithInput
      (body := fun p c => if ok (p.1, c) then some c else none)
      (const none) hokBody).of_enc_eq fun p =>
      congrArg (encOption encCirc) ?_
    dsimp only [rawOpt, typedBody, witnessOpt, decodeWitness]
    rcases hdec : (Circuit.partialDecoderCode decOp).decode (undelimit p.2) with _ | code
    · rfl
    · simp only [Option.elim_some]
      rcases hof : Circuit.ofCode (σ := σ) (r p.1) 1 code with _ | W
      · simp only [Option.map_none, Option.elim_none]
      · simp only [Option.map_some, Option.elim_some]
        split_ifs <;> rfl
  have hconstCode : ComputableInPolyTime
      (fun p : P => (q p.1, (constTrueI E (q p.1)).code)) encP encRaw := by
    have h1 : ComputableInPolyTime (fun p : P => (constTrueI E (q p.1)).code) encP encC := by
      simp only [code_constTrueI]
      exact (const [(E.constOp true, ([] : List ℕ))]).prod
        ((unary_to_binary.comp hqP).cons' (const []))
    exact hqP.prod h1
  have hbadBody : ComputableInPolyTime
      (fun t : P × (Σ n, Circuit σ n 1) =>
        (q t.1.1, badClauseICode E (q t.1.1) (r t.1.1) (D t.1.1).code t.2.2.code))
      (encProd encP encCirc) encRaw := by
    have hWcode : ComputableInPolyTime
        (fun t : P × (Σ n, Circuit σ n 1) => t.2.2.code) (encProd encP encCirc) encC :=
      (Circuit.computableInPolyTime_arity_code encOp 1).snd'.comp (snd encP encCirc)
    have hqT := hqP.comp (fst encP encCirc)
    have hrT := hrP.comp (fst encP encCirc)
    have hDT := hDP.comp (fst encP encCirc)
    exact hqT.prod (computableInPolyTime_badClauseICode E encOp hqT hrT hDT hWcode)
  refine (hwitnessOpt.optionElimWithInput
    (body := fun p c => (q p.1, badClauseICode E (q p.1) (r p.1) (D p.1).code c.2.code))
    hconstCode hbadBody).of_enc_eq fun p => ?_
  dsimp only [witnessOpt, certificateCircuitI]
  cases h : decodeWitness decOp ok r p.1 p.2 with
  | none =>
    simp only [Option.map_none, Option.elim_none, Circuit.encCircuit_apply, encRaw, encC]
  | some W =>
    simp only [Option.map_some, Option.elim_some, Circuit.encCircuit_apply, code_badClauseI,
      encRaw, encC]

/-- Pad a single-output `σ`-circuit on `q` inputs with unused trailing dummy inputs up to
`max q n`, preserving gate count, bounding depth, and scaling `satCount` by `2 ^ (max q n - q)`. -/
@[expose] def padInputsI {σ : Signature} {q : ℕ} (c : Circuit σ q 1) (n : ℕ) :
    Circuit σ (max q n) 1 :=
  c.comp (Circuit.wiring σ (Fin.castLE (le_max_left q n)))

/-- `padInputsI` preserves exact gate count. -/
@[simp] theorem size_padInputsI {σ : Signature} {q : ℕ} (c : Circuit σ q 1) (n : ℕ) :
    (padInputsI c n).size = c.size := by
  simp only [padInputsI, Circuit.size_comp, Circuit.size_wiring, zero_add]

/-- `padInputsI` never increases circuit depth. -/
theorem depth_padInputsI_le {σ : Signature} {q : ℕ} (c : Circuit σ q 1) (n : ℕ) :
    (padInputsI c n).depth ≤ c.depth := by
  simpa only [padInputsI, Circuit.depth_wiring, add_zero] using
    Circuit.depth_comp_le c (Circuit.wiring σ (Fin.castLE (le_max_left q n)))

/-- `padInputsI c n` multiplies `c.satCount I` by `2 ^ (max q n - q)`. -/
theorem satCount_padInputsI {σ : Signature} (I : Interpretation σ Bool) {q : ℕ}
    (c : Circuit σ q 1) (n : ℕ) :
    (padInputsI c n).satCount I = 2 ^ (max q n - q) * c.satCount I := by
  classical
  let e : BitString (max q n) ≃ BitString q × BitString (max q n - q) :=
    { toFun := fun z =>
        (fun i => z (Fin.castLE (le_max_left q n) i),
          fun j => z ⟨q + j.val, by omega⟩)
      invFun := fun p k =>
        if hk : k.val < q then p.1 ⟨k.val, hk⟩
        else p.2 ⟨k.val - q, by omega⟩
      left_inv := fun z => by
        funext k
        by_cases hk : k.val < q
        · simp only [hk, ↓reduceDIte, Fin.castLE_mk, Fin.eta]
        · simp only [hk, ↓reduceDIte]
          congr 1
          apply Fin.ext
          dsimp only
          omega
      right_inv := fun ⟨x, y⟩ => by
        ext i
        · simp only [Fin.castLE, i.isLt, ↓reduceDIte, Fin.eta]
        · have hnot : ¬ q + i.val < q := by omega
          simp only [hnot, ↓reduceDIte]
          congr 1
          apply Fin.ext
          dsimp only
          omega }
  simp only [Circuit.satCount, padInputsI, Circuit.eval_comp, Circuit.eval_wiring,
    Function.comp_def]
  have hbij : (Finset.univ.filter fun z : BitString (max q n) =>
      c.eval I (fun i => z (Fin.castLE (le_max_left q n) i)) 0 = true).card =
      ((Finset.univ.filter fun x : BitString q => c.eval I x 0 = true) ×ˢ
        (Finset.univ : Finset (BitString (max q n - q)))).card := by
    refine Finset.card_bij (fun z _ => e z) ?_ ?_ ?_
    · intro z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, e,
        Equiv.coe_fn_mk, and_true] at hz ⊢
      exact hz
    · intro z₁ _ z₂ _ heq
      exact e.injective heq
    · rintro ⟨x, y⟩ hxy
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hxy
      refine ⟨e.symm (x, y), ?_, e.apply_symm_apply (x, y)⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hfst : (fun i => e.symm (x, y) (Fin.castLE (le_max_left q n) i)) = x :=
        congrArg Prod.fst (e.apply_symm_apply (x, y))
      rw [hfst]
      exact hxy.1
  rw [hbij, Finset.card_product, Finset.card_univ, Fintype.card_pi, Fintype.card_bool,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, Nat.mul_comm]

private theorem code_padInputsI {σ : Signature} {q : ℕ} (c : Circuit σ q 1) (n : ℕ) :
    (padInputsI c n).code = Circuit.compCode (max q n) c.code ([], List.range q) := by
  have hw : (Circuit.wiring σ (Fin.castLE (le_max_left q n))).code = ([], List.range q) :=
    (Circuit.code_wiring_eq_map (σ := σ) (f := Fin.castLE (le_max_left q n)) (g := id)
      fun _ => rfl).trans (congrArg (Prod.mk []) (List.map_id _))
  simp only [padInputsI, Circuit.code_comp, hw]

/-- Native polynomial-time compilation of the input-padded certificate circuit
`⟨max (q x) (nPad x), padInputsI (certificateCircuitI E decOp D ok x w) (nPad x)⟩`. -/
theorem computableInPolyTime_padCertificateCircuitI {σ : Signature} {I : Interpretation σ Bool}
    (E : DeMorganEmbed I) {encOp : σ.Op ↪ List Bool} (decOp : PartialDecoder encOp)
    (harity : ComputableInPolyTime σ.Arity encOp encNat)
    {α : Type} {enc : α ↪ List Bool} {q r nPad : α → ℕ}
    (D : ∀ x, Circuit σ (q x) (3 * (r x + 1)))
    {ok : α × (Σ n, Circuit σ n 1) → Bool}
    (hq : ComputableInPolyTime q enc encUnary)
    (hr : ComputableInPolyTime r enc encUnary)
    (hnPad : ComputableInPolyTime nPad enc encUnary)
    (hD : ComputableInPolyTime (fun x => (D x).code) enc (Circuit.encCode encOp))
    (hok : ComputableInPolyTime ok (encWithCircuit enc encOp) encBool) :
    ComputableInPolyTime
      (fun p : α × List Bool =>
        (⟨max (q p.1) (nPad p.1),
          padInputsI (certificateCircuitI E decOp D ok p.1 p.2) (nPad p.1)⟩ :
          Σ n, Circuit σ n 1))
      (encWithBits enc) (Circuit.encCircuit encOp 1) := by
  open ComputableInPolyTime in
  let P := α × List Bool
  let encP := encWithBits enc
  have hcert := computableInPolyTime_certificateCircuitI E decOp harity D hq hr hD hok
  have hcertCode : ComputableInPolyTime
      (fun p : P => (certificateCircuitI E decOp D ok p.1 p.2).code)
      encP (Circuit.encCode encOp) :=
    (Circuit.computableInPolyTime_arity_code encOp 1).snd'.comp hcert
  have hqP : ComputableInPolyTime (fun p : P => q p.1) encP encUnary := hq.comp (fst enc encBits)
  have hnP : ComputableInPolyTime (fun p : P => nPad p.1) encP encUnary :=
    hnPad.comp (fst enc encBits)
  have hmax : ComputableInPolyTime (fun p : P => max (q p.1) (nPad p.1)) encP encUnary :=
    ((unary_le' hqP hnP).ite hnP hqP).of_enc_eq fun p =>
      congrArg encUnary (by
        simp only [decide_eq_true_eq]
        split_ifs with h
        · exact Nat.max_eq_right h
        · exact Nat.max_eq_left (Nat.le_of_not_ge h))
  have hrange : ComputableInPolyTime
      (fun p : P => (([] : List (σ.Op × List ℕ)), List.range (q p.1)))
      encP (Circuit.encCode encOp) :=
    (const []).prod
      ((unary_to_binary.map.comp (range.comp hqP)).of_enc_eq fun _ =>
        congrArg (encList encNat) (by simp only [Function.comp_apply, List.map_id']))
  have hmaxBin : ComputableInPolyTime (fun p : P => max (q p.1) (nPad p.1)) encP encNat :=
    unary_to_binary.comp hmax
  have hcomp := Circuit.computableInPolyTime_compCode hmaxBin hcertCode hrange
  exact (hmax.prod hcomp).of_enc_eq fun p => by
    rw [Circuit.encCircuit_apply, code_padInputsI]

end CertCompiler

/-! ### 3. Parametric `NTIME` simulation, hierarchy transfers, and linear succinct decoding -/

section NTIMETransfer

/-- Language of instances `x` whose succinct 3-CNF `toCNFI I (D x)` has a satisfying assignment
computed by an `ok`-admissible witness circuit `W : Circuit σ (r x) 1` of canonical `encCode` bit
length at most `L x`. -/
def smallWitnessLanguage {σ : Signature} (I : Interpretation σ Bool)
    (encOp : σ.Op ↪ List Bool) {α : Type} {q r : α → ℕ}
    (D : ∀ x, Circuit σ (q x) (3 * (r x + 1)))
    (ok : α × (Σ n, Circuit σ n 1) → Bool) (L : α → ℕ) : Set α :=
  {x | ∃ W : Circuit σ (r x) 1, ok (x, ⟨r x, W⟩) = true ∧
    (Circuit.encCode encOp W.code).length ≤ L x ∧
    (toCNFI I (D x)).eval (fun y => W.eval I y 0) = true}

/-- Membership characterization of `smallWitnessLanguage`. -/
@[simp] theorem mem_smallWitnessLanguage {σ : Signature} (I : Interpretation σ Bool)
    (encOp : σ.Op ↪ List Bool) {α : Type} {q r : α → ℕ}
    (D : ∀ x, Circuit σ (q x) (3 * (r x + 1)))
    (ok : α × (Σ n, Circuit σ n 1) → Bool) (L : α → ℕ) (x : α) :
    x ∈ smallWitnessLanguage I encOp D ok L ↔
      ∃ W : Circuit σ (r x) 1, ok (x, ⟨r x, W⟩) = true ∧
        (Circuit.encCode encOp W.code).length ≤ L x ∧
        (toCNFI I (D x)).eval (fun y => W.eval I y 0) = true :=
  Iff.rfl

/-- Input-padded certificate query built from `(x, w)` with input width `max (q x) (nPad x)`.
Setting `nPad := fun _ => 0` keeps the unpadded input width `q x`. -/
@[expose] def paddedCertificateQuery {σ : Signature} {I : Interpretation σ Bool}
    (E : DeMorganEmbed I) {encOp : σ.Op ↪ List Bool} (decOp : PartialDecoder encOp)
    {α : Type} {q r : α → ℕ} (nPad : α → ℕ) (D : ∀ x, Circuit σ (q x) (3 * (r x + 1)))
    (ok : α × (Σ n, Circuit σ n 1) → Bool) (p : α × List Bool) : Σ n, Circuit σ n 1 :=
  ⟨max (q p.1) (nPad p.1), padInputsI (certificateCircuitI E decOp D ok p.1 p.2) (nPad p.1)⟩

/-- **Unified eventual gap-UNSAT / `CAPP` / `CircuitSAT` / `#CircuitSAT` `NTIME` simulation.**
Given a polynomial-time uniform decoder family `D` and witness-admissibility predicate `ok`, there
exists a polynomial `p` (`PolynomiallyBounded p`, independent of `L`, `gap`, `M₀`, and `unsatTest`)
bounding both the compiler's output circuit encoding length and its running time at
`(enc x).length + L x`, such that any language `H` agreeing with `smallWitnessLanguage` on
instances of encoded length `≥ M₀` (with gap-`gap x` soundness on `x ∉ H`) lies in `NTIME enc t`
whenever `p ((enc x).length + L x) + Tℓ x + TU (paddedCertificateQuery ...) ≤ C_t * t |enc x| + C_t`
above `M₀`. Instances below `M₀` are decided by a finite lookup table with zero certificate bits. -/
theorem exists_poly_mem_NTIME_of_eventual_gapUnsat {σ : Signature} {I : Interpretation σ Bool}
    (E : DeMorganEmbed I) {encOp : σ.Op ↪ List Bool} (decOp : PartialDecoder encOp)
    (harity : ComputableInPolyTime σ.Arity encOp encNat)
    {α : Type} {enc : α ↪ List Bool} {q r nPad : α → ℕ}
    (D : ∀ x, Circuit σ (q x) (3 * (r x + 1)))
    {ok : α × (Σ n, Circuit σ n 1) → Bool}
    (hq : ComputableInPolyTime q enc encUnary)
    (hr : ComputableInPolyTime r enc encUnary)
    (hnPad : ComputableInPolyTime nPad enc encUnary)
    (hD : ComputableInPolyTime (fun x => (D x).code) enc (Circuit.encCode encOp))
    (hok : ComputableInPolyTime ok (encWithCircuit enc encOp) encBool) :
    ∃ p : ℕ → ℕ, PolynomiallyBounded p ∧
      (∀ (L : α → ℕ) (x : α) (w : List Bool), w.length = 2 * L x + 1 →
        (Circuit.encCircuit encOp 1 (paddedCertificateQuery E decOp nPad D ok (x, w))).length ≤
          p ((enc x).length + L x)) ∧
      ∀ {H : Set α} {L gap Tℓ Sℓ : α → ℕ} {unsatTest : (Σ n, Circuit σ n 1) → Bool}
        {TU SU : (Σ n, Circuit σ n 1) → ℕ} {t : ℕ → ℕ} (M₀ C_t : ℕ),
        ComputableInO (fun x => 2 * L x + 1) enc encUnary Tℓ Sℓ →
        ComputableInO unsatTest (Circuit.encCircuit encOp 1) encBool TU SU →
        (∀ x, M₀ ≤ (enc x).length → x ∈ H → x ∈ smallWitnessLanguage I encOp D ok L) →
        (∀ x, M₀ ≤ (enc x).length → x ∉ H → gap x ≤ 2 ^ q x ∧
          ∀ W : Circuit σ (r x) 1, ok (x, ⟨r x, W⟩) = true →
            (Circuit.encCode encOp W.code).length ≤ L x →
            gap x ≤ (badClauseI E (D x) W).satCount I) →
        (∀ x w, M₀ ≤ (enc x).length → w.length = 2 * L x + 1 →
          let c := paddedCertificateQuery E decOp nPad D ok (x, w)
          (c.2.satCount I = 0 → unsatTest c = true) ∧
            (x ∉ H → 2 ^ (max (q x) (nPad x) - q x) * gap x ≤ c.2.satCount I →
              unsatTest c = false)) →
        (∀ x w, M₀ ≤ (enc x).length → w.length = 2 * L x + 1 →
          p ((enc x).length + L x) + Tℓ x +
            TU (paddedCertificateQuery E decOp nPad D ok (x, w)) ≤
            C_t * t (enc x).length + C_t) →
        H ∈ NTIME enc t := by
  classical
  have hcomp_poly : ComputableInPolyTime (paddedCertificateQuery E decOp nPad D ok)
      (encWithBits enc) (Circuit.encCircuit encOp 1) :=
    computableInPolyTime_padCertificateCircuitI E decOp harity D hq hr hnPad hD hok
  obtain ⟨TB, SB, hTB, _, hcompO⟩ := hcomp_poly.exists_computableInO
  obtain ⟨_, d_out, hdeg⟩ := hcomp_poly.exists_degree
  obtain ⟨C_out, hC_out⟩ := hdeg.2
  obtain ⟨CB, dB, hTB_le⟩ := hTB.exists_le
  -- Fixed-degree two-argument length guard `(x, M) ↦ decide ((enc x).length < M)`
  have hgx_gen : ComputableInPolyTime (fun u : α × ℕ => decide ((enc u.1).length < u.2))
      (encProd enc encUnary) encBool :=
    ComputableInPolyTime.unary_lt'
      ((ComputableInPolyTime.encoding_length enc).comp (ComputableInPolyTime.fst enc encUnary))
      (ComputableInPolyTime.snd enc encUnary)
  obtain ⟨Tgx0, Sgx0, hTgx0, _, hgx0O⟩ := hgx_gen.exists_computableInO
  obtain ⟨Cgx, dgx, hTgx0_le⟩ := hTgx0.exists_le
  -- Compiler + encoding + guard polynomial `p` (independent of `L`, `gap`, `M₀`, and `unsatTest`)
  let d_p : ℕ := max (max d_out dB) dgx + 2
  let C_p : ℕ := (C_out + CB + 2 * Cgx + 12) * 3 ^ d_p + 1
  let p : ℕ → ℕ := fun m => C_p * (m + 1) ^ d_p
  have hp_poly : PolynomiallyBounded p := by
    dsimp only [p]
    fun_prop
  have hpair_len {L : α → ℕ} (x : α) (w : List Bool) (hw : w.length = 2 * L x + 1) :
      (encWithBits enc (x, w)).length + 1 ≤ 3 * ((enc x).length + L x + 1) := by
    simp only [encWithBits, length_encProd, encBits_apply, hw]
    omega
  have hp_out (L : α → ℕ) (x : α) (w : List Bool) (hw : w.length = 2 * L x + 1) :
      (Circuit.encCircuit encOp 1 (paddedCertificateQuery E decOp nPad D ok (x, w))).length ≤
        p ((enc x).length + L x) := by
    have h1 := hC_out (x, w)
    have hp1 := hpair_len x w hw
    have hd : d_out ≤ d_p :=
      (le_max_left _ _).trans ((le_max_left _ _).trans (Nat.le_add_right _ _))
    calc (Circuit.encCircuit encOp 1 (paddedCertificateQuery E decOp nPad D ok (x, w))).length
        ≤ C_out * ((encWithBits enc (x, w)).length + 1) ^ d_out := h1
      _ ≤ C_out * (3 * ((enc x).length + L x + 1)) ^ d_p :=
          Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left hp1 d_out).trans
            (Nat.pow_le_pow_right (by omega) hd))
      _ = C_out * 3 ^ d_p * ((enc x).length + L x + 1) ^ d_p := by
          rw [Nat.mul_pow, Nat.mul_assoc]
      _ ≤ p ((enc x).length + L x) :=
          Nat.mul_le_mul_right _ (by
            have : C_out * 3 ^ d_p ≤ (C_out + CB + 2 * Cgx + 12) * 3 ^ d_p :=
              Nat.mul_le_mul_right _ (by omega)
            dsimp only [C_p]
            omega)
  refine ⟨p, hp_poly, hp_out, ?_⟩
  intro H L gap Tℓ Sℓ unsatTest TU SU t M₀ C_t hLO hunsatO hcomp_H hsound_H horacle htime
  -- Finite lookup table `H_fin` on `(enc x).length < M₀`
  let H_fin : List (List Bool) :=
    ((List.range M₀).flatMap BitString.enumList).filter fun u => decide (∃ x ∈ H, enc x = u)
  have hH_fin (x : α) (hx : (enc x).length < M₀) : enc x ∈ H_fin ↔ x ∈ H := by
    simp only [H_fin, List.mem_filter, List.mem_flatMap, List.mem_range, BitString.mem_enumList,
      decide_eq_true_eq]
    refine ⟨fun ⟨_, y, hy, heq⟩ => enc.injective heq ▸ hy, fun hxH => ⟨⟨_, hx, rfl⟩, x, hxH, rfl⟩⟩
  -- Guarded certificate length `ℓ_g x = if (enc x).length < M₀ then 0 else 2 * L x + 1`
  let gx : α → Bool := fun x => decide ((enc x).length < M₀)
  let ℓ_g : α → ℕ := fun x => if (enc x).length < M₀ then 0 else 2 * L x + 1
  have hpairM₀ : ComputableInO (fun x : α => (x, M₀)) enc (encProd enc encUnary)
      (fun x => (enc x).length + (enc x).length) (fun x => (enc x).length + (enc x).length) :=
    (ComputableInO.of_eq (encMid := enc) fun _ => rfl).prod
      (ComputableInO.const (encIn := enc) (encMid := encUnary) M₀)
  have hgxO := (hgx0O.comp hpairM₀).of_enc_eq (g := gx) fun _ => rfl
  have hzeroO : ComputableInO (fun _ : α => (0 : ℕ)) enc encUnary
      (fun x => (enc x).length) (fun x => (enc x).length) :=
    ComputableInO.const 0
  have hℓgO := (hgxO.ite hzeroO hLO).of_enc_eq (g := ℓ_g) fun x => congrArg encUnary (by
    simp only [gx, ℓ_g, decide_eq_true_eq])
  -- Guarded verifier `V (x, w) = if (enc x).length < M₀ then decide (enc x ∈ H_fin) else ...`
  let V : α × List Bool → Bool := fun s =>
    if (enc s.1).length < M₀ then decide (enc s.1 ∈ H_fin)
    else unsatTest (paddedCertificateQuery E decOp nPad D ok s)
  have hgpO := hgxO.comp (ComputableInO.fst enc encBits)
  have hfin_poly : ComputableInPolyTime (fun s : α × List Bool => decide (enc s.1 ∈ H_fin))
      (encWithBits enc) encBool :=
    ComputableInPolyTime.decide_mem (ComputableInPolyTime.const H_fin)
      (ComputableInPolyTime.fst enc encBits).encoding_comp
  obtain ⟨Tf, Sf, hTf, _, hfinO⟩ := hfin_poly.exists_computableInO
  obtain ⟨Cf, df, hTf_le⟩ := hTf.exists_le
  have hVO := (hgpO.ite hfinO (hunsatO.comp hcompO)).of_enc_eq (g := V) fun s =>
    congrArg encBool (by simp only [gx, V, decide_eq_true_eq, Function.comp_apply])
  -- Language agreement `{x | ∃ w, w.length = ℓ_g x ∧ V (x, w) = true} = H`
  have hlang : {x | ∃ w : List Bool, w.length = ℓ_g x ∧ V (x, w) = true} = H := by
    ext x
    change (∃ w : List Bool, w.length = ℓ_g x ∧ V (x, w) = true) ↔ x ∈ H
    by_cases hx : (enc x).length < M₀
    · simp only [ℓ_g, V, hx, ↓reduceIte, List.length_eq_zero_iff, exists_eq_left,
        decide_eq_true_eq, hH_fin x hx]
    · have hge : M₀ ≤ (enc x).length := Nat.le_of_not_lt hx
      simp only [ℓ_g, V, hx, ↓reduceIte]
      constructor
      · rintro ⟨w, hw, hv⟩
        by_contra hxH
        obtain ⟨hgap_le, hbad_ge⟩ := hsound_H x hge hxH
        obtain ⟨_, hfalse⟩ := horacle x w hge hw
        have hge_pad : 2 ^ (max (q x) (nPad x) - q x) * gap x ≤
            (paddedCertificateQuery E decOp nPad D ok (x, w)).2.satCount I := by
          simp only [paddedCertificateQuery, satCount_padInputsI]
          refine Nat.mul_le_mul_left _ ?_
          unfold certificateCircuitI
          cases hdec : decodeWitness decOp ok r x w with
          | none =>
            rw [satCount_constTrueI]
            exact hgap_le
          | some W =>
            obtain ⟨hokW, hlenW⟩ := spec_of_decodeWitness_eq_some hdec
            exact hbad_ge W hokW (by omega)
        rw [hfalse hxH hge_pad] at hv
        cases hv
      · intro hxH
        obtain ⟨w, hw, hzero⟩ :=
          (exists_cert_satCount_eq_zero_iff E decOp D ok x (L x)).mpr (hcomp_H x hge hxH)
        refine ⟨w, hw, (horacle x w hge hw).1 ?_⟩
        simp only [paddedCertificateQuery, satCount_padInputsI, hzero, mul_zero]
  rw [← hlang]
  let B_fin : ℕ := 10 * M₀ + 4 + 2 * (Cgx * (3 * M₀ + 2) ^ dgx) + Cf * (2 * M₀ + 2) ^ df
  let K_M : ℕ := (M₀ + 3) ^ d_p + 1
  let C_total : ℕ := K_M * C_t + B_fin
  refine setOf_exists_mem_NTIME hℓgO hVO (C := C_total) fun x w hw => ?_
  by_cases hx : (enc x).length < M₀
  · -- Small instance `(enc x).length < M₀`: `w = []` and only the finite table branch runs
    have hw0 : w.length = 0 := by simpa only [ℓ_g, hx, ↓reduceIte] using hw
    simp only [gx, hx, decide_true, ↓reduceIte, Function.comp_apply]
    have hpair_sm : (encProd enc encBits (x, w)).length + 1 ≤ 2 * M₀ + 2 := by
      simp only [length_encProd, encBits_apply, hw0]
      omega
    have hpairM_sm : (encProd enc encUnary (x, M₀)).length + 1 ≤ 3 * M₀ + 2 := by
      simp only [length_encProd, encUnary_apply, List.length_replicate]
      omega
    have hgx_sm : Tgx0 (x, M₀) ≤ Cgx * (3 * M₀ + 2) ^ dgx :=
      (hTgx0_le (x, M₀)).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hpairM_sm dgx))
    have hf_sm : Tf (x, w) ≤ Cf * (2 * M₀ + 2) ^ df :=
      (hTf_le (x, w)).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hpair_sm df))
    have hp_sm : (encProd enc encBits (x, w)).length ≤ 2 * M₀ + 1 := by omega
    have hsum : (enc x).length + ((enc x).length + (enc x).length + Tgx0 (x, M₀) + (enc x).length) +
        ((encProd enc encBits (x, w)).length +
          ((enc x).length + (enc x).length + Tgx0 (x, M₀)) + Tf (x, w)) ≤ B_fin := by
      dsimp only [B_fin]
      omega
    exact hsum.trans (by dsimp only [C_total]; omega)
  · -- Large instance `M₀ ≤ (enc x).length`: compiler + guard bounded by `K_M * p (|enc x| + L x)`
    have hge : M₀ ≤ (enc x).length := Nat.le_of_not_lt hx
    have hwL : w.length = 2 * L x + 1 := by simpa only [ℓ_g, hx, ↓reduceIte] using hw
    simp only [gx, hx, decide_false, Bool.false_eq_true, ↓reduceIte, Function.comp_apply]
    set m := (enc x).length + L x
    have hm1 : 1 ≤ m + 1 := Nat.succ_pos m
    have hm_pow : m + 1 ≤ (m + 1) ^ d_p := Nat.le_self_pow (by dsimp only [d_p]; omega) (m + 1)
    have hp1 : (encProd enc encBits (x, w)).length + 1 ≤ 3 * (m + 1) := hpair_len x w hwL
    have hpM : (encProd enc encUnary (x, M₀)).length + 1 ≤ (M₀ + 3) * (m + 1) := by
      simp only [length_encProd, encUnary_apply, List.length_replicate]
      have : 2 * (enc x).length + 1 + M₀ + 1 ≤ (M₀ + 3) * ((enc x).length + 1) := by nlinarith
      exact this.trans (Nat.mul_le_mul_left _ (by omega))
    have hdB : dB ≤ d_p :=
      (le_max_right _ _).trans ((le_max_left _ _).trans (Nat.le_add_right _ _))
    have hdgx : dgx ≤ d_p := (le_max_right _ _).trans (Nat.le_add_right _ _)
    have hTB_m : TB (x, w) ≤ CB * 3 ^ d_p * (m + 1) ^ d_p := by
      calc TB (x, w) ≤ CB * ((encWithBits enc (x, w)).length + 1) ^ dB := hTB_le (x, w)
        _ ≤ CB * (3 * (m + 1)) ^ d_p :=
            Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left hp1 dB).trans
              (Nat.pow_le_pow_right (by omega) hdB))
        _ = CB * 3 ^ d_p * (m + 1) ^ d_p := by rw [Nat.mul_pow, Nat.mul_assoc]
    have hTgx_m : Tgx0 (x, M₀) ≤ Cgx * (M₀ + 3) ^ d_p * (m + 1) ^ d_p := by
      calc Tgx0 (x, M₀) ≤ Cgx * ((encProd enc encUnary (x, M₀)).length + 1) ^ dgx :=
            hTgx0_le (x, M₀)
        _ ≤ Cgx * ((M₀ + 3) * (m + 1)) ^ d_p :=
            Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left hpM dgx).trans
              (Nat.pow_le_pow_right (by omega) hdgx))
        _ = Cgx * (M₀ + 3) ^ d_p * (m + 1) ^ d_p := by rw [Nat.mul_pow, Nat.mul_assoc]
    have hlin_m : (enc x).length + ((enc x).length + (enc x).length) +
        ((encProd enc encBits (x, w)).length + ((enc x).length + (enc x).length)) ≤
        10 * (m + 1) ^ d_p := by
      have : (enc x).length ≤ m := Nat.le_add_right _ _
      have : (encProd enc encBits (x, w)).length ≤ 3 * (m + 1) := by omega
      omega
    have hoverhead : (enc x).length + ((enc x).length + (enc x).length + Tgx0 (x, M₀)) +
        ((encProd enc encBits (x, w)).length +
          ((enc x).length + (enc x).length + Tgx0 (x, M₀)) + TB (x, w)) ≤ K_M * p m := by
      have hKM1 : 1 ≤ (M₀ + 3) ^ d_p := Nat.pow_pos (by omega)
      have h3 : 1 ≤ 3 ^ d_p := Nat.pow_pos (by decide)
      have hCp : 10 + 2 * Cgx + CB * 3 ^ d_p ≤ C_p := by
        have h1 : (10 + 2 * Cgx) * 1 ≤ (10 + 2 * Cgx) * 3 ^ d_p := Nat.mul_le_mul_left _ h3
        have h2 : (10 + 2 * Cgx + CB) * 3 ^ d_p ≤ (C_out + CB + 2 * Cgx + 12) * 3 ^ d_p :=
          Nat.mul_le_mul_right _ (by omega)
        have hdist : (10 + 2 * Cgx + CB) * 3 ^ d_p = (10 + 2 * Cgx) * 3 ^ d_p + CB * 3 ^ d_p :=
          Nat.add_mul _ _ _
        dsimp only [C_p]
        omega
      calc (enc x).length + ((enc x).length + (enc x).length + Tgx0 (x, M₀)) +
            ((encProd enc encBits (x, w)).length +
              ((enc x).length + (enc x).length + Tgx0 (x, M₀)) + TB (x, w))
          ≤ 10 * (m + 1) ^ d_p + 2 * (Cgx * (M₀ + 3) ^ d_p * (m + 1) ^ d_p) +
              CB * 3 ^ d_p * (m + 1) ^ d_p := by omega
        _ ≤ K_M * (10 + 2 * Cgx + CB * 3 ^ d_p) * (m + 1) ^ d_p := by
            dsimp only [K_M]
            nlinarith
        _ ≤ K_M * C_p * (m + 1) ^ d_p :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left K_M hCp)
        _ = K_M * p m := by dsimp only [p]; ring
    have hK1 : 1 ≤ K_M := by dsimp only [K_M]; omega
    have hstep := htime x w hge hwL
    calc (enc x).length + ((enc x).length + (enc x).length + Tgx0 (x, M₀) + Tℓ x) +
          ((encProd enc encBits (x, w)).length +
            ((enc x).length + (enc x).length + Tgx0 (x, M₀)) +
            (TB (x, w) + TU (paddedCertificateQuery E decOp nPad D ok (x, w))))
        ≤ K_M * p m + Tℓ x + TU (paddedCertificateQuery E decOp nPad D ok (x, w)) := by omega
      _ ≤ K_M * (p m + Tℓ x + TU (paddedCertificateQuery E decOp nPad D ok (x, w))) := by
          nlinarith
      _ ≤ K_M * (C_t * t (enc x).length + C_t) := Nat.mul_le_mul_left K_M hstep
      _ = (K_M * C_t) * t (enc x).length + K_M * C_t := by ring
      _ ≤ C_total * t (enc x).length + C_total := by
          refine Nat.add_le_add
            (Nat.mul_le_mul_right _ (by dsimp only [C_total]; omega))
            (by dsimp only [C_total]; omega)

/-- **Infinitely-often hard-witness transfer from `H ∉ NTIME enc t`.** Given any polynomial-time
uniform succinct 3-CNF family `D`, admissibility predicate `ok`, and gap-UNSAT / `CAPP` /
`CircuitSAT` / `#CircuitSAT` procedure `unsatTest` valid above length `M_alg`, if `H ∉ NTIME enc t`
has gap-`gap x` soundness on `x ∉ H`, then **for every length threshold `M₁`** there exists `x ∈ H`
with `M₁ ≤ (enc x).length` admitting no `ok`-admissible witness circuit of canonical code length
at most `L x` satisfying `toCNFI I (D x)`. -/
theorem exists_ge_hard_witness_of_gapUnsat {σ : Signature} {I : Interpretation σ Bool}
    (E : DeMorganEmbed I) {encOp : σ.Op ↪ List Bool} (decOp : PartialDecoder encOp)
    (harity : ComputableInPolyTime σ.Arity encOp encNat)
    {α : Type} {enc : α ↪ List Bool} {H : Set α} {t : ℕ → ℕ}
    (hhard : H ∉ NTIME enc t)
    {q r nPad : α → ℕ} (D : ∀ x, Circuit σ (q x) (3 * (r x + 1)))
    {ok : α × (Σ n, Circuit σ n 1) → Bool}
    (hq : ComputableInPolyTime q enc encUnary)
    (hr : ComputableInPolyTime r enc encUnary)
    (hnPad : ComputableInPolyTime nPad enc encUnary)
    (hD : ComputableInPolyTime (fun x => (D x).code) enc (Circuit.encCode encOp))
    (hok : ComputableInPolyTime ok (encWithCircuit enc encOp) encBool)
    {L gap Tℓ Sℓ : α → ℕ} {unsatTest : (Σ n, Circuit σ n 1) → Bool}
    {TU SU : (Σ n, Circuit σ n 1) → ℕ} (M_alg : ℕ)
    (hLO : ComputableInO (fun x => 2 * L x + 1) enc encUnary Tℓ Sℓ)
    (hunsatO : ComputableInO unsatTest (Circuit.encCircuit encOp 1) encBool TU SU)
    (hsound : ∀ x, M_alg ≤ (enc x).length → x ∉ H → gap x ≤ 2 ^ q x ∧
      ∀ W : Circuit σ (r x) 1, ok (x, ⟨r x, W⟩) = true →
        (Circuit.encCode encOp W.code).length ≤ L x →
        gap x ≤ (badClauseI E (D x) W).satCount I)
    (horacle : ∀ x w, M_alg ≤ (enc x).length → w.length = 2 * L x + 1 →
      let c := paddedCertificateQuery E decOp nPad D ok (x, w)
      (c.2.satCount I = 0 → unsatTest c = true) ∧
        (x ∉ H → 2 ^ (max (q x) (nPad x) - q x) * gap x ≤ c.2.satCount I →
          unsatTest c = false))
    (htime : ∀ p : ℕ → ℕ, PolynomiallyBounded p →
      (∀ x w, w.length = 2 * L x + 1 →
        (Circuit.encCircuit encOp 1 (paddedCertificateQuery E decOp nPad D ok (x, w))).length ≤
          p ((enc x).length + L x)) →
      ∃ M_p C_p : ℕ, ∀ x w, max M_alg M_p ≤ (enc x).length → w.length = 2 * L x + 1 →
        p ((enc x).length + L x) + Tℓ x +
          TU (paddedCertificateQuery E decOp nPad D ok (x, w)) ≤
          C_p * t (enc x).length + C_p) :
    ∀ M₁ : ℕ, ∃ x ∈ H, M₁ ≤ (enc x).length ∧ x ∉ smallWitnessLanguage I encOp D ok L := by
  intro M₁
  by_contra! hall
  obtain ⟨p, hp, hp_out, hsim⟩ := exists_poly_mem_NTIME_of_eventual_gapUnsat E decOp harity D
    hq hr hnPad hD hok
  obtain ⟨M_p, C_p, htime_p⟩ := htime p hp (hp_out L)
  set M₀ := max (max M_alg M_p) M₁
  exact hhard (hsim (H := H) (L := L) (gap := gap) M₀ C_p hLO hunsatO
    (fun x hx hxH => hall x hxH ((le_max_right _ _).trans hx))
    (fun x hx hxnot => hsound x ((le_max_left _ _).trans ((le_max_left _ _).trans hx)) hxnot)
    (fun x w hx hw => horacle x w ((le_max_left _ _).trans ((le_max_left _ _).trans hx)) hw)
    (fun x w hx hw => htime_p x w ((le_max_left _ _).trans hx) hw))

private theorem eventually_poly_nthRoot_le_two_pow_rpow {r_w : ℕ} (hr : 0 < r_w) {ε : ℝ}
    (hlt : (r_w : ℝ)⁻¹ < ε) (C d : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      ((C * (n + 1) ^ d * 2 ^ (d * Nat.nthRoot r_w n) : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) ^ ε) := by
  have hε : 0 < ε := lt_trans (by positivity) hlt
  have hlog := Nat.eventually_mul_log_add_pow_le_rpow (b := 2) Nat.one_lt_two 1 1 1
    (K := (2 * (C.size + d + 1) : ℝ)) (by positivity) hε
  have hdom := Real.eventually_mul_rpow_le_rpow hlt (2 * ((d : ℝ) + 1))
  filter_upwards [hlog, hdom] with n hln hsn
  have hnat : C * (n + 1) ^ d * 2 ^ (d * Nat.nthRoot r_w n) ≤
      2 ^ (C.size + d * (Nat.log 2 (n + 1) + 1) + d * Nat.nthRoot r_w n) := by
    rw [pow_add, pow_add]
    refine Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.lt_size_self C).le ?_)
    calc (n + 1) ^ d ≤ (2 ^ (Nat.log 2 (n + 1) + 1)) ^ d :=
          Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self Nat.one_lt_two (n + 1)).le d
      _ = 2 ^ (d * (Nat.log 2 (n + 1) + 1)) := by rw [← pow_mul, mul_comm]
  have hcast : ((C * (n + 1) ^ d * 2 ^ (d * Nat.nthRoot r_w n) : ℕ) : ℝ) ≤
      (2 : ℝ) ^ (((C.size + d * (Nat.log 2 (n + 1) + 1) + d * Nat.nthRoot r_w n : ℕ) : ℝ)) := by
    rw [Real.rpow_natCast]
    exact_mod_cast hnat
  refine hcast.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
  rw [pow_one] at hln
  push_cast at hln ⊢
  have hmul : 2 * ((d : ℝ) + 1) * (Nat.nthRoot r_w n : ℝ) ≤ (n : ℝ) ^ ε :=
    (mul_le_mul_of_nonneg_left (Nat.cast_nthRoot_le_rpow r_w n hr.ne') (by positivity)).trans hsn
  have hCsz : (C.size : ℝ) ≤ (C.size : ℝ) * ((Nat.log 2 (n + 1) : ℝ) + 1) :=
    le_mul_of_one_le_right (Nat.cast_nonneg _)
      (by linarith [show (0 : ℝ) ≤ Nat.log 2 (n + 1) from Nat.cast_nonneg _])
  nlinarith [show (0 : ℝ) ≤ Nat.nthRoot r_w n from Nat.cast_nonneg _]

/-- **Parametric subexponential-savings hard-witness transfer under quasilinear reductions**
([Williams2014], Theorem 3.2; [Zak1983]). Suppose `unsatTest` distinguishes zero `satCount` from
`satCount ≥ gapOfWidth n_in` on `P_query`-admissible circuits of encoding length `≤ 2 ^ (n_in ^ ε)`
in time `O(2 ^ (n_in - c₀ * n_in ^ δ))` (`0 < ε < δ < 1`). Then Žák's fine nondeterministic
exponential hierarchy `NTIME_two_pow_sub_rpow_ssubset` yields a single hard language
`H ∈ NTIME encBits (fun n => 2 ^ n)` and root `r_w > 0` such that every quasilinear succinct
reduction `(q, r, gap, D, ok)` of `H` preserving `P_query` has infinitely many arbitrarily long
instances `x ∈ H` admitting no `ok`-admissible witness circuit of code length at most
`2 ^ Nat.nthRoot r_w x.length`. Setting `gapOfWidth _ := 1` and `gap _ := 1` recovers exact
`SignatureCircuitSAT I`; setting `gapOfWidth m := ⌈ρ * 2 ^ m⌉₊` recovers `CAPP` / gap-UNSAT. -/
theorem exists_hard_witness_of_subexp_unsat_quasilinear {σ : Signature}
    {I : Interpretation σ Bool} (E : DeMorganEmbed I) {encOp : σ.Op ↪ List Bool}
    (decOp : PartialDecoder encOp) (harity : ComputableInPolyTime σ.Arity encOp encNat)
    {P_query : (Σ n, Circuit σ n 1) → Prop} {gapOfWidth : ℕ → ℕ} {ε δ c₀ : ℝ}
    (hε : 0 < ε) (hεδ : ε < δ) (hδ1 : δ < 1) (hc₀ : 0 < c₀)
    {unsatTest : (Σ n, Circuit σ n 1) → Bool} {TU SU : (Σ n, Circuit σ n 1) → ℕ}
    {M_sat : ℕ}
    (hunsatO : ComputableInO unsatTest (Circuit.encCircuit encOp 1) encBool TU SU)
    (horacle_spec : ∀ c : Σ n, Circuit σ n 1, P_query c →
      ((Circuit.encCircuit encOp 1 c).length : ℝ) ≤ (2 : ℝ) ^ ((c.1 : ℝ) ^ ε) →
      (c.2.satCount I = 0 → unsatTest c = true) ∧
        (gapOfWidth c.1 ≤ c.2.satCount I → unsatTest c = false) ∧
        TU c ≤ M_sat * ⌊(2 : ℝ) ^ ((c.1 : ℝ) - c₀ * (c.1 : ℝ) ^ δ)⌋₊ + M_sat) :
    ∃ (r_w : ℕ) (H : Set (List Bool)),
      0 < r_w ∧ H ∈ NTIME encBits (fun n => 2 ^ n) ∧
      ∀ {q r gap : List Bool → ℕ} (D : ∀ x, Circuit σ (q x) (3 * (r x + 1)))
        {ok : List Bool × (Σ n, Circuit σ n 1) → Bool} (c_q : ℕ),
        ComputableInPolyTime q encBits encUnary →
        ComputableInPolyTime r encBits encUnary →
        ComputableInPolyTime (fun x => (D x).code) encBits (Circuit.encCode encOp) →
        ComputableInPolyTime ok (encWithCircuit encBits encOp) encBool →
        (∀ x w, P_query (paddedCertificateQuery E decOp List.length D ok (x, w))) →
        (∀ x, q x ≤ x.length + c_q * Nat.log 2 (x.length + 2) + c_q) →
        (∀ x, x ∉ H → gap x ≤ 2 ^ q x ∧
          gapOfWidth (max (q x) x.length) ≤ 2 ^ (max (q x) x.length - q x) * gap x ∧
          ∀ W : Circuit σ (r x) 1, ok (x, ⟨r x, W⟩) = true →
            (Circuit.encCode encOp W.code).length ≤ 2 ^ Nat.nthRoot r_w x.length →
            gap x ≤ (badClauseI E (D x) W).satCount I) →
        ∀ M₁ : ℕ, ∃ x ∈ H, M₁ ≤ x.length ∧
          x ∉ smallWitnessLanguage I encOp D ok (fun y => 2 ^ Nat.nthRoot r_w y.length) := by
  set r_w : ℕ := Nat.ceil (2 / ε) + 1
  have hrw_pos : 0 < r_w := Nat.succ_pos _
  have hrw_lt : (r_w : ℝ)⁻¹ < ε := by
    rw [inv_lt_comm₀ (by positivity) hε]
    have : 2 / ε ≤ (Nat.ceil (2 / ε) : ℝ) := Nat.le_ceil _
    have : 1 / ε < 2 / ε := by gcongr; norm_num
    dsimp only [r_w]; push_cast; linarith [one_div ε]
  have hδ_pos : 0 < δ := lt_trans hε hεδ
  have hc₀2_pos : 0 < c₀ / 2 := by positivity
  let tSub : ℕ → ℕ := fun n => ⌊(2 : ℝ) ^ ((n : ℝ) - (c₀ / 2) * (n : ℝ) ^ δ)⌋₊
  have hss := NTIME_two_pow_sub_rpow_ssubset hδ_pos hc₀2_pos
  obtain ⟨H, hH_mem, hH_not⟩ := Set.exists_of_ssubset hss
  refine ⟨r_w, H, hrw_pos, hH_mem, ?_⟩
  intro q r gap D ok c_q hq hr hD hok hP_query hq_le hsound
  -- Certificate length `2 * 2 ^ Nat.nthRoot r_w x.length + 1` in unary
  have hnr_self (k : ℕ) : Nat.nthRoot r_w k ≤ k :=
    (Nat.le_self_pow hrw_pos.ne' _).trans
      (Nat.pow_nthRoot_le (n := r_w) (a := k) (Or.inl hrw_pos.ne'))
  let L : List Bool → ℕ := fun x => 2 ^ Nat.nthRoot r_w x.length
  have hlen_bits : ComputableInPolyTime List.length encBits encUnary :=
    (ComputableInPolyTime.encoding_length encBits).of_enc_eq fun _ => rfl
  have hroot_poly : ComputableInPolyTime (fun x : List Bool => Nat.nthRoot r_w x.length)
      encBits encUnary :=
    ComputableInPolyTime.binary_to_unary_bounded
      (ComputableInPolyTime.binary_nthRoot' (ComputableInPolyTime.const r_w)
        (ComputableInPolyTime.unary_to_binary.comp hlen_bits))
      hlen_bits (fun x => hnr_self x.length)
  obtain ⟨Tr, Sr, hTr, _, hrootO⟩ := hroot_poly.exists_computableInO
  obtain ⟨Cr, dr, hTr_le⟩ := hTr.exists_le
  have h2p1_poly : ComputableInPolyTime (fun k : ℕ => 2 * k + 1) encUnary encUnary := by fun_prop
  obtain ⟨Tm, Sm, hTm, _, hmO⟩ := h2p1_poly.exists_computableInO
  obtain ⟨Cm, dm, hTm_le⟩ := hTm.exists_le
  have hLO : ComputableInO (fun x => 2 * L x + 1) encBits encUnary _ _ :=
    (hmO.comp (ComputableInO.unary_two_pow.comp hrootO)).of_enc_eq fun _ => rfl
  -- Pick `M_enc` from the compiler's output-length polynomial so `horacle_spec` applies
  obtain ⟨p₀, hp₀, hp₀_out, -⟩ := exists_poly_mem_NTIME_of_eventual_gapUnsat E decOp harity D
    hq hr hlen_bits hD hok
  obtain ⟨Cp₀, dp₀, hp₀_le⟩ := polynomiallyBounded_iff_le.mp hp₀
  have h_enc_ev := eventually_poly_nthRoot_le_two_pow_rpow hrw_pos hrw_lt
    (Cp₀ * 2 ^ dp₀) dp₀
  obtain ⟨M_enc, hM_enc⟩ := eventually_atTop.mp h_enc_ev
  have hlen_ok (x w : List Bool) (hx : M_enc ≤ x.length) (hw : w.length = 2 * L x + 1) :
      ((Circuit.encCircuit encOp 1
          (paddedCertificateQuery E decOp List.length D ok (x, w))).length : ℝ) ≤
        (2 : ℝ) ^ (((paddedCertificateQuery E decOp List.length D ok (x, w)).1 : ℝ) ^ ε) := by
    set P := 2 ^ Nat.nthRoot r_w x.length
    have hP1 : 1 ≤ P := Nat.one_le_two_pow
    have h1 := (hp₀_out L x w hw).trans (hp₀_le (x.length + P))
    have h2 : x.length + P + 1 ≤ 2 * (x.length + 1) * P := by nlinarith
    have h3 : Cp₀ * (x.length + P + 1) ^ dp₀ ≤
        (Cp₀ * 2 ^ dp₀) * (x.length + 1) ^ dp₀ * 2 ^ (dp₀ * Nat.nthRoot r_w x.length) := by
      calc Cp₀ * (x.length + P + 1) ^ dp₀
          ≤ Cp₀ * (2 * (x.length + 1) * P) ^ dp₀ :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2 dp₀)
        _ = (Cp₀ * 2 ^ dp₀) * (x.length + 1) ^ dp₀ * P ^ dp₀ := by
            rw [Nat.mul_pow, Nat.mul_pow]; ring
        _ = (Cp₀ * 2 ^ dp₀) * (x.length + 1) ^ dp₀ * 2 ^ (dp₀ * Nat.nthRoot r_w x.length) := by
            rw [show P ^ dp₀ = 2 ^ (dp₀ * Nat.nthRoot r_w x.length) by
              dsimp only [P]; rw [← pow_mul, mul_comm]]
    have hcast : ((Circuit.encCircuit encOp 1
        (paddedCertificateQuery E decOp List.length D ok (x, w))).length : ℝ) ≤
        (((Cp₀ * 2 ^ dp₀) * (x.length + 1) ^ dp₀ *
          2 ^ (dp₀ * Nat.nthRoot r_w x.length) : ℕ) : ℝ) := by
      exact_mod_cast h1.trans h3
    refine (hcast.trans (hM_enc x.length hx)).trans
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
    exact Real.rpow_le_rpow (Nat.cast_nonneg _)
      (by exact_mod_cast le_max_right (q x) x.length) hε.le
  -- Apply `exists_ge_hard_witness_of_gapUnsat` with `M_alg := M_enc`
  have hism := exists_ge_hard_witness_of_gapUnsat E decOp harity hH_not D hq hr hlen_bits hD hok
    M_enc hLO hunsatO
    (fun x _ hxnot => ⟨(hsound x hxnot).1, (hsound x hxnot).2.2⟩)
    (fun x w hx hw => by
      simp only [encBits_apply] at hx
      obtain ⟨hz, hgap_r, _⟩ := horacle_spec _ (hP_query x w) (hlen_ok x w hx hw)
      exact ⟨hz, fun hxnot hge => hgap_r ((hsound x hxnot).2.1.trans hge)⟩)
    (fun p hp _ => by
      obtain ⟨Cp, dp, hp_le⟩ := polynomiallyBounded_iff_le.mp hp
      let D_sub : ℕ := max (max dp dr) dm + 2
      let C_sub : ℕ := (Cp * 2 ^ D_sub + Cr + Cm * 2 ^ D_sub + 4)
      have hev_p := eventually_poly_nthRoot_le_two_pow_rpow hrw_pos hrw_lt C_sub D_sub
      have hev_log := Nat.eventually_mul_log_add_pow_le_rpow (b := 2) Nat.one_lt_two 2 1 1
        (K := (2 * ((c_q : ℝ) + 1)) / c₀) (by positivity) hδ_pos
      have hev_s1 := Real.eventually_mul_rpow_le_rpow (lt_trans hεδ hδ1) (2 : ℝ)
      have hev_s2 := Real.eventually_mul_rpow_le_rpow hδ1 (c₀ + 1)
      obtain ⟨M_p, hM_p⟩ := eventually_atTop.mp (hev_p.and (hev_log.and (hev_s1.and hev_s2)))
      refine ⟨M_p, M_sat + 4, fun x w hx hw => ?_⟩
      simp only [encBits_apply] at hx ⊢
      have hx_enc : M_enc ≤ x.length := (le_max_left _ _).trans hx
      have hx_mp : M_p ≤ x.length := (le_max_right _ _).trans hx
      obtain ⟨hsub_p, hln, hs1, hs2⟩ := hM_p x.length hx_mp
      set n := x.length
      set P := 2 ^ Nat.nthRoot r_w n
      have hP1 : 1 ≤ P := Nat.one_le_two_pow
      have hnr_le : Nat.nthRoot r_w n ≤ n := hnr_self n
      set E_sub := (n + 1) ^ D_sub * 2 ^ (D_sub * Nat.nthRoot r_w n)
      have hpow_le (k : ℕ) (hk : k ≤ D_sub) : (n + 1) ^ k * P ^ k ≤ E_sub := by
        refine Nat.mul_le_mul (Nat.pow_le_pow_right (Nat.succ_pos _) hk) ?_
        dsimp only [P]
        rw [← pow_mul, mul_comm]
        exact Nat.pow_le_pow_right Nat.one_lt_two.le (Nat.mul_le_mul_right _ hk)
      have hp_b : p (n + P) ≤ Cp * 2 ^ D_sub * E_sub := by
        have h1 : n + P + 1 ≤ 2 * (n + 1) * P := by nlinarith
        have hdp : dp ≤ D_sub :=
          (le_max_left _ _).trans ((le_max_left _ _).trans (Nat.le_add_right _ _))
        calc p (n + P) ≤ Cp * (n + P + 1) ^ dp := hp_le (n + P)
          _ ≤ Cp * (2 * (n + 1) * P) ^ dp := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 dp)
          _ = Cp * 2 ^ dp * ((n + 1) ^ dp * P ^ dp) := by
              rw [Nat.mul_pow, Nat.mul_pow]; ring
          _ ≤ Cp * 2 ^ D_sub * E_sub :=
              Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hdp))
                (hpow_le dp hdp)
      have hTr_b : Tr x ≤ Cr * E_sub := by
        have hdr : dr ≤ D_sub :=
          (le_max_right _ _).trans ((le_max_left _ _).trans (Nat.le_add_right _ _))
        exact (hTr_le x).trans (Nat.mul_le_mul_left Cr
          ((Nat.le_mul_of_pos_right _ (Nat.pow_pos hP1)).trans (hpow_le dr hdr)))
      have hExp_b : (Nat.nthRoot r_w n + 1) * P ≤ E_sub :=
        (Nat.mul_le_mul_right P (show Nat.nthRoot r_w n + 1 ≤ n + 1 by omega)).trans
          (by simpa only [pow_one] using hpow_le 1 (by dsimp only [D_sub]; omega))
      have hTm_b : Tm P ≤ Cm * 2 ^ D_sub * E_sub := by
        have hdm : dm ≤ D_sub := (le_max_right _ _).trans (Nat.le_add_right _ _)
        have h1 := hTm_le P
        simp only [encUnary_apply, List.length_replicate] at h1
        calc Tm P ≤ Cm * (P + 1) ^ dm := h1
          _ ≤ Cm * (2 * P) ^ dm := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) dm)
          _ = Cm * 2 ^ dm * P ^ dm := by rw [Nat.mul_pow, Nat.mul_assoc]
          _ ≤ Cm * 2 ^ D_sub * E_sub :=
              Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hdm))
                ((Nat.le_mul_of_pos_left _ (Nat.pow_pos (Nat.succ_pos n))).trans (hpow_le dm hdm))
      have hsum_p : p (n + P) +
          (Tr x + (Nat.nthRoot r_w n + 1) * P + Tm (2 ^ Nat.nthRoot r_w n)) ≤ C_sub * E_sub := by
        have hE1 : 1 ≤ E_sub := Nat.mul_pos (Nat.pow_pos (Nat.succ_pos _)) Nat.one_le_two_pow
        have heq : C_sub * E_sub =
            Cp * 2 ^ D_sub * E_sub + Cr * E_sub + Cm * 2 ^ D_sub * E_sub + 4 * E_sub := by
          dsimp only [C_sub]; ring
        have hTm_b' : Tm (2 ^ Nat.nthRoot r_w n) ≤ Cm * 2 ^ D_sub * E_sub := hTm_b
        omega
      -- Bound `C_sub * E_sub ≤ tSub n + 1` and `TU (query) ≤ M_sat * tSub n + M_sat + M_sat`
      rw [Real.rpow_one] at hs1 hs2
      have hc0le : (c₀ / 2) * (n : ℝ) ^ δ ≤ (1 / 2 : ℝ) * (n : ℝ) := by
        nlinarith [Real.rpow_nonneg (Nat.cast_nonneg n) δ]
      have hexp_ge : (n : ℝ) ^ ε ≤ (n : ℝ) - (c₀ / 2) * (n : ℝ) ^ δ := by linarith
      have hp_tSub : C_sub * E_sub ≤ tSub n + 1 := by
        have hr1 : ((C_sub * E_sub : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) - (c₀ / 2) * (n : ℝ) ^ δ) := by
          dsimp only [E_sub]
          rw [← Nat.mul_assoc]
          exact hsub_p.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_ge)
        have hfl := Nat.lt_floor_add_one ((2 : ℝ) ^ ((n : ℝ) - (c₀ / 2) * (n : ℝ) ^ δ))
        have hlt : (C_sub * E_sub : ℕ) < tSub n + 1 := by exact_mod_cast lt_of_le_of_lt hr1 hfl
        omega
      obtain ⟨_, _, hTU_c⟩ := horacle_spec _ (hP_query x w) (hlen_ok x w hx_enc hw)
      set m_in := (paddedCertificateQuery E decOp List.length D ok (x, w)).1
      have hm_ge : n ≤ m_in := le_max_right (q x) n
      have hm_le : m_in ≤ n + c_q * Nat.log 2 (n + 2) + c_q :=
        max_le (hq_le x) (Nat.le_add_right n _ |>.trans (Nat.le_add_right _ _))
      have hlog_c : (c_q : ℝ) * ((Nat.log 2 (n + 2) : ℝ) + 1) ≤ (c₀ / 2) * (n : ℝ) ^ δ := by
        rw [pow_one] at hln
        have hmul := mul_le_mul_of_nonneg_left hln (show (0 : ℝ) ≤ c₀ / 2 by positivity)
        have hcancel : (c₀ / 2) * (2 * ((c_q : ℝ) + 1) / c₀) = (c_q : ℝ) + 1 := by field_simp
        rw [← mul_assoc, hcancel] at hmul
        nlinarith [show (0 : ℝ) ≤ (Nat.log 2 (n + 2) : ℝ) + 1 by positivity]
      have hexp_m : (m_in : ℝ) - c₀ * (m_in : ℝ) ^ δ ≤ (n : ℝ) - (c₀ / 2) * (n : ℝ) ^ δ := by
        have hrp : (n : ℝ) ^ δ ≤ (m_in : ℝ) ^ δ :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hm_ge) hδ_pos.le
        have hml : (m_in : ℝ) ≤ (n : ℝ) + (c_q : ℝ) * (Nat.log 2 (n + 2) : ℝ) + (c_q : ℝ) := by
          exact_mod_cast hm_le
        nlinarith
      have hfl_m : ⌊(2 : ℝ) ^ ((m_in : ℝ) - c₀ * (m_in : ℝ) ^ δ)⌋₊ ≤ tSub n :=
        Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_m)
      have hTU_b : TU (paddedCertificateQuery E decOp List.length D ok (x, w)) ≤
          M_sat * tSub n + M_sat :=
        hTU_c.trans (Nat.add_le_add_right (Nat.mul_le_mul_left M_sat hfl_m) M_sat)
      change p (n + P) + (Tr x + (Nat.nthRoot r_w n + 1) * P + Tm P) +
        TU (paddedCertificateQuery E decOp List.length D ok (x, w)) ≤
        (M_sat + 4) * tSub n + (M_sat + 4)
      nlinarith)
  intro M₁
  simpa only [encBits_apply] using hism M₁

/-- **Unconditional linear `O(n)` succinct 3-CNF decoder for `NTIME (2 ^ (a * n))`.**
Every language `A ∈ NTIME enc (fun m => 2 ^ (a * m))` reduces to satisfiability of
`SuccinctVerifier.toCNF (D x)` for a polynomial-time uniform De Morgan decoder family `D` whose
clause-index width `q x`, variable-address width `r x`, and gate count `(D x).size` are all
linearly bounded by `C_lin * ((enc x).length + 1)` ([Williams2010], Theorem 6.1). Composing `D`
with `E.embedCircuit` lifts this reduction into any `(σ, I)` with `E : DeMorganEmbed I`. -/
theorem exists_linear_succinctDecoder_of_mem_NTIME_two_pow {α : Type} {enc : α ↪ List Bool}
    {A : Set α} {a : ℕ} (hA : A ∈ NTIME enc (fun m => 2 ^ (a * m))) :
    ∃ (q r : α → ℕ) (D : ∀ x, Circuit Boolean.signature (q x) (3 * (r x + 1))) (C_lin : ℕ),
      ComputableInPolyTime q enc encUnary ∧
      ComputableInPolyTime r enc encUnary ∧
      ComputableInPolyTime (fun x => (D x).code) enc Boolean.encCode ∧
      (∀ x, q x ≤ C_lin * ((enc x).length + 1)) ∧
      (∀ x, r x ≤ C_lin * ((enc x).length + 1)) ∧
      (∀ x, (D x).size ≤ C_lin * ((enc x).length + 1)) ∧
      (∀ x, x ∈ A ↔ (SuccinctVerifier.toCNF (D x)).Satisfiable) := by
  classical
  obtain ⟨c₁, c₂, m, State₀, hfin₀, ntm, hdec⟩ := hA
  obtain ⟨C, hbigO, -⟩ := Turing.MultiTapePTM.computableInO_decide_runClosedCoins (enc := enc)
    ntm.choiceTable
  obtain ⟨k, State, hfin, tm, htm⟩ := hbigO
  let hF : Fintype State := Fintype.ofFinite State
  let hD_eq : DecidableEq State := Classical.decEq State
  let M : ℕ := Nat.card (Turing.Action m Bool State₀)
  let n_tab : α → ℕ := fun x => 2 * (enc x).length + 1 + M * (c₁ * 2 ^ (a * (enc x).length) + c₂)
  let T_tab : α → ℕ := fun x => C * (n_tab x + 1) + n_tab x + 1
  have hn_len (x : α) : (delimit (enc x)).length ≤ n_tab x := by
    simp only [n_tab, length_delimit]; omega
  have hn_T (x : α) : n_tab x < 2 * T_tab x := by
    simp only [T_tab]; omega
  let q : α → ℕ := fun x => @Tableau.clauseBits k State hF (T_tab x)
  let r : α → ℕ := fun x => @Tableau.labelBits k State hF (T_tab x)
  have hex_dec (x : α) :=
    @Tableau.Decoder.exists_decoder k State hF hD_eq tm (delimit (enc x)) (n_tab x) (T_tab x)
      (hn_T x) (hn_len x)
  let D : ∀ x, Circuit Boolean.signature (q x) (3 * (r x + 1)) :=
    fun x => Classical.choose (hex_dec x)
  -- Polynomial-time computability of `n_tab`, `T_tab`, `q`, `r`, and `(D x).code`
  have hlen_u : ComputableInPolyTime (fun x => (enc x).length) enc encUnary :=
    ComputableInPolyTime.encoding_length enc
  have hlen_b : ComputableInPolyTime (fun x => (enc x).length) enc encNat :=
    ComputableInPolyTime.unary_to_binary.comp hlen_u
  have hpow2 : ComputableInPolyTime (fun x => 2 ^ (a * (enc x).length)) enc encNat :=
    ComputableInPolyTime.binary_two_pow.comp
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const a) hlen_u)
  have hn_pt : ComputableInPolyTime n_tab enc encNat :=
    ComputableInPolyTime.binary_add'
      (ComputableInPolyTime.binary_add'
        (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 2) hlen_b)
        (ComputableInPolyTime.const 1))
      (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const M)
        (ComputableInPolyTime.binary_add'
          (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const c₁) hpow2)
          (ComputableInPolyTime.const c₂)))
  have hT_pt : ComputableInPolyTime T_tab enc encNat :=
    ComputableInPolyTime.binary_add'
      (ComputableInPolyTime.binary_add'
        (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const C)
          (ComputableInPolyTime.binary_add' hn_pt (ComputableInPolyTime.const 1)))
        hn_pt)
      (ComputableInPolyTime.const 1)
  have hcol_u : ComputableInPolyTime (fun x => Tableau.colBits (T_tab x)) enc encUnary :=
    ComputableInPolyTime.binary_size.comp
      (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 2) hT_pt)
  have htime_u : ComputableInPolyTime (fun x => Tableau.timeBits (T_tab x)) enc encUnary :=
    ComputableInPolyTime.binary_size.comp hT_pt
  let sb : ℕ := @Tableau.slotBits k State hF
  have hst : ComputableInPolyTime
      (fun x => sb + Tableau.colBits (T_tab x) + Tableau.timeBits (T_tab x)) enc encUnary :=
    ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_add' (ComputableInPolyTime.const sb) hcol_u) htime_u
  have hq_pt : ComputableInPolyTime q enc encUnary :=
    ComputableInPolyTime.unary_add' (ComputableInPolyTime.const 4) hst
  have hr_pt : ComputableInPolyTime r enc encUnary :=
    ComputableInPolyTime.unary_add' (ComputableInPolyTime.const 2) hst
  have hframe_pt : ComputableInPolyTime (fun x => delimit (enc x)) enc encBits :=
    ComputableInPolyTime.bitsFrame enc
  have hD_pt : ComputableInPolyTime (fun x => (D x).code) enc Boolean.encCode := by
    have harg := hframe_pt.prod (hn_pt.prod hT_pt)
    refine ((@MIP.computableInPolyTime_decoderCode k State hF hD_eq tm).comp harg).of_enc_eq
      fun x => congrArg Boolean.encCode ?_
    exact (Classical.choose_spec (hex_dec x)).1
  -- Linear width and gate-count bounds
  let K_n : ℕ := 3 + M * (c₁ + c₂)
  let K₀ : ℕ := 2 * ((C + 2) * (K_n + 2)) + 1
  have h2T_lt (x : α) : 2 * T_tab x < 2 ^ (K₀ + (a + 1) * (enc x).length) := by
    set Lx := (enc x).length
    set P_exp := 2 ^ ((a + 1) * Lx)
    have hpow_ge1 : 1 ≤ P_exp := Nat.one_le_two_pow
    have hpow_Lx : Lx < P_exp :=
      Lx.lt_two_pow_self.trans_le
        (Nat.pow_le_pow_right Nat.one_lt_two.le (by nlinarith))
    have hpow_a : 2 ^ (a * Lx) ≤ P_exp :=
      Nat.pow_le_pow_right Nat.one_lt_two.le (by nlinarith)
    have hMc : c₁ * 2 ^ (a * Lx) + c₂ ≤ (c₁ + c₂) * P_exp := by
      have h1 : c₁ * 2 ^ (a * Lx) ≤ c₁ * P_exp := Nat.mul_le_mul_left c₁ hpow_a
      have h2 : c₂ ≤ c₂ * P_exp := Nat.le_mul_of_pos_right c₂ hpow_ge1
      rw [Nat.add_mul]
      omega
    have hn_le : n_tab x ≤ K_n * P_exp := by
      have hMmul : M * (c₁ * 2 ^ (a * Lx) + c₂) ≤ (M * (c₁ + c₂)) * P_exp := by
        simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left M hMc
      change 2 * Lx + 1 + M * (c₁ * 2 ^ (a * Lx) + c₂) ≤ (3 + M * (c₁ + c₂)) * P_exp
      rw [Nat.add_mul]
      omega
    have h2T_le : 2 * T_tab x ≤ K₀ * P_exp := by
      have hn2 : n_tab x + 1 ≤ (K_n + 2) * P_exp := by
        rw [Nat.add_mul]; omega
      have hCn : C * (n_tab x + 1) ≤ (C * (K_n + 2)) * P_exp := by
        simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left C hn2
      have hT_le : T_tab x ≤ ((C + 2) * (K_n + 2)) * P_exp := by
        change C * (n_tab x + 1) + n_tab x + 1 ≤ ((C + 2) * (K_n + 2)) * P_exp
        have hdist : (C + 2) * (K_n + 2) * P_exp =
            C * (K_n + 2) * P_exp + 2 * ((K_n + 2) * P_exp) := by ring
        rw [hdist]
        omega
      have h2 := Nat.mul_le_mul_left 2 hT_le
      dsimp only [K₀]
      have hKdist : (2 * ((C + 2) * (K_n + 2)) + 1) * P_exp =
          2 * (((C + 2) * (K_n + 2)) * P_exp) + P_exp := by ring
      rw [hKdist]
      omega
    have hK_lt : K₀ < 2 ^ K₀ := K₀.lt_two_pow_self
    calc 2 * T_tab x ≤ K₀ * P_exp := h2T_le
      _ < 2 ^ K₀ * P_exp := Nat.mul_lt_mul_of_pos_right hK_lt hpow_ge1
      _ = 2 ^ (K₀ + (a + 1) * Lx) := (pow_add 2 K₀ _).symm
  have hbits_lin (x : α) :
      Tableau.colBits (T_tab x) + Tableau.timeBits (T_tab x) ≤
        2 * (K₀ + a + 1) * ((enc x).length + 1) := by
    have h1 : Tableau.colBits (T_tab x) ≤ K₀ + (a + 1) * (enc x).length :=
      Nat.size_le.mpr (h2T_lt x)
    have h2 : Tableau.timeBits (T_tab x) ≤ K₀ + (a + 1) * (enc x).length :=
      Nat.size_le.mpr ((by omega : T_tab x ≤ 2 * T_tab x).trans_lt (h2T_lt x))
    nlinarith
  let C_dec : ℕ := @Tableau.Decoder.sizeConst k State hF hD_eq tm
  let W_lin : ℕ := 4 + sb + 2 * (K₀ + a + 1) + 4
  let C_lin : ℕ := (C_dec + 1) * W_lin
  refine ⟨q, r, D, C_lin, hq_pt, hr_pt, hD_pt, fun x => ?_, fun x => ?_, fun x => ?_, fun x => ?_⟩
  · have hb := hbits_lin x
    have hq_eq : q x = 4 + (sb + Tableau.colBits (T_tab x) + Tableau.timeBits (T_tab x)) := rfl
    have h1 : q x ≤ W_lin * ((enc x).length + 1) := by
      rw [hq_eq]; dsimp only [W_lin]; nlinarith
    exact h1.trans (Nat.mul_le_mul_right _
      (by dsimp only [C_lin]; exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))
  · have hb := hbits_lin x
    have hr_eq : r x = 2 + (sb + Tableau.colBits (T_tab x) + Tableau.timeBits (T_tab x)) := rfl
    have h1 : r x ≤ W_lin * ((enc x).length + 1) := by
      rw [hr_eq]; dsimp only [W_lin]; nlinarith
    exact h1.trans (Nat.mul_le_mul_right _
      (by dsimp only [C_lin]; exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))
  · obtain ⟨_, hsize, _⟩ := Classical.choose_spec (hex_dec x)
    have hb := hbits_lin x
    have hfr : (delimit (enc x)).length = 2 * (enc x).length + 1 := length_delimit (enc x)
    have hw_bound : Tableau.colBits (T_tab x) + Tableau.timeBits (T_tab x) +
        (delimit (enc x)).length + 1 ≤ W_lin * ((enc x).length + 1) := by
      rw [hfr]; dsimp only [W_lin]; nlinarith
    calc (D x).size
        ≤ C_dec * (Tableau.colBits (T_tab x) + Tableau.timeBits (T_tab x) +
            (delimit (enc x)).length + 1) := hsize
      _ ≤ (C_dec + 1) * (W_lin * ((enc x).length + 1)) :=
          Nat.mul_le_mul (Nat.le_succ _) hw_bound
      _ = C_lin * ((enc x).length + 1) := by dsimp only [C_lin]; rw [Nat.mul_assoc]
  · obtain ⟨_, _, hclauses⟩ := Classical.choose_spec (hex_dec x)
    rw [@MIP.satisfiable_toCNF_iff_succinctCNF k State hF hD_eq tm (delimit (enc x)) (n_tab x)
      (T_tab x) (hn_T x) (hn_len x) (D x) hclauses,
      @Tableau.satisfiable_succinctCNF_iff k State hF hD_eq tm (n_tab x) (T_tab x) (hn_T x)
        (delimit (enc x)) (hn_len x),
      hdec.mem_iff_exists_checkChoices le_rfl]
    constructor
    · rintro ⟨w, hw, hcheck⟩
      have hw_len : w.length = M * (c₁ * 2 ^ (a * (enc x).length) + c₂) := hw
      refine ⟨delimit (enc x) ++ w, ?_, List.prefix_append _ _, ?_⟩
      · simp only [n_tab, List.length_append, length_delimit, hw_len]
      · have hrun := (htm (x, w)).runFrom_of_le (J := T_tab x) (by
          simp only [T_tab, n_tab, encProd_apply, List.length_append, length_delimit, encBits_apply,
            hw_len]
          omega)
        simp only [encProd_apply, encBits_apply] at hrun
        rw [hrun.2,
          show decide (ntm.choiceTable.runClosedCoins w (enc x) = [true]) = true from hcheck]
        rfl
    · rintro ⟨y, hy, ⟨w, hw⟩, hout⟩
      have hw_len : w.length = M * (c₁ * 2 ^ (a * (enc x).length) + c₂) := by
        have hlen := congrArg List.length hw
        simp only [n_tab, List.length_append, length_delimit, hy] at hlen
        omega
      refine ⟨w, hw_len, ?_⟩
      have hrun := (htm (x, w)).runFrom_of_le (J := T_tab x) (by
        simp only [T_tab, n_tab, encProd_apply, List.length_append, length_delimit, encBits_apply,
          hw_len]
        omega)
      have heq : encProd enc encBits (x, w) = y := by
        simpa only [encProd_apply, encBits_apply] using hw
      rw [← heq, hrun.2] at hout
      simp only [encBool, Turing.OutView.ofList] at hout
      exact Turing.OutView.one.inj hout

end NTIMETransfer

/-! ### 4. `E^NP` canonical witness bit-extraction bridge and circuit lower-bound transfer -/

section ENPWitnessBridge

private theorem testBit_ofBits :
    ∀ (l : List Bool) (i : ℕ) (hi : i < l.length), (ofBits l).testBit i = l[i]
  | [], _, hi => nomatch hi
  | b :: l, 0, _ => by
    simp only [ofBits, List.foldr_cons, Nat.testBit_bit_zero, List.getElem_cons_zero]
  | b :: l, i + 1, hi => by
    simp only [ofBits, List.foldr_cons, Nat.testBit_bit_succ, List.getElem_cons_succ]
    exact testBit_ofBits l i (Nat.lt_of_succ_lt_succ hi)

private theorem testBit_ofBits_ofFn {r : ℕ} (y : BitString r) :
    (fun i : Fin r => (ofBits (List.ofFn y)).testBit i.val) = y := by
  funext i
  have hi : i.val < (List.ofFn y).length := by simp only [List.length_ofFn, i.isLt]
  rw [testBit_ofBits (List.ofFn y) i.val hi]
  simp only [List.getElem_ofFn, Fin.eta]

/-- Rename each variable `y : BitString r` in `toCNFI I D` to its little-endian natural number
`ofBits (List.ofFn y) < 2 ^ r`, yielding an equisatisfiable `CNF ℕ` instance of `SAT`. -/
@[expose] def toNatCNF {σ : Signature} (I : Interpretation σ Bool) {q r : ℕ}
    (D : Circuit σ q (3 * (r + 1))) : CNF ℕ :=
  (toCNFI I D).map fun cl => cl.map fun lit => (ofBits (List.ofFn lit.1), lit.2)

private theorem eval_toNatCNF {σ : Signature} (I : Interpretation σ Bool) {q r : ℕ}
    (D : Circuit σ q (3 * (r + 1))) (a : ℕ → Bool) :
    (toNatCNF I D).eval a = (toCNFI I D).eval (fun y => a (ofBits (List.ofFn y))) := by
  unfold toNatCNF
  induction toCNFI I D with
  | nil => rfl
  | cons cl rest ih =>
    simp only [List.map_cons, CNF.eval_cons, ih]
    congr 1
    induction cl with
    | nil => rfl
    | cons lit lits ihl =>
      simp only [List.map_cons, Clause.eval_cons, Literal.eval, ihl]

/-- `toNatCNF I D` is satisfiable (`∈ SAT`) iff `toCNFI I D` is satisfiable. -/
theorem mem_SAT_toNatCNF_iff {σ : Signature} (I : Interpretation σ Bool) {q r : ℕ}
    (D : Circuit σ q (3 * (r + 1))) :
    toNatCNF I D ∈ SAT ↔ (toCNFI I D).Satisfiable := by
  rw [mem_SAT]
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨fun y => a (ofBits (List.ofFn y)), by rwa [← eval_toNatCNF]⟩
  · rintro ⟨a, ha⟩
    refine ⟨fun v => a (fun i => v.testBit i.val), ?_⟩
    rw [eval_toNatCNF]
    simpa only [testBit_ofBits_ofFn] using ha

/-- **Canonical assignment** to `BitString r` extracted via `SAT.witnessBit` on `toNatCNF I D`
([Williams2010], Lemma 3.2; `Cslib.Complexity.SAT.witnessBit`). -/
noncomputable def canonicalAssignment {σ : Signature} (I : Interpretation σ Bool) {q r : ℕ}
    (D : Circuit σ q (3 * (r + 1))) (y : BitString r) : Bool :=
  SAT.witnessBit (toNatCNF I D, ofBits (List.ofFn y))

/-- Whenever `toCNFI I D` is satisfiable, `canonicalAssignment I D` satisfies it. -/
theorem eval_canonicalAssignment {σ : Signature} (I : Interpretation σ Bool) {q r : ℕ}
    {D : Circuit σ q (3 * (r + 1))} (hsat : (toCNFI I D).Satisfiable) :
    (toCNFI I D).eval (canonicalAssignment I D) = true := by
  have hmem : toNatCNF I D ∈ SAT := (mem_SAT_toNatCNF_iff I D).mpr hsat
  have h := SAT.eval_witnessBit hmem
  rw [eval_toNatCNF] at h
  exact h

/-- **Canonical witness language** of a succinct 3-CNF decoder family `D`: contains the framed
pairs `frame x ++ List.ofFn y` (`y : BitString (r x)`) on which `canonicalAssignment I (D x) y` is
`true`, rejecting words outside the framed length-`r x` image. -/
def witnessLanguage {σ : Signature} (I : Interpretation σ Bool)
    {q r : List Bool → ℕ} (D : ∀ x, Circuit σ (q x) (3 * (r x + 1))) : Language Bool :=
  {z | delimit (undelimit z) ++ dropDelimited z = z ∧ (dropDelimited z).length = r (undelimit z) ∧
    SAT.witnessBit (toNatCNF I (D (undelimit z)), ofBits (dropDelimited z)) = true}

/-- On `frame x ++ List.ofFn y` (`y : BitString (r x)`), membership in `witnessLanguage I D`
equals `canonicalAssignment I (D x) y = true`. -/
@[simp] theorem mem_witnessLanguage_frame_append_ofFn {σ : Signature} (I : Interpretation σ Bool)
    {q r : List Bool → ℕ} (D : ∀ x, Circuit σ (q x) (3 * (r x + 1)))
    (x : List Bool) (y : BitString (r x)) :
    delimit x ++ List.ofFn y ∈ witnessLanguage I D ↔ canonicalAssignment I (D x) y = true := by
  change (delimit (undelimit (delimit x ++ List.ofFn y)) ++
      dropDelimited (delimit x ++ List.ofFn y) =
      delimit x ++ List.ofFn y ∧
    (dropDelimited (delimit x ++ List.ofFn y)).length = r (undelimit (delimit x ++ List.ofFn y)) ∧
    SAT.witnessBit (toNatCNF I (D (undelimit (delimit x ++ List.ofFn y))),
      ofBits (dropDelimited (delimit x ++ List.ofFn y))) = true) ↔ _
  rw [undelimit_delimit_append, dropDelimited_delimit_append]
  simp only [List.length_ofFn, true_and]
  rfl

private def clauseFromOutBits (r_val : ℕ) (outBits : List Bool) : Clause ℕ :=
  [0, 1, 2].map fun j =>
    (ofBits ((List.range r_val).map fun i => outBits.getD (j * (r_val + 1) + i) false),
      outBits.getD (j * (r_val + 1) + r_val) false)

private theorem clauseFromOutBits_evalOutputs {σ : Signature} (I : Interpretation σ Bool)
    {q r : ℕ} (D : Circuit σ q (3 * (r + 1))) (idx : BitString q) :
    clauseFromOutBits r (evalOutputs I false D.code (List.ofFn idx)) =
      (clauseI I D idx).map fun lit => (ofBits (List.ofFn lit.1), lit.2) := by
  rw [D.evalOutputs_code I false idx]
  set out := List.ofFn (D.eval I idx) with hout
  have hlit (j : Fin 3) :
      (ofBits ((List.range r).map fun i => out.getD (j.val * (r + 1) + i) false),
        out.getD (j.val * (r + 1) + r) false) =
      (ofBits (List.ofFn fun i : Fin r => D.eval I idx (SuccinctVerifier.addressWire r j i)),
        D.eval I idx (SuccinctVerifier.signWire r j)) := by
    congr 1
    · congr 1
      refine List.ext_getElem (by simp only [List.length_map, List.length_range, List.length_ofFn])
        fun i hi₁ _ => ?_
      have hi : i < r := by simpa only [List.length_map, List.length_range] using hi₁
      have hlt : j.val * (r + 1) + i < 3 * (r + 1) := by have := j.isLt; nlinarith
      simp only [hout, List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
        List.getElem?_ofFn, show j.val * (r + 1) + i < 3 * (r + 1) from hlt, ↓reduceDIte,
        Option.getD_some, List.getElem_ofFn, SuccinctVerifier.addressWire]
    · have hlt : j.val * (r + 1) + r < 3 * (r + 1) := by have := j.isLt; nlinarith
      simp only [hout, List.getD_eq_getElem?_getD, List.getElem?_ofFn, hlt, ↓reduceDIte,
        Option.getD_some, SuccinctVerifier.signWire]
  conv_lhs => simp only [clauseFromOutBits, List.map_cons, List.map_nil]
  conv_rhs => simp only [clauseI, List.ofFn_succ, List.ofFn_zero, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, List.map_cons, List.map_nil]
  exact List.cons_eq_cons.mpr ⟨hlit 0, List.cons_eq_cons.mpr ⟨hlit 1,
    List.cons_eq_cons.mpr ⟨hlit 2, rfl⟩⟩⟩

/-- Polynomial-time padded CNF-and-variable preparation for a succinct 3-CNF decoder `D`:
given `(w, N)` with `N` in unary, outputs `(toNatCNF I (D (unframe w)), ofBits (dropFrame w))`
whenever `w = frame (unframe w) ++ dropFrame w`, `(dropFrame w).length = r (unframe w)`, and
`2 ^ q (unframe w) ≤ N`, and `([], 0)` when `w` is malformed. -/
theorem exists_witnessPrep_computableInPolyTime {σ : Signature} (I : Interpretation σ Bool)
    {q r : List Bool → ℕ} (D : ∀ x, Circuit σ (q x) (3 * (r x + 1)))
    (hq : ComputableInPolyTime q encBits encUnary)
    (hr : ComputableInPolyTime r encBits encUnary)
    (heval : ComputableInPolyTime
      (fun p : List Bool × List Bool => evalOutputs I false (D p.1).code p.2)
      encBitsPair (encList encBool)) :
    ∃ padPrep : List Bool × ℕ → CNF ℕ × ℕ,
      ComputableInPolyTime padPrep (encProd encBits encUnary) (encProd encCNF encNat) ∧
      ∀ w N, 2 ^ q (undelimit w) ≤ N →
        (SAT.witnessBit (padPrep (w, N)) = true ↔ w ∈ witnessLanguage I D) := by
  open ComputableInPolyTime in
  let P := List Bool × ℕ
  let encP := encProd encBits encUnary
  have hzP : ComputableInPolyTime (fun p : P => p.1) encP encBits := fst encBits encUnary
  have hNP : ComputableInPolyTime (fun p : P => p.2) encP encUnary := snd encBits encUnary
  have hxP : ComputableInPolyTime (fun p : P => undelimit p.1) encP encBits :=
    Internal.DecoderWords.undelimit_degree.computableInPolyTime.comp hzP
  have hyP : ComputableInPolyTime (fun p : P => dropDelimited p.1) encP encBits :=
    Internal.DecoderWords.dropDelimited_degree.computableInPolyTime.comp hzP
  have hqP : ComputableInPolyTime (fun p : P => q (undelimit p.1)) encP encUnary := hq.comp hxP
  have hrP : ComputableInPolyTime (fun p : P => r (undelimit p.1)) encP encUnary := hr.comp hxP
  -- Validity check `frame (unframe z) ++ dropFrame z = z && (dropFrame z).length = r (unframe z)`
  have hreframe : ComputableInPolyTime
      (fun p : P => delimit (undelimit p.1) ++ dropDelimited p.1) encP encBits :=
    (hxP.prod hyP).of_enc_eq (encD := encBits) fun _ => rfl
  have hvalid : ComputableInPolyTime
      (fun p : P => decide (delimit (undelimit p.1) ++ dropDelimited p.1 = p.1) &&
        decide ((dropDelimited p.1).length = r (undelimit p.1))) encP encBool :=
    bool_and' (decide_eq' hreframe hzP)
      (decide_eq' (((encoding_length encBits).comp hyP).of_enc_eq fun _ => rfl) hrP)
  -- Guarded enumeration count `count p := if 2 ^ q (unframe p.1) ≤ p.2 then q (unframe p.1) else 0`
  let count (p : P) : ℕ := if 2 ^ q (undelimit p.1) ≤ p.2 then q (undelimit p.1) else 0
  have hcount : ComputableInPolyTime count encP encUnary := by
    have htest : ComputableInPolyTime (fun p : P => decide (2 ^ q (undelimit p.1) ≤ p.2))
        encP encBool :=
      binary_le' (binary_two_pow.comp hqP) (unary_to_binary.comp hNP)
    exact (htest.ite hqP (const 0)).of_enc_eq fun p =>
      congrArg encUnary (by simp only [count, decide_eq_true_eq])
  have hcount_bd : PolyBounded (fun p : P => (encP p).length) (fun p : P => 2 ^ count p) := by
    refine PolyBounded.of_forall_le 1 1 fun p => ?_
    simp only [one_mul, pow_one, encP, length_encProd, encUnary_apply, List.length_replicate,
      count]
    split_ifs with h <;> omega
  have hwords : ComputableInPolyTime (fun p : P => BitString.enumList (count p))
      encP (encList encBits) :=
    bitsEnumList_of_polyBounded hcount hcount_bd
  -- Map each enumerated `idxWord` to `clauseFromOutBits (r (unframe p.1)) (evalOutputs ...)`
  let Q := P × List Bool
  let encQ := encProd encP encBits
  have hxQ : ComputableInPolyTime (fun s : Q => undelimit s.1.1) encQ encBits :=
    hxP.comp (fst encP encBits)
  have hrQ : ComputableInPolyTime (fun s : Q => r (undelimit s.1.1)) encQ encUnary :=
    hrP.comp (fst encP encBits)
  have houtQ : ComputableInPolyTime
      (fun s : Q => evalOutputs I false (D (undelimit s.1.1)).code s.2)
      encQ (encList encBool) :=
    heval.comp (hxQ.prod (snd encP encBits))
  have hlitQ (j : ℕ) : ComputableInPolyTime
      (fun s : Q =>
        (ofBits ((List.range (r (undelimit s.1.1))).map fun i =>
            (evalOutputs I false (D (undelimit s.1.1)).code s.2).getD
              (j * (r (undelimit s.1.1) + 1) + i) false),
          (evalOutputs I false (D (undelimit s.1.1)).code s.2).getD
            (j * (r (undelimit s.1.1) + 1) + r (undelimit s.1.1)) false))
      encQ (encProd encNat encBool) := by
    have hidx_i : ComputableInPolyTime
        (fun t : Q × ℕ => j * (r (undelimit t.1.1.1) + 1) + t.2)
        (encProd encQ encUnary) encNat :=
      unary_to_binary.comp
        (unary_add' (unary_mul' (const j) (unary_add' (hrQ.comp (fst encQ encUnary)) (const 1)))
          (snd encQ encUnary))
    have hbit_i : ComputableInPolyTime
        (fun t : Q × ℕ =>
          (evalOutputs I false (D (undelimit t.1.1.1)).code t.1.2).getD
            (j * (r (undelimit t.1.1.1) + 1) + t.2) false)
        (encProd encQ encUnary) encBool :=
      listGetD_binary false (houtQ.comp (fst encQ encUnary)) hidx_i
    have hvar : ComputableInPolyTime
        (fun s : Q => ofBits ((List.range (r (undelimit s.1.1))).map fun i =>
          (evalOutputs I false (D (undelimit s.1.1)).code s.2).getD
            (j * (r (undelimit s.1.1) + 1) + i) false))
        encQ encNat :=
      bitsToNat.comp (mapToBitsWithInput (range.comp hrQ) hbit_i)
    have hsign_idx : ComputableInPolyTime
        (fun s : Q => j * (r (undelimit s.1.1) + 1) + r (undelimit s.1.1)) encQ encNat :=
      unary_to_binary.comp (unary_add' (unary_mul' (const j) (unary_add' hrQ (const 1))) hrQ)
    have hsign : ComputableInPolyTime
        (fun s : Q => (evalOutputs I false (D (undelimit s.1.1)).code s.2).getD
          (j * (r (undelimit s.1.1) + 1) + r (undelimit s.1.1)) false) encQ encBool :=
      listGetD_binary false houtQ hsign_idx
    exact hvar.prod hsign
  have hclauseQ : ComputableInPolyTime
      (fun s : Q => clauseFromOutBits (r (undelimit s.1.1))
        (evalOutputs I false (D (undelimit s.1.1)).code s.2))
      encQ (encList (encProd encNat encBool)) := by
    simpa only [clauseFromOutBits, List.map_cons, List.map_nil] using
      (hlitQ 0).cons' ((hlitQ 1).cons' ((hlitQ 2).cons' (const [])))
  have hcnfP : ComputableInPolyTime
      (fun p : P => (BitString.enumList (count p)).map fun w =>
        clauseFromOutBits (r (undelimit p.1)) (evalOutputs I false (D (undelimit p.1)).code w))
      encP encCNF :=
    mapWithInput hwords hclauseQ
  let padPrep (p : P) : CNF ℕ × ℕ :=
    if decide (delimit (undelimit p.1) ++ dropDelimited p.1 = p.1) &&
        decide ((dropDelimited p.1).length = r (undelimit p.1)) then
      ((BitString.enumList (count p)).map fun w =>
          clauseFromOutBits (r (undelimit p.1)) (evalOutputs I false (D (undelimit p.1)).code w),
        ofBits (dropDelimited p.1))
    else
      ([], 0)
  have hpadPrep : ComputableInPolyTime padPrep encP (encProd encCNF encNat) :=
    hvalid.ite (hcnfP.prod (bitsToNat.comp hyP)) ((const ([] : CNF ℕ)).prod (const 0))
  refine ⟨padPrep, hpadPrep, fun w N hN => ?_⟩
  change SAT.witnessBit (padPrep (w, N)) = true ↔
    (delimit (undelimit w) ++ dropDelimited w = w ∧ (dropDelimited w).length = r (undelimit w) ∧
      SAT.witnessBit (toNatCNF I (D (undelimit w)), ofBits (dropDelimited w)) = true)
  simp only [padPrep, count, hN, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
  by_cases hv :
      delimit (undelimit w) ++ dropDelimited w = w ∧ (dropDelimited w).length = r (undelimit w)
  · simp only [hv, and_self, ↓reduceIte]
    have hcnf_eq : ((BitString.enumList (q (undelimit w))).map fun idx =>
        clauseFromOutBits (r (undelimit w)) (evalOutputs I false (D (undelimit w)).code idx)) =
        toNatCNF I (D (undelimit w)) := by
      simp only [BitString.enumList_eq_map_ofFn, List.map_map, Function.comp_def,
        clauseFromOutBits_evalOutputs, toNatCNF, toCNFI]
    rw [hcnf_eq]
    simp only [true_and]
  · simp only [hv, ↓reduceIte]
    have hwb0 : SAT.witnessBit ([], 0) = false := rfl
    rw [hwb0]
    exact ⟨fun h => Bool.noConfusion h, fun ⟨h1, h2, _⟩ => absurd ⟨h1, h2⟩ hv⟩

/-- **`E^NP` membership of `witnessLanguage I D` from polynomial-time decoder evaluation.**
Requires no finiteness assumption on `σ.Op`: whenever `(x, idxWord) ↦ evalOutputs I false (D x).code
idxWord` is polynomial-time and `q x ≤ C_q * x.length + C_q`, expanding the `2 ^ q (unframe z)`
clauses via `exists_computableInO_pad` and querying `SAT.witnessBit` places `witnessLanguage I D`
in `ENP encBits` ([Williams2010], Lemma 3.2). -/
theorem witnessLanguage_mem_ENP_of_evalOutputs {σ : Signature} (I : Interpretation σ Bool)
    {q r : List Bool → ℕ} (D : ∀ x, Circuit σ (q x) (3 * (r x + 1))) {C_q : ℕ}
    (hq : ComputableInPolyTime q encBits encUnary)
    (hr : ComputableInPolyTime r encBits encUnary)
    (hq_lin : ∀ x, q x ≤ C_q * x.length + C_q)
    (heval : ComputableInPolyTime
      (fun p : List Bool × List Bool => evalOutputs I false (D p.1).code p.2)
      encBitsPair (encList encBool)) :
    (witnessLanguage I D : Set (List Bool)) ∈ ENP encBits := by
  obtain ⟨padPrep, hpadPrep, hpad_iff⟩ :=
    exists_witnessPrep_computableInPolyTime I D hq hr heval
  have hν : ComputableInPolyTime (fun z : List Bool => q (undelimit z)) encBits encUnary :=
    hq.comp Internal.DecoderWords.undelimit_degree.computableInPolyTime
  obtain ⟨C_pad, D_pad, hprepO⟩ := hpadPrep.exists_computableInO_pad hν
  -- Weaken `C_pad * 2 ^ (D_pad * q (unframe z)) * (z.length + 1) ^ D_pad` to `O(2 ^ (d * |z|))`
  let d : ℕ := D_pad * (C_q + 2) + 1
  let K_const : ℕ := C_pad * 2 ^ (D_pad * C_q + D_pad)
  have hprep_exp : ComputableInO (fun z => padPrep (z, 2 ^ q (undelimit z))) encBits
      (encProd encCNF encNat) (fun z => 2 ^ (d * z.length))
      (fun z => C_pad * 2 ^ (D_pad * q (undelimit z)) * (z.length + 1) ^ D_pad) := by
    refine hprepO.weaken ⟨K_const, fun z => ?_⟩ (.refl _)
    simp only [encBits_apply]
    have hunf_le : (undelimit z).length ≤ z.length := by
      have := length_undelimit_add_dropDelimited_le z; omega
    have hq_z : q (undelimit z) ≤ C_q * z.length + C_q :=
      (hq_lin (undelimit z)).trans (Nat.add_le_add_right (Nat.mul_le_mul_left C_q hunf_le) C_q)
    have hpow_len : (z.length + 1) ^ D_pad ≤ 2 ^ (D_pad * z.length + D_pad) := by
      have h1 : z.length + 1 ≤ 2 ^ (z.length + 1) := (z.length + 1).lt_two_pow_self.le
      calc (z.length + 1) ^ D_pad ≤ (2 ^ (z.length + 1)) ^ D_pad := Nat.pow_le_pow_left h1 D_pad
        _ = 2 ^ (D_pad * z.length + D_pad) := by rw [← pow_mul]; ring_nf
    calc C_pad * 2 ^ (D_pad * q (undelimit z)) * (z.length + 1) ^ D_pad
        ≤ C_pad * 2 ^ (D_pad * (C_q * z.length + C_q)) * 2 ^ (D_pad * z.length + D_pad) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right Nat.one_lt_two.le
            (Nat.mul_le_mul_left _ hq_z))) hpow_len
      _ = K_const * 2 ^ (D_pad * (C_q + 1) * z.length) := by
          dsimp only [K_const]
          rw [mul_assoc C_pad, ← pow_add, mul_assoc C_pad, ← pow_add]
          congr 2
          ring
      _ ≤ K_const * 2 ^ (d * z.length) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right Nat.one_lt_two.le
            (Nat.mul_le_mul_right _ (by dsimp only [d]; nlinarith)))
      _ ≤ K_const * (2 ^ (d * z.length) + 1) :=
          Nat.mul_le_mul_left _ (Nat.le_succ _)
  have hmem := preimage_witnessBit_mem_ENP hprep_exp
  have heq_set : (witnessLanguage I D : Set (List Bool)) =
      {z | SAT.witnessBit (padPrep (z, 2 ^ q (undelimit z))) = true} := by
    ext z
    exact (hpad_iff z (2 ^ q (undelimit z)) le_rfl).symm
  rwa [heq_set]

/-- **`E^NP` membership of `witnessLanguage I D` over any finite signature `[Finite σ.Op]`.** -/
theorem witnessLanguage_mem_ENP_of_finite {σ : Signature} [Finite σ.Op]
    (I : Interpretation σ Bool) {encOp : σ.Op ↪ List Bool}
    {q r : List Bool → ℕ} (D : ∀ x, Circuit σ (q x) (3 * (r x + 1))) {C_q : ℕ}
    (hq : ComputableInPolyTime q encBits encUnary)
    (hr : ComputableInPolyTime r encBits encUnary)
    (hD : ComputableInPolyTime (fun x => (D x).code) encBits (Circuit.encCode encOp))
    (hq_lin : ∀ x, q x ≤ C_q * x.length + C_q) :
    (witnessLanguage I D : Set (List Bool)) ∈ ENP encBits := by
  refine witnessLanguage_mem_ENP_of_evalOutputs I D hq hr hq_lin ?_
  exact Circuits.computableInPolyTime_evalOutputs (encIn := encBitsPair)
    (eOp := encOp) (eU := encBool) I false
    (hD.comp (ComputableInPolyTime.fst encBits encBits))
    (ComputableInPolyTime.bitsToList.comp (ComputableInPolyTime.snd encBits encBits))

private def constBitI {σ : Signature} {I : Interpretation σ Bool} (E : DeMorganEmbed I)
    (b : Bool) (r : ℕ) : Circuit σ r 1 :=
  Circuit.oneGate (E.constOp b) fun a =>
    absurd (a.isLt.trans_eq (E.arity_constOp b)) (Nat.not_lt_zero _)

/-- Two-gate constant-prefix feeder prepending `pref : List Bool` before `r` live input wires. -/
private def prefixFeeder {σ : Signature} {I : Interpretation σ Bool} (E : DeMorganEmbed I)
    (pref : List Bool) (r : ℕ) : Circuit σ r (pref.length + r) :=
  (Circuit.wiring σ fun k : Fin (pref.length + r) =>
    if hk : k.val < pref.length then
      if pref[k.val] then (⟨1, by omega⟩ : Fin (2 + r)) else ⟨0, by omega⟩
    else
      ⟨2 + (k.val - pref.length), by omega⟩).comp
    (((constBitI E false r).append (constBitI E true r)).append (Circuit.wiring σ id))

/-- **Hardwire a constant bit-prefix `pref` into the first `pref.length` inputs of `C`**, adding
only `2` nullary constant gates (`+2` size, `+1` depth, `+0` `multiarySize`, `+0`
`Circuit.totalFanIn`). -/
def hardwirePrefix {σ : Signature} {I : Interpretation σ Bool} (E : DeMorganEmbed I)
    (pref : List Bool) {r : ℕ} (C : Circuit σ (pref.length + r) 1) : Circuit σ r 1 :=
  C.comp (prefixFeeder E pref r)

/-- `hardwirePrefix` adds exactly `2` nullary constant gates to `C.size`. -/
@[simp] theorem size_hardwirePrefix {σ : Signature} {I : Interpretation σ Bool}
    (E : DeMorganEmbed I) (pref : List Bool) {r : ℕ} (C : Circuit σ (pref.length + r) 1) :
    (hardwirePrefix E pref C).size = C.size + 2 := by
  simp only [hardwirePrefix, prefixFeeder, constBitI, Circuit.size_comp, Circuit.size_wiring,
    Circuit.size_append, Circuit.size_oneGate]
  omega

private theorem depth_prefixFeeder_le {σ : Signature} {I : Interpretation σ Bool}
    (E : DeMorganEmbed I) (pref : List Bool) (r : ℕ) :
    (prefixFeeder E pref r).depth ≤ 1 := by
  unfold prefixFeeder
  let cF := constBitI E false r
  let cT := constBitI E true r
  let cId := Circuit.wiring σ (id : Fin r → Fin r)
  let sel : Fin (pref.length + r) → Fin (2 + r) := fun k =>
    if hk : k.val < pref.length then
      if pref[k.val] then ⟨1, by omega⟩ else ⟨0, by omega⟩
    else
      ⟨2 + (k.val - pref.length), by omega⟩
  have hdF : cF.depth ≤ 1 := by simp only [cF, constBitI, Circuit.depth_oneGate]; exact le_rfl
  have hdT : cT.depth ≤ 1 := by simp only [cT, constBitI, Circuit.depth_oneGate]; exact le_rfl
  have hd12 : (cF.append cT).depth ≤ 1 :=
    (Circuit.depth_append_le cF cT).trans (max_le hdF hdT)
  have hdBase : ((cF.append cT).append cId).depth ≤ 1 :=
    (Circuit.depth_append_le (cF.append cT) cId).trans
      (max_le hd12 (by simp only [cId, Circuit.depth_wiring]; exact Nat.zero_le 1))
  have hcomp := Circuit.depth_comp_le (Circuit.wiring σ sel) ((cF.append cT).append cId)
  simp only [Circuit.depth_wiring, zero_add] at hcomp
  exact hcomp.trans hdBase

/-- `hardwirePrefix` increases circuit depth by at most `1`. -/
theorem depth_hardwirePrefix_le {σ : Signature} {I : Interpretation σ Bool}
    (E : DeMorganEmbed I) (pref : List Bool) {r : ℕ} (C : Circuit σ (pref.length + r) 1) :
    (hardwirePrefix E pref C).depth ≤ C.depth + 1 := by
  have h1 := Circuit.depth_comp_le C (prefixFeeder E pref r)
  have h2 := depth_prefixFeeder_le E pref r
  unfold hardwirePrefix
  omega

private theorem fanInAtMost_prefixFeeder {σ : Signature} {I : Interpretation σ Bool}
    (E : DeMorganEmbed I) (pref : List Bool) (r k : ℕ) :
    (prefixFeeder E pref r).FanInAtMost k := by
  have hF : (constBitI E false r).FanInAtMost k :=
    ⟨trivial, by rw [E.arity_constOp]; exact Nat.zero_le k⟩
  have hT : (constBitI E true r).FanInAtMost k :=
    ⟨trivial, by rw [E.arity_constOp]; exact Nat.zero_le k⟩
  have hId : (Circuit.wiring σ (id : Fin r → Fin r)).FanInAtMost k := trivial
  have hW : (Circuit.wiring σ fun j : Fin (pref.length + r) =>
      if hj : j.val < pref.length then
        if pref[j.val] then (⟨1, by omega⟩ : Fin (2 + r)) else ⟨0, by omega⟩
      else ⟨2 + (j.val - pref.length), by omega⟩).FanInAtMost k := trivial
  exact Program.FanInAtMost.append (feed := _)
    (Program.FanInAtMost.append (feed := _)
      (Program.FanInAtMost.append (feed := _) hF hT) hId) hW

/-- `hardwirePrefix` preserves any fan-in cap `k`. -/
theorem fanInAtMost_hardwirePrefix {σ : Signature} {I : Interpretation σ Bool}
    (E : DeMorganEmbed I) (pref : List Bool) {r k : ℕ} {C : Circuit σ (pref.length + r) 1}
    (hC : C.FanInAtMost k) : (hardwirePrefix E pref C).FanInAtMost k :=
  hC.comp (fanInAtMost_prefixFeeder E pref r k)

/-- `hardwirePrefix` adds `0` multiary gates (`arity ≥ 2`). -/
@[simp] theorem multiarySize_hardwirePrefix {σ : Signature} {I : Interpretation σ Bool}
    (E : DeMorganEmbed I) (pref : List Bool) {r : ℕ} (C : Circuit σ (pref.length + r) 1) :
    (hardwirePrefix E pref C).multiarySize = C.multiarySize := by
  rw [hardwirePrefix, Circuit.multiarySize_comp,
    Circuit.multiarySize_eq_zero_of_fanInAtMost_one (fanInAtMost_prefixFeeder E pref r 1),
    zero_add]

/-- `hardwirePrefix` adds `0` wires (`Circuit.totalFanIn`). -/
@[simp] theorem totalFanIn_hardwirePrefix {σ : Signature} {I : Interpretation σ Bool}
    (E : DeMorganEmbed I) (pref : List Bool) {r : ℕ} (C : Circuit σ (pref.length + r) 1) :
    (hardwirePrefix E pref C).totalFanIn = C.totalFanIn := by
  have hcost_bit (b : Bool) : (constBitI E b r).program.cost σ.Arity = 0 := by
    simp only [constBitI, Circuit.oneGate, Program.cost_gate, Program.cost_empty, E.arity_constOp]
  have hcost0 : (prefixFeeder E pref r).program.cost σ.Arity = 0 := by
    dsimp only [prefixFeeder, Circuit.comp, Circuit.append, Circuit.wiring]
    rw [Program.cost_append, Program.cost_append, Program.cost_append,
      hcost_bit false, hcost_bit true]
    rfl
  dsimp only [hardwirePrefix, Circuit.totalFanIn, Circuit.comp]
  rw [Program.cost_append, hcost0, zero_add]

/-- Pointwise evaluation of `hardwirePrefix E pref C` on `y : BitString r`. -/
theorem eval_hardwirePrefix {σ : Signature} {I : Interpretation σ Bool}
    (E : DeMorganEmbed I) (pref : List Bool) {r : ℕ} (C : Circuit σ (pref.length + r) 1)
    (y : BitString r) :
    (hardwirePrefix E pref C).eval I y 0 =
      C.eval I (fun k => if hk : k.val < pref.length then pref[k.val]
        else y ⟨k.val - pref.length,
          Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hk) k.isLt⟩) 0 := by
  have hev_bit (b : Bool) : (constBitI E b r).eval I y = fun _ => b := by
    funext i
    have hi : i = 0 := Fin.ext (by have := i.isLt; omega)
    subst hi
    simp only [constBitI, Circuit.eval_oneGate]
    exact E.eval_constOp b _
  rw [hardwirePrefix, Circuit.eval_comp]
  congr 2
  funext k
  simp only [prefixFeeder, Circuit.eval_comp, Circuit.eval_wiring, Circuit.eval_append, hev_bit,
    Function.comp_apply]
  split_ifs with hk hbit
  · have h1 : (⟨1, by omega⟩ : Fin (2 + r)) =
        Fin.castAdd r (Fin.natAdd 1 (0 : Fin 1)) := Fin.ext rfl
    rw [h1, Fin.append_left, Fin.append_right]
    exact hbit.symm
  · have h0 : (⟨0, by omega⟩ : Fin (2 + r)) =
        Fin.castAdd r (Fin.castAdd 1 (0 : Fin 1)) := Fin.ext rfl
    rw [h0, Fin.append_left, Fin.append_left]
    exact (Bool.eq_false_iff.mpr hbit).symm
  · have hr_idx : (⟨2 + (k.val - pref.length), by omega⟩ : Fin (2 + r)) =
        Fin.natAdd 2 ⟨k.val - pref.length, by omega⟩ := Fin.ext rfl
    rw [hr_idx, Fin.append_right]
    rfl

/-- `List.ofFn` of a constant bit-prefix concatenated with a `BitString` equals
`pref ++ List.ofFn y`. -/
protected theorem ofFn_pref_append {pref : List Bool} {r : ℕ} (y : BitString r) :
    (List.ofFn fun k : Fin (pref.length + r) =>
      if hk : k.val < pref.length then pref[k.val]
      else y ⟨k.val - pref.length, by omega⟩) = pref ++ List.ofFn y := by
  refine List.ext_getElem (by simp only [List.length_ofFn, List.length_append]) fun k hk₁ _ => ?_
  simp only [List.getElem_ofFn]
  by_cases hk : k < pref.length
  · simp only [hk, ↓reduceDIte, List.getElem_append_left hk]
  · simp only [hk, ↓reduceDIte, List.getElem_append_right (Nat.le_of_not_lt hk),
      List.getElem_ofFn]

/-- **General `E^NP` witness-to-decision circuit lower-bound transfer** ([Williams2010],
Lemma 3.2): if `H` reduces on satisfiable instances to `toCNFI I (D x)`, hardwiring `frame x`
maps any `P_slice`-circuit at length `2 * x.length + 1 + r x` to an `ok`-admissible witness
circuit within code length `L x`, and arbitrarily long `x ∈ H` lie outside `smallWitnessLanguage`,
then `witnessLanguage I D` resists `P_slice`-circuits at infinitely many input lengths `N`. -/
theorem frequently_slice_hard_of_hard_witness {σ : Signature} {I : Interpretation σ Bool}
    (E : DeMorganEmbed I) (encOp : σ.Op ↪ List Bool)
    {H : Set (List Bool)} {q r L : List Bool → ℕ}
    (D : ∀ x, Circuit σ (q x) (3 * (r x + 1)))
    {ok : List Bool × (Σ n, Circuit σ n 1) → Bool}
    {P_slice : ∀ n, Circuit σ n 1 → Prop}
    (hsat_H : ∀ x ∈ H, (toCNFI I (D x)).Satisfiable)
    (hhardwire : ∀ x ∈ H, ∀ C : Circuit σ ((delimit x).length + r x) 1,
      P_slice ((delimit x).length + r x) C →
        ok (x, ⟨r x, hardwirePrefix E (delimit x) C⟩) = true ∧
          (Circuit.encCode encOp (hardwirePrefix E (delimit x) C).code).length ≤ L x)
    (hhard : ∀ M₁ : ℕ, ∃ x ∈ H, M₁ ≤ x.length ∧ x ∉ smallWitnessLanguage I encOp D ok L) :
    ∃ᶠ N : ℕ in atTop,
      ∀ C : Circuit σ N 1, C.Computes I (single ((witnessLanguage I D).slice N)) →
        ¬ P_slice N C := by
  rw [frequently_atTop]
  intro M
  obtain ⟨x, hxH, hMx, hx_not⟩ := hhard M
  set N := (delimit x).length + r x
  have hMN : M ≤ N := by
    have := length_delimit x
    omega
  refine ⟨N, hMN, fun C hcomp hP => hx_not ?_⟩
  obtain ⟨hokW, hlenW⟩ := hhardwire x hxH C hP
  refine ⟨hardwirePrefix E (delimit x) C, hokW, hlenW, ?_⟩
  have hfun : (fun y : BitString (r x) => (hardwirePrefix E (delimit x) C).eval I y 0) =
      canonicalAssignment I (D x) := by
    funext y
    rw [eval_hardwirePrefix, Circuit.computes_single_iff.mp hcomp, Bool.eq_iff_iff,
      Language.slice_eq_true_iff, WilliamsWitnessPipeline.ofFn_pref_append,
      mem_witnessLanguage_frame_append_ofFn]
  rw [hfun]
  exact eval_canonicalAssignment I (hsat_H x hxH)

/-- Finiteness of the binary full-basis operation set `FullOp 2 Bool`. -/
instance instFiniteFullOp2Bool : Finite (FullOp 2 Bool) :=
  Finite.of_equiv (Bool ⊕ ((Fin 2 → Bool) → Bool))
    { toFun := Sum.elim .con .fn
      invFun := fun
        | .con b => .inl b
        | .fn f => .inr f
      left_inv := fun s => by cases s <;> rfl
      right_inv := fun op => by cases op <;> rfl }

/-- Rescale an integer `n * ⌊√⌊log₂(n + 2)⌋⌋ / K < v` bound at length `n` into a real-valued
`N * √(log₂ N) / (2 * K * d) < v` bound for any `1 ≤ N ≤ d * n`. -/
theorem mul_sqrt_logb_div_lt_of_le_mul {K d n N v : ℕ}
    (hK : 0 < K) (hd : 0 < d) (hdn : d ≤ n) (hn : 512 ≤ n) (hN1 : 1 ≤ N) (hNd : N ≤ d * n)
    (h : n * Nat.sqrt (Nat.log 2 (n + 2)) / K < v) :
    (N : ℝ) * Real.sqrt (Real.logb 2 N) / (2 * (K : ℝ) * d) < v := by
  have htop := Nat.mul_sqrt_logb_div_lt_of_div_lt hK hd hdn hn h
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hlog_nn : 0 ≤ Real.logb 2 (N : ℝ) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast hN1)
  have hlog_le : Real.logb 2 (N : ℝ) ≤ Real.logb 2 ((d * n : ℕ) : ℝ) :=
    Real.logb_le_logb_of_le (by norm_num) hN_pos (by exact_mod_cast hNd)
  have hsq_le : Real.sqrt (Real.logb 2 (N : ℝ)) ≤ Real.sqrt (Real.logb 2 ((d * n : ℕ) : ℝ)) :=
    Real.sqrt_le_sqrt hlog_le
  have hmul_le : (N : ℝ) * Real.sqrt (Real.logb 2 (N : ℝ)) ≤
      ((d * n : ℕ) : ℝ) * Real.sqrt (Real.logb 2 ((d * n : ℕ) : ℝ)) :=
    mul_le_mul (by exact_mod_cast hNd) hsq_le (Real.sqrt_nonneg _) (Nat.cast_nonneg _)
  exact lt_of_le_of_lt (div_le_div_of_nonneg_right hmul_le (by positivity)) htop

attribute [local irreducible] ComputableInO in
