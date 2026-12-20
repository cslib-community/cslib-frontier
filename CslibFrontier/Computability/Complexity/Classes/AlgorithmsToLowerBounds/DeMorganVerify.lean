/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.ACC0.UniversalSimulation
public import CslibFrontier.Computability.Circuit.Boolean.Encoding
public import CslibFrontier.Computability.Circuit.SatCount
public import CslibFrontier.Computability.Complexity.Problems.CircuitSAT
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Circuit.Boolean.CodeSubstitution
import CslibFrontier.Computability.Circuit.Boolean.DepthTime.PolyTime
import CslibFrontier.Computability.Circuit.Boolean.EncodingSize
import CslibFrontier.Computability.Circuit.Boolean.Simps
import CslibFrontier.Computability.Circuit.Encoding.Check
import CslibFrontier.Computability.Circuit.Encoding.PartialDecoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Tactic.CircuitBound
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr

/-!
# Logarithmic-depth fan-in-2 De Morgan verification of arbitrary De Morgan circuits

This module formalizes the fan-in-2 (`NC¹`) De Morgan analogue of Williams's Lemma 3.1
gate-consistency verifier ([Williams2014], Lemma 3.1): given an arbitrary single-output De Morgan
circuit `B : Circuit Boolean.signature q 1` (of arbitrary polynomial depth) and a candidate
multi-output De Morgan wire-evaluator `E : Circuit Boolean.signature q B.size`, we verify every
gate equation of `B` in parallel with constant-depth (`≤ 4`) fan-in-2 mismatch formulas and combine
them via `Circuit.balanced` using a binary `OR` tree of depth `⌈log₂ B.size⌉`:

* `verifyDeMorganBM B E`: fan-in-2 De Morgan circuit of size `≤ E.size + 8 * B.size + 1` and depth
  `≤ E.depth + ⌈log₂ B.size⌉ + 4` evaluating to `false` on `idx` iff `E` computes the exact gate
  trace `B.program.eval` on `idx` (`eval_verifyDeMorganBM_eq_false_iff`).
* `extractOutput0BM B E`: zero-overhead output projection from `E` matching `B.outputs 0`,
  yielding the pointwise acceptance-count sandwich
  `(extractOutput0BM B E).satCount ≤ B.satCount + (verifyDeMorganBM B E).satCount`
  (`satCount_extractOutput0BM_le_add_verifyDeMorganBM`).
* `verifyAndOutputBM B E`: binary `OR` of `verifyDeMorganBM B E` and `extractOutput0BM B E`,
  unsatisfiable iff `E` computes `B.program.eval` AND `B` is unsatisfiable
  (`not_mem_CircuitSAT_verifyAndOutputBM_iff`), with size `≤ 2 * E.size + 8 * B.size + 2` and
  depth `≤ E.depth + ⌈log₂ B.size⌉ + 5`.
* `exists_wireEvaluatorBM_of_evalCircuits`: universal wire-evaluator simulation via
  `circuitEvalLanguage` ([Williams2014], Lemma 5.1) over the De Morgan basis, producing a valid
  `E` of size `B.size * (sE N + 2)` and depth `dE N + 1` with polynomial binary code length
  bounded via `Boolean.length_encCode_le`.
* `decodeWireEvalBM`, `verifyCircuitBM`, `outputCircuitBM`, `verifyAndOutputCertBM`: total
  size- and depth-guarded certificate decoders and native `MultiTapeTM` polynomial-time circuit
  compilers (`computableInPolyTime_verifyCircuitBM`, `computableInPolyTime_outputCircuitBM`,
  `computableInPolyTime_verifyAndOutputCertBM`), checking exact circuit depth via
  `Boolean.computableInPolyTime_depthCode`.

## Main definitions

* `Cslib.Complexity.AlgorithmsToLowerBounds.verifyDeMorganBM`,
  `Cslib.Complexity.AlgorithmsToLowerBounds.extractOutput0BM`,
  `Cslib.Complexity.AlgorithmsToLowerBounds.verifyAndOutputBM`: log-depth fan-in-2 De Morgan
  gate-consistency verifier and combined UNSAT verifier.
* `Cslib.Complexity.AlgorithmsToLowerBounds.decodeWireEvalBM`,
  `Cslib.Complexity.AlgorithmsToLowerBounds.verifyCircuitBM`,
  `Cslib.Complexity.AlgorithmsToLowerBounds.outputCircuitBM`,
  `Cslib.Complexity.AlgorithmsToLowerBounds.verifyAndOutputCertBM`: size/depth-guarded certificate
  decoders and total query compilers.

## Main results

* `Cslib.Complexity.AlgorithmsToLowerBounds.size_verifyDeMorganBM_le`,
  `Cslib.Complexity.AlgorithmsToLowerBounds.depth_verifyDeMorganBM_le`,
  `Cslib.Complexity.AlgorithmsToLowerBounds.eval_verifyDeMorganBM_eq_false_iff`,
  `Cslib.Complexity.AlgorithmsToLowerBounds.satCount_extractOutput0BM_le_add_verifyDeMorganBM`,
  `Cslib.Complexity.AlgorithmsToLowerBounds.not_mem_CircuitSAT_verifyAndOutputBM_iff`.
* `Cslib.Complexity.AlgorithmsToLowerBounds.exists_wireEvaluatorBM_of_evalCircuits`.
* `Cslib.Complexity.AlgorithmsToLowerBounds.computableInPolyTime_verifyCircuitBM`,
  `Cslib.Complexity.AlgorithmsToLowerBounds.computableInPolyTime_outputCircuitBM`,
  `Cslib.Complexity.AlgorithmsToLowerBounds.computableInPolyTime_verifyAndOutputCertBM`.

## References

* [R. Williams, *Improving Exhaustive Search Implies Superpolynomial Lower Bounds*][Williams2010]
* [R. Williams, *Nonuniform ACC Circuit Lower Bounds*, Lemma 3.1 and Lemma 5.1][Williams2014]
-/

public section

namespace Cslib.Complexity.AlgorithmsToLowerBounds

open Turing.MultiTapeTM Cslib.Circuits Cslib.Circuits.Boolean

/-! ### 1. Constant-depth fan-in-2 De Morgan mismatch gadgets and log-depth verifier -/

section VerifyDeMorganBM

private def bmMismatchConstFalse : Formula Boolean.signature 1 :=
  Formula.input 0

private def bmMismatchConstTrue : Formula Boolean.signature 1 :=
  (Formula.input (σ := Boolean.signature) (n := 1) 0).not

private def bmMismatchNot : Formula Boolean.signature 2 :=
  (Formula.input 0).xor (Formula.input 1).not

private def bmMismatchAnd : Formula Boolean.signature 3 :=
  (Formula.input 0).xor ((Formula.input 1).and (Formula.input 2))

private def bmMismatchOr : Formula Boolean.signature 3 :=
  (Formula.input 0).xor ((Formula.input 1).or (Formula.input 2))

private def wireFin {q s : ℕ} (w : Wire q s) : Fin (q + s) :=
  ⟨w.toNat, Wire.toNat_lt w⟩

private theorem finAppend_wireFin {q s : ℕ} (x : BitString q) (e : Fin s → Bool) (w : Wire q s) :
    Fin.append x e (wireFin w) = Wire.elim x e w := by
  cases w with
  | input i => exact Fin.append_left x e i
  | gate k => exact Fin.append_right x e k

private def gateMismatchBM {q m_out : ℕ} (D : Circuit Boolean.signature q m_out) (k : Fin D.size) :
    Circuit Boolean.signature (q + D.size) 1 :=
  let outFin : Fin (q + D.size) := ⟨q + k.val, by omega⟩
  match D.program.lines k with
  | ⟨.const false, _⟩ => (bmMismatchConstFalse.rename fun _ => outFin).toCircuit
  | ⟨.const true, _⟩ => (bmMismatchConstTrue.rename fun _ => outFin).toCircuit
  | ⟨.not, ws⟩ => (bmMismatchNot.rename ![outFin, wireFin (ws 0)]).toCircuit
  | ⟨.and, ws⟩ => (bmMismatchAnd.rename ![outFin, wireFin (ws 0), wireFin (ws 1)]).toCircuit
  | ⟨.or, ws⟩ => (bmMismatchOr.rename ![outFin, wireFin (ws 0), wireFin (ws 1)]).toCircuit

private theorem size_gateMismatchBM_le {q m_out : ℕ} (D : Circuit Boolean.signature q m_out)
    (k : Fin D.size) : (gateMismatchBM D k).size ≤ 7 := by
  unfold gateMismatchBM
  rcases D.program.lines k with ⟨op, ws⟩
  cases op <;> try cases ‹Bool›
  all_goals circuit_bound [Formula.rename, bmMismatchConstFalse, bmMismatchConstTrue,
    bmMismatchNot, bmMismatchAnd, bmMismatchOr]

private theorem depth_gateMismatchBM_le {q m_out : ℕ} (D : Circuit Boolean.signature q m_out)
    (k : Fin D.size) : (gateMismatchBM D k).depth ≤ 4 := by
  unfold gateMismatchBM
  rcases D.program.lines k with ⟨op, ws⟩
  cases op <;> try cases ‹Bool›
  all_goals circuit_bound [Formula.rename, bmMismatchConstFalse, bmMismatchConstTrue,
    bmMismatchNot, bmMismatchAnd, bmMismatchOr]

private theorem eval_gateMismatchBM {q m_out : ℕ} (D : Circuit Boolean.signature q m_out)
    (k : Fin D.size) (x : BitString q) (e : Fin D.size → Bool) :
    (gateMismatchBM D k).eval Boolean.interpretation (Fin.append x e) 0 =
      (e k != Boolean.interpretation (D.program.lines k).op
        fun a => Wire.elim x e ((D.program.lines k).wires a)) := by
  have hout : Fin.append x e ⟨q + k.val, by omega⟩ = e k := finAppend_wireFin x e (.gate k)
  unfold gateMismatchBM
  rcases D.program.lines k with ⟨op, ws⟩
  cases op <;> try cases ‹Bool›
  all_goals simp [bmMismatchConstFalse, bmMismatchConstTrue, bmMismatchNot, bmMismatchAnd,
    bmMismatchOr, hout, finAppend_wireFin, Boolean.interpretation]

private def orGateBM : Circuit Boolean.signature (1 + 1) 1 :=
  Circuit.oneGate (σ := Boolean.signature) .or id

private def constFalseBM (n : ℕ) : Circuit Boolean.signature n 1 :=
  Circuit.oneGate (σ := Boolean.signature) (.const false) Fin.elim0

private def constTrueBM (n : ℕ) : Circuit Boolean.signature n 1 :=
  Circuit.oneGate (σ := Boolean.signature) (.const true) Fin.elim0

private def allWiresBM {q s : ℕ} (E : Circuit Boolean.signature q s) :
    Circuit Boolean.signature q (q + s) :=
  (Circuit.wiring Boolean.signature id).append E

private theorem eval_orGateBM (u v : BitString 1) :
    orGateBM.eval Boolean.interpretation (Fin.append u v) 0 = (u 0 || v 0) := by
  simp only [orGateBM, Circuit.eval_oneGate, Boolean.interpretation, id_eq]
  exact congrArg₂ (· || ·) (Fin.append_left u v 0) (Fin.append_right u v 0)

private theorem eval_balanced_orGateBM_eq_false_iff {n : ℕ}
    (l : List (Circuit Boolean.signature n 1)) (x : BitString n) :
    (Circuit.balanced orGateBM (constFalseBM n) l).eval Boolean.interpretation x 0 = false ↔
      ∀ C ∈ l, C.eval Boolean.interpretation x 0 = false := by
  rw [Circuit.eval_balanced,
    List.balancedFold_hom (g := fun u : BitString 1 => u 0) (op' := (· || ·)) eval_orGateBM l,
    List.balancedFold_eq_foldr]
  induction l with
  | nil => simp [constFalseBM, Boolean.interpretation]
  | cons C rest ih => simp [ih]

/-- **Log-depth fan-in-2 De Morgan gate-consistency verifier** (fan-in-2 `NC¹` analogue of
[Williams2014], Lemma 3.1): checks all `D.size` De Morgan gate equations of `D` in parallel against
a candidate wire-evaluator `E` and combines them using a balanced binary `OR` tree. -/
def verifyDeMorganBM {q m_out : ℕ} (D : Circuit Boolean.signature q m_out)
    (E : Circuit Boolean.signature q D.size) : Circuit Boolean.signature q 1 :=
  (Circuit.balanced orGateBM (constFalseBM (q + D.size))
    (List.ofFn (gateMismatchBM D))).comp (allWiresBM E)

/-- Extract the designated single output wire `B.outputs 0` from a candidate wire-evaluator `E`
with zero added gates and zero added depth. -/
def extractOutput0BM {q : ℕ} (B : Circuit Boolean.signature q 1)
    (E : Circuit Boolean.signature q B.size) : Circuit Boolean.signature q 1 :=
  (Circuit.wiring Boolean.signature fun _ => wireFin (B.outputs 0)).comp (allWiresBM E)

/-- **Combined log-depth De Morgan trace + output UNSAT verifier**: binary `OR` of
`verifyDeMorganBM B E` and `extractOutput0BM B E`. Unsatisfiable iff `E` computes every gate wire
of `B` and `B` itself is unsatisfiable. -/
def verifyAndOutputBM {q : ℕ} (B : Circuit Boolean.signature q 1)
    (E : Circuit Boolean.signature q B.size) : Circuit Boolean.signature q 1 :=
  orGateBM.comp ((verifyDeMorganBM B E).append (extractOutput0BM B E))

/-- Size bound for `verifyDeMorganBM D E`: at most `E.size + 8 * D.size + 1`. -/
theorem size_verifyDeMorganBM_le {q m_out : ℕ} (D : Circuit Boolean.signature q m_out)
    (E : Circuit Boolean.signature q D.size) :
    (verifyDeMorganBM D E).size ≤ E.size + 8 * D.size + 1 := by
  have := size_gateMismatchBM_le D
  circuit_bound [verifyDeMorganBM, allWiresBM, constFalseBM, orGateBM]

/-- Logarithmic additive depth bound for `verifyDeMorganBM D E`: at most
`E.depth + ⌈log₂ D.size⌉ + 4`. -/
theorem depth_verifyDeMorganBM_le {q m_out : ℕ} (D : Circuit Boolean.signature q m_out)
    (E : Circuit Boolean.signature q D.size) :
    (verifyDeMorganBM D E).depth ≤ E.depth + Nat.clog 2 D.size + 4 := by
  have := depth_gateMismatchBM_le D
  circuit_bound [verifyDeMorganBM, allWiresBM, constFalseBM, orGateBM]

/-- `extractOutput0BM B E` has exact gate count `E.size`. -/
@[simp] theorem size_extractOutput0BM {q : ℕ} (B : Circuit Boolean.signature q 1)
    (E : Circuit Boolean.signature q B.size) :
    (extractOutput0BM B E).size = E.size := by
  simp [extractOutput0BM, allWiresBM]

/-- `extractOutput0BM B E` adds zero depth to `E`. -/
theorem depth_extractOutput0BM_le {q : ℕ} (B : Circuit Boolean.signature q 1)
    (E : Circuit Boolean.signature q B.size) :
    (extractOutput0BM B E).depth ≤ E.depth := by
  circuit_bound [extractOutput0BM, allWiresBM]

/-- Size bound for `verifyAndOutputBM B E`: at most `2 * E.size + 8 * B.size + 2`. -/
theorem size_verifyAndOutputBM_le {q : ℕ} (B : Circuit Boolean.signature q 1)
    (E : Circuit Boolean.signature q B.size) :
    (verifyAndOutputBM B E).size ≤ 2 * E.size + 8 * B.size + 2 := by
  have := size_verifyDeMorganBM_le B E
  circuit_bound [verifyAndOutputBM, orGateBM, size_extractOutput0BM]

/-- Logarithmic additive depth bound for `verifyAndOutputBM B E`: at most
`E.depth + ⌈log₂ B.size⌉ + 5`. -/
theorem depth_verifyAndOutputBM_le {q : ℕ} (B : Circuit Boolean.signature q 1)
    (E : Circuit Boolean.signature q B.size) :
    (verifyAndOutputBM B E).depth ≤ E.depth + Nat.clog 2 B.size + 5 := by
  have := depth_verifyDeMorganBM_le B E
  have := depth_extractOutput0BM_le B E
  circuit_bound [verifyAndOutputBM, orGateBM]

/-- **Pointwise trace characterization of `verifyDeMorganBM`**: evaluates to `false` on `idx` iff
`E` computes every gate wire of `D` on `idx`. -/
theorem eval_verifyDeMorganBM_eq_false_iff {q m_out : ℕ} (D : Circuit Boolean.signature q m_out)
    (E : Circuit Boolean.signature q D.size) (idx : BitString q) :
    (verifyDeMorganBM D E).eval Boolean.interpretation idx 0 = false ↔
      E.eval Boolean.interpretation idx = D.program.eval Boolean.interpretation idx := by
  simp only [verifyDeMorganBM, allWiresBM, Circuit.eval_comp, eval_balanced_orGateBM_eq_false_iff,
    Circuit.eval_append, Circuit.eval_wiring, Function.comp_id, List.mem_ofFn,
    forall_exists_index, forall_apply_eq_imp_iff, eval_gateMismatchBM, bne_eq_false_iff_eq]
  refine ⟨fun hall => funext fun k =>
      congrFun (D.program.eq_trace_of_forall_gate (I := Boolean.interpretation)
        (v := Wire.elim idx (E.eval Boolean.interpretation idx)) (fun _ => rfl) hall) (.gate k),
    fun heq k => heq ▸ D.program.trace_gate Boolean.interpretation idx k⟩

/-- Pointwise output agreement: whenever `E` matches `B.program.eval` on `idx`,
`extractOutput0BM B E` agrees with `B` on `idx`. -/
theorem eval_extractOutput0BM_of_eq {q : ℕ} (B : Circuit Boolean.signature q 1)
    (E : Circuit Boolean.signature q B.size) {idx : BitString q}
    (heq : E.eval Boolean.interpretation idx = B.program.eval Boolean.interpretation idx) :
    (extractOutput0BM B E).eval Boolean.interpretation idx 0 =
      B.eval Boolean.interpretation idx 0 := by
  simp only [extractOutput0BM, allWiresBM, circuit_simps, Function.comp_id, finAppend_wireFin, heq]
  rfl

/-- **Pointwise acceptance-count union bound** (powers PCP-free `NC^k`-`CAPP` verification):
every input accepted by `extractOutput0BM B E` is either accepted by `B` or flagged as a gate
mismatch by `verifyDeMorganBM B E`. -/
theorem satCount_extractOutput0BM_le_add_verifyDeMorganBM {q : ℕ}
    (B : Circuit Boolean.signature q 1) (E : Circuit Boolean.signature q B.size) :
    (extractOutput0BM B E).satCount Boolean.interpretation ≤
      B.satCount Boolean.interpretation +
        (verifyDeMorganBM B E).satCount Boolean.interpretation := by
  classical
  refine (Finset.card_le_card fun idx hidx => ?_).trans (Finset.card_union_le _ _)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hidx ⊢
  cases hv : (verifyDeMorganBM B E).eval Boolean.interpretation idx 0 with
  | true => exact Or.inr rfl
  | false =>
    left
    rwa [← eval_extractOutput0BM_of_eq B E ((eval_verifyDeMorganBM_eq_false_iff B E idx).mp hv)]

/-- **Exact UNSAT characterization of `verifyAndOutputBM`**: unsatisfiable iff `E` computes all
gate wires of `B` AND `B` is unsatisfiable. -/
theorem not_mem_CircuitSAT_verifyAndOutputBM_iff {q : ℕ}
    (B : Circuit Boolean.signature q 1) (E : Circuit Boolean.signature q B.size) :
    (⟨q, verifyAndOutputBM B E⟩ ∉ Cslib.Complexity.CircuitSAT) ↔
      E.eval Boolean.interpretation = B.program.eval Boolean.interpretation ∧
      (⟨q, B⟩ ∉ Cslib.Complexity.CircuitSAT) := by
  simp only [Cslib.Complexity.mem_CircuitSAT, not_exists, Bool.not_eq_true, verifyAndOutputBM,
    Circuit.eval_comp, Circuit.eval_append, eval_orGateBM, Bool.or_eq_false_iff, forall_and,
    eval_verifyDeMorganBM_eq_false_iff]
  rw [← funext_iff]
  exact and_congr_right fun hE => forall_congr' fun idx => by
    rw [eval_extractOutput0BM_of_eq B E (congrFun hE idx)]

end VerifyDeMorganBM

/-! ### 2. Universal De Morgan wire evaluator -/

section WireEvaluatorBM

/-- **Universal De Morgan wire-evaluator simulation** ([Williams2014], Lemma 5.1): if
`circuitEvalLanguage` has De Morgan circuits of monotone size bound `sE` and monotone depth bound
`dE`, then any De Morgan circuit `B` on `q` inputs has a multi-output De Morgan wire-evaluator
`E : Circuit Boolean.signature q B.size` computing `B.program.eval`, with size at most
`B.size * (sE N_max + 2)`, depth at most `dE N_max + 1`, and binary code length bounded via
`Boolean.length_encCode_le`, where `N_max = q + 124 * (B.size + 1) * (q + B.size + 2)`. -/
theorem exists_wireEvaluatorBM_of_evalCircuits {sE dE : ℕ → ℕ}
    (hsE : Monotone sE) (hdE : Monotone dE)
    (hEval : ∀ N, ∃ U : Circuit Boolean.signature N 1,
      U.Computes Boolean.interpretation (single (circuitEvalLanguage.slice N)) ∧
      U.size ≤ sE N ∧ U.depth ≤ dE N)
    {q m_out : ℕ} (B : Circuit Boolean.signature q m_out) :
    let N_max := q + 124 * (B.size + 1) * (q + B.size + 2)
    let S_E := B.size * (sE N_max + 2)
    ∃ E : Circuit Boolean.signature q B.size,
      E.eval Boolean.interpretation = B.program.eval Boolean.interpretation ∧
      E.size ≤ S_E ∧
      E.depth ≤ dE N_max + 1 ∧
      (Boolean.encCode E.code).length ≤
        2 * S_E * (23 + 8 * (q + S_E)) + 1 + B.size * (2 * (q + S_E) + 1) := by
  classical
  intro N_max S_E
  have hgate (k : Fin B.size) : ∃ Ek : Circuit Boolean.signature q 1,
      (∀ idx, Ek.eval Boolean.interpretation idx 0 =
        B.program.eval Boolean.interpretation idx k) ∧
      Ek.size ≤ sE N_max + 2 ∧ Ek.depth ≤ dE N_max + 1 := by
    let Bk : Circuit Boolean.signature q 1 := ⟨B.program, fun _ => .gate k⟩
    have hN : (evalPrefix Bk).length + q ≤ N_max :=
      (Nat.add_le_add_right (length_evalPrefix_le_of_le le_rfl Bk le_rfl) q).trans_eq
        (Nat.add_comm _ _)
    obtain ⟨U, hUc, hUs, hUd⟩ := hEval ((evalPrefix Bk).length + q)
    refine ⟨prefixCircuit (evalPrefix Bk) U, fun idx => ?_,
      (size_prefixCircuit _ U).trans_le ((Nat.add_le_add_left (hUs.trans (hsE hN)) 2).trans_eq
        (Nat.add_comm _ _)),
      (depth_prefixCircuit_le _ U).trans (Nat.add_le_add_right (hUd.trans (hdE hN)) 1)⟩
    rw [eval_prefixCircuit, Circuit.computes_single_iff.mp hUc, Bool.eq_iff_iff,
      Language.slice_eq_true_iff, List.ofFn_fin_append, List.ofFn_getElem,
      mem_circuitEvalLanguage_evalPrefix]
    rfl
  choose Ek hEk_eval hEk_size hEk_depth using hgate
  have hE_size : (Circuit.pi Ek).size ≤ S_E := by
    simpa [Circuit.size_pi] using Finset.sum_le_card_nsmul Finset.univ (fun k => (Ek k).size)
      (sE N_max + 2) fun k _ => hEk_size k
  exact ⟨Circuit.pi Ek, funext fun idx => funext fun k =>
    (congrFun (Circuit.eval_pi Ek idx) k).trans (hEk_eval k idx),
    hE_size, Circuit.depth_pi_le Ek hEk_depth, (Boolean.length_encCode_le _).trans (by gcongr)⟩

end WireEvaluatorBM

/-! ### 3. Size/depth-guarded certificate decoders and native `MultiTapeTM` compilers -/

section CertCompileBM

/-- Decode a framed certificate bit string `w` into a valid De Morgan circuit
`E : Circuit Boolean.signature q sOut` obeying `E.size ≤ sE` and `E.depth ≤ dE`. -/
noncomputable def decodeWireEvalBM (q sOut sE dE : ℕ) (w : List Bool) :
    Option (Circuit Boolean.signature q sOut) :=
  match Boolean.partialDecoderCode.decode (undelimit w) with
  | none => none
  | some code =>
    match Circuit.ofCode (σ := Boolean.signature) q sOut code with
    | none => none
    | some E => if E.size ≤ sE ∧ E.depth ≤ dE then some E else none

/-- Decoding a framed canonical code of a valid within-budget circuit `E` recovers `E`. -/
theorem decodeWireEvalBM_frame_append {q sOut sE dE : ℕ}
    (E : Circuit Boolean.signature q sOut) (hsz : E.size ≤ sE) (hd : E.depth ≤ dE)
    (pad : List Bool) :
    decodeWireEvalBM q sOut sE dE (delimit (Boolean.encCode E.code) ++ pad) = some E := by
  simp only [decodeWireEvalBM, undelimit_delimit_append, PartialDecoder.decode_enc,
    Circuit.ofCode_code, hsz, hd, and_self, ↓reduceIte]

/-- Every circuit accepted by `decodeWireEvalBM` satisfies `E.size ≤ sE`, `E.depth ≤ dE`, and
`2 * (Boolean.encCode E.code).length ≤ w.length`. -/
theorem spec_of_decodeWireEvalBM_eq_some {q sOut sE dE : ℕ} {w : List Bool}
    {E : Circuit Boolean.signature q sOut} (h : decodeWireEvalBM q sOut sE dE w = some E) :
    E.size ≤ sE ∧ E.depth ≤ dE ∧ 2 * (Boolean.encCode E.code).length ≤ w.length := by
  unfold decodeWireEvalBM at h
  split at h <;> try cases h
  split at h <;> try cases h
  split_ifs at h with hbd
  obtain rfl := Option.some.inj h
  rw [Circuit.code_of_ofCode_eq_some ‹_›,
    (Boolean.partialDecoderCode.decode_eq_some_iff _ _).mp ‹_›]
  have := length_undelimit_add_dropDelimited_le w
  exact ⟨hbd.1, hbd.2, by omega⟩

/-- Total size- and depth-guarded gate-consistency circuit: emits `verifyDeMorganBM B E` on valid
within-budget wire-evaluator certificates and `constTrueBM q` otherwise. -/
noncomputable def verifyCircuitBM {q : ℕ} (B : Circuit Boolean.signature q 1) (sE dE : ℕ)
    (w : List Bool) : Circuit Boolean.signature q 1 :=
  match decodeWireEvalBM q B.size sE dE w with
  | some E => verifyDeMorganBM B E
  | none => constTrueBM q

/-- Total size- and depth-guarded extracted-output circuit: emits `extractOutput0BM B E` on valid
within-budget wire-evaluator certificates and `constFalseBM q` otherwise. -/
noncomputable def outputCircuitBM {q : ℕ} (B : Circuit Boolean.signature q 1) (sE dE : ℕ)
    (w : List Bool) : Circuit Boolean.signature q 1 :=
  match decodeWireEvalBM q B.size sE dE w with
  | some E => extractOutput0BM B E
  | none => constFalseBM q

/-- Total size- and depth-guarded combined UNSAT verifier circuit: emits `verifyAndOutputBM B E` on
valid within-budget wire-evaluator certificates and `constTrueBM q` otherwise. -/
noncomputable def verifyAndOutputCertBM {q : ℕ} (B : Circuit Boolean.signature q 1) (sE dE : ℕ)
    (w : List Bool) : Circuit Boolean.signature q 1 :=
  match decodeWireEvalBM q B.size sE dE w with
  | some E => verifyAndOutputBM B E
  | none => constTrueBM q

/-- When `decodeWireEvalBM` succeeds, `verifyCircuitBM` reduces to `verifyDeMorganBM`. -/
theorem verifyCircuitBM_eq_of_decode_eq_some {q : ℕ} (B : Circuit Boolean.signature q 1)
    {sE dE : ℕ} {w : List Bool} {E : Circuit Boolean.signature q B.size}
    (h : decodeWireEvalBM q B.size sE dE w = some E) :
    verifyCircuitBM B sE dE w = verifyDeMorganBM B E := by
  simp only [verifyCircuitBM, h]

/-- When `decodeWireEvalBM` succeeds, `outputCircuitBM` reduces to `extractOutput0BM`. -/
theorem outputCircuitBM_eq_of_decode_eq_some {q : ℕ} (B : Circuit Boolean.signature q 1)
    {sE dE : ℕ} {w : List Bool} {E : Circuit Boolean.signature q B.size}
    (h : decodeWireEvalBM q B.size sE dE w = some E) :
    outputCircuitBM B sE dE w = extractOutput0BM B E := by
  simp only [outputCircuitBM, h]

theorem size_verifyCircuitBM_le {q : ℕ} (B : Circuit Boolean.signature q 1) (sE dE : ℕ)
    (w : List Bool) : (verifyCircuitBM B sE dE w).size ≤ sE + 8 * B.size + 1 := by
  unfold verifyCircuitBM
  split
  · grind [spec_of_decodeWireEvalBM_eq_some ‹_›, size_verifyDeMorganBM_le]
  · simp [constTrueBM]

theorem depth_verifyCircuitBM_le {q : ℕ} (B : Circuit Boolean.signature q 1) (sE dE : ℕ)
    (w : List Bool) : (verifyCircuitBM B sE dE w).depth ≤ dE + Nat.clog 2 B.size + 4 := by
  unfold verifyCircuitBM
  split
  · grind [spec_of_decodeWireEvalBM_eq_some ‹_›, depth_verifyDeMorganBM_le]
  · simp [constTrueBM]

theorem size_outputCircuitBM_le {q : ℕ} (B : Circuit Boolean.signature q 1) (sE dE : ℕ)
    (w : List Bool) : (outputCircuitBM B sE dE w).size ≤ sE + 1 := by
  unfold outputCircuitBM
  split
  · grind [spec_of_decodeWireEvalBM_eq_some ‹_›, size_extractOutput0BM]
  · simp [constFalseBM]

theorem depth_outputCircuitBM_le {q : ℕ} (B : Circuit Boolean.signature q 1) (sE dE : ℕ)
    (w : List Bool) : (outputCircuitBM B sE dE w).depth ≤ dE + 1 := by
  unfold outputCircuitBM
  split
  · grind [spec_of_decodeWireEvalBM_eq_some ‹_›, depth_extractOutput0BM_le]
  · simp [constFalseBM]

theorem size_verifyAndOutputCertBM_le {q : ℕ} (B : Circuit Boolean.signature q 1) (sE dE : ℕ)
    (w : List Bool) : (verifyAndOutputCertBM B sE dE w).size ≤ 2 * sE + 8 * B.size + 2 := by
  unfold verifyAndOutputCertBM
  split
  · grind [spec_of_decodeWireEvalBM_eq_some ‹_›, size_verifyAndOutputBM_le]
  · simp [constTrueBM]

theorem depth_verifyAndOutputCertBM_le {q : ℕ} (B : Circuit Boolean.signature q 1) (sE dE : ℕ)
    (w : List Bool) : (verifyAndOutputCertBM B sE dE w).depth ≤ dE + Nat.clog 2 B.size + 5 := by
  unfold verifyAndOutputCertBM
  split
  · grind [spec_of_decodeWireEvalBM_eq_some ‹_›, depth_verifyAndOutputBM_le]
  · simp [constTrueBM]

/-- Pointwise acceptance-count union bound for the total guarded circuits `outputCircuitBM` and
`verifyCircuitBM` (valid on every certificate `w`, including malformed ones). -/
theorem satCount_outputCircuitBM_le_add_verifyCircuitBM {q : ℕ}
    (B : Circuit Boolean.signature q 1) (sE dE : ℕ) (w : List Bool) :
    (outputCircuitBM B sE dE w).satCount Boolean.interpretation ≤
      B.satCount Boolean.interpretation +
        (verifyCircuitBM B sE dE w).satCount Boolean.interpretation := by
  rcases h : decodeWireEvalBM q B.size sE dE w with _ | E
  · simp [outputCircuitBM, h, Circuit.satCount, constFalseBM, Boolean.interpretation]
  · simpa [outputCircuitBM, verifyCircuitBM, h] using
      satCount_extractOutput0BM_le_add_verifyDeMorganBM B E

/-- Completeness of `verifyCircuitBM` on a valid certificate for a faithful wire evaluator `E`:
the mismatch circuit accepts zero inputs. -/
theorem satCount_verifyCircuitBM_eq_zero_of_decode {q : ℕ} (B : Circuit Boolean.signature q 1)
    {sE dE : ℕ} {w : List Bool} {E : Circuit Boolean.signature q B.size}
    (hdec : decodeWireEvalBM q B.size sE dE w = some E)
    (heval : E.eval Boolean.interpretation = B.program.eval Boolean.interpretation) :
    (verifyCircuitBM B sE dE w).satCount Boolean.interpretation = 0 := by
  simp [verifyCircuitBM_eq_of_decode_eq_some B hdec, Circuit.satCount,
    fun idx => (eval_verifyDeMorganBM_eq_false_iff B E idx).mpr (congrFun heval idx)]

/-- Completeness of `outputCircuitBM` on a valid certificate for a faithful wire evaluator `E`:
the extracted-output circuit has the exact same satisfying-assignment count as `B`. -/
theorem satCount_outputCircuitBM_eq_of_decode {q : ℕ} (B : Circuit Boolean.signature q 1)
    {sE dE : ℕ} {w : List Bool} {E : Circuit Boolean.signature q B.size}
    (hdec : decodeWireEvalBM q B.size sE dE w = some E)
    (heval : E.eval Boolean.interpretation = B.program.eval Boolean.interpretation) :
    (outputCircuitBM B sE dE w).satCount Boolean.interpretation =
      B.satCount Boolean.interpretation := by
  simp [outputCircuitBM_eq_of_decode_eq_some B hdec, Circuit.satCount,
    fun idx => eval_extractOutput0BM_of_eq B E (congrFun heval idx)]

/-- Exact UNSAT characterization for `verifyAndOutputCertBM`. -/
theorem not_mem_CircuitSAT_verifyAndOutputCertBM_iff {q : ℕ}
    (B : Circuit Boolean.signature q 1) (sE dE : ℕ) (w : List Bool) :
    (⟨q, verifyAndOutputCertBM B sE dE w⟩ ∉ Cslib.Complexity.CircuitSAT) ↔
      ∃ E : Circuit Boolean.signature q B.size,
        decodeWireEvalBM q B.size sE dE w = some E ∧
        E.eval Boolean.interpretation = B.program.eval Boolean.interpretation ∧
        (⟨q, B⟩ ∉ Cslib.Complexity.CircuitSAT) := by
  rcases h : decodeWireEvalBM q B.size sE dE w with _ | E
  · simp [verifyAndOutputCertBM, h, Cslib.Complexity.mem_CircuitSAT, constTrueBM,
      Boolean.interpretation]
  · simpa [verifyAndOutputCertBM, h] using not_mem_CircuitSAT_verifyAndOutputBM_iff B E

/-! #### Raw code compilation and native `ComputableInPolyTime` certificates -/

private def bmGateMismatchCode (nW q k : ℕ) (g : Boolean.Op × List ℕ) :
    List (Boolean.Op × List ℕ) × List ℕ :=
  match g.1 with
  | .const false => Circuit.formulaCode nW bmMismatchConstFalse fun _ => q + k
  | .const true => Circuit.formulaCode nW bmMismatchConstTrue fun _ => q + k
  | .not => Circuit.formulaCode nW bmMismatchNot ![q + k, g.2.getD 0 0]
  | .and => Circuit.formulaCode nW bmMismatchAnd ![q + k, g.2.getD 0 0, g.2.getD 1 0]
  | .or => Circuit.formulaCode nW bmMismatchOr ![q + k, g.2.getD 0 0, g.2.getD 1 0]

private theorem code_gateMismatchBM {q m_out : ℕ} (D : Circuit Boolean.signature q m_out)
    (k : Fin D.size) :
    (gateMismatchBM D k).code =
      bmGateMismatchCode (q + D.size) q k.val (D.program.lines k).code := by
  unfold gateMismatchBM bmGateMismatchCode
  rcases D.program.lines k with ⟨op, ws⟩
  cases op with
  | const b => cases b <;> exact (Circuit.formulaCode_eq_code _ _).symm
  | not | and | or =>
    rw [← Circuit.formulaCode_eq_code]
    congr 1
    funext i
    fin_cases i <;> simp [Line.code, List.ofFn_succ, wireFin]

private def allWiresBMCode (q : ℕ) (Ecode : List (Boolean.Op × List ℕ) × List ℕ) :
    List (Boolean.Op × List ℕ) × List ℕ :=
  Circuit.appendCode q ([], List.range q) Ecode

private theorem code_allWiresBM {q s : ℕ} (E : Circuit Boolean.signature q s) :
    (allWiresBM E).code = allWiresBMCode q E.code := by
  rw [allWiresBM, allWiresBMCode, Circuit.code_append,
    Circuit.code_wiring_eq_map (f := (id : Fin q → Fin q)) (g := id) (fun _ => rfl), List.map_id]

private def verifyDeMorganBMCode (q : ℕ)
    (Bcode Ecode : List (Boolean.Op × List ℕ) × List ℕ) :
    List (Boolean.Op × List ℕ) × List ℕ :=
  let s := Bcode.1.length
  let nW := q + s
  let checks := Bcode.1.zipIdx.map fun gk => bmGateMismatchCode nW q gk.2 gk.1
  let balCode :=
    Circuit.balancedCode nW ([(.or, [0, 1])], [2]) ([(.const false, [])], [nW]) checks
  Circuit.compCode q balCode (allWiresBMCode q Ecode)

private theorem code_verifyDeMorganBM {q m_out : ℕ} (B : Circuit Boolean.signature q m_out)
    (E : Circuit Boolean.signature q B.size) :
    (verifyDeMorganBM B E).code = verifyDeMorganBMCode q B.code E.code := by
  have hchecks : B.code.1.zipIdx.map (fun gk => bmGateMismatchCode (q + B.size) q gk.2 gk.1) =
      (List.ofFn (gateMismatchBM B)).map Circuit.code := by
    rw [show B.code.1 = B.program.code from rfl]
    refine List.ext_getElem
      (by rw [List.length_map, List.length_zipIdx, Program.length_code, List.length_map,
        List.length_ofFn]) fun i _ _ => ?_
    simp [Program.code_eq_ofFn_lines, code_gateMismatchBM]
  unfold verifyDeMorganBM verifyDeMorganBMCode
  dsimp only
  rw [Circuit.code_comp, Circuit.code_balanced, code_allWiresBM, Circuit.length_code_fst, hchecks]
  simp [orGateBM, constFalseBM, Circuit.code_oneGate]

private def extractOutput0BMCode (q : ℕ)
    (Bcode Ecode : List (Boolean.Op × List ℕ) × List ℕ) :
    List (Boolean.Op × List ℕ) × List ℕ :=
  Circuit.compCode q ([], [Bcode.2.getD 0 0]) (allWiresBMCode q Ecode)

private theorem code_extractOutput0BM {q : ℕ} (B : Circuit Boolean.signature q 1)
    (E : Circuit Boolean.signature q B.size) :
    (extractOutput0BM B E).code = extractOutput0BMCode q B.code E.code := by
  rw [extractOutput0BM, extractOutput0BMCode, Circuit.code_comp, Circuit.code_wiring,
    code_allWiresBM]
  simp [wireFin, Circuit.code]

private def verifyAndOutputBMCode (q : ℕ)
    (Bcode Ecode : List (Boolean.Op × List ℕ) × List ℕ) :
    List (Boolean.Op × List ℕ) × List ℕ :=
  Circuit.compCode q ([(.or, [0, 1])], [2])
    (Circuit.appendCode q (verifyDeMorganBMCode q Bcode Ecode)
      (extractOutput0BMCode q Bcode Ecode))

private theorem code_verifyAndOutputBM {q : ℕ} (B : Circuit Boolean.signature q 1)
    (E : Circuit Boolean.signature q B.size) :
    (verifyAndOutputBM B E).code = verifyAndOutputBMCode q B.code E.code := by
  simp [verifyAndOutputBM, verifyAndOutputBMCode, Circuit.code_comp, Circuit.code_append,
    orGateBM, Circuit.code_oneGate, code_verifyDeMorganBM, code_extractOutput0BM]

private theorem computableInPolyTime_bmGateMismatchCode :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × ((Boolean.Op × List ℕ) × ℕ) =>
        bmGateMismatchCode p.1.1 p.1.2 p.2.2 p.2.1)
      (encProd (encProd encNat encNat) (encProd Boolean.encGate encUnary))
      Boolean.encCode := by
  let In := (ℕ × ℕ) × ((Boolean.Op × List ℕ) × ℕ)
  let encIn := encProd (encProd encNat encNat) (encProd Boolean.encGate encUnary)
  have hout : ComputableInPolyTime (fun p : In => p.1.2 + p.2.2) encIn encNat := by polytime
  have hw (j : ℕ) : ComputableInPolyTime (fun p : In => p.2.1.2.getD j 0) encIn encNat :=
    ComputableInPolyTime.listGetD_binary 0 (by polytime) (by polytime)
  refine ComputableInPolyTime.finite_cases (tag := fun p : In => p.2.1.1)
    (branch := fun op p => bmGateMismatchCode p.1.1 p.1.2 p.2.2 (op, p.2.1.2))
    (by polytime) fun op => ?_
  cases op <;> try cases ‹Bool›
  all_goals refine Circuit.computableInPolyTime_formulaCode _ (by polytime) fun i => ?_
  all_goals fin_cases i <;> first | exact hout | exact hw 0 | exact hw 1

private theorem computableInPolyTime_allWiresBMCode {γ : Type} {encIn : γ ↪ List Bool}
    {q : γ → ℕ} {Ecode : γ → List (Boolean.Op × List ℕ) × List ℕ}
    (hq : ComputableInPolyTime q encIn encUnary)
    (hE : ComputableInPolyTime Ecode encIn Boolean.encCode) :
    ComputableInPolyTime (fun a => allWiresBMCode (q a) (Ecode a)) encIn Boolean.encCode := by
  have _ : ComputableInPolyTime (fun a => List.range (q a)) encIn (encList encNat) :=
    (ComputableInPolyTime.unary_to_binary.map.comp (ComputableInPolyTime.range.comp hq)).of_enc_eq
      fun _ => congrArg (encList encNat) (by simp)
  exact Circuit.computableInPolyTime_appendCode (by polytime) (by polytime) hE

private theorem computableInPolyTime_verifyDeMorganBMCode {γ : Type} {encIn : γ ↪ List Bool}
    {q : γ → ℕ} {Bcode Ecode : γ → List (Boolean.Op × List ℕ) × List ℕ}
    (hq : ComputableInPolyTime q encIn encUnary)
    (hB : ComputableInPolyTime Bcode encIn Boolean.encCode)
    (hE : ComputableInPolyTime Ecode encIn Boolean.encCode) :
    ComputableInPolyTime (fun a => verifyDeMorganBMCode (q a) (Bcode a) (Ecode a))
      encIn Boolean.encCode := by
  have _ := computableInPolyTime_allWiresBMCode hq hE
  have _ : ComputableInPolyTime
      (fun a => (Bcode a).1.zipIdx.map fun gk =>
        bmGateMismatchCode (q a + (Bcode a).1.length) (q a) gk.2 gk.1)
      encIn (encList Boolean.encCode) :=
    ComputableInPolyTime.mapWith computableInPolyTime_bmGateMismatchCode
      (show ComputableInPolyTime (fun a => (q a + (Bcode a).1.length, q a)) encIn
        (encProd encNat encNat) by polytime)
      ((ComputableInPolyTime.zipIdx Boolean.encGate).comp hB.fst')
  polytime [verifyDeMorganBMCode]

private theorem computableInPolyTime_extractOutput0BMCode {γ : Type} {encIn : γ ↪ List Bool}
    {q : γ → ℕ} {Bcode Ecode : γ → List (Boolean.Op × List ℕ) × List ℕ}
    (hq : ComputableInPolyTime q encIn encUnary)
    (hB : ComputableInPolyTime Bcode encIn Boolean.encCode)
    (hE : ComputableInPolyTime Ecode encIn Boolean.encCode) :
    ComputableInPolyTime (fun a => extractOutput0BMCode (q a) (Bcode a) (Ecode a))
      encIn Boolean.encCode :=
  Circuit.computableInPolyTime_compCode (by polytime) (by polytime)
    (computableInPolyTime_allWiresBMCode hq hE)

private theorem computableInPolyTime_decodeWireEvalBMCode {α : Type} {enc : α ↪ List Bool}
    {q sE dE : α → ℕ} (B : ∀ a, Circuit Boolean.signature (q a) 1)
    (hq : ComputableInPolyTime q enc encUnary)
    (hB : ComputableInPolyTime (fun a => (B a).code) enc Boolean.encCode)
    (hsE : ComputableInPolyTime sE enc encUnary)
    (hdE : ComputableInPolyTime dE enc encUnary) :
    ComputableInPolyTime
      (fun p : α × List Bool =>
        (decodeWireEvalBM (q p.1) (B p.1).size (sE p.1) (dE p.1) p.2).map Circuit.code)
      (encProd enc encBits) (encOption Boolean.encCode) := by
  have hsOut : ComputableInPolyTime (fun a => (B a).size) enc encUnary :=
    (show ComputableInPolyTime (fun a => (B a).code.1.length) enc encUnary by polytime).of_enc_eq
      fun a => congrArg encUnary (Circuit.length_code_fst (B a)).symm
  have _ : ComputableInPolyTime
      (fun p : α × List Bool => Boolean.partialDecoderCode.decode (undelimit p.2))
      (encProd enc encBits) (encOption Boolean.encCode) :=
    Boolean.partialDecoderCode.computable.comp (by polytime)
  have _ : ComputableInPolyTime
      (fun t : (α × List Bool) × (List (Boolean.Op × List ℕ) × List ℕ) =>
        (Circuit.ofCode (σ := Boolean.signature) (q t.1.1) (B t.1.1).size t.2).isSome)
      (encProd (encProd enc encBits) Boolean.encCode) encBool :=
    Circuits.computableInPolyTime_isSome_ofCode
      (ComputableInPolyTime.of_finite Boolean.signature.Arity)
      (by polytime) (by polytime) (by polytime)
  refine (show ComputableInPolyTime (fun p : α × List Bool =>
      (Boolean.partialDecoderCode.decode (undelimit p.2)).elim none fun code =>
        if (Circuit.ofCode (σ := Boolean.signature) (q p.1) (B p.1).size code).isSome &&
            decide (code.1.length ≤ sE p.1) && decide (depthCode (q p.1) code ≤ dE p.1) then
          some code
        else none)
      (encProd enc encBits) (encOption Boolean.encCode) by polytime).of_enc_eq fun p =>
    congrArg (encOption Boolean.encCode) ?_
  unfold decodeWireEvalBM
  rcases Boolean.partialDecoderCode.decode (undelimit p.2) with _ | code
  · rfl
  · rcases hof : Circuit.ofCode (σ := Boolean.signature) (q p.1) (B p.1).size code with _ | E
    · simp [hof]
    · have hEcode := Circuit.code_of_ofCode_eq_some hof
      subst hEcode
      simp only [Option.elim_some, Circuit.ofCode_code, Option.isSome_some,
        depthCode_code, Bool.and_eq_true, decide_eq_true_eq]
      rw [Circuit.length_code_fst E]
      split_ifs <;> simp_all

private theorem computableInPolyTime_certCircuitBM {α : Type} {enc : α ↪ List Bool}
    {q sE dE : α → ℕ} (B : ∀ a, Circuit Boolean.signature (q a) 1)
    (hq : ComputableInPolyTime q enc encUnary)
    (hB : ComputableInPolyTime (fun a => (B a).code) enc Boolean.encCode)
    (hsE : ComputableInPolyTime sE enc encUnary)
    (hdE : ComputableInPolyTime dE enc encUnary)
    (defaultVal : Bool)
    (f : ∀ {q : ℕ} (B : Circuit Boolean.signature q 1),
      Circuit Boolean.signature q B.size → Circuit Boolean.signature q 1)
    (codeFn : ℕ → List (Boolean.Op × List ℕ) × List ℕ →
      List (Boolean.Op × List ℕ) × List ℕ → List (Boolean.Op × List ℕ) × List ℕ)
    (hcode : ∀ {q : ℕ} (B : Circuit Boolean.signature q 1)
      (E : Circuit Boolean.signature q B.size), (f B E).code = codeFn q B.code E.code)
    (hcode_pt : ∀ {γ : Type} {encIn : γ ↪ List Bool} {q' : γ → ℕ}
      {Bcode Ecode : γ → List (Boolean.Op × List ℕ) × List ℕ},
      ComputableInPolyTime q' encIn encUnary →
      ComputableInPolyTime Bcode encIn Boolean.encCode →
      ComputableInPolyTime Ecode encIn Boolean.encCode →
      ComputableInPolyTime (fun a => codeFn (q' a) (Bcode a) (Ecode a))
        encIn Boolean.encCode) :
    ComputableInPolyTime
      (fun p : α × List Bool =>
        (⟨q p.1, match decodeWireEvalBM (q p.1) (B p.1).size (sE p.1) (dE p.1) p.2 with
          | some E => f (B p.1) E
          | none => Circuit.oneGate (σ := Boolean.signature) (.const defaultVal) Fin.elim0⟩ :
          Σ n, Circuit Boolean.signature n 1))
      (encProd enc encBits) (Boolean.encCircuit 1) := by
  have hdec := computableInPolyTime_decodeWireEvalBMCode B hq hB hsE hdE
  have _ : ComputableInPolyTime
      (fun t : (α × List Bool) × (List (Boolean.Op × List ℕ) × List ℕ) =>
        codeFn (q t.1.1) (B t.1.1).code t.2)
      (encProd (encProd enc encBits) Boolean.encCode) Boolean.encCode :=
    hcode_pt (by polytime) (by polytime) (by polytime)
  refine (hdec.optionElimWithInput
    (body := fun p code => (q p.1, codeFn (q p.1) (B p.1).code code))
    (show ComputableInPolyTime
      (fun p : α × List Bool => (q p.1, ([(Boolean.Op.const defaultVal, [])], [q p.1])))
      (encProd enc encBits) (encProd encUnary Boolean.encCode) by polytime)
    (by polytime)).of_enc_eq fun p => by
    cases decodeWireEvalBM (q p.1) (B p.1).size (sE p.1) (dE p.1) p.2 <;>
      simp [Boolean.encCircuit_apply, Circuit.code_oneGate, hcode]

/-- Native `MultiTapeTM` polynomial-time compiler for `verifyCircuitBM`. -/
theorem computableInPolyTime_verifyCircuitBM {α : Type} {enc : α ↪ List Bool}
    {q sE dE : α → ℕ} (B : ∀ a, Circuit Boolean.signature (q a) 1)
    (hq : ComputableInPolyTime q enc encUnary)
    (hB : ComputableInPolyTime (fun a => (B a).code) enc Boolean.encCode)
    (hsE : ComputableInPolyTime sE enc encUnary)
    (hdE : ComputableInPolyTime dE enc encUnary) :
    ComputableInPolyTime
      (fun p : α × List Bool =>
        (⟨q p.1, verifyCircuitBM (B p.1) (sE p.1) (dE p.1) p.2⟩ :
          Σ n, Circuit Boolean.signature n 1))
      (encProd enc encBits) (Boolean.encCircuit 1) :=
  (computableInPolyTime_certCircuitBM B hq hB hsE hdE true
    verifyDeMorganBM verifyDeMorganBMCode code_verifyDeMorganBM
    computableInPolyTime_verifyDeMorganBMCode).of_enc_eq fun p => by
      simp only [verifyCircuitBM, constTrueBM]
      cases decodeWireEvalBM (q p.1) (B p.1).size (sE p.1) (dE p.1) p.2 <;> rfl

/-- Native `MultiTapeTM` polynomial-time compiler for `outputCircuitBM`. -/
theorem computableInPolyTime_outputCircuitBM {α : Type} {enc : α ↪ List Bool}
    {q sE dE : α → ℕ} (B : ∀ a, Circuit Boolean.signature (q a) 1)
    (hq : ComputableInPolyTime q enc encUnary)
    (hB : ComputableInPolyTime (fun a => (B a).code) enc Boolean.encCode)
    (hsE : ComputableInPolyTime sE enc encUnary)
    (hdE : ComputableInPolyTime dE enc encUnary) :
    ComputableInPolyTime
      (fun p : α × List Bool =>
        (⟨q p.1, outputCircuitBM (B p.1) (sE p.1) (dE p.1) p.2⟩ :
          Σ n, Circuit Boolean.signature n 1))
      (encProd enc encBits) (Boolean.encCircuit 1) :=
  (computableInPolyTime_certCircuitBM B hq hB hsE hdE false
    extractOutput0BM extractOutput0BMCode code_extractOutput0BM
    computableInPolyTime_extractOutput0BMCode).of_enc_eq fun p => by
      simp only [outputCircuitBM, constFalseBM]
      cases decodeWireEvalBM (q p.1) (B p.1).size (sE p.1) (dE p.1) p.2 <;> rfl

/-- Native `MultiTapeTM` polynomial-time compiler for `verifyAndOutputCertBM`. -/
theorem computableInPolyTime_verifyAndOutputCertBM {α : Type} {enc : α ↪ List Bool}
    {q sE dE : α → ℕ} (B : ∀ a, Circuit Boolean.signature (q a) 1)
    (hq : ComputableInPolyTime q enc encUnary)
    (hB : ComputableInPolyTime (fun a => (B a).code) enc Boolean.encCode)
    (hsE : ComputableInPolyTime sE enc encUnary)
    (hdE : ComputableInPolyTime dE enc encUnary) :
    ComputableInPolyTime
      (fun p : α × List Bool =>
        (⟨q p.1, verifyAndOutputCertBM (B p.1) (sE p.1) (dE p.1) p.2⟩ :
          Σ n, Circuit Boolean.signature n 1))
      (encProd enc encBits) (Boolean.encCircuit 1) :=
  (computableInPolyTime_certCircuitBM B hq hB hsE hdE true
    verifyAndOutputBM verifyAndOutputBMCode code_verifyAndOutputBM fun hq' hB' hE' => by
      have _ := computableInPolyTime_verifyDeMorganBMCode hq' hB' hE'
      have _ := computableInPolyTime_extractOutput0BMCode hq' hB' hE'
      polytime [verifyAndOutputBMCode]).of_enc_eq fun p => by
      simp only [verifyAndOutputCertBM, constTrueBM]
      cases decodeWireEvalBM (q p.1) (B p.1).size (sE p.1) (dE p.1) p.2 <;> rfl

end CertCompileBM

end Cslib.Complexity.AlgorithmsToLowerBounds
