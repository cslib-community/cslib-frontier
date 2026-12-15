/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.Certificate
public import CslibFrontier.Crypto.Protocols.UC.Quantum.MachineEquivalence
import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.Link
import CslibFrontier.Computability.Probabilistic.Oracle.Guard
import CslibFrontier.Computability.Probabilistic.Oracle.Combinators
import CslibFrontier.Tactic.PolyTime

/-!
# Placing a quantum machine in a larger interface

A permutation of a closed machine's private register preserves its strict QPT certificate.
For an embedding into a larger handler, the lowered program sends its device requests on
the corresponding channels. The relabeling leaves payloads unchanged, and an implementation
needs only the prefix of each reply that the original machine could inspect.

## Main results

* `QMachine.IsQPTFamily.place` preserves the certificate under a bijective placement.
* `FullParallel.renameQuery_ppt` preserves strict oracle PPT under channel relabeling.
* `FullParallel.qLowerWith_deviceAt` relates typed wire placement to word program relabeling.
-/

public noncomputable section
namespace Cslib.Crypto.Protocols.UC.Quantum

open Cslib.Quantum Cslib.Probability Turing.MultiTapeTM

namespace FullParallel

/-- The vacuous lending equivalence on a closed machine's imported port. -/
abbrev emptyLend (_ : ℕ) (q : Empty) : Empty ≃ Fin 0 := q.elim

/-- Relabel an exported word request without imposing a reply cap on the underlying word program. -/
@[expose] def renameQuery {Op Op' : Type} (f : Op → Op') (q : Op × List Bool) :
    FunctionOracleComp Op' (List Bool) :=
  ProbOracleComp.query (f q.1, q.2)

/-- Channel relabeling is strict oracle PPT. The original clock bounds inspected reply prefixes. -/
theorem renameQuery_ppt {Op Op' α β : Type} [DecidableEq Op] [DecidableEq Op'] [Finite Op']
    {input : α ↪ List Bool} {output : β ↪ List Bool} {prog : α → FunctionOracleComp Op β}
    (h : IsOraclePPTOn input output prog) (f : Op → Op') :
    IsOraclePPTOn input output (fun a => ProbOracleComp.simulate (renameQuery f) (prog a)) := by
  let _ := h.finite_operations
  have hf : ComputableInPolyTime f (encFinite Op) (encFinite Op') := .of_finite _
  exact h.simulate_guardedQueriesTo (valid := fun _ => true)
    (operationEncoding := encFinite Op) (externalEncoding := encFinite Op')
    (encode := fun x => (f x.2.1, x.2.2)) (.const true)
    (by polytime)

/-- A device-only closed word program can run in any larger word interface. -/
@[expose] def addChannels {Ch : Type} : DeviceOperation ⊕ WordInterface.empty.Channel →
  DeviceOperation ⊕ Ch :=
  Sum.elim Sum.inl Empty.elim

/-- Lowering after placing a closed activation agrees with relabeling its device words. -/
theorem qLowerWith_deviceAt {ι V V' α : Type} {L E : ι → Type} (iE : WordInterface E)
    {card : ι → ℕ} (lend : ∀ q, L q ≃ Fin (card q)) (pos : WirePos V') (f : V ↪ V')
    (limit : ℕ) (prog : ProbOracleComp (QPorts V (fun _ : Empty => Empty) OracleSpec.empty) α) :
    qLowerWith iE lend pos limit (ProbOracleComp.simulate (deviceAt f) prog) =
      ProbOracleComp.simulate (renameQuery addChannels)
        (qLowerWith WordInterface.empty (emptyLend 0)
          (f.trans pos) limit prog) := by
  rw [qLowerWith, qLowerWith, ProbOracleComp.simulate_simulate, ProbOracleComp.simulate_simulate]
  refine congrArg (fun h => ProbOracleComp.simulate h prog) ?_
  funext q
  rcases q with op | ⟨i, _⟩
  · change ProbOracleComp.simulate _
      (ProbOracleComp.query (spec := QPorts V' L E) (.inl (op.map f))) = _
    rw [ProbOracleComp.simulate_query]
    rw [show qLowerQuery iE lend pos limit (.inl (op.map f)) =
        lowerOp pos (op.map f) from rfl,
      show qLowerQuery WordInterface.empty (emptyLend 0) (f.trans pos) limit (.inl op) =
        lowerOp (f.trans pos) op from rfl,
      lowerOp_map]
    rcases op with ⟨k, wires, gate⟩
    cases gate with
    | unitary U =>
      simp only [lowerOp]
      split
      · simp only [DeviceProgram.gate, DeviceProgram.command, ProbOracleComp.simulate_map,
          ProbOracleComp.simulate_query, renameQuery]
        rfl
      · rfl
    | measure =>
      suffices ∀ (n : ℕ) (p : Fin n → ℕ),
          (measureBits (Ch := iE.Channel) n p) =
            ProbOracleComp.simulate (renameQuery addChannels)
              (measureBits (Ch := WordInterface.empty.Channel) n p) from this _ _
      intro n p
      induction n with
      | zero => rfl
      | succ n ih =>
        simp only [measureBits, DeviceProgram.requestBit, ProbOracleComp.simulate_map,
          ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query, ProbOracleComp.simulate_pure]
        rw [← ih]
        rfl
  · exact i.elim

/-- Placing a closed typed activation in an open frame preserves elementary gates. -/
theorem elementary_deviceAt {ι V V' α : Type} {L E : ι → Type} (f : V ↪ V')
    (prog : ProbOracleComp (QPorts V (fun _ : Empty => Empty) OracleSpec.empty) α)
    (h : OracleComp.QueriesSatisfy IsElementaryReq prog) :
    OracleComp.QueriesSatisfy IsElementaryReq
      (ProbOracleComp.simulate (deviceAt (L := L) (E := E) f) prog) := by
  refine ProbOracleComp.QueriesSatisfy.simulate
    (p := fun r => IsElementaryReq (.inr r)) (p' := fun r => IsElementaryReq (.inr r))
    h ?_
  rintro (⟨k, w, U | _⟩ | ⟨i, e⟩) hq
  · exact OracleComp.QueriesSatisfy.query (q := Sum.inr (Sum.inl _)) hq
  · exact OracleComp.QueriesSatisfy.query (q := Sum.inr (Sum.inl _)) trivial
  · exact i.elim

end FullParallel

/-! ### Placement on equivalent registers -/

/-- Relabeling the private register preserves strict QPT. Moving the wire positions back
along the inverse bijection leaves each lowered activation unchanged. The word machine
therefore uses the same program at every security parameter. -/
theorem QMachine.IsQPTFamily.place {n : ℕ} {O O' : ℕ → Type} {ιE : Type}
    {LE : ℕ → ιE → Type} {E : ιE → Type}
    {M : (κ : ℕ) → Finset (Fin n) →
      QMachine (O κ) (fun _ : Empty => Empty) OracleSpec.empty (LE κ) E}
    {iE : WordInterface E} {cardE : ℕ → ιE → ℕ} {lendE : ∀ κ q, LE κ q ≃ Fin (cardE κ q)}
    (e : ∀ κ, O κ ≃ O' κ)
    (h : QMachine.IsQPTFamily M WordInterface.empty iE (cardI := fun _ _ => 0)
      (fun _ x => x.elim) lendE) :
    QMachine.IsQPTFamily (fun κ C => QMachine.place (M κ C) (e κ)) WordInterface.empty iE
      (cardI := fun _ _ => 0) (fun _ x => x.elim) lendE := by
  obtain ⟨cert⟩ := h
  let own' : ∀ κ, WirePos (O' κ) := fun κ => WirePos.comap (cert.own κ) (e κ).symm.toEmbedding
  have hframe : ∀ κ (L : ℕ) {Λ : Type} (lend : Λ ≃ Fin L),
      (Equiv.sumCongr (e κ) (Equiv.refl Λ)).toEmbedding.trans (WirePos.frame (own' κ) L lend) =
        WirePos.frame (cert.own κ) L lend := by
    intro κ L Λ lend
    ext x
    rcases x with o | l
    · simp [own', WirePos.frame, WirePos.comap]
    · rfl
  have hwh : ∀ p request state,
      qWordHandle (fun κ C => QMachine.place (M κ C) (e κ)) WordInterface.empty iE
          (cardI := fun _ _ => 0) (fun _ x => x.elim) lendE own' cert.codec p request state =
        qWordHandle M WordInterface.empty iE (cardI := fun _ _ => 0) (fun _ x => x.elim) lendE
          cert.own cert.codec p request state := by
    intro p request state
    simp only [qWordHandle, StateT.run, QMachine.place]
    rw [qLowerWith_simulate_wireMap, hframe]
    rfl
  exact ⟨{
    codec := cert.codec
    own := own'
    init := cert.init
    handle := cert.handle.of_eq fun x => (hwh x.1 x.2.1 x.2.2).symm
    normalize := cert.normalize
    lendCard := cert.lendCard
    growth := cert.growth
    growth_poly := cert.growth_poly
    preserve := fun p request s result hresult =>
      cert.preserve p request s result ((congrArg
        (fun prog => result ∈ OracleComp.support prog)
        (hwh p request ((cert.codec p.secParam p.corrupted).enc s))).mp hresult)
    elementary := fun κ C q s => queriesSatisfy_simulate_wireMap _ _ (cert.elementary κ C q s) }⟩

end Cslib.Crypto.Protocols.UC.Quantum
