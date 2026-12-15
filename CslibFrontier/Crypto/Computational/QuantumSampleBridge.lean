/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.QuantumSample
public import CslibFrontier.Crypto.Computational.QuantumWord
import CslibFrontier.Crypto.Computational.QuantumSampleElimination
import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.Relocation
import CslibFrontier.Computability.Probabilistic.Oracle.StatelessSubstitution
import CslibFrontier.Tactic.RealizePPT

/-!
# From ordinary word-input quantum hardness to a read-only challenge

The simulation is pointwise in the challenge. The same closed test and the
same classical advice work in both experiments. All private quantum wires
start in the zero state. Reads can be adaptive and their number is unrestricted
apart from the reader's original efficiency certificate.

## Main results

* `HasPolyTimeView.exists_closed_test` constructs one uniform closed test with
  polynomial classical advice and proves equality of output laws for every sample.
* `NonuniformQPTIndistinguishable.readOnly` transfers word-input indistinguishability
  to the read-only model with no loss in distinguishing advantage.
-/

public noncomputable section

namespace Cslib.Crypto

open Protocols.UC Protocols.UC.Quantum Turing.MultiTapeTM Cslib.Probability Cslib.Quantum

-- The read port returns a complete word. The device supplies at most the bit the
-- lowered reader uses. Identity relocation normalizes malformed device payloads.
private def answerWord {Ch : Type} (w : List Bool) :
    (DeviceOperation ⊕ Ch) × List Bool → FunctionOracleComp (DeviceOperation ⊕ Empty) (List Bool)
  | (.inl op, a) => List.take 1 <$> remapQuery id (.inl op, a)
  | (.inr _, _) => pure w

/-- Replacing classical reads by a pure reply preserves elementary device requests. -/
private theorem queriesSatisfy_eraseRead {ι V Y α : Type} (y : Y)
    (p : ProbOracleComp (QPorts V (fun _ : ι => Empty) (fun _ => Y)) α)
    (h : OracleComp.QueriesSatisfy IsElementaryReq p) :
    OracleComp.QueriesSatisfy IsElementaryReq (eraseRead y p) := by
  unfold eraseRead
  refine ProbOracleComp.QueriesSatisfy.simulate
    (p := fun r => IsElementaryReq (.inr r)) (p' := fun r => IsElementaryReq (.inr r))
    h ?_
  rintro (⟨k, w, U | _⟩ | ⟨i, e⟩) hq
  · exact OracleComp.QueriesSatisfy.query (q := Sum.inr (Sum.inl _)) hq
  · exact OracleComp.QueriesSatisfy.query (q := Sum.inr (Sum.inl _)) trivial
  · exact OracleComp.QueriesSatisfy.pure y

/-- Erasing the typed read port agrees with serving the fixed, encoded reply after lowering.
The original device requests use canonical encodings. Identity relocation preserves
their wire addresses. The single-bit prefix suffices for measurements. -/
private theorem qLowerWith_eraseRead {ι V Y α : Type} (port : WordInterface (fun _ : ι => Y))
    (lend : ∀ _ : ι, Empty ≃ Fin 0) (pos : WirePos V) (y : Y) (w : List Bool)
    (hword : ∀ i, port.reply i y = w)
    (prog : ProbOracleComp (QPorts V (fun _ : ι => Empty) (fun _ => Y)) α) :
    qLowerWith WordInterface.empty (lendCard := fun _ => 0) (fun i => i.elim)
        pos 0 (eraseRead y prog) =
      ProbOracleComp.simulate (answerWord w) (qLowerWith port lend pos w.length prog) := by
  rw [qLowerWith, qLowerWith, eraseRead, ProbOracleComp.simulate_simulate,
    ProbOracleComp.simulate_simulate]
  congr 1
  funext q
  rcases q with op | ⟨i, e⟩
  · simp only [answerRead, ProbOracleComp.simulate_query, qLowerQuery]
    exact (simulate_lowerOp_of_remap (answerWord w) id (List.take 1)
      (fun _ _ => rfl) (fun _ => by simp) pos pos (fun _ => rfl) op).symm
  · simp only [answerRead, ProbOracleComp.simulate_pure, qLowerQuery,
      ProbOracleComp.simulate_map, ProbOracleComp.simulate_query, answerWord, map_pure,
      List.take_length]
    rw [← hword i, port.decodeReply_reply]
    rfl

/-- A uniform strict oracle-PPT word program stays strict oracle PPT when its
classical port returns a word computed in polynomial time from the caller input.
Its environment reply limit is the length of that word. Device replies need only
their first bit because measurements inspect one bit and gates ignore replies. -/
private theorem isOraclePPTOn_answerWord {α β Ch : Type} [DecidableEq Ch]
    {input : α ↪ List Bool} {output : β ↪ List Bool}
    {prog : EnvParam → FunctionOracleComp (DeviceOperation ⊕ Ch) β}
    {k : α → ℕ} {z w : α → List Bool}
    (hprog : IsOraclePPTOn encEnvParam output prog)
    (hk : ComputableInPolyTime k input encUnary)
    (hz : ComputableInPolyTime z input encBits)
    (hw : ComputableInPolyTime w input encBits) :
    IsOraclePPTOn input output
      (fun x => ProbOracleComp.simulate (answerWord (w x)) (prog ⟨k x, (w x).length, z x⟩)) := by
  let prep (x : α) : EnvParam := ⟨k x, (w x).length, z x⟩
  have hprep : ComputableInPolyTime prep input encEnvParam := by
    realize_ppt [prep]
  let _ := hprog.finite_operations
  let call := encStatelessHandlerCall input (encFinite (DeviceOperation ⊕ Ch))
  let Req := (DeviceOperation ⊕ Ch) × List Bool
  refine hprog.isOraclePPTOn_simulate (operationEncoding := encFinite (DeviceOperation ⊕ Ch))
    (handler := fun x => answerWord (w x)) hprep ?_
  refine IsOraclePPTOn.finite_cases (input := call)
    (tagEncoding := encFinite (DeviceOperation ⊕ Ch))
    (tag := fun x : α × Req => x.2.1)
    (branch := fun ch x => answerWord (w x.1) (ch, x.2.2))
    (by unfold call Req encStatelessHandlerCall; realize_ppt) ?_
  rintro (op | ch)
  · have hreq : ComputableInPolyTime
        (fun x : α × Req => remapWord (Ch := Empty) id (.inl op, x.2.2)) call encBits :=
      (computable_remapWord (α := α) (Ch := Empty) (φ := fun _ => id)
        (ComputableInPolyTime.snd input encUnary)).comp
        (g := fun x : α × Req => (x.1, Sum.inl op, x.2.2))
        (by unfold call Req encStatelessHandlerCall; realize_ppt)
    exact IsOraclePPTOn.query_take (Sum.inl op : DeviceOperation ⊕ Empty) hreq
      (ComputableInPolyTime.const 1)
  · exact (hw.comp (ComputableInPolyTime.fst input _)).isOraclePPTOn

/-- A word algorithm computes the classical reply from an advice code and a
challenge. The reader's own auxiliary bits travel beside the advice code.
The resulting closed test is uniform over all choices of both strings.
In particular the choice of advice is external to the test. -/
private theorem exists_reader_program {A Ch : Type} [DecidableEq Ch]
    {code : A ↪ List Bool} {f : ℕ × A × List Bool → List Bool}
    (hf : ComputableInPolyTime f (encProd encUnary (encProd code encBits)) encBits)
    {prog : EnvParam → FunctionOracleComp (DeviceOperation ⊕ Ch) Bool}
    (hp : IsOraclePPTOn encEnvParam encBool prog) :
    ∃ D : ℕ → List Bool → PMF Bool, IsQPT encBool D ∧
      ∀ k a z u, ∃ b : ℕ, ∀ m, b ≤ m →
        let w := f (k, a, u)
        (ProbOracleComp.runWith (deviceOracle m Unit)
          (ProbOracleComp.simulate (answerWord w) (prog ⟨k, w.length, z⟩))
          (basis fun _ => false)).map Prod.fst =
        D k (encProd encBits encBits (encProd code encBits (a, z), u)) := by
  let input := encProd encUnary (encProd (encProd code encBits) encBits)
  have hword : ComputableInPolyTime
      (fun x : ℕ × (A × List Bool) × List Bool => f (x.1, x.2.1.1, x.2.2)) input encBits := by
    unfold input
    realize_ppt
  have hs := isOraclePPTOn_answerWord hp (k := Prod.fst) (z := fun x => x.2.1.2)
    (by unfold input; realize_ppt) (by unfold input; realize_ppt) hword
  obtain ⟨D, hD, heq⟩ := exists_word_test hs
  exact ⟨D, hD, fun k a z u => heq k ((a, z), u)⟩

variable {ι : Type} {X Y : ℕ → Type}
    {enc : ∀ k, X k → List Bool} {port : DepWordInterface (fun k (_ : ι) => Y k)}
    {lend : ∀ _ : ℕ, ι → Empty ≃ Fin 0}
    {D : ∀ k, QEnvironmentOn (fun _ (_ : ι) => Empty) (fun _ => Y k)}
    {view : ∀ k, X k → Y k} {z : ℕ → List Bool}

/-- A read-only quantum test has exactly the law of an ordinary closed
quantum test on the encoded sample with polynomial classical advice.
No assumption on the sample distribution or its efficient samplability
is needed. The advice combines the view's advice and the reader's input. -/
theorem HasPolyTimeView.exists_closed_test (hv : HasPolyTimeView enc port view)
    (hD : (DepQEnvironmentOn.diagonal D).IsQPT (cardS := fun _ _ => 0) port lend)
    (hz : PolynomiallyBounded (fun k => (z k).length)) :
    ∃ (T : ℕ → List Bool → PMF Bool) (advice : ℕ → List Bool),
      IsQPT encBool T ∧ PolynomiallyBounded (fun k => (advice k).length) ∧
      ∀ k x, readOnlyTest (D k) k (z k) (view k x) =
        T k (encProd encBits encBits (advice k, enc k x)) := by
  obtain ⟨A, code, a, f, ha, hf, hview⟩ := hv
  obtain ⟨pos, hp, helem, hzero⟩ := hD
  obtain ⟨T, hT, ht⟩ := exists_reader_program hf hp
  refine ⟨T, fun k => encProd code encBits (a k, z k), hT, ?_, ?_⟩
  · simp only [length_encProd, encBits_apply]
    exact (((PolynomiallyBounded.const 2).mul ha).add (PolynomiallyBounded.const 1)).add hz
  intro k x
  let y := view k x
  let w := f (k, a k, enc k x)
  obtain ⟨b, hb⟩ := ht k (a k) (z k) (enc k x)
  obtain ⟨c, hc⟩ := runClosed_large (pos k) (eraseRead y (D k k (z k)))
    (queriesSatisfy_eraseRead y _ (helem k (z k)))
  have hi : (D k).init k (z k) = basis fun _ => false := hzero k (z k)
  rw [readOnlyTest_eq_runWith_eraseRead, hi, ← hc (max b c) (le_max_right _ _)]
  rw [qLowerWith_eraseRead (port.atParam k) (lend k) (pos k) y w (fun i => hview k i x)]
  exact hb _ (le_max_left _ _)

/-- Ordinary indistinguishability of encoded words suffices for every efficient
read-only test. Inlining the reader has no distinguishing-advantage loss. -/
theorem NonuniformQPTIndistinguishable.readOnly {p q : ∀ k, PMF (X k)}
    (h : NonuniformQPTIndistinguishable
      (fun k => (p k).map (enc k)) (fun k => (q k).map (enc k))) :
    NonuniformQuantumIndistinguishable enc p q := by
  intro ι Y port lend D hD z hz view hv
  obtain ⟨T, a, hT, ha, heq⟩ := hv.exists_closed_test hD hz
  have htest := h T hT a ha
  simpa only [PMF.bind_map, Function.comp_def, heq] using htest

end Cslib.Crypto
