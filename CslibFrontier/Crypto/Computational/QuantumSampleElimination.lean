/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Basic
public import CslibFrontier.Crypto.Computational.QuantumSample
import CslibFrontier.Crypto.Protocols.UC.Quantum.Worlds
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith

/-!
# Eliminating a read-only classical port

## Main definitions

`eraseRead` simulates the typed reader. Its handler `answerRead` passes device
operations through and returns a fixed value on every read.

## Main results

`readOnlyTest_eq_runWith_eraseRead` identifies the native law with the output of
this closed program, including when later requests depend on earlier answers.

`NonuniformQuantumIndistinguishable.toComputationallyIndistinguishable` recovers
uniform classical indistinguishability by reading once without any device calls.
The final example reads twice and distinguishes the two one-bit samples.
-/

@[expose] public noncomputable section

namespace Cslib.Crypto

open Protocols.UC Protocols.UC.Quantum Turing.MultiTapeTM Cslib.Probability Cslib.Quantum

/-- Inline a fixed classical reply and retain only the device. -/
def answerRead {ι V Y : Type} (y : Y) :
    (q : QOp V ⊕ (Σ _ : ι, Empty ↪ V)) →
      ProbOracleComp (QPorts V (fun _ : Empty => Empty) OracleSpec.empty)
        (QPorts V (fun _ : ι => Empty) (fun _ => Y) q)
  | .inl op => ProbOracleComp.query
      (spec := QPorts V (fun _ : Empty => Empty) OracleSpec.empty) (.inl op)
  | .inr _ => pure y

/-- Remove the read-only input from the typed program. -/
def eraseRead {ι V Y α : Type} (y : Y)
    (prog : ProbOracleComp (QPorts V (fun _ : ι => Empty) (fun _ => Y)) α) :
    ProbOracleComp (QPorts V (fun _ : Empty => Empty) OracleSpec.empty) α :=
  ProbOracleComp.simulate (answerRead y) prog

/-! ## Native execution -/

section Native

variable {ι V Y α : Type}

private theorem zeroExtend_zero {a : ℕ} {Ref : Type} [Fintype Ref] [DecidableEq Ref]
    (s : DeviceState a Ref Unit) : zeroExtend s 0 = s := by
  have hzero (x : Fin a → Bool) : zeroIndex 0 x = x := by
    funext j
    exact Fin.append_left x (fun _ => false) j
  have hidentity : embedMatrix (Prod.map (zeroIndex 0) (id : Ref → Ref)) =
      (1 : Matrix ((Fin a → Bool) × Ref) ((Fin a → Bool) × Ref) ℂ) := by
    ext x y
    have hy : Prod.map (zeroIndex 0) (id : Ref → Ref) y = y := Prod.ext (hzero y.1) rfl
    erw [embedMatrix, hy, Matrix.one_apply]
  apply DeviceState.ext
  · change densityConj _ s.density = s.density
    rw [hidentity, densityConj_one]
  · exact Subsingleton.elim _ _

private theorem closedHandler_empty [Wires V] {Ref : Type} [Fintype Ref] [DecidableEq Ref]
    (op : QOp V) (s : DeviceState (Wires.card V) Ref Unit) :
    closedHandler (V ⊕ Empty) (.inl (op.map Function.Embedding.inl)) s =
      closedHandler V (.inl op) s := by
  rcases op with ⟨k, w, a⟩
  cases a <;> rfl

private theorem run_readOnlyInput [Wires V] {Ref : Type} [Fintype Ref] [DecidableEq Ref]
    (y : Y) (p : ProbOracleComp (QPorts V (fun _ : ι => Empty) (fun _ => Y)) α)
    (s : DeviceState (Wires.card V) Ref Unit) :
    (readOnlyInput y).run p s =
      (ProbOracleComp.runWith (closedHandler V) (eraseRead y p) s).map Prod.fst := by
  have hinit : (readOnlyInput (ι := ι) y).init.eval =
      PMF.pure (α := (readOnlyInput (ι := ι) y).State) y := ProbComp.eval_pure y
  rw [QMachine.run_eq_closedCall, hinit, eraseRead, ProbOracleComp.runWith_simulate]
  have hs : zeroExtend s (Wires.card Empty) = s := zeroExtend_zero s
  erw [PMF.pure_bind, hs]
  have hstep (q : QOp V ⊕ (Σ _ : ι, Empty ↪ V))
      (t : DeviceState (Wires.card V) Ref Unit) :
      (ProbOracleComp.runWith (closedHandler V) (answerRead y q) t).map (fun x => (x.1, y, x.2)) =
        QMachine.closedCall (readOnlyInput y) V Ref q (y, t) := by
    rcases q with op | ⟨i, e⟩
    · rw [QMachine.closedCall_inl, answerRead, ProbOracleComp.runWith_query, closedHandler_empty]
      rfl
    · rw [QMachine.closedCall_inr, answerRead, ProbOracleComp.runWith_pure]
      change (PMF.pure (y, t)).map (fun x => (x.1, y, x.2)) =
        (ProbOracleComp.runWith (closedHandler (V ⊕ Empty))
          (ProbOracleComp.simulate (wireMap (resolve e)) (pure (y, y))) t).map
            (fun x => (x.1.1, x.1.2, x.2))
      simp only [ProbOracleComp.simulate_pure, ProbOracleComp.runWith_pure, PMF.pure_map]
  have h := ProbOracleComp.runWith_map_state
    (fun q => ProbOracleComp.runWith (closedHandler V) (answerRead y q))
    (QMachine.closedCall (readOnlyInput (ι := ι) y) V Ref)
    (fun t => (y, t)) hstep p s
  rw [← h, PMF.map_comp]
  rfl

/-- Reading a fixed sample is the native closed execution of the substituted test. -/
theorem readOnlyTest_eq_runWith_eraseRead (D : QEnvironmentOn (fun _ (_ : ι) => Empty)
    (fun _ => Y)) (k : ℕ) (z : List Bool) (y : Y) :
    readOnlyTest D k z y =
      (ProbOracleComp.runWith (closedHandler (D.Reg k)) (eraseRead y (D k z))
        (D.init k z)).map Prod.fst :=
  run_readOnlyInput y (D k z) (D.init k z)

end Native

/-! ## One classical read -/

namespace ReadBits

private abbrev bits : WordPort (List Bool) (List Bool) where
  query := encBits
  queryDecoder := Decoder.bits
  reply := encBits
  replyDecoder := Decoder.bits

private abbrev ask (u : List Bool) :=
  ProbOracleComp.query
    (spec := QPorts Empty (fun _ : List Bool => Empty) (fun _ => List Bool))
    (.inr ⟨u, Function.Embedding.ofIsEmpty⟩)

private abbrev lend (_ : ℕ) (_ : List Bool) : Empty ≃ Fin 0 := Equiv.equivOfIsEmpty _ _

private theorem ask_ppt {α : Type} {enc : α ↪ List Bool} {q : α → List Bool} {b : α → ℕ}
    (hq : ComputableInPolyTime q enc encBits) (hb : ComputableInPolyTime b enc encUnary) :
    IsOraclePPTOn enc encBits (fun x => qLowerWith (.net bits) (lend 0)
      Function.Embedding.ofIsEmpty (b x) (ask (q x))) := by
  have hr : ComputableInPolyTime
      (fun x => encProd encBits (encList encUnary) (q x, [])) enc encBits := by
    realize_ppt
  exact (IsOraclePPTOn.query_take (Sum.inr () : DeviceOperation ⊕ Unit) hr hb).map
    ComputableInPolyTime.id'

private theorem encoded_view {X : ℕ → Type} (enc : ∀ k, X k → List Bool) :
    HasPolyTimeView (Y := fun _ => List Bool) enc (DepWordInterface.const (.net bits)) enc :=
  ⟨List Bool, encBits, fun _ => [], fun x => x.2.2, PolynomiallyBounded.const 0,
    by realize_ppt, fun _ _ _ => rfl⟩

private abbrev classicalReader (D : Distinguisher) :
    QEnvironmentOn (fun _ (_ : List Bool) => Empty) (fun _ => List Bool) where
  Reg _ := Empty
  init _ _ := basis fun _ => false
  prog k z := do
    let u ← ask z
    ProbOracleComp.sample (D k u)

private theorem classicalReader_qpt {D : Distinguisher} (hD : IsPPT encBool D) :
    (DepQEnvironmentOn.ofFixed (classicalReader D)).IsQPT
      (DepWordInterface.const (.net bits)) lend := by
  refine ⟨fun _ => Function.Embedding.ofIsEmpty, ?_, ?_, fun _ _ => rfl⟩
  · simp only [DepQEnvironmentOn.ofFixed, DepQEnvironmentOn.diagonal, classicalReader,
      qLowerWith_bind, qLowerWith_sample]
    apply IsOraclePPTOn.bind_with (ask_ppt (q := EnvParam.aux) (b := EnvParam.replyBound)
      (enc := encEnvParam) (by realize_ppt) (by realize_ppt))
    exact hD.on.isOraclePPTOn.preprocess
      (prepare := fun x : EnvParam × List Bool => (x.1.secParam, x.2))
      (by realize_ppt)
  · intro k z
    exact OracleComp.QueriesSatisfy.bind
      (OracleComp.QueriesSatisfy.query (q := Sum.inr (Sum.inr _)) trivial)
      fun _ => ProbOracleComp.QueriesSatisfy.sample _

end ReadBits

open ReadBits

/-- Read-only indistinguishability implies classical uniform strict-PPT
indistinguishability of the encoded challenge. The reader requests the full
encoding once, then runs the classical test without any device operations. -/
theorem NonuniformQuantumIndistinguishable.toComputationallyIndistinguishable
    {X : ℕ → Type} {enc : ∀ k, X k → List Bool} {p q : ∀ k, PMF (X k)}
    (h : NonuniformQuantumIndistinguishable enc p q) :
    ComputationallyIndistinguishable (fun k => (p k).map (enc k)) (fun k => (q k).map (enc k)) := by
  intro D hD
  have eq (k : ℕ) (w : List Bool) :
      readOnlyTest (classicalReader D) k [] w = (D k w).eval := by
    rw [readOnlyTest_eq_runWith_eraseRead]
    simp only [classicalReader, eraseRead, ask, ProbOracleComp.simulate_bind,
      ProbOracleComp.simulate_sample, ProbOracleComp.simulate_query, answerRead,
      pure_bind, ProbOracleComp.runWith_sample, PMF.map_comp]
    exact PMF.map_id _
  have hn := h (DepWordInterface.const (.net bits)) lend (fun _ => classicalReader D)
    (classicalReader_qpt hD) (fun _ => []) (PolynomiallyBounded.const 0) enc (encoded_view enc)
  simpa only [distinguishingGame_eq_bind, PMF.monad_bind_eq_bind, PMF.bind_map,
    Function.comp_def, eq] using hn

/-! ## Two adaptive reads

The first request carries the auxiliary word. The second uses the first reply as its
request. Both receive the same sample, including when the two requests differ.
-/

namespace TwoReads

private abbrev reader :
    QEnvironmentOn (fun _ (_ : List Bool) => Empty) (fun _ => List Bool) where
  Reg _ := Empty
  init _ _ := basis fun _ => false
  prog _ z := do
    let u ← ask z
    (fun v => v.headD false) <$> ask u

private theorem reader_qpt :
    (DepQEnvironmentOn.ofFixed reader).IsQPT (DepWordInterface.const (.net bits)) lend := by
  refine ⟨fun _ => Function.Embedding.ofIsEmpty, ?_, ?_, fun _ _ => rfl⟩
  · simp only [DepQEnvironmentOn.ofFixed, DepQEnvironmentOn.diagonal, reader,
      qLowerWith_bind, qLowerWith_map]
    have h₁ := ask_ppt (q := EnvParam.aux) (b := EnvParam.replyBound)
      (enc := encEnvParam) (by realize_ppt) (by realize_ppt)
    have h₂ := ask_ppt (q := fun x : EnvParam × List Bool => x.2) (b := fun x => x.1.replyBound)
      (enc := encProd encEnvParam encBits) (by realize_ppt) (by realize_ppt)
    exact h₁.bind_with (h₂.map (f := fun w => w.headD false) (by realize_ppt))
  · intro k z
    refine OracleComp.QueriesSatisfy.bind ?_ fun w => ?_
    · exact OracleComp.QueriesSatisfy.query (q := Sum.inr (Sum.inr _)) trivial
    · rw [OracleComp.queriesSatisfy_map_iff]
      exact OracleComp.QueriesSatisfy.query (q := Sum.inr (Sum.inr _)) trivial

private theorem read_twice (k : ℕ) (z y : List Bool) :
    readOnlyTest reader k z y = PMF.pure (y.headD false) := by
  rw [readOnlyTest_eq_runWith_eraseRead]
  simp only [reader, eraseRead, ask, ProbOracleComp.simulate_bind,
    ProbOracleComp.simulate_map, ProbOracleComp.simulate_query, answerRead,
    pure_bind, map_pure, ProbOracleComp.runWith_pure, PMF.pure_map]

private theorem not_indistinguishable : ¬ NonuniformQuantumIndistinguishable
    (X := fun _ => List Bool) (fun _ => encBits)
    (fun _ => PMF.pure [false]) (fun _ => PMF.pure [true]) := by
  intro h
  have hn := h (DepWordInterface.const (.net bits)) lend (fun _ => reader) reader_qpt
    (fun _ => [true]) (PolynomiallyBounded.const 1) (fun _ => id) (encoded_view (fun _ => encBits))
  apply not_negligible_const (c := 1) one_ne_zero
  simpa [read_twice, Game.succProbability] using hn

end TwoReads

end Cslib.Crypto
