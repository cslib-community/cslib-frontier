/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.Oracle.Time
public import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Deterministic
import CslibFrontier.Computability.Machines.Turing.MultiTape.InputAt
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.Oracle.Phase
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.NormalForm
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.Oracle.Normalization
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.OrElse
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
-- Accesses internal tidy-to-halting conversion, `ofClosed_spec`, and
-- `runWith_runOracleConfigFrom_ofClosed` lemmas for `ComputesOracleInTimeOn.condFalse`.
import all CslibFrontier.Computability.Probabilistic.Internal.Oracle.Time

/-!
# Keeping a separate input word and branching in explicit oracle time

A machine copies a framed word, runs the interactive phase on its own prepared input, then runs
a deterministic continuation on the copied word and the phase result. The clock charges the size
of the large copied word during preparation and postprocessing. The interactive polynomial
depends only on the prepared input.

This module also provides `Cslib.Probability.ComputesOracleInTimeOn.condFalse`, branching on a
deterministic Boolean guard via `MultiTapePTM.orElse`.
-/

public section

namespace Cslib.Probability

open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapePTM

private theorem tidy_of_inO {α β Operation : Type} [DecidableEq Operation] {ei : α ↪ List Bool}
    {eo : β ↪ List Bool} {f : α → β} {T S : α → ℕ} (h : ComputableInO f ei eo T S) :
    ∃ (k : ℕ) (Q : Type) (_ : Finite Q) (M : MultiTapePTM k Bool Q Operation) (c : ℕ),
      ∀ a, M.ComputesTidily (ei a) (c * (T a + 1)) (pure (eo (f a))) := by
  obtain ⟨c, ⟨_, _, _, tm, htm⟩, _⟩ := Turing.MultiTapeTM.Internal.NormalForm.inO h
  exact ⟨_, _, inferInstance, ofDeterministic tm, c, fun a =>
    ComputesTidily.of_deterministic (htm a)⟩

/-- Run a timed tidy interactive phase on `prepare a`, keep a framed word
`keep a` for its deterministic continuation, and charge each operation at its actual input, as a
tidy phase. `read` bounds the preparation and copying times. `finish` bounds the time of the
postprocessor on every result which the interactive phase can produce. -/
private theorem tidy_map_with_retained {α β γ σ δ Operation : Type}
    [DecidableEq Operation] {input : α ↪ List Bool} {frame : σ ↪ List Bool}
    {small : β ↪ List Bool} {result : γ ↪ List Bool} {output : δ ↪ List Bool}
    {prepare : α → β} {keep : α → σ} {post : σ × γ → δ}
    {prog : β → FunctionOracleComp Operation γ} {time : β → ℕ} {read finish Sp Sk : α → ℕ}
    {T S : σ × γ → ℕ}
    (hp : Turing.MultiTapePTM.Internal.Oracle.ComputesTidilyInTimeOn small result time prog)
    (hprepare : ComputableInO prepare input small read Sp)
    (hkeep : ComputableInO (fun a => delimit (frame (keep a))) input encBits read Sk)
    (hpost : ComputableInO post (encProd frame result) output T S)
    (hfinish : ∀ a (State : Type) (oracle : Operation × List Bool → StateT State PMF (List Bool))
      (s : State), ∀ z ∈ (ProbOracleComp.runWith oracle (prog (prepare a)) s).support,
        T (keep a, z.1) ≤ finish a) :
    ∃ c, Turing.MultiTapePTM.Internal.Oracle.ComputesTidilyInTimeOn input output
      (fun a => c * (read a + time (prepare a) + finish a + 1))
      (fun a => (fun b => post (keep a, b)) <$> prog (prepare a)) := by
  obtain ⟨hops, kn, Qn, hqn, N, hn⟩ := hp
  let := hops
  obtain ⟨kp, Qp, hqp, P, cp, hP⟩ := tidy_of_inO (Operation := Operation) hprepare
  obtain ⟨kf, Qf, hqf, F, cf, hF⟩ := tidy_of_inO (Operation := Operation) hkeep
  obtain ⟨ke, Qe, hqe, E, ce, hE⟩ := tidy_of_inO (Operation := Operation) hpost
  let M := E.tidyComp (appendPTM F (N.tidyComp P true)) true
  refine ⟨25 * cp + 5 * cf + ce + 59, hops, _, _, inferInstance, M, fun a => ?_⟩
  let src := prepare a
  let firstTime := cp * (read a + 1)
  let copyTime := cf * (read a + 1)
  let coreTime := time src
  let total := copyTime + (5 * firstTime + coreTime + 9)
  have hprep : P.ComputesTidily (input a) firstTime (small <$> (pure src :
      FunctionOracleComp Operation β)) := by simpa [src, firstTime] using hP a
  have hcore := ComputesTidily.comp_encoded small true hprep
    (prog₂ := fun v => result <$> prog v) (t₂ := coreTime) (tm₂ := N)
    (fun b State oracle s s' hb => by
      rw [ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff] at hb
      obtain ⟨rfl, _⟩ := Prod.mk.inj hb
      exact hn _)
  have hboth := (hF a).append (tm₂ := N.tidyComp P true)
    (prog₂ := fun _ => result <$> prog src)
    (t₂ := 5 * firstTime + coreTime + 9) (fun _ _ _ _ _ _ => by simpa using hcore)
  let outProg := (fun b => (keep a, b)) <$> prog src
  have hpair : (appendPTM F (N.tidyComp P true)).ComputesTidily (input a) total
      (encProd frame result <$> outProg) := by
    simpa only [outProg, total, copyTime, encBits, Function.Embedding.coe_refl, id_eq,
      pure_bind, Functor.map_map, encProd_apply, Function.comp_def] using hboth
  have hlast := ComputesTidily.comp_encoded (encProd frame result) true hpair (tm₂ := E)
    (prog₂ := fun ab => pure (output (post ab))) (t₂ := ce * (finish a + 1))
    (fun ab State oracle s s' hab => by
      rw [show outProg = (fun b => (keep a, b)) <$> prog src from rfl,
        ProbOracleComp.runWith_map] at hab
      obtain ⟨⟨b, t⟩, hb, heq⟩ := (PMF.mem_support_map_iff _ _ _).mp hab
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      exact (hE _).mono (Nat.mul_le_mul_left _ (Nat.add_le_add_right
        (hfinish a State oracle s (b, t) hb) 1)))
  refine (hlast.mono ?_).congr fun _ _ _ => ?_
  · dsimp only [total, firstTime, copyTime, coreTime, src]
    nlinarith [Nat.zero_le (read a), Nat.zero_le (finish a),
      Nat.zero_le (time (prepare a))]
  · simp only [outProg, bind_pure_comp, Functor.map_map]
    rfl

/-- Run a timed tidy interactive phase on `prepare a`, keep a framed word
`keep a` for its deterministic continuation, and charge each operation at its actual input.
`read` bounds the preparation and copying times. `finish` bounds the time of the
postprocessor on every result which the interactive phase can produce. -/
private theorem time_map_with_retained {α β γ σ δ Operation : Type}
    [DecidableEq Operation] {input : α ↪ List Bool} {frame : σ ↪ List Bool}
    {small : β ↪ List Bool} {result : γ ↪ List Bool} {output : δ ↪ List Bool}
    {prepare : α → β} {keep : α → σ} {post : σ × γ → δ}
    {prog : β → FunctionOracleComp Operation γ} {time : β → ℕ} {read finish Sp Sk : α → ℕ}
    {T S : σ × γ → ℕ}
    (hp : Turing.MultiTapePTM.Internal.Oracle.ComputesTidilyInTimeOn small result time prog)
    (hprepare : ComputableInO prepare input small read Sp)
    (hkeep : ComputableInO (fun a => delimit (frame (keep a))) input encBits read Sk)
    (hpost : ComputableInO post (encProd frame result) output T S)
    (hfinish : ∀ a (State : Type) (oracle : Operation × List Bool → StateT State PMF (List Bool))
      (s : State), ∀ z ∈ (ProbOracleComp.runWith oracle (prog (prepare a)) s).support,
        T (keep a, z.1) ≤ finish a) :
    ∃ c, ComputesOracleInTimeOn input output
      (fun a => c * (read a + time (prepare a) + finish a + 1))
      (fun a => (fun b => post (keep a, b)) <$> prog (prepare a)) := by
  obtain ⟨c, hops, _, _, _, M, hM⟩ := tidy_map_with_retained hp hprepare hkeep hpost hfinish
  let := hops
  exact ⟨c, of_computesTidily M hM⟩

/-- Run a strict polynomial-time interactive phase on `prepare a`, keep a framed word
`keep a` for its deterministic continuation, and charge each operation at its actual input.
`read` bounds the preparation and copying costs. `finish` bounds the time of the
postprocessor on every result which the interactive phase can produce. -/
theorem IsOraclePPTOn.exists_time_map_with_retained {α β γ σ δ Operation : Type}
    [DecidableEq Operation] {input : α ↪ List Bool} {frame : σ ↪ List Bool}
    {small : β ↪ List Bool} {result : γ ↪ List Bool} {output : δ ↪ List Bool}
    {prepare : α → β} {keep : α → σ} {post : σ × γ → δ}
    {prog : β → FunctionOracleComp Operation γ} {read finish Sp Sk : α → ℕ} {T S : σ × γ → ℕ}
    (hp : IsOraclePPTOn small result prog)
    (hprepare : ComputableInO prepare input small read Sp)
    (hkeep : ComputableInO (fun a => delimit (frame (keep a))) input encBits read Sk)
    (hpost : ComputableInO post (encProd frame result) output T S)
    (hfinish : ∀ a (State : Type) (oracle : Operation × List Bool → StateT State PMF (List Bool))
      (s : State), ∀ z ∈ (ProbOracleComp.runWith oracle (prog (prepare a)) s).support,
        T (keep a, z.1) ≤ finish a) :
    ∃ c d, ComputesOracleInTimeOn input output
      (fun a => c * (read a + ((small (prepare a)).length + 1) ^ d + finish a + 1))
      (fun a => (fun b => post (keep a, b)) <$> prog (prepare a)) := by
  obtain ⟨c₀, d, ht⟩ := hp.oraclePhase.exists_tidy_clock
  obtain ⟨c, hm⟩ := time_map_with_retained ht hprepare hkeep hpost hfinish
  refine ⟨c * (c₀ + 1), d, hm.mono fun a => ?_⟩
  rw [Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  nlinarith [Nat.zero_le (c₀ * (read a + finish a + 1)),
    Nat.zero_le (((small (prepare a)).length + 1) ^ d)]

private def boolNotTM : MultiTapeTM 0 Bool Unit :=
  MultiTapeTM.ofTr () fun _ sym _ =>
    { inputTape := 0, workTapes := Fin.elim0, output := some (!(sym.getD false)), state := none }

/-- Deterministic `1`-step, `0`-space realization of `Bool.not`. -/
private theorem computableInTimeAndSpace_boolNot :
    ComputableInTimeAndSpace Bool.not encBool encBool (fun _ => 1) (fun _ => 0) := by
  refine ⟨0, Unit, inferInstance, boolNotTM, fun b => ?_⟩
  have hsym : (boolNotTM.initCfg (encBool b)).inputSymbol = some b := by
    rw [Turing.Cfg.inputSymbol_eq_inputAt]
    cases b <;> rfl
  have h1 : boolNotTM.runFrom (boolNotTM.initCfg (encBool b)) 1 =
      { boolNotTM.initCfg (encBool b) with state := none, output := encBool (!b) } := by
    change boolNotTM.step (boolNotTM.initCfg (encBool b)) = _
    rw [MultiTapeTM.step_of_state
      (show (boolNotTM.initCfg (encBool b)).state = some () from rfl), hsym]
    simp only [boolNotTM, MultiTapeTM.tr_ofTr]
    cases b <;> refine Turing.Cfg.ext rfl rfl (funext fun i => i.elim0) (funext fun i => i.elim0)
      (by simp [Turing.Action.apply, encBool_apply])
  have hhalt : (boolNotTM.runFrom (boolNotTM.initCfg (encBool b)) 1).Halted := by rw [h1]
  exact ⟨⟨1, hhalt, by rw [h1]⟩, MultiTapeTM.runsInTime_iff_halted.mpr hhalt, by simp⟩

/-- Branch on a deterministic Boolean guard `cond a` for an explicit-time halting oracle
computation `yes a`, returning `false` when `cond a = false` without issuing external queries. -/
theorem ComputesOracleInTimeOn.condFalse {Operation α : Type} [DecidableEq Operation]
    {input : α ↪ List Bool} {cond : α → Bool} {tc sc ty : α → ℕ}
    {yes : α → FunctionOracleComp Operation Bool}
    (hcond : ComputableInTimeAndSpace cond input encBool tc sc)
    (hyes : ComputesOracleInTimeOn input encBool ty yes) :
    ComputesOracleInTimeOn input encBool
      (fun a => 4 * tc a + 2 * (input a).length + 4 * ty a + 29)
      (fun a => if cond a then yes a else pure false) := by
  let notCond : α → ProbComp Bool := fun a => pure (!cond a)
  let notYes : α → FunctionOracleComp Operation Bool := fun a => Bool.not <$> yes a
  have hnc : ComputesInTimeOn input encBool (fun a => 2 * tc a + 5) notCond := by
    simpa [notCond] using (hcond.computesInTimeOn.map computableInTimeAndSpace_boolNot
      (tf' := fun _ => 1) fun _ _ _ => le_rfl)
  have hny : ComputesOracleInTimeOn input encBool (fun a => 2 * ty a + 5) notYes :=
    hyes.map computableInTimeAndSpace_boolNot fun _ _ _ _ _ _ _ => le_rfl
  obtain ⟨k₁, S₁, _, m₁, hm₁⟩ := hnc
  obtain ⟨hops, k₂, S₂, _, m₂, hm₂⟩ := hny
  let first : MultiTapePTM k₁ Bool S₁ Operation := ofClosed (Operation := Operation) m₁
  let M := first.orElse m₂
  let tOr : α → ℕ := fun a => (2 * tc a + 5) + ((input a).length + 2 + (2 * ty a + 5))
  have hor : ComputesOracleInTimeOn input encBool tOr
      (fun a => if !cond a then pure true else notYes a) := by
    refine ⟨hops, k₁ + k₂ + 1, _, inferInstance, M, fun a State oracle s => ?_⟩
    obtain ⟨h1_out, h1_halt⟩ := ofClosed_spec m₁ hm₁ a State oracle s
    have hch : ∀ r ∈ (ProbOracleComp.runWith oracle
        (first.runOracleConfigFrom (2 * tc a + 5) (first.initialConfig (input a))) s).support,
        r.1.tapes.output ≠ [true] → r.1.channels = (m₂.initialConfig (input a)).channels := by
      intro r hr _
      change r ∈ (ProbOracleComp.runWith oracle
        (first.runOracleConfigFrom (2 * tc a + 5)
          { tapes := (m₁.initialConfig (input a)).tapes, channels := fun _ => {} }) s).support
        at hr
      rw [runWith_runOracleConfigFrom_ofClosed] at hr
      obtain ⟨_, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hr
      rfl
    have h2_halt : ∀ r ∈ (ProbOracleComp.runWith oracle
        (first.runOracleConfigFrom (2 * tc a + 5) (first.initialConfig (input a))) s).support,
        r.1.tapes.output ≠ [true] →
        ∀ final ∈ (ProbOracleComp.runWith oracle
          (m₂.runOracleConfigFrom (2 * ty a + 5) (m₂.initialConfig (input a))) r.2).support,
          final.1.tapes.state = none :=
      fun r _ _ => (hm₂ a State oracle r.2).2
    refine ⟨?_, orElse_runOracle_halted first m₂ oracle (input a) _ _ s h1_halt hch h2_halt⟩
    rw [eval_runOracle_orElse first m₂ oracle (input a) _ _ s h1_halt hch h2_halt, ← h1_out]
    dsimp only [notCond]
    cases hc : cond a with
    | false =>
      simp only [Bool.not_false, ↓reduceIte, ProbOracleComp.sample_pure, map_pure,
        ProbOracleComp.runWith_pure, PMF.pure_bind, encBool_apply]
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.sample_pure,
        map_pure, ProbOracleComp.runWith_pure, PMF.pure_bind, encBool_apply]
      split_ifs with htf
      · simp at htf
      · exact (hm₂ a State oracle s).1
  have hfin := hor.map computableInTimeAndSpace_boolNot
    (tf' := fun _ => 1) fun _ _ _ _ _ _ _ => le_rfl
  refine (hfin.mono fun a => by dsimp only [tOr]; omega).congr fun a State oracle s => ?_
  cases cond a <;> simp [notYes, Functor.map_map]

end Cslib.Probability
