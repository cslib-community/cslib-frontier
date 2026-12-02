/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.Oracle.Time
public import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.Oracle.Phase
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.NormalForm
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.Oracle.Normalization
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
-- The tidy-to-halting conversion is an internal machine-construction lemma.
import all CslibFrontier.Computability.Probabilistic.Internal.Oracle.Time

/-!
# Keeping a separate input word across an interactive computation

A machine copies a framed word, runs the interactive phase on its own prepared input, then runs
a deterministic continuation on the copied word and the phase result. The clock charges the size
of the large copied word during preparation and postprocessing. The interactive polynomial
depends only on the prepared input.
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
`keep a` for its deterministic continuation, and charge each operation at its actual input.
`read` bounds the preparation and copying costs. `finish` bounds the time of the
postprocessor on every result which the interactive phase can produce. -/
private theorem time_map_with_retained {α β γ σ δ Operation : Type}
    [DecidableEq Operation] {input : α ↪ List Bool} {frame : σ ↪ List Bool}
    {small : β ↪ List Bool} {result : γ ↪ List Bool} {output : δ ↪ List Bool}
    {prepare : α → β} {keep : α → σ} {post : σ × γ → δ}
    {prog : β → WordOracleComp Operation γ} {time : β → ℕ} {read finish : α → ℕ} {T S : σ × γ → ℕ}
    (hp : Turing.MultiTapePTM.Internal.Oracle.ComputesTidilyInTimeOn small result time prog)
    (hprepare : ComputableInO prepare input small read read)
    (hkeep : ComputableInO (fun a => delimit (frame (keep a))) input encBits read read)
    (hpost : ComputableInO post (encProd frame result) output T S)
    (hfinish : ∀ a (State : Type) (oracle : Operation × List Bool → StateT State PMF (List Bool))
      (s : State), ∀ z ∈ (ProbOracleComp.runWith oracle (prog (prepare a)) s).support,
        T (keep a, z.1) ≤ finish a) :
    ∃ c, ComputesOracleInTimeOn input output
      (fun a => c * (read a + time (prepare a) + finish a + 1))
      (fun a => (fun b => post (keep a, b)) <$> prog (prepare a)) := by
  obtain ⟨hops, kn, Qn, hqn, N, hn⟩ := hp
  let := hops
  obtain ⟨kp, Qp, hqp, P, cp, hP⟩ := tidy_of_inO (Operation := Operation) hprepare
  obtain ⟨kf, Qf, hqf, F, cf, hF⟩ := tidy_of_inO (Operation := Operation) hkeep
  obtain ⟨ke, Qe, hqe, E, ce, hE⟩ := tidy_of_inO (Operation := Operation) hpost
  let M := E.tidyComp (appendPTM F (N.tidyComp P true)) true
  refine ⟨25 * cp + 5 * cf + ce + 59,
    of_computesTidily M fun a => ?_⟩
  let src := prepare a
  let firstTime := cp * (read a + 1)
  let copyTime := cf * (read a + 1)
  let coreTime := time src
  let total := copyTime + (5 * firstTime + coreTime + 9)
  have hprep : P.ComputesTidily (input a) firstTime (small <$> (pure src :
      WordOracleComp Operation β)) := by simpa [src, firstTime] using hP a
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

/-- Run a strict polynomial-time interactive phase on `prepare a`, keep a framed word
`keep a` for its deterministic continuation, and charge each operation at its actual input.
`read` bounds the preparation and copying costs. `finish` bounds the time of the
postprocessor on every result which the interactive phase can produce. -/
theorem IsOraclePPTOn.exists_time_map_with_retained {α β γ σ δ Operation : Type}
    [DecidableEq Operation] {input : α ↪ List Bool} {frame : σ ↪ List Bool}
    {small : β ↪ List Bool} {result : γ ↪ List Bool} {output : δ ↪ List Bool}
    {prepare : α → β} {keep : α → σ} {post : σ × γ → δ}
    {prog : β → WordOracleComp Operation γ} {read finish : α → ℕ} {T S : σ × γ → ℕ}
    (hp : IsOraclePPTOn small result prog)
    (hprepare : ComputableInO prepare input small read read)
    (hkeep : ComputableInO (fun a => delimit (frame (keep a))) input encBits read read)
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

end Cslib.Probability
