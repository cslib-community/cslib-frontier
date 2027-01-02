/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedHIBE.Sim
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunLog
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Tactic.Linarith

/-!
# Salted Random-Oracle HIBE: Simulation Trace Equivalence and Trace-Length Bounds

Connects the `runLog` hitting event of `hibeSimPreLoop` (averaged over a uniform mask `u`) to the
`traceHandler` query log of `hibeBDHSimPreLoop`, and bounds the length of every logged trace by
`(q + 2) * T`.

## Main results

* `Cslib.Crypto.AIROM.SaltedHIBE.bind_unif_hibeSimPreLoop_runLog_eq_trace`: averaging the `runLog`
  hitting event of `hibeSimPreLoop` over uniform `u` matches the hitting event on
  `hibeBDHSimPreLoop`'s logged trace.
* `Cslib.Crypto.AIROM.SaltedHIBE.length_hibeBDHSimPreLoop_le`: every logged trace of
  `hibeBDHSimPreLoop` has length at most `init.length + (rem + 2) * T`.
-/

namespace Cslib.Crypto.AIROM.SaltedHIBE

open Cslib.Probability Cslib.ProbOracleComp
open scoped Probability

private theorem eval_trace_step {L mLen : ℕ} {G₂ Gₜ Salt Id α : Type}
    (H : SaltedHibeDomain L Salt Id Gₜ → SaltedHibeRange G₂ mLen)
    (p : ProbOracleComp (fun _ : SaltedHibeDomain L Salt Id Gₜ => SaltedHibeRange G₂ mLen) α)
    (init : List (SaltedHibeDomain L Salt Id Gₜ)) :
    ProbComp.eval (((ProbOracleComp.simulateState (hibeTrace L mLen Salt Id G₂ Gₜ) p).run init).run
      fun d => pure (H d)) =
      ProbOracleComp.runWith
        (OracleComp.traceHandler (fun d => PMF.pure (H d)) (fun d _ => [d])) p init := by
  rw [← ProbOracleComp.interpret_pure_eq_eval_run,
    ProbOracleComp.interpret_simulateState_traceHandler]
  simp only [ProbOracleComp.query, OracleComp.interpret_query]

private theorem eval_trace_step_eq_runLog {L mLen : ℕ} {G₂ Gₜ Salt Id α : Type}
    (H : SaltedHibeDomain L Salt Id Gₜ → SaltedHibeRange G₂ mLen)
    (p : ProbOracleComp (fun _ : SaltedHibeDomain L Salt Id Gₜ => SaltedHibeRange G₂ mLen) α)
    (init : List (SaltedHibeDomain L Salt Id Gₜ)) :
    ProbComp.eval (((ProbOracleComp.simulateState (hibeTrace L mLen Salt Id G₂ Gₜ) p).run init).run
      fun d => pure (H d)) =
      (ProbComp.eval (p.runLog fun d => pure (H d))).map
        (fun z => (z.1, (z.2.reverse.flatMap fun e => [e.1]) ++ init)) := by
  rw [eval_trace_step, runLog, eval_runState]
  symm
  refine runWith_map_state _ _
    (fun log : List (SaltedHibeDomain L Salt Id Gₜ × SaltedHibeRange G₂ mLen) =>
      (log.reverse.flatMap fun e => [e.1]) ++ init) (fun q log => ?_) p []
  simp [OracleComp.traceHandler_apply, PMF.monad_map_eq_map]

private theorem runLog_bind_eq {Q R α β : Type} (A : ProbOracleComp (fun _ : Q => R) α)
    (cont : α → ProbOracleComp (fun _ : Q => R) β) (O : Q → ProbComp R) :
    (A >>= cont).runLog O =
      A.runLog O >>= fun r1 => (cont r1.1).runLog O >>= fun r2 => pure (r2.1, r1.2 ++ r2.2) := by
  simp only [runLog, runState_bind, StateT.run_bind]
  refine bind_congr fun ⟨a, log1⟩ => ?_
  rw [runState_log_append, map_eq_bind_pure_comp]
  rfl

private theorem any_flatMap_append_eq {α β : Type} [DecidableEq α]
    (l : List (α × β)) (init : List α) (qStar : α) :
    ((l.reverse.flatMap fun p => [p.1]) ++ init).any (fun d => decide (d = qStar)) =
      (init.any (fun d => decide (d = qStar)) || l.any (fun p => decide (p.1 = qStar))) := by
  simp [List.any_append, List.any_flatMap, Bool.or_comm]

section TraceEquiv

variable {L mLen : ℕ} {F G₁ G₂ Gₜ Salt Id State Req : Type}
  [Field F] [Fintype F]
  [AddCommGroup G₁] [Module F G₁]
  [AddCommGroup G₂] [Module F G₂]
  [DecidableEq Salt] [DecidableEq Id] [DecidableEq Gₜ]

private theorem simPostLoop_runLog_eq_trace (g₁ : G₁) (g₂ : G₂)
    (A₁ : G₁) (A₂ B₂ : G₂) (idStar : HibeId L Id) (a : Salt) (x : Fin (L + 1) × Id → F)
    (H : SaltedHibeDomain L Salt Id Gₜ → SaltedHibeRange G₂ mLen)
    (B : SaltedHibeOnline L Salt G₁ G₂ Gₜ Id State Req mLen)
    (qStar : SaltedHibeDomain L Salt Id Gₜ) :
    ∀ (rem : ℕ) (prev : Option (State × SaltedHibeReply G₁ G₂ mLen))
      (init : List (SaltedHibeDomain L Salt Id Gₜ)),
      ((ProbComp.eval ((hibeSimPostLoop g₁ g₂ A₁ A₂ B₂ idStar a x B rem prev).runLog
        fun d => pure (H d))).map fun z =>
          init.any (fun d => decide (d = qStar)) || z.2.any (fun p => decide (p.1 = qStar))) =
      ((ProbComp.eval ((hibeBDHSimPostLoop g₁ g₂ A₁ A₂ B₂ idStar a x B rem prev init).run
        fun d => pure (H d))).map fun l => l.any fun d => decide (d = qStar))
  | 0, prev, init => by
    simp only [hibeSimPostLoop, hibeBDHSimPostLoop, runLog_bind_eq, run_bind, run_pure,
      ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, eval_trace_step_eq_runLog,
      PMF.bind_map, Function.comp_def]
    refine congrArg (PMF.bind _) (funext fun z => ?_)
    cases z.1 <;> simp [runLog_pure, PMF.pure_map, Bool.or_comm]
  | rem + 1, prev, init => by
    simp only [hibeSimPostLoop, hibeBDHSimPostLoop, runLog_bind_eq, run_bind, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.map_bind, eval_trace_step_eq_runLog, PMF.bind_map, Function.comp_def]
    refine congrArg (PMF.bind _) (funext fun z => ?_)
    cases z.1 with
    | halt _ | challenge _ _ =>
      simp [runLog_pure, run_pure, PMF.pure_map, Bool.or_comm]
    | extract id st' =>
      by_cases hpref : id.isPrefixOf idStar = true
      · simp only [hpref, ↓reduceIte]
        rw [← simPostLoop_runLog_eq_trace g₁ g₂ A₁ A₂ B₂ idStar a x H B qStar rem _
          ((z.2.reverse.flatMap fun p => [p.1]) ++ init)]
        simp only [any_flatMap_append_eq, PMF.map, PMF.pure_bind, Function.comp_def]
        exact congrArg (PMF.bind _) (funext fun z2 =>
          congrArg PMF.pure (by simp [List.any_append, Bool.or_assoc]))
      · simp only [hpref, Bool.false_eq_true, ↓reduceIte, runLog_bind_eq, runLog_sample, run_bind,
          run_sample, ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure,
          ProbComp.eval_uniform, PMF.bind_map, PMF.bind_bind, PMF.pure_bind, PMF.map_bind,
          PMF.pure_map, List.nil_append, Function.comp_def]
        refine congrArg (PMF.bind _) (funext fun ts => ?_)
        rw [← simPostLoop_runLog_eq_trace g₁ g₂ A₁ A₂ B₂ idStar a x H B qStar rem _
          ((z.2.reverse.flatMap fun p => [p.1]) ++ init)]
        simp only [any_flatMap_append_eq, PMF.map, Function.comp_def]
        exact congrArg (PMF.bind _) (funext fun z2 =>
          congrArg PMF.pure (by simp [List.any_append, Bool.or_assoc]))

private theorem challenge_runLog_eq_trace (g₁ : G₁) (g₂ : G₂)
    (A₁ : G₁) (A₂ B₂ : G₂) (C₁ : G₁) (C₂ : G₂) (sel : Req → BitString mLen)
    (idStar : HibeId L Id) (a : Salt) (x : Fin (L + 1) × Id → F)
    (H : SaltedHibeDomain L Salt Id Gₜ → SaltedHibeRange G₂ mLen)
    (B : SaltedHibeOnline L Salt G₁ G₂ Gₜ Id State Req mLen)
    (qStar : SaltedHibeDomain L Salt Id Gₜ) (k : ℕ) (req : Req) (st' : State)
    (z2 : List (SaltedHibeDomain L Salt Id Gₜ × SaltedHibeRange G₂ mLen))
    (init : List (SaltedHibeDomain L Salt Id Gₜ)) :
    ((PMF.uniformOfFintype (BitString mLen)).bind fun u =>
      (ProbComp.eval ((hibeSimPostLoop g₁ g₂ A₁ A₂ B₂ idStar a x B k
        (some (st', .challengeCT (hibeSimChallengeCT idStar x C₁ C₂ (sel req + u))))).runLog
        fun d => pure (H d))).bind fun z3 =>
          PMF.pure (init.any (fun d => decide (d = qStar)) ||
            (z2 ++ z3.2).any (fun p => decide (p.1 = qStar)))) =
    ((PMF.uniformOfFintype (BitString mLen)).bind fun v =>
      (ProbComp.eval ((hibeBDHSimPostLoop g₁ g₂ A₁ A₂ B₂ idStar a x B k
        (some (st', .challengeCT (hibeSimChallengeCT idStar x C₁ C₂ v)))
        ((z2.reverse.flatMap fun p => [p.1]) ++ init)).run fun d => pure (H d))).map
        fun l => l.any fun d => decide (d = qStar)) := by
  let f (v : BitString mLen) :=
    (ProbComp.eval ((hibeSimPostLoop g₁ g₂ A₁ A₂ B₂ idStar a x B k
      (some (st', .challengeCT (hibeSimChallengeCT idStar x C₁ C₂ v)))).runLog
      fun d => pure (H d))).bind fun z3 =>
        PMF.pure (init.any (fun d => decide (d = qStar)) ||
          (z2 ++ z3.2).any (fun p => decide (p.1 = qStar)))
  refine (Probability.PMF.uniformOfFintype_bind_equiv (Equiv.addLeft (sel req)) f).trans
    (congrArg (PMF.bind _) (funext fun v => ?_))
  refine (?_ : f v = _).trans (simPostLoop_runLog_eq_trace g₁ g₂ A₁ A₂ B₂ idStar a x H B qStar k
    (some (st', .challengeCT (hibeSimChallengeCT idStar x C₁ C₂ v)))
    ((z2.reverse.flatMap fun p => [p.1]) ++ init))
  simp only [f, PMF.map, any_flatMap_append_eq, Function.comp_def]
  exact congrArg (PMF.bind _) (funext fun z3 =>
    congrArg PMF.pure (by simp [List.any_append, Bool.or_assoc]))

/-- Averaging the `runLog` hitting event of `hibeSimPreLoop (some sel) u` over uniform `u` equals
the hitting event on `hibeBDHSimPreLoop`'s trace log. -/
public theorem bind_unif_hibeSimPreLoop_runLog_eq_trace (g₁ : G₁) (g₂ : G₂)
    (A₁ : G₁) (A₂ B₂ : G₂) (C₁ : G₁) (C₂ : G₂) (sel : Req → BitString mLen)
    (idStar : HibeId L Id) (a : Salt) (x : Fin (L + 1) × Id → F)
    (H : SaltedHibeDomain L Salt Id Gₜ → SaltedHibeRange G₂ mLen)
    (B : SaltedHibeOnline L Salt G₁ G₂ Gₜ Id State Req mLen)
    (qStar : SaltedHibeDomain L Salt Id Gₜ) :
    ∀ (rem : ℕ) (prev : Option (State × SaltedHibeReply G₁ G₂ mLen))
      (init : List (SaltedHibeDomain L Salt Id Gₜ)),
      ((PMF.uniformOfFintype (BitString mLen)).bind fun u =>
        (ProbComp.eval ((hibeSimPreLoop g₁ g₂ A₁ A₂ B₂ C₁ C₂ (some sel) u idStar a x B rem
          prev).runLog fun d => pure (H d))).map fun z =>
            init.any (fun d => decide (d = qStar)) || z.2.any (fun p => decide (p.1 = qStar))) =
      ((ProbComp.eval ((hibeBDHSimPreLoop g₁ g₂ A₁ A₂ B₂ C₁ C₂ idStar a x B rem prev init).run
        fun d => pure (H d))).map fun l => l.any fun d => decide (d = qStar))
  | 0, prev, init => by
    simp only [hibeSimPreLoop, hibeBDHSimPreLoop, runLog_bind_eq, run_bind, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.map_bind, eval_trace_step_eq_runLog, PMF.bind_map, Function.comp_def]
    rw [PMF.bind_comm]
    refine congrArg (PMF.bind _) (funext fun z => ?_)
    cases z.1 with
    | halt _ | extract _ _ =>
      simp [runLog_pure, run_pure, PMF.pure_map, PMF.bind_const, Bool.or_comm]
    | challenge req st' =>
      simpa only [runLog_bind_eq, runLog_pure, run_bind, run_sample, ProbComp.eval_bind,
        ProbComp.eval_pure, ProbComp.eval_uniform, PMF.bind_bind, PMF.pure_bind, PMF.map_bind,
        PMF.pure_map, List.nil_append] using
        challenge_runLog_eq_trace g₁ g₂ A₁ A₂ B₂ C₁ C₂ sel idStar a x H B qStar 0 req st' z.2 init
  | rem + 1, prev, init => by
    simp only [hibeSimPreLoop, hibeBDHSimPreLoop, runLog_bind_eq, run_bind, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.map_bind, eval_trace_step_eq_runLog, PMF.bind_map, Function.comp_def]
    rw [PMF.bind_comm]
    refine congrArg (PMF.bind _) (funext fun z => ?_)
    cases z.1 with
    | halt _ => simp [runLog_pure, run_pure, PMF.pure_map, PMF.bind_const, Bool.or_comm]
    | extract id st' =>
      by_cases hpref : id.isPrefixOf idStar = true
      · simp only [hpref, ↓reduceIte]
        rw [← bind_unif_hibeSimPreLoop_runLog_eq_trace g₁ g₂ A₁ A₂ B₂ C₁ C₂ sel idStar a x H B
          qStar rem _ ((z.2.reverse.flatMap fun p => [p.1]) ++ init)]
        simp only [any_flatMap_append_eq]
        refine congrArg (PMF.bind _) (funext fun u => ?_)
        simp only [PMF.map, PMF.pure_bind, Function.comp_def]
        exact congrArg (PMF.bind _) (funext fun z2 =>
          congrArg PMF.pure (by simp [List.any_append, Bool.or_assoc]))
      · simp only [hpref, Bool.false_eq_true, ↓reduceIte, runLog_bind_eq, runLog_sample, run_bind,
          run_sample, ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure,
          ProbComp.eval_uniform, PMF.bind_map, PMF.bind_bind, PMF.pure_bind, PMF.map_bind,
          PMF.pure_map, List.nil_append, Function.comp_def]
        rw [PMF.bind_comm]
        refine congrArg (PMF.bind _) (funext fun ts => ?_)
        rw [← bind_unif_hibeSimPreLoop_runLog_eq_trace g₁ g₂ A₁ A₂ B₂ C₁ C₂ sel idStar a x H B
          qStar rem _ ((z.2.reverse.flatMap fun p => [p.1]) ++ init)]
        simp only [any_flatMap_append_eq]
        refine congrArg (PMF.bind _) (funext fun u => ?_)
        simp only [PMF.map, Function.comp_def]
        exact congrArg (PMF.bind _) (funext fun z2 =>
          congrArg PMF.pure (by simp [List.any_append, Bool.or_assoc]))
    | challenge req st' =>
      simpa only [runLog_bind_eq, runLog_pure, run_bind, run_sample, ProbComp.eval_bind,
        ProbComp.eval_pure, ProbComp.eval_uniform, PMF.bind_bind, PMF.pure_bind, PMF.map_bind,
        PMF.pure_map, List.nil_append] using
        challenge_runLog_eq_trace g₁ g₂ A₁ A₂ B₂ C₁ C₂ sel idStar a x H B qStar (rem + 1)
          req st' z.2 init

end TraceEquiv

section TraceLength

variable {L mLen : ℕ} {F G₁ G₂ Gₜ Salt Id State Req : Type}
  [Field F] [Fintype F]
  [AddCommGroup G₁] [Module F G₁]
  [AddCommGroup G₂] [Module F G₂]
  [DecidableEq Id]

private theorem length_hibeBDHSimPostLoop_le {T : ℕ} (g₁ : G₁) (g₂ : G₂)
    (A₁ : G₁) (A₂ B₂ : G₂) (idStar : HibeId L Id) (a : Salt) (x : Fin (L + 1) × Id → F)
    (H : SaltedHibeDomain L Salt Id Gₜ → SaltedHibeRange G₂ mLen)
    {B : SaltedHibeOnline L Salt G₁ G₂ Gₜ Id State Req mLen}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ (rem : ℕ) (prev : Option (State × SaltedHibeReply G₁ G₂ mLen))
      (init l : List (SaltedHibeDomain L Salt Id Gₜ)),
      l ∈ (ProbComp.eval ((hibeBDHSimPostLoop g₁ g₂ A₁ A₂ B₂ idStar a x B rem prev init).run
        fun d => pure (H d))).support →
      l.length ≤ init.length + (rem + 1) * T
  | 0, prev, init, l, hl => by
    simp only [hibeBDHSimPostLoop, run_bind, run_pure, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.mem_support_bind_iff, PMF.support_pure, Set.mem_singleton_iff] at hl
    obtain ⟨⟨_, l'⟩, h1, rfl⟩ := hl
    rw [eval_trace_step] at h1
    simpa using length_le_of_mem_support_runWith_traceHandler (hB _) _ _ (fun _ _ => le_rfl) h1
  | rem + 1, prev, init, l, hl => by
    simp only [hibeBDHSimPostLoop, run_bind, ProbComp.eval_bind, PMF.mem_support_bind_iff] at hl
    obtain ⟨⟨resp, l1⟩, h1, h2⟩ := hl
    rw [eval_trace_step] at h1
    have hl1 := length_le_of_mem_support_runWith_traceHandler (hB _) _ _ (fun _ _ => le_rfl) h1
    cases resp with
    | halt _ | challenge _ _ =>
      simp only [run_pure, ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at h2
      subst h2
      nlinarith
    | extract id st' =>
      by_cases hpref : id.isPrefixOf idStar = true
      · simp only [hpref, ↓reduceIte] at h2
        have hl2 := length_hibeBDHSimPostLoop_le g₁ g₂ A₁ A₂ B₂ idStar a x H hB rem _ l1 l h2
        nlinarith
      · simp only [hpref, Bool.false_eq_true, ↓reduceIte, run_bind, run_sample, ProbComp.eval_bind,
          ProbComp.eval_uniform, PMF.mem_support_bind_iff] at h2
        obtain ⟨_, _, h3⟩ := h2
        have hl2 := length_hibeBDHSimPostLoop_le g₁ g₂ A₁ A₂ B₂ idStar a x H hB rem _ l1 l h3
        nlinarith

/-- Every trace produced by `hibeBDHSimPreLoop` has length at most `init.length + (rem + 2) * T`.
-/
public theorem length_hibeBDHSimPreLoop_le {T : ℕ} (g₁ : G₁) (g₂ : G₂)
    (A₁ : G₁) (A₂ B₂ : G₂) (C₁ : G₁) (C₂ : G₂) (idStar : HibeId L Id) (a : Salt)
    (x : Fin (L + 1) × Id → F) (H : SaltedHibeDomain L Salt Id Gₜ → SaltedHibeRange G₂ mLen)
    {B : SaltedHibeOnline L Salt G₁ G₂ Gₜ Id State Req mLen}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ (rem : ℕ) (prev : Option (State × SaltedHibeReply G₁ G₂ mLen))
      (init l : List (SaltedHibeDomain L Salt Id Gₜ)),
      l ∈ (ProbComp.eval ((hibeBDHSimPreLoop g₁ g₂ A₁ A₂ B₂ C₁ C₂ idStar a x B rem prev init).run
        fun d => pure (H d))).support →
      l.length ≤ init.length + (rem + 2) * T
  | 0, prev, init, l, hl => by
    simp only [hibeBDHSimPreLoop, run_bind, ProbComp.eval_bind, PMF.mem_support_bind_iff] at hl
    obtain ⟨⟨resp, l1⟩, h1, h2⟩ := hl
    rw [eval_trace_step] at h1
    have hl1 := length_le_of_mem_support_runWith_traceHandler (hB _) _ _ (fun _ _ => le_rfl) h1
    cases resp with
    | halt _ | extract _ _ =>
      simp only [run_pure, ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at h2
      subst h2
      nlinarith
    | challenge _ st' =>
      simp only [run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform,
        PMF.mem_support_bind_iff] at h2
      obtain ⟨_, _, h3⟩ := h2
      have hl2 := length_hibeBDHSimPostLoop_le g₁ g₂ A₁ A₂ B₂ idStar a x H hB 0 _ l1 l h3
      nlinarith
  | rem + 1, prev, init, l, hl => by
    simp only [hibeBDHSimPreLoop, run_bind, ProbComp.eval_bind, PMF.mem_support_bind_iff] at hl
    obtain ⟨⟨resp, l1⟩, h1, h2⟩ := hl
    rw [eval_trace_step] at h1
    have hl1 := length_le_of_mem_support_runWith_traceHandler (hB _) _ _ (fun _ _ => le_rfl) h1
    cases resp with
    | halt _ =>
      simp only [run_pure, ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at h2
      subst h2
      nlinarith
    | extract id st' =>
      by_cases hpref : id.isPrefixOf idStar = true
      · simp only [hpref, ↓reduceIte] at h2
        have hl2 := length_hibeBDHSimPreLoop_le g₁ g₂ A₁ A₂ B₂ C₁ C₂ idStar a x H hB rem _ l1 l h2
        nlinarith
      · simp only [hpref, Bool.false_eq_true, ↓reduceIte, run_bind, run_sample, ProbComp.eval_bind,
          ProbComp.eval_uniform, PMF.mem_support_bind_iff] at h2
        obtain ⟨_, _, h3⟩ := h2
        have hl2 := length_hibeBDHSimPreLoop_le g₁ g₂ A₁ A₂ B₂ C₁ C₂ idStar a x H hB rem _ l1 l h3
        nlinarith
    | challenge _ st' =>
      simp only [run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform,
        PMF.mem_support_bind_iff] at h2
      obtain ⟨_, _, h3⟩ := h2
      have hl2 := length_hibeBDHSimPostLoop_le g₁ g₂ A₁ A₂ B₂ idStar a x H hB (rem + 1) _ l1 l h3
      nlinarith

end TraceLength

end Cslib.Crypto.AIROM.SaltedHIBE
