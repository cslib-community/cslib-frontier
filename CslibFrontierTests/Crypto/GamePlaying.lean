/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Game.GamePlaying
import CslibFrontier.Crypto.Protocols.UC.GlobalRO
import CslibFrontier.Tactic.GameHop

/-!
# Tests for `Adv[G₀, G₁]` notation, `GamePlaying` bridges, and `UC.GlobalRO`

Exercises:
1. `Adv[G₀, G₁]` elaboration for `ProbComp Bool`, `PMF Bool`, and mixed pairs, delaborator
   round-trip printing, `scoped grind` / `simp` equations, and `game_trans` compatibility.
2. `ProbOracleComp` stateful/dual-oracle helpers (`runState'`, `runStateDual`, `swapOracles`,
   `simulateState`, `run_simulateState`).
3. All four unified game-playing bridges in `CslibFrontier.Crypto.Game.GamePlaying` (`UntilBad`,
   PRP/PRF switching, lazy-RO resampling and adaptive programming, and hybrid telescoping).
4. `CslibFrontier.Crypto.Protocols.UC.GlobalRO` domain-separated `gRO` freshness/immutability,
   observable `G_oRO` (`obsResource`) authentication/consistency/budgets, and passive-observation
   erasure against `ProgrammableRO.resource`.
-/

namespace CslibFrontierTests.Crypto.GamePlaying

open Cslib Cslib.Crypto Cslib.Crypto.Game Cslib.Probability
open scoped NNReal Cslib.ProbOracleComp

/-! ### 1. `Adv[G₀, G₁]` elaboration, delaboration, algebra, and `game_trans` -/

-- Elaboration for `ProbComp Bool × ProbComp Bool`, `PMF Bool × PMF Bool`, and mixed pairs.
example (e₀ e₁ : ProbComp Bool) (g₀ g₁ : Game) :
    Adv[e₀, e₁] = Adv[e₁, e₀] ∧
    Adv[g₀, g₁] = Adv[g₁, g₀] ∧
    Adv[e₀, g₀] = Adv[g₀, e₀] :=
  ⟨ProbComp.advantage_comm e₀ e₁, Game.advantage_comm g₀ g₁, Game.advantage_comm _ _⟩

-- `do`-blocks with `$ᵗ α`, `pure false`, and `Pr[...]` bridge without `ENNReal`.
example (e : ProbComp Bool) :
    (Adv[e, pure false] : ℝ) = Pr[e] ∧
    Adv[do let b ← $ᵗ Bool; pure b, do let b ← $ᵗ Bool; pure (!b)] = 0 := by
  refine ⟨ProbComp.coe_advantage_pure_false e, ?_⟩
  apply ProbComp.advantage_eq_zero_of_eval_eq
  ext b
  cases b <;> simp [ProbComp.eval_uniform]

-- Post-processing monotonicity for `ProbComp Bool` and `Game`.
example (e₀ e₁ : ProbComp Bool) (k : Bool → ProbComp Bool) (f : Bool → Bool) :
    Adv[e₀ >>= k, e₁ >>= k] ≤ Adv[e₀, e₁] ∧ Adv[f <$> e₀, f <$> e₁] ≤ Adv[e₀, e₁] :=
  ⟨ProbComp.advantage_bind_le_left e₀ e₁ k, ProbComp.advantage_map_le e₀ e₁ f⟩

-- Direct compatibility with `game_trans` in both `ℝ≥0` and `ℝ`.
example (e₀ e₁ e₂ : ProbComp Bool) {ε₁ ε₂ : ℝ≥0}
    (h₁ : Adv[e₀, e₁] ≤ ε₁) (h₂ : Adv[e₁, e₂] ≤ ε₂) :
    Adv[e₀, e₂] ≤ ε₁ + ε₂ := by
  game_trans (ProbComp.eval e₁) using [h₁, h₂]

example (e₀ e₁ e₂ : ProbComp Bool) {ε₁ ε₂ : ℝ}
    (h₁ : (Adv[e₀, e₁] : ℝ) ≤ ε₁) (h₂ : (Adv[e₁, e₂] : ℝ) ≤ ε₂) :
    (Adv[e₀, e₂] : ℝ) ≤ ε₁ + ε₂ := by
  game_trans (ProbComp.eval e₁) using [h₁, h₂]

-- Delaborator prints `Adv[e₀, e₁]` and `Adv[g₀, g₁]` cleanly.
/-- info: fun e₀ e₁ => Adv[e₀, e₁] : ProbComp Bool → ProbComp Bool → ℝ≥0 -/
#guard_msgs in
#check fun (e₀ e₁ : ProbComp Bool) => Adv[e₀, e₁]

/-- info: fun g₀ g₁ => Adv[g₀, g₁] : Game → Game → ℝ≥0 -/
#guard_msgs in
#check fun (g₀ g₁ : Game) => Adv[g₀, g₁]

/-! ### 2. `ProbOracleComp` stateful / dual-oracle helpers -/

-- `runState'` simplifies over `pure`, `sample`, `query`, and `lift` via `simp` / `grind`.
example {Query σ : Type} {spec : Query → Type}
    (O : (q : Query) → StateT σ ProbComp (spec q)) (p : ProbComp Bool) (s : σ) :
    (ProbOracleComp.sample p : ProbOracleComp spec Bool).runState' O s = p := by
  grind

-- Handler swapping on dual oracles (`runStateDual` + `swapOracles`) induces zero advantage.
example {Q₁ Q₂ σ : Type} {spec₁ : Q₁ → Type} {spec₂ : Q₂ → Type}
    (A : ProbOracleComp (spec₁ ⊕ₒ spec₂) Bool)
    (O₁ : (q : Q₁) → StateT σ ProbComp (spec₁ q))
    (O₂ : (q : Q₂) → StateT σ ProbComp (spec₂ q)) (s : σ) :
    Adv[Prod.fst <$> (A.swapOracles.runStateDual O₂ O₁).run s,
        Prod.fst <$> (A.runStateDual O₁ O₂).run s] = 0 := by
  rw [ProbOracleComp.runStateDual_swapOracles]
  exact ProbComp.advantage_self _

-- `simulateState` flattens against an outer stateless oracle (`run_simulateState`).
example {Query Query' σ α : Type} {spec : Query → Type} {spec' : Query' → Type}
    (O : (q : Query) → StateT σ (ProbOracleComp spec') (spec q))
    (A : ProbOracleComp spec α) (ext : (q : Query') → ProbComp (spec' q)) (s : σ) :
    ((ProbOracleComp.simulateState O A).run s).run ext =
      (A.runState fun q st => ((O q).run st).run ext).run s := by
  grind

/-! ### 3. Unified Game-Playing Bridge (`UntilBad`, PRP/PRF, Lazy-RO, Hybrid) -/

-- 3a. Fundamental Lemma of Game-Playing (`advantage_runState'_le_bad`).
example {Query State : Type} {spec : Query → Type}
    {O₁ O₂ : (q : Query) → StateT State ProbComp (spec q)} {bad : State → Bool}
    (h : ProbOracleComp.IdenticalUntilBad
      (fun q st => ProbComp.eval (O₁ q st))
      (fun q st => ProbComp.eval (O₂ q st)) (fun st => bad st = true))
    (A : ProbOracleComp spec Bool) (s : State) :
    (Adv[A.runState' O₁ s, A.runState' O₂ s] : ℝ) ≤
      Pr[do let x ← (A.runState O₁).run s; pure (bad x.2)] :=
  advantage_runState'_le_bad h A s

-- Concrete stateless oracle until-bad hop with non-vacuous `< 1` bound (`Q = 1`, `|Fin 4| = 4`).
example (prog : ProbOracleComp (fun _ : Fin 4 => Bool) Bool) (hq : prog.IsQueryBounded 1) :
    Adv[do let τ ← $ᵗ Fin 4; prog.run fun req => pure (decide (req = τ)),
        do let _ ← $ᵗ Fin 4; prog.run fun _ => pure false] ≤ (1 : ℝ≥0) / 4 := by
  have h := advantage_run_bind_le_of_stateless_prob ($ᵗ Fin 4)
    (fun τ req => decide (req = τ)) (fun _ => false)
    (fun τ req => decide (req = τ)) (fun _ a => pure a) (ε := (4 : ℝ≥0)⁻¹)
    hq
    (fun τ req hne => by simpa using hne)
    (fun req => by
      have heq : (do let τ ← $ᵗ Fin 4; pure (decide (req = τ))) =
          (· == req) <$> ($ᵗ Fin 4) := by
        rw [bind_pure_comp]
        congr 1
        funext τ
        exact Bool.eq_iff_iff.mpr (by rw [decide_eq_true_iff, beq_iff_eq]; exact eq_comm)
      rw [heq, ProbComp.probability_map_beq (a := req), ProbComp.eval_uniform,
        PMF.uniformOfFintype_apply, Fintype.card_fin]
      simp)
  simpa only [bind_pure, Nat.cast_one, one_mul, one_div] using h

-- 3b. PRP/PRF switching and bidirectional strong-PRP switching via `Adv[...]` and `game_trans`.
example {Key D : Type} [Fintype Key] [Nonempty Key] [Fintype D] [DecidableEq D] [Nonempty D]
    (E : Key → Equiv.Perm D) {A : PRF.Adversary D D} {Q : ℕ} (hQ : A.IsQueryBounded Q)
    {ε : ℝ≥0} (hprp : Adv[PRP.realExperiment E A, PRP.idealExperiment A] ≤ ε) :
    Adv[PRF.realExperiment (fun k => ⇑(E k)) A, PRF.idealExperiment A] ≤
      ε + (Q.choose 2 : ℝ≥0) / Fintype.card D := by
  have hsw := advantage_prp_prf_switching hQ
  game_trans (ProbComp.eval (PRP.idealExperiment A)) using [hprp, hsw]

example {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
    {A : PRP.StrongAdversary D} {Q : ℕ} (hQ : A.IsQueryBounded Q) :
    Adv[PRP.strongIdealExperiment A,
        (ProbOracleComp.runWith RandomPermutation.forgetfulAnswer A []).map Prod.fst] ≤
      (Q.choose 2 : ℝ≥0) / Fintype.card D :=
  advantage_strongPRP_forgetful_switching hQ

-- 3c. Lazy-RO resampling, single-entry programming, and adaptive min-entropy programming.
example {Query Value α β : Type} [DecidableEq Query]
    (distribution : Query → PMF Value) (μ : PMF β)
    (base₁ : β → RandomOracle.Cache (fun _ : Query => Value))
    (base₂ : RandomOracle.Cache (fun _ : Query => Value))
    (S : β → Set Query) (ε : ℝ≥0)
    (hagree : ∀ a ∈ μ.support, ∀ q, q ∉ S a → base₁ a q = base₂ q)
    (hhit : ∀ q, Pr[μ, {a | q ∈ S a}] ≤ ε)
    {qMax : ℕ} (program : ProbOracleComp (fun _ : Query => Value) α)
    (hq : program.IsQueryBounded qMax) (next : α → Game) :
    Adv[μ.bind fun a =>
          ((ProbOracleComp.runWith (RandomOracle.answer distribution) program
            (base₁ a)).map Prod.fst).bind next,
        ((ProbOracleComp.runWith (RandomOracle.answer distribution) program
          base₂).map Prod.fst).bind next] ≤
      (qMax : ℝ≥0) * ε :=
  advantage_ro_resample_of_hit_le distribution μ base₁ base₂ S ε hagree hhit program hq next

example {Query Value α : Type} [DecidableEq Query]
    (distribution : Query → PMF Value) (target : Query) (value : Value)
    (program : OracleComp (fun _ : Query => Value) α)
    (cache : List (Query × Value)) (next : α → Game) :
    (Adv[(((OracleComp.interpret (memoize distribution) program).run
            ((target, value) :: cache)).map Prod.fst).bind next,
          (((OracleComp.interpret (memoize distribution) program).run cache).map
            Prod.fst).bind next] : ℝ) ≤
      Pr[(OracleComp.interpret (OracleComp.withTranscript (memoize distribution))
          program).run (cache, []),
        {(_, _, trace) | ∃ entry ∈ trace, entry.1 = target}] :=
  advantage_memoize_cons_le distribution target value program cache next

example {Req Query Digest Log α : Type} {Reply : Req → Type} {Coins : Req → Type}
    [BEq Query] [LawfulBEq Query]
    (dist : PMF Digest) (active : Req → Bool)
    (inactive : (req : Req) → active req = false → Log → PMF (Reply req × Log))
    (samplePre : (req : Req) → PMF (Coins req))
    (point : (req : Req) → Coins req → Query)
    (finish : (req : Req) → Coins req → Digest → Log → Reply req × Log)
    {δ : ℝ≥0}
    (hminEnt : ∀ req, active req = true → ∀ q, Pr[(samplePre req).map (point req), {q}] ≤ δ)
    {program : ProbOracleComp (Reply ⊕ₒ fun _ : Query => Digest) α} {q_S q_H : ℕ}
    (hqS : OracleComp.IsCostBounded
      (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 1) (fun _ => 0))) program q_S)
    (hqH : OracleComp.IsCostBounded
      (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) (fun _ => 1))) program q_H)
    (cache : List (Query × Digest)) (log : Log)
    (next : α × (List (Query × Digest) × Log) → Game) :
    Adv[(ProbOracleComp.runWith
          (RandomOracle.lazyProgramHandler dist active inactive samplePre point finish)
            program (cache, log)).bind next,
        (ProbOracleComp.runWith
          (RandomOracle.overwriteProgramHandler dist active inactive samplePre point finish)
            program (cache, log)).bind next] ≤
      (q_S * cache.length + q_S * q_H + q_S.choose 2 : ℕ) * δ :=
  advantage_ro_programming_le dist active inactive samplePre point finish hminEnt hqS hqH
    cache log next

-- 3d. Hybrid telescoping and random-hop averaging on `ProbComp Bool`.
example (games : ℕ → ProbComp Bool) (hops : ℕ) (ε : ℝ≥0)
    (hstep : ∀ i < hops, Adv[games i, games (i + 1)] ≤ ε) :
    Adv[games 0, games hops] ≤ hops * ε :=
  advantage_hybrid_le_prob games hops ε hstep

example (games : ℕ → ProbComp Bool) (hops capacity : ℕ) [NeZero capacity] (hle : hops ≤ capacity) :
    Adv[games 0, games hops] = capacity *
      Adv[do let i ← $ᵗ Fin capacity; if i.val < hops then games i.val else pure false,
          do let i ← $ᵗ Fin capacity; if i.val < hops then games (i.val + 1) else pure false] :=
  advantage_hybrid_average_prob games hops capacity hle

/-! ### 4. Canonical `UC.GlobalRO` (`gRO`, `G_oRO`, `G_pRO`) -/

section GlobalROTests

open Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.GlobalPort
open Cslib.Crypto.Protocols.UC.GlobalRO

-- Domain separation on `DomainQuery` and non-interference / budget laws on `UC.gRO`.
example (q₁ q₂ : DomainQuery ℕ Bool (List Bool)) (h : q₁.sid ≠ q₂.sid) : q₁ ≠ q₂ :=
  DomainQuery.ne_of_sid_ne h

example (outLen : ℕ → ℕ) (κ : ℕ) (target : List Bool)
    (prog : ProbOracleComp (netSpec (List Bool) (List Bool)) Bool)
    (hne : ProbOracleComp.QueriesSatisfy (fun q => q ≠ target) prog)
    {b : ℕ} (hb : OracleComp.IsQueryBounded prog b)
    (cache : List (List Bool × List Bool)) {a : Bool} {cache' : List (List Bool × List Bool)}
    (h : (a, cache') ∈ (Machine.closeEval ((gRO outLen κ).runFrom prog cache)).support) :
    cache'.lookup target = cache.lookup target ∧ cache'.length ≤ cache.length + b :=
  ⟨gRO_runFrom_lookup_preserved_of_ne outLen κ target prog hne cache h,
   gRO_runFrom_cache_length_le outLen κ prog hb cache h⟩

-- Observable `G_oRO`: budget `IsBounded 1`, access control, consistency, monotonicity, and erasure.
example (κ : ℕ) (D : Set (ProgrammableRO.Position ℕ 2)) (C : Finset (Fin 2))
    (c : ↥(access D ProgrammableRO.Position.party C))
    (s : ObsState ℕ (fun _ : Bool => Bool)) :
    (obsResource 2 ℕ (fun _ : Bool => Bool) nonFuncLog κ).IsBounded 1 ∧
    obsObserve c.val s = none ∧
    nonFuncLog c.val 0 = true :=
  ⟨obsResource_isBounded nonFuncLog κ, obsObserve_access D C c s, nonFuncLog_access D C c 0⟩

example (κ : ℕ) (prog : ProbOracleComp (HashOnlySpec 2 ℕ (fun _ : Bool => Bool)) Bool) :
    Adv[(obsResource 2 ℕ (fun _ : Bool => Bool) crossSessionLog κ).run (liftHashToObs prog),
        (ProgrammableRO.resource 2 ℕ (fun _ : Bool => Bool) κ).run (liftHashToProg prog)] = 0 :=
  advantage_obsResource_progResource_hashOnly crossSessionLog κ prog

-- End-to-end `obsResource` run invariants: cached preservation, log suffix, consistency, size.
example (κ : ℕ)
    (prog : ProbOracleComp (Stamped (ProgrammableRO.Position ℕ 2)
      (ObsReply ℕ (fun _ : Bool => Bool))) Bool)
    {b : ℕ} (hb : OracleComp.IsQueryBounded prog b)
    {a : Bool} {s' : ObsState ℕ (fun _ : Bool => Bool)}
    (h : (a, s') ∈ (Machine.closeEval ((obsResource 2 ℕ (fun _ : Bool => Bool) nonFuncLog κ).runFrom
      prog ObsState.empty)).support) :
    (∀ u e, e ∈ s'.obsLog u → s'.ro.cells u e.1 = some e.2) ∧
    (s'.obsLog 0).length ≤ b := by
  refine ⟨obsResource_obsLog_consistent nonFuncLog κ prog ObsState.empty
      (fun _ _ he => by simp at he) h, ?_⟩
  simpa only [ObsState.empty_obsLog, List.length_nil, Nat.zero_add] using
    obsResource_obsLog_length_le nonFuncLog κ prog hb ObsState.empty h 0

end GlobalROTests

end CslibFrontierTests.Crypto.GamePlaying
