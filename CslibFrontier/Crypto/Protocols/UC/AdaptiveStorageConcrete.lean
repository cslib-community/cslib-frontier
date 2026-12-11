/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.AdaptiveConcrete
public import CslibFrontier.Crypto.Protocols.UC.AdaptiveStorage
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.UniformRelabel

/-!
# Monotonic Non-Erasure Games, Transfers, and Coin-Exposure Separation for Write-Once Adaptive UC

Original library formalization (no cited theorem) extending
`CslibFrontier.Crypto.Protocols.UC.AdaptiveStorage` (`AdaptiveProtocol.withWriteOnce`) and
`CslibFrontier.Crypto.Protocols.UC.AdaptiveConcrete` in the statistical, call-bounded,
fixed-`n`-party snapshot adaptive UC port model (#6043, #11047):

1. **Concrete monotonic prefix-invariance / non-erasure games:**
   `adaptiveExecMachine_mem_support_withWriteOnce_tapePrefix` lifts `WriteOnceState.TapePrefix` and
   corruption monotonicity to full `adaptiveExecMachine` executions, and
   `writeOnceReplayPrefixGame` yields unconditional `0`-error `Game.SuccWithin` bounds over
   arbitrary `{Resource : Type*}` and `Within`.
2. **Concrete `.erasing` ↔ `withWriteOnce .nonErasing` transfers:**
   `adaptiveWorld_withWriteOnce_eq_of_noCorrupt` identifies the `.nonErasing` and `.erasing`
   write-once wrappers for adversaries that never corrupt, and
   `indistinguishableWithin_withWriteOnce_erasing_iff` shows that for `.erasing` protocols,
   pointwise-schedule simulation of `P.withWriteOnce .erasing` and of `P` are equivalent over
   arbitrary `{Resource : Type*}` and `Within`.
3. **Minimal-query concrete separation:** `otpReal` and `otpIdeal` are `2`-party `.erasing`
   protocols with identical `adaptiveExec` distributions (`0` distinguishing error across all
   modes and adversaries), whereas under `withWriteOnce .nonErasing` the `4`-query environment
   `otpSepTest` achieves success `1` on `otpReal` and `≤ 1 / 2` against `otpIdeal` for every
   (even unbounded) simulator, giving distinguishing advantage `≥ 1 / 2` for direct
   `Game.IndistinguishableWithin.not_of_lt` refutation.

## Scope

All bounds are in the call-bounded snapshot adaptive port model (#6043, #11047); local computation
is unbounded and budgets count external oracle queries and private `ProbComp.unifFin` draws. No PPT
interactive Turing machine runtime model of [Canetti2020] §7.1.1 is claimed.

## Main definitions

* `Cslib.Crypto.Protocols.UC.writeOnceReplayPrefixEnv`,
  `Cslib.Crypto.Protocols.UC.writeOnceReplayPrefixGame`: two-corruption transcript prefix-violation
  game for `adaptiveDummyAdversary`.
* `Cslib.Crypto.Protocols.UC.NoCorruptAdversary`: query predicate asserting an adaptive adversary
  issues no `.corrupt` calls.
* `Cslib.Crypto.Protocols.UC.otpReal`, `Cslib.Crypto.Protocols.UC.otpIdeal`,
  `Cslib.Crypto.Protocols.UC.otpExtractCoin`, `Cslib.Crypto.Protocols.UC.otpSepEnv`,
  `Cslib.Crypto.Protocols.UC.otpSepTest`: `2`-party one-time-pad realization/separation pair and
  `4`-query distinguishing test.

## Main results

* `Cslib.Crypto.Protocols.UC.adaptiveExecMachine_mem_support_withWriteOnce_tapePrefix`,
  `Cslib.Crypto.Protocols.UC.writeOnce_replayPrefix_succWithin`: `0`-error non-erasure guarantees.
* `Cslib.Crypto.Protocols.UC.adaptiveWorld_withWriteOnce_eq_of_noCorrupt`,
  `Cslib.Crypto.Protocols.UC.indistinguishableWithin_withWriteOnce_erasing_iff`: concrete
  `.erasing` ↔ `.nonErasing` transfers.
* `Cslib.Crypto.Protocols.UC.adaptiveExec_otpReal_eq_otpIdeal`,
  `Cslib.Crypto.Protocols.UC.otpReal_erasing_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.UC.otpReal_withWriteOnce_erasing_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.UC.otpSepTest_within`,
  `Cslib.Crypto.Protocols.UC.succProbability_otpSep_real_eq_one`,
  `Cslib.Crypto.Protocols.UC.succProbability_otpSep_ideal_le_half`,
  `Cslib.Crypto.Protocols.UC.advantage_otpSep_ge_half`: sharp `0` vs. `≥ 1 / 2` separation.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], J. ACM 67(5), Art. 28, 2020:
  Section 7.1.1 (non-erasing vs. erasing parties, comparison context only).
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Probability
open OracleComp (sumHandler)
open Machine (closeEval closeEval_pure closeEval_bind closeEval_map closeEval_sample
  mem_support_closeEval_pure mem_support_closeEval_bind mem_support_closeEval_map
  mem_support_closeEval_runFrom_invariant)
open scoped ENNReal NNReal

variable {n : ℕ} {In Out NetQ NetR View View₁ View₂ AdvQ AdvR : Type}
variable {NetQ₂ NetR₂ : Type}

/-! ### 1. Monotonic prefix invariance and non-erasure games -/

section NonErasureGames

/-- Monotonicity of per-party write-once tapes (`TapePrefix`) and corrupted sets (`⊆`) across an
arbitrary `adaptiveExecMachine` run for any adversary `A`. -/
theorem adaptiveExecMachine_mem_support_withWriteOnce_tapePrefix
    (mode : CorruptionMode) (P : AdaptiveProtocol n In Out NetQ NetR View) (mem : PartyMemory)
    (A : AdaptiveAdversary n In Out NetQ NetR (WriteOnceView In Out View) AdvQ AdvR) (κ : ℕ)
    {α : Type} (program : ProbOracleComp (adaptiveExecSpec n In Out AdvQ AdvR) α)
    (sA : (A.machine κ).State)
    (rs : AdaptiveRouterState
      (WriteOnceState (P.machine κ).State In Out View n) (WriteOnceView In Out View) n)
    {x : α × ((A.machine κ).State × AdaptiveRouterState
      (WriteOnceState (P.machine κ).State In Out View n) (WriteOnceView In Out View) n)}
    (hx : x ∈ (closeEval ((adaptiveExecMachine mode (P.withWriteOnce mem) A κ).runFrom
      program (sA, rs))).support) :
    (let ⟨_, _, rs'⟩ := x; rs.inner.TapePrefix rs'.inner ∧ rs.corrupted ⊆ rs'.corrupted) := by
  refine mem_support_closeEval_runFrom_invariant
    (adaptiveExecMachine mode (P.withWriteOnce mem) A κ)
    (fun _ => True)
    (fun ⟨_, rs₁⟩ ⟨_, rs₂⟩ => rs₁.inner.TapePrefix rs₂.inner ∧ rs₁.corrupted ⊆ rs₂.corrupted)
    (fun ⟨_, rs⟩ => ⟨.refl rs.inner, Finset.Subset.rfl⟩)
    (fun h₁₂ h₂₃ => ⟨h₁₂.1.trans h₂₃.1, h₁₂.2.trans h₂₃.2⟩)
    program (OracleComp.QueriesSatisfy.of_forall (fun q => by cases q <;> trivial) _) (sA, rs) hx
    fun q ⟨sA', rs'⟩ {y} _ hy => ?_
  rcases q with (⟨i, p⟩ | _) | a
  · erw [adaptiveExecMachine_handle_inl_party] at hy
    by_cases hi : i ∈ rs'.corrupted <;> simp only [hi, ↓reduceIte] at hy
    · exact (mem_support_closeEval_pure.mp hy) ▸ ⟨.refl _, Finset.Subset.rfl⟩
    · obtain ⟨⟨_, s'⟩, hs', hy'⟩ := mem_support_closeEval_bind.mp hy
      exact (mem_support_closeEval_pure.mp hy') ▸
        ⟨(withWriteOnce_handle_inl_tapePrefix P mem κ i p rs'.inner hs').1, Finset.Subset.rfl⟩
  · erw [adaptiveExecMachine_handle_inl_status] at hy
    exact (mem_support_closeEval_pure.mp hy) ▸ ⟨.refl _, Finset.Subset.rfl⟩
  · change y ∈ (closeEval (Equiv.prodAssoc _ _ _ <$>
        (adaptiveRouter mode (P.withWriteOnce mem) κ (A.initial κ)).runFrom
          (liftAdaptiveNet ((A.machine κ).handle a |>.run sA')) rs')).support at hy
    erw [closeEval_map, PMF.mem_support_map_iff] at hy
    obtain ⟨⟨⟨r, sA''⟩, rs''⟩, hsup, hyEq⟩ := hy
    subst hyEq
    exact mem_support_closeEval_adaptiveRouter_withWriteOnce_tapePrefix
      mode P mem κ (A.initial κ) _ rs' (x := ((r, sA''), rs'')) hsup

/-- Two-checkpoint replay test against `adaptiveDummyAdversary` checking whether a second
`.corrupt i` report tape in `.nonErasing` mode ever fails to have the first `.corrupt i` report
tape as a prefix (`true` on prefix breach). -/
@[expose] def writeOnceReplayPrefixEnv [DecidableEq In] [DecidableEq Out] [DecidableEq View]
    (i : Fin n)
    (phase : ℕ → List Bool → ProbOracleComp (adaptiveExecSpec n In Out
      (AdaptiveNetQ n In NetQ) (AdaptiveNetR Out NetR (WriteOnceView In Out View))) Unit) :
    AdaptiveEnvironment n In Out
      (AdaptiveNetQ n In NetQ) (AdaptiveNetR Out NetR (WriteOnceView In Out View)) := fun κ z => do
  let _ ← phase κ z
  let r₁ : AdaptiveNetR Out NetR (WriteOnceView In Out View) ←
    ProbOracleComp.query (Sum.inr (AdaptiveNetQ.corrupt i))
  let _ ← phase κ z
  let r₂ : AdaptiveNetR Out NetR (WriteOnceView In Out View) ←
    ProbOracleComp.query (Sum.inr (AdaptiveNetQ.corrupt i))
  return match r₁, r₂ with
    | .corrupt (some rep₁), .corrupt (some rep₂) =>
        match rep₁.current.tape, rep₂.current.tape with
        | some t₁, some t₂ => !(decide (t₁ <+: t₂))
        | _, _ => false
    | _, _ => false

/-- Concrete game wrapper evaluating `writeOnceReplayPrefixEnv` against
`adaptiveDummyAdversary C₀ NetQ NetR`. -/
@[expose] noncomputable def writeOnceReplayPrefixGame
    [DecidableEq In] [DecidableEq Out] [DecidableEq View]
    (mode : CorruptionMode) (P : AdaptiveProtocol n In Out NetQ NetR View) (mem : PartyMemory)
    (C₀ : ℕ → Finset (Fin n)) (i : Fin n) :
    AdaptiveTest n In Out
      (AdaptiveNetQ n In NetQ) (AdaptiveNetR Out NetR (WriteOnceView In Out View)) →
      ℕ → Game := fun test κ =>
  (adaptiveExec mode (P.withWriteOnce mem) (adaptiveDummyAdversary C₀ NetQ NetR)
    (writeOnceReplayPrefixEnv i (fun k z => test.env k z *> pure ())) κ test.aux).eval

private theorem closeEval_adaptiveRouter_corrupt_dummy (mode : CorruptionMode)
    (P : AdaptiveProtocol n In Out NetQ NetR View) (mem : PartyMemory)
    (κ : ℕ) (C₀ : Finset (Fin n)) (i : Fin n)
    (rs : AdaptiveRouterState
      (WriteOnceState (P.machine κ).State In Out View n) (WriteOnceView In Out View) n) :
    ∃ r rs',
      closeEval ((adaptiveRouter mode (P.withWriteOnce mem) κ C₀).runFrom
        (ProbOracleComp.query (Sum.inr (AdaptiveNetQ.corrupt i))) rs) = PMF.pure (r, rs') ∧
      rs.inner.TapePrefix rs'.inner ∧
      (∀ rep, r = AdaptiveNetR.corrupt (some rep) → rep.current.tape =
        if mem = .nonErasing then some (rs'.inner.tapes i) else none) := by
  uc_norm [adaptiveRouter, StateT.run]
  cases mode <;> by_cases hi : i ∈ rs.corrupted <;> simp only [hi, ↓reduceIte, closeEval_pure]
  · exact ⟨_, _, rfl, .refl _, fun rep h => by cases h; rfl⟩
  · exact ⟨_, _, rfl, .refl _, fun rep h => by cases h⟩
  · exact ⟨_, _, rfl, .refl _, fun rep h => by cases h; rfl⟩
  · exact ⟨_, _, rfl, .refl _, fun rep h => by cases h; rfl⟩

private theorem map_fst_closeEval_writeOnceReplayPrefix
    [DecidableEq In] [DecidableEq Out] [DecidableEq View]
    (mode : CorruptionMode) (P : AdaptiveProtocol n In Out NetQ NetR View) (mem : PartyMemory)
    (κ : ℕ) (C₀ : Finset (Fin n)) (i : Fin n)
    (phase : ℕ → List Bool → ProbOracleComp (adaptiveExecSpec n In Out
      (AdaptiveNetQ n In NetQ) (AdaptiveNetR Out NetR (WriteOnceView In Out View))) Unit)
    (z : List Bool)
    (rs : AdaptiveRouterState
      (WriteOnceState (P.machine κ).State In Out View n) (WriteOnceView In Out View) n) :
    (closeEval ((adaptiveRouter mode (P.withWriteOnce mem) κ C₀).runFrom
      (writeOnceReplayPrefixEnv i phase κ z) rs)).map Prod.fst = PMF.pure false := by
  dsimp only [writeOnceReplayPrefixEnv]
  erw [Machine.runFrom_bind, closeEval_bind, PMF.map_bind]
  refine Cslib.Probability.PMF.bind_eq_pure_of_forall_mem_support fun ⟨_, rs₁⟩ _ => ?_
  obtain ⟨r₁, rs₁', hc₁, _, hr₁⟩ :=
    closeEval_adaptiveRouter_corrupt_dummy mode P mem κ C₀ i rs₁
  erw [Machine.runFrom_bind, closeEval_bind, PMF.map_bind]
  rw [hc₁]
  erw [PMF.pure_bind, Machine.runFrom_bind, closeEval_bind, PMF.map_bind]
  refine Cslib.Probability.PMF.bind_eq_pure_of_forall_mem_support fun ⟨_, rs₂⟩ hrs₂ => ?_
  have hpref12 := (mem_support_closeEval_adaptiveRouter_withWriteOnce_tapePrefix
    mode P mem κ C₀ _ rs₁' hrs₂).1
  obtain ⟨r₂, rs₂', hc₂, hpref23, hr₂⟩ :=
    closeEval_adaptiveRouter_corrupt_dummy mode P mem κ C₀ i rs₂
  erw [Machine.runFrom_bind, closeEval_bind, PMF.map_bind]
  rw [hc₂]
  erw [PMF.pure_bind, Machine.runFrom_pure, closeEval_pure, PMF.pure_map]
  refine congrArg PMF.pure ?_
  dsimp only
  rcases r₁ with _ | (_ | rep₁) | _ <;> rcases r₂ with _ | (_ | rep₂) | _ <;> try rfl
  dsimp only
  rw [hr₁ rep₁ rfl, hr₂ rep₂ rfl]
  by_cases hmem : mem = .nonErasing
  · simp only [hmem, ↓reduceIte]
    have hpre : rs₁'.inner.tapes i <+: rs₂'.inner.tapes i := (hpref12.trans hpref23) i
    simp [hpre]
  · simp [hmem]

/-- Observed corruption-report tapes in `writeOnceReplayPrefixGame` always evolve by prefix
extension across arbitrary phases `test`, resources, and admissibility predicates. -/
theorem writeOnce_replayPrefix_succWithin
    [DecidableEq In] [DecidableEq Out] [DecidableEq View] {Resource : Type*}
    (Within : ℕ → Resource → AdaptiveTest n In Out
      (AdaptiveNetQ n In NetQ) (AdaptiveNetR Out NetR (WriteOnceView In Out View)) → Prop)
    (mode : CorruptionMode) (P : AdaptiveProtocol n In Out NetQ NetR View) (mem : PartyMemory)
    (C₀ : ℕ → Finset (Fin n)) (i : Fin n) :
    Game.SuccWithin (writeOnceReplayPrefixGame mode P mem C₀ i) Within (fun _ _ => 0) := by
  intro κ _ test _
  dsimp only [writeOnceReplayPrefixGame]
  rw [adaptiveExec_dummyAdversary, Machine.eval_run_eq_bind_closeEval]
  have hfalse : (adaptiveRouter mode (P.withWriteOnce mem) κ (C₀ κ)).init.eval.bind (fun rs =>
      (closeEval ((adaptiveRouter mode (P.withWriteOnce mem) κ (C₀ κ)).runFrom
        (writeOnceReplayPrefixEnv i (fun k z => test.env k z *> pure ()) κ test.aux) rs)).map
        Prod.fst) = PMF.pure false :=
    (congrArg (PMF.bind _) (funext fun rs =>
      map_fst_closeEval_writeOnceReplayPrefix mode P mem κ (C₀ κ) i
        (fun k z => test.env k z *> pure ()) test.aux rs)).trans (PMF.bind_const _ _)
  exact le_of_eq (Game.succProbability_eq_zero_iff.mpr hfalse)

end NonErasureGames

/-! ### 2. Concrete `.erasing` ↔ `withWriteOnce .nonErasing` indistinguishability transfers -/

section ConcreteTransfers

/-- Predicate asserting an adaptive adversary never invokes `.corrupt i` on the routed network. -/
@[expose] def NoCorruptAdversary
    (A : AdaptiveAdversary n In Out NetQ NetR View AdvQ AdvR) : Prop :=
  ∀ κ q s, OracleComp.QueriesSatisfy
    (Sum.elim (fun _ => True) fun nq => ∀ i, nq ≠ .corrupt i)
    (((A.machine κ).handle q).run s)

private theorem adaptiveRouter_dropNetR_step_bind {α β δ : Type}
    (step : ProbOracleComp OracleSpec.empty δ)
    (f : δ → AdaptiveNetR Out NetR (WriteOnceView In Out View) × α)
    (k₁ k₂ : AdaptiveNetR Out NetR (WriteOnceView In Out View) × α →
      ProbOracleComp OracleSpec.empty β)
    (hdrop : ∀ x, dropWriteOnceTapeNetR (f x).1 = (f x).1)
    (hk : ∀ x, k₁ (f x) = k₂ (f x)) :
    ((Prod.map (dropWriteOnceTapeNetR (Out := Out) (NetR := NetR)) id <$> (step >>= (pure ∘ f))) >>=
        k₁) =
      ((step >>= (pure ∘ f)) >>= k₂) := by
  erw [bind_map_left, bind_assoc, bind_assoc]
  refine bind_congr fun x => ?_
  erw [pure_bind, pure_bind]
  dsimp only [Function.comp_apply, Prod.map, id_eq]
  rw [hdrop x]
  exact hk x

private theorem adaptiveExec_mapNetR_dropWriteOnceTape_of_noCorrupt {α : Type}
    (mode : CorruptionMode) (P : AdaptiveProtocol n In Out NetQ NetR View) (mem : PartyMemory)
    (A : AdaptiveAdversary n In Out NetQ NetR (WriteOnceView In Out View) AdvQ AdvR)
    (hA : NoCorruptAdversary A) (κ : ℕ)
    (prog : ProbOracleComp (adaptiveExecSpec n In Out AdvQ AdvR) α)
    (sA : (liftAdaptiveAdversary (A.machine κ)).State)
    (rs : (adaptiveRouter mode (P.withWriteOnce mem) κ (A.initial κ)).State) :
    Prod.fst <$> (adaptiveExecMachine mode (P.withWriteOnce mem)
        (mapNetRAdversary dropWriteOnceTapeNetR A) κ).runFrom prog (sA, rs) =
      Prod.fst <$> (adaptiveExecMachine mode (P.withWriteOnce mem) A κ).runFrom prog (sA, rs) := by
  rw [map_eq_pure_bind, map_eq_pure_bind]
  refine Machine.runFrom_intertwine
    (adaptiveExecMachine mode (P.withWriteOnce mem) (mapNetRAdversary dropWriteOnceTapeNetR A) κ)
    (adaptiveExecMachine mode (P.withWriteOnce mem) A κ)
    (fun _ => True) Eq prog
    (OracleComp.QueriesSatisfy.of_forall (fun q => by cases q <;> trivial) _)
    (sA, rs) (sA, rs) rfl (fun x => pure x.1) (fun x => pure x.1)
    (fun _ _ _ h => h ▸ rfl) fun q ⟨sA₁, rs₁⟩ ⟨sA₂, rs₂⟩ k₁ k₂ _ hEq hcont => ?_
  cases hEq
  rcases q with (⟨i, x⟩ | _) | a
  · erw [adaptiveExecMachine_handle_inl_party]
    exact bind_congr fun p => hcont p.1 _ _ rfl
  · erw [adaptiveExecMachine_handle_inl_status, pure_bind]
    exact hcont rs₁.corrupted _ _ rfl
  · have hnet : liftAdaptiveNet (((mapNetRAdversary dropWriteOnceTapeNetR A).machine κ).handle a
        |>.run sA₁) = OracleComp.interpret (sumHandler
          (fun k => OracleComp.query (spec := probOracleSpec
            (adaptiveProtocolSpec n In Out NetQ NetR (WriteOnceView In Out View))) (.inl k))
          fun q => dropWriteOnceTapeNetR <$> ProbOracleComp.query
            (spec := adaptiveProtocolSpec n In Out NetQ NetR (WriteOnceView In Out View))
            (.inr q)) (((A.machine κ).handle a).run sA₁) := by
      dsimp only [mapNetRAdversary, liftAdaptiveNet, Machine.liftRightProgram, StateT.run]
      erw [OracleComp.interpret_interpret, OracleComp.interpret_sumHandler]
      rfl
    change (Equiv.prodAssoc _ _ _ <$> (adaptiveRouter mode (P.withWriteOnce mem) κ
          (A.initial κ)).runFrom (liftAdaptiveNet (((mapNetRAdversary dropWriteOnceTapeNetR
            A).machine κ).handle a |>.run sA₁)) rs₁ >>= k₁) =
        Equiv.prodAssoc _ _ _ <$> (adaptiveRouter mode (P.withWriteOnce mem) κ
          (A.initial κ)).runFrom (liftAdaptiveNet (((A.machine κ).handle a).run sA₁)) rs₁ >>= k₂
    erw [bind_map_left, bind_map_left, hnet]
    refine Machine.runFrom_interpret_intertwine _ _ _ _
      (fun nq => ∀ i, nq ≠ .corrupt i) Eq (((A.machine κ).handle a).run sA₁) (hA κ a sA₁)
      rs₁ rs₁ rfl _ _ (fun ⟨r, sA'⟩ _ _ h => h ▸ hcont r _ _ rfl)
      fun nq rs' _ c₁ c₂ hnq hrs hc => ?_
    subst hrs
    erw [Machine.runFrom_map, Machine.runFrom_query]
    dsimp only [adaptiveRouter, StateT.run]
    cases nq with
    | party i x =>
      by_cases hi : i ∈ rs'.corrupted <;> simp only [hi, ↓reduceIte]
      · exact adaptiveRouter_dropNetR_step_bind _ _ _ _ (fun _ => rfl) fun _ => hc _ _ _ rfl
      · erw [bind_map_left, pure_bind, pure_bind]; exact hc _ _ _ rfl
    | corrupt i => exact absurd rfl (hnq i)
    | net _ =>
      dsimp only
      exact adaptiveRouter_dropNetR_step_bind _ _ _ _ (fun _ => rfl) fun _ => hc _ _ _ rfl

/-- Whenever adversary `A` never issues `.corrupt` calls (so coin/tape exposure agrees),
`P.withWriteOnce .nonErasing` and `P.withWriteOnce .erasing` yield identical `adaptiveWorld`
distributions for `A`. -/
theorem adaptiveWorld_withWriteOnce_eq_of_noCorrupt (mode : CorruptionMode)
    (P : AdaptiveProtocol n In Out NetQ NetR View)
    (A : AdaptiveAdversary n In Out NetQ NetR (WriteOnceView In Out View) AdvQ AdvR)
    (hA : NoCorruptAdversary A) :
    adaptiveWorld mode (P.withWriteOnce .nonErasing) A =
      adaptiveWorld mode (P.withWriteOnce .erasing) A := by
  funext test κ
  dsimp only [adaptiveWorld]
  rw [← adaptiveExec_withWriteOnce_erasing mode P A test.env κ test.aux]
  dsimp only [adaptiveExec]
  rw [Machine.eval_run_eq_bind_closeEval, Machine.eval_run_eq_bind_closeEval]
  have hinit : (adaptiveExecMachine mode (P.withWriteOnce .nonErasing)
      (mapNetRAdversary dropWriteOnceTapeNetR A) κ).init =
      (adaptiveExecMachine mode (P.withWriteOnce .nonErasing) A κ).init := rfl
  rw [hinit]
  refine congrArg (PMF.bind _) (funext fun ⟨sA, rs⟩ => ?_)
  erw [← closeEval_map, ← closeEval_map]
  exact congrArg closeEval
    (adaptiveExec_mapNetR_dropWriteOnceTape_of_noCorrupt mode P .nonErasing A hA κ
      (test.env κ test.aux) sA rs).symm

/-- For any `.erasing` protocol `P`, concrete pointwise-schedule simulation of
`P.withWriteOnce .erasing` and of `P` against `Q` are equivalent, with identical call schedules
`(qA, qS)`, resource type, `Within`, and error `ε`. -/
theorem indistinguishableWithin_withWriteOnce_erasing_iff {Resource : Type*}
    (Within : ℕ → Resource → AdaptiveTest n In Out AdvQ AdvR → Prop)
    (mode : CorruptionMode) (P : AdaptiveProtocol n In Out NetQ NetR View)
    (hP : P.memory = .erasing) (Q : AdaptiveProtocol n In Out NetQ₂ NetR₂ View₂)
    (qA qS : ℕ → ℕ) (ε : ℕ → Resource → ℝ≥0) :
    (∀ A : AdaptiveAdversary n In Out NetQ NetR (WriteOnceView In Out View) AdvQ AdvR,
      (∀ κ, (A.machine κ).IsBounded (qA κ)) →
      ∃ S : AdaptiveAdversary n In Out NetQ₂ NetR₂ View₂ AdvQ AdvR,
        (∀ κ, (S.machine κ).IsBounded (qS κ)) ∧
          Game.IndistinguishableWithin (adaptiveWorld mode (P.withWriteOnce .erasing) A)
            (adaptiveWorld mode Q S) Within ε) ↔
      (∀ A : AdaptiveAdversary n In Out NetQ NetR View AdvQ AdvR,
        (∀ κ, (A.machine κ).IsBounded (qA κ)) →
        ∃ S : AdaptiveAdversary n In Out NetQ₂ NetR₂ View₂ AdvQ AdvR,
          (∀ κ, (S.machine κ).IsBounded (qS κ)) ∧
            Game.IndistinguishableWithin (adaptiveWorld mode P A)
              (adaptiveWorld mode Q S) Within ε) := by
  constructor
  · intro h A hA
    obtain ⟨S, hS, hInd⟩ := h (mapNetRAdversary (projectWriteOnceNetR P.memory) A)
      fun κ => mapNetRAdversary_machine_isBounded _ (hA κ)
    refine ⟨S, hS, fun κ r test htest => ?_⟩
    simpa only [adaptiveWorld, adaptiveExec_withWriteOnce_project mode P .erasing (by simp [hP])]
      using hInd κ r test htest
  · intro h A hA
    obtain ⟨S, hS, hInd⟩ := h (mapNetRAdversary liftWriteOnceErasingNetR A)
      fun κ => mapNetRAdversary_machine_isBounded _ (hA κ)
    refine ⟨S, hS, fun κ r test htest => ?_⟩
    simpa only [adaptiveWorld, adaptiveExec_withWriteOnce_erasing_eq mode P hP]
      using hInd κ r test htest

end ConcreteTransfers

/-! ### 3. Minimal-query coin-exposure separation (`otpReal` vs `otpIdeal`) -/

section CoinExposureSeparation

/-- One-time-pad `2`-party `.erasing` protocol: party `1` samples a hidden uniform pad bit
`r` once, and party `0` consumes and erases `r` by outputting `xor x r`. Both `view` (`Unit`)
and `.erasing` `memory` hide the ephemeral coin `r`. -/
@[expose] def otpReal : AdaptiveProtocol 2 Bool Bool Unit Unit Unit where
  machine _ := {
    State := Bool × Option Bool
    init := pure (false, none)
    handle
      | .inl (⟨0, _⟩, x) => fun s =>
          match s.1, s.2 with
          | false, some r => pure (some (xor x r), (true, none))
          | _, _ => pure (none, s)
      | .inl (⟨1, _⟩, _) => fun s =>
          match s.1, s.2 with
          | false, none => do
              let k ← ProbOracleComp.sample (ProbComp.unifFin 1)
              pure (some true, (false, some (decide (k.val = 0))))
          | _, _ => pure (none, s)
      | .inr () => fun s => pure ((), s) }
  view _ _ _ := ()
  onCorrupt _ _ s := s
  memory := .erasing

/-- Ideal companion to `otpReal`: party `1` records readiness `(false, true)` without drawing a
coin, and party `0` outputs an input-independent uniform coin bit once. -/
@[expose] def otpIdeal : AdaptiveProtocol 2 Bool Bool Unit Unit Unit where
  machine _ := {
    State := Bool × Bool
    init := pure (false, false)
    handle
      | .inl (⟨0, _⟩, _) => fun s =>
          if !s.1 && s.2 then do
            let k ← ProbOracleComp.sample (ProbComp.unifFin 1)
            pure (some (decide (k.val = 0)), (true, false))
          else pure (none, s)
      | .inl (⟨1, _⟩, _) => fun s =>
          if !s.1 && !s.2 then pure (some true, (false, true))
          else pure (none, s)
      | .inr () => fun s => pure ((), s) }
  view _ _ _ := ()
  onCorrupt _ _ s := s
  memory := .erasing

private noncomputable def unifBit : PMF Bool :=
  (ProbComp.unifFin 1).eval.map fun k => decide (k.val = 0)

private theorem unifBit_map_xor (x : Bool) : unifBit.map (xor x) = unifBit := by
  dsimp only [unifBit]
  rw [PMF.map_comp, ProbComp.eval_unifFin]
  let e : Fin 2 ≃ Fin 2 := if x then Equiv.swap 0 1 else Equiv.refl _
  relabel_uniform e with k
  fin_cases k <;> cases x <;> rfl

private theorem otp_bind_unifBit {α : Type} (f : Bool → PMF α) (x : Bool) :
    unifBit.bind (fun r => f (xor x r)) = unifBit.bind f := by
  have hm := congrArg (PMF.bind · f) (unifBit_map_xor x)
  rw [PMF.bind_map] at hm
  exact hm

private noncomputable def otpStateDist (κ : ℕ) :
    (otpIdeal.machine κ).State → PMF ((otpReal.machine κ).State)
  | (false, false) => PMF.pure (false, none)
  | (false, true) => unifBit.map fun r => (false, some r)
  | (true, _) => PMF.pure (true, none)

private theorem otpHandle_commute {β : Type} (κ : ℕ) (i : Fin 2) (x : Bool)
    (s₂ : (otpIdeal.machine κ).State)
    (f : Option Bool × (otpReal.machine κ).State → PMF β)
    (g : Option Bool × (otpIdeal.machine κ).State → PMF β)
    (hfg : ∀ out s₂', (otpStateDist κ s₂').bind (fun s₁' => f (out, s₁')) = g (out, s₂')) :
    (otpStateDist κ s₂).bind (fun s₁ =>
        (closeEval ((otpReal.machine κ).handle (.inl (i, x)) s₁)).bind f) =
      (closeEval ((otpIdeal.machine κ).handle (.inl (i, x)) s₂)).bind g := by
  rcases s₂ with ⟨_ | _, _ | _⟩ <;> fin_cases i <;>
    simp only [otpStateDist, otpReal, otpIdeal, Bool.not_false, Bool.not_true, Bool.and_self,
      Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Fin.zero_eta, Fin.isValue,
      Fin.mk_one]
  case false.false.«1» =>
    uc_norm [unifBit]
    have h := hfg (some true) (false, true)
    uc_norm [otpStateDist, unifBit] at h
    exact h
  case false.true.«0» =>
    uc_norm
    refine (otp_bind_unifBit (fun r => f (some r, (true, none))) x).trans ?_
    uc_norm [unifBit]
    refine congrArg (PMF.bind _) (funext fun k => ?_)
    have h := hfg (some (decide (k.val = 0))) (true, false)
    uc_norm [otpStateDist] at h
    exact h
  all_goals
    uc_norm [otpStateDist, unifBit]
    first
    | exact (by
        have h := hfg none (false, false)
        uc_norm [otpStateDist] at h
        exact h)
    | exact (by
        have h := hfg none (false, true)
        uc_norm [otpStateDist, unifBit] at h
        exact h)
    | exact (by
        have h := hfg none (true, false)
        uc_norm [otpStateDist] at h
        exact h)
    | exact (by
        have h := hfg none (true, true)
        uc_norm [otpStateDist] at h
        exact h)

private theorem otpHandle_wrap_commute {γ S₁ S₂ β : Type} (κ : ℕ) (i : Fin 2) (x : Bool)
    (s₂ : (otpIdeal.machine κ).State) (wrap : Option Bool → γ)
    (mk₁ : (otpReal.machine κ).State → S₁) (mk₂ : (otpIdeal.machine κ).State → S₂)
    (k₁ : γ × S₁ → PMF β) (k₂ : γ × S₂ → PMF β)
    (hk : ∀ out s₂', (otpStateDist κ s₂').bind (fun s₁' => k₁ (wrap out, mk₁ s₁')) =
      k₂ (wrap out, mk₂ s₂')) :
    (otpStateDist κ s₂).bind (fun s₁ => (closeEval (((otpReal.machine κ).handle
        (.inl (i, x)) s₁) >>= fun res => pure (wrap res.1, mk₁ res.2))).bind k₁) =
      (closeEval (((otpIdeal.machine κ).handle (.inl (i, x)) s₂) >>= fun res =>
        pure (wrap res.1, mk₂ res.2))).bind k₂ := by
  simp only [closeEval_bind, closeEval_pure, PMF.bind_bind, PMF.pure_bind]
  exact otpHandle_commute κ i x s₂ (fun res => k₁ (wrap res.1, mk₁ res.2))
    (fun res => k₂ (wrap res.1, mk₂ res.2)) hk

private theorem otp_coin_commute {ι : Type} {spec : OracleSpec ι} {γ β : Type}
    (M₁ M₂ : Machine OracleSpec.empty spec) (κ : ℕ) (mk₁ : (otpReal.machine κ).State → M₁.State)
    (s₂ : (otpIdeal.machine κ).State) (st₂ : M₂.State)
    (k : ℕ) (cont : Fin (k + 1) → ProbOracleComp spec γ)
    (f₁ : γ × M₁.State → PMF β) (f₂ : γ × M₂.State → PMF β)
    (hcont : ∀ r, (otpStateDist κ s₂).bind
        (fun s₁ => (closeEval (M₁.runFrom (cont r) (mk₁ s₁))).bind f₁) =
      (closeEval (M₂.runFrom (cont r) st₂)).bind f₂) :
    (otpStateDist κ s₂).bind (fun s₁ => (closeEval (M₁.runFrom
        (OracleComp.query (spec := probOracleSpec spec) (Sum.inl k) >>= cont)
        (mk₁ s₁))).bind f₁) =
      (closeEval (M₂.runFrom
        (OracleComp.query (spec := probOracleSpec spec) (Sum.inl k) >>= cont) st₂)).bind f₂ := by
  have lhs_eq : ∀ st, (closeEval (M₁.runFrom
      (OracleComp.query (spec := probOracleSpec spec) (Sum.inl k) >>= cont) st)).bind f₁ =
      (ProbComp.unifFin k).eval.bind fun r => (closeEval (M₁.runFrom (cont r) st)).bind f₁ :=
    fun st => by
      erw [Machine.runFrom_bind, closeEval_bind, PMF.bind_bind, Machine.runFrom_query_inl,
        closeEval_map, closeEval_sample, PMF.bind_map]
      rfl
  have rhs_eq : (closeEval (M₂.runFrom
      (OracleComp.query (spec := probOracleSpec spec) (Sum.inl k) >>= cont) st₂)).bind f₂ =
      (ProbComp.unifFin k).eval.bind fun r => (closeEval (M₂.runFrom (cont r) st₂)).bind f₂ := by
    erw [Machine.runFrom_bind, closeEval_bind, PMF.bind_bind, Machine.runFrom_query_inl,
      closeEval_map, closeEval_sample, PMF.bind_map]
    rfl
  simp_rw [lhs_eq, rhs_eq]
  pmf_swap
  exact hcont _

private theorem otpRouter_party_step {γ β : Type} (κ : ℕ) (i : Fin 2) (x : Bool)
    (wrap : Option Bool → γ) (s₂ : (otpIdeal.machine κ).State)
    (cor : Finset (Fin 2)) (tr₁ tr₂ : Fin 2 → List Unit)
    (k₁ : γ × AdaptiveRouterState (otpReal.machine κ).State Unit 2 → PMF β)
    (k₂ : γ × AdaptiveRouterState (otpIdeal.machine κ).State Unit 2 → PMF β)
    (ih : ∀ out s₂', (otpStateDist κ s₂').bind
        (fun s₁' => k₁ (wrap out, ⟨s₁', cor, fun j => tr₁ j ++ [()]⟩)) =
      k₂ (wrap out, ⟨s₂', cor, fun j => tr₂ j ++ [()]⟩)) :
    (otpStateDist κ s₂).bind (fun s₁ =>
        (closeEval (((otpReal.machine κ).handle (.inl (i, x))).run s₁ >>= fun res =>
          pure (wrap res.1, ⟨res.2, cor, fun j => tr₁ j ++ [()]⟩))).bind k₁) =
      (closeEval (((otpIdeal.machine κ).handle (.inl (i, x))).run s₂ >>= fun res =>
          pure (wrap res.1, ⟨res.2, cor, fun j => tr₂ j ++ [()]⟩))).bind k₂ :=
  otpHandle_wrap_commute κ i x s₂ wrap
    (fun s₁' => (⟨s₁', cor, fun j => tr₁ j ++ [()]⟩ : AdaptiveRouterState _ Unit 2))
    (fun s₂' => (⟨s₂', cor, fun j => tr₂ j ++ [()]⟩ : AdaptiveRouterState _ Unit 2))
    k₁ k₂ ih

private theorem otpRouter_commute {γ β : Type} (mode : CorruptionMode) (κ : ℕ)
    (C₀ : Finset (Fin 2))
    (prog : ProbOracleComp (adaptiveProtocolSpec 2 Bool Bool Unit Unit Unit) γ)
    (s₂ : (otpIdeal.machine κ).State) (cor : Finset (Fin 2)) (tr₁ tr₂ : Fin 2 → List Unit)
    (k₁ : γ × AdaptiveRouterState (otpReal.machine κ).State Unit 2 → PMF β)
    (k₂ : γ × AdaptiveRouterState (otpIdeal.machine κ).State Unit 2 → PMF β)
    (hk : ∀ y s₂' cor' tr₁' tr₂',
      (otpStateDist κ s₂').bind (fun s₁' => k₁ (y, ⟨s₁', cor', tr₁'⟩)) =
        k₂ (y, ⟨s₂', cor', tr₂'⟩)) :
    (otpStateDist κ s₂).bind (fun s₁ =>
      (closeEval ((adaptiveRouter mode otpReal κ C₀).runFrom prog ⟨s₁, cor, tr₁⟩)).bind k₁) =
      (closeEval ((adaptiveRouter mode otpIdeal κ C₀).runFrom prog ⟨s₂, cor, tr₂⟩)).bind k₂ := by
  induction prog using OracleComp.induction generalizing s₂ cor tr₁ tr₂ k₁ k₂ with
  | pure y =>
    uc_norm
    exact hk y s₂ cor tr₁ tr₂
  | query_bind q cont ih =>
    rcases q with k | p
    · erw [PFunctor.FreeM.bind_eq_bind]
      exact otp_coin_commute (adaptiveRouter mode otpReal κ C₀) (adaptiveRouter mode otpIdeal κ C₀)
        κ (⟨·, cor, tr₁⟩) s₂ ⟨s₂, cor, tr₂⟩ k cont k₁ k₂
        fun r => ih r s₂ cor tr₁ tr₂ k₁ k₂ hk
    · erw [PFunctor.FreeM.bind_eq_bind]
      conv_lhs =>
        arg 2; ext s₁
        erw [Machine.runFrom_bind, closeEval_bind, PMF.bind_bind, Machine.runFrom_query]
      conv_rhs =>
        erw [Machine.runFrom_bind, closeEval_bind, PMF.bind_bind, Machine.runFrom_query]
      dsimp only [adaptiveRouter, StateT.run]
      let tr₁' := fun j => tr₁ j ++ [()]
      let tr₂' := fun j => tr₂ j ++ [()]
      rcases p with (⟨i, x⟩ | _) | (⟨i, x⟩ | i | _)
      · by_cases hi : i ∈ cor <;> simp only [hi, ↓reduceIte, closeEval_pure, PMF.pure_bind]
        · exact ih none s₂ cor tr₁ tr₂ k₁ k₂ hk
        · dsimp only [AdaptiveProtocol.recordSnapshot, otpReal, otpIdeal]
          exact otpRouter_party_step κ i x id s₂ cor tr₁ tr₂ _ _
            fun out s₂' => ih out s₂' cor tr₁' tr₂' k₁ k₂ hk
      · simp only [closeEval_pure, PMF.pure_bind]
        exact ih cor s₂ cor tr₁ tr₂ k₁ k₂ hk
      · by_cases hi : i ∈ cor <;> simp only [hi, ↓reduceIte, closeEval_pure, PMF.pure_bind]
        · dsimp only [AdaptiveProtocol.recordSnapshot, otpReal, otpIdeal]
          exact otpRouter_party_step κ i x AdaptiveNetR.party s₂ cor tr₁ tr₂ _ _
            fun out s₂' => ih (.party out) s₂' cor tr₁' tr₂' k₁ k₂ hk
        · exact ih (.party none) s₂ cor tr₁ tr₂ k₁ k₂ hk
      · cases mode <;> by_cases hi : i ∈ cor <;> simp only [hi, ↓reduceIte, closeEval_pure,
            PMF.pure_bind, AdaptiveProtocol.corruptionReport, otpReal, otpIdeal,
            AdaptiveProtocol.recordSnapshot] <;>
          exact ih _ s₂ _ _ _ k₁ k₂ hk
      · dsimp only [otpReal, otpIdeal, AdaptiveProtocol.recordSnapshot]
        simp_rw [pure_bind, closeEval_pure, PMF.pure_bind]
        exact ih (.net ()) s₂ cor tr₁' tr₂' k₁ k₂ hk

private theorem adaptiveExecMachine_handle_inr_bind {P : AdaptiveProtocol n In Out NetQ NetR View}
    (mode : CorruptionMode) (A : AdaptiveAdversary n In Out NetQ NetR View AdvQ AdvR)
    (κ : ℕ) {α γ : Type} (a : AdvQ)
    (sA : (liftAdaptiveAdversary (A.machine κ)).State)
    (rs : (adaptiveRouter mode P κ (A.initial κ)).State)
    (cont : AdvR → ProbOracleComp (adaptiveExecSpec n In Out AdvQ AdvR) α)
    (tail : α × (adaptiveExecMachine mode P A κ).State → γ) :
    (closeEval (((adaptiveExecMachine mode P A κ).handle (.inr a)).run (sA, rs))).bind
        (fun y => (closeEval ((adaptiveExecMachine mode P A κ).runFrom
          (cont y.1) y.2)).map tail) =
      (closeEval ((adaptiveRouter mode P κ (A.initial κ)).runFrom
        (liftAdaptiveNet (((A.machine κ).handle a).run sA)) rs)).bind
        fun ⟨⟨r, sA'⟩, rs'⟩ =>
          (closeEval ((adaptiveExecMachine mode P A κ).runFrom (cont r) (sA', rs'))).map tail := by
  erw [Machine.closeEval_comp_handle, PMF.bind_map]
  rfl

private theorem otpExec_inl_party_step {AdvQ AdvR α : Type} (mode : CorruptionMode)
    (A : AdaptiveAdversary 2 Bool Bool Unit Unit Unit AdvQ AdvR) (κ : ℕ) (i : Fin 2) (x : Bool)
    (cont : Option Bool → ProbOracleComp (adaptiveExecSpec 2 Bool Bool AdvQ AdvR) α)
    (sA : (liftAdaptiveAdversary (A.machine κ)).State) (s₂ : (otpIdeal.machine κ).State)
    (cor : Finset (Fin 2)) (tr₁ tr₂ : Fin 2 → List Unit)
    (ih : ∀ out s₂' tr₁' tr₂',
      (otpStateDist κ s₂').bind (fun s₁ =>
          (closeEval ((adaptiveExecMachine mode otpReal A κ).runFrom
            (cont out) (sA, ⟨s₁, cor, tr₁'⟩))).map Prod.fst) =
        (closeEval ((adaptiveExecMachine mode otpIdeal A κ).runFrom
          (cont out) (sA, ⟨s₂', cor, tr₂'⟩))).map Prod.fst) :
    (otpStateDist κ s₂).bind (fun s₁ =>
        (closeEval (((adaptiveExecMachine mode otpReal A κ).handle (.inl (.party i x))).run
          (sA, ⟨s₁, cor, tr₁⟩))).bind fun y =>
          (closeEval ((adaptiveExecMachine mode otpReal A κ).runFrom
            (cont y.1) y.2)).map Prod.fst) =
      (closeEval (((adaptiveExecMachine mode otpIdeal A κ).handle (.inl (.party i x))).run
          (sA, ⟨s₂, cor, tr₂⟩))).bind fun y =>
        (closeEval ((adaptiveExecMachine mode otpIdeal A κ).runFrom
          (cont y.1) y.2)).map Prod.fst := by
  conv_lhs => arg 2; ext s₁; erw [adaptiveExecMachine_handle_inl_party]
  conv_rhs => erw [adaptiveExecMachine_handle_inl_party]
  by_cases hi : i ∈ cor <;> simp only [hi, ↓reduceIte]
  · conv_lhs => arg 2; ext s₁; erw [closeEval_pure, PMF.pure_bind]
    conv_rhs => erw [closeEval_pure, PMF.pure_bind]
    exact ih none s₂ tr₁ tr₂
  · dsimp only [AdaptiveProtocol.recordSnapshot, otpReal, otpIdeal]
    exact otpHandle_wrap_commute κ i x s₂ id
      (fun s₁' => ((sA, ⟨s₁', cor, fun j => tr₁ j ++ [()]⟩) :
        (adaptiveExecMachine mode otpReal A κ).State))
      (fun s₂' => ((sA, ⟨s₂', cor, fun j => tr₂ j ++ [()]⟩) :
        (adaptiveExecMachine mode otpIdeal A κ).State)) _ _
      fun out s₂' => ih out s₂' (fun j => tr₁ j ++ [()]) (fun j => tr₂ j ++ [()])

private theorem otpExec_commute {AdvQ AdvR α : Type} (mode : CorruptionMode)
    (A : AdaptiveAdversary 2 Bool Bool Unit Unit Unit AdvQ AdvR) (κ : ℕ)
    (prog : ProbOracleComp (adaptiveExecSpec 2 Bool Bool AdvQ AdvR) α)
    (sA : (liftAdaptiveAdversary (A.machine κ)).State) (s₂ : (otpIdeal.machine κ).State)
    (cor : Finset (Fin 2)) (tr₁ tr₂ : Fin 2 → List Unit) :
    (otpStateDist κ s₂).bind (fun s₁ => (closeEval ((adaptiveExecMachine mode otpReal A κ).runFrom
        prog (sA, ⟨s₁, cor, tr₁⟩))).map Prod.fst) =
      (closeEval ((adaptiveExecMachine mode otpIdeal A κ).runFrom
        prog (sA, ⟨s₂, cor, tr₂⟩))).map Prod.fst := by
  induction prog using OracleComp.induction generalizing sA s₂ cor tr₁ tr₂ with
  | pure _ =>
    conv_lhs =>
      arg 2
      ext s₁
      erw [Machine.runFrom_pure, closeEval_pure, PMF.pure_map]
    erw [Machine.runFrom_pure, closeEval_pure, PMF.pure_map]
    dsimp only
    exact PMF.bind_const _ _
  | query_bind q cont ih =>
    rcases q with k | q'
    · erw [PFunctor.FreeM.bind_eq_bind]
      exact otp_coin_commute
        (adaptiveExecMachine mode otpReal A κ) (adaptiveExecMachine mode otpIdeal A κ)
        κ (fun s₁ => (sA, ⟨s₁, cor, tr₁⟩)) s₂ (sA, ⟨s₂, cor, tr₂⟩) k cont
        (fun x => PMF.pure x.1) (fun x => PMF.pure x.1)
        fun r => ih r sA s₂ cor tr₁ tr₂
    · erw [PFunctor.FreeM.bind_eq_bind]
      conv_lhs =>
        arg 2; ext s₁
        erw [Machine.closeEval_runFrom_query_bind, PMF.map_bind]
      conv_rhs =>
        erw [Machine.closeEval_runFrom_query_bind, PMF.map_bind]
      rcases q' with (⟨i, x⟩ | _) | a
      · exact otpExec_inl_party_step mode A κ i x cont sA s₂ cor tr₁ tr₂
          fun out s₂' tr₁' tr₂' => ih out sA s₂' cor tr₁' tr₂'
      · conv_lhs =>
          arg 2; ext s₁
          erw [adaptiveExecMachine_handle_inl_status, closeEval_pure, PMF.pure_bind]
        conv_rhs => erw [adaptiveExecMachine_handle_inl_status, closeEval_pure, PMF.pure_bind]
        exact ih cor sA s₂ cor tr₁ tr₂
      · conv_lhs => arg 2; ext s₁; erw [adaptiveExecMachine_handle_inr_bind]
        erw [adaptiveExecMachine_handle_inr_bind]
        exact otpRouter_commute mode κ (A.initial κ) _ s₂ cor tr₁ tr₂ _ _
          fun ⟨r, sA'⟩ s₂' cor' tr₁' tr₂' => ih r sA' s₂' cor' tr₁' tr₂'

private theorem adaptiveExecMachine_pure_init_eval (mode : CorruptionMode)
    (P : AdaptiveProtocol n In Out NetQ NetR Unit)
    (A : AdaptiveAdversary n In Out NetQ NetR Unit AdvQ AdvR) (κ : ℕ)
    {s₀ : (P.machine κ).State} (hinit : (P.machine κ).init = pure s₀)
    (hcor : ∀ i s, P.onCorrupt κ i s = s) :
    (adaptiveExecMachine mode P A κ).init.eval =
      (A.machine κ).init.eval.map fun sA =>
        ((sA, ⟨s₀, A.initial κ, fun _ => [()]⟩) : (adaptiveExecMachine mode P A κ).State) := by
  have hfold : ∀ (l : List (Fin n)) (acc : (P.machine κ).State),
      List.foldl (fun s i => if i ∈ A.initial κ then P.onCorrupt κ i s else s) acc l = acc := by
    have hfn : (fun s (i : Fin n) => if i ∈ A.initial κ then P.onCorrupt κ i s else s) =
        fun s _ => s := funext fun _ => funext fun _ => by simp [hcor]
    intro l
    rw [hfn]
    induction l with
    | nil => intro acc; rfl
    | cons _ _ ih => intro acc; simp [ih]
  simp [adaptiveExecMachine, Machine.comp, liftAdaptiveAdversary, Machine.liftRight,
    adaptiveRouter, hinit, AdaptiveProtocol.applyInitialCorruptions, hfold, ProbComp.eval_map]

/-- `otpReal` and `otpIdeal` induce identical `adaptiveExec` distributions for every mode,
adversary, environment, `κ`, and `z`. -/
theorem adaptiveExec_otpReal_eq_otpIdeal (mode : CorruptionMode)
    (A : AdaptiveAdversary 2 Bool Bool Unit Unit Unit AdvQ AdvR)
    (Z : AdaptiveEnvironment 2 Bool Bool AdvQ AdvR) (κ : ℕ) (z : List Bool) :
    (adaptiveExec mode otpReal A Z κ z).eval = (adaptiveExec mode otpIdeal A Z κ z).eval := by
  dsimp only [adaptiveExec]
  rw [Machine.eval_run_eq_bind_closeEval, Machine.eval_run_eq_bind_closeEval]
  rw [adaptiveExecMachine_pure_init_eval mode otpReal A κ rfl (fun _ _ => rfl),
    adaptiveExecMachine_pure_init_eval mode otpIdeal A κ rfl (fun _ _ => rfl)]
  erw [PMF.bind_map, PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun sA => ?_)
  have h := otpExec_commute mode A κ (Z κ z) sA (false, false) (A.initial κ) (fun _ => [()])
    (fun _ => [()])
  dsimp only [otpStateDist] at h
  erw [PMF.pure_bind] at h
  exact h

/-- Unconditional `0`-error indistinguishability of `otpReal` and `otpIdeal` in `.erasing` mode
over arbitrary `{Resource : Type*}`, `Within`, `mode`, and `A`. -/
theorem otpReal_erasing_indistinguishableWithin {Resource : Type*}
    (Within : ℕ → Resource → AdaptiveTest 2 Bool Bool AdvQ AdvR → Prop)
    (mode : CorruptionMode)
    (A : AdaptiveAdversary 2 Bool Bool Unit Unit Unit AdvQ AdvR) :
    Game.IndistinguishableWithin (adaptiveWorld mode otpReal A)
      (adaptiveWorld mode otpIdeal A) Within (fun _ _ => 0) :=
  fun κ _ test _ => by
    have heq : adaptiveWorld mode otpReal A test κ =
        adaptiveWorld mode otpIdeal A test κ :=
      adaptiveExec_otpReal_eq_otpIdeal mode A test.env κ test.aux
    rw [heq, Game.advantage_self]

/-- Unconditional `0`-error indistinguishability of `otpReal.withWriteOnce .erasing` and
`otpIdeal.withWriteOnce .erasing` over arbitrary `{Resource : Type*}`, `Within`, `mode`, and `A`. -/
theorem otpReal_withWriteOnce_erasing_indistinguishableWithin {Resource : Type*}
    (Within : ℕ → Resource → AdaptiveTest 2 Bool Bool AdvQ AdvR → Prop)
    (mode : CorruptionMode)
    (A : AdaptiveAdversary 2 Bool Bool Unit Unit
      (WriteOnceView Bool Bool Unit) AdvQ AdvR) :
    Game.IndistinguishableWithin
      (adaptiveWorld mode (otpReal.withWriteOnce .erasing) A)
      (adaptiveWorld mode (otpIdeal.withWriteOnce .erasing) A) Within (fun _ _ => 0) :=
  fun κ _ test _ => by
    have heq : adaptiveWorld mode (otpReal.withWriteOnce .erasing) A test κ =
        adaptiveWorld mode (otpIdeal.withWriteOnce .erasing) A test κ := by
      dsimp only [adaptiveWorld]
      rw [adaptiveExec_withWriteOnce_erasing_eq mode otpReal rfl,
        adaptiveExec_withWriteOnce_erasing_eq mode otpIdeal rfl]
      exact adaptiveExec_otpReal_eq_otpIdeal mode (mapNetRAdversary liftWriteOnceErasingNetR A)
        test.env κ test.aux
    rw [heq, Game.advantage_self]

/-- Extract the first logged `unifFin 1` coin flip bit from party `1`'s write-once tape. -/
@[expose] def otpExtractCoin
    (rep : CorruptionReport (WriteOnceView Bool Bool Unit)) : Option Bool :=
  match rep.current.tape with
  | some (rec_ :: _) =>
    match rec_.coins with
    | ⟨1, k⟩ :: _ => some (decide (k.val = 0))
    | _ => none
  | _ => none

/-- `4`-query separating adaptive environment against `withWriteOnce .nonErasing`: initializes
party `1`, runs party `0` on input `false`, corrupts party `1`, checks `0 ∉ status`, and tests
whether party `1`'s leaked coin matches party `0`'s ciphertext bit. -/
@[expose] def otpSepEnv : AdaptiveEnvironment 2 Bool Bool
    (AdaptiveNetQ 2 Bool Unit) (AdaptiveNetR Bool Unit (WriteOnceView Bool Bool Unit)) :=
  fun _ _ => do
    let _ ← ProbOracleComp.query (Sum.inl (AdaptivePartyQ.party 1 false))
    let out₀ ← ProbOracleComp.query (Sum.inl (AdaptivePartyQ.party 0 false))
    let r₁ : AdaptiveNetR Bool Unit (WriteOnceView Bool Bool Unit) ←
      ProbOracleComp.query (Sum.inr (AdaptiveNetQ.corrupt 1))
    let cor : Finset (Fin 2) ← ProbOracleComp.query (Sum.inl (AdaptivePartyQ.status (In := Bool)))
    return match r₁, out₀ with
      | .corrupt (some rep₁), some c =>
          decide ((0 : Fin 2) ∉ cor) && (otpExtractCoin rep₁ == some c)
      | _, _ => false

/-- Concrete `AdaptiveTest` wrapping `otpSepEnv` with empty auxiliary input. -/
@[expose] def otpSepTest : AdaptiveTest 2 Bool Bool
    (AdaptiveNetQ 2 Bool Unit) (AdaptiveNetR Bool Unit (WriteOnceView Bool Bool Unit)) :=
  ⟨otpSepEnv, []⟩

/-- `otpSepTest` satisfies `AdaptiveEnvWithin κ qZ` whenever `4 ≤ qZ`. -/
theorem otpSepTest_within {κ qZ : ℕ} (hq : 4 ≤ qZ) : AdaptiveEnvWithin κ qZ otpSepTest := by
  dsimp only [AdaptiveEnvWithin, otpSepTest, otpSepEnv]
  refine ((OracleComp.IsCostBounded.query _).bind fun _ =>
    (OracleComp.IsCostBounded.query _).bind fun _ =>
    (OracleComp.IsCostBounded.query _).bind fun _ =>
    (OracleComp.IsCostBounded.query _).bind fun _ =>
    OracleComp.IsCostBounded.pure _ 0).mono hq

/-- Under `withWriteOnce .nonErasing` and the adaptive dummy adversary `(∅)`, `otpReal` triggers
`otpSepTest` with probability `1`. -/
theorem succProbability_otpSep_real_eq_one (κ : ℕ) :
    Game.succProbability (adaptiveWorld .adaptive (otpReal.withWriteOnce .nonErasing)
      (adaptiveDummyAdversary (fun _ => ∅) Unit Unit) otpSepTest κ) = 1 := by
  dsimp only [adaptiveWorld, otpSepTest, otpSepEnv]
  rw [adaptiveExec_dummyAdversary, Machine.eval_run_eq_bind_closeEval]
  let R := adaptiveRouter .adaptive (otpReal.withWriteOnce .nonErasing) κ ∅
  have hinit : R.init.eval =
      PMF.pure ⟨⟨(false, none), fun _ => []⟩, ∅, fun _ => [⟨(), some []⟩]⟩ := by
    simp [R, adaptiveRouter, AdaptiveProtocol.withWriteOnce, otpReal,
      AdaptiveProtocol.applyInitialCorruptions, List.finRange, ProbComp.eval_pure]
  rw [hinit]
  erw [PMF.pure_bind, Machine.closeEval_runFrom_query_bind, PMF.map_bind]
  have h1 : closeEval (R.handle (Sum.inl (AdaptivePartyQ.party 1 false)) |>.run
      ⟨⟨(false, none), fun _ => []⟩, ∅, fun _ => [⟨(), some []⟩]⟩) =
      (ProbComp.unifFin 1).eval.map fun k =>
        (some true, ⟨⟨(false, some (decide (k.val = 0))), fun j => if j = 1 then
          [{ input := false, output := some true, coins := [⟨1, k⟩], postView := () }]
          else []⟩, ∅, fun j => [⟨(), some []⟩, ⟨(), some (if j = 1 then
            [{ input := false, output := some true, coins := [⟨1, k⟩], postView := () }]
            else [])⟩]⟩) := by
    dsimp only [R, adaptiveRouter, AdaptiveProtocol.withWriteOnce, otpReal, recordCoins,
      AdaptiveProtocol.recordSnapshot, StateT.run]
    rw [map_eq_pure_bind, recordCoinsFrom_bind, recordCoinsFrom_sample_unifFin, bind_map_left]
    simp only [recordCoinsFrom_pure, ProbComp.eval_unifFin]
    rfl
  erw [h1, PMF.bind_map]
  have hbind : ((ProbComp.unifFin 1).eval.bind fun k : Fin 2 =>
      (closeEval (R.runFrom (ProbOracleComp.query (Sum.inl (AdaptivePartyQ.party 0 false)) >>=
        fun out₀ => ProbOracleComp.query (Sum.inr (AdaptiveNetQ.corrupt 1)) >>= fun r₁ =>
        ProbOracleComp.query (Sum.inl (AdaptivePartyQ.status (In := Bool))) >>=
        fun (cor : Finset (Fin 2)) => pure (match r₁, out₀ with
          | .corrupt (some rep₁), some c =>
              decide ((0 : Fin 2) ∉ cor) && (otpExtractCoin rep₁ == some c)
          | _, _ => false))
        ⟨⟨(false, some (decide (k.val = 0))), fun j => if j = 1 then
          [{ input := false, output := some true, coins := [⟨1, k⟩], postView := () }]
          else []⟩, ∅, fun j => [⟨(), some []⟩, ⟨(), some (if j = 1 then
            [{ input := false, output := some true, coins := [⟨1, k⟩], postView := () }]
            else [])⟩]⟩)).map Prod.fst) = PMF.pure true := by
    let k0 : Fin 2 := 0
    drop_uniform with k0
    uc_norm [R, adaptiveRouter, AdaptiveProtocol.withWriteOnce, otpReal, recordCoins,
      AdaptiveProtocol.recordSnapshot, StateT.run, Finset.notMem_empty, ↓reduceIte,
      recordCoinsFrom_pure, AdaptiveProtocol.corruptionReport, otpExtractCoin]
    simp
  exact Game.succProbability_eq_one_iff.mpr hbind

private theorem closeEval_otpIdeal_router_corrupt0 (κ : ℕ) (C₀ : Finset (Fin 2))
    {γ β : Type} (p : ProbOracleComp (adaptiveProtocolSpec 2 Bool Bool Unit Unit
      (WriteOnceView Bool Bool Unit)) γ)
    (a : (adaptiveRouter .adaptive (otpIdeal.withWriteOnce .nonErasing) κ C₀).State)
    (k : γ × (adaptiveRouter .adaptive (otpIdeal.withWriteOnce .nonErasing) κ C₀).State → PMF β)
    (b : β) (h0 : (0 : Fin 2) ∈ a.corrupted)
    (hk : ∀ y a', (0 : Fin 2) ∈ a'.corrupted → k (y, a') = PMF.pure b) :
    (closeEval ((adaptiveRouter .adaptive (otpIdeal.withWriteOnce .nonErasing) κ C₀).runFrom
        p a)).bind k = PMF.pure b := by
  refine Cslib.Probability.PMF.bind_eq_pure_of_forall_mem_support fun ⟨y, a'⟩ hy => hk y a' ?_
  exact (mem_support_closeEval_adaptiveRouter_withWriteOnce_tapePrefix .adaptive otpIdeal
    .nonErasing κ C₀ p a hy).2 h0

private theorem otpIdeal_hideZero_handle_step (κ : ℕ) (C₀ : Finset (Fin 2))
    {γ : Type} (wrap : Option Bool → γ) (i : Fin 2) (x : Bool)
    (a₁ a₂ : (adaptiveRouter .adaptive (otpIdeal.withWriteOnce .nonErasing) κ C₀).State)
    (k₁ k₂ : γ × (adaptiveRouter .adaptive (otpIdeal.withWriteOnce .nonErasing) κ C₀).State →
      PMF (Bool × Option Bool))
    (hcor : a₁.corrupted = a₂.corrupted) (hinn : a₁.inner.inner = a₂.inner.inner)
    (ht1 : a₁.inner.tapes 1 = a₂.inner.tapes 1) (htr1 : a₁.trace 1 = a₂.trace 1)
    (hk : ∀ out a₁' a₂', a₁'.corrupted = a₂'.corrupted → a₁'.inner.inner = a₂'.inner.inner →
      a₁'.inner.tapes 1 = a₂'.inner.tapes 1 → a₁'.trace 1 = a₂'.trace 1 →
      k₁ (wrap out, a₁') = k₂ (wrap out, a₂')) :
    (closeEval ((((otpIdeal.withWriteOnce .nonErasing).machine κ).handle (.inl (i, x))).run
        a₁.inner >>= fun ⟨out, s'⟩ => pure (wrap out,
          (otpIdeal.withWriteOnce .nonErasing).recordSnapshot κ s' a₁.corrupted a₁.trace))).bind
        k₁ =
      (closeEval ((((otpIdeal.withWriteOnce .nonErasing).machine κ).handle (.inl (i, x))).run
        a₂.inner >>= fun ⟨out, s'⟩ => pure (wrap out,
          (otpIdeal.withWriteOnce .nonErasing).recordSnapshot κ s' a₂.corrupted a₂.trace))).bind
        k₂ := by
  simp only [AdaptiveProtocol.withWriteOnce, StateT.run, AdaptiveProtocol.recordSnapshot, otpIdeal,
    recordCoins]
  rcases ha2 : a₂.inner.inner with ⟨_ | _, _ | _⟩ <;> fin_cases i <;>
    simp only [hinn, ha2, Bool.not_false, Bool.not_true, Bool.and_self, Bool.and_false,
      Bool.false_and, Bool.false_eq_true, ↓reduceIte, Fin.zero_eta, Fin.isValue, Fin.mk_one]
  all_goals
    first
    | (uc_norm [recordCoinsFrom_bind, recordCoinsFrom_sample_unifFin, recordCoinsFrom_pure]
       exact congrArg (PMF.bind _) (funext fun r => hk _ _ _ hcor rfl
         (by simp [ht1]) (by simp [htr1, ht1])))
    | (uc_norm [recordCoinsFrom_pure]
       exact hk _ _ _ hcor rfl (by simp [ht1]) (by simp [htr1, ht1]))

private theorem otpIdeal_hideZero_corrupt0 (κ : ℕ) (C₀ : Finset (Fin 2))
    {γ : Type}
    (cont : AdaptiveNetR Bool Unit (WriteOnceView Bool Bool Unit) →
      ProbOracleComp (adaptiveProtocolSpec 2 Bool Bool Unit Unit (WriteOnceView Bool Bool Unit)) γ)
    (a₁ a₂ : (adaptiveRouter .adaptive (otpIdeal.withWriteOnce .nonErasing) κ C₀).State)
    (k₁ k₂ : γ × (adaptiveRouter .adaptive (otpIdeal.withWriteOnce .nonErasing) κ C₀).State →
      PMF (Bool × Option Bool))
    (hk0₁ : ∀ y a', (0 : Fin 2) ∈ a'.corrupted → k₁ (y, a') = PMF.pure (false, none))
    (hk0₂ : ∀ y a', (0 : Fin 2) ∈ a'.corrupted → k₂ (y, a') = PMF.pure (false, none))
    (hcor : a₁.corrupted = a₂.corrupted) :
    ((closeEval (((adaptiveRouter .adaptive (otpIdeal.withWriteOnce .nonErasing) κ C₀).handle
        (.inr (.corrupt 0))).run a₁)).bind fun ⟨r, rs⟩ =>
        (closeEval ((adaptiveRouter .adaptive (otpIdeal.withWriteOnce .nonErasing) κ C₀).runFrom
          (cont r) rs)).bind k₁) =
      ((closeEval (((adaptiveRouter .adaptive (otpIdeal.withWriteOnce .nonErasing) κ C₀).handle
          (.inr (.corrupt 0))).run a₂)).bind fun ⟨r, rs⟩ =>
        (closeEval ((adaptiveRouter .adaptive (otpIdeal.withWriteOnce .nonErasing) κ C₀).runFrom
          (cont r) rs)).bind k₂) := by
  dsimp only [adaptiveRouter, StateT.run, AdaptiveProtocol.withWriteOnce, otpIdeal]
  by_cases h0 : (0 : Fin 2) ∈ a₁.corrupted <;>
    simp only [h0, hcor ▸ h0, ↓reduceIte, closeEval_pure, PMF.pure_bind]
  · exact (closeEval_otpIdeal_router_corrupt0 κ C₀ (cont _) a₁ k₁ _ h0 hk0₁).trans
      (closeEval_otpIdeal_router_corrupt0 κ C₀ (cont _) a₂ k₂ _ (hcor ▸ h0) hk0₂).symm
  · exact (closeEval_otpIdeal_router_corrupt0 κ C₀ (cont _) _ k₁ _
        (Finset.mem_insert_self 0 _) hk0₁).trans
      (closeEval_otpIdeal_router_corrupt0 κ C₀ (cont _) _ k₂ _
        (Finset.mem_insert_self 0 _) hk0₂).symm

private theorem otpIdeal_hideZero_corrupt1 (κ : ℕ) (C₀ : Finset (Fin 2))
    {γ : Type}
    (cont : AdaptiveNetR Bool Unit (WriteOnceView Bool Bool Unit) →
      ProbOracleComp (adaptiveProtocolSpec 2 Bool Bool Unit Unit (WriteOnceView Bool Bool Unit)) γ)
    (a₁ a₂ : (adaptiveRouter .adaptive (otpIdeal.withWriteOnce .nonErasing) κ C₀).State)
    (k₁ k₂ : γ × (adaptiveRouter .adaptive (otpIdeal.withWriteOnce .nonErasing) κ C₀).State →
      PMF (Bool × Option Bool))
    (hcor : a₁.corrupted = a₂.corrupted) (hinn : a₁.inner.inner = a₂.inner.inner)
    (ht1 : a₁.inner.tapes 1 = a₂.inner.tapes 1) (htr1 : a₁.trace 1 = a₂.trace 1)
    (ih : ∀ y a₁' a₂', a₁'.corrupted = a₂'.corrupted → a₁'.inner.inner = a₂'.inner.inner →
      a₁'.inner.tapes 1 = a₂'.inner.tapes 1 → a₁'.trace 1 = a₂'.trace 1 →
      (closeEval ((adaptiveRouter .adaptive (otpIdeal.withWriteOnce .nonErasing) κ C₀).runFrom
        (cont y) a₁')).bind k₁ =
      (closeEval ((adaptiveRouter .adaptive (otpIdeal.withWriteOnce .nonErasing) κ C₀).runFrom
        (cont y) a₂')).bind k₂) :
    ((closeEval (((adaptiveRouter .adaptive (otpIdeal.withWriteOnce .nonErasing) κ C₀).handle
        (.inr (.corrupt 1))).run a₁)).bind fun ⟨r, rs⟩ =>
        (closeEval ((adaptiveRouter .adaptive (otpIdeal.withWriteOnce .nonErasing) κ C₀).runFrom
          (cont r) rs)).bind k₁) =
      ((closeEval (((adaptiveRouter .adaptive (otpIdeal.withWriteOnce .nonErasing) κ C₀).handle
          (.inr (.corrupt 1))).run a₂)).bind fun ⟨r, rs⟩ =>
        (closeEval ((adaptiveRouter .adaptive (otpIdeal.withWriteOnce .nonErasing) κ C₀).runFrom
          (cont r) rs)).bind k₂) := by
  dsimp only [adaptiveRouter, StateT.run, AdaptiveProtocol.withWriteOnce, otpIdeal,
    AdaptiveProtocol.corruptionReport]
  by_cases h1 : (1 : Fin 2) ∈ a₁.corrupted <;>
    simp only [h1, hcor ▸ h1, ↓reduceIte, ht1, htr1, closeEval_pure, PMF.pure_bind]
  · exact ih _ a₁ a₂ hcor hinn ht1 htr1
  · exact ih _ _ _ (congrArg (insert 1) hcor) hinn ht1 (by simp [htr1])

private theorem closeEval_otpIdeal_router_hideZero (κ : ℕ) (C₀ : Finset (Fin 2))
    {γ : Type} (p : ProbOracleComp (adaptiveProtocolSpec 2 Bool Bool Unit Unit
      (WriteOnceView Bool Bool Unit)) γ)
    (a₁ a₂ : (adaptiveRouter .adaptive (otpIdeal.withWriteOnce .nonErasing) κ C₀).State)
    (k₁ k₂ : γ × (adaptiveRouter .adaptive (otpIdeal.withWriteOnce .nonErasing) κ C₀).State →
      PMF (Bool × Option Bool))
    (hk0₁ : ∀ y a', (0 : Fin 2) ∈ a'.corrupted → k₁ (y, a') = PMF.pure (false, none))
    (hk0₂ : ∀ y a', (0 : Fin 2) ∈ a'.corrupted → k₂ (y, a') = PMF.pure (false, none))
    (hcor : a₁.corrupted = a₂.corrupted) (hinn : a₁.inner.inner = a₂.inner.inner)
    (ht1 : a₁.inner.tapes 1 = a₂.inner.tapes 1) (htr1 : a₁.trace 1 = a₂.trace 1)
    (hk : ∀ y a₁' a₂', a₁'.corrupted = a₂'.corrupted → a₁'.inner.inner = a₂'.inner.inner →
      a₁'.inner.tapes 1 = a₂'.inner.tapes 1 → a₁'.trace 1 = a₂'.trace 1 →
      k₁ (y, a₁') = k₂ (y, a₂')) :
    (closeEval ((adaptiveRouter .adaptive (otpIdeal.withWriteOnce .nonErasing) κ C₀).runFrom
        p a₁)).bind k₁ =
      (closeEval ((adaptiveRouter .adaptive (otpIdeal.withWriteOnce .nonErasing) κ C₀).runFrom
        p a₂)).bind k₂ := by
  induction p using OracleComp.induction generalizing a₁ a₂ k₁ k₂ with
  | pure y =>
    uc_norm
    exact hk y a₁ a₂ hcor hinn ht1 htr1
  | query_bind q cont ih =>
    rcases q with k | q'
    · erw [PFunctor.FreeM.bind_eq_bind, Machine.runFrom_bind, closeEval_bind, PMF.bind_bind,
        Machine.runFrom_query_inl, closeEval_map, closeEval_sample, PMF.bind_map]
      conv_rhs =>
        erw [Machine.runFrom_bind, closeEval_bind, PMF.bind_bind,
          Machine.runFrom_query_inl, closeEval_map, closeEval_sample, PMF.bind_map]
      exact congrArg (PMF.bind _) (funext fun r =>
        ih r a₁ a₂ k₁ k₂ hk0₁ hk0₂ hcor hinn ht1 htr1 hk)
    · erw [PFunctor.FreeM.bind_eq_bind, Machine.runFrom_bind, closeEval_bind, PMF.bind_bind,
        Machine.runFrom_query]
      conv_rhs =>
        erw [Machine.runFrom_bind, closeEval_bind, PMF.bind_bind, Machine.runFrom_query]
      rcases q' with (⟨i, x⟩ | _) | (⟨i, x⟩ | i | _)
      · dsimp only [adaptiveRouter, StateT.run]
        by_cases hi : i ∈ a₁.corrupted <;>
          simp only [hi, hcor ▸ hi, ↓reduceIte, closeEval_pure, PMF.pure_bind]
        · exact ih none a₁ a₂ k₁ k₂ hk0₁ hk0₂ hcor hinn ht1 htr1 hk
        · exact otpIdeal_hideZero_handle_step κ C₀ id i x a₁ a₂ _ _ hcor hinn ht1 htr1
            fun out a₁' a₂' h₁ h₂ h₃ h₄ => ih out a₁' a₂' k₁ k₂ hk0₁ hk0₂ h₁ h₂ h₃ h₄ hk
      · dsimp only [adaptiveRouter, StateT.run]
        erw [closeEval_pure, PMF.pure_bind, closeEval_pure, PMF.pure_bind, hcor]
        exact ih a₂.corrupted a₁ a₂ k₁ k₂ hk0₁ hk0₂ hcor hinn ht1 htr1 hk
      · dsimp only [adaptiveRouter, StateT.run]
        by_cases hi : i ∈ a₁.corrupted <;>
          simp only [hi, hcor ▸ hi, ↓reduceIte, closeEval_pure, PMF.pure_bind]
        · exact otpIdeal_hideZero_handle_step κ C₀ AdaptiveNetR.party i x a₁ a₂ _ _ hcor
            hinn ht1 htr1
            fun out a₁' a₂' h₁ h₂ h₃ h₄ => ih (.party out) a₁' a₂' k₁ k₂ hk0₁ hk0₂ h₁ h₂ h₃ h₄ hk
        · exact ih (.party none) a₁ a₂ k₁ k₂ hk0₁ hk0₂ hcor hinn ht1 htr1 hk
      · fin_cases i
        · exact otpIdeal_hideZero_corrupt0 κ C₀ cont a₁ a₂ k₁ k₂ hk0₁ hk0₂ hcor
        · exact otpIdeal_hideZero_corrupt1 κ C₀ cont a₁ a₂ k₁ k₂ hcor hinn ht1 htr1
            fun y a₁' a₂' h₁ h₂ h₃ h₄ => ih y a₁' a₂' k₁ k₂ hk0₁ hk0₂ h₁ h₂ h₃ h₄ hk
      · dsimp only [adaptiveRouter, StateT.run, AdaptiveProtocol.withWriteOnce, otpIdeal,
          AdaptiveProtocol.recordSnapshot]
        erw [pure_bind, closeEval_pure, PMF.pure_bind, pure_bind, closeEval_pure, PMF.pure_bind]
        exact ih (.net ()) _ _ k₁ k₂ hk0₁ hk0₂ hcor hinn ht1 (by simp [htr1, ht1]) hk

private noncomputable def otpSepIdealSuffix (κ : ℕ)
    (S : AdaptiveAdversary 2 Bool Bool Unit Unit (WriteOnceView Bool Bool Unit)
      (AdaptiveNetQ 2 Bool Unit) (AdaptiveNetR Bool Unit (WriteOnceView Bool Bool Unit)))
    (st : (adaptiveExecMachine .adaptive (otpIdeal.withWriteOnce .nonErasing) S κ).State) :
    PMF (Bool × Option Bool) :=
  (closeEval ((adaptiveExecMachine .adaptive (otpIdeal.withWriteOnce .nonErasing) S κ).runFrom
    (do
      let r₁ : AdaptiveNetR Bool Unit (WriteOnceView Bool Bool Unit) ←
        ProbOracleComp.query (Sum.inr (AdaptiveNetQ.corrupt 1))
      let cor : Finset (Fin 2) ←
        ProbOracleComp.query (Sum.inl (AdaptivePartyQ.status (In := Bool)))
      return (decide ((0 : Fin 2) ∉ cor),
        if (0 : Fin 2) ∉ cor then
          match r₁ with
          | .corrupt (some rep₁) => otpExtractCoin rep₁
          | _ => none
        else none)) st)).map Prod.fst

private theorem otpSepEnv_suffix_eq (κ : ℕ)
    (S : AdaptiveAdversary 2 Bool Bool Unit Unit (WriteOnceView Bool Bool Unit)
      (AdaptiveNetQ 2 Bool Unit) (AdaptiveNetR Bool Unit (WriteOnceView Bool Bool Unit)))
    (st : (adaptiveExecMachine .adaptive (otpIdeal.withWriteOnce .nonErasing) S κ).State)
    (c : Bool) :
    PMF.map Prod.fst (closeEval ((adaptiveExecMachine .adaptive
        (otpIdeal.withWriteOnce .nonErasing) S κ).runFrom (do
          let r₁ : AdaptiveNetR Bool Unit (WriteOnceView Bool Bool Unit) ←
            ProbOracleComp.query (Sum.inr (AdaptiveNetQ.corrupt 1))
          let cor : Finset (Fin 2) ←
            ProbOracleComp.query (Sum.inl (AdaptivePartyQ.status (In := Bool)))
          return match r₁, some c with
            | .corrupt (some rep₁), some b =>
                decide ((0 : Fin 2) ∉ cor) && (otpExtractCoin rep₁ == some b)
            | _, _ => false) st)) =
      (otpSepIdealSuffix κ S st).map fun p => p.1 && (p.2 == some c) := by
  dsimp only [otpSepIdealSuffix]
  rw [PMF.map_comp]
  erw [Machine.closeEval_runFrom_query_bind, PMF.map_bind]
  conv_rhs =>
    erw [Machine.closeEval_runFrom_query_bind, PMF.map_bind]
  refine congrArg (PMF.bind _) (funext fun ⟨r₁, st'⟩ => ?_)
  erw [Machine.closeEval_runFrom_query_bind, PMF.map_bind]
  conv_rhs =>
    erw [Machine.closeEval_runFrom_query_bind, PMF.map_bind]
  erw [adaptiveExecMachine_handle_inl_status]
  erw [PMF.pure_bind, Machine.runFrom_pure, closeEval_pure, PMF.pure_map]
  conv_rhs => erw [PMF.pure_bind, Machine.runFrom_pure, closeEval_pure, PMF.pure_map]
  rcases r₁ with _ | (_ | rep₁) | _ <;> by_cases h0 : (0 : Fin 2) ∈ st'.2.corrupted <;> simp [h0]

private theorem otpSepIdealSuffix_eq_router (κ : ℕ)
    (S : AdaptiveAdversary 2 Bool Bool Unit Unit (WriteOnceView Bool Bool Unit)
      (AdaptiveNetQ 2 Bool Unit) (AdaptiveNetR Bool Unit (WriteOnceView Bool Bool Unit)))
    (sS : (liftAdaptiveAdversary (S.machine κ)).State)
    (rs : (adaptiveRouter .adaptive (otpIdeal.withWriteOnce .nonErasing) κ (S.initial κ)).State) :
    otpSepIdealSuffix κ S (sS, rs) =
      (closeEval ((adaptiveRouter .adaptive (otpIdeal.withWriteOnce .nonErasing) κ
        (S.initial κ)).runFrom (liftAdaptiveNet (((S.machine κ).handle (.corrupt 1)).run sS))
        rs)).bind fun ⟨⟨r₁, _⟩, rs'⟩ => PMF.pure (decide ((0 : Fin 2) ∉ rs'.corrupted),
          if (0 : Fin 2) ∉ rs'.corrupted then
            match r₁ with | .corrupt (some rep₁) => otpExtractCoin rep₁ | _ => none
          else none) := by
  dsimp only [otpSepIdealSuffix]
  erw [Machine.closeEval_runFrom_query_bind, PMF.map_bind]
  erw [Machine.closeEval_comp_handle, PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun ⟨⟨r₁, sS'⟩, rs'⟩ => ?_)
  dsimp only [Function.comp_apply, Equiv.prodAssoc_apply]
  change (closeEval ((adaptiveExecMachine .adaptive (otpIdeal.withWriteOnce .nonErasing)
    S κ).runFrom (ProbOracleComp.query (Sum.inl (AdaptivePartyQ.status (In := Bool))) >>=
      fun (cor : Finset (Fin 2)) => pure (decide ((0 : Fin 2) ∉ cor),
        if (0 : Fin 2) ∉ cor then match r₁ with
          | .corrupt (some rep₁) => otpExtractCoin rep₁ | _ => none
        else none)) (sS', rs'))).map Prod.fst = _
  erw [Machine.closeEval_runFrom_query_bind, PMF.map_bind]
  erw [adaptiveExecMachine_handle_inl_status]
  erw [PMF.pure_bind, Machine.runFrom_pure, closeEval_pure, PMF.pure_map]
  rfl

private theorem otpIdeal_hideZero_suffix (κ : ℕ)
    (S : AdaptiveAdversary 2 Bool Bool Unit Unit (WriteOnceView Bool Bool Unit)
      (AdaptiveNetQ 2 Bool Unit) (AdaptiveNetR Bool Unit (WriteOnceView Bool Bool Unit)))
    (sS : (liftAdaptiveAdversary (S.machine κ)).State)
    (rs₁ rs₂ :
      (adaptiveRouter .adaptive (otpIdeal.withWriteOnce .nonErasing) κ (S.initial κ)).State)
    (hcor : rs₁.corrupted = rs₂.corrupted) (hinn : rs₁.inner.inner = rs₂.inner.inner)
    (ht1 : rs₁.inner.tapes 1 = rs₂.inner.tapes 1) (htr1 : rs₁.trace 1 = rs₂.trace 1) :
    otpSepIdealSuffix κ S (sS, rs₁) = otpSepIdealSuffix κ S (sS, rs₂) := by
  rw [otpSepIdealSuffix_eq_router κ S sS rs₁, otpSepIdealSuffix_eq_router κ S sS rs₂]
  exact closeEval_otpIdeal_router_hideZero κ (S.initial κ) _ rs₁ rs₂ _ _
    (fun _ _ h0 => by simp [h0]) (fun _ _ h0 => by simp [h0]) hcor hinn ht1 htr1
    fun _ _ _ hcor' _ _ _ => by simp [hcor']

private theorem succProbability_unifBit_guess (good : Bool) (guess : Option Bool) :
    Game.succProbability (unifBit.map fun c => good && (guess == some c)) ≤ 1 / 2 := by
  cases good
  · simp [Game.succProbability]
  · cases guess with
    | none => simp [Game.succProbability]
    | some g =>
      have hhalf : Game.succProbability unifBit = 1 / 2 := by
        have h : unifBit true = 2⁻¹ := by
          simp only [unifBit, PMF.map_apply, ProbComp.eval_unifFin, PMF.uniformOfFintype_apply,
            Fintype.card_fin, tsum_fintype]
          simp
        rw [Game.succProbability_eq_iff_apply_true_eq, h]
        norm_num
      rw [show (fun c => true && (some g == some c)) = if g then id else xor true from
        funext fun c => by cases g <;> cases c <;> rfl]
      cases g <;> simp [PMF.map_id, unifBit_map_xor, hhalf]

private theorem succProbability_otpSep_ideal_none (κ : ℕ)
    (S : AdaptiveAdversary 2 Bool Bool Unit Unit (WriteOnceView Bool Bool Unit)
      (AdaptiveNetQ 2 Bool Unit) (AdaptiveNetR Bool Unit (WriteOnceView Bool Bool Unit)))
    (st : (adaptiveExecMachine .adaptive (otpIdeal.withWriteOnce .nonErasing) S κ).State) :
    Game.succProbability ((closeEval ((adaptiveExecMachine .adaptive
        (otpIdeal.withWriteOnce .nonErasing) S κ).runFrom (do
          let r₁ : AdaptiveNetR Bool Unit (WriteOnceView Bool Bool Unit) ←
            ProbOracleComp.query (Sum.inr (AdaptiveNetQ.corrupt 1))
          let cor : Finset (Fin 2) ←
            ProbOracleComp.query (Sum.inl (AdaptivePartyQ.status (In := Bool)))
          return match r₁, (none : Option Bool) with
            | .corrupt (some rep₁), some c =>
                decide ((0 : Fin 2) ∉ cor) && (otpExtractCoin rep₁ == some c)
            | _, _ => false) st)).map Prod.fst) ≤ 1 / 2 := by
  erw [Machine.closeEval_runFrom_query_bind, PMF.map_bind]
  refine le_of_eq_of_le (congrArg Game.succProbability
    (Cslib.Probability.PMF.bind_eq_pure_of_forall_mem_support (b := false)
      fun ⟨r₁, st'⟩ _ => ?_)) ?_
  · erw [Machine.closeEval_runFrom_query_bind, PMF.map_bind]
    erw [adaptiveExecMachine_handle_inl_status]
    erw [PMF.pure_bind, Machine.runFrom_pure, closeEval_pure, PMF.pure_map]
    rcases r₁ with _ | (_ | rep₁) | _ <;> rfl
  · simp [Game.succProbability]

private theorem succProbability_otpSep_ideal_from (κ : ℕ)
    (S : AdaptiveAdversary 2 Bool Bool Unit Unit (WriteOnceView Bool Bool Unit)
      (AdaptiveNetQ 2 Bool Unit) (AdaptiveNetR Bool Unit (WriteOnceView Bool Bool Unit)))
    (sS : (liftAdaptiveAdversary (S.machine κ)).State)
    (rs₁ : (adaptiveRouter .adaptive (otpIdeal.withWriteOnce .nonErasing) κ (S.initial κ)).State) :
    Game.succProbability ((closeEval ((adaptiveExecMachine .adaptive
        (otpIdeal.withWriteOnce .nonErasing) S κ).runFrom (do
          let out₀ ← ProbOracleComp.query (Sum.inl (AdaptivePartyQ.party 0 false))
          let r₁ : AdaptiveNetR Bool Unit (WriteOnceView Bool Bool Unit) ←
            ProbOracleComp.query (Sum.inr (AdaptiveNetQ.corrupt 1))
          let cor : Finset (Fin 2) ←
            ProbOracleComp.query (Sum.inl (AdaptivePartyQ.status (In := Bool)))
          return match r₁, out₀ with
            | .corrupt (some rep₁), some c =>
                decide ((0 : Fin 2) ∉ cor) && (otpExtractCoin rep₁ == some c)
            | _, _ => false) (sS, rs₁))).map Prod.fst) ≤ 1 / 2 := by
  erw [Machine.closeEval_runFrom_query_bind, PMF.map_bind]
  erw [adaptiveExecMachine_handle_inl_party]
  by_cases h0 : (0 : Fin 2) ∈ rs₁.corrupted <;> simp only [h0, ↓reduceIte]
  · erw [closeEval_pure, PMF.pure_bind]
    exact succProbability_otpSep_ideal_none κ S (sS, rs₁)
  · dsimp only [AdaptiveProtocol.withWriteOnce, otpIdeal, recordCoins,
      AdaptiveProtocol.recordSnapshot, StateT.run]
    by_cases hst : rs₁.inner.inner = (false, true)
    · rw [hst]
      simp only [Bool.not_false, Bool.and_self, ↓reduceIte, recordCoinsFrom_bind,
        recordCoinsFrom_sample_unifFin, recordCoinsFrom_pure, map_eq_pure_bind, bind_assoc,
        pure_bind]
      erw [closeEval_bind, closeEval_sample, PMF.bind_bind]
      let st₂ : (adaptiveExecMachine .adaptive (otpIdeal.withWriteOnce .nonErasing) S κ).State :=
        (sS, ⟨⟨(true, false), rs₁.inner.tapes⟩, rs₁.corrupted,
          fun j => rs₁.trace j ++ [⟨(), some (rs₁.inner.tapes j)⟩]⟩)
      refine le_trans (le_of_eq (congrArg Game.succProbability
        (congrArg (PMF.bind (ProbComp.unifFin 1).eval)
          (funext (g := fun k : Fin 2 =>
            (otpSepIdealSuffix κ S st₂).map fun p =>
              p.1 && (p.2 == some (decide (k.val = 0)))) fun k => ?_)))) ?_
      · erw [closeEval_pure, PMF.pure_bind]
        dsimp only
        erw [otpSepEnv_suffix_eq]
        refine congrArg (PMF.map fun p => p.1 && (p.2 == some (decide (k.val = 0))))
          (otpIdeal_hideZero_suffix κ S sS _ st₂.2 ?_ ?_ ?_ ?_) <;> rfl
      · have hcomm : ((ProbComp.unifFin 1).eval.bind fun k : Fin 2 =>
            (otpSepIdealSuffix κ S st₂).map fun p => p.1 && (p.2 == some (decide (k.val = 0)))) =
            (otpSepIdealSuffix κ S st₂).bind fun p =>
              unifBit.map fun b => p.1 && (p.2 == some b) := by
          simp only [unifBit, PMF.map, Function.comp_def]
          pmf_swap
        rw [hcomm, ← Game.advantage_pure_false,
          ← PMF.bind_const (otpSepIdealSuffix κ S st₂) (PMF.pure false)]
        refine Game.advantage_bind_le_nnreal _ _ (fun _ => PMF.pure false) fun ⟨good, guess⟩ =>
          by rw [Game.advantage_pure_false]; exact succProbability_unifBit_guess good guess
    · have hfalse : (!rs₁.inner.inner.1 && rs₁.inner.inner.2) = false := by
        cases h1 : rs₁.inner.inner.1 <;> cases h2 : rs₁.inner.inner.2 <;>
          first | exact absurd (Prod.ext h1 h2) hst | rfl
      simp only [hfalse, Bool.false_eq_true, ↓reduceIte, recordCoinsFrom_pure]
      erw [closeEval_pure, PMF.pure_bind]
      exact succProbability_otpSep_ideal_none κ S _

/-- Against `otpIdeal.withWriteOnce .nonErasing`, EVERY simulator `S` (even computationally
unbounded) has success probability at most `1 / 2` on `otpSepTest`. -/
theorem succProbability_otpSep_ideal_le_half (κ : ℕ)
    (S : AdaptiveAdversary 2 Bool Bool Unit Unit (WriteOnceView Bool Bool Unit)
      (AdaptiveNetQ 2 Bool Unit) (AdaptiveNetR Bool Unit (WriteOnceView Bool Bool Unit))) :
    Game.succProbability (adaptiveWorld .adaptive (otpIdeal.withWriteOnce .nonErasing)
      S otpSepTest κ) ≤ 1 / 2 := by
  dsimp only [adaptiveWorld, adaptiveExec, otpSepTest, otpSepEnv]
  rw [Machine.eval_run_eq_bind_closeEval, ← Game.advantage_pure_false,
    ← PMF.bind_const _ (PMF.pure false)]
  refine Game.advantage_bind_le_nnreal _ _ (fun _ => PMF.pure false) fun ⟨sS, rs₀⟩ => ?_
  rw [Game.advantage_pure_false]
  erw [Machine.closeEval_runFrom_query_bind, PMF.map_bind]
  erw [adaptiveExecMachine_handle_inl_party]
  by_cases h1 : (1 : Fin 2) ∈ rs₀.corrupted <;> simp only [h1, ↓reduceIte]
  · erw [closeEval_pure, PMF.pure_bind]
    exact succProbability_otpSep_ideal_from κ S sS rs₀
  · dsimp only [AdaptiveProtocol.withWriteOnce, otpIdeal, recordCoins,
      AdaptiveProtocol.recordSnapshot, StateT.run]
    by_cases hcond : (!rs₀.inner.inner.1 && !rs₀.inner.inner.2) = true <;>
      · simp only [hcond, ↓reduceIte, recordCoinsFrom_pure]
        erw [closeEval_pure, PMF.pure_bind]
        exact succProbability_otpSep_ideal_from κ S sS _

/-- Exact `≥ 1 / 2` distinguishing advantage separating `otpReal.withWriteOnce .nonErasing` from
`otpIdeal.withWriteOnce .nonErasing` against every simulator `S` in `4` oracle calls. -/
theorem advantage_otpSep_ge_half (κ : ℕ)
    (S : AdaptiveAdversary 2 Bool Bool Unit Unit (WriteOnceView Bool Bool Unit)
      (AdaptiveNetQ 2 Bool Unit) (AdaptiveNetR Bool Unit (WriteOnceView Bool Bool Unit))) :
    1 / 2 ≤ Game.advantage
      (adaptiveWorld .adaptive (otpReal.withWriteOnce .nonErasing)
        (adaptiveDummyAdversary (fun _ => ∅) Unit Unit) otpSepTest κ)
      (adaptiveWorld .adaptive (otpIdeal.withWriteOnce .nonErasing) S otpSepTest κ) := by
  have h1 := succProbability_otpSep_real_eq_one κ
  have h2 := succProbability_otpSep_ideal_le_half κ S
  rw [← NNReal.coe_le_coe, Game.coe_advantage, h1, NNReal.coe_one]
  have h2R : (Game.succProbability (adaptiveWorld .adaptive
      (otpIdeal.withWriteOnce .nonErasing) S otpSepTest κ) : ℝ) ≤ 1 / 2 := by
    simpa using NNReal.coe_le_coe.mpr h2
  rw [abs_of_nonneg (by linarith)]
  simp only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
  linarith

end CoinExposureSeparation

end Cslib.Crypto.Protocols.UC
