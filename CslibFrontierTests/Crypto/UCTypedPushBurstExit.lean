/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (test)

import CslibFrontier.Crypto.Protocols.UC.TypedPush.BurstExit

/-!
# Behavioral tests for `UC.TypedPush.BurstExit`

Exercises `CascadeSpec`, `PushComponent.CascadeBounded`, `SubWiring`, `SubCompState`, `SubToken`,
`SubExitsWithin`, `SubReactiveWiring`, `rankBudget`, `reactiveBurstFuel`, and
`subExitsWithin_of_subReactiveWiring` on concrete subsystems:

1. **Two-node `outer → inner` subsystem (`PairRole`)**:
   - Proves `oneSubCallComp.CascadeBounded callSpec 1`, traces a 5-activation (`4` internal
     `.toNode` hops + `.toEnv` exit) `SubExitsWithin` burst through `SubExitsWithin.step`
     verifying the restored `cs.node .outer = false ∧ cs.halted = ∅` postcondition, and verifies
     `subExitsWithin_of_subReactiveWiring` at exact `reactiveBurstFuel = 5`.
2. **Three-rank `caller → middle → leaf` subsystem (`TriSubRole`)**:
   - Verifies `SubReactiveWiring`, `rankBudget = 1` at ranks `1, 2`, and exact
     `reactiveBurstFuel = 13`.
3. **Halted-node early exit (`SubExitsWithin.of_mem_halted` & `.halt`)**:
   - Exercises `.halt` inserting a subsystem component into `halted` and
     `SubExitsWithin.of_mem_halted` exiting in `1` activation on subsequent delivery.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.UCTypedPushBurstExit

open Cslib
open Cslib.Crypto.Protocols.UC.TypedPush

/-! ### Shared port signatures and components -/

private abbrev unitBoolSig : PortSig where
  InPort := Unit
  inMsg _ := Bool
  OutPort := Unit
  outMsg _ := Bool

private abbrev callPortSig : PortSig where
  InPort := Bool
  inMsg _ := Bool
  OutPort := Bool
  outMsg _ := Bool

private def callSpec : CascadeSpec callPortSig where
  isReplyIn := id
  isCallOut := id

private def oneSubCallComp : PushComponent callPortSig :=
  PushComponent.ofPure Bool false fun inp s =>
    match inp.1, s with
    | false, _ => (.emit true inp.2, false)
    | true, false => (.emit true (!inp.2), true)
    | true, true => (.emit false inp.2, false)

private theorem oneSubCallComp_cascadeBounded : oneSubCallComp.CascadeBounded callSpec 1 := by
  refine ⟨fun k s => s = false → 1 ≤ k, fun _ h0 => ?_, ?_⟩
  · simp only [oneSubCallComp, PushComponent.ofPure, ProbComp.eval_pure] at h0
    have hEq := (PMF.mem_support_pure_iff _ _).mp h0
    subst hEq
    exact fun _ => le_rfl
  · intro k s inp out s' hI hmem
    simp only [oneSubCallComp, PushComponent.ofPure, ProbComp.eval_pure] at hmem
    rcases inp with ⟨p, b⟩
    cases p with
    | false =>
      rcases (PMF.mem_support_pure_iff _ _).mp hmem with ⟨rfl, rfl⟩
      simp only [callSpec, id_eq, Bool.false_eq_true, ↓reduceIte]
      exact fun _ => le_rfl
    | true =>
      cases s with
      | false =>
        rcases (PMF.mem_support_pure_iff _ _).mp hmem with ⟨rfl, rfl⟩
        simp only [callSpec, id_eq, ↓reduceIte]
        exact ⟨hI rfl, fun h => by cases h⟩
      | true =>
        rcases (PMF.mem_support_pure_iff _ _).mp hmem with ⟨rfl, rfl⟩
        simp only [callSpec, id_eq, Bool.false_eq_true, ↓reduceIte]
        exact fun _ => le_rfl

private def triLeafComp : PushComponent callPortSig :=
  PushComponent.stateless fun ⟨_, b⟩ => .emit false b

/-! ### 1. Two-node `outer → inner` subsystem (`PairRole`) -/

private inductive PairRole : Type where
  | outer
  | inner
  deriving DecidableEq

private instance : Fintype PairRole :=
  ⟨{.outer, .inner}, fun x => by
    cases x
    · exact Finset.mem_insert.mpr (Or.inl rfl)
    · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr rfl))⟩

private def pairSubWiring : SubWiring unitBoolSig (fun _ : PairRole => callPortSig) where
  fromSub
    | .outer, true => .toNode .inner false rfl
    | .outer, false => .toEnv () rfl
    | .inner, _ => .toNode .outer true rfl

private def pairSubComp : PairRole → PushComponent callPortSig
  | .outer => oneSubCallComp
  | .inner => triLeafComp

-- Concrete 5-activation (`4` internal `.toNode` hops + exit) `SubExitsWithin` trace showing `outer`
-- starts `false`, forwards `b` through `inner`, flips `!b` through `inner`, and exits with
-- `outer` reset to `false`.
example (b : Bool) :
    let cs₀ : SubCompState pairSubComp := ⟨fun | .outer => false | .inner => (), ∅⟩
    SubExitsWithin pairSubComp pairSubWiring (fun cs => cs.node .outer = false ∧ cs.halted = ∅) 5
      ⟨.outer, ⟨false, b⟩⟩ cs₀ := by
  intro cs₀
  refine SubExitsWithin.step (Finset.notMem_empty _) fun out₁ s₁ h₁ => ?_
  simp only [pairSubComp, oneSubCallComp, PushComponent.ofPure, ProbComp.eval_pure] at h₁
  rcases (PMF.mem_support_pure_iff _ _).mp h₁ with ⟨rfl, rfl⟩
  refine SubExitsWithin.step (Finset.notMem_empty _) fun out₂ s₂ h₂ => ?_
  simp only [pairSubComp, triLeafComp, PushComponent.stateless, PushComponent.ofPure,
    ProbComp.eval_pure] at h₂
  rcases (PMF.mem_support_pure_iff _ _).mp h₂ with ⟨rfl, rfl⟩
  refine SubExitsWithin.step (Finset.notMem_empty _) fun out₃ s₃ h₃ => ?_
  simp only [pairSubComp, oneSubCallComp, PushComponent.ofPure, ProbComp.eval_pure] at h₃
  rcases (PMF.mem_support_pure_iff _ _).mp h₃ with ⟨rfl, rfl⟩
  refine SubExitsWithin.step (Finset.notMem_empty _) fun out₄ s₄ h₄ => ?_
  simp only [pairSubComp, triLeafComp, PushComponent.stateless, PushComponent.ofPure,
    ProbComp.eval_pure] at h₄
  rcases (PMF.mem_support_pure_iff _ _).mp h₄ with ⟨rfl, rfl⟩
  refine SubExitsWithin.step (Finset.notMem_empty _) fun out₅ s₅ h₅ => ?_
  simp only [pairSubComp, oneSubCallComp, PushComponent.ofPure, ProbComp.eval_pure] at h₅
  rcases (PMF.mem_support_pure_iff _ _).mp h₅ with ⟨rfl, rfl⟩
  exact ⟨rfl, rfl⟩

-- Automatic `subExitsWithin_of_subReactiveWiring` on `pairSubComp`/`pairSubWiring` produces an
-- initial exit invariant at exact `reactiveBurstFuel = 5`.
example :
    ∃ Inv : SubCompState pairSubComp → Prop,
      Inv ⟨fun | .outer => false | .inner => (), ∅⟩ ∧
      ∀ b cs, Inv cs →
        SubExitsWithin pairSubComp pairSubWiring Inv 5 ⟨.outer, ⟨false, b⟩⟩ cs := by
  let rank : PairRole → ℕ
    | .inner => 0
    | .outer => 1
  have hW : SubReactiveWiring pairSubWiring
      (fun | .outer => callSpec | .inner => leafCascadeSpec callPortSig) rank := by
    intro r p
    cases r with
    | outer =>
      cases p with
      | false => exact trivial
      | true =>
        dsimp only [pairSubWiring, callSpec, leafCascadeSpec, rank]
        exact ⟨Nat.zero_lt_one, rfl⟩
    | inner =>
      dsimp only [pairSubWiring, callSpec, leafCascadeSpec, rank]
      exact ⟨Nat.zero_lt_one, rfl⟩
  obtain ⟨Inv, hInit, hExit⟩ := subExitsWithin_of_subReactiveWiring pairSubComp pairSubWiring
    (fun | .outer => callSpec | .inner => leafCascadeSpec callPortSig) rank rank 1
    (by rintro (_ | _) <;> decide)
    (by rintro (_ | _)
        · exact oneSubCallComp_cascadeBounded
        · exact PushComponent.cascadeBounded_leaf _)
    hW
  have h1 : rankBudget rank rank 1 = 1 := by
    change ∑ i ∈ ({PairRole.outer, PairRole.inner} : Finset PairRole),
      (if rank i = 1 then rank i else 0) = 1
    rw [Finset.sum_pair (by decide)]
    rfl
  have h5 : reactiveBurstFuel rank rank 1 = 5 :=
    congrArg (fun k => (1 + 1) * (k + 1) + 1) h1
  refine ⟨Inv, hInit _ ?_, fun b cs hcs => ?_⟩
  · rintro (_ | _)
    · dsimp only [pairSubComp, oneSubCallComp, PushComponent.ofPure]
      rw [ProbComp.eval_pure]
      exact (PMF.mem_support_pure_iff _ _).mpr rfl
    · dsimp only [pairSubComp, triLeafComp, PushComponent.stateless, PushComponent.ofPure]
      rw [ProbComp.eval_pure]
      exact (PMF.mem_support_pure_iff _ _).mpr rfl
  · rw [← h5]
    exact hExit ⟨.outer, ⟨false, b⟩⟩ cs hcs

/-! ### 2. Three-rank `caller → middle → leaf` rank-budget computation (`TriSubRole`) -/

private inductive TriSubRole : Type where
  | caller
  | middle
  | leaf
  deriving DecidableEq

private instance : Fintype TriSubRole :=
  ⟨{.caller, .middle, .leaf}, fun x => by
    cases x
    · exact Finset.mem_insert.mpr (Or.inl rfl)
    · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inl rfl)))
    · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr
        (Or.inr (Finset.mem_singleton.mpr rfl))))⟩

private def triSubWiring : SubWiring unitBoolSig (fun _ : TriSubRole => callPortSig) where
  fromSub
    | .caller, true => .toNode .middle false rfl
    | .caller, false => .toEnv () rfl
    | .middle, true => .toNode .leaf false rfl
    | .middle, false => .toNode .caller true rfl
    | .leaf, _ => .toNode .middle true rfl

-- Exact 3-rank `SubReactiveWiring`, `rankBudget = 1` at ranks `1, 2`, and `reactiveBurstFuel = 13`.
example :
    let specs : TriSubRole → CascadeSpec callPortSig
      | .caller => callSpec
      | .middle => callSpec
      | .leaf => leafCascadeSpec callPortSig
    let rank : TriSubRole → ℕ
      | .leaf => 0
      | .middle => 1
      | .caller => 2
    let budgets : TriSubRole → ℕ
      | .leaf => 0
      | .middle => 1
      | .caller => 1
    SubReactiveWiring triSubWiring specs rank ∧
    rankBudget rank budgets 1 = 1 ∧
    rankBudget rank budgets 2 = 1 ∧
    reactiveBurstFuel rank budgets 2 = 13 := by
  intro specs rank budgets
  have hW : SubReactiveWiring triSubWiring specs rank := by
    intro r p
    cases r with
    | caller =>
      cases p with
      | false => exact trivial
      | true =>
        dsimp only [triSubWiring, specs, rank, callSpec]
        exact ⟨Nat.one_lt_two, rfl⟩
    | middle =>
      cases p with
      | false =>
        dsimp only [triSubWiring, specs, rank, callSpec]
        exact ⟨Nat.one_lt_two, rfl⟩
      | true =>
        dsimp only [triSubWiring, specs, rank, callSpec, leafCascadeSpec]
        exact ⟨Nat.zero_lt_one, rfl⟩
    | leaf =>
      dsimp only [triSubWiring, specs, rank, callSpec, leafCascadeSpec]
      exact ⟨Nat.zero_lt_one, rfl⟩
  have hne : TriSubRole.caller ∉ ({TriSubRole.middle, TriSubRole.leaf} : Finset TriSubRole) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    decide
  have hb1 : rankBudget rank budgets 1 = 1 := by
    change ∑ i ∈ ({TriSubRole.caller, TriSubRole.middle, TriSubRole.leaf} : Finset TriSubRole),
      (if rank i = 1 then budgets i else 0) = 1
    rw [Finset.sum_insert hne, Finset.sum_pair (by decide)]
    rfl
  have hb2 : rankBudget rank budgets 2 = 1 := by
    change ∑ i ∈ ({TriSubRole.caller, TriSubRole.middle, TriSubRole.leaf} : Finset TriSubRole),
      (if rank i = 2 then budgets i else 0) = 1
    rw [Finset.sum_insert hne, Finset.sum_pair (by decide)]
    rfl
  exact ⟨hW, hb1, hb2,
    congrArg₂ (fun b₁ b₂ => (1 + ((1 + 1) * (b₁ + 1) + 1)) * (b₂ + 1) + 1) hb1 hb2⟩

/-! ### 3. Halted-node `.halt` transition and `of_mem_halted` 1-step exit -/

private def haltLeafComp : PushComponent callPortSig :=
  PushComponent.stateless fun _ => .halt

private def haltSubComp : PairRole → PushComponent callPortSig
  | .outer => oneSubCallComp
  | .inner => haltLeafComp

-- When `.inner` halts on first activation, it is inserted into `halted`, and a subsequent call
-- to `.inner` exits immediately in `1` activation via `SubExitsWithin.of_mem_halted`.
example (b : Bool) :
    let cs₀ : SubCompState haltSubComp := ⟨fun | .outer => false | .inner => (), ∅⟩
    let csHalted : SubCompState haltSubComp :=
      ⟨fun | .outer => false | .inner => (), { .inner }⟩
    SubExitsWithin haltSubComp pairSubWiring (fun cs => PairRole.inner ∈ cs.halted) 2
      ⟨.outer, ⟨false, b⟩⟩ cs₀ ∧
    SubExitsWithin haltSubComp pairSubWiring (fun cs => PairRole.inner ∈ cs.halted) 1
      ⟨.inner, ⟨false, b⟩⟩ csHalted := by
  intro cs₀ csHalted
  refine ⟨?_, SubExitsWithin.of_mem_halted (Finset.mem_singleton_self _)
    (Finset.mem_singleton_self _)⟩
  refine SubExitsWithin.step (Finset.notMem_empty _) fun out₁ s₁ h₁ => ?_
  simp only [haltSubComp, oneSubCallComp, PushComponent.ofPure, ProbComp.eval_pure] at h₁
  rcases (PMF.mem_support_pure_iff _ _).mp h₁ with ⟨rfl, rfl⟩
  refine SubExitsWithin.step (Finset.notMem_empty _) fun out₂ s₂ h₂ => ?_
  simp only [haltSubComp, haltLeafComp, PushComponent.stateless, PushComponent.ofPure,
    ProbComp.eval_pure] at h₂
  rcases (PMF.mem_support_pure_iff _ _).mp h₂ with ⟨rfl, rfl⟩
  exact Finset.mem_insert_self _ _

/-! ### 4. Port duality, `SubToken` round-trips, and `.yield` early exit -/

example (b : Bool) :
    let tok : SubToken (fun _ : PairRole => callPortSig) := ⟨.outer, ⟨false, b⟩⟩
    unitBoolSig.dual.dual = unitBoolSig ∧
    SubToken.ofActiveToken? (tok.toActiveToken unitBoolSig.dual) = some tok ∧
    SubToken.ofActiveToken? (ActiveToken.ofDest (pairSubWiring.fromSub .outer false) b) = none ∧
    SubToken.ofActiveToken? (ActiveToken.ofDest (pairSubWiring.fromSub .outer true) b) =
      some ⟨.inner, ⟨false, b⟩⟩ :=
  ⟨PortSig.dual_dual unitBoolSig,
    SubToken.ofActiveToken?_toActiveToken unitBoolSig.dual _,
    SubToken.ofActiveToken?_ofDest (pairSubWiring.fromSub .outer false) b,
    SubToken.ofActiveToken?_ofDest (pairSubWiring.fromSub .outer true) b⟩

private def yieldSubComp : PairRole → PushComponent callPortSig
  | .outer => PushComponent.stateless fun _ => .yield
  | .inner => triLeafComp

example (b : Bool) :
    let cs₀ : SubCompState yieldSubComp := ⟨fun | .outer => () | .inner => (), ∅⟩
    SubExitsWithin yieldSubComp pairSubWiring (fun cs => cs.halted = ∅) 1
      ⟨.outer, ⟨false, b⟩⟩ cs₀ := by
  intro cs₀
  refine SubExitsWithin.step (Finset.notMem_empty _) fun out s h => ?_
  simp only [yieldSubComp, PushComponent.stateless, PushComponent.ofPure, ProbComp.eval_pure] at h
  rcases (PMF.mem_support_pure_iff _ _).mp h with ⟨rfl, rfl⟩
  rfl

end CslibFrontierTests.Crypto.UCTypedPushBurstExit
