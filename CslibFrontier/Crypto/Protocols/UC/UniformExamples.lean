/-
Copyright (c) 2027 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init

public import CslibFrontier.Crypto.Protocols.UC.Uniform
import CslibFrontier.Crypto.Protocols.UC.KernelIntertwine

/-!
# How much must a simulator learn about a family?

A single party has a silent input port and a public network flag. For each
sequence of flags there is a perfect simulator. A simulator chosen before the
sequence cannot reproduce even both constant sequences. More precisely,
a label suffices exactly if sequences with the same label eventually agree.
With a flag raised just once per member, every finite subfamily shares a
simulator while the whole family can fail to do so. If the target flag also
varies, `no_least_release` shows that no coarsest sufficient label exists.

## References

This example uses the statistical UC model in `UC.Execution`. A simulator may
hard-code an arbitrary sequence because the budget counts calls only.
-/

public section

namespace Cslib.Crypto.Protocols.UC.NetworkFlag

open scoped NNReal

/-- Every network activation reports the same flag. Party queries return nothing. -/
def flag (b : Bool) : Protocol 1 Unit Unit Unit Bool :=
  fun _ _ => {
    State := Unit
    init := pure ()
    handle
      | .inl _ => pure none
      | .inr _ => pure b
  }

private def replay (w : ℕ → Bool) :
    ExecAdversary 1 Unit Unit Unit Bool (RoutedNetQ 1 Unit Unit) (RoutedNetR Unit Bool) :=
  fun k _ => {
    State := Unit
    init := pure ()
    handle
      | .inl _ => pure (.inl none)
      | .inr _ => pure (.inr (w k))
  }

private theorem replay_bounded (w : ℕ → Bool) : (replay w).PolyBounded 0 := by
  intro k C
  refine ⟨OracleComp.IsCostBounded.pure _ _, fun q _ => ?_⟩
  cases q <;> exact OracleComp.IsCostBounded.pure _ _

private theorem replay_eval (w f : ℕ → Bool) (k : ℕ) (C : Finset (Fin 1))
    (Z : Environment 1 Unit Unit (RoutedNetQ 1 Unit Unit) (RoutedNetR Unit Bool)) (z) :
    (exec (along flag w) (dummyAdversary 1 _ _) C Z k z).eval =
      (exec (along flag f) (replay w) C Z k z).eval := by
  rw [exec_dummyAdversary, exec]
  refine Machine.eval_run_eq_of_kernel _ _ (fun _ => True) (fun _ => PMF.pure ())
    ?_ (by intros; trivial) ?_ (by intros; trivial) _
  · intro q s _
    erw [PMF.pure_bind]
    have step {α : Type} (a : α) : PMF.pure (a, ()) =
        (PMF.pure (a, s)).bind (fun y => (PMF.pure ()).map fun t => (y.1, t)) := by
      rw [PMF.pure_bind, PMF.pure_map]
    rcases q with ⟨i, x⟩ | (⟨i, x⟩ | u)
    · by_cases hi : i ∈ C
      · rw [corruptRouter_handle_inl_of_mem _ _ hi, execMachine_handle_inl_of_mem _ _ _ _ hi]
        exact step (none : Option Unit)
      · rw [corruptRouter_handle_inl_of_notMem _ _ hi,
          execMachine_handle_inl_of_notMem _ _ _ _ hi]
        exact step (none : Option Unit)
    · by_cases hi : i ∈ C
      · rw [corruptRouter_handle_inr_inl_of_mem _ _ hi]
        exact step (Sum.inl none : RoutedNetR Unit Bool)
      · rw [corruptRouter_handle_inr_inl_of_notMem _ _ hi]
        exact step (Sum.inl none : RoutedNetR Unit Bool)
    · exact step (Sum.inr (w k) : RoutedNetR Unit Bool)
  · rw [PMF.bind_const]
    rfl

private def player (w : ℕ → Bool) : BoundedSimulator 1 Unit Unit Unit Bool Unit Bool :=
  ⟨replay w, 0, replay_bounded w⟩

private theorem replay_simulates (w f : ℕ → Bool) :
    SimulatesDummy (along flag w) (along flag f) (player w) := by
  refine fun _ => ⟨_, negligible_zero, fun C Z _ k z => ?_⟩
  change advantage (along flag w) (along flag f) _ (replay w) C Z k z ≤ 0
  rw [advantage, replay_eval, Game.advantage_self]

/-- For each selection the dummy adversary has a zero-call replay simulator.
General adversaries are handled by the library's dummy-adversary reduction. -/
theorem emulates (w : ℕ → Bool) : Emulates (along flag w) (flag false) := by
  rw [emulates_iff_emulatesDummy]
  exact ⟨replay w, 0, replay_bounded w, replay_simulates w (fun _ => false)⟩

private def readFlag :
    Environment 1 Unit Unit (RoutedNetQ 1 Unit Unit) (RoutedNetR Unit Bool) :=
  fun _ _ => (fun r => Sum.elim (fun _ => false) id r) <$> queryAdv (.inr ())

private theorem readFlag_bounded : readFlag.PolyBounded 1 := by
  intro k z
  rw [Polynomial.eval_one]
  unfold readFlag
  exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (OracleComp.IsCostBounded.query _)

private theorem readFlag_eval (w : ℕ → Bool) (k : ℕ) :
    (exec (along flag w) (dummyAdversary 1 _ _) ∅ readFlag k []).eval = PMF.pure (w k) := by
  rw [exec_dummyAdversary, Machine.eval_run_eq_bind_closeEval]
  simp only [readFlag, queryAdv, Machine.runFrom_map, Machine.runFrom_query,
    corruptRouter_handle_inr_inr, Machine.closeEval_map]
  simp only [along, flag, corruptRouter, ProbComp.eval_pure, PMF.pure_bind]
  change PMF.map Prod.fst (PMF.map _ (PMF.pure ((Sum.inr (w k) : RoutedNetR Unit Bool), ()))) = _
  rw [PMF.pure_map, PMF.pure_map]
  rfl

private theorem agree_iff {W : Type*} (x : W → ℕ → Bool) (y : ℕ → Bool) :
    (∀ pZ : Polynomial ℕ, ∃ ν : ℕ → ℝ≥0, Negligible ν ∧
      ∀ j C (Z : Environment 1 Unit Unit (RoutedNetQ 1 Unit Unit) (RoutedNetR Unit Bool)),
        Z.PolyBounded pZ → ∀ k z, advantage (along flag (x j)) (along flag y)
          (dummyAdversary 1 _ _) (dummyAdversary 1 _ _) C Z k z ≤ ν k) ↔
      ∀ᶠ k in Filter.atTop, ∀ j, x j k = y k := by
  classical
  constructor
  · intro h
    obtain ⟨ν, hn, hv⟩ := h 1
    obtain ⟨m, hm⟩ := (negligible_iff _).mp hn 0 1 zero_lt_one
    refine Filter.eventually_atTop.mpr ⟨m, fun k hk j => ?_⟩
    have hlt : ν k < 1 := by simpa using hm k hk
    have ha := hv j ∅ readFlag readFlag_bounded k []
    rw [advantage, readFlag_eval, readFlag_eval] at ha
    by_contra hne
    have he : Game.advantage (PMF.pure (x j k)) (PMF.pure (y k)) = 1 := by
      rw [← NNReal.coe_inj, Game.coe_advantage]
      cases hx : x j k <;> cases hy : y k <;> simp_all [Game.succProbability]
    exact hlt.not_ge (he.symm.trans_le ha)
  · intro he
    refine fun _ => ⟨fun k => if ∀ j, x j k = y k then 0 else 1, negligible_zero.congr' ?_, ?_⟩
    · exact he.mono fun k hk => (ite_eq_left hk).symm
    · intro j C Z _ k z
      dsimp only
      split_ifs with h
      · change advantage (flag (x j k)) (flag (y k)) _ _ C Z k z ≤ 0
        rw [h, advantage_self]
      · exact Game.advantage_le_one _ _

/-- The one-query reader detects every disagreement. Changing only finitely
many flags is invisible to asymptotic statistical UC. -/
theorem execClose_iff (x y : ℕ → Bool) :
    ExecClose (along flag x) (along flag y) (dummyAdversary 1 _ _) (dummyAdversary 1 _ _) ↔
      x =ᶠ[Filter.atTop] y := by
  simpa only [ExecClose, Filter.EventuallyEq, forall_const] using agree_iff (fun _ : Unit => x) y

/-- Even with infinitely many choices, the least sufficient disclosure is
the equivalence class of the sequence modulo finite changes. -/
theorem withRelease_iff {L : Type*} (label : (ℕ → Bool) → L) :
    Simulation.WithRelease (fun w => SimulatesDummy (along flag w) (flag false)) label ↔
      ∀ x y, label x = label y → x =ᶠ[Filter.atTop] y := by
  rw [simulatesDummy_withRelease_iff_of_emulates flag (flag false) emulates]
  simp only [execClose_iff]

/-- All selected protocols emulate the same ideal, yet no shared simulator exists. -/
theorem not_uniform : ¬ UniformEmulates flag (fun _ => flag false) := by
  rw [uniformEmulates_iff_dummy]
  rintro ⟨s, hs⟩
  have e := (execClose_iff (fun _ => false) (fun _ => true)).mp
    (ExecClose.trans (hs _) (ExecClose.symm (hs _)))
  obtain ⟨_, h⟩ := e.exists
  contradiction

/-- A common simulator exists exactly when the flag eventually stops depending
on the family member, with a single cutoff for everyone. -/
theorem uniform_iff {W : Type*} (b : W → ℕ → Bool) (i : W) :
    UniformEmulates (fun j => along flag (b j)) (fun _ => flag false) ↔
      ∀ᶠ k in Filter.atTop, ∀ j, b j k = b i k := by
  rw [uniformEmulates_iff_anchor (flag false) i, and_iff_right (emulates (b i))]
  exact agree_iff b (b i)

/-- Member `j` raises its flag only at parameter `time j`. Every bounded set of
times, in particular every finite set, has a common simulator. Unbounded times
such as `time := id` show why constant selections cannot replace all selections. -/
theorem pulse_iff {W : Type*} (time : W → ℕ) :
    UniformEmulates (fun j => along flag (fun k => decide (time j = k))) (fun _ => flag false) ↔
      ∃ m, ∀ j, time j < m := by
  rcases isEmpty_or_nonempty W with hempty | hi
  · exact ⟨fun _ => ⟨0, fun j => isEmptyElim j⟩, fun _ _ _ A pA ha =>
      ⟨A, pA, ha, fun w => isEmptyElim (w 0)⟩⟩
  obtain ⟨i⟩ := hi
  rw [uniform_iff (fun j k => decide (time j = k)) i, Filter.eventually_atTop]
  constructor
  · rintro ⟨m, h⟩
    refine ⟨max m (time i + 1), fun j => ?_⟩
    by_contra! hj
    have he := h (time j) ((le_max_left ..).trans hj) j
    have hi : time i < time j := (le_max_right ..).trans hj
    simp [hi.ne] at he
  · rintro ⟨m, h⟩
    exact ⟨m, fun k hk j => by simp [((h i).trans_le hk).ne, ((h j).trans_le hk).ne]⟩

/-- If both flags vary, there is no coarsest sufficient release. Two sufficient
releases already have no sufficient common coarsening. One reveals the real
sequence. The other omits it whenever the sequences agree, since then the
simulator can just forward. -/
theorem no_least_release (L : Type*) :
    let works := fun w : ℕ → Bool × Bool =>
      SimulatesDummy (along flag (Prod.fst ∘ w)) (along flag (Prod.snd ∘ w))
    ¬ ∃ label : (ℕ → Bool × Bool) → L, Simulation.WithRelease works label ∧
      ∀ other : (ℕ → Bool × Bool) → Option (ℕ → Bool), Simulation.WithRelease works other →
        ∀ x y, other x = other y → label x = label y := by
  classical
  intro works
  rintro ⟨label, ⟨sim, hs⟩, least⟩
  let a := fun _ : ℕ => (false, false)
  let b := fun _ : ℕ => (true, true)
  let c := fun _ : ℕ => (true, false)
  have ab : label a = label b := by
    let hide := fun w : ℕ → Bool × Bool =>
      if Prod.fst ∘ w = Prod.snd ∘ w then none else some (Prod.fst ∘ w)
    apply least hide
    · let d : BoundedSimulator 1 Unit Unit Unit Bool Unit Bool :=
        ⟨dummyAdversary 1 _ _, 1, dummyAdversary_polyBounded 1 _ _⟩
      refine ⟨fun o => o.val.elim d player, fun w => ?_⟩
      dsimp only [works, hide, Set.rangeFactorization]
      split_ifs with h
      · rw [h]
        exact (execClose_iff _ _).mpr Filter.EventuallyEq.rfl
      · exact replay_simulates _ _
    · simp [hide, a, b, Function.comp_def]
  have bc : label b = label c := by
    apply least (fun w => some (Prod.fst ∘ w))
    · exact ⟨fun o => player (o.val.getD (fun _ => false)), fun w => replay_simulates _ _⟩
    · rfl
  have ha := hs a
  have eac : Set.rangeFactorization label a = Set.rangeFactorization label c :=
    Subtype.ext (ab.trans bc)
  rw [eac] at ha
  have e := (execClose_iff (fun _ => false) (fun _ => true)).mp
    (ExecClose.trans ha (ExecClose.symm (hs c)))
  obtain ⟨_, h⟩ := e.exists
  contradiction

end Cslib.Crypto.Protocols.UC.NetworkFlag
