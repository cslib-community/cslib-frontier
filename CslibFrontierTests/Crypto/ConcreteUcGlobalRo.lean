/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/
module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.UC.Constructions.UCGlobalSetup.GlobalROConcrete
import Mathlib.Tactic.NormNum

/-!
# Concrete UC Global-RO Checks

Non-vacuous executable and finite-security checks for
`CslibFrontier.Crypto.Protocols.UC.Constructions.UCGlobalSetup.GlobalROConcrete`:
* exact cache-hit (`0` calls / `0` coin bits) vs. cache-miss (`1` call / `outLen κ` coin bits)
  accounting, `0`-cost multi-query cached runs (`gRO_runFrom_isCostBounded_of_cached`), and tight
  composed `GlobalExec` call budgets;
* unconditional `0`-error `{Resource : Type*}` local-RO realization (`ULift.{1} ℕ`) alongside
  polynomial `RealizesWithin` / `Realizes`;
* `q = 1` query minimality (`ProbOracleComp.IsQueryBounded · 1`, including private coins,
  `advantage = 0`) contrasted with `q = 2` concrete separations (`7 / 8` at `outLen 2 = 3`, `1` for
  `flipROProto` at `1 ≤ outLen 2`) and `< 1` threshold refutations.
-/

set_option linter.privateModule false

namespace Cslib.Crypto.Protocols.UC.Tests.ConcreteUcGlobalRo

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC
open scoped ENNReal NNReal

private def linearOutLen (κ : ℕ) : ℕ := κ + 1

private theorem gro_cache_miss_vs_hit_coinBit_budget :
    let q₀ : List Bool := [true, false]
    let v : List Bool := [true, false, true]
    ((gRO linearOutLen 2).handle q₀).run [] =
        (fun w => (w, (q₀, w) :: [])) <$>
          ProbOracleComp.sample (BitString.uniformBits (linearOutLen 2)) ∧
      ((gRO linearOutLen 2).handle q₀).run [(q₀, v)] = pure (v, [(q₀, v)]) ∧
      OracleComp.IsQueryBounded (gRO linearOutLen 2).init 0 ∧
      OracleComp.IsCostBounded gROCoinBitCost
        (ProbOracleComp.sample (spec := OracleSpec.empty)
          (BitString.uniformBits (linearOutLen 2))) 3 ∧
      OracleComp.IsCostBounded gROCoinBitCost (((gRO linearOutLen 2).handle q₀).run []) 3 ∧
      OracleComp.IsCostBounded gROCoinBitCost (((gRO linearOutLen 2).handle q₀).run [(q₀, v)])
        3 ∧
      Machine.closeEval (((gRO linearOutLen 2).handle q₀).run []) (v, (q₀, v) :: []) =
        (1 / 8 : ℝ≥0∞) ∧
      OracleComp.IsQueryBounded (((gRO linearOutLen 2).handle q₀).run [(q₀, v)]) 0 ∧
      OracleComp.IsCostBounded gROCoinBitCost (((gRO linearOutLen 2).handle q₀).run [(q₀, v)])
        0 := by
  intro q₀ v
  have hmiss : ([] : List (List Bool × List Bool)).lookup q₀ = none := rfl
  have hhit : ([(q₀, v)] : List (List Bool × List Bool)).lookup q₀ = some v := by
    simp [List.lookup, q₀]
  have hlen : v.length = linearOutLen 2 := rfl
  refine ⟨gRO_handle_of_lookup_none linearOutLen 2 q₀ [] hmiss,
    gRO_handle_of_lookup_some linearOutLen 2 q₀ [(q₀, v)] v hhit,
    gRO_init_isQueryBounded linearOutLen 2,
    gRO_uniformBits_isCostBounded_coinBits (linearOutLen 2),
    gRO_handle_isCostBounded_coinBits_of_lookup_none linearOutLen 2 q₀ [] hmiss,
    gRO_handle_isCostBounded_coinBits linearOutLen 2 q₀ [(q₀, v)], ?_,
    gRO_handle_isQueryBounded_of_lookup_some linearOutLen 2 q₀ [(q₀, v)] v hhit,
    gRO_handle_isCostBounded_coinBits_of_lookup_some linearOutLen 2 q₀ [(q₀, v)] v hhit⟩
  rw [gRO_closeEval_handle_miss_apply linearOutLen 2 q₀ [] v hmiss hlen]
  change ((2 : ℝ≥0∞) ^ 3)⁻¹ = (1 / 8 : ℝ≥0∞)
  norm_num

private theorem gro_cached_two_queries_zero_coins_and_tight_run :
    let q₀ : List Bool := [true, false]
    let v : List Bool := [true, false, true]
    OracleComp.IsQueryBounded ((gRO linearOutLen 2).runFrom (sameKeyCheckProg q₀) [(q₀, v)]) 0 ∧
      OracleComp.IsCostBounded gROCoinBitCost
        ((gRO linearOutLen 2).runFrom (sameKeyCheckProg q₀) [(q₀, v)]) 0 ∧
      OracleComp.IsCostBounded gROCoinBitCost
        ((gRO linearOutLen 2).runFrom (sameKeyCheckProg q₀) []) 6 ∧
      OracleComp.IsQueryBounded ((gRO linearOutLen 2).runFrom (sameKeyCheckProg q₀) []) 2 ∧
      OracleComp.IsQueryBounded ((gRO linearOutLen 2).run (sameKeyCheckProg q₀)) 2 := by
  intro q₀ v
  have hsat :
      OracleComp.QueriesSatisfy
        (Sum.elim (fun _ => False) (fun q => ([(q₀, v)].lookup q).isSome))
        (sameKeyCheckProg q₀) := by
    refine OracleComp.QueriesSatisfy.liftBind_iff.mpr ⟨?_, fun _ => ?_⟩
    · simp [List.lookup, q₀]
    · refine OracleComp.QueriesSatisfy.liftBind_iff.mpr ⟨?_, fun _ => ?_⟩
      · simp [List.lookup, q₀]
      · exact OracleComp.QueriesSatisfy.pure _
  have hcb :
      OracleComp.IsCostBounded
        (Sum.elim (fun k => Nat.clog 2 (k + 1)) (fun _ => linearOutLen 2))
        (sameKeyCheckProg q₀) 6 := by
    dsimp only [sameKeyCheckProg]
    exact ((OracleComp.IsCostBounded.query
        (spec := probOracleSpec (netSpec (List Bool) (List Bool))) (.inr q₀)).bind fun _ =>
      (OracleComp.IsCostBounded.query
        (spec := probOracleSpec (netSpec (List Bool) (List Bool))) (.inr q₀)).bind fun _ =>
        OracleComp.IsCostBounded.pure _ 0).mono (by simp [linearOutLen])
  have hprog : OracleComp.IsQueryBounded (sameKeyCheckProg q₀) 2 := by
    dsimp only [sameKeyCheckProg]
    exact ((OracleComp.IsCostBounded.query
        (spec := probOracleSpec (netSpec (List Bool) (List Bool))) (.inr q₀)).bind fun _ =>
      (OracleComp.IsCostBounded.query
        (spec := probOracleSpec (netSpec (List Bool) (List Bool))) (.inr q₀)).bind fun _ =>
        OracleComp.IsCostBounded.pure _ 0).mono (by omega)
  exact ⟨gRO_runFrom_isCostBounded_of_cached linearOutLen 2 (sameKeyCheckProg q₀) [(q₀, v)] hsat,
    gRO_runFrom_isCostBounded_of_cached linearOutLen 2 (sameKeyCheckProg q₀) [(q₀, v)] hsat,
    gRO_runFrom_isCostBounded_coinBits linearOutLen 2 (sameKeyCheckProg q₀) [] hcb,
    gRO_runFrom_isQueryBounded linearOutLen 2 (sameKeyCheckProg q₀) [] hprog,
    gRO_run_isQueryBounded linearOutLen 2 (sameKeyCheckProg q₀) hprog⟩

private theorem gROReaderProto_isBounded (κ : ℕ) (C : Finset (Fin 1)) :
    (gROReaderProto κ C).IsBounded 1 := by
  dsimp only [Machine.IsBounded, gROReaderProto]
  refine ⟨(OracleComp.IsCostBounded.pure _ 0).mono (by decide), fun q _ => ?_⟩
  rcases q with ⟨_, x⟩ | _
  · dsimp only [OracleComp.IsQueryBounded, StateT.run, StateT.lift]
    rw [bind_pure_comp, OracleComp.isCostBounded_map_iff, OracleComp.isCostBounded_map_iff]
    exact OracleComp.IsCostBounded.query (spec := probOracleSpec (netSpec (List Bool) (List Bool)))
      (Sum.inr x)
  · exact (OracleComp.IsCostBounded.pure _ 0).mono (by decide)

private theorem globalExec_gRO_and_gCompose_tight_budget :
    let ρ : GlobalHybridProtocol 1 (List Bool) (List Bool) Unit Unit (List Bool) (List Bool)
        (netSpec (List Bool) (List Bool)) :=
      fun _ _ =>
        { State := Unit
          init := pure ()
          handle
            | .inl (_, x) => StateT.lift (ProbOracleComp.query
                (spec := partySpec 1 (List Bool) (List Bool) ⊕ₒ netSpec (List Bool) (List Bool))
                (.inl ((0 : Fin 1), true :: x)))
            | .inr _ => pure () }
    let A₁ := gDummyAdversary 1 (RoutedNetQ 1 (List Bool) Unit) (RoutedNetR (List Bool) Unit)
      (netSpec (List Bool) (List Bool))
    let A₂ := gDummyAdversary 1
      (RoutedNetQ 1 (List Bool) (Unit ⊕ RoutedNetQ 1 (List Bool) Unit))
      (RoutedNetR (List Bool) (Unit ⊕ RoutedNetR (List Bool) Unit))
      (netSpec (List Bool) (List Bool))
    let Z₁ : GlobalTest 1 (List Bool) (List Bool)
        (RoutedNetQ 1 (List Bool) Unit) (RoutedNetR (List Bool) Unit)
        (netSpec (List Bool) (List Bool)) := ⟨∅, roMismatchEnv [], []⟩
    let Z₂ : GlobalTest 1 (List Bool) (List Bool)
        (RoutedNetQ 1 (List Bool) (Unit ⊕ RoutedNetQ 1 (List Bool) Unit))
        (RoutedNetR (List Bool) (Unit ⊕ RoutedNetR (List Bool) Unit))
        (netSpec (List Bool) (List Bool)) := ⟨∅, roMismatchEnv [], []⟩
    OracleComp.IsQueryBounded
        (GlobalExec (gRO linearOutLen) gROReaderProto A₁ Z₁.corrupted Z₁.env 2 Z₁.aux)
        (ucAbsorbBound (ucAbsorbBound 2 1) 1) ∧
      OracleComp.IsQueryBounded
        (GlobalExec (gRO linearOutLen) (gCompose ρ gROReaderProto) A₂
          Z₂.corrupted Z₂.env 2 Z₂.aux)
        (ucAbsorbBound (ucAbsorbBound (ucAbsorbBound 2 1) 1) 1) := by
  intro ρ A₁ A₂ Z₁ Z₂
  have hρ : (ρ 2 ∅).IsBounded 1 := by
    refine ⟨(OracleComp.IsCostBounded.pure _ 0).mono (by decide), fun q _ => ?_⟩
    rcases q with ⟨_, x⟩ | _
    · dsimp only [ρ, StateT.run, StateT.lift]
      rw [bind_pure_comp]
      exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
        (OracleComp.IsCostBounded.query
          (spec := probOracleSpec (partySpec 1 (List Bool) (List Bool) ⊕ₒ
            netSpec (List Bool) (List Bool)))
          (Sum.inr (Sum.inl ((0 : Fin 1), true :: x))))
    · exact (OracleComp.IsCostBounded.pure _ 0).mono (by decide)
  have hA₁ : (A₁ 2 ∅).IsBounded 1 := by
    have h := gDummyAdversary_polyBounded 1 (RoutedNetQ 1 (List Bool) Unit)
      (RoutedNetR (List Bool) Unit) (netSpec (List Bool) (List Bool)) 2 ∅
    rwa [Polynomial.eval_one] at h
  have hA₂ : (A₂ 2 ∅).IsBounded 1 := by
    have h := gDummyAdversary_polyBounded 1
      (RoutedNetQ 1 (List Bool) (Unit ⊕ RoutedNetQ 1 (List Bool) Unit))
      (RoutedNetR (List Bool) (Unit ⊕ RoutedNetR (List Bool) Unit))
      (netSpec (List Bool) (List Bool)) 2 ∅
    rwa [Polynomial.eval_one] at h
  exact ⟨globalExec_gRO_isQueryBounded (test := Z₁) (gROReaderProto_isBounded 2 ∅) hA₁
      (roMismatchEnv_withinCalls [] 2 ∅ []),
    globalExec_gRO_gCompose_isQueryBounded (test := Z₂) hρ
      (gROReaderProto_isBounded 2 ∅) hA₂ (roMismatchEnv_withinCalls [] 2 ∅ [])⟩

private def oneQueryGlobalEnv :
    GlobalEnvironment 1 (List Bool) (List Bool)
      (RoutedNetQ 1 (List Bool) Unit) (RoutedNetR (List Bool) Unit)
      (netSpec (List Bool) (List Bool)) :=
  fun _ _ => do
    let coin ← ProbOracleComp.sample (ProbComp.unifFin 1)
    let r ← ProbOracleComp.query
      (spec := execSpec 1 (List Bool) (List Bool) (RoutedNetQ 1 (List Bool) Unit)
        (RoutedNetR (List Bool) Unit) ⊕ₒ netSpec (List Bool) (List Bool))
      (.inl (.inl ((0 : Fin 1), [coin.val == 0])))
    return r.isSome

private def oneQueryOracleProg : ProbOracleComp (netSpec (List Bool) (List Bool)) Bool := do
  let coin ← ProbOracleComp.sample (ProbComp.unifFin 1)
  let v ← ProbOracleComp.query (spec := netSpec (List Bool) (List Bool)) [coin.val == 0]
  return !v.isEmpty

private theorem sharpness_one_vs_two_queries_and_local_realization :
    Game.IndistinguishableWithin
        (ucGame (localROProto linearOutLen) (dummyAdversary 1 _ _))
        (ucGame (indepROFunc linearOutLen).toProtocol (dummyAdversary 1 _ _))
        (fun _ (_ : ULift.{1} ℕ) _ => True) (fun _ _ => 0) ∧
      RealizesWithin (localROProto linearOutLen) (indepROFunc linearOutLen) Polynomial.X
        (fun _ _ _ => 0) ∧
      Realizes (localROProto linearOutLen) (indepROFunc linearOutLen) ∧
      gAdvantage (gRO linearOutLen) gROReaderProto (indepROFunc linearOutLen).toGlobalProtocol
        (gDummyAdversary 1 _ _ _) (gDummyAdversary 1 _ _ _) ∅ oneQueryGlobalEnv 2 [] = 0 ∧
      gAdvantage (gRO linearOutLen) gROReaderProto flipROProto
        (gDummyAdversary 1 _ _ _) (gDummyAdversary 1 _ _ _) ∅ oneQueryGlobalEnv 2 [] = 0 ∧
      Game.advantage ((gRO linearOutLen 2).run oneQueryOracleProg).eval
        ((uncachedROSetup linearOutLen 2).run oneQueryOracleProg).eval = 0 ∧
      (∀ S, gAdvantage (gRO linearOutLen) gROReaderProto
          (indepROFunc linearOutLen).toGlobalProtocol
          (gDummyAdversary 1 _ _ _) S ∅ (roMismatchEnv [false]) 2 [] = (7 / 8 : ℝ≥0) ∧
        ¬ Game.IndistinguishableWithin (gDummyGame (gRO linearOutLen) gROReaderProto)
          (gGame (gRO linearOutLen) (indepROFunc linearOutLen).toGlobalProtocol S)
          gWithinCalls (fun _ _ => (5 / 8 : ℝ≥0)) ∧
        ¬ Game.IndistinguishableWithin (gDummyGame (gRO linearOutLen) gROReaderProto)
          (gGame (gRO linearOutLen) (indepROFunc linearOutLen).toGlobalProtocol S)
          (fun _ (_ : ULift.{1} ℕ) _ => True) (fun _ _ => (5 / 8 : ℝ≥0))) ∧
      ¬ GRealizesWithin (gRO linearOutLen) gROReaderProto (indepROFunc linearOutLen) 1
        (fun _ _ _ => (5 / 8 : ℝ≥0)) ∧
      (∀ S, gAdvantage (gRO linearOutLen) gROReaderProto flipROProto
        (gDummyAdversary 1 _ _ _) S ∅ (roMismatchEnv [false]) 2 [] = 1 ∧
        ¬ Game.IndistinguishableWithin (gDummyGame (gRO linearOutLen) gROReaderProto)
          (gGame (gRO linearOutLen) flipROProto S) gWithinCalls (fun _ _ => (3 / 4 : ℝ≥0))) ∧
      Game.advantage ((gRO linearOutLen 2).run (sameKeyCheckProg [false])).eval
        ((uncachedROSetup linearOutLen 2).run (sameKeyCheckProg [false])).eval = (7 / 8 : ℝ≥0) ∧
      ¬ Game.IndistinguishableWithin
        (fun (D : ℕ → List Bool → ProbOracleComp (netSpec (List Bool) (List Bool)) Bool) k =>
          ((gRO linearOutLen k).run (D k [])).eval)
        (fun (D : ℕ → List Bool → ProbOracleComp (netSpec (List Bool) (List Bool)) Bool) k =>
          ((uncachedROSetup linearOutLen k).run (D k [])).eval)
        Game.WithinQueries (fun _ _ => (5 / 8 : ℝ≥0)) := by
  have honeG : ProbOracleComp.IsQueryBounded (oneQueryGlobalEnv 2 []) 1 := by
    dsimp only [oneQueryGlobalEnv]
    rw [ProbOracleComp.sample_unifFin]
    have hq : ∀ coin : Fin 2, ProbOracleComp.IsQueryBounded
        (do
          let r ← ProbOracleComp.query
            (spec := execSpec 1 (List Bool) (List Bool) (RoutedNetQ 1 (List Bool) Unit)
              (RoutedNetR (List Bool) Unit) ⊕ₒ netSpec (List Bool) (List Bool))
            (.inl (.inl ((0 : Fin 1), [coin.val == 0])))
          return r.isSome) 1 := fun coin => by
      rw [bind_pure_comp]
      exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.IsQueryBounded.query _)
    simpa [Nat.zero_add] using
      (OracleComp.IsCostBounded.query
        (cost := Sum.elim (fun _ => 0) (fun _ => 1))
        (spec := probOracleSpec _) (.inl 1)).bind hq
  have honeO : ProbOracleComp.IsQueryBounded oneQueryOracleProg 1 := by
    dsimp only [oneQueryOracleProg]
    rw [ProbOracleComp.sample_unifFin]
    have hq : ∀ coin : Fin 2, ProbOracleComp.IsQueryBounded
        (do
          let v ← ProbOracleComp.query (spec := netSpec (List Bool) (List Bool)) [coin.val == 0]
          return !v.isEmpty) 1 := fun coin => by
      rw [bind_pure_comp]
      exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.IsQueryBounded.query _)
    simpa [Nat.zero_add] using
      (OracleComp.IsCostBounded.query
        (cost := Sum.elim (fun _ => 0) (fun _ => 1))
        (spec := probOracleSpec _) (.inl 1)).bind hq
  have hle : ((2⁻¹ : ℝ≥0) ^ linearOutLen 2 : ℝ≥0) ≤ 1 := by
    exact NNReal.coe_le_coe.mp (by push_cast [linearOutLen]; norm_num)
  have hval : (1 - (2⁻¹ : ℝ≥0) ^ linearOutLen 2 : ℝ≥0) = 7 / 8 := by
    ext
    rw [NNReal.coe_sub hle]
    push_cast [linearOutLen]
    norm_num
  have hsep : (5 / 8 : ℝ≥0) < 1 - (2⁻¹ : ℝ≥0) ^ linearOutLen 2 := by
    rw [hval]
    norm_num
  have hflip : (3 / 4 : ℝ≥0) < 1 := by norm_num
  refine ⟨localROProto_indistinguishableWithin_indepROFunc linearOutLen (dummyAdversary 1 _ _)
      (fun _ (_ : ULift.{1} ℕ) _ => True),
    localROProto_realizesWithin_indepROFunc linearOutLen,
    localROProto_realizes_indepROFunc linearOutLen,
    gRO_advantage_reader_indepRO_within_one_eq_zero linearOutLen oneQueryGlobalEnv 2 [] honeG,
    gRO_advantage_reader_flipRO_within_one_eq_zero linearOutLen oneQueryGlobalEnv 2 [] honeG,
    gRO_advantage_uncached_within_one_eq_zero linearOutLen 2 oneQueryOracleProg honeO,
    fun S => ⟨(gRO_advantage_reader_indepRO_eq linearOutLen [false] S 2 []).trans hval,
      not_gIndistinguishableWithin_gROReader_indepRO linearOutLen [false] S 2 2 []
        (roMismatchEnv_withinCalls [false] 2 ∅ []) hsep,
      not_gIndistinguishableWithin_gROReader_indepRO linearOutLen [false] S 2 (ULift.up 2) []
        trivial hsep⟩,
    not_gRealizesWithin_gROReader_indepRO linearOutLen 1 (fun _ _ _ => (5 / 8 : ℝ≥0)) 2 hsep,
    fun S => ⟨gRO_advantage_reader_flipRO_eq_one (by decide : 1 ≤ linearOutLen 2) [false] S [],
      not_gIndistinguishableWithin_gROReader_flipRO (by decide : 1 ≤ linearOutLen 2) [false] S
        2 [] (roMismatchEnv_withinCalls [false] 2 ∅ []) hflip⟩,
    (gRO_advantage_uncached_twoQueries_eq linearOutLen [false] 2).trans hval,
    not_indistinguishableWithin_gRO_uncached linearOutLen [false] 2 2
      (sameKeyCheckProg_isQueryBounded [false]) hsep⟩

end Cslib.Crypto.Protocols.UC.Tests.ConcreteUcGlobalRo
