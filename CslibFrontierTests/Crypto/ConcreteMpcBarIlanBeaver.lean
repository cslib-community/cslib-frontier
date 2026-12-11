/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

import CslibFrontier.Crypto.Protocols.MPC.BarIlanBeaver.Concrete
import CslibFrontier.Languages.Probabilistic.QueryCount.Sum
import CslibFrontier.Languages.Probabilistic.QueryCount.Uniform
import Mathlib.Algebra.Field.ZMod

/-!
# Concrete Game-Based and Query-Budget Tests for `MPC.BarIlanBeaver`

Self-contained finite instantiations exercising every public declaration of
`CslibFrontier/Crypto/Protocols/MPC/BarIlanBeaver.lean` and
`CslibFrontier/Crypto/Protocols/MPC/BarIlanBeaver/Concrete.lean`, as well as the supporting uniform
and protocol query-budget lemmas over `ZMod 7` (`m = 3`, `m = 2`), `ZMod 2` (`m = 2`), and
boundary party counts `m = 1` and `m = 0`:

- Schedule lengths and oracle rounds (`length_{inv,div}Schedule`, `oracleRounds_{inv,div}Schedule`,
  `divCoins`), generalized sampling costs (`isCostBounded_invWorld`, `isCostBounded_uniform_iff`,
  `isCostBounded_uniform_bind_iff`, `isCostBounded_sampleAdditiveShares_iff`,
  `Composition.isCostBounded_sampleSlotCoins`, `Steps.isCostBounded_run`,
  `Protocol.isCostBounded_run`), exact unit-query thresholds including sharp impossibility below
  threshold (`isQueryBounded_invWorld_iff`), and `ProbOracleComp.run` budgets
  (`isQueryBounded_run_*`).
- Structural evaluations (`outputAt_invProtocol`, `evalWith_invProtocol`, `eval_idealJoint_invSim`,
  `realJoint_divProtocol_eq`, `eval_idealJoint_divSim`), output-sum correctness (`m = 0, 1, 2, 3`),
  and concrete `0`-error `Game.SuccWithin` bounds plus probability-`1` zero-input / zero-denominator
  refutations (`Game.SuccWithin.not_of_lt`).
- Concrete `0`-error `Game.IndistinguishableWithin` simulation security against query-bounded
  distinguishers and sharp `Game.IndistinguishableWithin.not_of_lt` boundary separations (`= 1` for
  zero input/denominator sum; `= 1 / 2` over `ZMod 2` and `= 6 / 7` over `ZMod 7` for
  `I = Finset.univ`).
-/

namespace CslibFrontierTests.Crypto.ConcreteMpcBarIlanBeaver

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.MPC
open Cslib.Crypto.Protocols.MPC.BarIlanBeaver
open Cslib.Probability Cslib.ProbComp
open scoped NNReal

/-! ### 1. Exact schedule rounds, sampling costs, and sharp query thresholds -/

example :
    (invSchedule (ZMod 7) 3).length = 11 ∧
      Schedule.oracleRounds (invSchedule (ZMod 7) 3) = 2 ∧
      (divSchedule (ZMod 7) 3).length = 12 ∧
      Schedule.oracleRounds (divSchedule (ZMod 7) 3) = 3 ∧
      (invSchedule (ZMod 7) 0).length = 2 ∧
      (divSchedule (ZMod 7) 0).length = 3 := by
  refine ⟨length_invSchedule (ZMod 7) 3, oracleRounds_invSchedule (ZMod 7) 3,
    length_divSchedule (ZMod 7) 3, oracleRounds_divSchedule (ZMod 7) 3,
    length_invSchedule (ZMod 7) 0, length_divSchedule (ZMod 7) 0⟩

example :
    (fun (c : divCoins 3 0) => c.1) ((), (fun _ _ => (), (fun _ _ => (), ()))) = () :=
  rfl

example [Fact (Nat.Prime 7)] :
    let cost : ℕ → ℕ := fun k => k + 1
    OracleComp.IsCostBounded cost (invWorld (ZMod 7) 3 .sampleMask (fun _ => ())) 55 ∧
      OracleComp.IsCostBounded cost (invWorld (ZMod 7) 3 .sharedMul (fun _ => (1, 2))) 49 ∧
      OracleComp.IsCostBounded cost (ProbComp.uniform (ZMod 7)ˣ) 6 ∧
      OracleComp.IsCostBounded cost
        (ProbComp.uniform (ZMod 7)ˣ >>= fun r => ProbComp.sampleAdditiveShares 3 (r : ZMod 7))
        55 ∧
      OracleComp.IsCostBounded cost (ProbComp.sampleAdditiveShares 3 (5 : ZMod 7)) 49 := by
  intro cost
  have hcard : Fintype.card (ZMod 7)ˣ = 6 := by
    rw [ZMod.card_units_eq_totient]
    decide
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa [cost, hcard, ZMod.card] using
      isCostBounded_invWorld cost (ZMod 7) 3 .sampleMask (fun _ => ())
  · simpa [cost, ZMod.card] using
      isCostBounded_invWorld cost (ZMod 7) 3 .sharedMul (fun _ => (1, 2))
  · exact (ProbComp.isCostBounded_uniform_iff cost (ZMod 7)ˣ 6).mpr (by simp [cost, hcard])
  · exact (ProbComp.isCostBounded_uniform_bind_iff cost (ZMod 7)ˣ
      (fun r => ProbComp.sampleAdditiveShares 3 (r : ZMod 7)) 55).mpr
      ⟨by simp [cost, hcard], fun r =>
        (ProbComp.isCostBounded_sampleAdditiveShares_iff cost 3 (r : ZMod 7) _).mpr
          (by simp [cost, hcard, ZMod.card])⟩
  · exact (ProbComp.isCostBounded_sampleAdditiveShares_iff cost 3 (5 : ZMod 7) 49).mpr
      (by simp [cost, ZMod.card])

example [Fact (Nat.Prime 7)] :
    (invWorld (ZMod 7) 3 .sampleMask (fun _ => ())).IsQueryBounded 2 ∧
      ¬ (invWorld (ZMod 7) 3 .sampleMask (fun _ => ())).IsQueryBounded 1 ∧
      (invWorld (ZMod 7) 3 .sharedMul (fun _ => (1, 2))).IsQueryBounded 1 ∧
      ¬ (invWorld (ZMod 7) 3 .sharedMul (fun _ => (1, 2))).IsQueryBounded 0 ∧
      OracleComp.IsQueryBounded ((invProtocol (ZMod 7) 3).run ![1, 2, 3]) 2 ∧
      OracleComp.IsQueryBounded ((divProtocol (ZMod 7) 3).run ![(1, 2), (3, 4), (5, 6)]) 3 ∧
      (ProbOracleComp.run ((invProtocol (ZMod 7) 3).run ![1, 2, 3])
        fun r => invWorld (ZMod 7) 3 r.1 r.2).IsQueryBounded 3 ∧
      (ProbOracleComp.run ((divProtocol (ZMod 7) 3).run ![(1, 2), (3, 4), (5, 6)])
        fun r => invWorld (ZMod 7) 3 r.1 r.2).IsQueryBounded 4 := by
  refine ⟨(isQueryBounded_invWorld_iff (ZMod 7) 3 .sampleMask _ 2).mpr (by decide), ?_,
    (isQueryBounded_invWorld_iff (ZMod 7) 3 .sharedMul _ 1).mpr (by decide), ?_,
    ?_, ?_, isQueryBounded_run_invProtocol_invWorld (ZMod 7) 3 _,
    isQueryBounded_run_divProtocol_invWorld (ZMod 7) 3 _⟩
  · rw [isQueryBounded_invWorld_iff]; decide
  · rw [isQueryBounded_invWorld_iff]; decide
  · exact isQueryBounded_run_invProtocol (ZMod 7) 3 ![1, 2, 3]
  · exact isQueryBounded_run_divProtocol (ZMod 7) 3 ![(1, 2), (3, 4), (5, 6)]

example [Fact (Nat.Prime 7)] :
    let prog : ProbOracleComp (invHybridSpec (ZMod 7) 3).toOracleSpec (Fin 3 → ZMod 7) := do
      let b ← ProbOracleComp.sample (ProbComp.uniform (Fin 2))
      let r ← ProbOracleComp.query ⟨.sampleMask, fun _ => ()⟩
      ProbOracleComp.query ⟨.sharedMul, fun i => (r i, (b.val : ZMod 7))⟩
    (ProbOracleComp.run prog fun r => invWorld (ZMod 7) 3 r.1 r.2).IsQueryBounded 4 := by
  intro prog
  exact isQueryBounded_run_invWorld (c := 1) (q := 3)
    (by
      refine ((OracleComp.IsCostBounded.liftLeft
          ((ProbComp.isCostBounded_uniform_iff (fun _ => 1) (Fin 2) 1).mpr le_rfl)
          (fun _ => le_rfl)).bind (m := 0) fun _ => ?_)
      dsimp only [ProbOracleComp.query]
      refine (OracleComp.IsCostBounded.liftBind _ _ 0 fun _ => ?_).mono (by simp)
      exact (OracleComp.IsCostBounded.query _).mono (by simp))
    (by
      refine ((OracleComp.IsCostBounded.liftLeft_of_cost_inl_eq_zero (fun _ => rfl)
          (ProbComp.uniform (Fin 2))).bind (m := 3) fun _ => ?_)
      dsimp only [ProbOracleComp.query]
      refine OracleComp.IsCostBounded.liftBind _ _ 1 fun _ => ?_
      exact OracleComp.IsCostBounded.query _)

example :
    let sc : Schedule 2 (invHybridSpec (ZMod 7) 2) :=
      [.oracle .sharedMul (Function.Embedding.refl (Fin 2))]
    let proto : Protocol 2 (invHybridSpec (ZMod 7) 2) sc
        (fun _ => ZMod 7 × ZMod 7) (fun _ => Bool) (fun _ => ZMod 7) :=
      { sampleCoins := fun _ => ProbComp.uniform Bool
        steps := Steps.oracle (m := 2) (spec := invHybridSpec (ZMod 7) 2)
          (op := .sharedMul) (parties := Function.Embedding.refl (Fin 2)) (sc := [])
          (fun _ ((xy_i, _)) => xy_i) (Steps.done fun i (_, recv) => recv i rfl) }
    OracleComp.IsCostBounded (fun _ => 1)
        (Composition.sampleSlotCoins (Function.Embedding.refl (Fin 2))
          (fun _ => ProbComp.uniform Bool) 0) 2 ∧
      OracleComp.IsCostBounded (Sum.elim (fun _ => 1) fun _ => 1)
        (proto.steps.run fun _ => ((0, 0), true)) 1 ∧
      OracleComp.IsCostBounded (Sum.elim (fun _ => 1) fun _ => 1)
        (proto.run fun _ => (0, 0)) 3 := by
  intro sc proto
  refine ⟨?_, ?_, ?_⟩
  · simpa only [Nat.mul_one] using Composition.isCostBounded_sampleSlotCoins
      (Function.Embedding.refl (Fin 2)) (fun _ => ProbComp.uniform Bool) (fun _ => 1)
      (fun _ => (ProbComp.isCostBounded_uniform_iff (fun _ => 1) Bool 1).mpr le_rfl) 0
  · exact proto.steps.isCostBounded_run _ (fun _ => 1) Schedule.oracleRounds
      (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) rfl _
  · exact proto.isCostBounded_run (fun _ => 1)
      (fun _ => (ProbComp.isCostBounded_uniform_iff (fun _ => 1) Bool 1).mpr le_rfl)
      (fun _ => (0, 0)) (fun _ => 1) Schedule.oracleRounds
      (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) rfl

/-! ### 2. Structural executions, boundary party counts (`m = 0, 1`), and `Game.SuccWithin` -/

example [Fact (Nat.Prime 7)] :
    (∀ res ∈ ((invProtocol (ZMod 7) 0).evalWith (invWorld (ZMod 7) 0) Fin.elim0).support,
      (∑ i : Fin 0, res.snd i) = 0) ∧
    (∀ res ∈ ((divProtocol (ZMod 7) 0).evalWith (invWorld (ZMod 7) 0) Fin.elim0).support,
      (∑ i : Fin 0, res.snd i) = 0) ∧
    (∀ res ∈ ((divProtocol (ZMod 7) 2).evalWith (invWorld (ZMod 7) 2)
        ![(2, 3), (1, 1)]).support,
      (∑ i : Fin 2, res.snd i) = (3 : ZMod 7) / 4) := by
  refine ⟨fun res hres => (sum_output_invProtocol Fin.elim0 hres).trans (by simp),
    fun res hres => (sum_output_divProtocol Fin.elim0 hres).trans (by simp),
    fun res hres => ?_⟩
  refine (sum_output_divProtocol ![(2, 3), (1, 1)] hres).trans ?_
  rw [show (∑ i : Fin 2, ((![(2, 3), (1, 1)] : Fin 2 → ZMod 7 × ZMod 7) i).1) = 3 from by
      rw [Fin.sum_univ_two]; rfl,
    show (∑ i : Fin 2, ((![(2, 3), (1, 1)] : Fin 2 → ZMod 7 × ZMod 7) i).2) = 4 from by
      rw [Fin.sum_univ_two]; rfl]

example [Fact (Nat.Prime 7)] :
    (invProtocol (ZMod 7) 3).steps.outputAt 0 ((3 : ZMod 7), ())
        (Round.receivedOracleRefl (spec := invHybridSpec (ZMod 7) 3) (op := .sampleMask) 0 2,
          Round.receivedOracleRefl (spec := invHybridSpec (ZMod 7) 3) (op := .sharedMul) 0 1,
          receivedScheduleOfInbox 0 (![1, 3, 0] : Fin 3 → ZMod 7) (allPairs 3)) = (4 : ZMod 7) := by
  rw [outputAt_invProtocol,
    show (∑ j : Fin 3, (![1, 3, 0] : Fin 3 → ZMod 7) j) = 4 from by
      rw [Fin.sum_univ_three]; rfl,
    show (4 : ZMod 7)⁻¹ = 2 from inv_eq_of_mul_eq_one_left rfl]
  rfl

example [Fact (Nat.Prime 7)] :
    (∀ res ∈ ((invProtocol (ZMod 7) 1).evalWith (invWorld (ZMod 7) 1) ![3]).support,
      res.snd 0 = (5 : ZMod 7)) ∧
    ((fun i : Fin 2 => (invViewOf i (![2, 5] i) 1 0 ![0, 0]).input) =
      (![2, 5] : Fin 2 → ZMod 7)) := by
  refine ⟨fun res hres => ?_, rfl⟩
  have hsum := sum_output_invProtocol ![3] hres
  simpa [Fin.sum_univ_one] using
    hsum.trans (inv_eq_of_mul_eq_one_left (show (5 : ZMod 7) * 3 = 1 from rfl))

example [Fact (Nat.Prime 7)] :
    let x : Fin 2 → ZMod 7 := ![2, 3]
    let res := (fun i : Fin 2 => invViewOf i (x i) (![1, 0] i) (![5, 0] i) ![5, 0],
      fun i : Fin 2 => (∑ j : Fin 2, ![5, 0] j)⁻¹ * ![1, 0] i)
    res ∈ ((invProtocol (ZMod 7) 2).evalWith (invWorld (ZMod 7) 2) x).support ∧
      ((fun i : ({0} : Finset (Fin 2)) => invViewOf i.val (x i.val) (![2, 1] i.val) (![1, 0] i.val)
          ![1, 0], (![2, 1] : Fin 2 → ZMod 7)) ∈
        (ProbComp.eval
          (idealJoint (invFunctionality (ZMod 7) 2) {0} (invSim (ZMod 7) 2 {0}) x)).support) ∧
      ProbComp.eval (idealJoint (invFunctionality (ZMod 7) 2) {0} (invSim (ZMod 7) 2 {0}) x) =
        (invProtocol (ZMod 7) 2).realJoint (invWorld (ZMod 7) 2) {0} x := by
  intro x res
  have hx : ∑ i : Fin 2, x i ≠ 0 := by
    rw [Fin.sum_univ_two]
    exact fun h => by
      have hv := congrArg ZMod.val ((show (5 : ZMod 7) = x 0 + x 1 from rfl).trans h)
      rw [ZMod.val_zero] at hv
      cases hv
  refine ⟨?_, ?_, idealJoint_eq_realJoint_invProtocol {0} x hx⟩
  · rw [evalWith_invProtocol]
    refine (PMF.mem_support_bind_iff _ _ _).mpr ⟨1, by simp,
      (PMF.mem_support_bind_iff _ _ _).mpr ⟨![1, 0], ?_, ?_⟩⟩
    · rw [ProbComp.mem_support_sampleAdditiveShares_iff]
      simp [Fin.sum_univ_two]
    · rw [PMF.support_map, Set.mem_image]
      refine ⟨![5, 0], ?_, rfl⟩
      dsimp only [sharedMulFunctionality]
      rw [ProbComp.mem_support_sampleAdditiveShares_iff]
      simp [x, Fin.sum_univ_two]
      rfl
  · rw [eval_idealJoint_invSim]
    refine (PMF.mem_support_bind_iff _ _ _).mpr ⟨![2, 1], ?_,
      (PMF.mem_support_bind_iff _ _ _).mpr ⟨1, by simp, ?_⟩⟩
    · rw [ProbComp.mem_support_sampleAdditiveShares_iff]
      simp only [Fin.sum_univ_two]
      rw [show x 0 + x 1 = (5 : ZMod 7) from rfl,
        show (5 : ZMod 7)⁻¹ = 3 from inv_eq_of_mul_eq_one_left rfl]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rfl
    · rw [PMF.support_map, Set.mem_image]
      refine ⟨![1, 0], ?_, Prod.ext (funext fun i => ?_) rfl⟩
      · rw [ProbComp.mem_support_sampleAdditiveShares_iff]; simp [Fin.sum_univ_two]
      · fin_cases i; simp [x]

example [Fact (Nat.Prime 7)] :
    let ab : Fin 2 → ZMod 7 × ZMod 7 := ![(2, 3), (1, 1)]
    let out : Fin 2 → ZMod 7 := ![1, 5]
    (∑ i : Fin 2, out i = (∑ i : Fin 2, (ab i).1) / (∑ i : Fin 2, (ab i).2)) ∧
      (∀ y : Fin 2 → ZMod 7, y ∈ (divFunctionality (ZMod 7) 2 ab).eval.support →
        ∀ u : (ZMod 7)ˣ, ∀ w ∈ (ProbComp.sampleAdditiveShares 2 (u : ZMod 7)).eval.support,
          ∃ res ∈ (ProbComp.eval
            (idealJoint (divFunctionality (ZMod 7) 2) {0} (divSim (ZMod 7) 2 {0}) ab)).support,
            res.2 = y ∧ (res.1 ⟨0, by simp⟩).input = (2, 3)) ∧
      (∀ resInv ∈ ((invProtocol (ZMod 7) 2).evalWith (invWorld (ZMod 7) 2)
            fun s => (ab s).2).support,
        ∀ z ∈ (sharedMulFunctionality 2 fun s => ((ab s).1, resInv.2 s)).eval.support,
          ∃ res ∈ ((divProtocol (ZMod 7) 2).realJoint (invWorld (ZMod 7) 2) {0} ab).support,
            res.2 = z ∧ (res.1 ⟨0, by simp⟩).input = (2, 3)) ∧
      ProbComp.eval (idealJoint (divFunctionality (ZMod 7) 2) {0} (divSim (ZMod 7) 2 {0}) ab) =
        (divProtocol (ZMod 7) 2).realJoint (invWorld (ZMod 7) 2) {0} ab := by
  intro ab out
  have hb : ∑ i : Fin 2, (ab i).2 ≠ 0 := by
    rw [Fin.sum_univ_two]
    exact fun h => by
      have hv := congrArg ZMod.val ((show (4 : ZMod 7) = (ab 0).2 + (ab 1).2 from rfl).trans h)
      rw [ZMod.val_zero] at hv
      cases hv
  have h1 : ∑ i : Fin 2, (ab i).1 = 3 := by rw [Fin.sum_univ_two]; rfl
  have h2 : ∑ i : Fin 2, (ab i).2 = 4 := by rw [Fin.sum_univ_two]; rfl
  refine ⟨?_, ?_, ?_, idealJoint_eq_realJoint_divProtocol {0} (by decide) ab hb⟩
  · rw [h1, h2, div_eq_mul_inv, show (4 : ZMod 7)⁻¹ = 2 from inv_eq_of_mul_eq_one_left rfl,
      Fin.sum_univ_two]
    rfl
  · intro y hy u w hw
    rw [eval_idealJoint_divSim]
    refine ⟨_, (PMF.mem_support_bind_iff _ _ _).mpr ⟨y, hy,
      (PMF.mem_support_bind_iff _ _ _).mpr ⟨fun _ => 0, by simp,
        (PMF.mem_support_bind_iff _ _ _).mpr ⟨u, by simp,
          (PMF.mem_support_map_iff _ _ _).mpr ⟨w, hw, rfl⟩⟩⟩⟩, rfl, rfl⟩
  · intro resInv hresInv z hz
    rw [realJoint_divProtocol_eq]
    refine ⟨_, (PMF.mem_support_bind_iff _ _ _).mpr ⟨resInv, hresInv,
      (PMF.mem_support_map_iff _ _ _).mpr ⟨z, hz, rfl⟩⟩, rfl, rfl⟩

example [Fact (Nat.Prime 7)] :
    Game.SuccWithin (invSumErrorGame (fun _ => ZMod 7) (fun _ => 3))
      (fun n (q : ℕ) (A : ∀ _, ProbComp (Fin 3 → ZMod 7)) => (A n).IsQueryBounded q)
      (fun _ _ => 0) ∧
    Game.SuccWithin (invMulCheckErrorGame (fun _ => ZMod 7) (fun _ => 3))
      (fun n (q : ℕ) (A : ∀ _, ProbComp (Fin 3 → ZMod 7)) =>
        (A n).IsQueryBounded q ∧ ∀ x ∈ (ProbComp.eval (A n)).support, ∑ i : Fin 3, x i ≠ 0)
      (fun _ _ => 0) ∧
    Game.SuccWithin (divSumErrorGame (fun _ => ZMod 7) (fun _ => 2))
      (fun n (q : ℕ) (A : ∀ _, ProbComp (Fin 2 → ZMod 7 × ZMod 7)) => (A n).IsQueryBounded q)
      (fun _ _ => 0) ∧
    Game.SuccWithin (divClearDenomErrorGame (fun _ => ZMod 7) (fun _ => 2))
      (fun n (q : ℕ) (A : ∀ _, ProbComp (Fin 2 → ZMod 7 × ZMod 7)) =>
        (A n).IsQueryBounded q ∧
          ∀ ab ∈ (ProbComp.eval (A n)).support, ∑ i : Fin 2, (ab i).2 ≠ 0)
      (fun _ _ => 0) :=
  ⟨invSumError_succWithin _ _ _,
    invMulCheckError_succWithin _ _ _ (fun _ _ _ hw => hw.2),
    divSumError_succWithin _ _ _,
    divClearDenomError_succWithin _ _ _ (fun _ _ _ hw => hw.2)⟩

example [Fact (Nat.Prime 7)] :
    let Within : ℕ → ℕ → (∀ _ : ℕ, ProbComp (Fin 3 → ZMod 7)) → Prop :=
      fun n q A => (A n).IsQueryBounded q
    let Azero : ∀ _ : ℕ, ProbComp (Fin 3 → ZMod 7) :=
      fun _ => ProbComp.sampleAdditiveShares 3 (0 : ZMod 7)
    Within 0 1 Azero ∧
      Game.succProbability (invMulCheckErrorGame (fun _ => ZMod 7) (fun _ => 3) Azero 0) = 1 ∧
      ¬ Game.SuccWithin (invMulCheckErrorGame (fun _ => ZMod 7) (fun _ => 3)) Within
        (fun _ _ => 1 / 2) := by
  intro Within Azero
  have hq : Within 0 1 Azero :=
    (ProbComp.isCostBounded_sampleAdditiveShares_iff (fun _ => 1) 3 (0 : ZMod 7) 1).mpr le_rfl
  have hprob :
      Game.succProbability (invMulCheckErrorGame (fun _ => ZMod 7) (fun _ => 3) Azero 0) = 1 :=
    succProbability_invMulCheckErrorGame_eq_one _ _ 0 Azero fun x hx =>
      ProbComp.sum_sampleAdditiveShares (0 : ZMod 7) hx
  refine ⟨hq, hprob, Game.SuccWithin.not_of_lt 0 1 Azero hq ?_⟩
  rw [hprob]
  norm_num

example [Fact (Nat.Prime 7)] :
    let Within : ℕ → ℕ → (∀ _ : ℕ, ProbComp (Fin 2 → ZMod 7 × ZMod 7)) → Prop :=
      fun n q A => (A n).IsQueryBounded q
    let Abad : ∀ _ : ℕ, ProbComp (Fin 2 → ZMod 7 × ZMod 7) :=
      fun _ => pure ![(2, 3), (1, 4)]
    Within 0 0 Abad ∧
      Game.succProbability (divClearDenomErrorGame (fun _ => ZMod 7) (fun _ => 2) Abad 0) = 1 ∧
      ¬ Game.SuccWithin (divClearDenomErrorGame (fun _ => ZMod 7) (fun _ => 2)) Within
        (fun _ _ => 1 / 2) := by
  intro Within Abad
  have hq : Within 0 0 Abad := OracleComp.IsCostBounded.pure _ 0
  have hprob :
      Game.succProbability (divClearDenomErrorGame (fun _ => ZMod 7) (fun _ => 2) Abad 0) = 1 :=
    succProbability_divClearDenomErrorGame_eq_one _ _ 0 Abad fun ab hab => by
      simp only [Abad, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hab
      subst hab
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      refine ⟨rfl, fun h => by
        have hv := congrArg ZMod.val ((show (3 : ZMod 7) = 2 + 1 from rfl).trans h)
        rw [ZMod.val_zero] at hv
        cases hv⟩
  refine ⟨hq, hprob, Game.SuccWithin.not_of_lt 0 0 Abad hq ?_⟩
  rw [hprob]
  norm_num

/-! ### 3. Concrete simulation security and query-bounded `Game.IndistinguishableWithin` breaks -/

example [Fact (Nat.Prime 7)] :
    let WithinInv : ℕ → ℕ → (∀ _, JointDistinguisher (invSchedule (ZMod 7) 3) (fun _ => ZMod 7)
        (fun _ => Unit) (fun _ => ZMod 7) {0}) → Prop :=
      fun _ q D => ∀ k v, (D k v).IsQueryBounded q
    let WithinDiv : ℕ → ℕ → (∀ _, JointDistinguisher (divSchedule (ZMod 7) 3)
        (fun _ => ZMod 7 × ZMod 7) (divCoins 3) (fun _ => ZMod 7) {0, 1}) → Prop :=
      fun _ q D => ∀ k v, (D k v).IsQueryBounded q
    Game.IndistinguishableWithin
        (fun D n => jointIdealGame (invFunctionality (ZMod 7) 3) {0} (invSim (ZMod 7) 3 {0})
          ![1, 2, 1] (D n) n)
        (fun D n => jointRealGame (invProtocol (ZMod 7) 3) (invWorld (ZMod 7) 3) {0}
          ![1, 2, 1] (D n) n)
        WithinInv (fun _ _ => 0) ∧
      Game.IndistinguishableWithin
        (fun D n => jointIdealGame (divFunctionality (ZMod 7) 3) {0, 1}
          (divSim (ZMod 7) 3 {0, 1}) ![(2, 1), (3, 2), (1, 1)] (D n) n)
        (fun D n => jointRealGame (divProtocol (ZMod 7) 3) (invWorld (ZMod 7) 3) {0, 1}
          ![(2, 1), (3, 2), (1, 1)] (D n) n)
        WithinDiv (fun _ _ => 0) := by
  refine ⟨invProtocol_indistinguishableWithin (fun _ => ZMod 7) (fun _ => 3) (fun _ => {0})
      (fun _ => ![1, 2, 1]) (fun _ => ?_) _,
    divProtocol_indistinguishableWithin (fun _ => ZMod 7) (fun _ => 3) (fun _ => {0, 1})
      (fun _ => by decide) (fun _ => ![(2, 1), (3, 2), (1, 1)]) (fun _ => ?_) _⟩
  · rw [Fin.sum_univ_three]
    exact fun h => by
      have hv := congrArg ZMod.val
        ((show (4 : ZMod 7) = ![1, 2, 1] 0 + ![1, 2, 1] 1 + ![1, 2, 1] 2 from rfl).trans h)
      rw [ZMod.val_zero] at hv
      cases hv
  · rw [Fin.sum_univ_three]
    exact fun h => by
      have hv := congrArg ZMod.val
        ((show (4 : ZMod 7) =
          (![(2, 1), (3, 2), (1, 1)] 0).2 + (![(2, 1), (3, 2), (1, 1)] 1).2 +
            (![(2, 1), (3, 2), (1, 1)] 2).2 from rfl).trans h)
      rw [ZMod.val_zero] at hv
      cases hv

example [Fact (Nat.Prime 7)] :
    let D0 : ∀ _ : ℕ, JointDistinguisher (invSchedule (ZMod 7) 3) (fun _ => ZMod 7)
        (fun _ => Unit) (fun _ => ZMod 7) {0} :=
      fun _ => invZeroOpenDistinguisher (ZMod 7) 3 {0} ⟨0, by simp⟩
    let Within : ℕ → ℕ → (∀ _, JointDistinguisher (invSchedule (ZMod 7) 3) (fun _ => ZMod 7)
        (fun _ => Unit) (fun _ => ZMod 7) {0}) → Prop :=
      fun _ q D => ∀ k v, (D k v).IsQueryBounded q
    sumInboxMsgs (0 : Fin 3) [(0, 0), (1, 0)] ((fun _ => (2 : ZMod 7)), (fun _ => 5), ()) = 0 ∧
      Within 0 0 D0 ∧
      ¬ Game.IndistinguishableWithin
        (fun D n => jointIdealGame (invFunctionality (ZMod 7) 3) {0} (invSim (ZMod 7) 3 {0})
          ![1, 2, 4] (D n) n)
        (fun D n => jointRealGame (invProtocol (ZMod 7) 3) (invWorld (ZMod 7) 3) {0}
          ![1, 2, 4] (D n) n)
        Within (fun _ _ => 1 / 2) ∧
      ¬ Game.IndistinguishableWithin
        (fun D n => jointRealGame (invProtocol (ZMod 7) 3) (invWorld (ZMod 7) 3) {0}
          ![1, 2, 4] (D n) n)
        (fun D n => jointRealGame (invProtocol (ZMod 7) 3) (invWorld (ZMod 7) 3) {0}
          ![1, 2, 5] (D n) n)
        Within (fun _ _ => 1 / 2) := by
  intro D0 Within
  have hD : ∀ k v, (D0 k v).IsQueryBounded 0 := fun _ _ => by
    dsimp only [D0, invZeroOpenDistinguisher]
    exact OracleComp.IsCostBounded.pure _ 0
  have hz : ∑ i : Fin 3, (![1, 2, 4] : Fin 3 → ZMod 7) i = 0 := by
    simp [Fin.sum_univ_three]
    rfl
  have hnz : ∑ i : Fin 3, (![1, 2, 5] : Fin 3 → ZMod 7) i ≠ 0 := by
    rw [Fin.sum_univ_three]
    exact fun h => by
      have hv : (1 : ZMod 7).val = (0 : ZMod 7).val :=
        (congrArg ZMod.val (show (1 : ZMod 7) = 1 + 2 + 5 from rfl)).trans (congrArg ZMod.val h)
      simp at hv
  refine ⟨by simp [sumInboxMsgs]; rfl, hD,
    Game.IndistinguishableWithin.not_of_lt 0 0 D0 hD ?_,
    Game.IndistinguishableWithin.not_of_lt 0 0 D0 hD ?_⟩
  · rw [show Game.advantage _ _ = 1 from
      advantage_invProtocol_zero_sum_eq_one ⟨0, by simp⟩ ![1, 2, 4] hz]
    norm_num
  · rw [show Game.advantage _ _ = 1 from
      advantage_invReal_zero_vs_nonzero_eq_one ⟨0, by simp⟩ ![1, 2, 4] ![1, 2, 5] hz hnz]
    norm_num

example [Fact (Nat.Prime 7)] :
    let D0 : ∀ _ : ℕ, JointDistinguisher (divSchedule (ZMod 7) 2) (fun _ => ZMod 7 × ZMod 7)
        (divCoins 2) (fun _ => ZMod 7) {0} :=
      fun _ => divZeroDenomDistinguisher (ZMod 7) 2 {0} ⟨0, by simp⟩
    let Within : ℕ → ℕ → (∀ _, JointDistinguisher (divSchedule (ZMod 7) 2)
        (fun _ => ZMod 7 × ZMod 7) (divCoins 2) (fun _ => ZMod 7) {0}) → Prop :=
      fun _ q D => ∀ k v, (D k v).IsQueryBounded q
    Within 0 0 D0 ∧
      ¬ Game.IndistinguishableWithin
        (fun D n => jointIdealGame (divFunctionality (ZMod 7) 2) {0} (divSim (ZMod 7) 2 {0})
          ![(2, 3), (1, 4)] (D n) n)
        (fun D n => jointRealGame (divProtocol (ZMod 7) 2) (invWorld (ZMod 7) 2) {0}
          ![(2, 3), (1, 4)] (D n) n)
        Within (fun _ _ => 1 / 2) := by
  intro D0 Within
  have hD : ∀ k v, (D0 k v).IsQueryBounded 0 := fun _ _ => by
    dsimp only [D0, divZeroDenomDistinguisher]
    exact OracleComp.IsCostBounded.pure _ 0
  have hb : ∑ i : Fin 2, ((![(2, 3), (1, 4)] : Fin 2 → ZMod 7 × ZMod 7) i).2 = 0 := by
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    rfl
  refine ⟨hD, Game.IndistinguishableWithin.not_of_lt 0 0 D0 hD ?_⟩
  rw [show Game.advantage _ _ = 1 from
    advantage_divProtocol_zero_denom_eq_one ⟨0, by simp⟩ ![(2, 3), (1, 4)] hb]
  norm_num

example [Fact (Nat.Prime 2)] :
    let D2 : ∀ _ : ℕ, JointDistinguisher (divSchedule (ZMod 2) 2) (fun _ => ZMod 2 × ZMod 2)
        (divCoins 2) (fun _ => ZMod 2) Finset.univ :=
      fun _ => divUnivInvSumDistinguisher (ZMod 2) 2 Finset.univ rfl
    let Within : ℕ → ℕ → (∀ _, JointDistinguisher (divSchedule (ZMod 2) 2)
        (fun _ => ZMod 2 × ZMod 2) (divCoins 2) (fun _ => ZMod 2) Finset.univ) → Prop :=
      fun _ q D => ∀ k v, (D k v).IsQueryBounded q
    Game.advantage
        (jointIdealGame (divFunctionality (ZMod 2) 2) Finset.univ (divSim (ZMod 2) 2 Finset.univ)
          ![(1, 1), (0, 0)] (D2 0) 0)
        (jointRealGame (divProtocol (ZMod 2) 2) (invWorld (ZMod 2) 2) Finset.univ
          ![(1, 1), (0, 0)] (D2 0) 0) = (1 / 2 : ℝ≥0) ∧
      ¬ Game.IndistinguishableWithin
        (fun D n => jointIdealGame (divFunctionality (ZMod 2) 2) Finset.univ
          (divSim (ZMod 2) 2 Finset.univ) ![(1, 1), (0, 0)] (D n) n)
        (fun D n => jointRealGame (divProtocol (ZMod 2) 2) (invWorld (ZMod 2) 2) Finset.univ
          ![(1, 1), (0, 0)] (D n) n)
        Within (fun _ _ => 1 / 3) := by
  intro D2 Within
  have hD : ∀ k v, (D2 k v).IsQueryBounded 0 := fun _ _ => by
    dsimp only [D2, divUnivInvSumDistinguisher]
    exact OracleComp.IsCostBounded.pure _ 0
  have hadv :
      Game.advantage
        (jointIdealGame (divFunctionality (ZMod 2) 2) Finset.univ (divSim (ZMod 2) 2 Finset.univ)
          ![(1, 1), (0, 0)] (D2 0) 0)
        (jointRealGame (divProtocol (ZMod 2) 2) (invWorld (ZMod 2) 2) Finset.univ
          ![(1, 1), (0, 0)] (D2 0) 0) = (1 / 2 : ℝ≥0) := by
    rw [advantage_divProtocol_univ_eq (by decide) rfl ![(1, 1), (0, 0)], ZMod.card,
      ← NNReal.coe_inj, NNReal.coe_sub (inv_le_one_of_one_le₀ (by norm_num))]
    push_cast; norm_num
  refine ⟨hadv, Game.IndistinguishableWithin.not_of_lt 0 0 D2 hD ?_⟩
  rw [hadv]
  norm_num

example [Fact (Nat.Prime 7)] :
    let D7 : ∀ _ : ℕ, JointDistinguisher (divSchedule (ZMod 7) 3) (fun _ => ZMod 7 × ZMod 7)
        (divCoins 3) (fun _ => ZMod 7) Finset.univ :=
      fun _ => divUnivInvSumDistinguisher (ZMod 7) 3 Finset.univ rfl
    let Within : ℕ → ℕ → (∀ _, JointDistinguisher (divSchedule (ZMod 7) 3)
        (fun _ => ZMod 7 × ZMod 7) (divCoins 3) (fun _ => ZMod 7) Finset.univ) → Prop :=
      fun _ q D => ∀ k v, (D k v).IsQueryBounded q
    Game.advantage
        (jointIdealGame (divFunctionality (ZMod 7) 3) Finset.univ (divSim (ZMod 7) 3 Finset.univ)
          ![(2, 1), (1, 1), (0, 1)] (D7 0) 0)
        (jointRealGame (divProtocol (ZMod 7) 3) (invWorld (ZMod 7) 3) Finset.univ
          ![(2, 1), (1, 1), (0, 1)] (D7 0) 0) = (6 / 7 : ℝ≥0) ∧
      ¬ Game.IndistinguishableWithin
        (fun D n => jointIdealGame (divFunctionality (ZMod 7) 3) Finset.univ
          (divSim (ZMod 7) 3 Finset.univ) ![(2, 1), (1, 1), (0, 1)] (D n) n)
        (fun D n => jointRealGame (divProtocol (ZMod 7) 3) (invWorld (ZMod 7) 3) Finset.univ
          ![(2, 1), (1, 1), (0, 1)] (D n) n)
        Within (fun _ _ => 5 / 6) := by
  intro D7 Within
  have hD : ∀ k v, (D7 k v).IsQueryBounded 0 := fun _ _ => by
    dsimp only [D7, divUnivInvSumDistinguisher]
    exact OracleComp.IsCostBounded.pure _ 0
  have hadv :
      Game.advantage
        (jointIdealGame (divFunctionality (ZMod 7) 3) Finset.univ (divSim (ZMod 7) 3 Finset.univ)
          ![(2, 1), (1, 1), (0, 1)] (D7 0) 0)
        (jointRealGame (divProtocol (ZMod 7) 3) (invWorld (ZMod 7) 3) Finset.univ
          ![(2, 1), (1, 1), (0, 1)] (D7 0) 0) = (6 / 7 : ℝ≥0) := by
    rw [advantage_divProtocol_univ_eq (by decide) rfl ![(2, 1), (1, 1), (0, 1)], ZMod.card,
      ← NNReal.coe_inj, NNReal.coe_sub (inv_le_one_of_one_le₀ (by norm_num))]
    push_cast; norm_num
  refine ⟨hadv, Game.IndistinguishableWithin.not_of_lt 0 0 D7 hD ?_⟩
  rw [hadv]
  norm_num

end CslibFrontierTests.Crypto.ConcreteMpcBarIlanBeaver
