/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.PseudorandomFunction.CircuitLowerBound.Concrete
import Mathlib.Tactic.NormNum

/-!
# Concrete tests for the Boolean-PRF `2n - 2` circuit lower bound

Substantive finite instantiations of concrete `Game.WithinQueries` bounds and attacks from
`CslibFrontier.Crypto.Computational.PseudorandomFunction.CircuitLowerBound.Concrete`:

* verifying that `zeroInputDistinguisher false` genuinely rejects empty oracle replies `[]`,
  achieves exact ideal acceptance `1 / 2` and advantage `1 / 2` in `1` query, and refutes
  `(Game.WithinQueries, fun _ _ => 1 / 4)` for the all-`false` ensemble;
* refuting `(Game.WithinQueries, fun _ _ => 1 / 4)` at `n = 2` (`q = 2 * 2 ^ 2`) against the
  projection ensemble via `isolatedVarDistinguisher`;
* exercising `exists_mem_support_two_mul_sub_two_le_complexity_withinQueries` and
  `prob_complexity_lt_two_mul_sub_two_le_withinQueries` at the non-trivial `n = 62` threshold
  (both unconditionally for the uniform Boolean ensemble and with `ε = 1 / 100`), showing a
  `62`-bit Boolean function requires at least `2 * 62 - 2 = 122` `B₂` gates, and verifying
  `indistinguishableWithin_booleanPRF_withinQueries_of_prf` against a concrete `0`-query PRF
  instance at `n = 2`.

All declarations in this test module are `private` (`0` exported declarations).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcretePrfCircuitLowerBound

open Cslib Cslib.Crypto Cslib.Circuits Cslib.Probability
open scoped NNReal

private def proj0Circuit2 : Circuit (fullSignature 2 Bool) 2 1 :=
  ⟨Program.empty, fun _ => Wire.input 0⟩

private theorem proj0Circuit2_computes :
    proj0Circuit2.Computes fullInterpretation
      (single (fun x : BitString 2 => x ⟨0, by decide⟩)) := by
  intro x
  funext j
  fin_cases j
  simp only [Circuit.eval, proj0Circuit2, Program.trace, Function.comp_apply, Wire.elim_input,
    single]
  rfl

private theorem proj0Circuit2_hasIsolatedVar : proj0Circuit2.HasIsolatedVar := by
  refine ⟨1, ?_, ?_⟩
  · rfl
  · intro h
    rw [Circuit.outputsFinset, Finset.mem_image] at h
    obtain ⟨j, -, hj⟩ := h
    exact absurd (congrArg Fin.val (Wire.input.inj hj)) (by decide)

/-- `zeroInputDistinguisher false` genuinely rejects an empty oracle reply `[]`. -/
private theorem test_zeroInputDistinguisher_rejects_empty :
    ProbComp.eval ((zeroInputDistinguisher false 2 []).run fun _ => pure []) =
      PMF.pure false := by
  simp only [zeroInputDistinguisher, ProbOracleComp.run, OracleComp.interpret_map,
    ProbOracleComp.interpret_query, map_pure, List.take_nil, List.headD_nil,
    Bool.not_false, ProbComp.eval_pure]
  rfl

/-- Concrete `1`-query `Game.WithinQueries` ideal probability (`1 / 2`), advantage (`1 / 2`), and
refutation against the constant-`false` ensemble using `zeroInputDistinguisher false`. -/
private theorem test_zeroInputDistinguisher_constFalse :
    let d : ∀ n, PMF (BitString n → Bool) := fun _ => PMF.pure (fun _ => false)
    Game.WithinQueries 2 1 (zeroInputDistinguisher false) ∧
      Game.succProbability (booleanPRFIdealGame (zeroInputDistinguisher false) 2) = 1 / 2 ∧
      Game.advantage (booleanPRFRealGame d (zeroInputDistinguisher false) 2)
          (booleanPRFIdealGame (zeroInputDistinguisher false) 2) = 1 / 2 ∧
      ¬ Game.IndistinguishableWithin (booleanPRFRealGame d) booleanPRFIdealGame
          Game.WithinQueries (fun _ _ => 1 / 4) := by
  intro d
  have hconst : ∀ f ∈ (d 2).support,
      f (BitString.ofList 2 (List.replicate 2 false)) = false := by
    intro f hf
    dsimp only [d] at hf
    rw [PMF.support_pure, Set.mem_singleton_iff] at hf
    rw [hf]
  have hw : Game.WithinQueries 2 1 (zeroInputDistinguisher false) :=
    isQueryBounded_zeroInputDistinguisher false 2 []
  have hadv := advantage_booleanPRFRealGame_zeroInputDistinguisher_eq_half false hconst
  refine ⟨hw, succProbability_booleanPRFIdealGame_zeroInputDistinguisher false 2, hadv, ?_⟩
  refine Game.IndistinguishableWithin.not_of_lt 2 1 (zeroInputDistinguisher false) hw ?_
  rw [hadv]
  norm_num

/-- Concrete `Game.WithinQueries` separation (`q = 2 * 2 ^ 2 = 8`) at `n = 2` for the
first-coordinate projection via `isolatedVarDistinguisher`. -/
private theorem test_isolatedVarDistinguisher_proj0 :
    let proj0 : ∀ n, BitString n → Bool :=
      fun n => if h : 0 < n then fun x => x ⟨0, h⟩ else fun _ => false
    Game.WithinQueries 2 (2 * 2 ^ 2) isolatedVarDistinguisher ∧
      ¬ Game.IndistinguishableWithin (booleanPRFRealGame fun k => PMF.pure (proj0 k))
          booleanPRFIdealGame Game.WithinQueries (fun _ _ => 1 / 4) := by
  intro proj0
  have hcomp : proj0Circuit2.Computes fullInterpretation (single (proj0 2)) := by
    have heq : proj0 2 = fun x : BitString 2 => x ⟨0, by decide⟩ := by
      funext x
      simp only [proj0, Nat.ofNat_pos, ↓reduceDIte]
    rw [heq]
    exact proj0Circuit2_computes
  refine ⟨isQueryBounded_isolatedVarDistinguisher 2 [],
    not_indistinguishableWithin_withinQueries_booleanPRF_of_hasIsolatedVar (n := 2) (by decide)
      (fun f hf => ?_) (by norm_num)⟩
  rw [PMF.support_pure, Set.mem_singleton_iff] at hf
  rw [hf]
  exact ⟨proj0Circuit2, hcomp, proj0Circuit2_hasIsolatedVar⟩

/-- Non-vacuous finite-`n` `B₂`-circuit gate lower bound at the threshold `n = 62`: for the
uniform Boolean ensemble (`0` advantage under `Game.WithinQueries`), the slack falls strictly below
`1`, yielding a `62`-bit function needing at least `2 * 62 - 2 = 122` gates. -/
private theorem test_complexity_lower_bound_n62 :
    ∃ f : BitString 62 → Bool,
      2 * 62 - 2 ≤ complexity (fullInterpretation (k := 2)) (single f) := by
  have hsec : Game.IndistinguishableWithin
      (booleanPRFRealGame fun n => PMF.uniformOfFintype (BooleanFunction n))
      booleanPRFIdealGame Game.WithinQueries (fun _ _ => 0) := fun _ _ _ _ => by
    simp only [booleanPRFRealGame, booleanPRFIdealGame, Game.advantage_self, le_refl]
  obtain ⟨f, -, hle⟩ := exists_mem_support_two_mul_sub_two_le_complexity_withinQueries hsec
    (n := 62) (by decide) (by norm_num)
  exact ⟨f, hle⟩

private theorem interpret_sumHandler_zero {α : Type}
    (o₁ o₂ : Unit × List Bool → ProbComp (List Bool))
    {prog : WordOracleComp Unit α} (h : prog.IsQueryBounded 0) :
    OracleComp.interpret (OracleComp.sumHandler ProbComp.unifFin o₁) prog =
      OracleComp.interpret (OracleComp.sumHandler ProbComp.unifFin o₂) prog := by
  have aux : ∀ {k} {p : WordOracleComp Unit α}, p.IsQueryBounded k → k = 0 →
      OracleComp.interpret (OracleComp.sumHandler ProbComp.unifFin o₁) p =
        OracleComp.interpret (OracleComp.sumHandler ProbComp.unifFin o₂) p := by
    intro k p hk
    induction hk with
    | pure a n => intro _; rfl
    | liftBind q cont n hcont ih =>
      intro hk0
      rcases q with m | _
      · simp only [OracleComp.interpret_bind, OracleComp.interpret_query, OracleComp.sumHandler]
        congr 1
        funext a
        exact ih a (by simpa only [Sum.elim_inl, Nat.add_zero] using hk0)
      · simp only [Sum.elim_inr] at hk0
        omega
  exact aux h rfl

/-- Concrete `0`-query `indistinguishableWithin_booleanPRF_withinQueries_of_prf` instantiation on
`fun key _ => key` at `n = 2` (giving `0` advantage against `0`-query distinguishers), paired
with `prob_complexity_lt_two_mul_sub_two_le_withinQueries` on the uniform `62`-bit Boolean
ensemble at `ε = 1 / 100` (`total < 1`). -/
private theorem test_withinQueries_firstBit_and_n62_slack :
    (∀ adv, Game.WithinQueries 2 0 adv →
      Game.advantage (booleanPRFRealGame (prfFirstBitEnsemble fun key _ => key) adv 2)
        (booleanPRFIdealGame adv 2) ≤ 0) ∧
      ((PMF.map
          (fun f : BooleanFunction 62 =>
            decide (complexity (fullInterpretation (k := 2)) (single f) < 2 * 62 - 2))
          (PMF.uniformOfFintype (BooleanFunction 62))) true).toNNReal < 1 := by
  have hprf : Game.IndistinguishableWithin
      (fun adv n => ProbComp.eval (prfRealGame id (fun key _ => key) adv n))
      (fun adv n => ProbComp.eval (prfIdealGame id id adv n))
      Game.WithinQueries (fun _ q => if q = 0 then 0 else 1) := by
    intro n q adv hq
    rcases Nat.eq_zero_or_pos q with rfl | hqp
    · have heq : ProbComp.eval (prfRealGame id (fun key _ => key) adv n) =
          ProbComp.eval (prfIdealGame id id adv n) := by
        simp only [prfRealGame, prfIdealGame, id_eq, ProbOracleComp.run, ProbComp.eval_bind]
        have h1 : ∀ key : List Bool,
            OracleComp.interpret (OracleComp.sumHandler ProbComp.unifFin
              fun req => pure (prfOracle (fun key _ => key) n key req.2)) (adv n []) =
            OracleComp.interpret (OracleComp.sumHandler ProbComp.unifFin
              fun _ => pure []) (adv n []) :=
          fun key => interpret_sumHandler_zero _ _ hq
        have h2 : ∀ table : BitString n → BitString n,
            OracleComp.interpret (OracleComp.sumHandler ProbComp.unifFin
              fun req => pure (randomFunctionOracle n table req.2)) (adv n []) =
            OracleComp.interpret (OracleComp.sumHandler ProbComp.unifFin
              fun _ => pure []) (adv n []) :=
          fun table => interpret_sumHandler_zero _ _ hq
        simp_rw [h1, h2, PMF.bind_const]
      simp only [↓reduceIte, heq, Game.advantage_self, le_refl]
    · simp only [hqp.ne', ↓reduceIte, Game.advantage_le_one]
  have hbool := indistinguishableWithin_booleanPRF_withinQueries_of_prf
    (family := fun key _ => key) (fun _ _ _ => rfl) hprf
  have hunif : Game.IndistinguishableWithin
      (booleanPRFRealGame fun n => PMF.uniformOfFintype (BooleanFunction n))
      booleanPRFIdealGame Game.WithinQueries (fun _ _ => (1 / 100 : ℝ≥0)) := fun _ _ _ _ => by
    simp only [booleanPRFRealGame, booleanPRFIdealGame, Game.advantage_self, zero_le]
  refine ⟨fun adv hq => ?_,
    (prob_complexity_lt_two_mul_sub_two_le_withinQueries hunif (by decide)).trans_lt (by norm_num)⟩
  simpa only [OfNat.ofNat_ne_zero, ↓reduceIte] using hbool 2 0 adv hq

end CslibFrontierTests.Crypto.ConcretePrfCircuitLowerBound
