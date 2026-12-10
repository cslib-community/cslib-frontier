/-
Copyright (c) 2026 D-Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: D-Diaa
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.DualLPN
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Crypto.Protocols.VOLE.PCG
import CslibFrontier.Probability.Product
import CslibFrontier.Tactic.RealizePPT

/-!
# Tests for regular dual LPN, subfield-VOLE PCG, and silent random OT

1. Non-vacuity of `Cslib.Crypto.RegularCode.DualLPN`: the all-zero code is distinguishable from
   uniform bit strings with advantage `1 / 2`.
2. Concrete efficiency check `zeroCode_isEfficient` and joint side-condition check
   `senderView_instantiation` for `pcgSenderView_indistinguishable`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.VOLEPCG

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.VOLE
open Cslib.Probability Turing.MultiTapeTM

section Nonvacuity

/-- A degenerate code with `1` block of depth `1`, syndrome length `1`, and zero column `[false]`.
-/
def zeroCode : RegularCode where
  blocks _ := 1
  blockDepth _ := 1
  length _ := 1
  column _ _ _ := [false]

theorem zeroCode_isEfficient : zeroCode.IsEfficient :=
  ⟨by unfold RegularCode.blocks zeroCode; realize_ppt,
   by unfold RegularCode.blockDepth zeroCode; realize_ppt,
   by unfold RegularCode.length zeroCode; realize_ppt,
   by unfold RegularCode.column zeroCode; realize_ppt⟩

/-- Accept when the first bit of the received word is `false`. -/
noncomputable def firstBitZero : Distinguisher :=
  fun _ w => pure !(w.headD true)

theorem firstBitZero_isPPT : IsPPT encBool firstBitZero := by
  realize_ppt [firstBitZero]

theorem eval_zeroCode_syndromeSample (n : ℕ) :
    ProbComp.eval (zeroCode.syndromeSample n) = PMF.pure [false] := by
  have hsyn (x : List Bool) : zeroCode.syndrome n [x] = [false] := by
    simp [RegularCode.syndrome, zeroCode, BitString.listXor]
  simp only [RegularCode.syndromeSample, show zeroCode.blocks n = 1 from rfl,
    show zeroCode.blockDepth n = 1 from rfl, OracleComp.replicate_succ,
    OracleComp.replicate_zero, map_pure, bind_pure_comp, Functor.map_map,
    ProbComp.eval_map, hsyn]
  exact PMF.map_const _ _

theorem distinguishingGame_zeroCode (n : ℕ) :
    distinguishingGame (ProbComp.eval (zeroCode.syndromeSample n)) (firstBitZero n) =
      PMF.pure true := by
  simp [distinguishingGame_eq_bind, eval_zeroCode_syndromeSample, firstBitZero]

theorem distinguishingGame_uniform_firstBitZero (n : ℕ) :
    distinguishingGame (BitString.uniformList (zeroCode.length n)) (firstBitZero n) =
      PMF.uniformOfFintype Bool := by
  have hbit : (PMF.uniformOfFintype (BitString 1)).map (fun u => u 0) =
      PMF.uniformOfFintype Bool := by
    rw [← Cslib.Probability.PMF.pi_uniformOfFintype, Cslib.Probability.PMF.pi_map_eval]
  have hnot : (PMF.uniformOfFintype Bool).map Bool.not = PMF.uniformOfFintype Bool := by
    ext b
    cases b <;> simp [PMF.map_apply, tsum_fintype, PMF.uniformOfFintype_apply]
  change distinguishingGame (BitString.uniformList 1) (firstBitZero n) = _
  simp only [distinguishingGame_eq_bind, BitString.uniformList, firstBitZero,
    PMF.monad_bind_eq_bind, PMF.bind_map, Function.comp_def, ProbComp.eval_pure,
    List.ofFn_succ, List.ofFn_zero, List.headD_cons]
  change ((PMF.uniformOfFintype (BitString 1)).bind (PMF.pure ∘ (Bool.not ∘ fun u => u 0))) = _
  rw [PMF.bind_pure_comp, ← PMF.map_comp, hbit, hnot]

/-- **Non-vacuity of `RegularCode.DualLPN`**: `zeroCode` has distinguishing advantage `1 / 2` at
every security parameter. -/
theorem not_dualLPN_zeroCode : ¬ zeroCode.DualLPN := by
  intro h
  have hneg := h firstBitZero firstBitZero_isPPT
  simp only [distinguishingGame_zeroCode, distinguishingGame_uniform_firstBitZero] at hneg
  refine not_negligible_const ?_ hneg
  norm_num [Game.advantage, Game.succProbability, PMF.uniformOfFintype_apply,
    ENNReal.toNNReal_ofNat]

end Nonvacuity

section SideConditions

/-- All-false `n`-bit key family for checking the concrete side conditions of the PCG theorems. -/
def zeroDelta (n : ℕ) : List Bool := List.replicate n false

theorem zeroDelta_polyTime : ComputableInPolyTime zeroDelta encUnary encBits := by
  unfold zeroDelta
  realize_ppt

theorem zeroDelta_length (n : ℕ) : (zeroDelta n).length = n :=
  List.length_replicate

/-- Concrete side conditions of `pcgSenderView_indistinguishable` are jointly satisfiable for
`zeroCode` and `zeroDelta` given a PRG. -/
theorem senderView_instantiation {generator : List Bool → List Bool}
    (hprg : PseudorandomGenerator generator (fun n => 2 * n + 2)) :
    ComputationallyIndistinguishable (pcgSenderView generator zeroCode zeroDelta)
      (fun n => BitString.uniformList
        (zeroCode.blocks n *
          (n + zeroCode.blockDepth n * (n + 2) + n + zeroCode.blockDepth n))) :=
  pcgSenderView_indistinguishable hprg zeroCode_isEfficient.blocks zeroCode_isEfficient.blockDepth
    zeroDelta_polyTime zeroDelta_length

end SideConditions

end CslibFrontierTests.Crypto.VOLEPCG
