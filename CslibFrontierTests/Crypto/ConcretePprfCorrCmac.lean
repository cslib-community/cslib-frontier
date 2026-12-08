/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

import CslibFrontier.Crypto.Computational.CMAC.SingleMaskConcrete
import CslibFrontier.Crypto.Computational.CorrelationRobust.Concrete
import CslibFrontier.Crypto.Primitives.PuncturablePRF.Concrete
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.NormNum

/-!
# Checked tests for concrete PPRF, correlation robustness, and single-mask CMAC

1. `CslibFrontier.Crypto.Primitives.PuncturablePRF.Concrete`: the test-local expanding duplicating
   generator `pprfDupGenerator` is broken by `pprfLeafEqTest` (`19`-gate bound at `κ = 3`,
   advantage `≥ 7 / 8`, refutation of a circuit-bounded `Game.IndistinguishableWithin` bound, and
   the `κ = 0` boundary with advantage `0`).
2. `CslibFrontier.Crypto.Computational.CorrelationRobust.Concrete`: `IsPPT` exponential-batch
   refutation at `m k = 2 ^ k` for the shift-coherent `headHash`, its batch-`2` advantage
   `≥ 1 / 2`, and `¬ CorrelationRobust headHash`.
3. `CslibFrontier.Crypto.Computational.CMAC.SingleMaskConcrete`: single-mask (`k₁ = k₂`) collision
   on `xnorFamily` at `n = 4, ℓ = 2` (exact advantage `15 / 16`), the asymptotic and
   `Game.WithinQueries` separations, and sharp `n = 0` / `ℓ = 0` domain-validity checks.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcretePprfCorrCmac

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal ENNReal

/-! ### 1. Puncturable PRF leaf-equality separation -/

section PuncturablePRF

open Cslib.Circuits Cslib.Circuits.Boolean

/-- Test-local expanding length-doubling non-PRG `s ↦ (s, s)` copying its `κ`-bit seed. -/
private def pprfDupGenerator (κ : ℕ) : PRG.Generator (BitString κ) (BitString (2 * κ)) :=
  ⟨fun s => BitString.blocksEquiv.symm fun _ => s⟩

private theorem isExpanding_pprfDupGenerator {κ : ℕ} (hκ : 0 < κ) :
    (pprfDupGenerator κ).IsExpanding := by
  simp only [PRG.Generator.IsExpanding, BitString.card]
  exact Nat.pow_lt_pow_right one_lt_two (by omega)

private theorem sub_le_advantage_pprfLeafEqTest_pprfDupGenerator (κ : ℕ) {n : ℕ} (hn : 0 < n)
    (xStar : BitString n) :
    1 - ((2 : ℝ≥0) ^ κ)⁻¹ ≤
      Game.advantage
        ((pprfRealDist (pprfDupGenerator κ) xStar).bind fun p =>
          PMF.pure (pprfLeafEqTest hn (packPPRF p.fst.copath p.snd)))
        ((pprfIdealDist (pprfDupGenerator κ) xStar).bind fun p =>
          PMF.pure (pprfLeafEqTest hn (packPPRF p.fst.copath p.snd))) := by
  have hge := advantage_pprfLeafTest_ge (c := 1) hn (pprfDupGenerator κ) xStar
    (fun a b => decide (a = b)) (fun s => by simp [pprfDupGenerator]) fun sib => by
      have hfilt : (Finset.univ.filter fun y : BitString κ => decide (sib = y) = true) =
          {sib} := by
        ext y
        simp [eq_comm]
      rw [hfilt, Finset.card_singleton]
  simpa only [pprfLeafEqTest, Nat.cast_one, one_div] using hge

/-- `pprfDupGenerator` refutes every circuit-bounded selective-privacy bound `ε k t` below
`1 - 2 ^ (-κ k)` once `t` admits the `6 * κ k + 1`-gate leaf-equality test. -/
private theorem not_indistinguishableWithin_pprfSelective_pprfDupGenerator {κ n : ℕ → ℕ}
    (xStar : ∀ k, BitString (n k)) {ε : ℕ → ℕ → ℝ≥0} {k t : ℕ}
    (hn : 0 < n k) (ht : 6 * κ k + 1 ≤ t) (hε : ε k t < 1 - ((2 : ℝ≥0) ^ κ k)⁻¹) :
    ¬ Game.IndistinguishableWithin
      (fun (D : ∀ j, PRG.Adversary (BitString ((n j + 1) * κ j))) k =>
        (pprfRealDist (pprfDupGenerator (κ k)) (xStar k)).bind fun p =>
          D k (packPPRF p.fst.copath p.snd))
      (fun (D : ∀ j, PRG.Adversary (BitString ((n j + 1) * κ j))) k =>
        (pprfIdealDist (pprfDupGenerator (κ k)) (xStar k)).bind fun p =>
          D k (packPPRF p.fst.copath p.snd))
      (fun j s (D : ∀ i, PRG.Adversary (BitString ((n i + 1) * κ i))) =>
        PRG.IsCircuitTest s (D j)) ε := by
  intro hind
  classical
  let D : ∀ j, PRG.Adversary (BitString ((n j + 1) * κ j)) := fun j =>
    if h : 0 < n j then fun z => PMF.pure (pprfLeafEqTest h z) else fun _ => PMF.pure false
  have hDkEq : D k = fun z => PMF.pure (pprfLeafEqTest hn z) := by simp [D, hn]
  have hDk : PRG.IsCircuitTest t (D k) :=
    ⟨pprfLeafEqTest hn, (complexity_pprfLeafEqTest_le hn).trans ht, hDkEq⟩
  have hadv := hind k t D hDk
  dsimp only at hadv
  rw [hDkEq] at hadv
  have hge := sub_le_advantage_pprfLeafEqTest_pprfDupGenerator (κ k) hn (xStar k)
  exact absurd (hge.trans hadv) (not_le_of_gt hε)

example : (pprfDupGenerator 3).IsExpanding := isExpanding_pprfDupGenerator (by decide)

example :
    complexity interpretation (single (pprfLeafEqTest (κ := 3) (n := 2) (by decide))) ≤ 19 := by
  have hle := complexity_pprfLeafEqTest_le (κ := 3) (n := 2) (by decide)
  omega

example (xStar : BitString 2) :
    (7 / 8 : ℝ≥0) ≤
      Game.advantage
        ((pprfRealDist (pprfDupGenerator 3) xStar).bind fun p =>
          PMF.pure (pprfLeafEqTest (by decide : 0 < 2) (packPPRF p.fst.copath p.snd)))
        ((pprfIdealDist (pprfDupGenerator 3) xStar).bind fun p =>
          PMF.pure (pprfLeafEqTest (by decide : 0 < 2) (packPPRF p.fst.copath p.snd))) := by
  have hge := sub_le_advantage_pprfLeafEqTest_pprfDupGenerator 3 (by decide : 0 < 2) xStar
  have hval : 1 - ((2 : ℝ≥0) ^ 3)⁻¹ = (7 / 8 : ℝ≥0) := by
    rw [← NNReal.coe_inj, NNReal.coe_sub (by rw [← NNReal.coe_le_coe]; norm_num)]
    norm_num
  simpa only [hval] using hge

example :
    ¬ Game.IndistinguishableWithin
      (fun (D : ∀ _ : ℕ, PRG.Adversary (BitString ((2 + 1) * 3))) k =>
        (pprfRealDist (pprfDupGenerator 3) (fun _ : Fin 2 => false)).bind fun p =>
          D k (packPPRF p.fst.copath p.snd))
      (fun (D : ∀ _ : ℕ, PRG.Adversary (BitString ((2 + 1) * 3))) k =>
        (pprfIdealDist (pprfDupGenerator 3) (fun _ : Fin 2 => false)).bind fun p =>
          D k (packPPRF p.fst.copath p.snd))
      (fun j s (D : ∀ _ : ℕ, PRG.Adversary (BitString ((2 + 1) * 3))) =>
        PRG.IsCircuitTest s (D j))
      (fun _ _ => (1 / 2 : ℝ≥0)) :=
  not_indistinguishableWithin_pprfSelective_pprfDupGenerator
    (κ := fun _ => 3) (n := fun _ => 2) (fun _ _ => false)
    (k := 0) (t := 19) (by decide) (by omega)
    (by rw [← NNReal.coe_lt_coe, NNReal.coe_sub (by rw [← NNReal.coe_le_coe]; norm_num)]; norm_num)

example :
    Game.advantage
        ((pprfRealDist (pprfDupGenerator 0) (fun _ : Fin 2 => false)).bind fun p =>
          PMF.pure (pprfLeafEqTest (by decide : 0 < 2) (packPPRF p.fst.copath p.snd)))
        ((pprfIdealDist (pprfDupGenerator 0) (fun _ : Fin 2 => false)).bind fun p =>
          PMF.pure (pprfLeafEqTest (by decide : 0 < 2) (packPPRF p.fst.copath p.snd))) = 0 := by
  have heq :
      ((pprfRealDist (pprfDupGenerator 0) (fun _ : Fin 2 => false)).bind fun p =>
          PMF.pure (pprfLeafEqTest (by decide : 0 < 2) (packPPRF p.fst.copath p.snd))) =
        ((pprfIdealDist (pprfDupGenerator 0) (fun _ : Fin 2 => false)).bind fun p =>
          PMF.pure (pprfLeafEqTest (by decide : 0 < 2) (packPPRF p.fst.copath p.snd))) := by
    simp only [pprfRealDist, pprfIdealDist, PMF.bind_map, PMF.bind_bind, Function.comp_def]
    refine (congrArg (PMF.bind _) (funext fun k => ?_)).symm
    have hconst :
        (fun y : BitString 0 => PMF.pure (pprfLeafEqTest (by decide : 0 < 2)
          (packPPRF (ggmPuncture (pprfDupGenerator 0) k (fun _ : Fin 2 => false)).copath y))) =
          fun _ => PMF.pure (pprfLeafEqTest (by decide : 0 < 2)
            (packPPRF (ggmPuncture (pprfDupGenerator 0) k (fun _ : Fin 2 => false)).copath
              (GGM.evalBits (pprfDupGenerator 0) k (fun _ : Fin 2 => false)))) :=
      funext fun y => by
        rw [Subsingleton.elim y (GGM.evalBits (pprfDupGenerator 0) k (fun _ : Fin 2 => false))]
    rw [hconst, PMF.bind_const]
  rw [heq, Game.advantage_self]

end PuncturablePRF

/-! ### 2. Correlation robustness separations -/

section CorrelationRobust

open Cslib.Crypto.CorrelationRobust

/-- First-bit shift-coherent test hash returning `false` on `[]`. -/
private def headHash (xs : List Bool) : Bool := xs.headD false

private theorem polyTime_headHash : ComputableInPolyTime headHash encBits encBool := by
  unfold headHash
  polytime

private theorem headHash_shiftCoherent (k : ℕ) (s : BitString k) :
    ∃ b : Bool, ∀ t : BitString k,
      headHash (List.ofFn (t + s)) = xor (headHash (List.ofFn t)) b := by
  cases k with
  | zero => exact ⟨false, fun t => by simp [headHash]⟩
  | succ m => exact ⟨s 0, fun t => by simp [headHash, List.ofFn_succ]; rfl⟩

example :
    ∃ D : Distinguisher (fun k => 2 ^ k), D.IsPPT ∧
      (31 / 32 : ℝ≥0) ≤ advantage (atLevel headHash 3 (2 ^ 3)) (D 3) := by
  obtain ⟨D, hD, hge⟩ := exists_ppt_distinguisher_twoPow_ge polyTime_headHash
  refine ⟨D, hD, ?_⟩
  have h3 := hge 3
  have hval : 1 - (2 : ℝ≥0) ^ 3 / (2 : ℝ≥0) ^ (2 ^ 3) = (31 / 32 : ℝ≥0) := by
    rw [← NNReal.coe_inj, NNReal.coe_sub (by rw [← NNReal.coe_le_coe]; norm_num)]
    norm_num
  simpa only [hval] using h3

example :
    (shiftCoherentDistinguisher headHash (fun _ => 2)).IsPPT ∧
      (1 / 2 : ℝ≥0) ≤ advantage (atLevel headHash 4 2)
        (shiftCoherentDistinguisher headHash (fun _ => 2) 4) := by
  have hsub := sub_le_advantage_shiftCoherentDistinguisher (fun _ => 2) 4
    (headHash_shiftCoherent 4)
  have hval : 1 - (2 : ℝ≥0) / (2 : ℝ≥0) ^ 2 = (1 / 2 : ℝ≥0) := by
    rw [← NNReal.coe_inj, NNReal.coe_sub (by rw [← NNReal.coe_le_coe]; norm_num)]
    norm_num
  exact ⟨isPPT_shiftCoherentDistinguisher polyTime_headHash _, by simpa only [hval] using hsub⟩

example : ¬ CorrelationRobust headHash :=
  not_correlationRobust_of_shiftCoherent (Filter.Frequently.of_forall headHash_shiftCoherent)

end CorrelationRobust

/-! ### 3. Single-mask CMAC 2-query collision attack -/

section CMAC

/-- Toy block family `F_k(x) = ¬(k ⊕ x)` for concrete CMAC tests. -/
private def xnorFamily (key query : List Bool) : List Bool :=
  List.zipWith (fun k q => !(xor k q)) key query

example :
    PRF.cmacSingleMaskWord 4 [true, false, true, false] [] =
      PRF.cmacSingleMaskWord 4 [true, false, true, false] [true, false, false, false] := by
  decide

example :
    Game.advantage
        (ProbComp.eval (PRF.randomizedPrecompositionRealGame BitString.sampleList
          (PRF.boundedBitWordValid id (fun _ => 2)) PRF.cmacSingleMaskWord
          (cbcMacFamily xnorFamily) cmacSingleMaskCollisionAdv 4))
        (ProbComp.eval (prfIdealGameOn (PRF.boundedBitWordValid id (fun _ => 2)) id
          cmacSingleMaskCollisionAdv 4)) =
      (15 / 16 : ℝ≥0) := by
  rw [advantage_cmacSingleMaskCollisionAdv_eq (fun _ => 2) (by decide) (by decide),
    ← NNReal.coe_inj, NNReal.coe_sub (by rw [← NNReal.coe_le_coe]; norm_num)]
  norm_num

example :
    ¬ Game.Indistinguishable
      (fun A n => ProbComp.eval (PRF.randomizedPrecompositionRealGame BitString.sampleList
        (PRF.boundedBitWordValid id (fun _ => 2)) PRF.cmacSingleMaskWord
        (cbcMacFamily xnorFamily) A n))
      (fun A n => ProbComp.eval (prfIdealGameOn (PRF.boundedBitWordValid id (fun _ => 2)) id A n))
      (IsOraclePPT (Operation := Unit) encBool) :=
  not_indistinguishable_cmacSingleMask (fun _ => 2) (Filter.Frequently.of_forall fun _ => by decide)

example :
    ¬ Game.IndistinguishableWithin
      (fun A n => ProbComp.eval (PRF.randomizedPrecompositionRealGame BitString.sampleList
        (PRF.boundedBitWordValid id (fun _ => 2)) PRF.cmacSingleMaskWord
        (cbcMacFamily xnorFamily) A n))
      (fun A n => ProbComp.eval (prfIdealGameOn (PRF.boundedBitWordValid id (fun _ => 2)) id A n))
      Game.WithinQueries (fun _ _ => (1 / 2 : ℝ≥0)) :=
  not_indistinguishableWithin_cmacSingleMask_queries (fun _ => 2) (n := 4) (by decide) (by decide)
    (by rw [← NNReal.coe_lt_coe, NNReal.coe_sub (by rw [← NNReal.coe_le_coe]; norm_num)]; norm_num)

example : PRF.boundedBitWordValid id (fun _ => 0) 4 [true] = false := by decide
example : PRF.boundedBitWordValid id (fun _ => 2) 0 [] = false := by decide

end CMAC

end CslibFrontierTests.Crypto.ConcretePprfCorrCmac
