/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

public import CslibFrontier.Crypto.Computational.CMAC.SingleMaskConcrete
public import CslibFrontier.Crypto.Computational.CorrelationRobust.Concrete
public import CslibFrontier.Crypto.Primitives.PuncturablePRF.Concrete
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.NormNum

/-!
# Ordinary-Import Client Tests for Concrete PPRF, Correlation Robustness, and CMAC

Exercises the three concrete security modules through ordinary `module` imports (without
`import all`):

1. `CslibFrontier.Crypto.Primitives.PuncturablePRF.Concrete`: concrete
   `Game.IndistinguishableWithin` transfers for deterministic and coin-randomized circuits
   (including the `n = 0` empty-tree boundary), plus concrete `κ = 3, n = 2` test-local
   duplicating generator (`pprfDupGenerator`) and `pprfLeafEqTest` (`19`-gate bound, advantage
   `≥ 7 / 8`, and `κ = 0` boundary).
2. `CslibFrontier.Crypto.Computational.CorrelationRobust.Concrete`: concrete-to-asymptotic
   `WithinLevelTime` bridge, universal finite `bruteForceAdversary` lower bound at `k = 2, m = 4`
   (`≥ 3 / 4`) and `k = 0, m = 0`, `IsPPT` exponential-batch refutation at `m k = 2 ^ k`, and
   concrete `IsPPT` refutations of `constFalseHash` (derived from
   `not_correlationRobust_of_shiftCoherent`) and `headHash` (shift-coherent).
3. `CslibFrontier.Crypto.Computational.CMAC.SingleMaskConcrete`: concrete single-mask
   (`k₁ = k₂`) 2-query PPT collision separation on `xnorFamily` at `n = 4, ℓ = 2` (exact
   advantage `15 / 16`), and sharp `n = 0` / `ℓ = 0` domain-validity checks.
-/

public section

namespace CslibFrontierTests.Crypto.ConcretePprfCorrCmac

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal ENNReal

/-! ### 1. Puncturable PRF concrete security and leaf-equality separation -/

section PuncturablePRF

open Cslib.Circuits Cslib.Circuits.Boolean

theorem pprf_selective_circuit_concrete
    (G : ∀ _k, PRG.Generator (BitString 4) (BitString (2 * 4)))
    (hG : Game.IndistinguishableWithin
      (fun (D : ∀ _j, PRG.Adversary (BitString (2 * 4))) j => (G j).realExperiment (D j))
      (fun (D : ∀ _j, PRG.Adversary (BitString (2 * 4))) j =>
        PRG.Generator.idealExperiment (D j))
      (fun j s (D : ∀ _i, PRG.Adversary (BitString (2 * 4))) => PRG.IsCircuitTest s (D j))
      (fun _ _ => (1 / 100 : ℝ≥0)))
    (k t : ℕ)
    (D : ∀ _j, PRG.Adversary (BitString ((3 + 1) * 4)))
    (hD : PRG.IsCircuitTest t (D k)) :
    Game.advantage
        (pprfSelectiveRealGame G (fun _ _ => true) D k)
        (pprfSelectiveIdealGame G (fun _ _ => true) D k) ≤
      (3 / 50 : ℝ≥0) := by
  have hind := indistinguishableWithin_pprfSelective_of_prgCircuit G (fun _ _ => true) hG k t D hD
  refine hind.trans_eq ?_
  rw [← NNReal.coe_inj]
  norm_num

theorem pprf_selective_randomized_concrete
    {κ n t : ℕ} (G : PRG.Generator (BitString κ) (BitString (2 * κ)))
    (hG : G.Secure
      (PRG.IsCircuitTest (t + (n + 1) * κ * (n * complexity interpretation ⇑G + 1)))
      (1 / 100 : ℝ≥0))
    (xStar : BitString n)
    {D : PRG.Adversary (BitString ((n + 1) * κ))}
    (hD : IsRandomizedCircuitTest (PMF.uniformOfFintype Bool) t D) :
    Game.advantage
        ((pprfRealDist G xStar).bind fun p => D (packPPRF p.fst.copath p.snd))
        ((pprfIdealDist G xStar).bind fun p => D (packPPRF p.fst.copath p.snd)) ≤
      2 * (n : ℝ≥0) * (1 / 100 : ℝ≥0) :=
  advantage_pprfSelective_randomizedCircuit_le G hG xStar hD

example (G : ∀ _k, PRG.Generator (BitString 4) (BitString (2 * 4)))
    (hG : Game.IndistinguishableWithin
      (fun (D : ∀ _j, PRG.Adversary (BitString (2 * 4))) j => (G j).realExperiment (D j))
      (fun (D : ∀ _j, PRG.Adversary (BitString (2 * 4))) j =>
        PRG.Generator.idealExperiment (D j))
      (fun j s (D : ∀ _i, PRG.Adversary (BitString (2 * 4))) => PRG.IsCircuitTest s (D j))
      (fun _ _ => (1 / 100 : ℝ≥0)))
    (k t : ℕ) (D : ∀ _j, PRG.Adversary (BitString ((0 + 1) * 4)))
    (hD : PRG.IsCircuitTest t (D k)) :
    Game.advantage
        (pprfSelectiveRealGame G (fun _ => Fin.elim0) D k)
        (pprfSelectiveIdealGame G (fun _ => Fin.elim0) D k) ≤ 0 := by
  have hind :=
    indistinguishableWithin_pprfSelective_of_prgCircuit G (fun _ => Fin.elim0) hG k t D hD
  simpa using hind

/-- Test-local expanding length-doubling non-PRG `s ↦ (s, s)` copying its `κ`-bit seed. -/
def pprfDupGenerator (κ : ℕ) : PRG.Generator (BitString κ) (BitString (2 * κ)) :=
  ⟨fun s => BitString.blocksEquiv.symm fun _ => s⟩

theorem isExpanding_pprfDupGenerator {κ : ℕ} (hκ : 0 < κ) :
    (pprfDupGenerator κ).IsExpanding := by
  simp only [PRG.Generator.IsExpanding, BitString.card]
  exact Nat.pow_lt_pow_right one_lt_two (by omega)

theorem sub_le_advantage_pprfLeafEqTest_pprfDupGenerator (κ : ℕ) {n : ℕ} (hn : 0 < n)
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

theorem not_indistinguishableWithin_pprfSelective_pprfDupGenerator {κ n : ℕ → ℕ}
    (xStar : ∀ k, BitString (n k)) {ε : ℕ → ℕ → ℝ≥0} {k t : ℕ}
    (hn : 0 < n k) (ht : 6 * κ k + 1 ≤ t) (hε : ε k t < 1 - ((2 : ℝ≥0) ^ κ k)⁻¹) :
    ¬ Game.IndistinguishableWithin
      (pprfSelectiveRealGame (fun j => pprfDupGenerator (κ j)) xStar)
      (pprfSelectiveIdealGame (fun j => pprfDupGenerator (κ j)) xStar)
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
  have hge := sub_le_advantage_pprfLeafEqTest_pprfDupGenerator (κ k) hn (xStar k)
  simp only [pprfSelectiveRealGame, pprfSelectiveIdealGame, hDkEq] at hadv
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
      (pprfSelectiveRealGame (fun _ => pprfDupGenerator 3) (fun _ _ => false))
      (pprfSelectiveIdealGame (fun _ => pprfDupGenerator 3) (fun _ _ => false))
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

/-! ### 2. Correlation robustness concrete bounds and separations -/

section CorrelationRobust

open Cslib.Crypto.CorrelationRobust

/-- Constant `false` length-invariant test hash. -/
def constFalseHash : List Bool → Bool := fun _ => false

/-- First-bit shift-coherent test hash returning `false` on `[]`. -/
def headHash (xs : List Bool) : Bool := xs.headD false

theorem polyTime_constFalseHash : ComputableInPolyTime constFalseHash encBits encBool := by
  unfold constFalseHash
  polytime

theorem polyTime_headHash : ComputableInPolyTime headHash encBits encBool := by
  unfold headHash
  polytime

theorem cr_of_withinLevelTime {hash : List Bool → Bool}
    (hpoly : ComputableInPolyTime hash encBits encBool)
    (hsec : ∀ m : ℕ → ℕ, PolynomiallyBounded m →
      ∃ ε : ℕ → ℕ → ℝ≥0,
        Game.IndistinguishableWithin
          (fun D k => realGame (atLevel hash k (m k)) (D k))
          (fun D k => idealGame (D k)) (WithinLevelTime m) ε ∧
        ∀ T : ℕ → ℕ, PolynomiallyBounded T → Negligible (fun k => ε k (T k))) :
    CorrelationRobust hash :=
  correlationRobust_of_indistinguishableWithin hpoly hsec

example (hash : List Bool → Bool) :
    (3 / 4 : ℝ≥0) ≤
      advantage (atLevel hash 2 4) (bruteForceAdversary (atLevel hash 2 4)) := by
  have hsub := sub_le_advantage_atLevel_bruteForce hash 2 4
  have hval : 1 - (2 : ℝ≥0) ^ 2 / (2 : ℝ≥0) ^ 4 = (3 / 4 : ℝ≥0) := by
    rw [← NNReal.coe_inj, NNReal.coe_sub (by rw [← NNReal.coe_le_coe]; norm_num)]
    norm_num
  simpa only [hval] using hsub

example (hash : List Bool → Bool) :
    0 ≤ advantage (atLevel hash 0 0) (bruteForceAdversary (atLevel hash 0 0)) := by
  have hsub := sub_le_advantage_atLevel_bruteForce hash 0 0
  have hval : 1 - (2 : ℝ≥0) ^ 0 / (2 : ℝ≥0) ^ 0 = (0 : ℝ≥0) := by
    rw [← NNReal.coe_inj, NNReal.coe_sub (by rw [← NNReal.coe_le_coe]; norm_num)]
    norm_num
  simpa only [hval] using hsub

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
    (1 / 2 : ℝ≥0) ≤ advantage (atLevel constFalseHash 4 2)
      (shiftCoherentDistinguisher constFalseHash (fun _ => 2) 4) := by
  have hsub := sub_le_advantage_shiftCoherentDistinguisher (hash := constFalseHash)
    (fun _ _ => ⟨false, fun _ => rfl⟩) (fun _ => 2) 4
  have hval : 1 - (2 : ℝ≥0) / (2 : ℝ≥0) ^ 2 = (1 / 2 : ℝ≥0) := by
    rw [← NNReal.coe_inj, NNReal.coe_sub (by rw [← NNReal.coe_le_coe]; norm_num)]
    norm_num
  simpa only [hval] using hsub

example : ¬ CorrelationRobust constFalseHash :=
  not_correlationRobust_of_shiftCoherent fun _ _ => ⟨false, fun _ => rfl⟩

example :
    (1 / 2 : ℝ≥0) ≤ advantage (atLevel headHash 4 2)
      (shiftCoherentDistinguisher headHash (fun _ => 2) 4) := by
  have hshift : ∀ (k : ℕ) (s : BitString k), ∃ b : Bool,
      ∀ t : BitString k, headHash (List.ofFn (t + s)) = xor (headHash (List.ofFn t)) b := by
    intro k s
    cases k with
    | zero => exact ⟨false, fun t => by simp [headHash]⟩
    | succ m =>
      exact ⟨s 0, fun t => by simp [headHash, List.ofFn_succ]; rfl⟩
  have hsub := sub_le_advantage_shiftCoherentDistinguisher hshift (fun _ => 2) 4
  have hval : 1 - (2 : ℝ≥0) / (2 : ℝ≥0) ^ 2 = (1 / 2 : ℝ≥0) := by
    rw [← NNReal.coe_inj, NNReal.coe_sub (by rw [← NNReal.coe_le_coe]; norm_num)]
    norm_num
  simpa only [hval] using hsub

example : ¬ CorrelationRobust headHash := by
  refine not_correlationRobust_of_shiftCoherent fun k s => ?_
  cases k with
  | zero => exact ⟨false, fun t => by simp [headHash]⟩
  | succ m =>
    exact ⟨s 0, fun t => by simp [headHash, List.ofFn_succ]; rfl⟩

end CorrelationRobust

/-! ### 3. Single-mask CMAC 2-query PPT collision attack -/

section CMAC

/-- Toy length-preserving block family `F_k(x) = ¬(k ⊕ x)` for concrete CMAC tests. -/
def xnorFamily (key query : List Bool) : List Bool :=
  List.zipWith (fun k q => !(xor k q)) key query

theorem length_xnorFamily (key query : List Bool) (h : query.length = key.length) :
    (xnorFamily key query).length = key.length := by
  simp [xnorFamily, h]

example :
    PRF.cmacSingleMaskWord 4 [true, false, true, false] [] =
      PRF.cmacSingleMaskWord 4 [true, false, true, false] [true, false, false, false] := by
  decide

example :
    ProbComp.eval (PRF.randomizedPrecompositionRealGame BitString.sampleList
      (PRF.boundedBitWordValid id (fun _ => 2)) PRF.cmacSingleMaskWord (cbcMacFamily xnorFamily)
      cmacSingleMaskCollisionAdv 4) = PMF.pure true :=
  eval_cmacSingleMaskRealGame_collisionAdv length_xnorFamily (fun _ => 2)
    (by decide) (by decide)

example :
    ProbComp.eval (prfIdealGameOn (PRF.boundedBitWordValid id (fun _ => 2)) id
      cmacSingleMaskCollisionAdv 4) true = ((16 : ℝ≥0∞))⁻¹ := by
  rw [eval_prfIdealGameOn_cmacSingleMaskCollisionAdv_true (fun _ => 2) (by decide) (by decide)]
  norm_num

example :
    Game.advantage
        (ProbComp.eval (PRF.randomizedPrecompositionRealGame BitString.sampleList
          (PRF.boundedBitWordValid id (fun _ => 2)) PRF.cmacSingleMaskWord
          (cbcMacFamily xnorFamily) cmacSingleMaskCollisionAdv 4))
        (ProbComp.eval (prfIdealGameOn (PRF.boundedBitWordValid id (fun _ => 2)) id
          cmacSingleMaskCollisionAdv 4)) =
      (15 / 16 : ℝ≥0) := by
  rw [advantage_cmacSingleMaskCollisionAdv_eq length_xnorFamily (fun _ => 2)
    (by decide) (by decide), ← NNReal.coe_inj,
    NNReal.coe_sub (by rw [← NNReal.coe_le_coe]; norm_num)]
  norm_num

example :
    ¬ Game.IndistinguishableWithin
      (fun A n => ProbComp.eval (PRF.randomizedPrecompositionRealGame BitString.sampleList
        (PRF.boundedBitWordValid id (fun _ => 2)) PRF.cmacSingleMaskWord
        (cbcMacFamily xnorFamily) A n))
      (fun A n => ProbComp.eval (prfIdealGameOn (PRF.boundedBitWordValid id (fun _ => 2)) id A n))
      (fun n q A => IsOraclePPT encBool A ∧ (A n []).IsQueryBounded q)
      (fun _ _ => (1 / 2 : ℝ≥0)) :=
  not_indistinguishableWithin_cmacSingleMask length_xnorFamily (fun _ => 2)
    ⟨4, by decide, by decide, by
      rw [← NNReal.coe_lt_coe, NNReal.coe_sub (by rw [← NNReal.coe_le_coe]; norm_num)]
      norm_num⟩

example : PRF.boundedBitWordValid id (fun _ => 0) 4 [true] = false := by decide
example : PRF.boundedBitWordValid id (fun _ => 2) 0 [] = false := by decide

end CMAC

end CslibFrontierTests.Crypto.ConcretePprfCorrCmac
