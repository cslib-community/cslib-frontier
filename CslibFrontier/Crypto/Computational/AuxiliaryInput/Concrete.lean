/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.AuxiliaryInput
public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Computability.Complexity.Classes.Ladner.Basic
public import CslibFrontier.Foundations.Data.BitString.WordsOfLength
import CslibFrontier.Computability.Complexity.Classes.Ladner.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.PPT

/-!
# Concrete Security for Auxiliary-Input Primitives

This module pairs `CslibFrontier.Crypto.Computational.AuxiliaryInput` with the resource-indexed
`Game.SuccWithin` and `Game.IndistinguishableWithin` predicates of
`CslibFrontier.Crypto.Game.Concrete`:

* `aiInversionExp`, `aiPrgRealExp`, `aiPrgIdealExp`, `aiPrfRealExp`, `aiPrfIdealExp`: concrete
  Boolean security experiments indexed by an auxiliary-input schedule `z : ℕ → List Bool`.
* Explicit quantitative AI-OWF to distributional-AI-OWF total variation bounds
  (`one_sub_le_succProbability_of_closeTo`, `not_closeTo_aiDistInverterJoint_of_succWithin`,
  `IsAIOWF.aiDistInverterJoint_not_closeTo_const`).
* Explicit AI-PRG to AI-OWF concrete advantage-to-inversion reductions (`aiPrgInverterDist`,
  `succProbability_aiInversionGame_le_advantage_aiPrg`,
  `aiInversion_succWithin_of_prg_indistinguishableWithin`) and finite-seed brute-force PRG breaks
  (`aiPrgBruteDist`, `advantage_aiPrgBruteDist_ge`,
  `not_aiPrg_indistinguishableWithin_of_bruteForce`).
* Explicit first-bit-leak PRG distinguishing break (`aiPrgHeadFalseDist`) and uniform-to-auxiliary
  concrete security lifts (`aiUniformFamily`, `aiInversion_succWithin_of_uniform`,
  `aiPrg_indistinguishableWithin_of_uniform`).
-/

public section

namespace Cslib.Crypto

open scoped ENNReal NNReal
open Cslib Cslib.BitString Cslib.Complexity Cslib.Crypto Cslib.Probability Turing.MultiTapeTM

/-! ### Concrete sequence-indexed experiments -/

/-- Auxiliary-input inversion experiment indexed by an auxiliary-string schedule
`z : ℕ → List Bool`. -/
@[expose] noncomputable def aiInversionExp (f : AuxInputFamily) (z : ℕ → List Bool)
    (A : List Bool → List Bool → ProbComp (List Bool)) (n : ℕ) : Game :=
  ProbComp.eval (aiInversionGame f A (z n))

/-- Real auxiliary-input PRG experiment indexed by `z : ℕ → List Bool`. -/
@[expose] noncomputable def aiPrgRealExp (G : AuxInputFamily) (z : ℕ → List Bool)
    (A : List Bool → List Bool → ProbComp Bool) (n : ℕ) : Game :=
  ProbComp.eval (aiPrgRealGame G A (z n))

/-- Ideal auxiliary-input PRG experiment indexed by `z : ℕ → List Bool`. -/
@[expose] noncomputable def aiPrgIdealExp (G : AuxInputFamily) (z : ℕ → List Bool)
    (A : List Bool → List Bool → ProbComp Bool) (n : ℕ) : Game :=
  ProbComp.eval (aiPrgIdealGame G A (z n))

/-- Real auxiliary-input PRF experiment indexed by `z : ℕ → List Bool`. -/
@[expose] noncomputable def aiPrfRealExp (F : AuxInputPRFFamily) (z : ℕ → List Bool)
    (A : List Bool → WordOracleComp Unit Bool) (n : ℕ) : Game :=
  ProbComp.eval (aiPrfRealGame F A (z n))

/-- Ideal auxiliary-input PRF experiment indexed by `z : ℕ → List Bool`. -/
@[expose] noncomputable def aiPrfIdealExp (F : AuxInputPRFFamily) (z : ℕ → List Bool)
    (A : List Bool → WordOracleComp Unit Bool) (n : ℕ) : Game :=
  ProbComp.eval (aiPrfIdealGame F A (z n))

/-! ### Quantitative AI-OWF to distributional-AI-OWF total variation bounds -/

/-- Valid length-respecting preimage pairs `(x, y)` for `f_z`. -/
@[expose] def aiPreimageEvent (f : AuxInputFamily) (z : List Bool) :
    Set (List Bool × List Bool) :=
  {p : List Bool × List Bool | p.1.length = f.inputLen z.length ∧ f.eval z p.1 = p.2}

/-- The inversion probability in `aiInversionGame f A z` equals the probability of
`aiPreimageEvent f z` under `aiDistInverterJoint f A z`. -/
theorem eval_aiInversionGame_eq_aiPreimageEvent (f : AuxInputFamily)
    (A : List Bool → List Bool → ProbComp (List Bool)) (z : List Bool) :
    ProbComp.eval (aiInversionGame f A z) true =
      (aiDistInverterJoint f A z).toOuterMeasure (aiPreimageEvent f z) := by
  classical
  simp only [aiInversionGame, aiDistInverterJoint, aiPreimageEvent, ProbComp.eval_bind,
    ProbComp.eval_pure, BitString.eval_sampleList, PMF.bind_apply,
    PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_map_apply]
  refine tsum_congr fun x => ?_
  congr 1
  rw [PMF.toOuterMeasure_apply]
  refine tsum_congr fun x' => ?_
  by_cases h : x'.length = f.inputLen z.length ∧ f.eval z x' = f.eval z x <;> simp [h]

/-- `aiPreimageEvent f z` holds with probability `1` under `aiTrueJoint f z`. -/
theorem aiTrueJoint_aiPreimageEvent_eq_one (f : AuxInputFamily) (z : List Bool) :
    (aiTrueJoint f z).toOuterMeasure (aiPreimageEvent f z) = 1 := by
  rw [aiTrueJoint, PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply_eq_one_iff]
  intro x hx
  exact ⟨length_of_mem_support_uniformList hx, rfl⟩

/-- Any inverter achieving total variation distance at most `δ` on `(A(z, f_z(x)), f_z(x))`
inverts `f_z` with probability at least `1 - δ`. -/
theorem one_sub_le_succProbability_of_closeTo (f : AuxInputFamily)
    (A : List Bool → List Bool → ProbComp (List Bool)) (z : List Bool) {δ : ℝ} (hδ : 0 ≤ δ)
    (hclose : CloseTo (aiDistInverterJoint f A z) (aiTrueJoint f z) (ENNReal.ofReal δ)) :
    1 - δ ≤ (Game.succProbability (ProbComp.eval (aiInversionGame f A z)) : ℝ) := by
  have hbound := hclose.symm (aiPreimageEvent f z)
  rw [aiTrueJoint_aiPreimageEvent_eq_one, ← eval_aiInversionGame_eq_aiPreimageEvent] at hbound
  have hle : (1 : ℝ) ≤
      (Game.succProbability (ProbComp.eval (aiInversionGame f A z)) : ℝ) + δ := by
    have hsum : ENNReal.ofReal 1 ≤
        ENNReal.ofReal ((Game.succProbability (ProbComp.eval (aiInversionGame f A z)) : ℝ) +
          δ) := by
      rw [ENNReal.ofReal_one, ENNReal.ofReal_add (Game.succProbability _).coe_nonneg hδ]
      simpa [Game.coe_succProbability, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)] using hbound
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hsum
  linarith

/-- If an inverter succeeds with probability below `1 - δ`, the induced joint distribution
cannot be `δ`-close to `aiTrueJoint f z`. -/
theorem not_closeTo_aiDistInverterJoint_of_succProbability_lt (f : AuxInputFamily)
    (A : List Bool → List Bool → ProbComp (List Bool)) (z : List Bool) {δ : ℝ} (hδ : 0 ≤ δ)
    (hlt : (Game.succProbability (ProbComp.eval (aiInversionGame f A z)) : ℝ) + δ < 1) :
    ¬ CloseTo (aiDistInverterJoint f A z) (aiTrueJoint f z) (ENNReal.ofReal δ) := by
  intro hclose
  have := one_sub_le_succProbability_of_closeTo f A z hδ hclose
  linarith

/-- Quantitative TV refutation from `Game.SuccWithin` at any admissible inverter budget. -/
theorem not_closeTo_aiDistInverterJoint_of_succWithin {Adversary : Type*} (f : AuxInputFamily)
    (z : ℕ → List Bool)
    {Within : ℕ → Adversary → (List Bool → List Bool → ProbComp (List Bool)) → Prop}
    {ε : ℕ → Adversary → ℝ≥0}
    (hsec : Game.SuccWithin (aiInversionExp f z) Within ε)
    {n : ℕ} {r : Adversary} {A : List Bool → List Bool → ProbComp (List Bool)}
    (hw : Within n r A) {δ : ℝ} (hδ : 0 ≤ δ) (hlt : (ε n r : ℝ) + δ < 1) :
    ¬ CloseTo (aiDistInverterJoint f A (z n)) (aiTrueJoint f (z n)) (ENNReal.ofReal δ) := by
  refine not_closeTo_aiDistInverterJoint_of_succProbability_lt f A (z n) hδ ?_
  have hle : (Game.succProbability (ProbComp.eval (aiInversionGame f A (z n))) : ℝ) ≤ ε n r :=
    hsec n r A hw
  linarith

/-- Quantitative strengthening of `IsAIOWF.isDistAIOWF`: for any constant `δ < 1`, every uniform
PPT algorithm leaves total variation distance strictly above `δ` on arbitrarily long `z`. -/
theorem IsAIOWF.aiDistInverterJoint_not_closeTo_const {f : AuxInputFamily} (hf : IsAIOWF f)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (A : List Bool → List Bool → ProbComp (List Bool))
    (hA : IsPPTOn (encProd encBits encBits) encBits (fun p => A p.1 p.2)) (N : ℕ) :
    ∃ z : List Bool, N ≤ z.length ∧
      ¬ CloseTo (aiDistInverterJoint f A z) (aiTrueJoint f z) (ENNReal.ofReal δ) := by
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (by linarith : 0 < 1 - δ)
  obtain ⟨z, hNz, hlt⟩ := hf 1 A hA (max N k)
  refine ⟨z, (le_max_left N k).trans hNz,
    not_closeTo_aiDistInverterJoint_of_succProbability_lt f A z hδ0 ?_⟩
  have hkz : ((z.length + 1 : ℝ) ^ 1)⁻¹ ≤ 1 / (k + 1 : ℝ) := by
    rw [pow_one, one_div]
    exact inv_anti₀ (by positivity)
      (by exact_mod_cast Nat.succ_le_succ ((le_max_right N k).trans hNz))
  linarith

/-! ### Concrete AI-PRG to AI-OWF reduction and brute-force lower bound -/

/-- Canonical inverter-to-PRG distinguisher: runs `A z y` and accepts iff it gets a valid
length-`G.inputLen |z|` preimage of `y` under `G_z`. -/
@[expose] noncomputable def aiPrgInverterDist (G : AuxInputFamily)
    (A : List Bool → List Bool → ProbComp (List Bool)) :
    List Bool → List Bool → ProbComp Bool := fun z y => do
  let x' ← A z y
  return (x'.length == G.inputLen z.length && G.eval z x' == y)

/-- `aiPrgInverterDist G A` inherits `IsPPTOn` from `A`. -/
theorem aiPrgInverterDist_isPPTOn (G : AuxInputFamily)
    {A : List Bool → List Bool → ProbComp (List Bool)}
    (hA : IsPPTOn (encProd encBits encBits) encBits (fun p => A p.1 p.2)) :
    IsPPTOn (encProd encBits encBits) encBool (fun p => aiPrgInverterDist G A p.1 p.2) := by
  have hin := G.polyTime_inputLen
  have heval := G.polyTime_eval
  have hlen : ComputableInPolyTime (fun z : List Bool => z.length) encBits encUnary :=
    ComputableInPolyTime.length_bits
  dsimp only [aiPrgInverterDist]
  ppt

/-- In the real PRG game, `aiPrgInverterDist G A` accepts with the exact inversion probability
of `A`. -/
theorem eval_aiPrgRealGame_inverterDist (G : AuxInputFamily)
    (A : List Bool → List Bool → ProbComp (List Bool)) (z : List Bool) :
    ProbComp.eval (aiPrgRealGame G (aiPrgInverterDist G A) z) true =
      ProbComp.eval (aiInversionGame G A z) true := by
  simp [aiPrgRealGame, aiInversionGame, aiPrgInverterDist, Bool.beq_eq_decide_eq, Bool.decide_and]

/-- Any distinguisher accepting only words in the seed-length image `G_z({0,1}^{inputLen |z|})`
accepts a uniform output with probability at most `2^{inputLen |z|} / 2^{outputLen |z|}`. -/
theorem eval_aiPrgIdealGame_le_of_support_image (G : AuxInputFamily)
    (D : List Bool → List Bool → ProbComp Bool) (z : List Bool)
    (hD : ∀ y, y ∉ (wordsOfLength (G.inputLen z.length)).image (G.eval z) →
      ProbComp.eval (D z y) true = 0) :
    (ProbComp.eval (aiPrgIdealGame G D z) true).toReal ≤
      (2 : ℝ) ^ G.inputLen z.length / (2 : ℝ) ^ G.outputLen z.length := by
  set n := G.inputLen z.length
  set m := G.outputLen z.length
  set T := (wordsOfLength n).image (G.eval z)
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  calc ProbComp.eval (aiPrgIdealGame G D z) true
      ≤ (uniformList m).toOuterMeasure T := by
          simp only [aiPrgIdealGame, ProbComp.eval_bind, BitString.eval_sampleList,
            PMF.bind_apply, PMF.toOuterMeasure_apply]
          refine tsum_le_tsum fun y => ?_
          by_cases hy : y ∈ T
          · simpa [Set.indicator_of_mem (Finset.mem_coe.2 hy)] using
              mul_le_of_le_one_right' (PMF.coe_le_one _ _)
          · simp [hy, hD y hy]
    _ ≤ T.card * (1 / 2 ^ m) := toOuterMeasure_uniformList_finset_le m T
    _ ≤ ENNReal.ofReal ((2 : ℝ) ^ n / (2 : ℝ) ^ m) := by
          rw [← mul_div_assoc, mul_one, ENNReal.ofReal_div_of_pos (by positivity)]
          simp only [ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
          gcongr
          exact_mod_cast Finset.card_image_le.trans_eq (card_wordsOfLength n)

/-- On uniform outputs, `aiPrgInverterDist G A` accepts with probability at most
`2^{inputLen |z|} / 2^{outputLen |z|}`. -/
theorem eval_aiPrgIdealGame_inverterDist_le (G : AuxInputFamily)
    (A : List Bool → List Bool → ProbComp (List Bool)) (z : List Bool) :
    (ProbComp.eval (aiPrgIdealGame G (aiPrgInverterDist G A) z) true).toReal ≤
      (2 : ℝ) ^ G.inputLen z.length / (2 : ℝ) ^ G.outputLen z.length := by
  refine eval_aiPrgIdealGame_le_of_support_image G (aiPrgInverterDist G A) z fun y hy => ?_
  simp only [aiPrgInverterDist, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_apply]
  rw [tsum_eq_zero_iff]
  intro x'
  have hne : (x'.length == G.inputLen z.length && G.eval z x' == y) = false := by
    by_contra htrue
    simp only [Bool.not_eq_false, Bool.and_eq_true, beq_iff_eq] at htrue
    exact hy (Finset.mem_image.2 ⟨x', mem_wordsOfLength.2 htrue.1, htrue.2⟩)
  simp [hne]

/-- Quantitative concrete inversion-to-PRG reduction bound at any auxiliary string `z`. -/
theorem succProbability_aiInversionGame_le_advantage_aiPrg (G : AuxInputFamily)
    (A : List Bool → List Bool → ProbComp (List Bool)) (z : List Bool) :
    (Game.succProbability (ProbComp.eval (aiInversionGame G A z)) : ℝ) ≤
      (Game.advantage (ProbComp.eval (aiPrgRealGame G (aiPrgInverterDist G A) z))
        (ProbComp.eval (aiPrgIdealGame G (aiPrgInverterDist G A) z)) : ℝ) +
        (2 : ℝ) ^ G.inputLen z.length / (2 : ℝ) ^ G.outputLen z.length := by
  rw [Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability,
    Game.coe_succProbability, eval_aiPrgRealGame_inverterDist]
  have hideal := eval_aiPrgIdealGame_inverterDist_le G A z
  have hle := le_abs_self ((ProbComp.eval (aiInversionGame G A z) true).toReal -
    (ProbComp.eval (aiPrgIdealGame G (aiPrgInverterDist G A) z) true).toReal)
  linarith

/-- Conditional reduction step helper: assumes resource preservation `hwithin` into `PrgWithin`.
Transfers a concrete PRG `Game.IndistinguishableWithin` bound into a concrete inversion
`Game.SuccWithin` bound for `G`. -/
theorem aiInversion_succWithin_of_prg_indistinguishableWithin {InvRes PrgRes : Type*}
    (G : AuxInputFamily) (z : ℕ → List Bool)
    {InvWithin : ℕ → InvRes → (List Bool → List Bool → ProbComp (List Bool)) → Prop}
    {PrgWithin : ℕ → PrgRes → (List Bool → List Bool → ProbComp Bool) → Prop}
    {ε : ℕ → PrgRes → ℝ≥0}
    (hprg : Game.IndistinguishableWithin (aiPrgRealExp G z) (aiPrgIdealExp G z) PrgWithin ε)
    (mapRes : ℕ → InvRes → PrgRes)
    (hwithin : ∀ n r A, InvWithin n r A → PrgWithin n (mapRes n r) (aiPrgInverterDist G A)) :
    Game.SuccWithin (aiInversionExp G z) InvWithin fun n r =>
      ε n (mapRes n r) +
        Real.toNNReal ((2 : ℝ) ^ G.inputLen (z n).length / (2 : ℝ) ^ G.outputLen (z n).length) := by
  intro n r A hw
  have hbound := succProbability_aiInversionGame_le_advantage_aiPrg G A (z n)
  have hadv : (Game.advantage (aiPrgRealExp G z (aiPrgInverterDist G A) n)
      (aiPrgIdealExp G z (aiPrgInverterDist G A) n) : ℝ) ≤ (ε n (mapRes n r) : ℝ) :=
    NNReal.coe_le_coe.2 (hprg n (mapRes n r) (aiPrgInverterDist G A) (hwithin n r A hw))
  rw [← NNReal.coe_le_coe, NNReal.coe_add, Real.coe_toNNReal _ (by positivity)]
  exact hbound.trans (add_le_add hadv le_rfl)

/-- Bounded Ladner brute-force distinguisher enumerating the first `Ncap z` binary words. -/
@[expose] noncomputable def aiPrgBruteDist (G : AuxInputFamily) (Ncap : List Bool → ℕ) :
    List Bool → List Bool → ProbComp Bool := fun z y =>
  pure ((List.range (Ncap z)).any fun j =>
    (Ladner.word j).length == G.inputLen z.length && G.eval z (Ladner.word j) == y)

/-- `aiPrgBruteDist G Ncap` is uniform PPT whenever `Ncap` is polynomial-time computable. -/
theorem aiPrgBruteDist_isPPTOn (G : AuxInputFamily) (Ncap : List Bool → ℕ)
    (hN : ComputableInPolyTime Ncap encBits encUnary) :
    IsPPTOn (encProd encBits encBits) encBool (fun p => aiPrgBruteDist G Ncap p.1 p.2) := by
  have hin := G.polyTime_inputLen
  have heval := G.polyTime_eval
  have hlen : ComputableInPolyTime (fun z : List Bool => z.length) encBits encUnary :=
    ComputableInPolyTime.length_bits
  dsimp only [aiPrgBruteDist]
  ppt

/-- Whenever `2^{inputLen |z| + 1} ≤ Ncap z`, `aiPrgBruteDist G Ncap` achieves advantage at least
`1 - 2^{inputLen |z|} / 2^{outputLen |z|}` on `z`. -/
theorem advantage_aiPrgBruteDist_ge (G : AuxInputFamily) (Ncap : List Bool → ℕ)
    (z : List Bool) (hcap : 2 ^ (G.inputLen z.length + 1) ≤ Ncap z) :
    1 - (2 : ℝ) ^ G.inputLen z.length / (2 : ℝ) ^ G.outputLen z.length ≤
      (Game.advantage (ProbComp.eval (aiPrgRealGame G (aiPrgBruteDist G Ncap) z))
        (ProbComp.eval (aiPrgIdealGame G (aiPrgBruteDist G Ncap) z)) : ℝ) := by
  set n := G.inputLen z.length
  have hreal : ProbComp.eval (aiPrgRealGame G (aiPrgBruteDist G Ncap) z) true = 1 := by
    refine le_antisymm (PMF.coe_le_one _ _) ?_
    simp only [aiPrgRealGame, ProbComp.eval_bind, BitString.eval_sampleList]
    refine PMF.le_bind_apply_on_support _ fun v hv => ?_
    have hvlen : v.length = n := length_of_mem_support_uniformList hv
    have hidx : Ladner.index v + 2 ≤ 2 ^ (n + 1) := by
      simpa [hvlen] using Ladner.index_add_two_le v
    have hany : ((List.range (Ncap z)).any fun j =>
        (Ladner.word j).length == n && G.eval z (Ladner.word j) == G.eval z v) = true :=
      List.any_eq_true.2 ⟨Ladner.index v, List.mem_range.2 (by omega),
        by simp [Ladner.word_index, hvlen]⟩
    simp [aiPrgBruteDist, n, hany]
  have hideal : (ProbComp.eval (aiPrgIdealGame G (aiPrgBruteDist G Ncap) z) true).toReal ≤
      (2 : ℝ) ^ G.inputLen z.length / (2 : ℝ) ^ G.outputLen z.length := by
    refine eval_aiPrgIdealGame_le_of_support_image G (aiPrgBruteDist G Ncap) z fun y hy => ?_
    have hpre : ∀ j, ((Ladner.word j).length == G.inputLen z.length &&
        G.eval z (Ladner.word j) == y) = false := by
      intro j
      by_contra htrue
      simp only [Bool.not_eq_false, Bool.and_eq_true, beq_iff_eq] at htrue
      exact hy (Finset.mem_image.2 ⟨Ladner.word j, mem_wordsOfLength.2 htrue.1, htrue.2⟩)
    simp [aiPrgBruteDist, hpre]
  rw [Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability, hreal,
    ENNReal.toReal_one]
  exact (sub_le_sub_left hideal 1).trans (le_abs_self _)

/-- Any PRG adversary budget admitting a covering enumerator `aiPrgBruteDist G Ncap` cannot
achieve `Game.IndistinguishableWithin` error strictly below `1 - 2^n / 2^m`. -/
theorem not_aiPrg_indistinguishableWithin_of_bruteForce {Resource : Type*}
    (G : AuxInputFamily) (z : ℕ → List Bool) (Ncap : List Bool → ℕ)
    {Within : ℕ → Resource → (List Bool → List Bool → ProbComp Bool) → Prop}
    {ε : ℕ → Resource → ℝ≥0} {n : ℕ} {r : Resource}
    (hw : Within n r (aiPrgBruteDist G Ncap))
    (hcap : 2 ^ (G.inputLen (z n).length + 1) ≤ Ncap (z n))
    (hlt : (ε n r : ℝ) <
      1 - (2 : ℝ) ^ G.inputLen (z n).length / (2 : ℝ) ^ G.outputLen (z n).length) :
    ¬ Game.IndistinguishableWithin (aiPrgRealExp G z) (aiPrgIdealExp G z) Within ε := by
  intro hsec
  have hadv := hsec n r (aiPrgBruteDist G Ncap) hw
  have hge := advantage_aiPrgBruteDist_ge G Ncap (z n) hcap
  change (Game.advantage (ProbComp.eval (aiPrgRealGame G (aiPrgBruteDist G Ncap) (z n)))
    (ProbComp.eval (aiPrgIdealGame G (aiPrgBruteDist G Ncap) (z n))) : ℝ) ≤ ε n r at hadv
  linarith

/-! ### Fixed-head-bit PRG break and uniform-to-auxiliary concrete bridge -/

/-- Distinguisher testing whether the first output bit is `false`. -/
@[expose] def aiPrgHeadFalseDist : List Bool → List Bool → ProbComp Bool := fun _ y =>
  pure (y.take 1 == [false])

/-- `aiPrgHeadFalseDist` is uniform PPT. -/
theorem aiPrgHeadFalseDist_isPPTOn :
    IsPPTOn (encProd encBits encBits) encBool (fun p => aiPrgHeadFalseDist p.1 p.2) := by
  have hcomp : ComputableInPolyTime (fun y : List Bool => y.take 1 == [false]) encBits encBool := by
    fun_prop
  exact (hcomp.comp (ComputableInPolyTime.snd encBits encBits)).isPPTOn

private theorem eval_uniformList_succ_headFalse (m : ℕ) :
    ((uniformList (m + 1)).bind fun u => PMF.pure (u.take 1 == [false])) true = 1 / 2 := by
  rw [uniformList_succ, PMF.bind_bind]
  have hstep : ∀ bit : Bool,
      (((uniformList m).map (List.cons bit)).bind fun u => PMF.pure (u.take 1 == [false])) =
        PMF.pure (!bit) := fun bit => by
    have hf : ∀ t : List Bool, ((List.cons bit t).take 1 == [false]) = !bit := fun t => by
      cases bit <;> rfl
    simp only [PMF.bind_map, Function.comp_def, hf, PMF.bind_const]
  simp_rw [hstep, PMF.bind_apply, tsum_bool, PMF.uniformOfFintype_apply, Fintype.card_bool,
    Nat.cast_ofNat, PMF.pure_apply, Bool.not_true, Bool.not_false]
  norm_num

/-- If `G_z` has nonzero output length and every output on length-`G.inputLen |z|` seeds starts
with `false`, then `aiPrgHeadFalseDist` achieves exact distinguishing advantage `1 / 2`. -/
theorem advantage_aiPrgHeadFalseDist_eq_half (G : AuxInputFamily) (z : List Bool)
    (hm : 0 < G.outputLen z.length)
    (hfalse : ∀ x, x.length = G.inputLen z.length → (G.eval z x).head? = some false) :
    (Game.advantage (ProbComp.eval (aiPrgRealGame G aiPrgHeadFalseDist z))
      (ProbComp.eval (aiPrgIdealGame G aiPrgHeadFalseDist z)) : ℝ) = 1 / 2 := by
  have hreal : ProbComp.eval (aiPrgRealGame G aiPrgHeadFalseDist z) true = 1 := by
    refine le_antisymm (PMF.coe_le_one _ _) ?_
    simp only [aiPrgRealGame, ProbComp.eval_bind, BitString.eval_sampleList]
    refine PMF.le_bind_apply_on_support _ fun v hv => ?_
    obtain ⟨t, ht⟩ : ∃ t, G.eval z v = false :: t := by
      have hh := hfalse v (length_of_mem_support_uniformList hv)
      rcases hG : G.eval z v with _ | ⟨b, t⟩
      · simp [hG] at hh
      · simp only [hG, List.head?_cons, Option.some.injEq] at hh
        exact ⟨t, by subst b; rfl⟩
    simp [aiPrgHeadFalseDist, ht]
  obtain ⟨m, hm_eq⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  have hideal : ProbComp.eval (aiPrgIdealGame G aiPrgHeadFalseDist z) true = 1 / 2 := by
    simp only [aiPrgIdealGame, ProbComp.eval_bind, BitString.eval_sampleList, hm_eq]
    exact eval_uniformList_succ_headFalse m
  have hhalf : ((1 / 2 : ℝ≥0∞).toReal) = 1 / 2 := by
    simp only [one_div, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  rw [Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability, hreal, hideal,
    ENNReal.toReal_one, hhalf]
  norm_num

/-- No adversary budget admitting `aiPrgHeadFalseDist` can satisfy PRG indistinguishability below
`1 / 2` when the first output bit of `G_{z n}` is fixed to `false`. -/
theorem not_aiPrg_indistinguishableWithin_of_headFalse {Resource : Type*}
    (G : AuxInputFamily) (z : ℕ → List Bool)
    {Within : ℕ → Resource → (List Bool → List Bool → ProbComp Bool) → Prop}
    {ε : ℕ → Resource → ℝ≥0} {n : ℕ} {r : Resource}
    (hw : Within n r aiPrgHeadFalseDist) (hm : 0 < G.outputLen (z n).length)
    (hfalse : ∀ x, x.length = G.inputLen (z n).length → (G.eval (z n) x).head? = some false)
    (hlt : (ε n r : ℝ) < 1 / 2) :
    ¬ Game.IndistinguishableWithin (aiPrgRealExp G z) (aiPrgIdealExp G z) Within ε := by
  intro hsec
  have hadv := hsec n r aiPrgHeadFalseDist hw
  have hhalf := advantage_aiPrgHeadFalseDist_eq_half G (z n) hm hfalse
  change (Game.advantage (ProbComp.eval (aiPrgRealGame G aiPrgHeadFalseDist (z n)))
    (ProbComp.eval (aiPrgIdealGame G aiPrgHeadFalseDist (z n))) : ℝ) ≤ ε n r at hadv
  linarith

/-- Wrap a uniform polynomial-time bitstring function with an exact output-length schedule as an
`AuxInputFamily` ignoring `z` except for its length. -/
@[expose] def aiUniformFamily (f : List Bool → List Bool) (len : ℕ → ℕ)
    (hf : ComputableInPolyTime f encBits encBits) (hlen : ∀ x, (f x).length = len x.length) :
    AuxInputFamily where
  inputLen := id
  outputLen := len
  eval := fun _ x => f x
  polyTime_inputLen := ComputableInPolyTime.id'
  polyTime_outputLen := PRG.polyTime_length hf hlen
  polyTime_eval := hf.comp (ComputableInPolyTime.snd encBits encBits)
  length_eq := fun _ x hx => by simpa [hx] using hlen x

/-- Conditional reduction step helper: assumes resource preservation `hwithin` into
`UnifWithin`. Lifts concrete uniform inversion security to auxiliary-input inversion security
along `z n = List.replicate n false`. -/
theorem aiInversion_succWithin_of_uniform {AuxRes UnifRes : Type*}
    (f : List Bool → List Bool) (len : ℕ → ℕ)
    (hf : ComputableInPolyTime f encBits encBits) (hlen : ∀ x, (f x).length = len x.length)
    {AuxWithin : ℕ → AuxRes → (List Bool → List Bool → ProbComp (List Bool)) → Prop}
    {UnifWithin : ℕ → UnifRes → Inverter → Prop} {ε : ℕ → UnifRes → ℝ≥0}
    (hunif : Game.SuccWithin
      (fun A n => ProbComp.eval (inversionGameOn f (fun m x' => decide (x'.length = m)) A n))
      UnifWithin ε)
    (mapRes : ℕ → AuxRes → UnifRes)
    (hwithin : ∀ n r A, AuxWithin n r A →
      UnifWithin n (mapRes n r) (fun m y => A (List.replicate m false) y)) :
    Game.SuccWithin
      (aiInversionExp (aiUniformFamily f len hf hlen) (fun n => List.replicate n false))
      AuxWithin (fun n r => ε n (mapRes n r)) := by
  intro n r A hw
  have h := hunif n (mapRes n r) (fun m y => A (List.replicate m false) y) (hwithin n r A hw)
  simpa [aiInversionExp, aiInversionGame, aiUniformFamily, inversionGameOn, inversionExperiment,
    Bool.beq_eq_decide_eq, Bool.decide_and, List.length_replicate] using h

/-- Conditional reduction step helper: assumes resource preservation `hwithin` into
`UnifWithin`. Lifts concrete uniform PRG indistinguishability to auxiliary-input PRG
indistinguishability along `z n = List.replicate n false`. -/
theorem aiPrg_indistinguishableWithin_of_uniform {AuxRes UnifRes : Type*}
    (G : List Bool → List Bool) (len : ℕ → ℕ)
    (hG : ComputableInPolyTime G encBits encBits) (hlen : ∀ x, (G x).length = len x.length)
    {AuxWithin : ℕ → AuxRes → (List Bool → List Bool → ProbComp Bool) → Prop}
    {UnifWithin : ℕ → UnifRes → Distinguisher → Prop} {ε : ℕ → UnifRes → ℝ≥0}
    (hunif : Game.IndistinguishableWithin
      (fun A n => ProbComp.eval (prgRealGame G A n))
      (fun A n => ProbComp.eval (prgIdealGame len A n)) UnifWithin ε)
    (mapRes : ℕ → AuxRes → UnifRes)
    (hwithin : ∀ n r A, AuxWithin n r A →
      UnifWithin n (mapRes n r) (fun m y => A (List.replicate m false) y)) :
    Game.IndistinguishableWithin
      (aiPrgRealExp (aiUniformFamily G len hG hlen) (fun n => List.replicate n false))
      (aiPrgIdealExp (aiUniformFamily G len hG hlen) (fun n => List.replicate n false))
      AuxWithin (fun n r => ε n (mapRes n r)) := by
  intro n r A hw
  have h := hunif n (mapRes n r) (fun m y => A (List.replicate m false) y) (hwithin n r A hw)
  simpa [aiPrgRealExp, aiPrgIdealExp, aiPrgRealGame, aiPrgIdealGame, aiUniformFamily,
    prgRealGame, prgIdealGame, List.length_replicate] using h

end Cslib.Crypto
