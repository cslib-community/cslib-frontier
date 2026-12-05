/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.DiffieHellman.BlindedFamily
public import CslibFrontier.Crypto.Computational.DiffieHellman.ListCDHFamily
public import CslibFrontier.Crypto.Computational.DiffieHellman.CyclicGroupFamily
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.PolyTime

/-!
# Concrete security and tightness attacks for Blinded-CDH, List-CDH, and Even-Order DDH

This module lifts the reductions and fixed-group / family experiments in
`CslibFrontier/Crypto/Computational/DiffieHellman/{Blinded,BlindedFamily,ListCDH,ListCDHFamily,
EvenOrder,CyclicGroupFamily}.lean` to resource-indexed `Cslib.Crypto.Game.SuccWithin` and
`Cslib.Crypto.Game.IndistinguishableWithin`, paired with certified explicit attacks:

1. **Blinded-CDH and two-point Blinded-CDH (`blindedCDH_succWithin_of_cdh`,
   `blindedCDHPair_succWithin_of_cdh`, `fixedBlindedCDH_succWithin_of_cdh`,
   `blindedZeroAdversary`, `blindedPairZeroAdversary`)**:
   Concrete `Game.SuccWithin` reduction transfers preserving `IsPPT` certificates from
   `BlindedFamily.lean` (`2 / 2 ^ n` and `1 / 2 ^ n` sampling losses; exact in fixed groups),
   paired with uniform strict PPT guessing attackers achieving exact probability
   `(2 * q - 1) / q ^ 2` in every prime-order group of order `q`, refuting any tighter
   `Game.SuccWithin` bound over any admitting resource class.
2. **List-CDH (`listCDH_succWithin_of_cdh`, `fixedListCDH_succWithin_of_cdh`,
   `enumListAdversary`)**:
   Concrete `Q n`-multiplicative `Game.SuccWithin` transfer with `Q n / 2 ^ width n` fair-coin
   sampling loss (exact factor `Q n` in fixed groups), paired with the certified uniform strict PPT
   list-enumeration attacker `enumListAdversary L` achieving exact success probability
   `(q + (q - 1) * L) / q ^ 2 ≥ L / q` for `0 < L ≤ min Q q`, witnessing the tightness of linear
   `Q`-scaling.
3. **Even-order DDH parity break (`advantage_ddhParityDistinguisher_eq_half`,
   `not_ddh_indistinguishableWithin_lt`)**:
   Exact `1 / 2` concrete distinguishing advantage for `CyclicGroupFamily.ddhParityDistinguisher`
   across any even-order setup distribution, refuting concrete `Game.IndistinguishableWithin` below
   `1 / 2` over any admitting adversary class (including `DDHDistinguisher.IsPPT`).

**Scope note:** The conditional reduction lemmas transfer caller-supplied `(CDHWithin, ε)`
premises through `blindedCDHToCDHAdversary`, `blindedCDHPairToCDHAdversary`, and
`listCDHToCDHAdversary`, whose `IsPPT` efficiency certificates already live in `BlindedFamily.lean`
and `ListCDHFamily.lean`; meaningful computational bounds require `CDHWithin` to charge adversary
descriptions and runtime.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Sections 10.5, 11.5.1, 16.1.3, 21.11.4, and 21.11.5.
-/

public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### 1. Blinded-CDH and two-point Blinded-CDH: concrete transfers & guessing attacks -/

section BlindedFixed

/-- Conditional reduction step helper: fixed-group exact `Game.SuccWithin` transfer for
`blindedCDHExperiment` through `blindedCDHToCDH` without sampling loss. -/
theorem fixedBlindedCDH_succWithin_of_cdh
    {G : ℕ → Type} [∀ n, AddCommGroup (G n)] [∀ n, DecidableEq (G n)]
    (q : ℕ → ℕ) [∀ n, NeZero (q n)] [∀ n, Module (ZMod (q n)) (G n)] (g : ∀ n, G n)
    {CDHResource TargetResource : Type*}
    (CDHWithin : ℕ → CDHResource → ((n : ℕ) → G n → G n → ProbComp (G n)) → Prop)
    (TargetWithin : ℕ → TargetResource →
      ((n : ℕ) → G n → G n → G n → G n → ProbComp (BlindedCDHAnswer (q n) (G n))) → Prop)
    (ε : ℕ → CDHResource → ℝ≥0)
    (hcdh : Game.SuccWithin (fun adv n => ProbComp.eval (cdhExperiment (q n) (g n) (adv n)))
      CDHWithin ε)
    (mapRes : ℕ → TargetResource → CDHResource)
    (hwithin : ∀ n r adv, TargetWithin n r adv →
      CDHWithin n (mapRes n r) (fun m => blindedCDHToCDH (q m) (g m) (adv m))) :
    Game.SuccWithin (fun adv n => ProbComp.eval (blindedCDHExperiment (q n) (g n) (adv n)))
      TargetWithin (fun n r => ε n (mapRes n r)) := by
  intro n r adv hA
  have hle := hcdh n (mapRes n r) (fun m => blindedCDHToCDH (q m) (g m) (adv m))
    (hwithin n r adv hA)
  simpa only [cdhAdvantage, blindedCDHAdvantage, Experiment.succProbability] using
    (cdhAdvantage_blindedCDHToCDH (q n) (g n) (adv n)).symm.le.trans hle

end BlindedFixed

namespace PrimeOrderGroupFamily

/-- Conditional reduction step helper: transfers a concrete `(CDHWithin, ε)` bound on
`F.cdhGame setup` through `F.blindedCDHToCDHAdversary` to `F.blindedCDHGame setup` with
`2 / 2 ^ n` sampling loss. Efficiency is certified by `isPPT_blindedCDHToCDHAdversary`. -/
theorem blindedCDH_succWithin_of_cdh (F : PrimeOrderGroupFamily)
    {CDHResource TargetResource : Type*} (setup : ℕ → PMF F.Desc)
    (CDHWithin : ℕ → CDHResource → F.CDHAdversary → Prop)
    (TargetWithin : ℕ → TargetResource → F.BlindedCDHAdversary → Prop)
    (ε : ℕ → CDHResource → ℝ≥0)
    (hcdh : Game.SuccWithin (F.cdhGame setup) CDHWithin ε)
    (mapRes : ℕ → TargetResource → CDHResource)
    (hwithin : ∀ n r adv, TargetWithin n r adv →
      CDHWithin n (mapRes n r) (F.blindedCDHToCDHAdversary adv)) :
    Game.SuccWithin (F.blindedCDHGame setup) TargetWithin
      (fun n r => ε n (mapRes n r) + 2 / 2 ^ n) := by
  refine Game.SuccWithin.of_reduction hcdh F.blindedCDHToCDHAdversary mapRes
    (fun _ _ => 1) (fun n _ => 2 / 2 ^ n) hwithin (fun n _ adv _ => ?_) |>.mono
    fun n r => by simp
  simpa only [one_mul] using
    Game.succProbability_le_add_of_advantage_le (F.advantage_blindedCDHGame_cdhGame_le setup adv n)

/-- Conditional reduction step helper: transfers a concrete `(CDHWithin, ε)` bound on
`F.cdhGame setup` through `F.blindedCDHPairToCDHAdversary` to `F.blindedCDHPairGame setup` with
`1 / 2 ^ n` sampling loss. Efficiency is certified separately by
`isPPT_blindedCDHPairToCDHAdversary`. -/
theorem blindedCDHPair_succWithin_of_cdh (F : PrimeOrderGroupFamily)
    {CDHResource TargetResource : Type*} (setup : ℕ → PMF F.Desc)
    (CDHWithin : ℕ → CDHResource → F.CDHAdversary → Prop)
    (TargetWithin : ℕ → TargetResource → F.BlindedCDHPairAdversary → Prop)
    (ε : ℕ → CDHResource → ℝ≥0)
    (hcdh : Game.SuccWithin (F.cdhGame setup) CDHWithin ε)
    (mapRes : ℕ → TargetResource → CDHResource)
    (hwithin : ∀ n r adv, TargetWithin n r adv →
      CDHWithin n (mapRes n r) (F.blindedCDHPairToCDHAdversary adv)) :
    Game.SuccWithin (F.blindedCDHPairGame setup) TargetWithin
      (fun n r => ε n (mapRes n r) + 1 / 2 ^ n) := by
  refine Game.SuccWithin.of_reduction hcdh F.blindedCDHPairToCDHAdversary mapRes
    (fun _ _ => 1) (fun n _ => 1 / 2 ^ n) hwithin (fun n _ adv _ => ?_) |>.mono
    fun n r => by simp
  simpa only [one_mul] using F.succProbability_blindedCDHPairGame_le setup adv n

/-- Shared counting lemma: for independent uniform `x, y : ZMod q`, `x = 0 ∨ y = 0` holds with
`Game.succProbability` equal to `(2 * q - 1) / q ^ 2`. -/
private theorem succProbability_uniform_or_eq_zero (q : ℕ) [NeZero q] :
    Game.succProbability ((PMF.uniformOfFintype (ZMod q)).bind fun x =>
      (PMF.uniformOfFintype (ZMod q)).map fun y => decide (x = 0 ∨ y = 0)) =
      (2 * (q : ℝ≥0) - 1) / (q : ℝ≥0) ^ 2 := by
  have hq0 : (q : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hqtop : (q : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top q
  have hrow (x : ZMod q) :
      ((PMF.uniformOfFintype (ZMod q)).map fun y : ZMod q => decide (x = 0 ∨ y = 0)) true =
        if x = 0 then 1 else (q : ℝ≥0∞)⁻¹ := by
    by_cases hx : x = 0
    · simp only [hx, true_or, decide_true, ↓reduceIte]
      change ((PMF.uniformOfFintype (ZMod q)).map (Function.const _ true)) true = 1
      rw [PMF.map_const, PMF.pure_apply_self]
    · simp only [hx, false_or, ↓reduceIte]
      rw [PMF.map_decide_eq_apply_true, PMF.uniformOfFintype_apply, ZMod.card]
  have hsum :
      ((PMF.uniformOfFintype (ZMod q)).bind fun x =>
        (PMF.uniformOfFintype (ZMod q)).map fun y => decide (x = 0 ∨ y = 0)) true =
      (q : ℝ≥0∞)⁻¹ * (1 + ((q - 1 : ℕ) : ℝ≥0∞) * (q : ℝ≥0∞)⁻¹) := by
    simp only [PMF.bind_apply, tsum_fintype, hrow, PMF.uniformOfFintype_apply, ZMod.card]
    rw [← Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod q))]
    simp only [↓reduceIte]
    have hrest : ∀ x ∈ Finset.univ.erase (0 : ZMod q),
        (if x = 0 then (1 : ℝ≥0∞) else (q : ℝ≥0∞)⁻¹) = (q : ℝ≥0∞)⁻¹ := by
      intro x hx
      simp only [Finset.mem_erase] at hx
      simp only [hx.1, ↓reduceIte]
    rw [Finset.sum_congr rfl hrest, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, ZMod.card, nsmul_eq_mul]
  have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  apply NNReal.eq
  rw [Game.coe_succProbability, hsum]
  have hqinv : (q : ℝ≥0∞)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hq0
  have hterm : ((q - 1 : ℕ) : ℝ≥0∞) * (q : ℝ≥0∞)⁻¹ ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hqinv
  rw [ENNReal.toReal_mul, ENNReal.toReal_add ENNReal.one_ne_top hterm, ENNReal.toReal_mul,
    ENNReal.toReal_one, ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
    Nat.cast_sub hq1, Nat.cast_one, NNReal.coe_div,
    NNReal.coe_sub (show (1 : ℝ≥0) ≤ 2 * q by exact_mod_cast (by omega : 1 ≤ 2 * q)),
    NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_natCast, NNReal.coe_one, NNReal.coe_pow,
    NNReal.coe_natCast]
  have hqr : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  field_simp
  ring

private theorem two_mul_sub_one_div_sq_anti {q B : ℕ} (hq : 1 ≤ q) (hqB : q ≤ B) :
    (2 * (B : ℝ≥0) - 1) / (B : ℝ≥0) ^ 2 ≤ (2 * (q : ℝ≥0) - 1) / (q : ℝ≥0) ^ 2 := by
  have hB : 1 ≤ B := hq.trans hqB
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hq
  have hBpos : (0 : ℝ) < B := by exact_mod_cast hB
  rw [← NNReal.coe_le_coe]
  push_cast [NNReal.coe_sub (show (1 : ℝ≥0) ≤ 2 * B by exact_mod_cast (by omega : 1 ≤ 2 * B)),
    NNReal.coe_sub (show (1 : ℝ≥0) ≤ 2 * q by exact_mod_cast (by omega : 1 ≤ 2 * q))]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hqBR : (q : ℝ) ≤ B := by exact_mod_cast hqB
  have hdiff : 0 ≤ ((B : ℝ) - q) * (q * (B - 1) + B * (q - 1)) := by
    have : 0 ≤ (B : ℝ) - q := by linarith
    have : 0 ≤ (q : ℝ) * (B - 1) := by nlinarith
    have : 0 ≤ (B : ℝ) * (q - 1) := by nlinarith
    positivity
  linarith

/-- Uniform guessing adversary for Blinded-CDH: outputs exponent `0` and identity `0`. -/
@[expose] def blindedZeroAdversary (F : PrimeOrderGroupFamily) : F.BlindedCDHAdversary :=
  fun _ _ _ _ _ _ => pure ⟨0, 0⟩

/-- `blindedZeroAdversary` is uniform strict polynomial time. -/
theorem isPPT_blindedZeroAdversary (F : PrimeOrderGroupFamily) :
    F.blindedZeroAdversary.IsPPT := by
  have hcomp : ComputableInPolyTime
      (fun x : F.BlindedCDHInput => (0, F.encode x.groupParameters 0))
      F.encBlindedCDHInput (encProd encNat encBits) := by
    have hzero : ComputableInPolyTime
        (fun x : F.BlindedCDHInput => F.encode x.groupParameters 0)
        F.encBlindedCDHInput encBits :=
      F.computableInPolyTime_encode_zero (by polytime)
    polytime
  refine hcomp.isPPTOn.congr fun x => ?_
  simp only [blindedZeroAdversary, ZMod.val_zero, ProbComp.eval_map, ProbComp.eval_pure,
    PMF.pure_map]

/-- In any prime-order group generated by `g`, `⟨0, 0⟩` wins `blindedCDHExperiment` with exact
probability `(2 * q - 1) / q ^ 2`. -/
theorem succProbability_blindedCDHExperiment_zero {G : Type} [AddCommGroup G] [DecidableEq G]
    (q : ℕ) [Fact q.Prime] [Module (ZMod q) G] (g : G)
    (hg : Function.Injective fun c : ZMod q => c • g) :
    Experiment.succProbability (blindedCDHExperiment q g fun _ _ _ _ => pure ⟨0, 0⟩) =
      (2 * (q : ℝ≥0) - 1) / (q : ℝ≥0) ^ 2 := by
  have hgame : ProbComp.eval (blindedCDHExperiment q g fun _ _ _ _ => pure ⟨0, 0⟩) =
      (PMF.uniformOfFintype (ZMod q)).bind fun x =>
        (PMF.uniformOfFintype (ZMod q)).map fun y => decide (x = 0 ∨ y = 0) := by
    have heq (α β x y : ZMod q) :
        decide ((0 : G) = blindedDH α x 0 (β • g) (y • g)) = decide (x = 0 ∨ y = 0) := by
      rw [blindedDH_smul_smul, zero_mul, sub_zero, zero_mul, sub_zero]
      have hiff : ((0 : G) = (x * y) • g) ↔ (x = 0 ∨ y = 0) := by
        rw [eq_comm, hg.eq_iff' (zero_smul (ZMod q) g), mul_eq_zero]
      exact Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq, hiff])
    simp only [blindedCDHExperiment, ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform,
      PMF.pure_bind, heq, PMF.bind_const]
    rfl
  rw [Experiment.succProbability, hgame]
  exact succProbability_uniform_or_eq_zero q

private theorem le_succProbability_pmf_bind_of_le {α : Type*} (setup : PMF α)
    (step : α → PMF Bool) (c : ℝ≥0)
    (hstep : ∀ d ∈ setup.support, c ≤ Game.succProbability (step d)) :
    c ≤ Game.succProbability (setup.bind step) := by
  rw [← ENNReal.coe_le_coe, Game.coe_succProbability_ennreal]
  refine PMF.le_bind_apply_on_support _ fun d hd => ?_
  have h := hstep d hd
  rw [← ENNReal.coe_le_coe, Game.coe_succProbability_ennreal] at h
  exact h

/-- Across any setup supported on groups of order at most `B`, `F.blindedZeroAdversary` succeeds
in `F.blindedCDHGame setup` with probability at least `(2 * B - 1) / B ^ 2`. -/
theorem succProbability_blindedCDHGame_blindedZeroAdversary_ge (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) (n B : ℕ)
    (hB : ∀ d ∈ (setup n).support, F.order d ≤ B) :
    (2 * (B : ℝ≥0) - 1) / (B : ℝ≥0) ^ 2 ≤
      Game.succProbability (F.blindedCDHGame setup F.blindedZeroAdversary n) := by
  refine le_succProbability_pmf_bind_of_le (setup n) _ _ fun d hd => ?_
  have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  have hpt := succProbability_blindedCDHExperiment_zero (F.order d) (F.generator d)
    (F.smul_generator_injective d)
  exact (two_mul_sub_one_div_sq_anti (F.prime_order d).one_le (hB d hd)).trans_eq hpt.symm

/-- Any concrete `Game.SuccWithin` bound on `F.blindedCDHGame setup` admitting
`F.blindedZeroAdversary` cannot fall below `(2 * B - 1) / B ^ 2` when all supported orders are
at most `B`. -/
theorem not_blindedCDHGame_succWithin_lt (F : PrimeOrderGroupFamily) {Resource : Type*}
    (setup : ℕ → PMF F.Desc)
    (Within : ℕ → Resource → F.BlindedCDHAdversary → Prop)
    (ε : ℕ → Resource → ℝ≥0) (n : ℕ) (r : Resource) (B : ℕ)
    (hw : Within n r F.blindedZeroAdversary)
    (hB : ∀ d ∈ (setup n).support, F.order d ≤ B)
    (hlt : ε n r < (2 * (B : ℝ≥0) - 1) / (B : ℝ≥0) ^ 2) :
    ¬ Game.SuccWithin (F.blindedCDHGame setup) Within ε := by
  intro hsucc
  exact not_lt_of_ge (succProbability_blindedCDHGame_blindedZeroAdversary_ge F setup n B hB)
    ((hsucc n r _ hw).trans_lt hlt)

/-- Uniform guessing adversary for two-point Blinded-CDH: outputs distinct exponents `0, 1` and
zero elements `⟨0, 0, 0⟩`. -/
@[expose] def blindedPairZeroAdversary (F : PrimeOrderGroupFamily) :
    F.BlindedCDHPairAdversary :=
  fun _ _ _ _ _ => pure ⟨0, 1, 0, 0, 0⟩

/-- `blindedPairZeroAdversary` is uniform strict polynomial time. -/
theorem isPPT_blindedPairZeroAdversary (F : PrimeOrderGroupFamily) :
    F.blindedPairZeroAdversary.IsPPT := by
  have hcomp : ComputableInPolyTime
      (fun x : F.BlindedCDHPairInput =>
        ({ exponent₁ := 0, exponent₂ := 1, right := F.encode x.groupParameters 0,
           value₁ := F.encode x.groupParameters 0,
           value₂ := F.encode x.groupParameters 0 } : BlindedCDHPairAnswerWords))
      F.encBlindedCDHPairInput encBlindedCDHPairAnswerWords := by
    have hzero : ComputableInPolyTime
        (fun x : F.BlindedCDHPairInput => F.encode x.groupParameters 0)
        F.encBlindedCDHPairInput encBits :=
      F.computableInPolyTime_encode_zero (by polytime)
    have hmk : ComputableInPolyTime
        (fun x : F.BlindedCDHPairInput =>
          (0, 1, F.encode x.groupParameters 0, F.encode x.groupParameters 0,
            F.encode x.groupParameters 0))
        F.encBlindedCDHPairInput
        (encProd encNat (encProd encNat (encProd encBits (encProd encBits encBits)))) := by
      polytime
    exact ComputableInPolyTime.of_enc_eq hmk fun x => by
      rw [encBlindedCDHPairAnswerWords_apply]
  refine hcomp.isPPTOn.congr fun x => ?_
  have : Fact (F.order x.groupParameters).Prime := ⟨F.prime_order x.groupParameters⟩
  simp only [blindedPairZeroAdversary, blindedCDHPairAnswerWords, ZMod.val_zero, ZMod.val_one,
    ProbComp.eval_map, ProbComp.eval_pure, PMF.pure_map]

/-- In any prime-order group generated by `g`, `⟨0, 1, 0, 0, 0⟩` wins `blindedCDHPairExperiment`
with exact probability `(2 * q - 1) / q ^ 2`. -/
theorem succProbability_blindedCDHPairExperiment_zero {G : Type} [AddCommGroup G] [DecidableEq G]
    (q : ℕ) [Fact q.Prime] [Module (ZMod q) G] (g : G)
    (hg : Function.Injective fun c : ZMod q => c • g) :
    Experiment.succProbability (blindedCDHPairExperiment q g fun _ _ _ => pure ⟨0, 1, 0, 0, 0⟩) =
      (2 * (q : ℝ≥0) - 1) / (q : ℝ≥0) ^ 2 := by
  have heq (α β x : ZMod q) :
      decide ((0 : ZMod q) ≠ 1 ∧ (0 : G) = blindedDH α x 0 (β • g) 0 ∧
        (0 : G) = blindedDH α x 1 (β • g) 0) = decide (x - α = 0 ∨ β = 0) := by
    have h1 : (0 : G) = blindedDH α x 0 (β • g) 0 := by
      simp only [blindedDH, zero_mul, sub_zero, zero_smul, sub_self, smul_zero]
    have h2 : ((0 : G) = blindedDH α x 1 (β • g) 0) ↔ (x - α = 0 ∨ β = 0) := by
      have hzero : (0 : G) = (0 : ZMod q) • g := (zero_smul (ZMod q) g).symm
      rw [blindedDH, one_mul, one_smul, zero_sub, smul_neg, smul_smul, ← neg_smul, eq_comm, hzero,
        hg.eq_iff, neg_eq_zero, mul_eq_zero]
    have hiff : ((0 : ZMod q) ≠ 1 ∧ (0 : G) = blindedDH α x 0 (β • g) 0 ∧
        (0 : G) = blindedDH α x 1 (β • g) 0) ↔ (x - α = 0 ∨ β = 0) :=
      ⟨fun h => h2.mp h.2.2, fun h => ⟨zero_ne_one, h1, h2.mpr h⟩⟩
    exact Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq, hiff])
  have hgame : ProbComp.eval (blindedCDHPairExperiment q g fun _ _ _ => pure ⟨0, 1, 0, 0, 0⟩) =
      (PMF.uniformOfFintype (ZMod q)).bind fun x =>
        (PMF.uniformOfFintype (ZMod q)).map fun y => decide (x = 0 ∨ y = 0) := by
    simp only [blindedCDHPairExperiment, ProbComp.eval_bind, ProbComp.eval_pure,
      ProbComp.eval_uniform, PMF.pure_bind, heq]
    have hshift (α β : ZMod q) :
        ((PMF.uniformOfFintype (ZMod q)).bind fun x : ZMod q =>
          PMF.pure (decide (x - α = 0 ∨ β = 0))) =
          (PMF.uniformOfFintype (ZMod q)).bind fun u : ZMod q =>
            PMF.pure (decide (u = 0 ∨ β = 0)) :=
      PMF.uniformOfFintype_bind_equiv (Equiv.subRight α)
        (fun u : ZMod q => PMF.pure (decide (u = 0 ∨ β = 0)))
    have hinner (α : ZMod q) :
        ((PMF.uniformOfFintype (ZMod q)).bind fun β : ZMod q =>
          (PMF.uniformOfFintype (ZMod q)).bind fun x : ZMod q =>
            PMF.pure (decide (x - α = 0 ∨ β = 0))) =
          (PMF.uniformOfFintype (ZMod q)).bind fun u : ZMod q =>
            (PMF.uniformOfFintype (ZMod q)).bind fun β : ZMod q =>
              PMF.pure (decide (u = 0 ∨ β = 0)) := by
      simp_rw [hshift α]
      exact PMF.bind_comm _ _ _
    simp_rw [hinner]
    rw [PMF.bind_const]
    rfl
  rw [Experiment.succProbability, hgame]
  exact succProbability_uniform_or_eq_zero q

/-- Across any setup supported on groups of order at most `B`, `F.blindedPairZeroAdversary`
succeeds in `F.blindedCDHPairGame setup` with probability at least `(2 * B - 1) / B ^ 2`. -/
theorem succProbability_blindedCDHPairGame_blindedPairZeroAdversary_ge
    (F : PrimeOrderGroupFamily) (setup : ℕ → PMF F.Desc) (n B : ℕ)
    (hB : ∀ d ∈ (setup n).support, F.order d ≤ B) :
    (2 * (B : ℝ≥0) - 1) / (B : ℝ≥0) ^ 2 ≤
      Game.succProbability (F.blindedCDHPairGame setup F.blindedPairZeroAdversary n) := by
  refine le_succProbability_pmf_bind_of_le (setup n) _ _ fun d hd => ?_
  have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  have hpt := succProbability_blindedCDHPairExperiment_zero (F.order d) (F.generator d)
    (F.smul_generator_injective d)
  exact (two_mul_sub_one_div_sq_anti (F.prime_order d).one_le (hB d hd)).trans_eq hpt.symm

/-- Any concrete `Game.SuccWithin` bound on `F.blindedCDHPairGame setup` admitting
`F.blindedPairZeroAdversary` cannot fall below `(2 * B - 1) / B ^ 2` when all supported orders are
at most `B`. -/
theorem not_blindedCDHPairGame_succWithin_lt (F : PrimeOrderGroupFamily) {Resource : Type*}
    (setup : ℕ → PMF F.Desc)
    (Within : ℕ → Resource → F.BlindedCDHPairAdversary → Prop)
    (ε : ℕ → Resource → ℝ≥0) (n : ℕ) (r : Resource) (B : ℕ)
    (hw : Within n r F.blindedPairZeroAdversary)
    (hB : ∀ d ∈ (setup n).support, F.order d ≤ B)
    (hlt : ε n r < (2 * (B : ℝ≥0) - 1) / (B : ℝ≥0) ^ 2) :
    ¬ Game.SuccWithin (F.blindedCDHPairGame setup) Within ε := by
  intro hsucc
  exact not_lt_of_ge
    (succProbability_blindedCDHPairGame_blindedPairZeroAdversary_ge F setup n B hB)
    ((hsucc n r _ hw).trans_lt hlt)

end PrimeOrderGroupFamily

/-! ### 2. List-CDH: concrete `Q`-scaling transfers and enumeration attack -/

section ListFixed

/-- Conditional reduction step helper: fixed-group `Game.SuccWithin` transfer for
`listCDHExperiment` through `listCDHToCDH` with an exactly uniform index below `Q n`. -/
theorem fixedListCDH_succWithin_of_cdh
    {G : ℕ → Type} [∀ n, AddCommGroup (G n)] [∀ n, DecidableEq (G n)]
    (q : ℕ → ℕ) [∀ n, NeZero (q n)] [∀ n, Module (ZMod (q n)) (G n)] (g : ∀ n, G n)
    (Q : ℕ → ℕ) {CDHResource TargetResource : Type*}
    (CDHWithin : ℕ → CDHResource → ((n : ℕ) → G n → G n → ProbComp (G n)) → Prop)
    (TargetWithin : ℕ → TargetResource →
      ((n : ℕ) → G n → G n → ProbComp (List (G n))) → Prop)
    (ε : ℕ → CDHResource → ℝ≥0)
    (hcdh : Game.SuccWithin (fun adv n => ProbComp.eval (cdhExperiment (q n) (g n) (adv n)))
      CDHWithin ε)
    (mapRes : ℕ → TargetResource → CDHResource)
    (hwithin : ∀ n r adv, TargetWithin n r adv →
      CDHWithin n (mapRes n r)
        (fun m => listCDHToCDH (g m) (Fin.val <$> ProbComp.unifFin (Q m - 1)) (adv m))) :
    Game.SuccWithin (fun adv n => ProbComp.eval (listCDHExperiment (q n) (g n) (Q n) (adv n)))
      TargetWithin (fun n r => Q n * ε n (mapRes n r)) := by
  intro n r adv hA
  have hle := hcdh n (mapRes n r)
    (fun m => listCDHToCDH (g m) (Fin.val <$> ProbComp.unifFin (Q m - 1)) (adv m))
    (hwithin n r adv hA)
  have hbound := listCDHAdvantage_le_mul_cdhAdvantage (q n) (g n) (Q n) (adv n)
  simpa only [listCDHAdvantage, cdhAdvantage, Experiment.succProbability] using
    hbound.trans (mul_le_mul_of_nonneg_left hle zero_le)

end ListFixed

namespace PrimeOrderGroupFamily

/-- Conditional reduction step helper: transfers a concrete `(CDHWithin, ε)` bound on
`F.cdhGame setup` through `F.listCDHToCDHAdversary width Q` to `F.listCDHGame setup Q`, paying
multiplicative factor `Q n` and fair-coin sampling error `Q n / 2 ^ width n`. Efficiency is
certified separately by `isPPT_listCDHToCDHAdversary`. -/
theorem listCDH_succWithin_of_cdh (F : PrimeOrderGroupFamily)
    {CDHResource TargetResource : Type*} (setup : ℕ → PMF F.Desc) (width Q : ℕ → ℕ)
    (CDHWithin : ℕ → CDHResource → F.CDHAdversary → Prop)
    (TargetWithin : ℕ → TargetResource → F.ListCDHAdversary → Prop)
    (ε : ℕ → CDHResource → ℝ≥0)
    (hcdh : Game.SuccWithin (F.cdhGame setup) CDHWithin ε)
    (mapRes : ℕ → TargetResource → CDHResource)
    (hwithin : ∀ n r adv, TargetWithin n r adv →
      CDHWithin n (mapRes n r) (F.listCDHToCDHAdversary width Q adv)) :
    Game.SuccWithin (F.listCDHGame setup Q) TargetWithin
      (fun n r => Q n * ε n (mapRes n r) + Q n / 2 ^ width n) :=
  Game.SuccWithin.of_reduction hcdh (F.listCDHToCDHAdversary width Q) mapRes
    (fun n _ => Q n) (fun n _ => Q n / 2 ^ width n) hwithin
    (fun n _ adv _ => F.succProbability_listCDHGame_le setup width Q adv n)

/-- Uniform enumeration attacker for List-CDH: outputs `[0 • g, 1 • g, …, (L n - 1) • g]`. -/
@[expose] def enumListAdversary (F : PrimeOrderGroupFamily) (L : ℕ → ℕ) : F.ListCDHAdversary :=
  fun n d _ _ => pure (List.ofFn fun i : Fin (L n) => (i.val : ZMod (F.order d)) • F.generator d)

/-- `enumListAdversary L` is uniform strict polynomial time whenever `L` is computable in
polynomial time in unary. -/
theorem isPPT_enumListAdversary (F : PrimeOrderGroupFamily) {L : ℕ → ℕ}
    (hL : ComputableInPolyTime L encUnary encUnary) :
    (F.enumListAdversary L).IsPPT := by
  have hcomp : ComputableInPolyTime
      (fun x : F.CDHInput => (List.range (L x.secParam)).map
        fun i => F.smul (x.groupParameters, i, F.encode x.groupParameters
          (F.generator x.groupParameters)))
      F.encCDHInput (encList encBits) := by
    have hL' : ComputableInPolyTime (fun x : F.CDHInput => L x.secParam) F.encCDHInput encUnary :=
      hL.comp (by polytime)
    have hrng : ComputableInPolyTime (fun x : F.CDHInput => List.range (L x.secParam))
        F.encCDHInput (encList encUnary) := ComputableInPolyTime.range.comp hL'
    have hstep : ComputableInPolyTime
        (fun p : F.CDHInput × ℕ => F.smul (p.1.groupParameters, p.2,
          F.encode p.1.groupParameters (F.generator p.1.groupParameters)))
        (encProd F.encCDHInput encUnary) encBits := by
      have hd : ComputableInPolyTime (fun p : F.CDHInput × ℕ => p.1.groupParameters)
          (encProd F.encCDHInput encUnary) F.encDesc := by polytime
      have hi : ComputableInPolyTime (fun p : F.CDHInput × ℕ => p.2)
          (encProd F.encCDHInput encUnary) encNat :=
        ComputableInPolyTime.unary_to_binary.comp (by polytime)
      have hgen := F.computableInPolyTime_encode_generator hd
      exact F.computableInPolyTime_smul.comp (hd.prod (hi.prod hgen))
    exact ComputableInPolyTime.mapWithInput hrng hstep
  refine hcomp.isPPTOn.congr fun x => ?_
  have hlist :
      (List.ofFn fun i : Fin (L x.secParam) =>
          (i.val : ZMod (F.order x.groupParameters)) • F.generator x.groupParameters).map
        (F.encode x.groupParameters) =
      (List.range (L x.secParam)).map fun i => F.smul (x.groupParameters, i,
        F.encode x.groupParameters (F.generator x.groupParameters)) := by
    apply List.ext_getElem (by simp)
    intro i hi₁ hi₂
    simp [List.getElem_map, List.getElem_ofFn, List.getElem_range, F.smul_encode]
  simp only [enumListAdversary, ProbComp.eval_map, ProbComp.eval_pure, PMF.pure_map, hlist]

private theorem mem_enumList_take_iff {G : Type} [AddCommGroup G]
    (q : ℕ) [NeZero q] [Module (ZMod q) G] (g : G)
    (hg : Function.Injective fun c : ZMod q => c • g) {Q L : ℕ}
    (hLQ : L ≤ Q) (hLq : L ≤ q) (x : ZMod q) :
    (x • g ∈ (List.ofFn fun i : Fin L => (i.val : ZMod q) • g).take Q) ↔ x.val < L := by
  rw [List.take_of_length_le (by rw [List.length_ofFn]; exact hLQ)]
  constructor
  · intro hx
    obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hx
    rw [List.length_ofFn] at hi
    rw [List.getElem_ofFn] at heq
    rw [hg heq.symm, ZMod.val_natCast, Nat.mod_eq_of_lt (hi.trans_le hLq)]
    exact hi
  · intro hx
    have hlen : x.val < (List.ofFn fun i : Fin L => (i.val : ZMod q) • g).length := by
      simp only [List.length_ofFn]; exact hx
    have hmem := List.getElem_mem hlen
    simpa only [List.getElem_ofFn, ZMod.natCast_zmod_val] using hmem

private theorem eval_enumList_row {G : Type} [AddCommGroup G] [DecidableEq G]
    (q : ℕ) [Fact q.Prime] [Module (ZMod q) G] (g : G)
    (hg : Function.Injective fun c : ZMod q => c • g) {Q L : ℕ}
    (hL0 : 0 < L) (hLQ : L ≤ Q) (hLq : L ≤ q) (a : ZMod q) :
    ((PMF.uniformOfFintype (ZMod q)).map fun b : ZMod q =>
      decide ((a * b) • g ∈ (List.ofFn fun i : Fin L => (i.val : ZMod q) • g).take Q)) true =
      if a = 0 then 1 else (L : ℝ≥0∞) / q := by
  have hfun : (fun b : ZMod q =>
      decide ((a * b) • g ∈ (List.ofFn fun i : Fin L => (i.val : ZMod q) • g).take Q)) =
      fun b : ZMod q => decide ((a * b).val < L) := by
    funext b
    exact Bool.eq_iff_iff.mpr
      (by simp only [decide_eq_true_eq]; exact mem_enumList_take_iff q g hg hLQ hLq (a * b))
  rw [hfun]
  by_cases ha : a = 0
  · simp only [ha, zero_mul, ZMod.val_zero, hL0, decide_true, ↓reduceIte]
    change ((PMF.uniformOfFintype (ZMod q)).map (Function.const _ true)) true = 1
    rw [PMF.map_const, PMF.pure_apply_self]
  · simp only [ha, ↓reduceIte]
    have hcomp : (fun b : ZMod q => decide ((a * b).val < L)) =
        (fun z : ZMod q => decide (z.val < L)) ∘ Equiv.mulLeft₀ a ha := by
      funext b; rfl
    rw [hcomp, ← PMF.map_comp, PMF.uniformOfFintype_map_equiv (Equiv.mulLeft₀ a ha),
      PMF.map_apply, tsum_fintype]
    have hterm (z : ZMod q) :
        (if true = decide (z.val < L) then (PMF.uniformOfFintype (ZMod q)) z else 0) =
          if z.val < L then (q : ℝ≥0∞)⁻¹ else 0 := by
      rw [PMF.uniformOfFintype_apply, ZMod.card]
      by_cases hz : z.val < L
      · simp only [hz, decide_true, ↓reduceIte]
      · simp only [hz, decide_false, Bool.true_eq_false, ↓reduceIte]
    have hsum_eq :
        (∑ b : ZMod q,
          @ite ℝ≥0∞ (true = decide (b.val < L)) (Classical.propDecidable _)
            ((PMF.uniformOfFintype (ZMod q)) b) 0) =
          ∑ b : ZMod q, if b.val < L then (q : ℝ≥0∞)⁻¹ else 0 :=
      Finset.sum_congr rfl fun z _ => by convert hterm z
    rw [hsum_eq, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hbij : (Finset.univ.filter fun z : ZMod q => z.val < L).card = L := by
      refine Finset.card_eq_of_bijective (fun i hi => ((i : ℕ) : ZMod q)) ?_ ?_ ?_
      · intro z hz
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
        exact ⟨z.val, hz, by simp⟩
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, ZMod.val_natCast,
          Nat.mod_eq_of_lt (hi.trans_le hLq)]
        exact hi
      · intro i j hi hj heq
        have := congrArg ZMod.val heq
        simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt (hi.trans_le hLq),
          Nat.mod_eq_of_lt (hj.trans_le hLq)] using this
    rw [hbij, div_eq_mul_inv]

/-- In any prime-order group generated by `g`, enumerating `L` multiples (`0 < L ≤ min Q q`)
wins `listCDHExperiment` with exact probability `(q + (q - 1) * L) / q ^ 2`. -/
theorem succProbability_listCDHExperiment_enumList {G : Type} [AddCommGroup G] [DecidableEq G]
    (q : ℕ) [Fact q.Prime] [Module (ZMod q) G] (g : G)
    (hg : Function.Injective fun c : ZMod q => c • g) (Q L : ℕ) (hL0 : 0 < L)
    (hLQ : L ≤ Q) (hLq : L ≤ q) :
    Experiment.succProbability (listCDHExperiment q g Q
        fun _ _ => pure (List.ofFn fun i : Fin L => (i.val : ZMod q) • g)) =
      ((q : ℝ≥0) + ((q : ℝ≥0) - 1) * L) / (q : ℝ≥0) ^ 2 := by
  have hsum :
      ProbComp.eval (listCDHExperiment q g Q
        fun _ _ => pure (List.ofFn fun i : Fin L => (i.val : ZMod q) • g)) true =
        (q : ℝ≥0∞)⁻¹ * (1 + ((q - 1 : ℕ) : ℝ≥0∞) * ((L : ℝ≥0∞) / q)) := by
    simp only [listCDHExperiment, ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform,
      PMF.pure_bind]
    have hmap (a : ZMod q) :
        ((PMF.uniformOfFintype (ZMod q)).bind fun b : ZMod q => PMF.pure (decide ((a * b) • g ∈
            (List.ofFn fun i : Fin L => (i.val : ZMod q) • g).take Q))) =
          (PMF.uniformOfFintype (ZMod q)).map fun b : ZMod q =>
            decide ((a * b) • g ∈ (List.ofFn fun i : Fin L => (i.val : ZMod q) • g).take Q) :=
      rfl
    simp only [hmap, PMF.bind_apply, tsum_fintype, eval_enumList_row q g hg hL0 hLQ hLq,
      PMF.uniformOfFintype_apply, ZMod.card]
    rw [← Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod q))]
    simp only [↓reduceIte]
    have hrest : ∀ a ∈ Finset.univ.erase (0 : ZMod q),
        (if a = 0 then (1 : ℝ≥0∞) else (L : ℝ≥0∞) / q) = (L : ℝ≥0∞) / q := by
      intro a ha
      simp only [Finset.mem_erase] at ha
      simp only [ha.1, ↓reduceIte]
    rw [Finset.sum_congr rfl hrest, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, ZMod.card, nsmul_eq_mul]
  have hq1 : 1 ≤ q := (Fact.out : q.Prime).one_le
  have hqne : (q : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : q.Prime).ne_zero
  have hqdiv : (L : ℝ≥0∞) / q ≠ ⊤ :=
    ENNReal.div_ne_top (ENNReal.natCast_ne_top L) hqne
  have hterm : ((q - 1 : ℕ) : ℝ≥0∞) * ((L : ℝ≥0∞) / q) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hqdiv
  apply NNReal.eq
  rw [Experiment.succProbability, Game.coe_succProbability, hsum, ENNReal.toReal_mul,
    ENNReal.toReal_add ENNReal.one_ne_top hterm, ENNReal.toReal_mul, ENNReal.toReal_div,
    ENNReal.toReal_one, ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
    ENNReal.toReal_natCast, Nat.cast_sub hq1, Nat.cast_one,
    NNReal.coe_div, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_mul,
    NNReal.coe_sub (show (1 : ℝ≥0) ≤ q by exact_mod_cast hq1), NNReal.coe_natCast, NNReal.coe_one,
    NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_natCast]
  have hqr : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : q.Prime).ne_zero
  field_simp

/-- Across any setup supported on groups of order in `[L n, B]` with `L n ≤ Q n`,
`F.enumListAdversary L` succeeds with probability at least `L n / B` in `F.listCDHGame setup Q`. -/
theorem succProbability_listCDHGame_enumList_ge (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) (Q L : ℕ → ℕ) (n B : ℕ)
    (hLQ : L n ≤ Q n) (hord : ∀ d ∈ (setup n).support, L n ≤ F.order d ∧ F.order d ≤ B) :
    (L n : ℝ≥0) / B ≤ Game.succProbability (F.listCDHGame setup Q (F.enumListAdversary L) n) := by
  rcases Nat.eq_zero_or_pos (L n) with hL0 | hLpos
  · simp [hL0]
  obtain ⟨d₀, hd₀⟩ := (setup n).support_nonempty
  have hBpos : 0 < B := (F.prime_order d₀).pos.trans_le (hord d₀ hd₀).2
  refine le_succProbability_pmf_bind_of_le (setup n) _ _ fun d hd => ?_
  have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  have hpt := succProbability_listCDHExperiment_enumList (F.order d) (F.generator d)
    (F.smul_generator_injective d) (Q n) (L n) hLpos hLQ (hord d hd).1
  have hdiv : (L n : ℝ≥0) / B ≤ ((F.order d : ℝ≥0) + ((F.order d : ℝ≥0) - 1) * L n) /
      (F.order d : ℝ≥0) ^ 2 := by
    rw [← NNReal.coe_le_coe]
    push_cast [NNReal.coe_sub (show (1 : ℝ≥0) ≤ F.order d by
      exact_mod_cast (F.prime_order d).one_le)]
    have hqpos : (0 : ℝ) < F.order d := Nat.cast_pos.mpr (F.prime_order d).pos
    have hBposR : (0 : ℝ) < B := Nat.cast_pos.mpr hBpos
    rw [div_le_div_iff₀ hBposR (by positivity)]
    have h1 : 0 ≤ (L n : ℝ) * F.order d * ((B : ℝ) - F.order d) :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        (sub_nonneg.mpr (Nat.cast_le.mpr (hord d hd).2))
    have h2 : 0 ≤ ((F.order d : ℝ) - L n) * B :=
      mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr (hord d hd).1)) (Nat.cast_nonneg _)
    linarith
  exact hdiv.trans_eq hpt.symm

/-- Any concrete `Game.SuccWithin` bound on `F.listCDHGame setup Q` admitting
`F.enumListAdversary L` (with `L n ≤ Q n` and supported orders in `[L n, B]`) cannot fall below
`L n / B`. -/
theorem not_listCDHGame_succWithin_lt (F : PrimeOrderGroupFamily) {Resource : Type*}
    (setup : ℕ → PMF F.Desc) (Q L : ℕ → ℕ)
    (Within : ℕ → Resource → F.ListCDHAdversary → Prop)
    (ε : ℕ → Resource → ℝ≥0) (n : ℕ) (r : Resource) (B : ℕ)
    (hw : Within n r (F.enumListAdversary L))
    (hLQ : L n ≤ Q n)
    (hord : ∀ d ∈ (setup n).support, L n ≤ F.order d ∧ F.order d ≤ B)
    (hlt : ε n r < (L n : ℝ≥0) / B) :
    ¬ Game.SuccWithin (F.listCDHGame setup Q) Within ε := by
  intro hsucc
  exact not_lt_of_ge (succProbability_listCDHGame_enumList_ge F setup Q L n B hLQ hord)
    ((hsucc n r _ hw).trans_lt hlt)

end PrimeOrderGroupFamily

/-! ### 3. Even-order DDH parity break (`Game.IndistinguishableWithin`) -/

namespace CyclicGroupFamily

/-- Across any setup supported on groups of even order, `ddhParityDistinguisher F` achieves exact
concrete distinguishing advantage `1 / 2` between `F.ddhRealGame setup` and
`F.ddhRandomGame setup`. Efficiency is certified separately by
`CyclicGroupFamily.isPPT_ddhParityDistinguisher`. -/
theorem advantage_ddhParityDistinguisher_eq_half (F : CyclicGroupFamily)
    (setup : ℕ → PMF F.Desc) (n : ℕ)
    (heven : ∀ d ∈ (setup n).support, Even (F.order d)) :
    Game.advantage (F.ddhRealGame setup (ddhParityDistinguisher F) n)
      (F.ddhRandomGame setup (ddhParityDistinguisher F) n) = 1 / 2 := by
  have hreal : F.ddhRealGame setup (ddhParityDistinguisher F) n = PMF.pure true :=
    (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun d hd =>
      eval_ddhRealExperiment_ddhParityDistinguisher (F.order d) (F.generator d)
        (heven d hd) (F.smul_generator_injective d)).trans (PMF.bind_const _ _)
  have hrand :
      F.ddhRandomGame setup (ddhParityDistinguisher F) n = PMF.uniformOfFintype Bool :=
    (PMF.bind_congr_on_support _ _ (fun _ => PMF.uniformOfFintype Bool) fun d hd =>
      eval_ddhRandomExperiment_ddhParityDistinguisher (F.order d) (F.generator d)
        (heven d hd) (F.smul_generator_injective d)).trans (PMF.bind_const _ _)
  rw [hreal, hrand, Game.advantage]
  have hs1 : Game.succProbability (PMF.pure true) = 1 := by simp [Game.succProbability]
  have hs2 : Game.succProbability (PMF.uniformOfFintype Bool) = 1 / 2 := by
    simp only [Game.succProbability, PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat,
      ENNReal.toNNReal_inv, ENNReal.toNNReal_ofNat, one_div]
  rw [hs1, hs2, ← NNReal.coe_inj, coe_nndist, NNReal.dist_eq]
  norm_num

/-- Any concrete `Game.IndistinguishableWithin` bound between `F.ddhRealGame setup` and
`F.ddhRandomGame setup` over a class `Within` admitting `ddhParityDistinguisher F` cannot fall
below `1 / 2` when all supported groups at `n` have even order. -/
theorem not_ddh_indistinguishableWithin_lt (F : CyclicGroupFamily) {Resource : Type*}
    (setup : ℕ → PMF F.Desc)
    (Within : ℕ → Resource → F.DDHDistinguisher → Prop)
    (ε : ℕ → Resource → ℝ≥0) (n : ℕ) (r : Resource)
    (hw : Within n r (ddhParityDistinguisher F))
    (heven : ∀ d ∈ (setup n).support, Even (F.order d))
    (hlt : ε n r < 1 / 2) :
    ¬ Game.IndistinguishableWithin (F.ddhRealGame setup) (F.ddhRandomGame setup) Within ε := by
  intro hind
  exact not_lt_of_ge (le_of_eq (advantage_ddhParityDistinguisher_eq_half F setup n heven).symm)
    ((hind n r _ hw).trans_lt hlt)

end CyclicGroupFamily

end Cslib.Crypto
