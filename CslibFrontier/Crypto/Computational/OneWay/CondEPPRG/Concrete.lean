/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.OneWay.CondEPPRG
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.BitString
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.PPT

/-!
# Concrete security for conditional entropy-preserving PRGs and regularity buckets

Resource-indexed concrete counterparts of
`CslibFrontier.Crypto.Computational.OneWay.CondEPPRG`, expressed with
`Cslib.Crypto.Game.IndistinguishableWithin` and `Cslib.Crypto.Game.SuccWithin` over arbitrary
caller-supplied resource predicates:

* concrete conditional PRG games (`condEPPRGRealGame`, `condEPPRGIdealGame`), post-processing
  transfers, and concrete-to-asymptotic recoveries of `CondEPPRG`, `OneWay`, and `OneWayOn`;
* concrete `regularityBucket` inversion and blind-image collision bounds (`condInversionGame`,
  `uniformGuessInverter`, `blindImageGame`), relating finite bucket densities and fiber sizes
  to any concrete `Game.SuccWithin` one-wayness guarantee;
* exact concrete distinguishing (`headZeroDistinguisher`, achieving `= 1 / 2` against ideal and
  `= 1` against opposite-leading-bit ensembles) and exact `= 1` inversion attacks
  (`zeroWordInverter`, `idInverter`).

## Main definitions

* `Cslib.Crypto.condEPPRGRealGame`, `Cslib.Crypto.condEPPRGIdealGame`: concrete real and ideal
  distinguishing games for conditional PRGs.
* `Cslib.Crypto.condInversionGame`, `Cslib.Crypto.uniformGuessInverter`,
  `Cslib.Crypto.blindImageGame`: conditional inversion and blind-prediction collision games.
* `Cslib.Crypto.headZeroDistinguisher`, `Cslib.Crypto.zeroWordInverter`,
  `Cslib.Crypto.idInverter`: certified uniform strict-PPT concrete attackers.

## Main results

* `Cslib.Crypto.condEPPRG_of_indistinguishableWithin`,
  `Cslib.Crypto.oneWay_of_succWithin`: recover asymptotic `CondEPPRG` and `OneWay` from concrete
  security along polynomial resource schedules.
* `Cslib.Crypto.indistinguishableWithin_condEPPRG_postprocess`: post-processing transfer for
  concrete conditional PRGs.
* `Cslib.Crypto.le_succProbability_condInversionGame_regularityBucket`,
  `Cslib.Crypto.regularityBucket_card_pow_le_of_succWithin`,
  `Cslib.Crypto.succWithin_blindImageGame_regularityBucket`: finite concrete bounds on
  `regularityBucket` fibers, densities, and collisions.
* `Cslib.Crypto.not_indistinguishableWithin_condEPPRG_of_head_false`,
  `Cslib.Crypto.not_condEPPRG_of_head_false`,
  `Cslib.Crypto.not_succWithin_inversionGame_zeroWordInverter`: concrete and asymptotic breaks.
-/

public section

namespace Cslib.Crypto

open Filter Probability Turing.MultiTapeTM
open scoped NNReal ENNReal

/-! ### Concrete conditional PRG games and asymptotic recovery -/

/-- Concrete real game for a conditional PRG `G` sampled over conditional seed sets `E n`. -/
@[expose] noncomputable def condEPPRGRealGame (G : List Bool → List Bool)
    (E : ∀ n, Finset (BitString n)) (hE : ∀ n, (E n).Nonempty)
    (adversary : Distinguisher) (n : ℕ) : Game :=
  (((PMF.uniformOfFinset (E n) (hE n)).map List.ofFn).map G).bind
    fun y => ProbComp.eval (adversary n y)

/-- Concrete ideal uniform game for a conditional PRG with log-stretch `γ`. -/
@[expose] noncomputable def condEPPRGIdealGame (γ : ℕ) (adversary : Distinguisher)
    (n : ℕ) : Game :=
  (BitString.uniformList (n + γ * Nat.log 2 n)).bind fun y => ProbComp.eval (adversary n y)

/-- Full-seed `Finset.univ` sampling on `BitString n` reproduces `BitString.uniformList n`. -/
theorem uniformOfFinset_univ_map_ofFn (n : ℕ) :
    (PMF.uniformOfFinset (Finset.univ : Finset (BitString n)) Finset.univ_nonempty).map
      List.ofFn = BitString.uniformList n := by
  have huniv :
      PMF.uniformOfFinset (Finset.univ : Finset (BitString n)) Finset.univ_nonempty =
        PMF.uniformOfFintype (BitString n) := by
    ext a
    simp only [PMF.uniformOfFinset_apply, Finset.mem_univ, ↓reduceIte,
      PMF.uniformOfFintype_apply, Finset.card_univ]
  rw [huniv, BitString.uniformList]

/-- On `E n = Finset.univ`, `condEPPRGRealGame` agrees with `(uniformList n).map G`. -/
theorem condEPPRGRealGame_univ_eq (G : List Bool → List Bool) (adversary : Distinguisher)
    (n : ℕ) :
    condEPPRGRealGame G (fun _ => Finset.univ) (fun _ => Finset.univ_nonempty) adversary n =
      ((BitString.uniformList n).map G).bind fun y => ProbComp.eval (adversary n y) := by
  rw [condEPPRGRealGame, uniformOfFinset_univ_map_ofFn]

/-- Recover asymptotic `Game.Indistinguishable` for `(condEPPRGRealGame, condEPPRGIdealGame)`
from concrete `Game.IndistinguishableWithin` along polynomial resource schedules. -/
theorem indistinguishable_condEPPRG_of_indistinguishableWithin {G : List Bool → List Bool}
    {γ : ℕ} {E : ∀ n, Finset (BitString n)} {hE : ∀ n, (E n).Nonempty}
    {Resource : Type*} {Within : ℕ → Resource → Distinguisher → Prop}
    {ε : ℕ → Resource → ℝ≥0} (PolyResource : (ℕ → Resource) → Prop)
    (hsec : Game.IndistinguishableWithin (condEPPRGRealGame G E hE)
      (condEPPRGIdealGame γ) Within ε)
    (hsched : ∀ adversary : Distinguisher, IsPPT encBool adversary →
      ∃ r : ℕ → Resource, PolyResource r ∧ ∀ n, Within n (r n) adversary)
    (hneg : ∀ r : ℕ → Resource, PolyResource r → Negligible fun n => ε n (r n)) :
    Game.Indistinguishable (condEPPRGRealGame G E hE) (condEPPRGIdealGame γ)
      (IsPPT encBool) :=
  hsec.indistinguishable PolyResource hsched hneg

/-- Recover asymptotic `CondEPPRG G μ γ α` from concrete `Game.IndistinguishableWithin` over an
arbitrary resource predicate `Within` along schedules achieving the `μ` advantage bound. -/
theorem condEPPRG_of_indistinguishableWithin {G : List Bool → List Bool} {μ : ℕ → ℝ} {γ α : ℕ}
    {E : ∀ n, Finset (BitString n)} {hE : ∀ n, (E n).Nonempty}
    {Resource : Type*} {Within : ℕ → Resource → Distinguisher → Prop}
    {ε : ℕ → Resource → ℝ≥0} (PolyResource : (ℕ → Resource) → Prop)
    (hG : ComputableInPolyTime G encBits encBits)
    (hlen : ∀ z : List Bool, (G z).length = z.length + γ * Nat.log 2 z.length)
    (hsec : Game.IndistinguishableWithin (condEPPRGRealGame G E hE)
      (condEPPRGIdealGame γ) Within ε)
    (hsched : ∀ adversary : Distinguisher, IsPPT encBool adversary →
      ∃ r : ℕ → Resource, PolyResource r ∧ ∀ n, Within n (r n) adversary)
    (hbound : ∀ r : ℕ → Resource, PolyResource r → ∀ᶠ n : ℕ in atTop, (ε n (r n) : ℝ) ≤ μ n)
    (hent : ∀ᶠ n : ℕ in atTop, (n : ℝ) - (α : ℝ) * (Nat.log 2 n : ℝ) ≤
      PMF.entropy ((PMF.uniformOfFinset (E n) (hE n)).map fun x =>
        BitString.ofList (n + γ * Nat.log 2 n) (G (List.ofFn x)))) :
    CondEPPRG G μ γ α := by
  refine ⟨hG, hlen, E, hE, fun adversary hadv => ?_, hent⟩
  obtain ⟨r, hr, hwithin⟩ := hsched adversary hadv
  filter_upwards [hbound r hr] with n hn
  exact (NNReal.coe_le_coe.mpr (hsec n (r n) adversary (hwithin n))).trans hn

/-- Post-processing preserves concrete conditional PRG indistinguishability whenever `post n`
transforms the ideal distribution `BitString.uniformList (n + γ * log n)` into
`BitString.uniformList (n + γ' * log n)`. -/
theorem indistinguishableWithin_condEPPRG_postprocess {G : List Bool → List Bool}
    {post : ℕ → List Bool → List Bool} {γ γ' : ℕ}
    {E : ∀ n, Finset (BitString n)} {hE : ∀ n, (E n).Nonempty}
    {SourceRes TargetRes : Type*}
    {SourceWithin : ℕ → SourceRes → Distinguisher → Prop}
    {TargetWithin : ℕ → TargetRes → Distinguisher → Prop}
    {ε : ℕ → SourceRes → ℝ≥0} (mapRes : ℕ → TargetRes → SourceRes)
    (hpostIdeal : ∀ n,
      (BitString.uniformList (n + γ * Nat.log 2 n)).map (post n) =
        BitString.uniformList (n + γ' * Nat.log 2 n))
    (hsec : Game.IndistinguishableWithin (condEPPRGRealGame G E hE)
      (condEPPRGIdealGame γ) SourceWithin ε)
    (hw : ∀ n r adv, TargetWithin n r adv →
      SourceWithin n (mapRes n r) fun k y => adv k (post k y)) :
    Game.IndistinguishableWithin
      (condEPPRGRealGame (fun z => post z.length (G z)) E hE)
      (condEPPRGIdealGame γ') TargetWithin fun n r => ε n (mapRes n r) := by
  intro n r adv htarget
  have hreal :
      condEPPRGRealGame (fun z => post z.length (G z)) E hE adv n =
        condEPPRGRealGame G E hE (fun k y => adv k (post k y)) n := by
    simp only [condEPPRGRealGame]
    have hmap :
        (((PMF.uniformOfFinset (E n) (hE n)).map List.ofFn).map
          fun z => post z.length (G z)) =
        ((((PMF.uniformOfFinset (E n) (hE n)).map List.ofFn).map G).map (post n)) := by
      simp only [PMF.map_comp]
      refine Probability.PMF.map_congr_on_support _ _ _ fun x _ => ?_
      simp only [Function.comp_def, List.length_ofFn]
    rw [hmap, PMF.bind_map]
    rfl
  have hideal :
      condEPPRGIdealGame γ' adv n =
        condEPPRGIdealGame γ (fun k y => adv k (post k y)) n := by
    rw [condEPPRGIdealGame, ← hpostIdeal n, PMF.bind_map]
    rfl
  rw [hreal, hideal]
  exact hsec n (mapRes n r) (fun k y => adv k (post k y)) (hw n r adv htarget)

/-- Deterministic polynomial-time post-processing preserves uniform strict-PPT distinguishers. -/
theorem isPPT_postprocessDistinguisher {post : ℕ → List Bool → List Bool}
    (hpost : ComputableInPolyTime (fun p : ℕ × List Bool => post p.1 p.2)
      (encProd encUnary encBits) encBits)
    {adv : Distinguisher} (hadv : IsPPT encBool adv) :
    IsPPT encBool fun k y => adv k (post k y) :=
  hadv.on.preprocess ((ComputableInPolyTime.fst encUnary encBits).prod hpost)

/-- Recover asymptotic `OneWayOn f valid` from concrete `Game.SuccWithin` on
`inversionGameOn f valid` along polynomial resource schedules. -/
theorem oneWayOn_of_succWithin {f : List Bool → List Bool}
    {valid : ℕ → List Bool → Bool} (hf : ComputableInPolyTime f encBits encBits)
    {Resource : Type*} {Within : ℕ → Resource → Inverter → Prop}
    {ε : ℕ → Resource → ℝ≥0} (PolyResource : (ℕ → Resource) → Prop)
    (hsec : Game.SuccWithin
      (fun adv n => ProbComp.eval (inversionGameOn f valid adv n)) Within ε)
    (hsched : ∀ adv : Inverter, IsPPT encBits adv →
      ∃ r : ℕ → Resource, PolyResource r ∧ ∀ n, Within n (r n) adv)
    (hneg : ∀ r : ℕ → Resource, PolyResource r → Negligible fun n => ε n (r n)) :
    OneWayOn f valid := by
  refine OneWayOn.of_negligible hf fun adv hadv => ?_
  obtain ⟨r, hr, hw⟩ := hsched adv hadv
  exact negligible_of_le (hneg r hr) fun n => hsec n (r n) adv (hw n)

/-- Recover asymptotic `OneWay f` from concrete `Game.SuccWithin` on `inversionGame f` along
polynomial resource schedules. -/
theorem oneWay_of_succWithin {f : List Bool → List Bool}
    (hf : ComputableInPolyTime f encBits encBits)
    {Resource : Type*} {Within : ℕ → Resource → Inverter → Prop}
    {ε : ℕ → Resource → ℝ≥0} (PolyResource : (ℕ → Resource) → Prop)
    (hsec : Game.SuccWithin (fun adv n => ProbComp.eval (inversionGame f adv n)) Within ε)
    (hsched : ∀ adv : Inverter, IsPPT encBits adv →
      ∃ r : ℕ → Resource, PolyResource r ∧ ∀ n, Within n (r n) adv)
    (hneg : ∀ r : ℕ → Resource, PolyResource r → Negligible fun n => ε n (r n)) :
    OneWay f :=
  oneWayOn_true_iff.mp (oneWayOn_of_succWithin hf PolyResource hsec hsched hneg)

/-! ### Concrete `regularityBucket` bounds and trivial-inverter relations -/

/-- Conditional inversion game drawing `x` uniformly from `E n` and accepting `x'` iff
`f x' = f x`. -/
@[expose] noncomputable def condInversionGame (f : List Bool → List Bool)
    (E : ∀ n, Finset (BitString n)) (hE : ∀ n, (E n).Nonempty)
    (adversary : Inverter) (n : ℕ) : Game :=
  ((PMF.uniformOfFinset (E n) (hE n)).map List.ofFn).bind fun x =>
    (ProbComp.eval (adversary n (f x))).bind fun x' => PMF.pure (decide (f x' = f x))

/-- On `E n = Finset.univ`, `condInversionGame` coincides with `ProbComp.eval (inversionGame f)`. -/
theorem condInversionGame_univ_eq (f : List Bool → List Bool) (adversary : Inverter) (n : ℕ) :
    condInversionGame f (fun _ => Finset.univ) (fun _ => Finset.univ_nonempty) adversary n =
      ProbComp.eval (inversionGame f adversary n) := by
  rw [condInversionGame, uniformOfFinset_univ_map_ofFn, inversionGame, inversionExperiment]
  simp only [pmf_norm, BitString.eval_sampleList, beq_eq_decide]

/-- Blind-guessing inverter returning a uniform `n`-bit string regardless of `f x`. -/
@[expose] noncomputable def uniformGuessInverter : Inverter :=
  fun n _ => BitString.sampleList n

/-- `uniformGuessInverter` is uniformly strict PPT on `encBits`. -/
@[program_certificate]
theorem isPPT_uniformGuessInverter : IsPPT encBits uniformGuessInverter :=
  isPPTOn_sampleList.preprocess (ComputableInPolyTime.fst encUnary encBits)

private theorem succ_uniformGuess_at (f : List Bool → List Bool) {n : ℕ} (x : BitString n) :
    ((BitString.uniformList n).bind fun x' =>
      PMF.pure (decide (f x' = f (List.ofFn x)))) true =
      (Nat.card {x' : BitString n // f (List.ofFn x') = f (List.ofFn x)} : ℝ≥0∞) / 2 ^ n := by
  rw [BitString.uniformList, PMF.bind_map, PMF.bind_apply, tsum_fintype]
  dsimp only [Function.comp_def]
  have hterm :
      (∑ x' : BitString n,
        (PMF.uniformOfFintype (BitString n)) x' *
          (PMF.pure (decide (f (List.ofFn x') = f (List.ofFn x)))) true) =
      (2 ^ n : ℝ≥0∞)⁻¹ *
        ((Finset.univ.filter fun x' : BitString n =>
          f (List.ofFn x') = f (List.ofFn x)).card : ℝ≥0∞) := by
    calc (∑ x' : BitString n,
          (PMF.uniformOfFintype (BitString n)) x' *
            (PMF.pure (decide (f (List.ofFn x') = f (List.ofFn x)))) true)
        = ∑ x' : BitString n,
            (2 ^ n : ℝ≥0∞)⁻¹ *
              (if f (List.ofFn x') = f (List.ofFn x) then (1 : ℝ≥0∞) else 0) := by
          refine Finset.sum_congr rfl fun x' _ => ?_
          rw [PMF.uniformOfFintype_apply, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
          push_cast
          by_cases hfx : f (List.ofFn x') = f (List.ofFn x)
          · simp only [hfx, decide_true, PMF.pure_apply_self, ↓reduceIte]
          · simp only [hfx, decide_false, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte]
      _ = (2 ^ n : ℝ≥0∞)⁻¹ *
            ∑ x' : BitString n,
              (if f (List.ofFn x') = f (List.ofFn x) then (1 : ℝ≥0∞) else 0) := by
          rw [Finset.mul_sum]
      _ = (2 ^ n : ℝ≥0∞)⁻¹ *
            ((Finset.univ.filter fun x' : BitString n =>
              f (List.ofFn x') = f (List.ofFn x)).card : ℝ≥0∞) := by
          rw [Finset.sum_boole]
  rw [hterm, mul_comm, ← div_eq_mul_inv, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- On any conditional domain `E n` inside `regularityBucket ... r`, `uniformGuessInverter`
achieves conditional inversion success probability at least `2 ^ r.val / 2 ^ n`. -/
theorem le_succProbability_condInversionGame_regularityBucket (f : List Bool → List Bool)
    {n : ℕ} (r : Fin (n + 1)) (E : ∀ k, Finset (BitString k)) (hE : ∀ k, (E k).Nonempty)
    (hsub : E n ⊆ regularityBucket (fun x : BitString n => f (List.ofFn x)) r) :
    (2 : ℝ≥0) ^ r.val / 2 ^ n ≤
      Game.succProbability (condInversionGame f E hE uniformGuessInverter n) := by
  have hle : (((2 : ℝ≥0) ^ r.val / 2 ^ n : ℝ≥0) : ℝ≥0∞) ≤
      (condInversionGame f E hE uniformGuessInverter n) true := by
    rw [condInversionGame, PMF.bind_map]
    dsimp only [uniformGuessInverter, Function.comp_def]
    simp only [BitString.eval_sampleList]
    refine Cslib.Probability.PMF.le_bind_apply_on_support _ fun x hx => ?_
    have hxMem : x ∈ E n := (PMF.mem_support_uniformOfFinset_iff (hE n) x).mp hx
    have hcard := (card_fiber_of_mem_regularityBucket
      (fun y : BitString n => f (List.ofFn y)) r (hsub hxMem)).1
    rw [succ_uniformGuess_at f x]
    have hnum : ((2 ^ r.val : ℕ) : ℝ≥0∞) ≤
        (Nat.card {x' : BitString n // f (List.ofFn x') = f (List.ofFn x)} : ℝ≥0∞) := by
      exact_mod_cast hcard
    have hdiv := ENNReal.div_le_div_right hnum (2 ^ n : ℝ≥0∞)
    simpa only [ENNReal.coe_div (pow_ne_zero n two_ne_zero), ENNReal.coe_pow,
      ENNReal.coe_ofNat, Nat.cast_pow, Nat.cast_ofNat] using hdiv
  have htop := ne_top_of_le_ne_top ENNReal.one_ne_top
    (PMF.coe_le_one (condInversionGame f E hE uniformGuessInverter n) true)
  rw [Game.succProbability]
  exact (ENNReal.toNNReal_coe ((2 : ℝ≥0) ^ r.val / 2 ^ n)).symm.trans_le
    (ENNReal.toNNReal_mono htop hle)

/-- Lower bound on `uniformGuessInverter`'s full `inversionGame` success probability in terms of the
cardinality of any `regularityBucket` for `x ↦ f (List.ofFn x)`. -/
theorem le_succProbability_inversionGame_regularityBucket (f : List Bool → List Bool)
    {n : ℕ} (r : Fin (n + 1)) :
    let S := regularityBucket (fun x : BitString n => f (List.ofFn x)) r
    ((S.card : ℝ≥0) * 2 ^ r.val) / (2 ^ n * 2 ^ n) ≤
      Game.succProbability (ProbComp.eval (inversionGame f uniformGuessInverter n)) := by
  intro S
  have hle : ((((S.card : ℝ≥0) * 2 ^ r.val) / (2 ^ n * 2 ^ n) : ℝ≥0) : ℝ≥0∞) ≤
      (ProbComp.eval (inversionGame f uniformGuessInverter n)) true := by
    rw [inversionGame, inversionExperiment]
    simp only [pmf_norm, uniformGuessInverter, BitString.eval_sampleList, beq_eq_decide]
    rw [BitString.uniformList, PMF.bind_map, PMF.bind_apply, tsum_fintype]
    have hcast :
        ((((S.card : ℝ≥0) * 2 ^ r.val) / (2 ^ n * 2 ^ n) : ℝ≥0) : ℝ≥0∞) =
          (((S.card : ℝ≥0∞) * (2 ^ r.val : ℕ)) / (2 ^ n * 2 ^ n)) := by
      rw [ENNReal.coe_div (mul_ne_zero (pow_ne_zero n two_ne_zero) (pow_ne_zero n two_ne_zero))]
      push_cast
      rfl
    rw [hcast]
    calc (((S.card : ℝ≥0∞) * (2 ^ r.val : ℕ)) / (2 ^ n * 2 ^ n))
        = ∑ _x ∈ S, (2 ^ n : ℝ≥0∞)⁻¹ * ((2 ^ r.val : ℕ) / 2 ^ n) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          rw [div_eq_mul_inv, div_eq_mul_inv, ENNReal.mul_inv
            (Or.inl (pow_ne_zero n two_ne_zero))
            (Or.inl (ENNReal.pow_ne_top ENNReal.ofNat_ne_top))]
          ring
      _ ≤ ∑ x ∈ S, (PMF.uniformOfFintype (BitString n)) x *
            ((BitString.uniformList n).bind fun x' =>
              PMF.pure (decide (f x' = f (List.ofFn x)))) true := by
          refine Finset.sum_le_sum fun x hx => ?_
          rw [PMF.uniformOfFintype_apply, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
            succ_uniformGuess_at f x]
          push_cast
          refine mul_le_mul_of_nonneg_left (ENNReal.div_le_div_right ?_ (2 ^ n : ℝ≥0∞)) bot_le
          exact_mod_cast (card_fiber_of_mem_regularityBucket
            (fun y : BitString n => f (List.ofFn y)) r hx).1
      _ ≤ ∑ x : BitString n, (PMF.uniformOfFintype (BitString n)) x *
            ((BitString.uniformList n).bind fun x' =>
              PMF.pure (decide (f x' = f (List.ofFn x)))) true :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => bot_le
  have htop := ne_top_of_le_ne_top ENNReal.one_ne_top
    (PMF.coe_le_one (ProbComp.eval (inversionGame f uniformGuessInverter n)) true)
  rw [Game.succProbability]
  exact (ENNReal.toNNReal_coe (((S.card : ℝ≥0) * 2 ^ r.val) / (2 ^ n * 2 ^ n))).symm.trans_le
    (ENNReal.toNNReal_mono htop hle)

/-- For every `f` and `n`, there exists a regularity index `r : Fin (n + 1)` such that
`uniformGuessInverter` succeeds with probability at least `2 ^ r.val / ((n + 1) * 2 ^ n)`. -/
theorem exists_regularityBucket_succProbability_ge (f : List Bool → List Bool) (n : ℕ) :
    ∃ r : Fin (n + 1),
      (2 : ℝ≥0) ^ r.val / ((n + 1 : ℝ≥0) * 2 ^ n) ≤
        Game.succProbability (ProbComp.eval (inversionGame f uniformGuessInverter n)) := by
  obtain ⟨r, _, hdense, _⟩ := exists_regularity_bucket (fun x : BitString n => f (List.ofFn x))
  refine ⟨r, ?_⟩
  have h1 := le_succProbability_inversionGame_regularityBucket f r
  refine le_trans ?_ h1
  have hcard : (2 ^ n : ℝ≥0) ≤ (n + 1 : ℝ≥0) *
      (regularityBucket (fun x : BitString n => f (List.ofFn x)) r).card := by
    exact_mod_cast hdense
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc (2 : ℝ≥0) ^ r.val * (2 ^ n * 2 ^ n)
      ≤ 2 ^ r.val * (((n + 1 : ℝ≥0) *
          (regularityBucket (fun x : BitString n => f (List.ofFn x)) r).card) * 2 ^ n) := by
        gcongr
    _ = ((regularityBucket (fun x : BitString n => f (List.ofFn x)) r).card : ℝ≥0) *
          2 ^ r.val * ((n + 1 : ℝ≥0) * 2 ^ n) := by ring

/-- Concrete regularity bound from any `Game.SuccWithin` guarantee for `inversionGame f`:
whenever `Within n res uniformGuessInverter` holds, every bucket `r` satisfies
`S.card * 2 ^ r ≤ ε n res * 2 ^ (2 * n)` and every dense bucket satisfies
`2 ^ r ≤ ε n res * ((n + 1) * 2 ^ n)`. -/
theorem regularityBucket_card_pow_le_of_succWithin {f : List Bool → List Bool}
    {Resource : Type*} {Within : ℕ → Resource → Inverter → Prop} {ε : ℕ → Resource → ℝ≥0}
    (hsec : Game.SuccWithin (fun adv k => ProbComp.eval (inversionGame f adv k)) Within ε)
    {n : ℕ} {res : Resource} (hw : Within n res uniformGuessInverter) (r : Fin (n + 1)) :
    let S := regularityBucket (fun x : BitString n => f (List.ofFn x)) r
    (S.card : ℝ≥0) * 2 ^ r.val ≤ ε n res * (2 ^ n * 2 ^ n) := by
  intro S
  have hge := le_succProbability_inversionGame_regularityBucket f r
  have hle := hsec n res uniformGuessInverter hw
  exact (div_le_iff₀ (by positivity)).mp (hge.trans hle)

/-- Dense-bucket corollary of `regularityBucket_card_pow_le_of_succWithin`: any concrete
one-wayness bound `ε n res` covering `uniformGuessInverter` bounds `2 ^ r.val`. -/
theorem regularityBucket_pow_le_of_succWithin {f : List Bool → List Bool}
    {Resource : Type*} {Within : ℕ → Resource → Inverter → Prop} {ε : ℕ → Resource → ℝ≥0}
    (hsec : Game.SuccWithin (fun adv k => ProbComp.eval (inversionGame f adv k)) Within ε)
    {n : ℕ} {res : Resource} (hw : Within n res uniformGuessInverter) {r : Fin (n + 1)}
    (hdense : 2 ^ n ≤ (n + 1) *
      (regularityBucket (fun x : BitString n => f (List.ofFn x)) r).card) :
    (2 : ℝ≥0) ^ r.val ≤ ε n res * ((n + 1 : ℝ≥0) * 2 ^ n) := by
  have hcard := regularityBucket_card_pow_le_of_succWithin hsec hw r
  have h2n : (2 ^ n : ℝ≥0) ≤ (n + 1 : ℝ≥0) *
      (regularityBucket (fun x : BitString n => f (List.ofFn x)) r).card := by
    exact_mod_cast hdense
  have hpowPos : (0 : ℝ≥0) < 2 ^ n := pow_pos two_pos n
  calc (2 : ℝ≥0) ^ r.val
      = ((2 ^ n : ℝ≥0) * 2 ^ r.val) / 2 ^ n := by field_simp [hpowPos.ne']
    _ ≤ ((n + 1 : ℝ≥0) * ((regularityBucket (fun x : BitString n => f (List.ofFn x)) r).card *
          2 ^ r.val)) / 2 ^ n := by
        refine div_le_div_of_nonneg_right ?_ bot_le
        calc (2 ^ n : ℝ≥0) * 2 ^ r.val
            ≤ ((n + 1 : ℝ≥0) * (regularityBucket
                (fun x : BitString n => f (List.ofFn x)) r).card) * 2 ^ r.val :=
              mul_le_mul_of_nonneg_right h2n bot_le
          _ = _ := by ring
    _ ≤ ((n + 1 : ℝ≥0) * (ε n res * (2 ^ n * 2 ^ n))) / 2 ^ n := by
        refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcard bot_le) bot_le
    _ = ε n res * ((n + 1 : ℝ≥0) * 2 ^ n) := by field_simp [hpowPos.ne']

/-- Blind image-prediction game on conditional domain `E n`: a predictor `pred n` samples a
target image `y` before seeing `x`, and wins iff `y = f (List.ofFn x)`. -/
@[expose] noncomputable def blindImageGame (f : List Bool → List Bool)
    (E : ∀ n, Finset (BitString n)) (hE : ∀ n, (E n).Nonempty)
    (pred : ℕ → ProbComp (List Bool)) (n : ℕ) : Game :=
  (ProbComp.eval (pred n)).bind fun y =>
    ((PMF.uniformOfFinset (E n) (hE n)).map fun x => decide (y = f (List.ofFn x)))

private theorem map_uniformOfFinset_decide_le (f : List Bool → List Bool) {n : ℕ}
    (r : Fin (n + 1)) (S : Finset (BitString n)) (hS : S.Nonempty)
    (hS_eq : S = regularityBucket (fun x : BitString n => f (List.ofFn x)) r)
    (hdense : 2 ^ n ≤ (n + 1) * S.card) (y : List Bool) :
    ((PMF.uniformOfFinset S hS).map fun x => decide (y = f (List.ofFn x))) true ≤
      (((2 * (n + 1 : ℝ≥0) * 2 ^ r.val) / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
  let filt : Finset (BitString n) := S.filter fun x => decide (y = f (List.ofFn x)) = true
  have hsum :
      ((PMF.uniformOfFinset S hS).map fun x => decide (y = f (List.ofFn x))) true =
        (filt.card : ℝ≥0∞) / (S.card : ℝ≥0∞) := by
    rw [PMF.map_apply, tsum_fintype, div_eq_mul_inv]
    refine (Finset.sum_congr rfl
      (g := fun x => if x ∈ filt then (S.card : ℝ≥0∞)⁻¹ else 0) fun x _ => ?_).trans ?_
    · by_cases hx : x ∈ filt
      · have hxS : x ∈ S := (Finset.mem_filter.mp hx).1
        have hdec : true = decide (y = f (List.ofFn x)) := (Finset.mem_filter.mp hx).2.symm
        simp only [hx, hxS, hdec, PMF.uniformOfFinset_apply, ↓reduceIte]
      · have hnot : ¬ (x ∈ S ∧ true = decide (y = f (List.ofFn x))) := fun ⟨hs, hd⟩ =>
          hx (Finset.mem_filter.mpr ⟨hs, hd.symm⟩)
        by_cases hs : x ∈ S
        · have hnd : ¬ (true = decide (y = f (List.ofFn x))) := fun hd => hnot ⟨hs, hd⟩
          simp only [hx, hnd, ↓reduceIte]
        · simp only [hx, PMF.uniformOfFinset_apply, hs, ↓reduceIte, ite_self]
    · rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  rw [hsum]
  rcases Nat.eq_zero_or_pos filt.card with h0 | hpos
  · simp only [h0, Nat.cast_zero, ENNReal.zero_div, zero_le]
  · obtain ⟨x0, hx0⟩ := Finset.card_pos.mp hpos
    have hx0_S : x0 ∈ S := (Finset.mem_filter.mp hx0).1
    have hx0_mem : x0 ∈ regularityBucket (fun x : BitString n => f (List.ofFn x)) r :=
      hS_eq ▸ hx0_S
    have hx0_eq : f (List.ofFn x0) = y :=
      (decide_eq_true_eq.mp (Finset.mem_filter.mp hx0).2).symm
    have hupper := (card_fiber_of_mem_regularityBucket
      (fun z : BitString n => f (List.ofFn z)) r hx0_mem).2
    let emb : filt → {x' : BitString n // f (List.ofFn x') = f (List.ofFn x0)} :=
      fun x => ⟨x.val, by
        rw [hx0_eq]
        exact (decide_eq_true_eq.mp (Finset.mem_filter.mp x.property).2).symm⟩
    have hemb : Function.Injective emb := fun _ _ h =>
      Subtype.ext (congrArg
        (Subtype.val : {x' : BitString n // f (List.ofFn x') = f (List.ofFn x0)} → BitString n) h)
    have hfilt_le_nat : filt.card ≤ 2 ^ (r.val + 1) := by
      have hle_fib : Fintype.card filt ≤
          Fintype.card {x' : BitString n // f (List.ofFn x') = f (List.ofFn x0)} :=
        Fintype.card_le_of_injective emb hemb
      rw [Fintype.card_coe, ← Nat.card_eq_fintype_card] at hle_fib
      exact hle_fib.trans hupper.le
    have hfilt_le : (filt.card : ℝ≥0) ≤ 2 * 2 ^ r.val := by
      have h1 : filt.card ≤ 2 * 2 ^ r.val := by simpa only [pow_succ'] using hfilt_le_nat
      exact_mod_cast h1
    have h2n_le : (2 ^ n : ℝ≥0) ≤ (n + 1 : ℝ≥0) * S.card := by exact_mod_cast hdense
    have hnn : (filt.card : ℝ≥0) / (S.card : ℝ≥0) ≤ (2 * (n + 1 : ℝ≥0) * 2 ^ r.val) / 2 ^ n := by
      have hSpos : (0 : ℝ≥0) < S.card := Nat.cast_pos.mpr hS.card_pos
      rw [div_le_div_iff₀ hSpos (pow_pos two_pos n)]
      calc (filt.card : ℝ≥0) * 2 ^ n
          ≤ (2 * 2 ^ r.val) * ((n + 1 : ℝ≥0) * S.card) :=
            mul_le_mul hfilt_le h2n_le bot_le bot_le
        _ = (2 * (n + 1 : ℝ≥0) * 2 ^ r.val) * S.card := by ring
    have h1 :
        (((filt.card : ℝ≥0) / (S.card : ℝ≥0) : ℝ≥0) : ℝ≥0∞) ≤
          (((2 * (n + 1 : ℝ≥0) * 2 ^ r.val) / 2 ^ n : ℝ≥0) : ℝ≥0∞) :=
      ENNReal.coe_le_coe.mpr hnn
    simpa only [ENNReal.coe_div (Nat.cast_ne_zero.mpr hS.card_pos.ne'), ENNReal.coe_natCast]
      using h1

/-- Any blind image predictor on a dense regularity bucket `r n` hits the true image with
probability at most `2 * (n + 1) * 2 ^ (r n).val / 2 ^ n`, yielding a concrete `Game.SuccWithin`
guarantee over any resource predicate `Within`. -/
theorem succWithin_blindImageGame_regularityBucket (f : List Bool → List Bool)
    (r : ∀ n, Fin (n + 1)) (E : ∀ n, Finset (BitString n)) (hE : ∀ n, (E n).Nonempty)
    (hE_eq : ∀ n, E n = regularityBucket (fun x : BitString n => f (List.ofFn x)) (r n))
    (hdense : ∀ n, 2 ^ n ≤ (n + 1) * (E n).card)
    {Resource : Type*} (Within : ℕ → Resource → (ℕ → ProbComp (List Bool)) → Prop) :
    Game.SuccWithin (blindImageGame f E hE) Within
      fun n _ => (2 * (n + 1 : ℝ≥0) * 2 ^ (r n).val) / 2 ^ n := by
  intro n _ pred _
  have hle :
      (blindImageGame f E hE pred n) true ≤
        (((2 * (n + 1 : ℝ≥0) * 2 ^ (r n).val) / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
    rw [blindImageGame]
    exact Cslib.Probability.PMF.bind_apply_le_on_support _ fun y _ =>
      map_uniformOfFinset_decide_le f (r n) (E n) (hE n) (hE_eq n) (hdense n) y
  exact (ENNReal.toNNReal_mono ENNReal.coe_ne_top hle).trans_eq (ENNReal.toNNReal_coe _)

/-! ### Exact concrete distinguishing and inversion attacks -/

/-- Efficient distinguisher accepting iff the candidate output's first bit is `false`. -/
@[expose] def headZeroDistinguisher : Distinguisher :=
  fun _ y => pure (decide (y.headD true = false))

/-- `headZeroDistinguisher` is uniformly strict PPT on `encBool`. -/
@[program_certificate]
theorem isPPT_headZeroDistinguisher : IsPPT encBool headZeroDistinguisher := by
  have hs := ComputableInPolyTime.snd encUnary encBits
  have hhead : ComputableInPolyTime (fun p : ℕ × List Bool => p.2.headD true)
      (encProd encUnary encBits) encBool :=
    (ComputableInPolyTime.headD (encA := encBool) (encL := encList encBool) true).comp
      (ComputableInPolyTime.bitsToList.comp hs)
  exact (hhead.decide_eq' (.const false)).isPPTOn

private theorem ideal_headZeroDistinguisher_pmf {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    ((BitString.uniformList m).bind fun y => ProbComp.eval (headZeroDistinguisher n y)) true =
      (2 : ℝ≥0∞)⁻¹ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [BitString.uniformList_succ, PMF.bind_bind]
  have hstep (bit : Bool) :
      (((BitString.uniformList k).map (List.cons bit)).bind fun y =>
        ProbComp.eval (headZeroDistinguisher n y)) = PMF.pure (decide (bit = false)) := by
    rw [PMF.bind_map]
    simp only [Function.comp_def, headZeroDistinguisher, ProbComp.eval_pure, List.headD_cons]
    exact PMF.bind_const (BitString.uniformList k) (PMF.pure (decide (bit = false)))
  simp only [hstep]
  rw [PMF.bind_apply, tsum_fintype, Fintype.sum_bool, PMF.uniformOfFintype_apply,
    PMF.uniformOfFintype_apply, Fintype.card_bool]
  simp only [Nat.cast_ofNat, decide_true, decide_false, PMF.pure_apply_self, PMF.pure_apply,
    Bool.true_eq_false, ↓reduceIte, mul_one, mul_zero, zero_add]

/-- On `condEPPRGIdealGame γ headZeroDistinguisher n`, acceptance probability is `1 / 2`
whenever `1 ≤ n + γ * Nat.log 2 n`. -/
theorem succProbability_condEPPRGIdealGame_headZeroDistinguisher (γ n : ℕ)
    (hlen : 1 ≤ n + γ * Nat.log 2 n) :
    Game.succProbability (condEPPRGIdealGame γ headZeroDistinguisher n) = 1 / 2 := by
  rw [Game.succProbability, condEPPRGIdealGame, ideal_headZeroDistinguisher_pmf hlen n,
    ENNReal.toNNReal_inv, ENNReal.toNNReal_ofNat, one_div]

/-- Whenever every output of `G` on `E n` begins with `false`, `headZeroDistinguisher` accepts
in `condEPPRGRealGame` with exact probability `1`. -/
theorem succProbability_condEPPRGRealGame_headZeroDistinguisher_of_head_false
    {G : List Bool → List Bool} {E : ∀ n, Finset (BitString n)} {hE : ∀ n, (E n).Nonempty}
    {n : ℕ} (hfalse : ∀ x ∈ E n, (G (List.ofFn x)).headD true = false) :
    Game.succProbability (condEPPRGRealGame G E hE headZeroDistinguisher n) = 1 := by
  have h1 :
      condEPPRGRealGame G E hE headZeroDistinguisher n = PMF.pure true := by
    rw [condEPPRGRealGame, PMF.bind_map, PMF.bind_map]
    dsimp only [Function.comp_def]
    refine (Cslib.Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true)
      fun x hx => ?_).trans (PMF.bind_const _ (PMF.pure true))
    have hxMem : x ∈ E n := (PMF.mem_support_uniformOfFinset_iff (hE n) x).mp hx
    simp only [headZeroDistinguisher, ProbComp.eval_pure, hfalse x hxMem, decide_true]
  rw [h1, Game.succProbability, PMF.pure_apply_self, ENNReal.toNNReal_one]

/-- Whenever every output of `G` on `E n` begins with `true`, `headZeroDistinguisher` accepts
in `condEPPRGRealGame` with exact probability `0`. -/
theorem succProbability_condEPPRGRealGame_headZeroDistinguisher_of_head_true
    {G : List Bool → List Bool} {E : ∀ n, Finset (BitString n)} {hE : ∀ n, (E n).Nonempty}
    {n : ℕ} (htrue : ∀ x ∈ E n, (G (List.ofFn x)).headD true = true) :
    Game.succProbability (condEPPRGRealGame G E hE headZeroDistinguisher n) = 0 := by
  have h0 :
      condEPPRGRealGame G E hE headZeroDistinguisher n = PMF.pure false := by
    rw [condEPPRGRealGame, PMF.bind_map, PMF.bind_map]
    dsimp only [Function.comp_def]
    refine (Cslib.Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure false)
      fun x hx => ?_).trans (PMF.bind_const _ (PMF.pure false))
    have hxMem : x ∈ E n := (PMF.mem_support_uniformOfFinset_iff (hE n) x).mp hx
    simp only [headZeroDistinguisher, ProbComp.eval_pure, htrue x hxMem]
    rfl
  rw [h0, Game.succProbability]
  have hp : (PMF.pure false) true = 0 := by
    simp only [PMF.pure_apply, Bool.true_eq_false, ↓reduceIte]
  rw [hp, ENNReal.toNNReal_zero]

/-- Whenever `1 ≤ n + γ * Nat.log 2 n` and every output on `E n` begins with `false`,
`headZeroDistinguisher` achieves exact distinguishing advantage `1 / 2`. -/
theorem advantage_condEPPRG_headZeroDistinguisher_eq_half {G : List Bool → List Bool} {γ : ℕ}
    {E : ∀ n, Finset (BitString n)} {hE : ∀ n, (E n).Nonempty} {n : ℕ}
    (hlen : 1 ≤ n + γ * Nat.log 2 n)
    (hfalse : ∀ x ∈ E n, (G (List.ofFn x)).headD true = false) :
    Game.advantage (condEPPRGRealGame G E hE headZeroDistinguisher n)
      (condEPPRGIdealGame γ headZeroDistinguisher n) = 1 / 2 := by
  apply NNReal.coe_injective
  rw [Game.coe_advantage,
    succProbability_condEPPRGRealGame_headZeroDistinguisher_of_head_false hfalse,
    succProbability_condEPPRGIdealGame_headZeroDistinguisher γ n hlen]
  norm_num

/-- Refute concrete `Game.IndistinguishableWithin` for any generator whose outputs on `E n`
start with `false`, for every `Within` admitting `headZeroDistinguisher` and every
`ε n r < 1 / 2`. -/
theorem not_indistinguishableWithin_condEPPRG_of_head_false {G : List Bool → List Bool} {γ : ℕ}
    {E : ∀ n, Finset (BitString n)} {hE : ∀ n, (E n).Nonempty}
    {Resource : Type*} {Within : ℕ → Resource → Distinguisher → Prop}
    {ε : ℕ → Resource → ℝ≥0} {n : ℕ} {r : Resource}
    (hlen : 1 ≤ n + γ * Nat.log 2 n)
    (hfalse : ∀ x ∈ E n, (G (List.ofFn x)).headD true = false)
    (hw : Within n r headZeroDistinguisher) (hlt : ε n r < 1 / 2) :
    ¬ Game.IndistinguishableWithin (condEPPRGRealGame G E hE)
        (condEPPRGIdealGame γ) Within ε := by
  intro hsec
  have hle := hsec n r headZeroDistinguisher hw
  rw [advantage_condEPPRG_headZeroDistinguisher_eq_half hlen hfalse] at hle
  exact (not_le_of_gt hlt) hle

/-- Refute asymptotic `CondEPPRG G μ γ α` whenever `G` outputs a leading `false` bit on all
`n`-bit inputs and `μ n < 1 / 2` eventually. -/
theorem not_condEPPRG_of_head_false {G : List Bool → List Bool} {μ : ℕ → ℝ} {γ α : ℕ}
    (hbad : ∀ᶠ n in atTop,
      1 ≤ n + γ * Nat.log 2 n ∧ (∀ z : List Bool, z.length = n → (G z).headD true = false) ∧
        μ n < 1 / 2) :
    ¬ CondEPPRG G μ γ α := by
  rintro ⟨-, -, E, hE, hdist, -⟩
  obtain ⟨n, ⟨hlen, hfalse, hμ⟩, hle⟩ :=
    (hbad.and (hdist headZeroDistinguisher isPPT_headZeroDistinguisher)).exists
  have hadv := advantage_condEPPRG_headZeroDistinguisher_eq_half (E := E) (hE := hE) (γ := γ) hlen
    fun x _ => hfalse (List.ofFn x) List.length_ofFn
  change (Game.advantage (condEPPRGRealGame G E hE headZeroDistinguisher n)
      (condEPPRGIdealGame γ headZeroDistinguisher n) : ℝ) ≤ μ n at hle
  rw [hadv] at hle
  norm_num at hle
  linarith

/-- Refute concrete `Game.IndistinguishableWithin` between two conditional real ensembles having
opposite leading output bits, with exact distinguishing advantage `1`. -/
theorem not_indistinguishableWithin_condEPPRG_oppositeHead
    {G₀ G₁ : List Bool → List Bool}
    {E₀ E₁ : ∀ n, Finset (BitString n)}
    {hE₀ : ∀ n, (E₀ n).Nonempty} {hE₁ : ∀ n, (E₁ n).Nonempty}
    {Resource : Type*} {Within : ℕ → Resource → Distinguisher → Prop}
    {ε : ℕ → Resource → ℝ≥0} {n : ℕ} {r : Resource}
    (hfalse : ∀ x ∈ E₀ n, (G₀ (List.ofFn x)).headD true = false)
    (htrue : ∀ x ∈ E₁ n, (G₁ (List.ofFn x)).headD true = true)
    (hw : Within n r headZeroDistinguisher) (hlt : ε n r < 1) :
    ¬ Game.IndistinguishableWithin (condEPPRGRealGame G₀ E₀ hE₀)
        (condEPPRGRealGame G₁ E₁ hE₁) Within ε := by
  intro hsec
  have hle := hsec n r headZeroDistinguisher hw
  have hadv :
      Game.advantage (condEPPRGRealGame G₀ E₀ hE₀ headZeroDistinguisher n)
        (condEPPRGRealGame G₁ E₁ hE₁ headZeroDistinguisher n) = 1 := by
    apply NNReal.coe_injective
    rw [Game.coe_advantage,
      succProbability_condEPPRGRealGame_headZeroDistinguisher_of_head_false hfalse,
      succProbability_condEPPRGRealGame_headZeroDistinguisher_of_head_true htrue]
    norm_num
  rw [hadv] at hle
  exact (not_le_of_gt hlt) hle

/-- Fixed all-zero inverter returning `List.replicate n false`. -/
@[expose] def zeroWordInverter : Inverter :=
  fun n _ => pure (List.replicate n false)

/-- `zeroWordInverter` is uniformly strict PPT on `encBits`. -/
@[program_certificate]
theorem isPPT_zeroWordInverter : IsPPT encBits zeroWordInverter :=
  ((ComputableInPolyTime.bitsReplicate false).comp
    (ComputableInPolyTime.fst encUnary encBits)).isPPTOn

/-- Whenever `List.replicate n false` collides with every `n`-bit input under `f`,
`zeroWordInverter` inverts `f` in `inversionGame` with exact probability `1`. -/
theorem succProbability_inversionGame_zeroWordInverter_eq_one (f : List Bool → List Bool)
    {n : ℕ} (hconst : ∀ x : BitString n, f (List.replicate n false) = f (List.ofFn x)) :
    Game.succProbability (ProbComp.eval (inversionGame f zeroWordInverter n)) = 1 := by
  have h1 : ProbComp.eval (inversionGame f zeroWordInverter n) = PMF.pure true := by
    rw [inversionGame, inversionExperiment]
    simp only [pmf_norm, zeroWordInverter, BitString.eval_sampleList]
    rw [BitString.uniformList, PMF.bind_map]
    dsimp only [Function.comp_def]
    refine (Cslib.Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true)
      fun x _ => ?_).trans (PMF.bind_const _ (PMF.pure true))
    simp only [hconst x, beq_self_eq_true]
  rw [h1, Game.succProbability, PMF.pure_apply_self, ENNReal.toNNReal_one]

/-- Refute concrete `Game.SuccWithin` one-wayness whenever `List.replicate n false` collides with
every `n`-bit input under `f`, `Within n r zeroWordInverter`, and `ε n r < 1`. -/
theorem not_succWithin_inversionGame_zeroWordInverter (f : List Bool → List Bool)
    {Resource : Type*} {Within : ℕ → Resource → Inverter → Prop}
    {ε : ℕ → Resource → ℝ≥0} {n : ℕ} {r : Resource}
    (hconst : ∀ x : BitString n, f (List.replicate n false) = f (List.ofFn x))
    (hw : Within n r zeroWordInverter) (hlt : ε n r < 1) :
    ¬ Game.SuccWithin (fun adv k => ProbComp.eval (inversionGame f adv k)) Within ε := by
  intro hsec
  have hle := hsec n r zeroWordInverter hw
  rw [succProbability_inversionGame_zeroWordInverter_eq_one f hconst] at hle
  exact (not_le_of_gt hlt) hle

/-- Identity inverter returning its challenge `y` unchanged. -/
@[expose] def idInverter : Inverter :=
  fun _ y => pure y

/-- `idInverter` is uniformly strict PPT on `encBits`. -/
@[program_certificate]
theorem isPPT_idInverter : IsPPT encBits idInverter :=
  (ComputableInPolyTime.snd encUnary encBits).isPPTOn

/-- Whenever `f` is idempotent on `n`-bit outputs, `idInverter` succeeds in `inversionGame f`
with exact probability `1`. -/
theorem succProbability_inversionGame_idInverter_eq_one (f : List Bool → List Bool) {n : ℕ}
    (hidem : ∀ x : BitString n, f (f (List.ofFn x)) = f (List.ofFn x)) :
    Game.succProbability (ProbComp.eval (inversionGame f idInverter n)) = 1 := by
  have h1 : ProbComp.eval (inversionGame f idInverter n) = PMF.pure true := by
    rw [inversionGame, inversionExperiment]
    simp only [pmf_norm, idInverter, BitString.eval_sampleList]
    rw [BitString.uniformList, PMF.bind_map]
    dsimp only [Function.comp_def]
    refine (Cslib.Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true)
      fun x _ => ?_).trans (PMF.bind_const _ (PMF.pure true))
    simp only [hidem x, beq_self_eq_true]
  rw [h1, Game.succProbability, PMF.pure_apply_self, ENNReal.toNNReal_one]

/-- Refute concrete `Game.SuccWithin` one-wayness whenever `f` is idempotent on `n`-bit outputs,
`Within n r idInverter`, and `ε n r < 1`. -/
theorem not_succWithin_inversionGame_idInverter (f : List Bool → List Bool)
    {Resource : Type*} {Within : ℕ → Resource → Inverter → Prop}
    {ε : ℕ → Resource → ℝ≥0} {n : ℕ} {r : Resource}
    (hidem : ∀ x : BitString n, f (f (List.ofFn x)) = f (List.ofFn x))
    (hw : Within n r idInverter) (hlt : ε n r < 1) :
    ¬ Game.SuccWithin (fun adv k => ProbComp.eval (inversionGame f adv k)) Within ε := by
  intro hsec
  have hle := hsec n r idInverter hw
  rw [succProbability_inversionGame_idInverter_eq_one f hidem] at hle
  exact (not_le_of_gt hlt) hle

end Cslib.Crypto
