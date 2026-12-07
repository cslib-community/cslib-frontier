/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.PCP.TwoProverGame.XORGame
public import CslibFrontier.Probability.Product
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Data.ZMod.Basic
import CslibFrontier.Foundations.Algebra.Group.AddChar
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# `k`-Player XOR Games over `𝔽_p`, Generalized XOR Games, and Fourier Expansion

This module establishes the core definitions for `k`-player XOR games over a prime field `𝔽_p`
(`ZMod p`, `[Fact p.Prime]`), following [Braverman and Minzer][BravermanMinzer2026]
(`arXiv:2610.30455`):

1. **Additive character helpers for `ZMod.stdAddChar`**: unit-circle conjugation, vector dot-product
   orthogonality (from Mathlib's `AddChar.sum_mulShift` and `ZMod.isPrimitive_stdAddChar`), and the
   uniform real-part gap `Re(ZMod.stdAddChar x) ≤ cos(2π / p) < 1` for `x ≠ 0`.
2. **Generalized XOR games** (`Cslib.PCP.GeneralizedXORGame`): arbitrary finite player index type
   `P` with a joint distribution over question tuples and targets in `ZMod p`, supporting repeated
   parallel play (`powWinProb`, `powValue`) and complex `1`-bounded tensor expectations
   (`tensorBias`).
3. **Canonical `k`-player XOR games** (`Cslib.PCP.KPlayerXORGame`): a distribution `questions` on
   `∀ i : Fin k, Q i` and a target map `target : (∀ i : Fin k, Q i) → ZMod p`, together with its
   embedding into `GeneralizedXORGame` (`toGeneralized`) preserving classical value and `n`-fold
   parallel repetition value.
4. **Fourier expansion and coordinate restriction**
   (`GeneralizedXORGame.powWinProb_eq_sum_tensorBias`,
   `GeneralizedXORGame.norm_tensorBias_le_of_support`): expressing the `n`-fold winning
   probability as an average over characters `a : Fin n → ZMod p` and reducing each term to its
   nonzero support.
5. **Compatibility bridge to `TwoProverGame.xorGame`**
   (`Cslib.PCP.KPlayerXORGame.ofTwoProverXORGame`): when `k = 2` and `p = 2`, exact equality of
   classical values and `n`-fold parallel repetition values with
   `Cslib.PCP.TwoProverGame.xorGame` and `TwoProverGame.pow`.

## Main definitions

* `Cslib.PCP.GeneralizedXORGame`: generalized multi-player XOR game over `ZMod p`.
* `Cslib.PCP.KPlayerXORGame`: canonical `k`-player XOR game over `ZMod p`.
* `Cslib.PCP.KPlayerXORGame.ofTwoProverXORGame`: compatibility embedding from binary two-prover
  XOR games (`TwoProverGame.xorGame`).

## Main results

* `Cslib.PCP.GeneralizedXORGame.powWinProb_eq_sum_tensorBias`: Fourier expansion of the `n`-fold
  parallel repetition winning probability.
* `Cslib.PCP.GeneralizedXORGame.norm_tensorBias_le_of_support`: conditioning out zero-character
  coordinates reduces `tensorBias` to its nonzero character support.
* `Cslib.PCP.KPlayerXORGame.value_ofTwoProverXORGame` and
  `Cslib.PCP.KPlayerXORGame.powValue_ofTwoProverXORGame`: exact compatibility with
  `TwoProverGame.xorGame` and `TwoProverGame.pow`.

## References

* [M. Braverman, D. Minzer, *Parallel Repetition for k-Player XOR Games*][BravermanMinzer2026]
-/

public section

namespace Cslib.PCP

open Finset Real
open Cslib.Probability.PMF (pi pi_apply)

/-! ### Additive character helpers for Mathlib's `ZMod.stdAddChar` -/

section StdAddChar

theorem stdAddChar_sub_eq_mul_conj {p : ℕ} [NeZero p] (x y : ZMod p) :
    ZMod.stdAddChar (x - y) = ZMod.stdAddChar x * starRingEnd ℂ (ZMod.stdAddChar y) := by
  rw [sub_eq_add_neg, AddChar.map_add_eq_mul, AddChar.map_neg_eq_conj]

theorem stdAddChar_mul_conj_self {p : ℕ} [NeZero p] (x : ZMod p) :
    ZMod.stdAddChar x * starRingEnd ℂ (ZMod.stdAddChar x) = 1 := by
  rw [← stdAddChar_sub_eq_mul_conj, sub_self, AddChar.map_zero_eq_one]

private theorem stdAddChar_indicator {p : ℕ} [Fact p.Prime] (x : ZMod p) :
    (if x = 0 then (1 : ℂ) else 0) = ((p : ℂ))⁻¹ * ∑ a : ZMod p, ZMod.stdAddChar (a * x) := by
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  rw [AddChar.sum_mulShift x (ZMod.isPrimitive_stdAddChar p), ZMod.card, Nat.cast_ite,
    Nat.cast_zero]
  split_ifs
  · exact (inv_mul_cancel₀ hp).symm
  · simp only [mul_zero]

theorem sum_stdAddChar_neg_dotProduct {p : ℕ} [Fact p.Prime] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (a : ι → ZMod p) :
    (∑ f : ι → ZMod p, ZMod.stdAddChar (- ∑ i : ι, a i * f i)) =
      if a = 0 then (p : ℂ) ^ Fintype.card ι else 0 := by
  have hprod : (∑ f : ι → ZMod p, ZMod.stdAddChar (- ∑ i : ι, a i * f i)) =
      ∏ i : ι, ∑ b : ZMod p, ZMod.stdAddChar (b * (-a i)) := by
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [← Finset.sum_neg_distrib, AddChar.map_sum_eq_prod]
    exact Finset.prod_congr rfl fun i _ => by congr 1; ring
  rw [hprod]
  simp_rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar p), ZMod.card, neg_eq_zero,
    Nat.cast_ite, Nat.cast_zero]
  by_cases ha : a = 0
  · subst ha
    simp only [Pi.zero_apply, ↓reduceIte, Finset.prod_const, Finset.card_univ]
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 ha
    rw [ite_eq_right ha]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

private theorem stdAddChar_re {p : ℕ} [NeZero p] (x : ZMod p) :
    (ZMod.stdAddChar x).re = Real.cos (2 * Real.pi * (x.val : ℝ) / (p : ℝ)) := by
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_eq_circleExp, Circle.coe_exp, Complex.exp_mul_I]
  simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.cos_ofReal_re, Complex.sin_ofReal_im, mul_zero, zero_mul, sub_zero, add_zero,
    mul_div_assoc]

theorem re_stdAddChar_le_cos {p : ℕ} [Fact p.Prime] {x : ZMod p} (hx : x ≠ 0) :
    (ZMod.stdAddChar x).re ≤ Real.cos (2 * Real.pi / (p : ℝ)) := by
  rw [stdAddChar_re]
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have h2p_pos : 0 < 2 * Real.pi / (p : ℝ) := by positivity
  have hx1 : 1 ≤ x.val := Nat.one_le_iff_ne_zero.mpr fun hv => hx ((ZMod.val_eq_zero x).mp hv)
  have hxlt : x.val ≤ p - 1 := Nat.le_sub_one_of_lt x.val_lt
  have h2p_le_pi : 2 * Real.pi / (p : ℝ) ≤ Real.pi := by
    have hp2 : (2 : ℝ) ≤ p := Nat.cast_le.mpr (Fact.out : p.Prime).two_le
    rw [div_le_iff₀ hp_pos]
    nlinarith [Real.pi_pos]
  set θ : ℝ := 2 * Real.pi * (x.val : ℝ) / (p : ℝ)
  have hθ_ge : 2 * Real.pi / (p : ℝ) ≤ θ := by
    dsimp only [θ]
    have hx1r : (1 : ℝ) ≤ x.val := Nat.one_le_cast.mpr hx1
    rw [div_le_div_iff_of_pos_right hp_pos]
    nlinarith [Real.pi_pos]
  have hθ_le : θ ≤ 2 * Real.pi - 2 * Real.pi / (p : ℝ) := by
    dsimp only [θ]
    have hxle : (x.val : ℝ) ≤ (p : ℝ) - 1 := by
      have h := Nat.cast_le (α := ℝ).mpr hxlt
      rwa [Nat.cast_sub (Fact.out : p.Prime).one_le, Nat.cast_one] at h
    have hmul : 2 * Real.pi * (x.val : ℝ) ≤ 2 * Real.pi * ((p : ℝ) - 1) := by
      nlinarith [Real.pi_pos]
    have hdiv := div_le_div_of_nonneg_right hmul hp_pos.le
    calc 2 * Real.pi * (x.val : ℝ) / (p : ℝ)
        ≤ 2 * Real.pi * ((p : ℝ) - 1) / (p : ℝ) := hdiv
      _ = 2 * Real.pi - 2 * Real.pi / (p : ℝ) := by field_simp [hp_pos.ne']
  rcases le_total θ Real.pi with hle | hge
  · exact Real.strictAntiOn_cos.antitoneOn
      ⟨h2p_pos.le, h2p_le_pi⟩ ⟨by linarith, hle⟩ hθ_ge
  · rw [← Real.cos_two_pi_sub θ]
    exact Real.strictAntiOn_cos.antitoneOn
      ⟨h2p_pos.le, h2p_le_pi⟩ ⟨by linarith, by linarith⟩ (by linarith)

theorem cos_two_pi_div_lt_one {p : ℕ} [Fact p.Prime] :
    Real.cos (2 * Real.pi / (p : ℝ)) < 1 := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hp2 : (2 : ℝ) ≤ p := Nat.cast_le.mpr (Fact.out : p.Prime).two_le
  have h2p_pos : 0 < 2 * Real.pi / (p : ℝ) := by positivity
  have h2p_le_pi : 2 * Real.pi / (p : ℝ) ≤ Real.pi := by
    rw [div_le_iff₀ hp_pos]
    nlinarith [Real.pi_pos]
  simpa only [Real.cos_zero] using Real.strictAntiOn_cos
    (Set.left_mem_Icc.mpr Real.pi_pos.le) ⟨h2p_pos.le, h2p_le_pi⟩ h2p_pos

end StdAddChar

/-! ### Generalized multi-player XOR games -/

/-- A **generalized multi-player XOR game** over `𝔽_p` (`ZMod p`) with player set `P` and
question alphabets `Q` ([Braverman and Minzer, §2][BravermanMinzer2026]): the verifier draws a
challenge tuple together with its target value from `dist`, allowing the same question tuple to
occur with different targets (as arises under gluing). -/
structure GeneralizedXORGame (p : ℕ) (P : Type*) (Q : P → Type*) where
  /-- Joint distribution of challenges and target values in `ZMod p`. -/
  dist : PMF ((∀ i : P, Q i) × ZMod p)

namespace GeneralizedXORGame

variable {p : ℕ} {P : Type*} {Q : P → Type*}

/-- Classical winning probability of a deterministic strategy `f` in `Φ`. -/
noncomputable def winProb [Fintype P] (Φ : GeneralizedXORGame p P Q)
    (f : ∀ i : P, Q i → ZMod p) : ℝ :=
  (Φ.dist.toOuterMeasure {q | ∑ i : P, f i (q.fst i) = q.snd}).toReal

theorem winProb_eq [Fintype P] (Φ : GeneralizedXORGame p P Q)
    (f : ∀ i : P, Q i → ZMod p) :
    Φ.winProb f = (Φ.dist.toOuterMeasure {q | ∑ i : P, f i (q.fst i) = q.snd}).toReal := by
  rw [winProb]

/-- Classical value of a generalized XOR game: the supremum over deterministic strategies. -/
noncomputable def value [Fintype P] (Φ : GeneralizedXORGame p P Q) : ℝ :=
  ⨆ f : (∀ i : P, Q i → ZMod p), Φ.winProb f

theorem value_eq [Fintype P] (Φ : GeneralizedXORGame p P Q) :
    Φ.value = ⨆ f : (∀ i : P, Q i → ZMod p), Φ.winProb f := by
  rw [value]

theorem winProb_nonneg [Fintype P] (Φ : GeneralizedXORGame p P Q)
    (f : ∀ i : P, Q i → ZMod p) : 0 ≤ Φ.winProb f :=
  ENNReal.toReal_nonneg

theorem winProb_le_one [Fintype P] (Φ : GeneralizedXORGame p P Q)
    (f : ∀ i : P, Q i → ZMod p) : Φ.winProb f ≤ 1 :=
  Cslib.Probability.PMF.toOuterMeasure_toReal_le_one _ _

private theorem winProb_eq_one_iff [Fintype P] (Φ : GeneralizedXORGame p P Q)
    (f : ∀ i : P, Q i → ZMod p) :
    Φ.winProb f = 1 ↔ ∀ q ∈ Φ.dist.support, ∑ i : P, f i (q.fst i) = q.snd := by
  rw [winProb, ENNReal.toReal_eq_one_iff, PMF.toOuterMeasure_apply_eq_one_iff]
  rfl

private theorem winProb_le_value [Fintype P] [∀ i, Finite (Q i)] [Fact p.Prime]
    (Φ : GeneralizedXORGame p P Q) (f : ∀ i : P, Q i → ZMod p) :
    Φ.winProb f ≤ Φ.value := by
  have : Finite (∀ i : P, Q i → ZMod p) := inferInstance
  exact le_ciSup (Set.finite_range _).bddAbove f

private theorem exists_winProb_eq_value [Fintype P] [∀ i, Finite (Q i)] [Fact p.Prime]
    (Φ : GeneralizedXORGame p P Q) :
    ∃ f : (∀ i : P, Q i → ZMod p), Φ.winProb f = Φ.value := by
  have : Finite (∀ i : P, Q i → ZMod p) := inferInstance
  exact exists_eq_ciSup_of_finite

theorem value_nonneg [Fintype P] [∀ i, Finite (Q i)] [Fact p.Prime]
    (Φ : GeneralizedXORGame p P Q) : 0 ≤ Φ.value := by
  obtain ⟨f, hf⟩ := Φ.exists_winProb_eq_value
  exact hf ▸ Φ.winProb_nonneg f

theorem value_le_one [Fintype P] [∀ i, Finite (Q i)] [Fact p.Prime]
    (Φ : GeneralizedXORGame p P Q) : Φ.value ≤ 1 := by
  obtain ⟨f, hf⟩ := Φ.exists_winProb_eq_value
  exact hf ▸ Φ.winProb_le_one f

theorem value_lt_one_iff [Fintype P] [∀ i, Finite (Q i)] [Fact p.Prime]
    (Φ : GeneralizedXORGame p P Q) :
    Φ.value < 1 ↔ ∀ f : (∀ i : P, Q i → ZMod p),
      ∃ q ∈ Φ.dist.support, ∑ i : P, f i (q.fst i) ≠ q.snd := by
  constructor
  · intro hlt f
    by_contra hall
    push Not at hall
    have h1 : Φ.winProb f = 1 := (Φ.winProb_eq_one_iff f).mpr hall
    linarith [Φ.winProb_le_value f]
  · intro hno
    obtain ⟨f, hf⟩ := Φ.exists_winProb_eq_value
    rw [← hf]
    refine lt_of_le_of_ne (Φ.winProb_le_one f) fun h1 => ?_
    obtain ⟨q, hq, hne⟩ := hno f
    exact hne ((Φ.winProb_eq_one_iff f).mp h1 q hq)

/-! ### `n`-fold parallel repetition and complex tensor bias -/

/-- Winning probability of a deterministic strategy `f` in the `n`-fold conjunctive parallel
repetition `Φ^{⊗n}`: all `n` coordinates must simultaneously satisfy the XOR equation. -/
noncomputable def powWinProb [Fintype P] [∀ i, Finite (Q i)] [Fact p.Prime]
    (Φ : GeneralizedXORGame p P Q) (n : ℕ)
    (f : ∀ i : P, (Fin n → Q i) → (Fin n → ZMod p)) : ℝ :=
  ((pi fun _ : Fin n => Φ.dist).toOuterMeasure
    {q | ∀ r : Fin n, ∑ i : P, f i (fun s => (q s).fst i) r = (q r).snd}).toReal

theorem powWinProb_eq [Fintype P] [∀ i, Finite (Q i)] [Fact p.Prime]
    (Φ : GeneralizedXORGame p P Q) (n : ℕ)
    (f : ∀ i : P, (Fin n → Q i) → (Fin n → ZMod p)) :
    Φ.powWinProb n f = ((pi fun _ : Fin n => Φ.dist).toOuterMeasure
      {q | ∀ r : Fin n, ∑ i : P, f i (fun s => (q s).fst i) r = (q r).snd}).toReal := by
  rw [powWinProb]

/-- Value of the `n`-fold conjunctive parallel repetition `Φ^{⊗n}`. -/
noncomputable def powValue [Fintype P] [∀ i, Finite (Q i)] [Fact p.Prime]
    (Φ : GeneralizedXORGame p P Q) (n : ℕ) : ℝ :=
  ⨆ f : (∀ i : P, (Fin n → Q i) → (Fin n → ZMod p)), Φ.powWinProb n f

theorem powValue_eq [Fintype P] [∀ i, Finite (Q i)] [Fact p.Prime]
    (Φ : GeneralizedXORGame p P Q) (n : ℕ) :
    Φ.powValue n = ⨆ f : (∀ i : P, (Fin n → Q i) → (Fin n → ZMod p)), Φ.powWinProb n f := by
  rw [powValue]

theorem powWinProb_nonneg [Fintype P] [∀ i, Finite (Q i)] [Fact p.Prime]
    (Φ : GeneralizedXORGame p P Q) (n : ℕ)
    (f : ∀ i : P, (Fin n → Q i) → (Fin n → ZMod p)) : 0 ≤ Φ.powWinProb n f :=
  ENNReal.toReal_nonneg

theorem powWinProb_le_one [Fintype P] [∀ i, Finite (Q i)] [Fact p.Prime]
    (Φ : GeneralizedXORGame p P Q) (n : ℕ)
    (f : ∀ i : P, (Fin n → Q i) → (Fin n → ZMod p)) : Φ.powWinProb n f ≤ 1 :=
  Cslib.Probability.PMF.toOuterMeasure_toReal_le_one _ _

theorem powWinProb_le_powValue [Fintype P] [∀ i, Finite (Q i)] [Fact p.Prime]
    (Φ : GeneralizedXORGame p P Q) (n : ℕ)
    (f : ∀ i : P, (Fin n → Q i) → (Fin n → ZMod p)) :
    Φ.powWinProb n f ≤ Φ.powValue n := by
  have : Finite (∀ i : P, (Fin n → Q i) → (Fin n → ZMod p)) := inferInstance
  exact le_ciSup (Set.finite_range _).bddAbove f

theorem powValue_le [Fintype P] [∀ i, Finite (Q i)] [Fact p.Prime]
    (Φ : GeneralizedXORGame p P Q) (n : ℕ) {c : ℝ}
    (h : ∀ f : (∀ i : P, (Fin n → Q i) → (Fin n → ZMod p)), Φ.powWinProb n f ≤ c) :
    Φ.powValue n ≤ c :=
  ciSup_le h

/-- The complex **tensor bias** of `Φ` across finite coordinate index set `α` with character
weights `a : α → ZMod p` and `1`-bounded complex player strategies `F`. -/
@[expose] noncomputable def tensorBias [Fintype P] [DecidableEq P] [∀ i, Fintype (Q i)]
    [Fact p.Prime] (Φ : GeneralizedXORGame p P Q) {α : Type*} [Fintype α] [DecidableEq α]
    (a : α → ZMod p) (F : ∀ i : P, (α → Q i) → ℂ) : ℂ :=
  ∑ q : α → (∀ i : P, Q i) × ZMod p,
    ((∏ r : α, (Φ.dist (q r)).toReal : ℝ) : ℂ) *
      (∏ r : α, ZMod.stdAddChar (-(a r * (q r).snd))) *
      (∏ i : P, F i (fun r => (q r).fst i))

theorem powWinProb_eq_sum_tensorBias [Fintype P] [DecidableEq P] [∀ i, Fintype (Q i)]
    [Fact p.Prime] (Φ : GeneralizedXORGame p P Q) (n : ℕ)
    (f : ∀ i : P, (Fin n → Q i) → (Fin n → ZMod p)) :
    (Φ.powWinProb n f : ℂ) =
      (((p : ℂ) ^ n)⁻¹) * ∑ a : Fin n → ZMod p,
        Φ.tensorBias a (fun i x => ∏ r : Fin n, ZMod.stdAddChar (a r * f i x r)) := by
  have hreal : Φ.powWinProb n f =
      ∑ q : Fin n → (∀ i : P, Q i) × ZMod p,
        if ∀ r : Fin n, ∑ i : P, f i (fun s => (q s).fst i) r = (q r).snd then
          ∏ r : Fin n, (Φ.dist (q r)).toReal
        else 0 := by
    rw [powWinProb, Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
    refine Finset.sum_congr rfl fun q _ => ?_
    simp only [Set.mem_ofPred_eq, pi_apply, ENNReal.toReal_prod]
  rw [hreal, Complex.ofReal_sum, Finset.mul_sum]
  simp only [tensorBias, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  have hind : (if ∀ r : Fin n, ∑ i : P, f i (fun s => (q s).fst i) r = (q r).snd then (1 : ℂ)
        else 0) =
      ∏ r : Fin n, (((p : ℂ))⁻¹ * ∑ c : ZMod p,
        ZMod.stdAddChar (c * ((∑ i : P, f i (fun s => (q s).fst i) r) - (q r).snd))) := by
    have hprod_ite : (∏ r : Fin n, if (∑ i : P, f i (fun s => (q s).fst i) r) - (q r).snd = 0
        then (1 : ℂ) else 0) =
        if ∀ r : Fin n, ∑ i : P, f i (fun s => (q s).fst i) r = (q r).snd then 1 else 0 := by
      by_cases hall : ∀ r : Fin n, ∑ i : P, f i (fun s => (q s).fst i) r = (q r).snd
      · rw [ite_eq_left hall]
        refine Finset.prod_eq_one fun r _ => ?_
        rw [ite_eq_left (sub_eq_zero.mpr (hall r))]
      · rw [ite_eq_right hall]
        push Not at hall
        obtain ⟨r, hr⟩ := hall
        refine Finset.prod_eq_zero (Finset.mem_univ r) ?_
        rw [ite_eq_right (sub_ne_zero.mpr hr)]
    rw [← hprod_ite]
    refine Finset.prod_congr rfl fun r _ => stdAddChar_indicator _
  have hweight : ((if ∀ r : Fin n, ∑ i : P, f i (fun s => (q s).fst i) r = (q r).snd then
      ∏ r : Fin n, (Φ.dist (q r)).toReal else 0 : ℝ) : ℂ) =
      ((∏ r : Fin n, (Φ.dist (q r)).toReal : ℝ) : ℂ) *
        (if ∀ r : Fin n, ∑ i : P, f i (fun s => (q s).fst i) r = (q r).snd then 1 else 0) := by
    split_ifs <;> simp
  rw [hweight, hind, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, inv_pow, Fintype.prod_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hchar : (∏ r : Fin n, ZMod.stdAddChar
      (a r * ((∑ i : P, f i (fun s => (q s).fst i) r) - (q r).snd))) =
      (∏ r : Fin n, ZMod.stdAddChar (-(a r * (q r).snd))) *
        (∏ i : P, ∏ r : Fin n, ZMod.stdAddChar (a r * f i (fun s => (q s).fst i) r)) := by
    rw [Finset.prod_comm, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun r _ => ?_
    rw [mul_sub, sub_eq_add_neg, AddChar.map_add_eq_mul, Finset.mul_sum, AddChar.map_sum_eq_prod,
      mul_comm]
  rw [hchar]
  ring

/-- Restricting `tensorBias` from `Fin n` to the nonzero support `S = {r | a r ≠ 0}` by averaging
out the zero-character coordinates `Sᶜ`. -/
theorem norm_tensorBias_le_of_support [Fintype P] [DecidableEq P] [∀ i, Fintype (Q i)]
    [Fact p.Prime] (Φ : GeneralizedXORGame p P Q) {n : ℕ} (a : Fin n → ZMod p)
    (F : ∀ i : P, (Fin n → Q i) → ℂ) (hF : ∀ i x, ‖F i x‖ ≤ 1)
    {B : ℝ}
    (hsub : ∀ (G : ∀ i : P, ({r : Fin n // a r ≠ 0} → Q i) → ℂ),
      (∀ i x, ‖G i x‖ ≤ 1) →
      ‖Φ.tensorBias (fun r : {r : Fin n // a r ≠ 0} => a r.val) G‖ ≤ B) :
    ‖Φ.tensorBias a F‖ ≤ B := by
  let S := {r : Fin n // a r ≠ 0}
  let T := {r : Fin n // ¬ a r ≠ 0}
  let e : (S ⊕ T) ≃ Fin n := Equiv.sumCompl (fun r : Fin n => a r ≠ 0)
  let R := (∀ i : P, Q i) × ZMod p
  let combine : (S → R) × (T → R) ≃ (Fin n → R) :=
    { toFun := fun pair r => if h : a r ≠ 0 then pair.1 ⟨r, h⟩ else pair.2 ⟨r, h⟩
      invFun := fun q => (fun r => q r.val, fun r => q r.val)
      left_inv := fun ⟨qS, qT⟩ => by
        refine Prod.ext (funext fun r => ?_) (funext fun r => ?_)
        · dsimp only
          rw [dite_eq_left r.property]
        · dsimp only
          rw [dite_eq_right r.property]
      right_inv := fun q => by
        funext r
        dsimp only
        split_ifs <;> rfl }
  have hcombine_apply (qS : S → R) (qT : T → R) (r : Fin n) :
      combine (qS, qT) r = if h : a r ≠ 0 then qS ⟨r, h⟩ else qT ⟨r, h⟩ := rfl
  have hsum_eq : Φ.tensorBias a F =
      ∑ qT : T → R,
        ((∏ r : T, (Φ.dist (qT r)).toReal : ℝ) : ℂ) *
          Φ.tensorBias (fun r : S => a r.val)
            (fun i xS => F i fun r =>
              if h : a r ≠ 0 then xS ⟨r, h⟩ else (qT ⟨r, h⟩).fst i) := by
    unfold tensorBias
    rw [← Fintype.sum_equiv combine
      (fun pair => ((∏ r : Fin n, (Φ.dist (combine pair r)).toReal : ℝ) : ℂ) *
        (∏ r : Fin n, ZMod.stdAddChar (-(a r * (combine pair r).snd))) *
        (∏ i : P, F i fun r => (combine pair r).fst i))
      (fun q => ((∏ r : Fin n, (Φ.dist (q r)).toReal : ℝ) : ℂ) *
        (∏ r : Fin n, ZMod.stdAddChar (-(a r * (q r).snd))) *
        (∏ i : P, F i fun r => (q r).fst i))
      (fun _ => rfl), Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun qT _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun qS _ => ?_
    have hprod_dist : (∏ r : Fin n, (Φ.dist (combine (qS, qT) r)).toReal) =
        (∏ r : T, (Φ.dist (qT r)).toReal) * (∏ r : S, (Φ.dist (qS r)).toReal) := by
      rw [← Fintype.prod_equiv e (fun x => (Φ.dist (combine (qS, qT) (e x))).toReal)
        (fun r => (Φ.dist (combine (qS, qT) r)).toReal) (fun _ => rfl),
        Fintype.prod_sum_type, mul_comm]
      congr 1
      · refine Finset.prod_congr rfl fun r _ => ?_
        change (Φ.dist (combine (qS, qT) r.val)).toReal = (Φ.dist (qT r)).toReal
        rw [hcombine_apply, dite_eq_right r.property]
      · refine Finset.prod_congr rfl fun r _ => ?_
        change (Φ.dist (combine (qS, qT) r.val)).toReal = (Φ.dist (qS r)).toReal
        rw [hcombine_apply, dite_eq_left r.property]
    have hprod_char : (∏ r : Fin n, ZMod.stdAddChar (-(a r * (combine (qS, qT) r).snd))) =
        ∏ r : S, ZMod.stdAddChar (-(a r.val * (qS r).snd)) := by
      rw [← Fintype.prod_equiv e
        (fun x => ZMod.stdAddChar (-(a (e x) * (combine (qS, qT) (e x)).snd)))
        (fun r => ZMod.stdAddChar (-(a r * (combine (qS, qT) r).snd))) (fun _ => rfl),
        Fintype.prod_sum_type]
      have hT1 : (∏ r : T,
          ZMod.stdAddChar (-(a (e (Sum.inr r)) * (combine (qS, qT) (e (Sum.inr r))).snd))) = 1 := by
        refine Finset.prod_eq_one fun r _ => ?_
        have hr0 : a (e (Sum.inr r)) = 0 := not_ne_iff.mp r.property
        rw [hr0, zero_mul, neg_zero, AddChar.map_zero_eq_one]
      rw [hT1, mul_one]
      refine Finset.prod_congr rfl fun r _ => ?_
      change ZMod.stdAddChar (-(a r.val * (combine (qS, qT) r.val).snd)) =
        ZMod.stdAddChar (-(a r.val * (qS r).snd))
      rw [hcombine_apply, dite_eq_left r.property]
    have hprod_F : (∏ i : P, F i fun r => (combine (qS, qT) r).fst i) =
        ∏ i : P, F i fun r =>
          if h : a r ≠ 0 then (qS ⟨r, h⟩).fst i else (qT ⟨r, h⟩).fst i := by
      refine Finset.prod_congr rfl fun i _ => congrArg (F i) (funext fun r => ?_)
      rw [hcombine_apply]
      split_ifs <;> rfl
    rw [hprod_dist, hprod_char, hprod_F, Complex.ofReal_mul]
    ring
  rw [hsum_eq]
  have hsum_w : (∑ qT : T → R, ∏ r : T, (Φ.dist (qT r)).toReal) = 1 := by
    rw [← Fintype.prod_sum (fun (_ : T) (x : R) => (Φ.dist x).toReal)]
    refine Finset.prod_eq_one fun _ _ => ?_
    exact Cslib.Probability.PMF.sum_toReal Φ.dist
  calc ‖∑ qT : T → R, ((∏ r : T, (Φ.dist (qT r)).toReal : ℝ) : ℂ) *
          Φ.tensorBias (fun r : S => a r.val)
            (fun i xS => F i fun r =>
              if h : a r ≠ 0 then xS ⟨r, h⟩ else (qT ⟨r, h⟩).fst i)‖
      ≤ ∑ qT : T → R, ‖((∏ r : T, (Φ.dist (qT r)).toReal : ℝ) : ℂ) *
          Φ.tensorBias (fun r : S => a r.val)
            (fun i xS => F i fun r =>
              if h : a r ≠ 0 then xS ⟨r, h⟩ else (qT ⟨r, h⟩).fst i)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ qT : T → R, (∏ r : T, (Φ.dist (qT r)).toReal) * B := by
        refine Finset.sum_le_sum fun qT _ => ?_
        have hw_nn : 0 ≤ ∏ r : T, (Φ.dist (qT r)).toReal :=
          Finset.prod_nonneg fun _ _ => ENNReal.toReal_nonneg
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hw_nn]
        exact mul_le_mul_of_nonneg_left (hsub _ fun i xS => hF i _) hw_nn
    _ = (∑ qT : T → R, ∏ r : T, (Φ.dist (qT r)).toReal) * B := (Finset.sum_mul _ _ _).symm
    _ = B := by rw [hsum_w, one_mul]

end GeneralizedXORGame

/-! ### Canonical `k`-player XOR games over `𝔽_p` -/

/-- A **`k`-player XOR game over `𝔽_p`** (`ZMod p`, `[Fact p.Prime]`)
([Braverman and Minzer, §1][BravermanMinzer2026]): a verifier draws challenges
`(x₁, …, x_k) ~ questions`, sends `x_i` to player `i`, receives answers `f_i(x_i) ∈ 𝔽_p`, and
accepts iff `∑_i f_i(x_i) = target x`. -/
structure KPlayerXORGame (p k : ℕ) (Q : Fin k → Type*) where
  /-- Distribution of the `k`-tuple of questions. -/
  questions : PMF (∀ i : Fin k, Q i)
  /-- Target sum in `ZMod p` for each question tuple. -/
  target : (∀ i : Fin k, Q i) → ZMod p

namespace KPlayerXORGame

variable {p k : ℕ} {Q : Fin k → Type*}

/-- Classical winning probability of a deterministic strategy `f` in `Ψ`. -/
noncomputable def winProb (Ψ : KPlayerXORGame p k Q) (f : ∀ i : Fin k, Q i → ZMod p) : ℝ :=
  (Ψ.questions.toOuterMeasure {x | ∑ i : Fin k, f i (x i) = Ψ.target x}).toReal

theorem winProb_eq (Ψ : KPlayerXORGame p k Q) (f : ∀ i : Fin k, Q i → ZMod p) :
    Ψ.winProb f =
      (Ψ.questions.toOuterMeasure {x | ∑ i : Fin k, f i (x i) = Ψ.target x}).toReal := by
  rw [winProb]

/-- Classical value `val(Ψ)` of a `k`-player XOR game. -/
noncomputable def value (Ψ : KPlayerXORGame p k Q) : ℝ :=
  ⨆ f : (∀ i : Fin k, Q i → ZMod p), Ψ.winProb f

theorem value_eq (Ψ : KPlayerXORGame p k Q) :
    Ψ.value = ⨆ f : (∀ i : Fin k, Q i → ZMod p), Ψ.winProb f := by
  rw [value]

/-- Winning probability of a deterministic strategy `f` in the `n`-fold conjunctive parallel
repetition `Ψ^{⊗n}`: all `n` independent coordinates must be won simultaneously. -/
noncomputable def powWinProb [∀ i, Finite (Q i)] (Ψ : KPlayerXORGame p k Q) (n : ℕ)
    (f : ∀ i : Fin k, (Fin n → Q i) → (Fin n → ZMod p)) : ℝ :=
  ((pi fun _ : Fin n => Ψ.questions).toOuterMeasure
    {x | ∀ r : Fin n, ∑ i : Fin k, f i (fun s => x s i) r = Ψ.target (x r)}).toReal

theorem powWinProb_eq [∀ i, Finite (Q i)] (Ψ : KPlayerXORGame p k Q) (n : ℕ)
    (f : ∀ i : Fin k, (Fin n → Q i) → (Fin n → ZMod p)) :
    Ψ.powWinProb n f = ((pi fun _ : Fin n => Ψ.questions).toOuterMeasure
      {x | ∀ r : Fin n, ∑ i : Fin k, f i (fun s => x s i) r = Ψ.target (x r)}).toReal := by
  rw [powWinProb]

/-- Classical value `val(Ψ^{⊗n})` of the `n`-fold parallel repetition of `Ψ`. -/
noncomputable def powValue [∀ i, Finite (Q i)] (Ψ : KPlayerXORGame p k Q) (n : ℕ) : ℝ :=
  ⨆ f : (∀ i : Fin k, (Fin n → Q i) → (Fin n → ZMod p)), Ψ.powWinProb n f

theorem powValue_eq [∀ i, Finite (Q i)] (Ψ : KPlayerXORGame p k Q) (n : ℕ) :
    Ψ.powValue n = ⨆ f : (∀ i : Fin k, (Fin n → Q i) → (Fin n → ZMod p)), Ψ.powWinProb n f := by
  rw [powValue]

theorem winProb_nonneg (Ψ : KPlayerXORGame p k Q) (f : ∀ i : Fin k, Q i → ZMod p) :
    0 ≤ Ψ.winProb f :=
  ENNReal.toReal_nonneg

theorem winProb_le_one (Ψ : KPlayerXORGame p k Q) (f : ∀ i : Fin k, Q i → ZMod p) :
    Ψ.winProb f ≤ 1 :=
  Cslib.Probability.PMF.toOuterMeasure_toReal_le_one _ _

private theorem winProb_le_value [∀ i, Finite (Q i)] [Fact p.Prime] (Ψ : KPlayerXORGame p k Q)
    (f : ∀ i : Fin k, Q i → ZMod p) : Ψ.winProb f ≤ Ψ.value := by
  have : Finite (∀ i : Fin k, Q i → ZMod p) := inferInstance
  exact le_ciSup (Set.finite_range _).bddAbove f

theorem powWinProb_le_powValue [∀ i, Finite (Q i)] [Fact p.Prime] (Ψ : KPlayerXORGame p k Q)
    (n : ℕ) (f : ∀ i : Fin k, (Fin n → Q i) → (Fin n → ZMod p)) :
    Ψ.powWinProb n f ≤ Ψ.powValue n := by
  have : Finite (∀ i : Fin k, (Fin n → Q i) → (Fin n → ZMod p)) := inferInstance
  exact le_ciSup (Set.finite_range _).bddAbove f

/-- View a canonical `k`-player XOR game as a `GeneralizedXORGame` by pairing each sampled
question tuple `x` with `Ψ.target x`. -/
noncomputable def toGeneralized (Ψ : KPlayerXORGame p k Q) : GeneralizedXORGame p (Fin k) Q where
  dist := Ψ.questions.map fun x => (x, Ψ.target x)

theorem toGeneralized_dist (Ψ : KPlayerXORGame p k Q) :
    Ψ.toGeneralized.dist = Ψ.questions.map fun x => (x, Ψ.target x) := by
  rw [toGeneralized]

private theorem winProb_toGeneralized (Ψ : KPlayerXORGame p k Q) (f : ∀ i : Fin k, Q i → ZMod p) :
    Ψ.toGeneralized.winProb f = Ψ.winProb f := by
  rw [GeneralizedXORGame.winProb, toGeneralized_dist, PMF.toOuterMeasure_map_apply, winProb]
  rfl

theorem value_toGeneralized (Ψ : KPlayerXORGame p k Q) :
    Ψ.toGeneralized.value = Ψ.value := by
  simp only [GeneralizedXORGame.value, value, winProb_toGeneralized]

private theorem powWinProb_toGeneralized [∀ i, Finite (Q i)] [Fact p.Prime]
    (Ψ : KPlayerXORGame p k Q) (n : ℕ)
    (f : ∀ i : Fin k, (Fin n → Q i) → (Fin n → ZMod p)) :
    Ψ.toGeneralized.powWinProb n f = Ψ.powWinProb n f := by
  rw [GeneralizedXORGame.powWinProb, toGeneralized_dist, Cslib.Probability.PMF.pi_map,
    PMF.toOuterMeasure_map_apply, powWinProb]
  rfl

theorem powValue_toGeneralized [∀ i, Finite (Q i)] [Fact p.Prime]
    (Ψ : KPlayerXORGame p k Q) (n : ℕ) :
    Ψ.toGeneralized.powValue n = Ψ.powValue n := by
  simp only [GeneralizedXORGame.powValue, powValue, powWinProb_toGeneralized]

theorem value_lt_one_iff [∀ i, Finite (Q i)] [Fact p.Prime] (Ψ : KPlayerXORGame p k Q) :
    Ψ.value < 1 ↔ ∀ f : (∀ i : Fin k, Q i → ZMod p),
      ∃ x ∈ Ψ.questions.support, ∑ i : Fin k, f i (x i) ≠ Ψ.target x := by
  rw [← Ψ.value_toGeneralized, Ψ.toGeneralized.value_lt_one_iff]
  refine forall_congr' fun f => ?_
  simp only [toGeneralized_dist, PMF.support_map, Set.mem_image, exists_exists_and_eq_and]

/-! ### Compatibility bridge with `TwoProverGame.xorGame` (`k = 2, p = 2`) -/

section TwoProverBridge

universe u

/-- Question alphabet family for a two-player game indexed by `Fin 2`. -/
abbrev twoPlayerAlph (X Y : Type u) : Fin 2 → Type u
  | ⟨0, _⟩ => X
  | ⟨1, _⟩ => Y

instance twoPlayerAlphFintype {X Y : Type u} [Fintype X] [Fintype Y] :
    ∀ i : Fin 2, Fintype (twoPlayerAlph X Y i)
  | ⟨0, _⟩ => inferInstanceAs (Fintype X)
  | ⟨1, _⟩ => inferInstanceAs (Fintype Y)

instance twoPlayerAlph_finite {X Y : Type u} [Finite X] [Finite Y] :
    ∀ i : Fin 2, Finite (twoPlayerAlph X Y i)
  | ⟨0, _⟩ => inferInstanceAs (Finite X)
  | ⟨1, _⟩ => inferInstanceAs (Finite Y)

/-- Convert a `Bool` bit into `ZMod 2`, mapping XOR `^^` to addition `+`. -/
private def boolToZMod2 (b : Bool) : ZMod 2 :=
  if b then 1 else 0

/-- Convert `ZMod 2` back into `Bool`. -/
private def zmod2ToBool (x : ZMod 2) : Bool :=
  decide (x = 1)

private theorem boolToZMod2_xor (a b : Bool) :
    boolToZMod2 (a ^^ b) = boolToZMod2 a + boolToZMod2 b := by
  cases a <;> cases b <;> decide

private theorem zmod2ToBool_boolToZMod2 (b : Bool) : zmod2ToBool (boolToZMod2 b) = b := by
  cases b <;> decide

private theorem boolToZMod2_zmod2ToBool (x : ZMod 2) : boolToZMod2 (zmod2ToBool x) = x := by
  fin_cases x <;> rfl

private theorem boolToZMod2_injective : Function.Injective boolToZMod2 :=
  Function.LeftInverse.injective zmod2ToBool_boolToZMod2

/-- Pack a question pair `(x, y) : X × Y` as a dependent tuple `∀ i : Fin 2, twoPlayerAlph X Y i`.
-/
private def packTwo {X Y : Type u} (xy : X × Y) : ∀ i : Fin 2, twoPlayerAlph X Y i
  | ⟨0, _⟩ => xy.1
  | ⟨1, _⟩ => xy.2

/-- Canonical `KPlayerXORGame 2 2` corresponding to `TwoProverGame.xorGame μ t`. -/
noncomputable def ofTwoProverXORGame {X Y : Type u} (μ : PMF (X × Y)) (t : X → Y → Bool) :
    KPlayerXORGame 2 2 (twoPlayerAlph X Y) where
  questions := μ.map packTwo
  target q := boolToZMod2 (t (q 0) (q 1))

theorem value_ofTwoProverXORGame {X Y : Type u} [Finite X] [Finite Y]
    (μ : PMF (X × Y)) (t : X → Y → Bool) :
    (ofTwoProverXORGame μ t).value = (TwoProverGame.xorGame μ t).value := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  apply le_antisymm
  · refine ciSup_le fun f => ?_
    let ha : X → Bool := fun x => zmod2ToBool (f 0 x)
    let hb : Y → Bool := fun y => zmod2ToBool (f 1 y)
    have hwin : (ofTwoProverXORGame μ t).winProb f = (TwoProverGame.xorGame μ t).winProb ha hb := by
      rw [winProb, ofTwoProverXORGame, PMF.toOuterMeasure_map_apply, TwoProverGame.winProb]
      congr 2
      ext ⟨x, y⟩
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Fin.sum_univ_two, packTwo,
        TwoProverGame.xorGame, ha, hb]
      constructor
      · intro h
        apply boolToZMod2_injective
        rw [boolToZMod2_xor, boolToZMod2_zmod2ToBool, boolToZMod2_zmod2ToBool]
        exact h
      · intro h
        have h' := congrArg boolToZMod2 h
        rwa [boolToZMod2_xor, boolToZMod2_zmod2ToBool, boolToZMod2_zmod2ToBool] at h'
    rw [hwin]
    exact (TwoProverGame.xorGame μ t).winProb_le_value ha hb
  · refine ciSup_le fun ha => ciSup_le fun hb => ?_
    let f : ∀ i : Fin 2, twoPlayerAlph X Y i → ZMod 2
      | ⟨0, _⟩ => fun x => boolToZMod2 (ha x)
      | ⟨1, _⟩ => fun y => boolToZMod2 (hb y)
    have hwin : (TwoProverGame.xorGame μ t).winProb ha hb = (ofTwoProverXORGame μ t).winProb f := by
      rw [winProb, ofTwoProverXORGame, PMF.toOuterMeasure_map_apply, TwoProverGame.winProb]
      congr 2
      ext ⟨x, y⟩
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Fin.sum_univ_two, packTwo,
        TwoProverGame.xorGame, f]
      rw [← boolToZMod2_xor]
      exact boolToZMod2_injective.eq_iff.symm
    rw [hwin]
    exact (ofTwoProverXORGame μ t).winProb_le_value f

theorem powValue_ofTwoProverXORGame {X Y : Type u} [Finite X] [Finite Y]
    (μ : PMF (X × Y)) (t : X → Y → Bool) (n : ℕ) :
    (ofTwoProverXORGame μ t).powValue n = ((TwoProverGame.xorGame μ t).pow n).value := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  apply le_antisymm
  · refine ciSup_le fun f => ?_
    let ha : (Fin n → X) → (Fin n → Bool) := fun x r => zmod2ToBool (f 0 x r)
    let hb : (Fin n → Y) → (Fin n → Bool) := fun y r => zmod2ToBool (f 1 y r)
    have hwin : (ofTwoProverXORGame μ t).powWinProb n f =
        ((TwoProverGame.xorGame μ t).pow n).winProb ha hb := by
      rw [powWinProb, ofTwoProverXORGame, Cslib.Probability.PMF.pi_map,
        PMF.toOuterMeasure_map_apply, TwoProverGame.winProb, TwoProverGame.pow,
        PMF.toOuterMeasure_map_apply]
      congr 2
      ext q
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Fin.sum_univ_two, packTwo,
        TwoProverGame.xorGame, ha, hb]
      refine forall_congr' fun r => ?_
      constructor
      · intro h
        apply boolToZMod2_injective
        rw [boolToZMod2_xor, boolToZMod2_zmod2ToBool, boolToZMod2_zmod2ToBool]
        exact h
      · intro h
        have h' := congrArg boolToZMod2 h
        rwa [boolToZMod2_xor, boolToZMod2_zmod2ToBool, boolToZMod2_zmod2ToBool] at h'
    rw [hwin]
    exact ((TwoProverGame.xorGame μ t).pow n).winProb_le_value ha hb
  · refine ciSup_le fun ha => ciSup_le fun hb => ?_
    let f : ∀ i : Fin 2, (Fin n → twoPlayerAlph X Y i) → (Fin n → ZMod 2)
      | ⟨0, _⟩ => fun x r => boolToZMod2 (ha x r)
      | ⟨1, _⟩ => fun y r => boolToZMod2 (hb y r)
    have hwin : ((TwoProverGame.xorGame μ t).pow n).winProb ha hb =
        (ofTwoProverXORGame μ t).powWinProb n f := by
      rw [powWinProb, ofTwoProverXORGame, Cslib.Probability.PMF.pi_map,
        PMF.toOuterMeasure_map_apply, TwoProverGame.winProb, TwoProverGame.pow,
        PMF.toOuterMeasure_map_apply]
      congr 2
      ext q
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Fin.sum_univ_two, packTwo,
        TwoProverGame.xorGame, f]
      refine forall_congr' fun r => ?_
      rw [← boolToZMod2_xor]
      exact boolToZMod2_injective.eq_iff.symm
    rw [hwin]
    exact (ofTwoProverXORGame μ t).powWinProb_le_powValue n f

end TwoProverBridge

end KPlayerXORGame

end Cslib.PCP
