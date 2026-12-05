/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

public import CslibFrontier.Crypto.Computational.OneWay.Concrete
public import CslibFrontier.Crypto.Computational.Pseudoentropy.Concrete
import CslibFrontier.Crypto.Game.Forgery
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.Entropy
import CslibFrontier.Probability.PMF.Bind

/-!
# Checked Concrete Security Bounds and Refutations for OneWay and Pseudoentropy

Finite non-vacuous instantiations, boundary checks, and lower-bound refutations for
`CslibFrontier/Crypto/Computational/OneWay/Concrete.lean` and
`CslibFrontier/Crypto/Computational/Pseudoentropy/Concrete.lean`:

* Repeated inversion: `repeatedInversion_zero_succWithin` (`t = 0`),
  `repeatedInversion_const_zeroQuery_break` (`0`-query attack for constant `f`),
  `repeatedInversion_const_rightInverse_break` (`0`-query right-inverse attack), and
  `repeatedInversion_oblivious_step` (oblivious-adversary concrete instance of
  `succWithin_repeatedInversionGameOn_of_reduction_le`).
* Iterated, `easyHalf`, collision, and right-inverse barriers: `iterateByLength_zero_break`,
  `easyHalf_id_break_half`, `firstBit_collision_break`, and `const_rightInverse_break`.
* Leftover hash extraction: `extractLabels_zeroBits_indistinguishableWithin` (`0`-bit exact),
  `extractLabels_uniformBool_24_to_1_indistinguishableWithin` (`k = 24, b = 1, m = 1, δ = 1, s = 6`
  with error `≤ 2⁻¹`), and `extractLabels_constLabel_twoBit_refutation` (`1 - 4⁻¹ = 3 / 4 > 2⁻¹`
  deterministic-label attack).
* Holenstein Lemma 4 finite break: `holensteinLemma4_finite_id_break` on `BitString 1` with `7`
  hash lengths.
-/

public section

namespace CslibFrontierTests.Crypto.ConcreteOneWayPseudoentropy

open Cslib Cslib.Crypto Cslib.Crypto.Pseudoentropy Cslib.Probability Cslib.BitString
open Turing.MultiTapeTM
open scoped NNReal ENNReal

private def zeroQuerySlotInverter (guess : ℕ → List Bool → List Bool) : RevealInverter :=
  fun n ysWord => pure ([], guess n ysWord)

private theorem withinQueries_zeroQuerySlotInverter (guess : ℕ → List Bool → List Bool) (n : ℕ) :
    Game.WithinQueries n 0 (zeroQuerySlotInverter guess) :=
  OracleComp.IsCostBounded.pure _ 0

/-- Constant zero-instance repeated inversion (`t = 0`) achieves exact `0` `Game.SuccWithin`
error for every `f`, `valid`, and resource class. -/
theorem repeatedInversion_zero_succWithin (f : List Bool → List Bool)
    (valid : ℕ → List Bool → Bool) :
    Game.SuccWithin
      (fun adv n => ProbComp.eval (repeatedInversionGameOn f valid (fun _ => 0) adv n))
      (fun _ (_ : Unit) _ => True) (fun _ _ => 0) := by
  intro n _ adv _
  have heval : ProbComp.eval (repeatedInversionGameOn f valid (fun _ => 0) adv n) =
      PMF.pure false := by
    simp only [repeatedInversionGameOn, eval_forgeExperiment_eq, ProbComp.eval_bind,
      OracleComp.replicate_zero, ProbComp.eval_pure, PMF.pure_bind, List.map_nil, List.getElem?_nil]
    have hnone : ∀ p : ((Unit × List Bool) × List Bool) × List ((Unit × List Bool) × List Bool),
        ((valid n p.1.2 && (none == some (f p.1.2))) &&
          decide (requestSlot p.1.1 ∉ p.2.map fun r => requestSlot r.1)) = false := by
      intro p
      have hne : (none == some (f p.1.2)) = false := rfl
      rw [hne, Bool.and_false, Bool.false_and]
    simp only [hnone]
    exact PMF.map_const _ false
  dsimp only
  rw [heval, Game.succProbability, PMF.pure_apply]
  simp only [Bool.true_eq_false, ↓reduceIte, ENNReal.toNNReal_zero, le_rfl]

/-- Zero-query (`Game.WithinQueries n 0`) probability-`1` break against `repeatedInversionGameOn`
for constant `f := fun _ => []` and `t := fun _ => 2`. -/
theorem repeatedInversion_const_zeroQuery_break :
    ¬ Game.SuccWithin
        (fun adv m => ProbComp.eval
          (repeatedInversionGameOn (fun _ => []) (fun n w => decide (w.length = n))
            (fun _ => 2) adv m))
        Game.WithinQueries (fun _ _ => (2 : ℝ≥0)⁻¹) := by
  let guess : ℕ → List Bool → List Bool := fun n _ => List.replicate n false
  have heval : ProbComp.eval (repeatedInversionGameOn (fun _ => [])
      (fun n w => decide (w.length = n)) (fun _ => 2) (zeroQuerySlotInverter guess) 0) =
      PMF.pure true := by
    simp only [repeatedInversionGameOn, eval_forgeExperiment_eq, pmf_norm,
      RevealInverter.toTyped, zeroQuerySlotInverter, map_pure]
    refine (Cslib.Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true)
      fun xs hxs => ?_).trans (PMF.bind_const _ _)
    have hxmem := (ProbComp.mem_support_replicate_iff _ _ _).mp hxs
    have hrun : (pure (((), []), guess 0 (encList encBits (List.map (fun _ => []) xs))) :
        ProbOracleComp (fun _ : Unit × List Bool => List Bool)
          ((Unit × List Bool) × List Bool)).runLogWith
          (Signer.ofSign (fun xs q => pure (xs.getD (requestSlot q) default)) xs) =
        pure ((((), []), guess 0 (encList encBits (List.map (fun _ => []) xs))), []) := rfl
    rw [hrun, ProbComp.eval_pure, PMF.pure_map]
    cases xs with
    | nil => simp only [List.length_nil] at hxmem; omega
    | cons x₀ xs' =>
      simp only [guess, List.replicate_zero, List.length_nil, decide_true, List.map_cons,
        List.getElem?_cons_zero, requestSlot, List.map_nil, List.not_mem_nil, not_false_eq_true,
        Bool.and_true, beq_self_eq_true]
  intro hsucc
  have hle := hsucc 0 0 (zeroQuerySlotInverter guess)
    (withinQueries_zeroQuerySlotInverter guess 0)
  dsimp only at hle
  simp only [heval, Game.succProbability, PMF.pure_apply, ↓reduceIte, ENNReal.toNNReal_one] at hle
  exact not_lt_of_ge hle (by rw [← NNReal.coe_lt_coe]; norm_num)

/-- Zero-query right-inverse break against `repeatedInversionGameOn` using decoded slot `0`
for constant `f := fun _ => []`. -/
theorem repeatedInversion_const_rightInverse_break :
    ¬ Game.SuccWithin
        (fun adv m => ProbComp.eval
          (repeatedInversionGameOn (fun _ => []) (fun n w => decide (w.length = n))
            (fun _ => 2) adv m))
        Game.WithinQueries (fun _ _ => (3 : ℝ≥0)⁻¹) := by
  let inv : ℕ → List Bool → List Bool := fun m raw =>
    List.replicate m false ++ (Function.invFun (encList encBits) raw).headD []
  have hq : Game.WithinQueries 0 0 (zeroQuerySlotInverter inv) :=
    withinQueries_zeroQuerySlotInverter inv 0
  have heval : ProbComp.eval (repeatedInversionGameOn (fun _ => [])
      (fun n w => decide (w.length = n)) (fun _ => 2) (zeroQuerySlotInverter inv) 0) =
      PMF.pure true := by
    simp only [repeatedInversionGameOn, eval_forgeExperiment_eq, pmf_norm,
      RevealInverter.toTyped, zeroQuerySlotInverter, map_pure]
    refine (Cslib.Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true)
      fun xs hxs => ?_).trans (PMF.bind_const _ _)
    have hxmem := (ProbComp.mem_support_replicate_iff _ _ _).mp hxs
    have hrun : (pure (((), []), inv 0 (encList encBits (List.map (fun _ => []) xs))) :
        ProbOracleComp (fun _ : Unit × List Bool => List Bool)
          ((Unit × List Bool) × List Bool)).runLogWith
          (Signer.ofSign (fun xs q => pure (xs.getD (requestSlot q) default)) xs) =
        pure ((((), []), inv 0 (encList encBits (List.map (fun _ => []) xs))), []) := rfl
    rw [hrun, ProbComp.eval_pure, PMF.pure_map]
    cases xs with
    | nil => simp only [List.length_nil] at hxmem; omega
    | cons x₀ xs' =>
      have hinvL : Function.invFun (encList encBits)
          (encList encBits ([] :: List.map (fun _ => []) xs')) =
          [] :: List.map (fun _ => []) xs' :=
        Function.leftInverse_invFun (encList encBits).injective _
      simp only [inv, hinvL, List.replicate_zero, List.nil_append, List.headD_cons,
        List.length_nil, decide_true, List.map_cons, List.getElem?_cons_zero, requestSlot,
        List.map_nil, List.not_mem_nil, not_false_eq_true, Bool.and_true, beq_self_eq_true]
  intro hsucc
  have hle := hsucc 0 0 (zeroQuerySlotInverter inv) hq
  dsimp only at hle
  simp only [heval, Game.succProbability, PMF.pure_apply, ↓reduceIte, ENNReal.toNNReal_one] at hle
  exact not_lt_of_ge hle (by rw [← NNReal.coe_lt_coe]; norm_num)

/-- Unconditional concrete instance of `succWithin_repeatedInversionGameOn_of_reduction_le`: for
challenge-oblivious `RevealInverter`s (`∀ raw₁ raw₂, adv n raw₁ = adv n raw₂`) against `id`,
`repeatedInversionGameOn id valid (fun _ => 1)` succeeds with probability at most
`dyadicSize 1 * (2⁻¹) ^ n`. -/
theorem repeatedInversion_oblivious_step :
    Game.SuccWithin
      (fun adv n => ProbComp.eval
        (repeatedInversionGameOn id (fun n w => decide (w.length = n)) (fun _ => 1) adv n))
      (fun n (_ : Unit) adv => ∀ raw₁ raw₂, adv n raw₁ = adv n raw₂)
      (fun n _ => dyadicSize 1 * (2 : ℝ≥0)⁻¹ ^ n) := by
  let SourceWithin : ℕ → Unit → Inverter → Prop := fun n _ inv => ∀ y₁ y₂, inv n y₁ = inv n y₂
  have hsource : Game.SuccWithin
      (fun adv n => ProbComp.eval (inversionGameOn id (fun n w => decide (w.length = n)) adv n))
      SourceWithin (fun n _ => (2 : ℝ≥0)⁻¹ ^ n) := by
    intro n _ inv hinv
    have heval : ProbComp.eval (inversionGameOn id (fun n w => decide (w.length = n)) inv n) =
        (ProbComp.eval (inv n [])).bind fun z =>
          (BitString.uniformList n).map fun x => decide (z.length = n) && (z == x) := by
      simp only [inversionGameOn, id_eq, pmf_norm, BitString.eval_sampleList]
      have hcong : (BitString.uniformList n).bind (fun x => (ProbComp.eval (inv n x)).bind
          fun z => PMF.pure (decide (z.length = n) && (z == x))) =
          (BitString.uniformList n).bind (fun x => (ProbComp.eval (inv n [])).bind
            fun z => PMF.pure (decide (z.length = n) && (z == x))) := by
        congr 1; funext x; rw [congrArg ProbComp.eval (hinv x [])]
      rw [hcong, PMF.bind_comm]
      rfl
    dsimp only
    rw [heval, ← NNReal.coe_le_coe, Game.coe_succProbability]
    simp only [PMF.bind_apply, PMF.map, Function.comp_def]
    have hterm : ∀ z : List Bool, (∑' a, (BitString.uniformList n) a *
        (PMF.pure (decide (z.length = n) && (z == a))) true) ≤ (2 : ℝ≥0∞)⁻¹ ^ n := by
      intro z
      rw [tsum_eq_single z]
      · calc (BitString.uniformList n) z *
              (PMF.pure (decide (z.length = n) && (z == z))) true
            ≤ (BitString.uniformList n) z * 1 :=
              mul_le_mul_of_nonneg_left (PMF.coe_le_one _ _) zero_le
          _ = (BitString.uniformList n) z := mul_one _
          _ ≤ (1 : ENNReal) / 2 ^ n := BitString.uniformList_apply_le n z
          _ = (2 : ℝ≥0∞)⁻¹ ^ n := by rw [one_div, ENNReal.inv_pow]
      · intro a ha
        have hfalse : (decide (z.length = n) && (z == a)) = false := by
          simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]
          exact Or.inr (Ne.symm ha)
        simp only [PMF.pure_apply, hfalse, Bool.true_eq_false, ↓reduceIte, mul_zero]
    have hsum : (∑' z, (ProbComp.eval (inv n []) z) * ∑' a, (BitString.uniformList n) a *
        (PMF.pure (decide (z.length = n) && (z == a))) true) ≤ (2 : ℝ≥0∞)⁻¹ ^ n := by
      calc (∑' z, (ProbComp.eval (inv n []) z) * ∑' a, (BitString.uniformList n) a *
            (PMF.pure (decide (z.length = n) && (z == a))) true)
          ≤ ∑' z, (ProbComp.eval (inv n []) z) * (2 : ℝ≥0∞)⁻¹ ^ n :=
            tsum_le_tsum fun z => mul_le_mul_of_nonneg_left (hterm z) zero_le
        _ = (2 : ℝ≥0∞)⁻¹ ^ n := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    have hr : ((2 : ℝ≥0∞)⁻¹ ^ n).toReal = (((2 : ℝ≥0)⁻¹ ^ n : ℝ≥0) : ℝ) := by simp
    exact (ENNReal.toReal_mono (by simp) hsum).trans_eq hr
  have hwithin : ∀ (n : ℕ) (_r : Unit) adv, (∀ raw₁ raw₂, adv n raw₁ = adv n raw₂) →
      SourceWithin n () (repeatedInverter id (fun _ => 1) adv) := by
    intro n _ adv hadv y₁ y₂
    simp only [repeatedInverter, slotInverter, RevealInverter.toTyped, Nat.mod_one, Nat.lt_irrefl,
      ↓reduceIte]
    congr 1; funext g
    split_ifs with hg
    · congr 1; funext front; congr 1; funext back
      rw [hadv (encList encBits (List.map (id : List Bool → List Bool)^[1] front ++
          (id : List Bool → List Bool)^[1 - 1 - 0] y₁ ::
            List.map (id : List Bool → List Bool)^[1] back))
        (encList encBits (List.map (id : List Bool → List Bool)^[1] front ++
          (id : List Bool → List Bool)^[1 - 1 - 0] y₂ ::
            List.map (id : List Bool → List Bool)^[1] back))]
    · rfl
  exact succWithin_repeatedInversionGameOn_of_reduction_le id
    (fun n w => decide (w.length = n)) (fun _ => 1) SourceWithin
    (fun n (_ : Unit) adv => ∀ raw₁ raw₂, adv n raw₁ = adv n raw₂) (fun _ _ => ())
    (fun n _ => (2 : ℝ≥0)⁻¹ ^ n) (fun _ _ hx => decide_eq_true hx) hsource hwithin

/-- Zero-iterate refutation: `iterateByLength f (fun _ => 0)` fails `Game.SuccWithin` at `2⁻¹`. -/
theorem iterateByLength_zero_break (f : List Bool → List Bool) :
    ¬ Game.SuccWithin
        (fun adv m => ProbComp.eval (inversionGame (iterateByLength f (fun _ => 0)) adv m))
        (fun _ (_ : Unit) _ => True) (fun _ _ => (2 : ℝ≥0)⁻¹) := by
  have heval : ProbComp.eval (inversionGame (iterateByLength f (fun _ => 0))
      (fun _ y => pure y) 0) = PMF.pure true := by
    simp only [inversionGame, inversionExperiment, ProbComp.eval_bind, BitString.eval_sampleList,
      ProbComp.eval_pure, PMF.pure_bind]
    refine (Cslib.Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true)
      fun x hx => ?_).trans (PMF.bind_const _ _)
    have _hlen : x.length = 0 := BitString.mem_support_uniformList_iff.mp hx
    simp only [iterateByLength, Function.iterate_zero, id_eq, beq_self_eq_true]
  intro hsucc
  have hle := hsucc 0 () (fun _ y => pure y) trivial
  dsimp only at hle
  simp only [heval, Game.succProbability, PMF.pure_apply, ↓reduceIte, ENNReal.toNNReal_one] at hle
  exact not_lt_of_ge hle (by rw [← NNReal.coe_lt_coe]; norm_num)

/-- Goldreich Exercise 7.3 weak-vs-strong separation barrier: `OneWayEasyHalf.easyHalf f` fails
`Game.SuccWithin` below `2⁻¹` (at `3⁻¹`) for every `f`. -/
theorem easyHalf_id_break_half (f : List Bool → List Bool) :
    ¬ Game.SuccWithin
        (fun adv m => ProbComp.eval (inversionGame (OneWayEasyHalf.easyHalf f) adv (m + 1)))
        (fun _ (_ : Unit) _ => True) (fun _ _ => (3 : ℝ≥0)⁻¹) :=
  not_succWithin_inversionGame_easyHalf f (fun _ (_ : Unit) _ => True) (fun _ _ => (3 : ℝ≥0)⁻¹)
    (n := 0) (r₀ := ()) trivial (by norm_num)

/-- First-bit truncation `xs ↦ [xs.headD false]` on `2`-bit strings has collision probability
`2⁻¹`, refuting `Game.SuccWithin` below `2⁻¹` (at `3⁻¹`) via blind guessing. -/
theorem firstBit_collision_break :
    ¬ Game.SuccWithin
        (fun adv m => ProbComp.eval (inversionGame (fun xs => [xs.headD false]) adv m))
        (fun _ (_ : Unit) _ => True) (fun _ _ => (3 : ℝ≥0)⁻¹) := by
  have hmap : (BitString.uniformList 2).map (fun xs => [xs.headD false]) =
      (PMF.uniformOfFintype Bool).map (fun b : Bool => [b]) := by
    rw [BitString.uniformList_succ 1, PMF.map_bind]
    simp only [PMF.map, Function.comp_def, PMF.bind_bind, PMF.pure_bind, List.headD_cons,
      PMF.bind_const]
  have hinj : Function.Injective (fun b : Bool => [b]) := fun a b hab => (List.cons.inj hab).1
  have hcoll : ((2 : ℝ≥0)⁻¹ : ℝ) ≤
      PMF.collisionProbability ((BitString.uniformList 2).map (fun xs => [xs.headD false])) := by
    rw [hmap, PMF.collisionProbability_map_of_injective _ _ hinj, PMF.collisionProbability_uniform,
      Fintype.card_bool, Nat.cast_ofNat]
    norm_num
  exact not_succWithin_inversionGame_of_collision_ge (fun xs => [xs.headD false])
    (fun _ (_ : Unit) _ => True) (fun _ _ => (3 : ℝ≥0)⁻¹) (n := 2) (r₀ := ()) (c := (2 : ℝ≥0)⁻¹)
    hcoll trivial (by norm_num)

/-- Explicit right-inverse break on `inversionGame` for `f := fun _ => []`. -/
theorem const_rightInverse_break :
    ¬ Game.SuccWithin (fun adv m => ProbComp.eval (inversionGame (fun _ => []) adv m))
        (fun _ (_ : Unit) _ => True) (fun _ _ => (2 : ℝ≥0)⁻¹) := by
  let inv : ℕ → List Bool → List Bool := fun n _ => List.replicate n false
  have heval : ProbComp.eval (inversionGame (fun _ => []) (fun m y => pure (inv m y)) 0) =
      PMF.pure true := by
    simp only [inversionGame, inversionExperiment, ProbComp.eval_bind, BitString.eval_sampleList,
      ProbComp.eval_pure, PMF.pure_bind, beq_self_eq_true]
    exact PMF.bind_const _ _
  intro hsucc
  have hle := hsucc 0 () (fun m y => pure (inv m y)) trivial
  dsimp only at hle
  simp only [heval, Game.succProbability, PMF.pure_apply, ↓reduceIte, ENNReal.toNNReal_one] at hle
  exact not_lt_of_ge hle (by rw [← NNReal.coe_lt_coe]; norm_num)

/-- Unconditional `0`-error repeated extraction when extracting `0` output bits. -/
theorem extractLabels_zeroBits_indistinguishableWithin :
    Game.IndistinguishableWithin
      (extractLabelsRealGame (fun _ => pure ((), false)) (fun _ => 4) (fun _ => 0)
        (fun _ => pure ()) (fun _ _ _ => Fin.elim0))
      (extractLabelsIdealGame (fun _ => pure ((), false)) (fun _ => 4) (fun _ => 0)
        (fun _ => pure ()))
      (fun _ (_ : Unit) _ => True) (fun _ _ => 0) := by
  intro n _ test _
  have : Subsingleton (BitString 0) := inferInstance
  rw [extractLabelsRealGame, extractLabelsIdealGame, eval_extractLabels_of_subsingleton,
    Game.advantage_self]

/-- Boolean-matrix linear hash over `List Bool` reading the first `count` bits. -/
@[expose] def listMatrixHash (count outputBits : ℕ)
    (rows : Fin outputBits → BitString count) (labels : List Bool) : BitString outputBits :=
  LinearHash.hash rows fun i => labels.getD i.val false

/-- Unconditional finite Leftover Hash Lemma check (`count = 24`, `infoBits = 1`, `outputBits = 1`,
`δ = 1`, `slack = 6`) for uniform Boolean labels with Boolean-matrix `LinearHash`, proving concrete
`Game.IndistinguishableWithin` advantage at most `2⁻¹`. -/
theorem extractLabels_uniformBool_24_to_1_indistinguishableWithin :
    Game.IndistinguishableWithin
      (extractLabelsRealGame (fun _ => ((), ·) <$> ProbComp.uniform Bool)
        (fun _ => 24) (fun _ => 1)
        (fun _ => ProbComp.uniform (Fin 1 → BitString 24))
        (fun _ => listMatrixHash 24 1))
      (extractLabelsIdealGame (fun _ => ((), ·) <$> ProbComp.uniform Bool)
        (fun _ => 24) (fun _ => 1)
        (fun _ => ProbComp.uniform (Fin 1 → BitString 24)))
      (fun _ (_ : Unit) _ => True) (fun _ _ => (2 : ℝ≥0)⁻¹) := by
  have hmass : ∀ (_n : ℕ) (v : Unit × Bool),
      v ∈ (ProbComp.eval (((), ·) <$> ProbComp.uniform Bool)).support →
      (2 : ℝ) ^ (-((1 : ℕ) : ℝ)) ≤
        (ProbComp.eval (((), ·) <$> ProbComp.uniform Bool) v).toReal := by
    intro _ ⟨_, b⟩ _
    have hmap : ProbComp.eval (((), ·) <$> ProbComp.uniform Bool) =
        (PMF.uniformOfFintype Bool).map ((), ·) := by
      simp only [ProbComp.eval_map, ProbComp.eval_uniform]
    rw [hmap]
    have heval : ((PMF.uniformOfFintype Bool).map ((), ·)) ((), b) = (2 : ℝ≥0∞)⁻¹ := by
      rw [PMF.map_apply, tsum_eq_single b]
      · simp only [PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat, ↓reduceIte]
      · intro b' hb'
        simp only [Prod.mk.injEq, true_and, hb'.symm, ↓reduceIte]
    rw [heval, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
    norm_num
  have hhash : ∀ (_n : ℕ), IsTwoUniversal (ProbComp.eval (ProbComp.uniform (Fin 1 → BitString 24)))
      (fun key (values : Fin 24 → Bool) => listMatrixHash 24 1 key (List.ofFn values)) := by
    intro _
    rw [ProbComp.eval_uniform]
    have hfn : (fun (key : Fin 1 → BitString 24) (values : Fin 24 → Bool) =>
        listMatrixHash 24 1 key (List.ofFn values)) = LinearHash.hash := by
      funext key values
      simp only [listMatrixHash]
      congr 1
      funext i
      simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, i.isLt, ↓reduceDIte,
        Option.getD_some]
    rw [hfn]
    exact LinearHash.isTwoUniversal 24 1
  have hentropy : ∀ (_n : ℕ), (1 : ℝ) ≤
      PMF.conditionalEntropy (ProbComp.eval (((), ·) <$> ProbComp.uniform Bool)) := by
    intro _
    simp only [ProbComp.eval_map, ProbComp.eval_uniform, PMF.conditionalEntropy_map_const,
      PMF.entropy_uniform, Fintype.card_bool, Nat.cast_ofNat]
    rw [Real.logb_self_eq_one (by norm_num)]
  have hbound := indistinguishableWithin_extractLabels
    (fun _ => ((), ·) <$> ProbComp.uniform Bool)
    (fun _ => 24) (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 6)
    hmass (fun _ => ProbComp.uniform (Fin 1 → BitString 24))
    (fun _ => listMatrixHash 24 1) hhash hentropy (fun _ => by norm_num)
    (fun _ (_ : Unit) _ => True)
  refine hbound.mono fun _ _ => ?_
  rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by positivity)]
  simp only [Nat.cast_ofNat, NNReal.coe_inv, NNReal.coe_ofNat]
  have hexp : Real.exp (-2 * (6 : ℝ) ^ 2 / (24 * (1 : ℝ) ^ 2)) ≤ 1 / 8 := by
    have hpow2 : (2 : ℝ) < Real.exp 1 := by
      linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
    have hsq : (4 : ℝ) < Real.exp 2 := by
      rw [show (2 : ℝ) = 1 + 1 from by norm_num, Real.exp_add]
      nlinarith
    have hcube : (8 : ℝ) < Real.exp 3 := by
      rw [show (3 : ℝ) = 2 + 1 from by norm_num, Real.exp_add]
      nlinarith
    have heq : (-2 * (6 : ℝ) ^ 2 / (24 * (1 : ℝ) ^ 2)) = -3 := by norm_num
    rw [heq, Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) hcube.le
  have hsqrt : Real.sqrt ((2 ^ 1 : ℝ) * (2 * (2 : ℝ) ^ (-(24 * (1 : ℝ) - 6)))) / 2 =
      1 / 512 := by
    have hpow : (2 ^ 1 : ℝ) * (2 * (2 : ℝ) ^ (-(24 * (1 : ℝ) - 6))) = (1 / 256 : ℝ) ^ 2 := by
      rw [show -(24 * (1 : ℝ) - 6) = (-18 : ℝ) from by norm_num, Real.rpow_neg (by norm_num)]
      norm_num
    rw [hpow, Real.sqrt_sq (by norm_num)]
    norm_num
  linarith [hexp, hsqrt]

/-- Deterministic-label attack refuting `Game.IndistinguishableWithin` at error `2⁻¹` when
extracting `2` bits from a constant `false` label (`advantage = 1 - 4⁻¹ = 3 / 4 > 2⁻¹`). -/
theorem extractLabels_constLabel_twoBit_refutation :
    ¬ Game.IndistinguishableWithin
        (extractLabelsRealGame (fun _ => (·, false) <$> (pure () : ProbComp Unit))
          (fun _ => 1) (fun _ => 2) (fun _ => pure ()) (fun _ _ _ _ => false))
        (extractLabelsIdealGame (fun _ => (·, false) <$> (pure () : ProbComp Unit))
          (fun _ => 1) (fun _ => 2) (fun _ => pure ()))
        (fun _ (_ : Unit) _ => True) (fun _ _ => (2 : ℝ≥0)⁻¹) := by
  refine not_indistinguishableWithin_extractLabels_of_deterministic
    (fun _ => (pure () : ProbComp Unit)) (fun _ => false) (fun _ => 1) (fun _ => 2)
    (fun _ => pure ()) (fun _ _ _ _ => false) (fun _ (_ : Unit) _ => True)
    (fun _ _ => (2 : ℝ≥0)⁻¹) (n := 0) (r₀ := ()) trivial ?_
  rw [← NNReal.coe_lt_coe, NNReal.coe_sub (pow_le_one₀ (by norm_num) (by norm_num))]
  norm_num

/-- Holenstein Lemma 4 finite inversion lower-bound refutation on `BitString 1` with `id` and
`count = 7` hash lengths (`inBits + 6 ≤ 7`, `prec = 56`): predicting `x ⬝ᵥ q` from image `x`
gives `matrixInverter` concrete success probability exceeding
`(128 * 7 * (dyadicSize 112) ^ 2)⁻¹ / 2`. -/
theorem holensteinLemma4_finite_id_break :
    ¬ Game.SuccWithin
        (fun (adv : ∀ _m : ℕ, BitString 1 → PMF (BitString 1)) m =>
          inversionExperiment (PMF.uniformOfFintype (BitString 1)) id (adv m))
        (fun _ (_ : Unit) _ => True)
        (fun _ _ =>
          Real.toNNReal (1 / (128 * 7 * (dyadicSize (16 * 7) : ℝ) ^ 2)) / 2) := by
  let pred : MatrixPredictor 1 7 (BitString 1) := fun x _ _ _ q => x ⬝ᵥ q
  have hmatrix : matrixPrediction (n := 1) (count := 7) id pred = PMF.pure true := by
    simp only [matrixPrediction, pred, PMF.monad_bind_eq_bind, PMF.map, id_eq]
    refine (Cslib.Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true)
      fun x _ => ?_).trans (PMF.bind_const _ _)
    refine (Cslib.Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true)
      fun _ _ => ?_).trans (PMF.bind_const _ _)
    refine (Cslib.Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true)
      fun _ _ => ?_).trans (PMF.bind_const _ _)
    refine (Cslib.Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true)
      fun q _ => ?_).trans (PMF.bind_const _ _)
    simp only [beq_self_eq_true, Function.comp_apply]
  have hpred : 1 - PMF.conditionalEntropy (HashPair.joint (count := 7) (id : BitString 1 → _)) -
      1 / ((7 : ℕ) : ℝ) ≤
      2 * (Game.succProbability (matrixPrediction (n := 1) (count := 7) id pred) : ℝ) - 1 := by
    rw [hmatrix]
    have hsucc1 : Game.succProbability (PMF.pure true) = 1 := by
      simp only [Game.succProbability, PMF.pure_apply, ↓reduceIte, ENNReal.toNNReal_one]
    rw [hsucc1, NNReal.coe_one]
    have hH : 0 ≤ PMF.conditionalEntropy (HashPair.joint (count := 7) (id : BitString 1 → _)) :=
      PMF.conditionalEntropy_nonneg _
    linarith [hH]
  refine not_succWithin_inversionExperiment_of_matrixPrediction (inBits := fun _ => 1)
    (count := fun _ => 7) (prec := fun _ => 56) (Image := fun _ => BitString 1)
    (fun _ => id) (fun _ (_ : Unit) _ => True)
    (fun _ _ => Real.toNNReal (1 / (128 * 7 * (dyadicSize (16 * 7) : ℝ) ^ 2)) / 2)
    (n := 0) (r₀ := ()) (by omega) (by omega) pred hpred trivial ?_
  have hpos : (0 : ℝ) < 1 / (128 * 7 * (dyadicSize (16 * 7) : ℝ) ^ 2) := by
    have hd : (0 : ℝ) < dyadicSize (16 * 7) := Nat.cast_pos.mpr (dyadicSize_pos _)
    positivity
  have hposN : 0 < Real.toNNReal (1 / (128 * 7 * (dyadicSize (16 * 7) : ℝ) ^ 2)) :=
    Real.toNNReal_pos.mpr hpos
  exact half_lt_self hposN

end CslibFrontierTests.Crypto.ConcreteOneWayPseudoentropy
