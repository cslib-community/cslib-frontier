/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Crypto.Computational.InaccessibleEntropy.OneWay
import CslibFrontier.Crypto.Computational.InaccessibleEntropy.TargetCollision
import CslibFrontier.Crypto.Computational.SecondPreimageResistant
import CslibFrontier.Crypto.Computational.ShoupComposition
import CslibFrontier.Crypto.Computational.ShoupComposition.Concrete
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Tactic.NormNum

/-!
# Second-preimage resistance and Shoup composition tests
-/

set_option linter.privateModule false

/-!
## Tests for second-preimage resistance

Checks for `CslibFrontier/Crypto/Game/SecondPreimage.lean` and
`CslibFrontier/Crypto/Computational/SecondPreimageResistant.lean` as a `module` client with
ordinary imports:

* Concrete evaluation of `HasSecondPreimage` on `Bool`, applying `card_not_hasSecondPreimage_le`
  and `card_not_hasSecondPreimage_div_le` (with a counterexample showing `0 < s` is needed at
  `s = 0`), and instantiating both `succProbability_inversionExperiment_uniform_le_add_card_div`
  and `succProbability_inversionExperiment_uniform_le_two_mul_add_div` (`1 = 1 / 2 + 1 / 2` on
  `H : Bool → Unit`, showing the factor-one bound is tight).
* The finite-domain construction `revealAtZero : T × Fin (2 * s) → T × Bool` (compression ratio
  `s`, since `|T × Fin (2 * s)| = s · |T × Bool|`) of [BonehShoup2023], Exercise 8.23(c), p. 353,
  checked with `succProbability_secondPreimageExperiment_le_of_eq_imp`: second-preimage
  preservation (`succProbability_secondPreimageExperiment_revealAtZero_le`) and exact inversion
  probability `1 / (2 * s)` (`1 / 4` at `s = 2`, `T = Bool`).
* Unconditional `SecondPreimageResistant id` and the nonvacuity witness
  `not_secondPreimageResistant_const_empty` for the `SecondPreimageResistant` row of
  `assumptions.md`.
-/
namespace CslibFrontierTests.Crypto.SecondPreimageResistant

open Cslib Cslib.Crypto Cslib.ProbComp Cslib.Probability Cslib.Probability.PMF
open Turing.MultiTapeTM
open scoped NNReal ENNReal

/-- On `Bool`, `id` has no inputs with a second preimage (`2` elements lack one, matching
`card_not_hasSecondPreimage_le` and `card_not_hasSecondPreimage_div_le` at `s = 1`). -/
theorem card_not_hasSecondPreimage_id_bool :
    (Finset.univ.filter (fun m : Bool => ¬ HasSecondPreimage id m)).card = 2 := by
  decide

example :
    ((Finset.univ.filter (fun m : Bool => ¬ HasSecondPreimage id m)).card : ℝ) /
      Fintype.card Bool ≤ 1 / (1 : ℝ) :=
  card_not_hasSecondPreimage_div_le (id : Bool → Bool) one_pos (by simp)

/-- Probe: `0 < s` is needed in `card_not_hasSecondPreimage_div_le`; at `s = 0` with `id` on
`Bool`, `0 * |Bool| ≤ |Bool|` holds while the `1 / 0` conclusion (`1 ≤ 0`) fails. -/
example :
    (0 : ℝ) * Fintype.card Bool ≤ Fintype.card Bool ∧
      ¬ ((Finset.univ.filter (fun m : Bool => ¬ HasSecondPreimage id m)).card : ℝ) /
          Fintype.card Bool ≤ 1 / (0 : ℝ) := by
  refine ⟨by simp, ?_⟩
  rw [card_not_hasSecondPreimage_id_bool, Fintype.card_bool]
  norm_num

/-- Without compression (`M = T = Bool`, `H = id`), `OWadv[pure, id] = 1` while
`SPRadv[pure ∘ id, id] = 0`: both `succProbability_inversionExperiment_uniform_le_add_card_div`
and `succProbability_inversionExperiment_uniform_le_two_mul_add_div` (at `s = 1`) apply and give
`1 ≤ 0 + 1`. -/
theorem succProbability_inversionExperiment_id_bool :
    (Game.succProbability (inversionExperiment (uniformOfFintype Bool) id PMF.pure) : ℝ) = 1 := by
  have heval : inversionExperiment (uniformOfFintype Bool) id PMF.pure = PMF.pure true := by
    simp [inversionExperiment]
  rw [heval, Game.succProbability, PMF.pure_apply_self, ENNReal.toNNReal_one, NNReal.coe_one]

theorem succProbability_secondPreimageExperiment_id_bool :
    (Game.succProbability
      (secondPreimageExperiment (uniformOfFintype Bool) id
        (fun m => PMF.pure (id m))) : ℝ) = 0 := by
  rw [secondPreimageExperiment_eq_pure_false_of_injective _ Function.injective_id]
  simp [Game.succProbability]

example :
    (Game.succProbability (inversionExperiment (uniformOfFintype Bool) id PMF.pure) : ℝ) ≤
      (Game.succProbability
        (secondPreimageExperiment (uniformOfFintype Bool) id
          (fun m => PMF.pure (id m))) : ℝ) +
        (Fintype.card Bool : ℝ) / Fintype.card Bool :=
  succProbability_inversionExperiment_uniform_le_add_card_div id PMF.pure

example :
    (Game.succProbability (inversionExperiment (uniformOfFintype Bool) id PMF.pure) : ℝ) ≤
      2 * (Game.succProbability
        (secondPreimageExperiment (uniformOfFintype Bool) id
          (fun m => PMF.pure (id m))) : ℝ) +
        1 / (1 : ℝ) :=
  succProbability_inversionExperiment_uniform_le_two_mul_add_div id PMF.pure one_pos (by simp)

/-- When `H : Bool → Unit` is constant and `A () = pure false`, `OWadv[A, H] = 1` and
`SPRadv[A ∘ H, H] = 1 / 2`: the factor-one bound
`succProbability_inversionExperiment_uniform_le_add_card_div` is an equality (`1 = 1 / 2 + 1 / 2`),
and `succProbability_inversionExperiment_uniform_le_two_mul_add_div` applies at `s = 2`. -/
theorem succProbability_inversionExperiment_const_bool :
    (Game.succProbability
      (inversionExperiment (uniformOfFintype Bool) (fun _ : Bool => ())
        (fun _ => PMF.pure false)) : ℝ) = 1 := by
  have heval :
      inversionExperiment (uniformOfFintype Bool) (fun _ : Bool => ()) (fun _ => PMF.pure false) =
        PMF.pure true := by
    simp [inversionExperiment]
  rw [heval, Game.succProbability, PMF.pure_apply_self, ENNReal.toNNReal_one, NNReal.coe_one]

theorem succProbability_secondPreimageExperiment_const_bool :
    (Game.succProbability
      (secondPreimageExperiment (uniformOfFintype Bool) (fun _ : Bool => ())
        (fun _ => PMF.pure false)) : ℝ) = 1 / 2 := by
  have heval :
      (secondPreimageExperiment (uniformOfFintype Bool) (fun _ : Bool => ())
        (fun _ => PMF.pure false)) true =
        (uniformOfFintype Bool).toOuterMeasure {m : Bool | m = true} := by
    rw [secondPreimageExperiment_eq_bind_map, PMF.toOuterMeasure_apply]
    simp only [PMF.bind_apply, PMF.pure_map, PMF.pure_apply, Set.indicator_apply,
      Set.mem_ofPred_eq]
    congr 1 with m
    cases m <;> simp
  have hcard :
      (Finset.univ.filter (fun m : Bool => m ∈ {m : Bool | m = true})).card = 1 := by decide
  rw [Game.succProbability, ENNReal.coe_toNNReal_eq_toReal, heval,
    Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal, hcard, Fintype.card_bool]
  norm_num

example :
    (Game.succProbability
      (inversionExperiment (uniformOfFintype Bool) (fun _ : Bool => ())
        (fun _ => PMF.pure false)) : ℝ) ≤
      (Game.succProbability
        (secondPreimageExperiment (uniformOfFintype Bool) (fun _ : Bool => ())
          (fun _ => PMF.pure false)) : ℝ) +
        (Fintype.card Unit : ℝ) / Fintype.card Bool :=
  succProbability_inversionExperiment_uniform_le_add_card_div (fun _ : Bool => ())
    (fun _ => PMF.pure false)

example :
    (Game.succProbability
      (inversionExperiment (uniformOfFintype Bool) (fun _ : Bool => ())
        (fun _ => PMF.pure false)) : ℝ) ≤
      2 * (Game.succProbability
        (secondPreimageExperiment (uniformOfFintype Bool) (fun _ : Bool => ())
          (fun _ => PMF.pure false)) : ℝ) +
        1 / (2 : ℝ) :=
  succProbability_inversionExperiment_uniform_le_two_mul_add_div (fun _ : Bool => ())
    (fun _ => PMF.pure false) (by norm_num) (by simp)

/-! ### Checked instance of Exercise 8.23(c) (`revealAtZero : T × Fin (2 * s) → T × Bool`) -/

/-- The finite-domain construction `H' : T × Fin (2 * s) → T × Bool` of [BonehShoup2023],
Exercise 8.23(c), p. 353 (compression ratio `s`, since `|T × Fin (2 * s)| = s · |T × Bool|`):
reveal `m.1` tagged with `true` when `m.2.val = 0`, and output `(H m, false)` otherwise. -/
def revealAtZero {T : Type*} {s : ℕ} (H : T × Fin (2 * s) → T)
    (m : T × Fin (2 * s)) : T × Bool :=
  if m.2.val == 0 then (m.1, true) else (H m, false)

/-- Every second preimage of `m` under `revealAtZero H` is a second preimage of `m` under `H`:
inputs with `m.2.val = 0` have no second preimage under `revealAtZero H`. -/
theorem eq_of_revealAtZero_eq {T : Type*} {s : ℕ}
    (H : T × Fin (2 * s) → T) {m m' : T × Fin (2 * s)} (hne : m' ≠ m)
    (heq : revealAtZero H m' = revealAtZero H m) :
    H m' = H m := by
  unfold revealAtZero at heq
  split_ifs at heq with hm' hm
  · exfalso
    apply hne
    ext
    · exact (Prod.mk.inj heq).1
    · rw [beq_iff_eq] at hm' hm
      exact hm'.trans hm.symm
  · cases (Prod.mk.inj heq).2
  · cases (Prod.mk.inj heq).2
  · exact (Prod.mk.inj heq).1

/-- **Exercise 8.23(c), second-preimage preservation** ([BonehShoup2023], p. 353): for every
second-preimage finder `B`, its success probability against `revealAtZero H` is at most its
success probability against `H`. -/
theorem succProbability_secondPreimageExperiment_revealAtZero_le
    {T : Type} [DecidableEq T] {s : ℕ} (sample : PMF (T × Fin (2 * s)))
    (H : T × Fin (2 * s) → T) (B : T × Fin (2 * s) → PMF (T × Fin (2 * s))) :
    Game.succProbability (secondPreimageExperiment sample (revealAtZero H) B) ≤
      Game.succProbability (secondPreimageExperiment sample H B) :=
  succProbability_secondPreimageExperiment_le_of_eq_imp sample
    (fun _ _ hne heq => eq_of_revealAtZero_eq H hne heq) B

/-- **Exercise 8.23(c), inversion attack** ([BonehShoup2023], p. 353): when `0 < s`, the inverter
`y ↦ (y.1, 0)` inverts `revealAtZero H` with probability `1 / (2 * s)` (`1 / 4` at `s = 2`),
whatever `H` is. -/
theorem succProbability_inversionExperiment_revealAtZero
    {T : Type} [Fintype T] [Nonempty T] [DecidableEq T] {s : ℕ} [NeZero s]
    (H : T × Fin (2 * s) → T) :
    (Game.succProbability
      (inversionExperiment (uniformOfFintype (T × Fin (2 * s))) (revealAtZero H)
        (fun y => PMF.pure (y.1, ⟨0, Nat.mul_pos two_pos (NeZero.pos s)⟩))) : ℝ) =
      1 / (2 * s) := by
  let z : Fin (2 * s) := ⟨0, Nat.mul_pos two_pos (NeZero.pos s)⟩
  have hcheck (m : T × Fin (2 * s)) :
      (revealAtZero H ((revealAtZero H m).1, z) == revealAtZero H m) =
        decide (m.2 = z) := by
    unfold revealAtZero
    by_cases hm : m.2 = z
    · simp [hm, z]
    · have hval : (m.2.val == 0) = false :=
        beq_eq_false_iff_ne.mpr (fun h => hm (Fin.ext h))
      have hneq : ((H m, true) == (H m, false)) = false :=
        beq_eq_false_iff_ne.mpr (fun h => by cases (Prod.mk.inj h).2)
      simp only [hval, Bool.false_eq_true, ↓reduceIte, hneq, hm, decide_false, z, beq_self_eq_true]
  have heval :
      (inversionExperiment (uniformOfFintype (T × Fin (2 * s))) (revealAtZero H)
        (fun y => PMF.pure (y.1, z))) true =
        (uniformOfFintype (T × Fin (2 * s))).toOuterMeasure
          {m : T × Fin (2 * s) | m.2 = z} := by
    rw [inversionExperiment_eq_bind_map, PMF.toOuterMeasure_apply]
    simp only [PMF.bind_apply, PMF.pure_map, hcheck, PMF.pure_apply, Set.indicator_apply,
      Set.mem_ofPred_eq]
    congr 1 with m
    by_cases hm : m.2 = z <;> simp [hm]
  have hcard :
      (Finset.univ.filter (fun m : T × Fin (2 * s) => m ∈ {m : T × Fin (2 * s) | m.2 = z})).card =
        Fintype.card T := by
    have hbij :
        Finset.univ.filter (fun m : T × Fin (2 * s) => m ∈ {m : T × Fin (2 * s) | m.2 = z}) =
          (Finset.univ : Finset T).image (fun t => (t, z)) := by
      ext ⟨t, i⟩
      simp [eq_comm]
    rw [hbij, Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1), Finset.card_univ]
  have hT_ne : (Fintype.card T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [Game.succProbability, ENNReal.coe_toNNReal_eq_toReal, heval,
    Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal, hcard, Fintype.card_prod,
    Fintype.card_fin, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, ← div_div, div_self hT_ne]

/-- Exercise 8.23(c) at `s = 2` and `T = Bool`: inversion success `1 / 4`. -/
example (H : Bool × Fin 4 → Bool) :
    (Game.succProbability
      (inversionExperiment (uniformOfFintype (Bool × Fin 4)) (revealAtZero (s := 2) H)
        (fun y => PMF.pure (y.1, ⟨0, by decide⟩))) : ℝ) = 1 / 4 := by
  rw [succProbability_inversionExperiment_revealAtZero (T := Bool) (s := 2) H]
  norm_num

/-- The identity on bit strings is unconditionally `SecondPreimageResistantOn` for any validity
predicate and `SecondPreimageResistant`. -/
theorem secondPreimageResistantOn_id (valid : ℕ → List Bool → Bool) :
    SecondPreimageResistantOn id valid :=
  SecondPreimageResistantOn.of_injective (ComputableInPolyTime.id' (encIn := encBits))
    fun _ _ _ _ _ h => h

theorem secondPreimageResistant_id : SecondPreimageResistant id :=
  secondPreimageResistantOn_id _

/-- Nonvacuity test for the `SecondPreimageResistantOn` row of `assumptions.md`. -/
theorem not_secondPreimageResistantOn_length_const_empty :
    ¬ SecondPreimageResistantOn (fun _ => []) (fun n w => decide (w.length = n)) :=
  not_secondPreimageResistantOn_const [] <|
    Filter.eventually_ge_atTop 1 |>.mono fun n hn x hlen => by
      cases x with
      | nil => simp at hlen; omega
      | cons b xs => simpa using hlen

/-- Nonvacuity test for the `SecondPreimageResistant` row of `assumptions.md`. -/
theorem not_secondPreimageResistant_const_empty : ¬ SecondPreimageResistant (fun _ => []) :=
  not_secondPreimageResistantOn_const [] (Filter.Eventually.of_forall fun _ _ _ => rfl)

end CslibFrontierTests.Crypto.SecondPreimageResistant

namespace Merged_ShoupComposition

/-!
## Module-client tests for `ShoupComposition` and compact-key `rompelCompression`

Exercises the exported `module` surface of `CslibFrontier.Crypto.Computational.ShoupComposition`
and `CslibFrontier.Crypto.Computational.InaccessibleEntropy.TargetCollision`: concrete evaluation
of `shoupComposeEval`, planted-input and uniform-pushforward properties of `shoupPackMasks`,
finite-`n` loss (`dyadicSize 3 = 4`) of `succProbability_targetCollisionGame_shoupCompose_le` on a
concrete XOR compression step, `isPPT_shoupComposeAdversary`, and the end-to-end `(Nat.log 2 n + 1)`
shrinkage and `O(|y| log t)` key-length bounds (`rompelCompression_keyLen_le`,
`OneWay.exists_shrinkingCollisionGrid_rompelCompression`).
-/

-- This regression module intentionally exports no declarations.

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

-- Concrete evaluation of `shoupComposeKeyLen` and `shoupComposeEval` through the public
-- `@[expose]` cascade surface (`b = 2, s = 1, t = 3, baseKeyLen = 2`, key length `2 + 4 = 6`):
example :
    let h : ℕ → List Bool → List Bool → List Bool :=
      fun _ k w => [k.headD false != w.headD false, w.getD 1 false != w.getD 2 false]
    shoupComposeKeyLen (fun _ => 2) (fun _ => 2) (fun _ => 3) 0 = 6 ∧
      shoupComposeEval (fun _ => 2) (fun _ => 2) (fun _ => 1) (fun _ => 3) h 0
        [true, false, false, true, true, false] [true, true, false, true, true] = [true, true] := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hv1 : padicValNat 2 1 = 0 := by
    rw [Nat.padicValNat_def, multiplicity_eq_zero_of_not_dvd (by decide : ¬ 2 ∣ 1)]
  have hv2 : padicValNat 2 2 = 1 := by
    rw [Nat.padicValNat_def, Nat.Prime.multiplicity_self]
  have hv3 : padicValNat 2 3 = 0 := by
    rw [Nat.padicValNat_def, multiplicity_eq_zero_of_not_dvd (by decide : ¬ 2 ∣ 3)]
  refine ⟨by decide, ?_⟩
  dsimp only [shoupComposeEval, shoupCascade, shoupState, shoupStepInput, shoupChunk]
  rw [hv1, hv2, hv3]
  decide

-- Planted step-input recovery and uniform mask distribution on concrete 3-to-2 XOR compression:
example :
    let step : List Bool → List Bool :=
      fun w => BitString.listXor 2 [w.take 2, w.drop 2]
    let x := [true, false, true, true, false]
    let T := [false, true, true, false]
    let masks := shoupPackMasks 2 1 3 2 step x T
    shoupStepInput 2 1 masks x 2 (shoupState 2 1 step masks x 1) =
        BitString.listRow 2 (padicValNat 2 2) T ++ shoupChunk 2 1 2 x ∧
      (BitString.uniformList (shoupMasksLen 2 3)).map (shoupPackMasks 2 1 3 2 step x) =
        BitString.uniformList 4 :=
  ⟨shoupStepInput_shoupPackMasks _ (fun _ _ => BitString.length_listXor _ _)
      (by decide) (by decide) _ _,
    uniformList_map_shoupPackMasks 2 1 3 2 _ (fun _ _ => BitString.length_listXor _ _)
      (by decide) (by decide) _⟩

-- Concrete finite-`n` reduction bound (`dyadicSize 3 = 4`) and `IsPPT` preservation on an explicit
-- keyed `3 → 2`-bit XOR step family:
example (adversary : TargetCollisionFinder) (ha : adversary.IsPPT) :
    let h : ℕ → List Bool → List Bool → List Bool :=
      fun _ k w => BitString.listXor 2 [BitString.listRow 2 0 k, w.take 2, w.drop 2]
    (shoupComposeAdversary (fun _ => 2) (fun _ => 2) (fun _ => 1) (fun _ => 3) h adversary).IsPPT ∧
      Game.succProbability
        (ProbComp.eval
          (targetCollisionGame
            (shoupComposeKeyLen (fun _ => 2) (fun _ => 2) (fun _ => 3))
            (shoupComposeEval (fun _ => 2) (fun _ => 2) (fun _ => 1) (fun _ => 3) h)
            (fun _ x => x.length == 5) adversary 0)) ≤
        4 * Game.succProbability
          (ProbComp.eval
            (targetCollisionGame (fun _ => 2) h (fun _ w => w.length == 3)
              (shoupComposeAdversary (fun _ => 2) (fun _ => 2) (fun _ => 1) (fun _ => 3)
                h adversary) 0)) := by
  intro h
  have hh : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => h p.1 p.2.1 p.2.2)
      (encKeyedInput encBits) encBits := by
    let pid := ComputableInPolyTime.id' (encIn := encKeyedInput encBits)
    have hk := ComputableInPolyTime.bitsRowWithInput (.const 2) (.const 0) pid.snd'.fst'
    have hw1 := ComputableInPolyTime.bitsTakeWithInput pid.snd'.snd' (.const 2)
    have hw2 := ComputableInPolyTime.bitsDropWithInput pid.snd'.snd' (.const 2)
    exact ComputableInPolyTime.bitsXorWithInput (.const 2)
      (ComputableInPolyTime.cons' hk
        (ComputableInPolyTime.cons' hw1 (ComputableInPolyTime.cons' hw2 (.const []))))
  refine ⟨isPPT_shoupComposeAdversary (.const 2) (.const 2) (.const 1) (.const 3) hh
      (fun _ _ _ _ _ => BitString.length_listXor _ _) ha, ?_⟩
  have hbound := succProbability_targetCollisionGame_shoupCompose_le
    (baseKeyLen := fun _ => 2) (outLen := fun _ => 2) (s := fun _ => 1)
    (t := fun _ => 3) (L := fun _ => 5) (h := h)
    adversary 0 (by decide) (by decide) (by decide) (fun _ _ _ _ => BitString.length_listXor _ _)
  have hdyad : (dyadicSize 3 : ℝ≥0) = 4 := by
    have : dyadicSize 3 = 4 := by decide
    exact_mod_cast this
  rw [hdyad] at hbound
  exact hbound

end Merged_ShoupComposition

/-!
## Client check of the concrete Theorem 4.5 endpoint

An ordinary `module` client of `OneWay.rompelBase_logGap` ([HHRVW2020], Section 4.2,
Theorem 4.5, p. 21), for a length-preserving `OneWay` function `g`:

* the concrete function `F₀` reads `rompelBaseInLen n n = n ^ 2 + 2 * n + (Nat.log 2 n + 1)`
  bits, quadratic in `n` because of the affine hash seed;
* on inputs of exactly that width, the accessible-set family at threshold exponent
  `Nat.ceil (256 * 3) + 1` has an eventual `3 * log₂ n / n` entropy gap, and every uniform strict
  PPT adversary escapes it with negligible probability.
-/

namespace CslibFrontierTests.Crypto.RompelLogGap

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM

/-- For a length-preserving one-way function, `F₀` reads `n` preimage bits, an `n * n + n`-bit
affine seed and a `(Nat.log 2 n + 1)`-bit prefix field. -/
example (n : ℕ) : rompelBaseInLen n n = n ^ 2 + 2 * n + (Nat.log 2 n + 1) := by
  simp only [rompelBaseInLen, rompelSeedWidth, rompelTruncWidth]
  ring

/-- `OneWay.rompelBase_logGap` at `d = 3` for a length-preserving `OneWay` function, stated on the
`rompelBaseInLen n n`-bit inputs of the concrete function. -/
example {g : List Bool → List Bool} (hg : OneWay g)
    (hlen : ∀ w : List Bool, (g w).length = w.length) :
    (∃ N₀ : ℕ, ∀ n, N₀ ≤ n →
      accessibleSetExpectation
          (rompelAccessibleSet (Nat.ceil (256 * (3 : ℝ)) + 1) g id n) ≤
        PMF.conditionalEntropy
          ((PMF.uniformOfFintype (BitString (rompelBaseInLen n n))).map fun b =>
            (wordToFinMap (rompelBaseInLen n n) (rompelBaseOutLen n n)
              (rompelBaseEvalWord g id n) b, b)) -
          3 * Real.logb 2 n / n) ∧
    ∀ A : ℕ → List Bool → ProbComp (List Bool), IsPPT encBits A →
      Negligible fun n => Game.succProbability (ProbComp.eval
        (accessibleEscapeGame (rompelBaseEvalWord g id) (fun k => rompelBaseInLen k k)
          (rompelAccessibleSet (Nat.ceil (256 * (3 : ℝ)) + 1) g id) A n)) :=
  hg.rompelBase_logGap hlen (by fun_prop) (by norm_num)

end CslibFrontierTests.Crypto.RompelLogGap

/-!
## Module-client tests for `ShoupComposition.Concrete`

Exercises every exported definition and theorem of
`CslibFrontier/Crypto/Computational/ShoupComposition/Concrete.lean` (plus the finite-control stage
APIs exported from `ShoupComposition.lean`) using anonymous `example` blocks only (`0` newly
exported test declarations):

* finite-control `WithinTargetCollisionControl` embedding over `ControlTime.ControlProfile` pairs,
  `shoupComposeControlProfile` polynomial preservation, and asymptotic recovery
  (`targetCollisionResistantOn_of_controlWithin`,
  `targetCollisionResistantOn_shoupCompose_of_controlWithin`);
* concrete finite-control Lemma 5.7 transfer
  (`succWithin_targetCollisionGame_shoupCompose_of_controlWithin`) on explicit `3 → 2`-bit XOR
  compression with `4 * ε < 1` at `n = 0`, alongside unconditional `0`-error length-`0` target
  collision resistance (`succWithin_targetCollisionGame_len_zero`);
* exact probability-`1` attacks and concrete/asymptotic refutations via `bitFlipTargetFinder`:
  overflow (`L = 6 > 2 + 3 * 1 = 5`), zero-step (`t = 0`), zero-shrinkage (`s = 0`), and
  chunk-insensitivity (`h` ignoring its `s`-bit chunk suffix).
-/

namespace CslibFrontierTests.Crypto.ShoupCompositionConcrete

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

-- Stage control embedding (`shoupStageSteps`, `shoupStageControlProfile`,
-- `polynomiallyBounded_shoupStageSteps`, `exists_withinControlProfile_shoupComposeChoose`,
-- `exists_withinControlProfile_shoupComposeFindWith`,
-- `exists_withinTargetCollisionControl_shoupComposeAdversary`,
-- `shoupComposeControlProfile_isPolynomial`):
example :
    let h : ℕ → List Bool → List Bool → List Bool :=
      fun _ k w => BitString.listXor 2 [BitString.listRow 2 0 k, w.take 2, w.drop 2]
    ∃ k₁ s₁ c₁ d₁ k₂ s₂ c₂ d₂ : ℕ,
      ∃ B₀ : ControlTime.ControlProfile × ControlTime.ControlProfile,
        PolynomiallyBounded B₀.1.profile ∧ PolynomiallyBounded B₀.2.profile ∧
        (PolynomiallyBounded
            (shoupComposeControlProfile k₁ s₁ c₁ d₁ k₂ s₂ c₂ d₂ B₀).1.profile ∧
          PolynomiallyBounded
            (shoupComposeControlProfile k₁ s₁ c₁ d₁ k₂ s₂ c₂ d₂ B₀).2.profile) ∧
        WithinTargetCollisionControl 0
          (shoupComposeControlProfile k₁ s₁ c₁ d₁ k₂ s₂ c₂ d₂ B₀)
          (shoupComposeAdversary (fun _ => 2) (fun _ => 2) (fun _ => 1) (fun _ => 3) h
            (bitFlipTargetFinder (fun _ => 0) (fun _ => 5))) := by
  intro h
  have hh : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => h p.1 p.2.1 p.2.2)
      (encKeyedInput encBits) encBits := by
    let pid := ComputableInPolyTime.id' (encIn := encKeyedInput encBits)
    have hk := ComputableInPolyTime.bitsRowWithInput (.const 2) (.const 0) pid.snd'.fst'
    have hw1 := ComputableInPolyTime.bitsTakeWithInput pid.snd'.snd' (.const 2)
    have hw2 := ComputableInPolyTime.bitsDropWithInput pid.snd'.snd' (.const 2)
    exact ComputableInPolyTime.bitsXorWithInput (.const 2)
      (ComputableInPolyTime.cons' hk
        (ComputableInPolyTime.cons' hw1 (ComputableInPolyTime.cons' hw2 (.const []))))
  have h_len : ∀ n k w, k.length = 2 → w.length = 2 + 1 → (h n k w).length = 2 :=
    fun _ _ _ _ _ => BitString.length_listXor _ _
  obtain ⟨k₁, s₁, c₁, d₁, hc₁, hd₁, hch⟩ :=
    exists_withinControlProfile_shoupComposeChoose
      (outLen := fun _ => 2) (s := fun _ => 1) (t := fun _ => 3)
      (.const 2) (.const 1) (.const 3)
  obtain ⟨k₂, s₂, c₂, d₂, hc₂, hd₂, hfd⟩ :=
    exists_withinControlProfile_shoupComposeFindWith
      (baseKeyLen := fun _ => 2) (outLen := fun _ => 2) (s := fun _ => 1) (t := fun _ => 3)
      (.const 2) (.const 2) (.const 1) (.const 3) hh h_len
  have hAdv := isPPT_bitFlipTargetFinder (.const 0) (.const 5)
  obtain ⟨Bc, hBc, hcw⟩ := ControlTime.exists_withinControlProfile_of_isPPTOn hAdv.choose
  obtain ⟨Bf, hBf, hfw⟩ := ControlTime.exists_withinControlProfile_of_isPPTOn hAdv.find
  have _ : PolynomiallyBounded (shoupStageSteps c₁ d₁ Bc.profile) :=
    polynomiallyBounded_shoupStageSteps hBc
  have _ : ControlTime.WithinControlProfile encUnary (encProd encBits encBits) 0
      (shoupStageControlProfile k₁ s₁ c₁ d₁ Bc)
      (shoupComposeChoose (fun _ => 2) (fun _ => 1) (fun _ => 3)
        (bitFlipTargetFinder (fun _ => 0) (fun _ => 5))) :=
    hch 0 Bc _ (hcw 0)
  have _ : ControlTime.WithinControlProfile (encProd encUnary (encProd encBits encBits)) encBits 0
      (shoupStageControlProfile k₂ s₂ c₂ d₂ Bf)
      (fun p => shoupComposeFindWith 2 2 1 3 (h p.1)
        (bitFlipTargetFinder (fun _ => 0) (fun _ => 5)) p.1 p.2.1 p.2.2) :=
    hfd 0 Bf _ (hfw 0)
  have _ : 1 ≤ c₁ ∧ 1 ≤ d₁ ∧ 1 ≤ c₂ ∧ 1 ≤ d₂ := ⟨hc₁, hd₁, hc₂, hd₂⟩
  obtain ⟨k₁', s₁', c₁', d₁', k₂', s₂', c₂', d₂', hcomb⟩ :=
    exists_withinTargetCollisionControl_shoupComposeAdversary
      (baseKeyLen := fun _ => 2) (outLen := fun _ => 2) (s := fun _ => 1) (t := fun _ => 3)
      (.const 2) (.const 2) (.const 1) (.const 3) hh h_len
  exact ⟨k₁', s₁', c₁', d₁', k₂', s₂', c₂', d₂', (Bc, Bf), hBc, hBf,
    shoupComposeControlProfile_isPolynomial hBc hBf, hcomb 0 (Bc, Bf) _ ⟨hcw 0, hfw 0⟩⟩

-- Concrete finite-control Lemma 5.7 transfer
-- (`succWithin_targetCollisionGame_shoupCompose_of_controlWithin`) with non-vacuous `< 1` regime
-- check (`dyadicSize 3 * ε ≤ 4 * (1 / 8) < 1`):
example
    {ε : ℕ → ControlTime.ControlProfile × ControlTime.ControlProfile → ℝ≥0}
    (B₀ : ControlTime.ControlProfile × ControlTime.ControlProfile)
    (hTCR : Game.SuccWithin
      (fun A n => ProbComp.eval
        (targetCollisionGame (fun _ => 2)
          (fun _ k w => BitString.listXor 2 [BitString.listRow 2 0 k, w.take 2, w.drop 2])
          (fun _ w => w.length == 3) A n))
      WithinTargetCollisionControl ε) :
    ∃ k₁ s₁ c₁ d₁ k₂ s₂ c₂ d₂ : ℕ,
      Game.SuccWithin
        (fun A n => ProbComp.eval
          (targetCollisionGame (shoupComposeKeyLen (fun _ => 2) (fun _ => 2) (fun _ => 3))
            (shoupComposeEval (fun _ => 2) (fun _ => 2) (fun _ => 1) (fun _ => 3)
              (fun _ k w => BitString.listXor 2 [BitString.listRow 2 0 k, w.take 2, w.drop 2]))
            (fun _ x => x.length == 5) A n))
        WithinTargetCollisionControl
        (fun n B => (dyadicSize 3 : ℝ≥0) *
          ε n (shoupComposeControlProfile k₁ s₁ c₁ d₁ k₂ s₂ c₂ d₂ B)) ∧
      (ε 0 (shoupComposeControlProfile k₁ s₁ c₁ d₁ k₂ s₂ c₂ d₂ B₀) ≤ 1 / 8 →
        (dyadicSize 3 : ℝ≥0) *
          ε 0 (shoupComposeControlProfile k₁ s₁ c₁ d₁ k₂ s₂ c₂ d₂ B₀) < 1) := by
  let h : ℕ → List Bool → List Bool → List Bool :=
    fun _ k w => BitString.listXor 2 [BitString.listRow 2 0 k, w.take 2, w.drop 2]
  have hh : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => h p.1 p.2.1 p.2.2)
      (encKeyedInput encBits) encBits := by
    let pid := ComputableInPolyTime.id' (encIn := encKeyedInput encBits)
    have hk := ComputableInPolyTime.bitsRowWithInput (.const 2) (.const 0) pid.snd'.fst'
    have hw1 := ComputableInPolyTime.bitsTakeWithInput pid.snd'.snd' (.const 2)
    have hw2 := ComputableInPolyTime.bitsDropWithInput pid.snd'.snd' (.const 2)
    exact ComputableInPolyTime.bitsXorWithInput (.const 2)
      (ComputableInPolyTime.cons' hk
        (ComputableInPolyTime.cons' hw1 (ComputableInPolyTime.cons' hw2 (.const []))))
  obtain ⟨k₁, s₁, c₁, d₁, k₂, s₂, c₂, d₂, hwithin⟩ :=
    succWithin_targetCollisionGame_shoupCompose_of_controlWithin
      (baseKeyLen := fun _ => 2) (outLen := fun _ => 2) (s := fun _ => 1) (t := fun _ => 3)
      (L := fun _ => 5) (.const 2) (.const 2) (.const 1) (.const 3) hh
      (fun _ _ _ _ _ => BitString.length_listXor _ _)
      (fun _ => le_rfl) (fun _ => by decide) (fun _ => by decide) hTCR
  refine ⟨k₁, s₁, c₁, d₁, k₂, s₂, c₂, d₂, hwithin, fun hε0 => ?_⟩
  have hdyad : (dyadicSize 3 : ℝ≥0) = 4 := by
    have : dyadicSize 3 = 4 := by decide
    exact_mod_cast this
  rw [hdyad]
  have hlt1 : (4 * (1 / 8 : ℝ)) < 1 := by norm_num
  exact (mul_le_mul_of_nonneg_left hε0 zero_le).trans_lt (by exact_mod_cast hlt1)

-- Asymptotic `TargetCollisionResistantOn` recovery (`targetCollisionResistantOn_of_controlWithin`,
-- `targetCollisionResistantOn_shoupCompose_of_controlWithin`) and `0`-error length-`0` bound
-- (`succWithin_targetCollisionGame_len_zero`):
example
    {baseKeyLen outLen s t L : ℕ → ℕ} {h : ℕ → List Bool → List Bool → List Bool}
    {ε : ℕ → ControlTime.ControlProfile × ControlTime.ControlProfile → ℝ≥0}
    (hbase : ComputableInPolyTime baseKeyLen encUnary encUnary)
    (hout : ComputableInPolyTime outLen encUnary encUnary)
    (hs : ComputableInPolyTime s encUnary encUnary)
    (ht : ComputableInPolyTime t encUnary encUnary)
    (hh : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => h p.1 p.2.1 p.2.2)
      (encKeyedInput encBits) encBits)
    (hs_pos : ∀ n, 1 ≤ s n) (hb_le : ∀ n, outLen n ≤ L n)
    (hL_le : ∀ n, L n ≤ outLen n + t n * s n)
    (h_len : ∀ n k w, k.length = baseKeyLen n → w.length = outLen n + s n →
      (h n k w).length = outLen n)
    (hTCR : Game.SuccWithin
      (fun A n => ProbComp.eval
        (targetCollisionGame baseKeyLen h (fun m w => w.length == outLen m + s m) A n))
      WithinTargetCollisionControl ε)
    (hneg : ∀ B : ControlTime.ControlProfile × ControlTime.ControlProfile,
      PolynomiallyBounded B.1.profile → PolynomiallyBounded B.2.profile →
      Negligible fun n => ε n B) :
    TargetCollisionResistantOn baseKeyLen h (fun m w => w.length == outLen m + s m) ∧
      TargetCollisionResistantOn (shoupComposeKeyLen baseKeyLen outLen t)
        (shoupComposeEval baseKeyLen outLen s t h) (fun m x => x.length == L m) ∧
      Game.SuccWithin
        (fun A n => ProbComp.eval
          (targetCollisionGame (shoupComposeKeyLen baseKeyLen outLen t)
            (shoupComposeEval baseKeyLen outLen s t h)
            (fun _ x => x.length == 0) A n))
        WithinTargetCollisionControl (fun _ _ => 0) :=
  ⟨targetCollisionResistantOn_of_controlWithin hTCR hneg,
    targetCollisionResistantOn_shoupCompose_of_controlWithin
      hbase hout hs ht hh hs_pos hb_le hL_le h_len hTCR hneg,
    succWithin_targetCollisionGame_len_zero WithinTargetCollisionControl
      (shoupComposeKeyLen baseKeyLen outLen t) (shoupComposeEval baseKeyLen outLen s t h)⟩

-- Sharpness & capacity refutations: overflow (`L = 6 > 2 + 3 * 1 = 5`), zero steps (`t = 0`),
-- zero shrinkage (`s = 0`), and chunk-insensitivity (`h` reading only first `2` bits of `w`):
example :
    let hXor : ℕ → List Bool → List Bool → List Bool :=
      fun _ k w => BitString.listXor 2 [BitString.listRow 2 0 k, w.take 2, w.drop 2]
    let hInsens : ℕ → List Bool → List Bool → List Bool :=
      fun _ k w => BitString.listXor 2 [BitString.listRow 2 0 k, w.take 2]
    Game.succProbability
        (ProbComp.eval
          (targetCollisionGame (shoupComposeKeyLen (fun _ => 2) (fun _ => 2) (fun _ => 3))
            (shoupComposeEval (fun _ => 2) (fun _ => 2) (fun _ => 1) (fun _ => 3) hXor)
            (fun _ x => x.length == 6)
            (bitFlipTargetFinder (fun _ => 5) (fun _ => 6)) 0)) = 1 ∧
      ¬ Game.SuccWithin
        (fun A m => ProbComp.eval
          (targetCollisionGame (shoupComposeKeyLen (fun _ => 2) (fun _ => 2) (fun _ => 3))
            (shoupComposeEval (fun _ => 2) (fun _ => 2) (fun _ => 1) (fun _ => 3) hXor)
            (fun _ x => x.length == 6) A m))
        (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) ∧
      ¬ Game.SuccWithin
        (fun A m => ProbComp.eval
          (targetCollisionGame (shoupComposeKeyLen (fun _ => 2) (fun _ => 2) (fun _ => 0))
            (shoupComposeEval (fun _ => 2) (fun _ => 2) (fun _ => 1) (fun _ => 0) hXor)
            (fun _ x => x.length == 3) A m))
        (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) ∧
      ¬ Game.SuccWithin
        (fun A m => ProbComp.eval
          (targetCollisionGame (shoupComposeKeyLen (fun _ => 2) (fun _ => 2) (fun _ => 3))
            (shoupComposeEval (fun _ => 2) (fun _ => 2) (fun _ => 0) (fun _ => 3) hXor)
            (fun _ x => x.length == 3) A m))
        (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) ∧
      ¬ TargetCollisionResistantOn
        (shoupComposeKeyLen (fun _ => 2) (fun _ => 2) (fun _ => 3))
        (shoupComposeEval (fun _ => 2) (fun _ => 2) (fun _ => 1) (fun _ => 3) hXor)
        (fun _ x => x.length == 6) ∧
      shoupComposeEval (fun _ => 2) (fun _ => 2) (fun _ => 1) (fun _ => 3) hInsens 0
        [false, false, false, false, false, false] (List.replicate 5 false) =
        shoupComposeEval (fun _ => 2) (fun _ => 2) (fun _ => 1) (fun _ => 3) hInsens 0
          [false, false, false, false, false, false]
          (List.replicate 2 false ++ true :: List.replicate 2 false) ∧
      Game.succProbability
        (ProbComp.eval
          (targetCollisionGame (shoupComposeKeyLen (fun _ => 2) (fun _ => 2) (fun _ => 3))
            (shoupComposeEval (fun _ => 2) (fun _ => 2) (fun _ => 1) (fun _ => 3) hInsens)
            (fun _ x => x.length == 5)
            (bitFlipTargetFinder (fun _ => 2) (fun _ => 5)) 0)) = 1 ∧
      ¬ Game.SuccWithin
        (fun A m => ProbComp.eval
          (targetCollisionGame (shoupComposeKeyLen (fun _ => 2) (fun _ => 2) (fun _ => 3))
            (shoupComposeEval (fun _ => 2) (fun _ => 2) (fun _ => 1) (fun _ => 3) hInsens)
            (fun _ x => x.length == 5) A m))
        (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) ∧
      ¬ TargetCollisionResistantOn
        (shoupComposeKeyLen (fun _ => 2) (fun _ => 2) (fun _ => 3))
        (shoupComposeEval (fun _ => 2) (fun _ => 2) (fun _ => 1) (fun _ => 3) hInsens)
        (fun _ x => x.length == 5) ∧
      shoupComposeEval (fun _ => 2) (fun _ => 2) (fun _ => 1) (fun _ => 3) hXor 0
        (List.replicate 6 false) (List.replicate 6 false) =
        shoupComposeEval (fun _ => 2) (fun _ => 2) (fun _ => 1) (fun _ => 3) hXor 0
          (List.replicate 6 false) (List.replicate 5 false ++ [true]) ∧
      Game.succProbability
        (ProbComp.eval
          (targetCollisionGame (fun _ => 1) (fun _ _ _ => [false]) (fun _ x => x.length == 1)
            (bitFlipTargetFinder (fun _ => 0) (fun _ => 1)) 0)) = 1 := by
  intro hXor hInsens
  have hhalf : ((1 / 2 : ℝ≥0) < 1) := by exact_mod_cast (by norm_num : (1 / 2 : ℝ) < 1)
  have hins : ∀ k w₁ w₂ : List Bool, k.length = 2 → w₁.length = 2 + 1 → w₂.length = 2 + 1 →
      w₁.take 2 = w₂.take 2 → hInsens 0 k w₁ = hInsens 0 k w₂ := fun k w₁ w₂ _ _ _ htake => by
    simp only [hInsens, htake]
  refine ⟨succProbability_targetCollisionGame_shoupCompose_overflow_eq_one (by decide),
    not_succWithin_targetCollisionGame_shoupCompose_of_overflow (n := 0) (r := ())
      trivial (by decide) hhalf,
    not_succWithin_targetCollisionGame_shoupCompose_of_zeroSteps (n := 0) (r := ())
      trivial rfl (by decide) hhalf,
    not_succWithin_targetCollisionGame_shoupCompose_of_zeroShrink (n := 0) (r := ())
      trivial rfl (by decide) hhalf,
    not_targetCollisionResistantOn_shoupCompose_of_overflow (.const 2) (.const 1) (.const 3)
      (.const 6) (Filter.Eventually.frequently (Filter.Eventually.of_forall fun _ => by decide)),
    shoupComposeEval_eq_of_chunkInsensitive (baseKeyLen := fun _ => 2) (outLen := fun _ => 2)
      (s := fun _ => 1) (t := fun _ => 3) (L := fun _ => 5)
      (by decide) (by decide) (by decide) hins,
    succProbability_targetCollisionGame_shoupCompose_chunkInsensitive_eq_one
      (by decide) (by decide) (by decide) hins,
    not_succWithin_targetCollisionGame_shoupCompose_of_chunkInsensitive (n := 0) (r := ())
      trivial (by decide) (by decide) (by decide) hins hhalf,
    not_targetCollisionResistantOn_shoupCompose_of_chunkInsensitive
      (s := fun _ => 1) (t := fun _ => 3) (.const 2) (.const 5)
      (Filter.Eventually.frequently (Filter.Eventually.of_forall fun _ =>
        ⟨by decide, by decide, by decide, hins⟩)),
    shoupComposeEval_eq_of_take_eq (baseKeyLen := fun _ => 2) (outLen := fun _ => 2)
      (s := fun _ => 1) (t := fun _ => 3) (h := hXor) (n := 0) (by decide),
    succProbability_targetCollisionGame_bitFlip_eq_one (by decide) fun _ _ => rfl⟩

end CslibFrontierTests.Crypto.ShoupCompositionConcrete
