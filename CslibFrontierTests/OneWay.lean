/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Classes.BPP
import CslibFrontier.Computability.Complexity.Classes.BPP.Reduction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Crypto.Computational.OneWay.Amplification.Concrete
import CslibFrontier.Crypto.Computational.OneWay.BPP
import CslibFrontier.Crypto.Computational.OneWay.IterateCounterexample
import CslibFrontier.Crypto.Computational.OneWay.MCSP
import CslibFrontier.Crypto.Computational.OneWay.NP
import CslibFrontier.Crypto.Computational.OneWay.Normalize
import CslibFrontier.Tactic.PPT

/-!
# Tests for one-way functions: amplification, normalization, metacomplexity, and iterates

Concrete evaluations, boundary witnesses, tactic checks (`fun_prop`, `polytime`, `ppt`), and
ordinary-module client instantiations for `OneWay.Amplification`,
`OneWay.Amplification.Concrete`, `OneWay.Normalize`, the `OneWay.{NP, BPP, MCSP}` metacomplexity
reductions, and `OneWay.IterateCounterexample` (Arora–Barak Chapter 10, Exercise 4).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.OneWay

open Cslib Cslib.BitString Cslib.Crypto Cslib.Complexity Cslib.Probability Turing.MultiTapeTM

section Amplification

open Cslib.Crypto.OneWayAmplification

example :
    parallelCore (fun _ => 2) (fun _ => 2) List.reverse 0 [true, false, false, true] =
      [false, true, true, false] := by
  decide

example :
    replaceRow 2 2 1 [true, true] [true, false, false, true] = [true, false, true, true] ∧
      plantedImage (fun _ => 2) (fun _ => 2) List.reverse 0
        1 (List.reverse [true, true]) [true, false, false, true] =
        parallelCore (fun _ => 2) (fun _ => 2) List.reverse 0 [true, false, true, true] := by
  decide

end Amplification

section Normalization

-- Use exactly the existing pair encoding; there is no second framing convention.
example (bound : ℕ) (word : List Bool) :
    BitString.padWord bound word =
      encProd encBits encBits (word, List.replicate (2 * (bound - word.length)) false) := rfl

example : BitString.padWord 0 [] = [false] ∧
    BitString.padWord 0 [true] = [true, true, false] ∧
    BitString.padWord 1 [] = [false, false, false] ∧
    BitString.padWord 1 [false] = [true, false, false] := by decide

example : BitString.padWord 0 [false] ≠ BitString.padWord 1 [] := by decide

-- Computed bounds work with either input encoding, including bounds too small for the word.
example : ComputableInPolyTime
    (fun word : List Bool => BitString.padWord (word.length - 3) word) encBits encBits := by
  fun_prop

example : ComputableInPolyTime
    (fun word : List Bool => BitString.padWord (word.length - 3) word)
    (encList encBool) encBits := by polytime

example : ComputableInPolyTime
    (fun word : List Bool => delimit word ++
      List.replicate (2 * ((word.length - 3) - word.length)) false) encBits encBits := by
  fun_prop

-- A function with genuinely variable output length acquires an output width depending only on n.
private def keepTrue (word : List Bool) : List Bool := word.filter id

example : ComputableInPolyTime (OneWayNormalization.normalize keepTrue id)
    encBits encBits := by
  fun_prop [keepTrue]

example : (OneWayNormalization.normalize keepTrue id [true, false]).length = 5 ∧
    (OneWayNormalization.normalize keepTrue id [false, false]).length = 5 := by decide

example (adversary : Inverter) (h : IsPPT encBits adversary) :
    IsPPT encBits (fun n image => adversary n (BitString.padWord (n ^ 2 + 3) image)) := by
  ppt

-- The security transfer is an inequality: wrong-length candidates may fail after normalization
-- even when they invert the original function.
example : Game.succProbability (ProbComp.eval (inversionGame
    (OneWayNormalization.normalize (fun _ => []) id) (fun _ _ => pure []) 1)) = 0 := by
  simp [inversionGame, inversionExperiment, OneWayNormalization.normalize, BitString.sampleList,
    BitString.padWord, Game.succProbability, delimit]

example : Game.succProbability (ProbComp.eval (inversionGame
    (fun _ => []) (fun _ _ => pure []) 1)) = 1 := by
  simp [inversionGame, inversionExperiment, Game.succProbability]

end Normalization

section Metacomplexity

-- The preimage-prefix problem of a concrete polynomial-time function is in `NP`.
example : preimagePrefix (fun x => x ++ x) ∈ NP encPreimagePrefix :=
  preimagePrefix_mem_NP (by fun_prop)

-- With an exact (classical) decider, search recovers the input of an injective function.
open Classical in
example (x : List Bool) :
    preimageSearch (fun p => decide (p ∈ preimagePrefix List.reverse)) (x.length, x.reverse) =
      x := by
  simpa using apply_preimageSearch (f := List.reverse)
    (D := fun p => decide (p ∈ preimagePrefix List.reverse)) (fun _ => decide_eq_true_iff.symm) x

example : preimageSearch (fun p => decide (p.2.2 <+: p.2.1 ∧ p.2.1.length = p.1))
    (3, [true, false, true]) = [true, false, true] := by decide

example : preimageSearch (fun _ => true) (2, [true, false]) = [false, false] :=
  by decide +kernel

example : ¬ OneWay id :=
  not_oneWay_of_lengthInverse Prod.snd (ComputableInPolyTime.snd _ _) fun _ => rfl

private theorem preimagePrefix_const_mem_P :
    preimagePrefix (fun _ => ([] : List Bool)) ∈ P encPreimagePrefix := by
  refine ⟨fun p => p.2.1.isEmpty && decide (p.2.2.length ≤ p.1), by fun_prop,
    fun ⟨n, y, u⟩ => ⟨fun ⟨x, hx, hux, hy⟩ => ?_, fun h => ?_⟩⟩
  · subst hy
    have hle : u.length ≤ n := (hux.length_le).trans_eq hx
    simpa using hle
  · simp only [Bool.and_eq_true, List.isEmpty_iff, decide_eq_true_eq] at h
    obtain ⟨rfl, hu⟩ := h
    refine ⟨u ++ List.replicate (n - u.length) false, ?_, List.prefix_append _ _, rfl⟩
    simp only [List.length_append, List.length_replicate]
    omega

example : ∃ inverter : Inverter, IsPPT encBits inverter ∧
    ∀ n, 1 / 2 ≤ Game.succProbability
      (ProbComp.eval (inversionGame (fun _ => ([] : List Bool)) inverter n)) :=
  exists_inverter_of_preimagePrefix_mem_BPP (P_subset_BPP preimagePrefix_const_mem_P)

example : {b : Bool | b = true} ∈ BPP encBool :=
  PolyTimeReducible.mem_BPP
    ⟨fun b => if b then (0, [], []) else (0, [true], []), ComputableInPolyTime.of_finite _,
      fun b => by cases b <;> simp [preimagePrefix]⟩
    (P_subset_BPP preimagePrefix_const_mem_P)

-- Against a deterministic oracle, `queryTable` collects the first reply bits, `false` for empty.
example : OracleComp.interpret (OracleComp.sumHandler ProbComp.unifFin
    fun request => pure (List.reverse request.2))
      (KabanetsCai.queryTable [[true, false], [], [false, true]]) = pure [false, false, true] := by
  rw [KabanetsCai.interpret_queryTable]
  rfl

example : ∃ c : ℕ, ∀ (key : List Bool) (m : ℕ), m ≤ key.length →
    Circuits.complexity Circuits.Boolean.interpretation
      (Circuits.single (KabanetsCai.restriction (fun query => key ++ query) key.length m)) ≤
        c * (3 * key.length + 2) ^ c + 2 :=
  KabanetsCai.exists_complexity_restriction_le (family := fun key query => key ++ query)
    (by fun_prop)

example :
    ((PMF.uniformOfFintype (BitString 3 → BitString 3)).map
      (KabanetsCai.restrictTable 3 2 (by norm_num))) (fun _ => false) = 1 / 16 := by
  rw [KabanetsCai.uniformOfFintype_map_restrictTable _ (by norm_num)]
  simp [PMF.uniformOfFintype_apply]

example : IsOraclePPT encBool
    (KabanetsCai.mcspDistinguisher 0 (fun x => x.2.isEmpty) 3) :=
  KabanetsCai.isOraclePPT_mcspDistinguisher 3 (by fun_prop)

-- Ordinary-module certificate clients: captured input, zero-coin schedule, zero-arity table.
example : ComputableInPolyTime
    (fun y : List Bool => (preimageSearch (fun _ => y.isEmpty) (y.length, y)).isEmpty)
    encBits encBool := by
  have hsearch : ComputableInPolyTime
      (fun y : List Bool => preimageSearch (fun _ => y.isEmpty) (y.length, y))
      encBits encBits :=
    computableInPolyTime_preimageSearch_of_input (by fun_prop) (by fun_prop)
  exact ComputableInPolyTime.bitsIsEmpty.comp hsearch

example : IsPPT encBits (randomizedPreimageSearch 0 (fun p => p.2.isEmpty)) :=
  isPPT_randomizedPreimageSearch (by fun_prop)

example : ComputableInPolyTime
    (fun y : List Bool =>
      (KabanetsCai.tableQueries y.length (KabanetsCai.tableArity 0 y.length)).length)
    encBits encUnary :=
  (ComputableInPolyTime.length_list encBits).comp
    ((KabanetsCai.computableInPolyTime_tableQueries 0).comp
      (ComputableInPolyTime.length_bits.prod ComputableInPolyTime.id'))

example : KabanetsCai.tableQueries 0 (KabanetsCai.tableArity 0 0) = [[]] :=
  by decide +kernel

end Metacomplexity

section IterateCounterexample

open Cslib.Crypto.IterateCounterexample

-- The exponent `c = 1 / 2`: some one-way function has a non-one-way `⌈√|x|⌉`-fold iterate.
example (h : ∃ g : List Bool → List Bool, OneWay g) :
    ∃ f : List Bool → List Bool, OneWay f ∧
      ¬ OneWay (fun x => f^[⌈(x.length : ℝ) ^ (1 / 2 : ℝ)⌉₊] x) := by
  obtain ⟨f, hf, -, hiter⟩ := exists_oneWay_not_oneWay_iterate_ceil_rpow h
  exact ⟨f, hf, hiter _ (by norm_num)⟩

-- The natural power `n ^ 2`, through the general count theorem.
example (h : ∃ g : List Bool → List Bool, OneWay g) :
    ∃ f : List Bool → List Bool, OneWay f ∧ ¬ OneWay (fun x => f^[x.length ^ 2] x) := by
  obtain ⟨f, hf, -, hiter⟩ := exists_oneWay_not_oneWay_iterate h
  refine ⟨f, hf, hiter (fun n => n ^ 2) (Filter.eventually_atTop.2 ⟨2, fun n hn => ?_⟩)⟩
  nlinarith

-- The explicit construction: one-way, while already its two-step iterate is not.
example {g : List Bool → List Bool} {length : ℕ → ℕ} (hg : OneWay g)
    (hlen : ∀ input, (g input).length = length input.length) :
    OneWay (collapse g) ∧ ¬ OneWay (fun x => (collapse g)^[2] x) :=
  ⟨oneWay_collapse hg,
    not_oneWay_iterate_collapse (k := fun _ => 2) hlen
      (Filter.Eventually.of_forall fun _ => le_rfl)⟩

-- Two distinct inputs of the same length, one low-zero and one not, have equal output lengths
-- and equal second images.
example {g : List Bool → List Bool} {length : ℕ → ℕ}
    (hlen : ∀ input, (g input).length = length input.length) :
    (collapse g [false, false]).length = (collapse g [true, true]).length ∧
      (collapse g)^[2] [false, false] = (collapse g)^[2] [true, true] :=
  ⟨by rw [length_collapse, length_collapse, hlen, hlen]; rfl, iterate_collapse_eq hlen 0 rfl⟩

end IterateCounterexample

section AmplificationConcrete

open Cslib.Crypto.OneWayEasyHalf
open Cslib.Crypto.OneWayAmplification
open Cslib.Probability.ControlTime
open scoped NNReal

-- Concrete evaluations, tail-control schedule closure, and `< 1` numeric regimes.
example (B : ControlProfile) (hB : PolynomiallyBounded B.profile) :
    constNilInverter 3 [true, false] = pure [] ∧
      idInverter 3 [true, false] = pure [true, false] ∧
      smallWidthBlockSolver List.reverse 2 2 (fun n => n + 1) 1 [true, false, true, false] =
        pure [false, true, false, true] ∧
      (tailControlProfile 1 2 3 4 5 6 7 8 B).profile = tailControlSteps 3 4 7 8 B.profile ∧
      PolynomiallyBounded (tailControlSteps 3 4 7 8 B.profile) ∧
      (1 / 2 : ℝ) ^ (4 + 1) + 1 / (2 * (3 : ℝ)) < 1 ∧
      (1 / 2 : ℝ≥0) ^ 4 ≤ 1 / ((4 : ℕ) + 1) ∧
      (1 / 2 : ℝ) + 1 / 2 * (1 / 2 : ℝ) < 1 := by
  refine ⟨rfl, rfl, ?_, rfl, polynomiallyBounded_tailControlSteps hB,
    by norm_num, NNReal.coe_le_coe.mp (by norm_num), by norm_num⟩
  unfold smallWidthBlockSolver
  exact congrArg pure (by decide)

-- Asymptotic recovery and concrete `OneWayEasyHalf` finite-control lifts.
example {f : List Bool → List Bool} (hf : ComputableInPolyTime f encBits encBits) :
    (∀ {ε : ℕ → ControlProfile → ℝ≥0},
      Game.SuccWithin (fun adv n => ProbComp.eval (inversionGame f adv n))
        WithinInverterControl ε →
      (∀ B, PolynomiallyBounded B.profile → Negligible (fun n => ε n B)) →
      OneWay f) ∧
      (∀ {ε : ℕ → ControlProfile → ℝ≥0},
        Game.SuccWithin (fun adv n => ProbComp.eval (inversionGame f adv n))
          WithinInverterControl ε →
        (∀ B, PolynomiallyBounded B.profile →
          ∀ᶠ n in Filter.atTop, (ε n B : ℝ) < 1 - 1 / 2) →
        WeakOneWayAt f (fun _ => 1 / 2)) ∧
      (∀ {ε : ℕ → ControlProfile → ℝ≥0},
        Game.SuccWithin (fun adv n => ProbComp.eval (inversionGame f adv n))
          WithinInverterControl ε →
        (∀ B, PolynomiallyBounded B.profile →
          ∀ᶠ n in Filter.atTop, (ε n B : ℝ) ≤ 1 - 1 / (((Polynomial.C 4).eval n : ℕ) : ℝ)) →
        WeakOneWay f ∧ (∃ F : List Bool → List Bool, OneWay F)) ∧
      (∃ k₁ s₁ c₁ d₁ k₂ s₂ c₂ d₂ : ℕ, 1 ≤ c₁ ∧ 1 ≤ d₁ ∧ 1 ≤ c₂ ∧ 1 ≤ d₂ ∧
        ∀ n B adv, WithinInverterControl (n + 1) B adv →
          WithinInverterControl n (tailControlProfile k₁ s₁ c₁ d₁ k₂ s₂ c₂ d₂ B)
            (tailInverter adv)) ∧
      (∀ {ε : ℕ → ControlProfile → ℝ≥0},
        Game.SuccWithin (fun adv n => ProbComp.eval (inversionGame f adv n))
          WithinInverterControl ε →
        (∀ B, PolynomiallyBounded B.profile → ∀ᶠ n in Filter.atTop, (ε n B : ℝ) < 1 / 2) →
        WeakOneWay (easyHalf f) ∧
          ∃ k₁ s₁ c₁ d₁ k₂ s₂ c₂ d₂ : ℕ, 1 ≤ c₁ ∧ 1 ≤ d₁ ∧ 1 ≤ c₂ ∧ 1 ≤ d₂ ∧
            ∀ n B adv, WithinInverterControl (n + 1) B adv →
              (Game.succProbability (ProbComp.eval
                (inversionGame (easyHalf f) adv (n + 1))) : ℝ) ≤
                1 / 2 + 1 / 2 * ε n (tailControlProfile k₁ s₁ c₁ d₁ k₂ s₂ c₂ d₂ B)) := by
  refine ⟨fun h1 h2 => oneWay_of_inversion_controlWithin hf h1 h2,
    fun h1 h2 => weakOneWayAt_of_inversion_controlWithin hf h1 h2,
    fun h1 h2 => ⟨weakOneWay_of_inversion_controlWithin hf (fun _ => by simp) h1 h2,
      exists_oneWay_of_weakOneWay_controlWithin hf (fun _ => by simp) h1 h2⟩,
    exists_withinControlProfile_tailInverter,
    fun h1 h2 => ⟨easyHalf_weakOneWay_of_controlWithin hf h1 h2,
      easyHalf_succWithin_of_controlWithin h1⟩⟩

-- Direct-product finite-control concrete bounds, `< 1` threshold specialization, and `OneWay`.
example {f : List Bool → List Bool} {outLen : ℕ → ℕ}
    (hf : ComputableInPolyTime f encBits encBits)
    (houtLen : ComputableInPolyTime outLen encUnary encUnary)
    (hlen : ∀ x, (f x).length = outLen x.length)
    {εWeak : ℕ → ControlProfile → ℝ≥0}
    (hweak : Game.SuccWithin (fun inv N => ProbComp.eval (inversionGame f inv N))
      WithinInverterControl εWeak)
    (A : Inverter) (hA : IsPPT encBits A) :
    (∃ (inv : Inverter) (B : ControlProfile),
        PolynomiallyBounded B.profile ∧ (∀ N, WithinInverterControl N B inv) ∧
        ((Game.succProbability (ProbComp.eval (inversionGame f inv 5)) : ℝ) <
            1 - 1 / ((2 : ℕ) : ℝ) →
          (Game.succProbability (ProbComp.eval
            (OneWayReindex.familyInversionGame
              (fun n => (2 * 2 * (n + 1)) * (n + 1))
              (parallelCore (fun n => 2 * 2 * (n + 1)) (fun n => n + 1) f) A 4)) : ℝ) ≤
            (1 / 2 : ℝ) ^ 5 + 1 / (2 * ((5 : ℕ) : ℝ)))) ∧
      (∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
        ((εWeak 5 B : ℝ) < 1 - 1 / ((2 : ℕ) : ℝ) →
          (Game.succProbability (ProbComp.eval
            (OneWayReindex.familyInversionGame
              (fun n => (2 * 2 * (n + 1)) * (n + 1))
              (parallelCore (fun n => 2 * 2 * (n + 1)) (fun n => n + 1) f) A 4)) : ℝ) ≤
            1 / ((5 : ℕ) : ℝ))) ∧
      (∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
        ∀ {M : ℕ}, 2 * 2 * 1 * 1 ≤ M →
          let n := GeneratorReindex.parameter (fun n => 2 * 2 * (n + 1) * (n + 1)) M
          (εWeak (n + 1) B : ℝ) < 1 - 1 / ((2 : ℕ) : ℝ) →
          (Game.succProbability (ProbComp.eval
            (inversionGame (OneWayReindex.reindex (fun n => 2 * 2 * (n + 1) * (n + 1))
              (parallelCore (fun n => 2 * 2 * (n + 1)) (fun n => n + 1) f)) A M)) : ℝ) ≤
            (1 / 2 : ℝ) ^ (n + 1) + 1 / (2 * ((n + 1 : ℕ) : ℝ))) := by
  have hq_pt : ComputableInPolyTime (fun _ : ℕ => 2) encUnary encUnary := by fun_prop
  have hp_pt : ComputableInPolyTime (fun n : ℕ => n + 1) encUnary encUnary := by fun_prop
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨inv, B, hB, hw, hbd⟩ := exists_controlProfile_amplificationInverter
      hf houtLen hlen hq_pt (fun _ => by decide) hp_pt (fun n => Nat.succ_pos n) A hA
    refine ⟨inv, B, hB, hw, fun hlt => ?_⟩
    exact hbd 4 hlt
  · obtain ⟨B, hB, hbd⟩ := exists_controlProfile_familyInversion_parallelCore_inv_le
      hf houtLen hlen hq_pt (fun _ => by decide) hp_pt (fun n => Nat.succ_pos n) hweak A hA
    exact ⟨B, hB, fun hlt => hbd 4 hlt (by norm_num)⟩
  · exact exists_controlProfile_inversionGame_reindex_parallelCore_le
      hf houtLen hlen hq_pt (fun _ => by decide) hp_pt (fun n => Nat.succ_pos n) hweak A hA

-- Client instantiation for `familyInversion_negligible_of_controlWithin`,
-- `exists_controlProfile_familyInversion_parallelCore_le`, and
-- `oneWay_reindex_parallelCore_of_controlWithin`.
example {f : List Bool → List Bool} {outLen : ℕ → ℕ}
    (hf : ComputableInPolyTime f encBits encBits)
    (houtLen : ComputableInPolyTime outLen encUnary encUnary)
    (hlen : ∀ x, (f x).length = outLen x.length)
    {k w m : ℕ → ℕ} {εFam : ℕ → ControlProfile → ℝ≥0}
    (hfam : Game.SuccWithin (fun adv n =>
        ProbComp.eval (OneWayReindex.familyInversionGame m (parallelCore k w f) adv n))
      WithinInverterControl εFam)
    (htend : ∀ B : ControlProfile, PolynomiallyBounded B.profile →
      Negligible (fun n => εFam n B))
    {εWeak : ℕ → ControlProfile → ℝ≥0}
    (hweak : Game.SuccWithin (fun inv N => ProbComp.eval (inversionGame f inv N))
      WithinInverterControl εWeak)
    (hlt : ∀ B : ControlProfile, PolynomiallyBounded B.profile →
      ∀ᶠ N in Filter.atTop, (εWeak N B : ℝ) < 1 - 1 / (((Polynomial.C 2).eval N : ℕ) : ℝ))
    (A : Inverter) (hA : IsPPT encBits A) :
    Negligible (fun n => Game.succProbability (ProbComp.eval
        (OneWayReindex.familyInversionGame m (parallelCore k w f) A n))) ∧
      (∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
        ((εWeak 5 B : ℝ) < 1 - 1 / ((2 : ℕ) : ℝ) →
          (Game.succProbability (ProbComp.eval
            (OneWayReindex.familyInversionGame
              (fun n => (2 * 2 * (n + 1)) * (n + 1))
              (parallelCore (fun n => 2 * 2 * (n + 1)) (fun n => n + 1) f) A 4)) : ℝ) ≤
            (1 / 2 : ℝ) ^ 5 + 1 / (2 * ((5 : ℕ) : ℝ)))) ∧
      OneWay (OneWayReindex.reindex
        (fun n => (2 * (Polynomial.C 2).eval (n + 1) * (n + 1)) * (n + 1))
        (parallelCore (fun n => 2 * (Polynomial.C 2).eval (n + 1) * (n + 1))
          (fun n => n + 1) f)) := by
  have hq₀ : ComputableInPolyTime (fun _ : ℕ => 2) encUnary encUnary := by fun_prop
  have hp₀ : ComputableInPolyTime (fun n : ℕ => n + 1) encUnary encUnary := by fun_prop
  refine ⟨familyInversion_negligible_of_controlWithin hfam htend A hA, ?_,
    oneWay_reindex_parallelCore_of_controlWithin hf houtLen hlen
      (fun _ => by simp) hweak hlt⟩
  obtain ⟨B, hB, hbd⟩ := exists_controlProfile_familyInversion_parallelCore_le
    hf houtLen hlen hq₀ (fun _ => by decide) hp₀ (fun n => Nat.succ_pos n) hweak A hA
  exact ⟨B, hB, fun hlt0 => hbd 4 hlt0⟩

-- Zero-block (`k n = 0`) and zero-width (`w n = 0`) exact collapses and concrete refutations.
example :
    Game.succProbability (ProbComp.eval
      (OneWayReindex.familyInversionGame (fun idx => idx + 1)
        (parallelCore (fun _ => 0) (fun idx => idx + 1) List.reverse) constNilInverter 2)) = 1 ∧
      ¬ Game.SuccWithin
          (fun adv idx => ProbComp.eval
            (OneWayReindex.familyInversionGame (fun idx => idx + 1)
              (parallelCore (fun _ => 0) (fun idx => idx + 1) List.reverse) adv idx))
          WithinInverterControl (fun _ _ => (1 / 2 : ℝ≥0)) ∧
      Game.succProbability (ProbComp.eval
        (OneWayReindex.familyInversionGame (fun idx => (idx + 1) * 0)
          (parallelCore (fun idx => idx + 1) (fun _ => 0) List.reverse) constNilInverter 2)) = 1 ∧
      ¬ Game.SuccWithin
          (fun adv idx => ProbComp.eval
            (OneWayReindex.familyInversionGame (fun idx => (idx + 1) * 0)
              (parallelCore (fun idx => idx + 1) (fun _ => 0) List.reverse) adv idx))
          WithinInverterControl (fun _ _ => (1 / 2 : ℝ≥0)) := by
  obtain ⟨Bnil, _, hBnil⟩ := exists_withinControlProfile_of_isPPTOn isPPT_constNilInverter.on
  have hhalf : (1 / 2 : ℝ≥0) < 1 := NNReal.coe_lt_coe.mp (by norm_num)
  exact ⟨succProbability_familyInversion_parallelCore_k_zero_eq_one List.reverse rfl,
    not_familyInversion_parallelCore_k_zero_succWithin List.reverse
      WithinInverterControl (fun _ _ => (1 / 2 : ℝ≥0)) rfl (hBnil 2) hhalf,
    succProbability_familyInversion_parallelCore_w_zero_eq_one List.reverse rfl,
    not_familyInversion_parallelCore_w_zero_succWithin List.reverse
      WithinInverterControl (fun _ _ => (1 / 2 : ℝ≥0)) rfl (hBnil 2) hhalf⟩

-- Constant-width (`w n = 2`) concrete and asymptotic collapses via `smallWidthBlockSolver`.
example :
    Game.succProbability (ProbComp.eval
      (OneWayReindex.familyInversionGame (fun idx => (idx + 1) * 2)
        (parallelCore (fun idx => idx + 1) (fun _ => 2) List.reverse)
        (smallWidthBlockSolver List.reverse 2 2 (fun idx => idx + 1)) 1)) = 1 ∧
      ¬ Game.SuccWithin
          (fun adv idx => ProbComp.eval
            (OneWayReindex.familyInversionGame (fun idx => (idx + 1) * 2)
              (parallelCore (fun idx => idx + 1) (fun _ => 2) List.reverse) adv idx))
          WithinInverterControl (fun _ _ => (1 / 2 : ℝ≥0)) ∧
      ¬ (∀ adv : Inverter, IsPPT encBits adv →
        Negligible (fun n => Game.succProbability (ProbComp.eval
          (OneWayReindex.familyInversionGame (fun idx => (idx + 1) * 2)
            (parallelCore (fun idx => idx + 1) (fun _ => 2) List.reverse) adv n)))) := by
  have hrev_pt : ComputableInPolyTime List.reverse encBits encBits := by polytime
  have hk_pt : ComputableInPolyTime (fun idx : ℕ => idx + 1) encUnary encUnary := by fun_prop
  have hsw_ppt := isPPT_smallWidthBlockSolver 2 2 hrev_pt hk_pt
  obtain ⟨Bsw, _, hBsw⟩ := exists_withinControlProfile_of_isPPTOn hsw_ppt.on
  have hlen_rev : ∀ x : List Bool, (List.reverse x).length = id x.length :=
    fun _ => List.length_reverse
  exact ⟨succProbability_familyInversion_parallelCore_constWidth_eq_one
      (outLen := id) (k := fun idx => idx + 1) 2 1 hlen_rev,
    not_familyInversion_parallelCore_constWidth_succWithin
      (f := List.reverse) (outLen := id) (k := fun idx => idx + 1) 2 hlen_rev
      WithinInverterControl (fun _ _ => (1 / 2 : ℝ≥0)) (hBsw 1)
      (NNReal.coe_lt_coe.mp (by norm_num)),
    not_negligible_familyInversion_parallelCore_constWidth
      (outLen := id) (k := fun idx => idx + 1) 2 hrev_pt hk_pt hlen_rev⟩

-- Constant block-count `easyHalf` separations (`K = 1` and `K = 2`) and unbounded separation.
example :
    (2 : ℝ≥0)⁻¹ ≤ Game.succProbability (ProbComp.eval
      (OneWayReindex.familyInversionGame (fun idx => 1 * (idx + 1))
        (parallelCore (fun _ => 1) (fun idx => idx + 1) (OneWayEasyHalf.easyHalf List.reverse))
        idInverter 2)) ∧
      ¬ Game.SuccWithin
          (fun adv idx => ProbComp.eval
            (OneWayReindex.familyInversionGame (fun idx => 1 * (idx + 1))
              (parallelCore (fun _ => 1) (fun idx => idx + 1)
                (OneWayEasyHalf.easyHalf List.reverse))
              adv idx))
          WithinInverterControl (fun _ _ => (1 / 4 : ℝ≥0)) ∧
      ((2 : ℝ≥0)⁻¹) ^ 2 ≤ Game.succProbability (ProbComp.eval
        (OneWayReindex.familyInversionGame (fun idx => 2 * (idx + 1))
          (parallelCore (fun _ => 2) (fun idx => idx + 1) (OneWayEasyHalf.easyHalf List.reverse))
          idInverter 2)) ∧
      ¬ Game.SuccWithin
          (fun adv idx => ProbComp.eval
            (OneWayReindex.familyInversionGame (fun idx => 2 * (idx + 1))
              (parallelCore (fun _ => 2) (fun idx => idx + 1)
                (OneWayEasyHalf.easyHalf List.reverse))
              adv idx))
          WithinInverterControl (fun _ _ => (1 / 8 : ℝ≥0)) ∧
      ¬ (∀ adv : Inverter, IsPPT encBits adv →
        Negligible (fun n => Game.succProbability (ProbComp.eval
          (OneWayReindex.familyInversionGame (fun idx => 2 * (idx + 1))
            (parallelCore (fun _ => 2) (fun idx => idx + 1)
              (OneWayEasyHalf.easyHalf List.reverse))
            adv n)))) ∧
      Game.succProbability (ProbComp.eval
        (OneWayReindex.familyInversionGame (fun idx => idx + 1)
          (parallelCore (fun _ => 1) (fun idx => idx + 1) List.reverse)
          (unboundedBlockPreimageInverter (fun idx => idx + 1)
            (parallelCore (fun _ => 1) (fun idx => idx + 1) List.reverse)) 2)) = 1 ∧
      ¬ Game.SuccWithin
          (fun adv idx => ProbComp.eval
            (OneWayReindex.familyInversionGame (fun idx => idx + 1)
              (parallelCore (fun _ => 1) (fun idx => idx + 1) List.reverse) adv idx))
          (fun (_ : ℕ) (_ : Unit) (_ : Inverter) => True) (fun _ _ => (1 / 2 : ℝ≥0)) := by
  obtain ⟨Bid, _, hBid⟩ := exists_withinControlProfile_of_isPPTOn isPPT_idInverter.on
  refine ⟨inv_two_le_succProbability_familyInversion_parallelCore_one_easyHalf List.reverse 2,
    not_familyInversion_parallelCore_one_easyHalf_succWithin List.reverse
      WithinInverterControl (fun _ _ => (1 / 4 : ℝ≥0)) (hBid 2)
      (NNReal.coe_lt_coe.mp (by norm_num)),
    inv_two_pow_le_succProbability_familyInversion_parallelCore_constBlocks_easyHalf
      2 List.reverse 2,
    not_familyInversion_parallelCore_constBlocks_easyHalf_succWithin 2 List.reverse
      WithinInverterControl (fun _ _ => (1 / 8 : ℝ≥0)) (hBid 2)
      (NNReal.coe_lt_coe.mp (by norm_num)),
    not_negligible_familyInversion_parallelCore_constBlocks_easyHalf 2 List.reverse,
    succProbability_familyInversion_unbounded_eq_one (fun idx => idx + 1)
      (parallelCore (fun _ => 1) (fun idx => idx + 1) List.reverse) 2,
    not_familyInversion_succWithin_of_unbounded (fun idx => idx + 1)
      (parallelCore (fun _ => 1) (fun idx => idx + 1) List.reverse)
      (fun (_ : ℕ) (_ : Unit) (_ : Inverter) => True)
      (fun _ _ => (1 / 2 : ℝ≥0)) (n := 0) (r := ()) trivial (NNReal.coe_lt_coe.mp (by norm_num))⟩

end AmplificationConcrete

end CslibFrontierTests.OneWay
