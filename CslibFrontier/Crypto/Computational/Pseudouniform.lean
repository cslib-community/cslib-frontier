/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.GoldreichLevin.HardCore
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.PPT

/-!
# Pseudouniform Functions and Equivalence with Pseudorandom Generators

A length-preserving polynomial-time computable function `g` is *pseudouniform* if its output on a
uniform `n`-bit seed is computationally indistinguishable from the uniform distribution on `n`-bit
strings.

This module establishes the equivalence between pseudouniform one-way functions and pseudorandom
generators in the uniform Turing-machine model:
* Combining a pseudouniform one-way function with the Goldreich–Levin hard-core predicate yields a
  pseudorandom generator stretching `n` bits to `n + 1` bits (`prg_of_pseudouniform_oneWay`).
* Truncating any pseudorandom generator to its first `n` output bits yields a function that is both
  pseudouniform and one-way (`truncation_pseudouniform_and_oneWay`).

## Main definitions

* `Cslib.Crypto.Pseudouniform`: length-preserving polynomial-time function
  whose output ensemble is computationally indistinguishable from uniform.
* `Cslib.Crypto.padDistinguisher`: Goldreich–Levin padding distinguisher for `hardCoreIdeal`.
* `Cslib.Crypto.truncPRG`: truncation of a bitstring function to the length
  of its input seed.
* `Cslib.Crypto.truncPrefixDistinguisher`: prefix-slicing distinguisher lifting `truncPRG` tests.
* `Cslib.Crypto.allFalseDist`: deterministic PPT distinguisher accepting zero-bit words.

## Main results

* `Cslib.Crypto.isPPT_padDistinguisher`,
  `Cslib.Crypto.advantage_hardCoreIdeal_padded_eq`: PPT preservation and exact concrete
  advantage identity between `hardCoreIdeal (paddedFunction g)` and uniform strings.
* `Cslib.Crypto.prg_of_pseudouniform_oneWay`: every pseudouniform one-way
  function yields a pseudorandom generator via the Goldreich–Levin construction.
* `Cslib.Crypto.isPPT_truncPrefixDistinguisher`,
  `Cslib.Crypto.advantage_prg_truncPRG_eq`: PPT preservation and exact advantage preservation
  for `truncPRG`.
* `Cslib.Crypto.truncation_pseudouniform_and_oneWay`: truncating a
  pseudorandom generator to its input length produces a pseudouniform one-way function.
* `Cslib.Crypto.isPPT_allFalseDist`, `Cslib.Crypto.advantage_prg_allFalseDist_eq`,
  `Cslib.Crypto.Pseudouniform.not_constFalse`: certified PPT all-zero bias break and concrete
  separation showing constant-zero maps are not `Pseudouniform`.
-/

public section

namespace Cslib.Crypto

open Cslib Cslib.BitString Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal NNReal

/-- A length-preserving polynomial-time computable function `g : List Bool → List Bool` is
pseudouniform if its output on a uniform `n`-bit seed is computationally indistinguishable from
the uniform distribution on `n`-bit strings.

This definition is novel to this library as a standalone named assumption: it isolates the
zero-stretch case (`|g(v)| = |v|`) of a standard pseudorandom generator. It is strictly weaker
than `PseudorandomGenerator` and does not imply `OneWay` (indeed, `id` and every
`OneWayPermutation` are unconditionally `Pseudouniform`, as is truncating any PRG via
`truncation_pseudouniform_and_oneWay`). Conjoined with `OneWay`, it yields a one-bit-stretch PRG
via the Goldreich–Levin hard-core bit (`prg_of_pseudouniform_oneWay`), so the notion is plausible
whenever one-way permutations or pseudorandom generators exist. -/
structure Pseudouniform (g : List Bool → List Bool) : Prop where
  /-- Deterministic polynomial-time computability. -/
  polyTime : ComputableInPolyTime g encBits encBits
  /-- Length preservation `|g(v)| = |v|`. -/
  length_eq : ∀ v : List Bool, (g v).length = v.length
  /-- Computational indistinguishability from uniform. -/
  secure : ComputationallyIndistinguishable (generatorEnsemble g) BitString.uniformList

/-- Auxiliary distinguisher for the Goldreich–Levin reduction: given `u` of length `k`, samples `z`
of length `k + spare` and a fair bit `b`, and runs `adversary` on `u ++ z ++ [b]`. -/
noncomputable def padDistinguisher (adversary : Distinguisher) (spare : ℕ) :
    Distinguisher :=
  fun k u => do
    let z ← BitString.sampleList (k + spare)
    let b ← BitString.sampleList 1
    adversary (2 * k + spare) (u ++ z ++ b)

/-- `padDistinguisher` preserves uniform strict PPT admissibility. -/
@[program_certificate]
theorem isPPT_padDistinguisher {adversary : Distinguisher}
    (ha : IsPPT encBool adversary) (spare : ℕ) :
    IsPPT encBool (padDistinguisher adversary spare) := by
  unfold padDistinguisher
  ppt

private theorem eval_distinguishing_padDistinguisher (g : List Bool → List Bool)
    (adversary : Distinguisher) (k spare : ℕ) (hspare : spare ≤ 1) :
    distinguishingGame (hardCoreIdeal (GoldreichLevin.paddedFunction g) (2 * k + spare))
        (adversary (2 * k + spare)) =
      distinguishingGame (generatorEnsemble g k) (padDistinguisher adversary spare k) ∧
    distinguishingGame (BitString.uniformList (2 * k + spare + 1))
        (adversary (2 * k + spare)) =
      distinguishingGame (BitString.uniformList k) (padDistinguisher adversary spare k) := by
  have hdiv : (2 * k + spare) / 2 = k := by omega
  have hsub : 2 * k + spare - k = k + spare := by omega
  have hbit : (BitString.uniformList 1) = (PMF.uniformOfFintype Bool).map (fun b => [b]) := by
    rw [BitString.uniformList_succ, BitString.uniformList_zero]
    simp [PMF.map, Function.comp_def]
  constructor
  · simp only [distinguishingGame_eq_bind, hardCoreIdeal, generatorEnsemble, padDistinguisher,
      ProbComp.eval_bind, BitString.eval_sampleList, hbit, PMF.monad_bind_eq_bind]
    rw [show 2 * k + spare = k + (k + spare) by omega, BitString.uniformList_add]
    simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]
    refine PMF.bind_congr_on_support _ _ _ fun v hv => ?_
    refine PMF.bind_congr_on_support _ _ _ fun z hz => ?_
    have hvl := BitString.length_of_mem_support_uniformList hv
    have hzl := BitString.length_of_mem_support_uniformList hz
    have hpad : GoldreichLevin.paddedFunction g (v ++ z) = g v ++ z := by
      simp only [GoldreichLevin.paddedFunction, List.length_append, hvl, hzl]
      rw [show (k + (k + spare)) / 2 = k by omega, List.take_left' hvl, List.drop_left' hvl]
    simp only [hpad]
  · simp only [distinguishingGame_eq_bind, padDistinguisher, ProbComp.eval_bind,
      BitString.eval_sampleList, hbit, PMF.monad_bind_eq_bind]
    rw [BitString.uniformList_snoc, show 2 * k + spare = k + (k + spare) by omega,
      BitString.uniformList_add]
    simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]

/-- Exact concrete advantage identity between the Goldreich–Levin `hardCoreIdeal` hybrid and
`BitString.uniformList (n + 1)` at length `n`, equating the distinguishing advantage of
`adversary n` to that of `padDistinguisher adversary (n % 2)` at `(n / 2)`. -/
theorem advantage_hardCoreIdeal_padded_eq (g : List Bool → List Bool)
    (adversary : Distinguisher) (n : ℕ) :
    Game.advantage
        (distinguishingGame (hardCoreIdeal (GoldreichLevin.paddedFunction g) n) (adversary n))
        (distinguishingGame (BitString.uniformList (n + 1)) (adversary n)) =
      Game.advantage
        (distinguishingGame (generatorEnsemble g (n / 2))
          (padDistinguisher adversary (n % 2) (n / 2)))
        (distinguishingGame (BitString.uniformList (n / 2))
          (padDistinguisher adversary (n % 2) (n / 2))) := by
  obtain ⟨heqR, heqI⟩ :=
    eval_distinguishing_padDistinguisher g adversary (n / 2) (n % 2) (by omega)
  have hn : 2 * (n / 2) + n % 2 = n := by omega
  rw [hn] at heqR heqI
  rw [heqR, heqI]

/-- Intermediate step for Goldreich–Levin PRG construction: if `g` is both pseudouniform and a
one-way function, then `h(v, z) = (g(v), z, ⊕_i v_i z_i)` (`GoldreichLevin.generator g`) is a
pseudorandom generator with one-bit stretch. -/
theorem prg_of_pseudouniform_oneWay {g : List Bool → List Bool}
    (hPU : Pseudouniform g) (hOW : OneWay g) :
    PseudorandomGenerator (GoldreichLevin.generator g) (fun n => n + 1) := by
  have hHC : HardCore (GoldreichLevin.paddedFunction g) GoldreichLevin.paddedPredicate :=
    GoldreichLevin.padded_hardCore hOW
  have h1 : ComputationallyIndistinguishable
      (generatorEnsemble (GoldreichLevin.generator g))
      (hardCoreIdeal (GoldreichLevin.paddedFunction g)) := hHC.indistinguishable
  have h2 : ComputationallyIndistinguishable
      (hardCoreIdeal (GoldreichLevin.paddedFunction g))
      (fun n => BitString.uniformList (n + 1)) := by
    intro adversary ha
    have hneg0 := hPU.secure (padDistinguisher adversary 0) (isPPT_padDistinguisher ha 0)
    have hneg1 := hPU.secure (padDistinguisher adversary 1) (isPPT_padDistinguisher ha 1)
    refine negligible_of_le ((hneg0.add hneg1).div_const two_pos) fun n => ?_
    dsimp only
    rw [advantage_hardCoreIdeal_padded_eq g adversary n]
    rcases Nat.mod_two_eq_zero_or_one n with hmod | hmod
    · rw [hmod]
      exact le_add_of_nonneg_right zero_le
    · rw [hmod]
      exact le_add_of_nonneg_left zero_le
  have hpoly : ComputableInPolyTime (GoldreichLevin.generator g) encBits encBits := by
    unfold GoldreichLevin.generator
    have h1 := GoldreichLevin.polyTime_paddedFunction hPU.polyTime
    have h2 := GoldreichLevin.polyTime_paddedPredicate
    have h3 : ComputableInPolyTime (fun seed => [GoldreichLevin.paddedPredicate seed])
        encBits encBits :=
      ComputableInPolyTime.bitsCons h2 (ComputableInPolyTime.const [])
    exact ComputableInPolyTime.bitsAppend h1 h3
  have hlen : ∀ seed, (GoldreichLevin.generator g seed).length = seed.length + 1 := by
    intro seed
    simp [GoldreichLevin.generator, GoldreichLevin.paddedFunction_length hPU.length_eq]
  exact PseudorandomGenerator.of_indistinguishable hpoly hlen Nat.lt_succ_self (h1.trans h2)

/-- Truncation of a bitstring function `g` to the first `|v|` bits of its output. -/
@[expose] def truncPRG (g : List Bool → List Bool) (v : List Bool) : List Bool :=
  (g v).take v.length

/-- Length preservation of `truncPRG` for an expanding generator. -/
theorem truncPRG_length {g : List Bool → List Bool} {length : ℕ → ℕ}
    (hlen : ∀ v, (g v).length = length v.length) (hstretch : ∀ n, n < length n)
    (v : List Bool) :
    (truncPRG g v).length = v.length := by
  simp only [truncPRG, List.length_take, hlen]
  exact Nat.min_eq_left (Nat.le_of_lt (hstretch v.length))

/-- Truncation is polynomial-time computable whenever `g` is. -/
theorem polyTime_truncPRG {g : List Bool → List Bool}
    (hg : ComputableInPolyTime g encBits encBits) :
    ComputableInPolyTime (truncPRG g) encBits encBits := by
  unfold truncPRG
  exact hg.bitsTakeWithInput ComputableInPolyTime.length_bits

/-- Distinguisher lifting a `truncPRG` test to the full generator by reading only the first `n`
bits of the challenge word. -/
noncomputable def truncPrefixDistinguisher (adversary : Distinguisher) : Distinguisher :=
  fun n word => adversary n (word.take n)

/-- Slicing the `n`-bit prefix preserves uniform strict PPT admissibility. -/
@[program_certificate]
theorem isPPT_truncPrefixDistinguisher {adversary : Distinguisher}
    (ha : IsPPT encBool adversary) :
    IsPPT encBool (truncPrefixDistinguisher adversary) := by
  unfold truncPrefixDistinguisher
  ppt

/-- Running `adversary` in the real game of `truncPRG g` has the exact same law as running
`truncPrefixDistinguisher adversary` in the real game of `g`. -/
theorem eval_prgRealGame_truncPRG (g : List Bool → List Bool) (adversary : Distinguisher)
    (n : ℕ) :
    ProbComp.eval (prgRealGame (truncPRG g) adversary n) =
      ProbComp.eval (prgRealGame g (truncPrefixDistinguisher adversary) n) := by
  simp only [prgRealGame, truncPrefixDistinguisher, ProbComp.eval_bind, BitString.eval_sampleList]
  refine PMF.bind_congr_on_support _ _ _ fun v hv => ?_
  rw [truncPRG, BitString.length_of_mem_support_uniformList hv]

/-- Whenever `n ≤ length n`, running `adversary` on uniform `n`-bit words has the same law as
running `truncPrefixDistinguisher adversary` on uniform `length n`-bit words. -/
theorem eval_prgIdealGame_id_truncPrefix (length : ℕ → ℕ) (adversary : Distinguisher) {n : ℕ}
    (hle : n ≤ length n) :
    ProbComp.eval (prgIdealGame id adversary n) =
      ProbComp.eval (prgIdealGame length (truncPrefixDistinguisher adversary) n) := by
  simp only [eval_prgIdealGame, distinguishingGame_eq_bind, id_eq, ← BitString.uniformList_take hle,
    PMF.monad_bind_eq_bind, PMF.bind_map]
  rfl

/-- Concrete distinguishing advantage is preserved identically (factor `1`, error `0`) when moving
between `(truncPRG g, id)` and `(g, length)` via `truncPrefixDistinguisher`. -/
theorem advantage_prg_truncPRG_eq (g : List Bool → List Bool) (length : ℕ → ℕ)
    (adversary : Distinguisher) {n : ℕ} (hle : n ≤ length n) :
    Game.advantage (ProbComp.eval (prgRealGame (truncPRG g) adversary n))
        (ProbComp.eval (prgIdealGame id adversary n)) =
      Game.advantage (ProbComp.eval (prgRealGame g (truncPrefixDistinguisher adversary) n))
        (ProbComp.eval (prgIdealGame length (truncPrefixDistinguisher adversary) n)) := by
  rw [eval_prgRealGame_truncPRG, eval_prgIdealGame_id_truncPrefix length adversary hle]

/-- First distinguisher for the truncation one-wayness proof: runs inverter `A` on the first `n`
bits and checks whether `truncPRG g` maps the candidate back to those `n` bits. -/
private noncomputable def truncDistinguisher1 (g : List Bool → List Bool)
    (A : Inverter) : Distinguisher :=
  fun n w => do
    let cand ← A n (w.take n)
    return truncPRG g cand == w.take n

/-- Second distinguisher for the truncation one-wayness proof: runs inverter `A` on the first `n`
bits and checks whether the candidate has length `n` and matches the first `n + 1` bits of `w`.
-/
private noncomputable def truncDistinguisher2 (g : List Bool → List Bool)
    (A : Inverter) : Distinguisher :=
  fun n w => do
    let cand ← A n (w.take n)
    return decide (cand.length = n) && ((g cand).take (n + 1) == w.take (n + 1))

@[program_certificate]
private theorem isPPT_truncDistinguisher1 {g : List Bool → List Bool} {A : Inverter}
    (hg : ComputableInPolyTime g encBits encBits) (hA : IsPPT encBits A) :
    IsPPT encBool (truncDistinguisher1 g A) := by
  have htr : ComputableInPolyTime (truncPRG g) encBits encBits := polyTime_truncPRG hg
  unfold truncDistinguisher1
  ppt

@[program_certificate]
private theorem isPPT_truncDistinguisher2 {g : List Bool → List Bool} {A : Inverter}
    (hg : ComputableInPolyTime g encBits encBits) (hA : IsPPT encBits A) :
    IsPPT encBool (truncDistinguisher2 g A) := by
  unfold truncDistinguisher2
  ppt

/-- `uniformList n` gives each word of length `n` probability `2⁻ⁿ` and every other word `0`. -/
private theorem uniformList_apply (n : ℕ) (word : List Bool) :
    BitString.uniformList n word = if word.length = n then (2 ^ n)⁻¹ else 0 := by
  split_ifs with h
  · subst h
    rw [BitString.uniformList, PMF.map_apply, tsum_eq_single word.get]
    · simp [PMF.uniformOfFintype_apply]
    · intro r hr
      simp only [ite_eq_right_iff]
      exact fun h => absurd (List.ofFn_injective (by rw [← h, List.ofFn_get])) hr
  · exact PMF.apply_eq_zero_iff _ _ |>.2 fun hw =>
      h (BitString.length_of_mem_support_uniformList hw)

/-- A distinguisher that reads only the first `k ≤ length n` bits of its word plays the ideal game
on a uniform `k`-bit word. -/
private theorem eval_prgIdealGame_of_take {length : ℕ → ℕ} {adversary : Distinguisher}
    {n k : ℕ} (hk : k ≤ length n) (hread : ∀ w, adversary n (w.take k) = adversary n w) :
    ProbComp.eval (prgIdealGame length adversary n) =
      (BitString.uniformList k).bind fun w => ProbComp.eval (adversary n w) := by
  rw [eval_prgIdealGame, distinguishingGame_eq_bind, PMF.monad_bind_eq_bind,
    ← BitString.uniformList_take hk, PMF.bind_map]
  simp only [Function.comp_def, hread]

/-- Exact probability bound linking `inversionGame (truncPRG g) A n` with the two distinguishers
`truncDistinguisher1` and `truncDistinguisher2`: `invProb ≤ adv(D₁) + 2 · adv(D₂)`. -/
private theorem invProb_le_adv_truncDistinguishers {g : List Bool → List Bool}
    {length : ℕ → ℕ} (hlen : ∀ v, (g v).length = length v.length)
    (hstretch : ∀ n, n < length n) (A : Inverter) (n : ℕ) :
    (Game.succProbability (ProbComp.eval (inversionGame (truncPRG g) A n)) : ℝ) ≤
      (Game.advantage (ProbComp.eval (prgRealGame g (truncDistinguisher1 g A) n))
        (ProbComp.eval (prgIdealGame length (truncDistinguisher1 g A) n)) : ℝ) +
      2 * (Game.advantage (ProbComp.eval (prgRealGame g (truncDistinguisher2 g A) n))
        (ProbComp.eval (prgIdealGame length (truncDistinguisher2 g A) n)) : ℝ) := by
  -- On a real word `D₁` is exactly the inversion game.
  have hr1 : ProbComp.eval (prgRealGame g (truncDistinguisher1 g A) n) =
      ProbComp.eval (inversionGame (truncPRG g) A n) := by
    simp only [prgRealGame, inversionGame, inversionExperiment, truncDistinguisher1,
      ProbComp.eval_bind, BitString.eval_sampleList, ProbComp.eval_pure]
    refine PMF.bind_congr_on_support _ _ _ fun v hv => ?_
    simp [truncPRG, BitString.length_of_mem_support_uniformList hv]
  -- On a uniform word `D₁` asks `A` to invert a uniform `n`-bit word.
  have hi1 : ProbComp.eval (prgIdealGame length (truncDistinguisher1 g A) n) =
      (BitString.uniformList n).bind fun y =>
        (ProbComp.eval (A n y)).map fun cand => truncPRG g cand == y := by
    rw [eval_prgIdealGame_of_take (hstretch n).le fun w => by
      simp [truncDistinguisher1, List.take_take]]
    refine PMF.bind_congr_on_support _ _ _ fun y hy => ?_
    simp [truncDistinguisher1, PMF.map,
      List.take_of_length_le (BitString.length_of_mem_support_uniformList hy).le]
  -- On a uniform word `D₂` additionally guesses the next output bit by a fair coin.
  have hi2 : ProbComp.eval (prgIdealGame length (truncDistinguisher2 g A) n) =
      (ProbComp.eval (prgIdealGame length (truncDistinguisher1 g A) n)).bind fun c =>
        (PMF.uniformOfFintype Bool).map (c && ·) := by
    rw [eval_prgIdealGame_of_take (hstretch n) fun w => by
      simp [truncDistinguisher2, List.take_take], hi1, BitString.uniformList_snoc,
      PMF.bind_bind, PMF.bind_bind]
    refine PMF.bind_congr_on_support _ _ _ fun y hy => ?_
    have hy := BitString.length_of_mem_support_uniformList hy
    simp only [truncDistinguisher2, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_map,
      Function.comp_def, List.take_left' hy,
      List.take_of_length_le (show (y ++ [_]).length ≤ n + 1 by simp [hy])]
    rw [PMF.bind_comm]
    refine congrArg _ (funext fun cand => ?_)
    -- `D₂` accepts iff `A` inverted `y` and the coin matches the next output bit of `cand`.
    have hbit (b : Bool) : (decide (cand.length = n) && (List.take (n + 1) (g cand) == y ++ [b])) =
        (truncPRG g cand == y && ((g cand).getD n false == b)) := by
      by_cases hc : cand.length = n
      · have hlt : n < (g cand).length := by rw [hlen, hc]; exact hstretch n
        simp only [hc, decide_true, Bool.true_and, truncPRG, List.take_add_one,
          List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.toList_some,
          Option.getD_some, List.concat_beq_concat]
      · have hne : truncPRG g cand ≠ y := fun h =>
          hc (by rw [← truncPRG_length hlen hstretch cand, h, hy])
        simp [hc, hne]
    simp only [hbit, ← PMF.bind_pure_comp]
    exact PMF.uniformOfFintype_bind_bijective
      (Function.Involutive.bijective fun b => by cases (g cand).getD n false <;> cases b <;> rfl)
      fun b => rfl
  -- `D₂` accepts a real word whenever `A` returns its seed, which happens at least as often as
  -- `A` inverts a uniform word.
  have hi1_le : ProbComp.eval (prgIdealGame length (truncDistinguisher1 g A) n) true ≤
      ProbComp.eval (prgRealGame g (truncDistinguisher2 g A) n) true := by
    simp only [hi1, prgRealGame, truncDistinguisher2, ProbComp.eval_bind,
      BitString.eval_sampleList, ProbComp.eval_pure]
    calc ((BitString.uniformList n).bind fun y =>
          (ProbComp.eval (A n y)).map fun cand => truncPRG g cand == y) true
        = ∑' v, BitString.uniformList n v * ProbComp.eval (A n (truncPRG g v)) v := by
          simp only [PMF.bind_apply, PMF.map_apply, ← ENNReal.tsum_mul_left]
          rw [tsum_comm]
          refine tsum_congr fun v => ?_
          rw [tsum_eq_single (truncPRG g v) fun y hy => by simp [Ne.symm hy]]
          simp [uniformList_apply, truncPRG_length hlen hstretch]
      _ ≤ _ := by
          rw [PMF.bind_apply]
          refine tsum_le_tsum fun v => ?_
          by_cases hv : v.length = n
          · gcongr
            rw [PMF.bind_apply]
            refine le_trans ?_ (le_tsum _ v)
            simp [truncPRG, hv]
          · simp [uniformList_apply, hv]
  have hhalf : ProbComp.eval (prgIdealGame length (truncDistinguisher2 g A) n) true =
      ProbComp.eval (prgIdealGame length (truncDistinguisher1 g A) n) true / 2 := by
    rw [hi2]
    simp [PMF.bind_apply, PMF.uniformOfFintype_apply, div_eq_mul_inv]
  rw [Game.coe_advantage, Game.coe_advantage]
  simp only [Game.coe_succProbability, hr1, hhalf, ENNReal.toReal_div, ENNReal.toReal_ofNat]
  refine le_trans ?_
    (add_le_add (le_abs_self _) (mul_le_mul_of_nonneg_left (le_abs_self _) zero_le_two))
  linarith [ENNReal.toReal_mono (PMF.apply_ne_top _ _) hi1_le]

/-- If `g` is a pseudorandom generator with seed length `n` and output length `length n > n`, then
its truncation `truncPRG g` to the first `n` output bits is both pseudouniform and one-way. -/
theorem truncation_pseudouniform_and_oneWay {g : List Bool → List Bool} {length : ℕ → ℕ}
    (hPRG : PseudorandomGenerator g length) :
    Pseudouniform (truncPRG g) ∧ OneWay (truncPRG g) := by
  have hpoly : ComputableInPolyTime (truncPRG g) encBits encBits :=
    polyTime_truncPRG hPRG.polyTime
  have hlen : ∀ v, (truncPRG g v).length = v.length :=
    truncPRG_length hPRG.length_eq hPRG.stretch
  have hPU : Pseudouniform (truncPRG g) := by
    refine ⟨hpoly, hlen, fun D hD => ?_⟩
    have h := hPRG.indistinguishable (truncPrefixDistinguisher D)
      (isPPT_truncPrefixDistinguisher hD)
    refine negligible_of_le h fun n => ?_
    have heq := advantage_prg_truncPRG_eq g length D (Nat.le_of_lt (hPRG.stretch n))
    simp only [eval_prgRealGame, eval_prgIdealGame, id_eq] at heq ⊢
    exact heq.le
  have hOW : OneWay (truncPRG g) := by
    refine OneWay.of_inversion_negligible hpoly fun A hA => ?_
    have hneg (D : Distinguisher) (hD : IsPPT encBool D) : Negligible fun n =>
        Game.advantage (ProbComp.eval (prgRealGame g D n))
          (ProbComp.eval (prgIdealGame length D n)) := by
      simpa only [eval_prgRealGame, eval_prgIdealGame] using hPRG.indistinguishable D hD
    have hneg2 := hneg _ (isPPT_truncDistinguisher2 hPRG.polyTime hA)
    refine negligible_of_le
      ((hneg _ (isPPT_truncDistinguisher1 hPRG.polyTime hA)).add (hneg2.add hneg2)) fun n => ?_
    rw [← NNReal.coe_le_coe]
    have h := invProb_le_adv_truncDistinguishers hPRG.length_eq hPRG.stretch A n
    simp only [Pi.add_apply, NNReal.coe_add]
    linarith
  exact ⟨hPU, hOW⟩

/-- Explicit deterministic distinguisher accepting iff every bit of the word is `false`. -/
def allFalseDist : Distinguisher :=
  fun _ word => pure (word.all Bool.not)

/-- `allFalseDist` is uniformly strict PPT. -/
@[program_certificate]
theorem isPPT_allFalseDist : IsPPT encBool allFalseDist := by
  unfold allFalseDist
  ppt

private theorem bind_uniformList_all_not (m : ℕ) :
    (BitString.uniformList m).bind (fun w => PMF.pure (w.all Bool.not)) =
      (BitString.uniformList m).map (fun w => decide (w = List.replicate m false)) := by
  change (BitString.uniformList m).bind (PMF.pure ∘ fun w => w.all Bool.not) = _
  rw [PMF.bind_pure_comp]
  refine Probability.PMF.map_congr_on_support _ _ _ fun w hw => ?_
  have hlen := BitString.length_of_mem_support_uniformList hw
  have hiff : (w.all Bool.not = true) ↔ w = List.replicate m false := by
    rw [List.all_eq_true, List.eq_replicate_iff]
    refine ⟨fun h => ⟨hlen, fun b hb => by simpa using h b hb⟩,
      fun ⟨_, h⟩ b hb => by simpa using h b hb⟩
  rcases h : w.all Bool.not with _ | _
  · simp [hiff.not.mp (by simp [h])]
  · simp [hiff.mp h]

/-- **All-false bias attack.** For any generator `g` whose `n`-bit seeds all map to the zero word
of length `length n`, `allFalseDist` achieves exact distinguishing advantage `1 - 2 ^ (-length n)`.
-/
theorem advantage_prg_allFalseDist_eq (g : List Bool → List Bool) (length : ℕ → ℕ) (n : ℕ)
    (hconst : ∀ v, v.length = n → g v = List.replicate (length n) false) :
    Game.advantage (ProbComp.eval (prgRealGame g allFalseDist n))
        (ProbComp.eval (prgIdealGame length allFalseDist n)) =
      1 - ((2 : ℝ≥0) ^ length n)⁻¹ := by
  have hreal : ProbComp.eval (prgRealGame g allFalseDist n) = PMF.pure true := by
    simp only [prgRealGame, allFalseDist, ProbComp.eval_bind, BitString.eval_sampleList,
      ProbComp.eval_pure]
    refine (PMF.bind_congr_on_support _ _ _ fun v hv => ?_).trans (PMF.bind_const _ _)
    simp [hconst v (BitString.length_of_mem_support_uniformList hv)]
  have hideal : ProbComp.eval (prgIdealGame length allFalseDist n) true =
      (((2 : ℝ≥0) ^ length n)⁻¹ : ℝ≥0∞) := by
    rw [eval_prgIdealGame, distinguishingGame_eq_bind, PMF.monad_bind_eq_bind]
    simp only [allFalseDist, ProbComp.eval_pure]
    rw [bind_uniformList_all_not (length n), BitString.uniformList_map_apply]
    have hcard :
        (Finset.univ.filter fun r : Fin (length n) → Bool =>
          decide (List.ofFn r = List.replicate (length n) false) = true).card = 1 := by
      rw [Finset.card_eq_one]
      refine ⟨fun _ => false, Finset.eq_singleton_iff_unique_mem.mpr ⟨by simp, fun r hr => ?_⟩⟩
      rw [Finset.mem_filter, decide_eq_true_eq] at hr
      funext i
      simpa [i.isLt] using congrArg (fun l : List Bool => l[i.val]?) hr.2
    rw [hcard, Nat.cast_one, one_div, ← ENNReal.coe_pow,
      ← ENNReal.coe_inv (pow_ne_zero _ two_ne_zero)]
    simp
  have hsucc : Game.succProbability (ProbComp.eval (prgIdealGame length allFalseDist n)) =
      ((2 : ℝ≥0) ^ length n)⁻¹ := by
    rw [Game.succProbability, hideal, ENNReal.toNNReal_inv, ENNReal.toNNReal_pow,
      ENNReal.toNNReal_coe]
  have hpure : Game.succProbability (PMF.pure true) = 1 := by simp [Game.succProbability]
  rw [Game.advantage, hreal, hpure, hsucc, NNReal.nndist_eq,
    tsub_eq_zero_of_le (inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)), max_eq_left zero_le]

/-- The all-`false` length-preserving map `v ↦ 0^{|v|}` is not `Pseudouniform`, separated at
every positive length by `allFalseDist` with advantage `1 - 2 ^ (-n) ≥ 1 / 2`. -/
theorem Pseudouniform.not_constFalse :
    ¬ Pseudouniform (fun v => List.replicate v.length false) := by
  intro hPU
  have hneg := hPU.secure allFalseDist isPPT_allFalseDist
  refine not_negligible_const (by norm_num : (1 / 2 : ℝ≥0) ≠ 0)
    (negligible_of_le (hneg.shift 1) fun n => ?_)
  have hadv := advantage_prg_allFalseDist_eq (fun v => List.replicate v.length false) id (n + 1)
    fun v hv => by simp [hv]
  simp only [eval_prgRealGame, eval_prgIdealGame, id_eq] at hadv
  dsimp only [Function.comp_def]
  rw [hadv]
  have hinv : ((2 : ℝ≥0) ^ (n + 1))⁻¹ ≤ (1 / 2 : ℝ≥0) := by
    rw [one_div]
    exact inv_anti₀ zero_lt_two
      (by simpa [pow_one] using pow_le_pow_right₀ one_le_two (Nat.succ_le_succ (Nat.zero_le n)))
  calc
    (1 / 2 : ℝ≥0) = 1 - 1 / 2 := eq_tsub_of_add_eq (add_halves (1 : ℝ≥0))
    _ ≤ 1 - ((2 : ℝ≥0) ^ (n + 1))⁻¹ := tsub_le_tsub_left hinv 1

end Cslib.Crypto

end
