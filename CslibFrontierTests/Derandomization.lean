/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import CslibFrontier.Computability.Complexity.Classes.BPP.Derandomization
import CslibFrontier.Computability.Complexity.Classes.BPP.Derandomization.Generator
import CslibFrontier.Computability.Complexity.Classes.BPP.Derandomization.CircuitPRG
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Foundations.Data.BitString.WordCount
import CslibFrontier.Computability.Circuit.Boolean.Hierarchy

/-! Derandomizing `BPP` with the Nisan–Wigderson generator: average-case hardness on concrete
functions, both satisfied and violated; greedy designs, their size bound and their generator on
concrete masks; the seed-enumeration decider on concrete verifiers; and the hypothesis record of
derandomization from circuit-secure generators on a concrete generator: its efficiency and length
fields hold, and its security field fails, so the record is neither vacuous nor trivially true. -/

namespace CslibFrontierTests.Derandomization

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Crypto.PRG.NisanWigderson Finset

/-! ### Average-case hardness -/

/-- At size `0`, average-case hardness holds for every function, including the coordinate
projection `fun x : BitString 1 => x 0` (which has circuit complexity `0` and agrees with itself
on all inputs). -/
example : IsAverageCaseHard (fun x : BitString 1 => x 0) 0 :=
  isAverageCaseHard_zero _

/-- At size `2`, the advantage bound `((agreement) - 1 / 2) * 2 ≤ 1` allows full agreement, so
`fun x : BitString 1 => x 0` is average-case hard for size `2`. -/
example : IsAverageCaseHard (fun x : BitString 1 => x 0) 2 := by
  intro g _
  have hle : (#{x : BitString 1 | g x = x 0} : ℝ) ≤ 2 ^ 1 := by
    exact_mod_cast (card_le_univ _).trans_eq (by simp)
  linarith

/-- Monotonicity descends unconditionally to size `0` (no positivity guard required). -/
example (hf : IsAverageCaseHard (fun x : BitString 1 => x 0) 2) :
    IsAverageCaseHard (fun x : BitString 1 => x 0) 0 :=
  hf.mono (Nat.zero_le 2)

/-- At size `3`, `fun x : BitString 1 => x 0` fails average-case hardness: it has complexity
`0 ≤ 3` and agrees with itself on all inputs, giving `(1 - 1 / 2) * 3 = 3 / 2 > 1`. -/
example : ¬ IsAverageCaseHard (fun x : BitString 1 => x 0) 3 := by
  intro hf
  have hc : complexity interpretation (single (fun x : BitString 1 => x 0)) ≤ 3 := by
    rw [complexity_single_proj]
    omega
  have h := hf _ hc
  have hcard : #{x : BitString 1 | x 0 = x 0} = 2 := by decide
  rw [hcard] at h
  norm_num at h

/-- No function on `n` bits is average-case hard for size `2 ^ n (2 n + 3) + 1`: it is computed
within that size, and agrees with itself everywhere. So the hypothesis is not trivially true. -/
example {n : ℕ} (f : BooleanFunction n) :
    ¬ IsAverageCaseHard f (2 ^ n * (2 * n + 3) + 1) := by
  intro hf
  have hc : complexity interpretation (single f) ≤ 2 ^ n * (2 * n + 3) + 1 := by
    simpa using complexity_le_of_dependsOn (s := univ) (f := f) fun _ _ _ => by
      congr 1 with i : 1
      simp_all
  have h := hf f hc
  have hs : (3 : ℝ) ≤ (2 ^ n * (2 * n + 3) + 1 : ℕ) := by
    have : 3 ≤ 2 ^ n * (2 * n + 3) + 1 := by
      have := Nat.one_le_two_pow (n := n)
      nlinarith
    exact_mod_cast this
  rw [filter_true_of_mem fun _ _ => rfl, card_univ, BitString.card, Nat.cast_pow,
    Nat.cast_ofNat, div_self (by positivity)] at h
  linarith

/-- Hardness for a size gives hardness for every smaller size, including `0`. -/
example {n s : ℕ} {f : BooleanFunction n} (hf : IsAverageCaseHard f (2 * s + 1)) :
    IsAverageCaseHard f s :=
  hf.mono (by omega)

/-! ### Greedy designs -/

/-- The greedy design on four positions with blocks of two positions and no shared position. -/
example : greedyMasks 4 2 0 = [[true, true, false, false], [false, false, true, true]] := by
  decide

/-- With one shared position allowed, all six pairs of four positions are kept. -/
example : (greedyMasks 4 2 1).length = 6 := by decide

/-- The size bound: on seeds of `(16 + 1) * 1` bits, with blocks of one position, the greedy
design has at least `4` blocks, since `4 ^ 1 * 4 ≤ 16 ^ 1`. -/
example : 4 ≤ (greedyMasks ((16 + 1) * 1) 1 (1 - 1)).length :=
  le_length_greedyMasks (by norm_num) le_rfl (by norm_num) (by norm_num)

/-- The counting bound on a concrete design: `C(6, 2) ≤ 4 · C(3, 2) ^ 2`. -/
example : (6 : ℕ).choose (1 + 1) ≤ (greedyMasks 6 3 1).length * (3 : ℕ).choose (1 + 1) ^ 2 :=
  choose_le_length_greedyMasks_mul (by norm_num) (by norm_num)

example : (greedyMasks 6 3 1).length = 4 := by decide

/-- Reading the bits of a seed at the ones of a mask, in increasing order of position. -/
example : restrictMask [true, false, true, true] [false, true, true, false] =
    [false, true, false] := by
  decide

/-- The generator on lists with the greedy design on four positions and the conjunction of two
bits: the output bits are the conjunctions of the first and of the last two seed bits. -/
example : listGenerator (fun y => y.all id) 2 (greedyMasks 4 2 0) [true, true, false, true] =
    [true, false] := by
  decide

/-- The generator on lists is the Nisan–Wigderson generator of `Design.greedy`. -/
example (z : Fin 4 → Bool) :
    listGenerator (fun y => y.all id) 2 ((greedyMasks 4 2 0).take 2) (List.ofFn z) =
      List.ofFn (generator (Design.greedy 4 2 0 2 (by decide))
        (fun x => (List.ofFn x).all id) z) :=
  listGenerator_take_greedyMasks _ _ z

/-! ### The decider -/

/-- On a verifier that ignores its random string, the decider returns the verifier's answer,
here on a constant verifier and the Nisan–Wigderson generator with seeds of two bits. -/
example : Complexity.seedDecider (fun _ : Unit × List Bool => true)
    (fun _ => listGenerator (fun _ => false) 1 ((greedyMasks 2 1 0).take 2)) (fun _ => 2) () =
      true := by
  decide

example : Complexity.seedDecider (fun _ : Unit × List Bool => false)
    (fun _ => listGenerator (fun _ => false) 1 ((greedyMasks 2 1 0).take 2)) (fun _ => 2) () =
      false := by
  decide

/-- The vote is a strict majority: with seeds of one bit, a verifier accepting exactly the seed
`[true]` ties and is rejected. -/
example : Complexity.seedDecider (fun p : Unit × List Bool => p.2 == [true]) (fun _ z => z)
    (fun _ => 1) () = false := by
  decide

/-! ### Circuit-secure generators -/

open Cslib.Crypto.PRG Filter Turing.MultiTapeTM in
/-- Prepending a `true` bit stretches every seed by one bit in polynomial time, so the efficiency,
length and stretch fields of `Complexity.CircuitSecurePRG` hold for it. -/
example : ComputableInPolyTime (fun z : List Bool => true :: z) encBits encBits ∧
    (∀ z : List Bool, (true :: z).length = z.length + 1) ∧ ∀ k : ℕ, k < k + 1 :=
  ⟨by fun_prop, fun _ => rfl, fun k => Nat.lt_succ_self k⟩

open Cslib.Crypto.PRG Filter in
/-- The generator prepending a `true` bit is not secure, even against circuits without gates: the
projection on the first bit accepts all of its outputs and half of the uniform strings, an
advantage of `1 / 2 > 1 / k`. -/
example : ¬ Complexity.CircuitSecurePRG (fun z => true :: z) (· + 1) fun _ => 0 := by
  intro h
  obtain ⟨k, hsec, hk⟩ := ((h.secure 1).and (eventually_ge_atTop 3)).exists
  have htest : IsCircuitTest 0 fun y : BitString (k + 1) => PMF.pure (y 0) :=
    ⟨fun y => y 0, by simp, rfl⟩
  have hadv := hsec _ htest
  rw [Generator.advantage_pure_eq] at hadv
  have hseeds : #{z : BitString k |
      wordFamily (fun z => true :: z) (· + 1) k z 0 = true} = 2 ^ k := by
    have hall (z : BitString k) :
        wordFamily (fun z => true :: z) (· + 1) k z 0 = true := rfl
    simp [hall, BitString]
  have hstrings : #{y : BitString (k + 1) | y 0 = true} = 2 ^ k := by
    have hcount := BitString.card_filter_take (k := 1) (K := k + 1) (by omega)
      fun w => w = [true]
    have hone : #{r : Fin 1 → Bool | List.ofFn r = [true]} = 1 := by decide
    rw [hone, Nat.add_sub_cancel, mul_one] at hcount
    rw [← hcount]
    refine congrArg _ (filter_congr fun y _ => ?_)
    simp [List.ofFn_succ]
  rw [hseeds, hstrings] at hadv
  have hk' : ((((k : NNReal) ^ 1)⁻¹ : NNReal) : ℝ) ≤ 1 / 3 := by
    have : (3 : ℝ) ≤ k := by exact_mod_cast hk
    simp only [pow_one, NNReal.coe_inv, NNReal.coe_natCast, one_div]
    exact inv_anti₀ (by norm_num) this
  have h2 : ((2 : ℝ) ^ k / 2 ^ k - 2 ^ k / 2 ^ (k + 1)) = 1 / 2 := by
    rw [pow_succ]; field_simp; ring
  push_cast at hadv
  rw [h2, abs_of_pos (by norm_num)] at hadv
  have := hadv.trans hk'
  norm_num at this

end CslibFrontierTests.Derandomization
