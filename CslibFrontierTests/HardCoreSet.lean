/-
Copyright (c) 2026 Josh Liebow-Feeser, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Liebow-Feeser, Samuel Schlesinger
-/

import CslibFrontier.Computability.Circuit.Boolean.HardCore.Set
import CslibFrontier.Computability.Circuit.Boolean.Hierarchy
import CslibFrontier.Computability.Circuit.Boolean.XorLemma
import CslibFrontier.Computability.Complexity.Classes.RangeAvoidance.HardTruthTable
import CslibFrontier.Foundations.Data.BitString.Basic
import CslibFrontier.Foundations.Data.BitString.Parity

/-! Impagliazzo's hard-core lemma in set form: a concrete hard-core set, a function with no
hard-core set, the measure-to-set rounding run end to end on parity with a satisfied counting
condition, and the parameters of the set form of the lemma. -/

namespace CslibFrontierTests.HardCoreSet

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset

/-! ### A concrete hard-core set and a function without one -/

/-- Against circuits without gates, which compute coordinate projections, all inputs form a
hard-core set of density `1` and advantage `0` for parity on two bits, read off from the indicator
measure. -/
example : IsHardCoreSet (parity 2) 0 1 0 univ := by
  refine isHardCoreSet_iff_isHardCoreMeasure.mpr
    ⟨fun _ => ⟨by split_ifs <;> norm_num, by split_ifs <;> norm_num⟩, by norm_num, fun g hg => ?_⟩
  have hproj : ∃ i, g = fun x => x i := by
    by_contra! h
    exact absurd (one_le_complexity_single (I := interpretation) h) (by omega)
  obtain ⟨i, rfl⟩ := hproj
  have hcount : ∀ i : Fin 2, #{x : BitString 2 | x i = parity 2 x} = 2 := by decide
  simp only [mem_univ, ite_true, sum_const, card_univ, nsmul_eq_mul, mul_one, hcount i,
    BitString.card]
  norm_num

/-- A constant function has no hard-core set of positive density with advantage below `1 / 2`
against circuits with one gate: the constant itself agrees with it everywhere. -/
example {n s : ℕ} (hs : 1 ≤ s) {δ ε : ℝ} (hδ : 0 < δ) (hε : ε < 1 / 2)
    (H : Finset (BitString n)) : ¬IsHardCoreSet (fun _ : BitString n => false) s δ ε H := by
  intro h
  have hg := h.card_agree_le (fun _ => false) (by rw [complexity_const]; exact hs)
  rw [filter_true_of_mem fun _ _ => rfl] at hg
  have hpos : (0 : ℝ) < #H := lt_of_lt_of_le (by positivity) h.mul_two_pow_le_card
  nlinarith

/-! ### Rounding a hard-core measure of parity -/

/-- A coordinate projection agrees with parity on thirteen bits on exactly half of the inputs. -/
theorem card_proj_eq_parity (i : Fin 13) :
    #{x : BitString 13 | x i = parity 13 x} = 2 ^ 12 := by
  have hne : (univ.erase i).Nonempty := by
    rw [← card_pos, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
    norm_num
  have hset : (univ.filter fun x : BitString 13 => x i = parity 13 x) =
      univ.filter fun x => parityOn (univ.erase i) x = false := by
    refine filter_congr fun x _ => ?_
    rw [parity, parityOn_eq_xor_erase (mem_univ i)]
    cases x i <;> cases parityOn (univ.erase i) x <;> decide
  rw [hset, card_filter_parityOn_eq hne, Fintype.card_fin]

/-- The constant measure `1 / 2` is a hard-core measure of density `1 / 2` and advantage `0` for
parity on thirteen bits against circuits without gates. -/
theorem isHardCoreMeasure_parity :
    IsHardCoreMeasure (parity 13) 0 (1 / 2) 0 fun _ => 1 / 2 := by
  refine ⟨fun _ => ⟨by norm_num, by norm_num⟩, by norm_num, fun g hg => ?_⟩
  have hproj : ∃ i, g = fun x => x i := by
    by_contra! h
    exact absurd (one_le_complexity_single (I := interpretation) h) (by omega)
  obtain ⟨i, rfl⟩ := hproj
  simp only [sum_const, card_univ, nsmul_eq_mul, card_proj_eq_parity i, BitString.card]
  norm_num

/-- The rounding theorem applies to this measure: there are at most `13` functions without gates,
and `14 exp (-16) < 1`, so parity on thirteen bits has a hard-core set with at least `2 ^ 12`
elements against circuits without gates, with advantage `2 γ = 1 / 4` for `γ = 1 / 8`. -/
example : ∃ H, IsHardCoreSet (parity 13) 0 (1 / 2) (0 + 2 * (1 / 8)) H := by
  refine isHardCoreMeasure_parity.exists_isHardCoreSet (by norm_num) (by norm_num) le_rfl
    (by norm_num) (by norm_num) ?_
  have hC : ((Boolean.computableFunctions 13 0).ncard : ℝ) ≤ 13 := by
    have h := card_computableFunctions_mul_factorial_le 13 0
    norm_num at h
    exact_mod_cast h
  have hexp : (17 : ℝ) < Real.exp 16 := by
    have h := Real.add_one_lt_exp (x := 16) (by norm_num)
    linarith
  have harg : -2 * (1 / 8 * (1 / 2) * (1 - 1 / 2) : ℝ) ^ 2 * 2 ^ 13 = -16 := by norm_num
  rw [harg, Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos 16)]
  linarith

/-! ### The parameters of the set form -/

/-- With `δ = 1 / 2`, `ε = 1 / 8`, `γ = 1 / 16` and eighty-six rounds (`3 ε² δ² 86 = 129 / 128`),
hardness for size `86 s + 15138` and the counting condition give a hard-core set of at least
`2 ^ n / 2` inputs against size `s` with advantage `1 / 4`. -/
example {n s : ℕ} (f : BooleanFunction n)
    (hf : ∀ g : BooleanFunction n, complexity interpretation (single g) ≤ 86 * s + 15138 →
      (#{x | g x = f x} : ℝ) / 2 ^ n ≤ 1 - 1 / 2)
    (hcount : ((Boolean.computableFunctions n s).ncard + 1) *
      Real.exp (-2 * (1 / 16 * (1 / 2) * (1 - 1 / 2)) ^ 2 * 2 ^ n) < 1) :
    ∃ H, IsHardCoreSet f s (1 / 2) (1 / 8 + 2 * (1 / 16)) H :=
  exists_isHardCoreSet (T := 86) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hf hcount

end CslibFrontierTests.HardCoreSet

/-! Impagliazzo's hard-core lemma and Yao's XOR lemma: a concrete hard-core measure, the
parameters of the hard-core lemma, the `k`-fold XOR on concrete inputs, and the combinatorial XOR
lemma on a tight instance. -/

namespace CslibFrontierTests.HardnessAmplification

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset

/-! ### A concrete hard-core measure -/

/-- Against circuits without gates, which compute coordinate projections, the uniform measure is
a hard-core measure of density `1` and advantage `0` for parity on two bits: each projection
agrees with parity on exactly half of the inputs. -/
example : IsHardCoreMeasure (parity 2) 0 1 0 fun _ => 1 := by
  refine ⟨fun _ => ⟨zero_le_one, le_rfl⟩, by norm_num, fun g hg => ?_⟩
  have hproj : ∃ i, g = fun x => x i := by
    by_contra! h
    exact absurd (one_le_complexity_single (I := interpretation) h) (by omega)
  obtain ⟨i, rfl⟩ := hproj
  have hcount : ∀ i : Fin 2, #{x : BitString 2 | x i = parity 2 x} = 2 := by decide
  simp only [sum_const, card_univ, nsmul_eq_mul, mul_one, hcount i, BitString.card]
  norm_num

/-! ### The parameters of the hard-core lemma -/

/-- With `δ = ε = 1 / 2`, six rounds suffice (`3 ε² δ² 6 = 9 / 8 ≥ 1`): hardness for size
`6 s + 98` gives a hard-core measure of density `1 / 2` against size `s` with advantage `1 / 2`. -/
example {n s : ℕ} (f : BooleanFunction n)
    (hf : ∀ g : BooleanFunction n, complexity interpretation (single g) ≤ 6 * s + 98 →
      (#{x | g x = f x} : ℝ) / 2 ^ n ≤ 1 - 1 / 2) :
    ∃ M, IsHardCoreMeasure f s (1 / 2) (1 / 2) M :=
  exists_isHardCoreMeasure (T := 6) (by norm_num) (by norm_num) (by norm_num) hf

/-- Yao's XOR lemma with `δ = 1 / 2`, `ε = 1 / 4` and twenty-four rounds
(`3 ε² δ² 24 = 9 / 8 ≥ 1`). -/
example {n s : ℕ} (f : BooleanFunction n)
    (hf : ∀ g : BooleanFunction n,
      complexity interpretation (single g) ≤ 24 * (s + 3) + (2 + 24 * (2 * (24 + 2))) →
        (#{x | g x = f x} : ℝ) / 2 ^ n ≤ 1 - 1 / 2)
    (k : ℕ) (g : BooleanFunction (k * n)) (hg : complexity interpretation (single g) ≤ s) :
    (#{x | g x = xorPower f k x} : ℝ) / 2 ^ (k * n) ≤
      1 / 2 + 1 / 4 + (1 / 2 - 1 / 4) * (1 - 1 / 2) ^ k :=
  card_eq_xorPower_div_le (by norm_num) (by norm_num) (by norm_num) (by norm_num) hf k hg

/-! ### The `k`-fold XOR -/

/-- The three-fold XOR of the identity on one bit is the parity of three bits. -/
example : xorPower (fun x : BitString 1 => x 0) 3 ![true, false, true] = false := by decide

example : xorPower (fun x : BitString 1 => x 0) 3 ![true, true, true] = true := by decide

/-- The two-fold XOR of the conjunction of two bits. -/
example : xorPower (fun x : BitString 2 => x 0 && x 1) 2 ![true, true, true, false] = true := by
  decide

/-! ### The combinatorial XOR lemma is tight -/

/-- A constant function agrees with the identity on half of the bits, and with the XOR of two
bits on half of the pairs, which is exactly the bound `(1 / 2) 2 ^ 2 + (1 / 2) (2 - 2) ^ 2`. -/
example : (#{t : Fin 2 → Bool | false = ∑ i, id (t i)} : ℝ) ≤
    (1 / 2 + 0) * Fintype.card Bool ^ 2 +
      (1 / 2 - 0) * (Fintype.card Bool - ∑ _y : Bool, (1 : ℝ)) ^ 2 :=
  card_eq_sum_le id (M := fun _ => 1) (fun _ => ⟨zero_le_one, le_rfl⟩) 2 (fun _ => false)
    fun _ _ b => by cases b <;> norm_num [filter_eq, filter_eq']

/-- The bound above is attained: the constant `false` agrees with the XOR on two of four pairs. -/
example : #{t : Fin 2 → Bool | false = ∑ i, id (t i)} = 2 := by decide

end CslibFrontierTests.HardnessAmplification

/-! Concrete clients for `ComputedByCircuitOfSize`, `HardTruthTable`, and `HardTruthTableSearch`. -/

namespace CslibFrontierTests.HardTruthTable

open Cslib Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity
open Turing.MultiTapeTM

/-! ### Small-length semantics and MCSP bridge -/

/-- A `0`-gate circuit on `2` inputs outputting wire `0` computes `[false, true, false, true]`. -/
example : ComputedByCircuitOfSize [false, true, false, true] 0 := by
  refine ⟨⟨Program.empty, ![Wire.input ⟨0, by decide⟩]⟩, le_rfl, fun i => ?_⟩
  fin_cases i <;> decide

/-- No `0`-gate circuit on `2` inputs can compute the constant-false truth table
`[false, false, false, false]`, because every input wire evaluates to `true` on some index. -/
example : ¬ComputedByCircuitOfSize [false, false, false, false] 0 := by
  rintro ⟨c, hsize, heval⟩
  have h0 : c.size = 0 := Nat.le_zero.mp hsize
  rcases c with ⟨p, out⟩
  dsimp only [Circuit.size] at h0
  subst h0
  cases p
  rcases h : out 0 with ⟨k, hk⟩ | g
  · have hk2 : k = 0 ∨ k = 1 := by
      have : Nat.clog 2 [false, false, false, false].length = 2 := by decide
      omega
    rcases hk2 with rfl | rfl
    · have h1 := heval ⟨1, by decide⟩
      simp only [Circuit.eval, Function.comp_apply, h, Program.trace, Wire.elim,
        BitString.indexBits, BitString.equivFin_symm_apply] at h1
      exact absurd h1 (by decide)
    · have h2 := heval ⟨2, by decide⟩
      simp only [Circuit.eval, Function.comp_apply, h, Program.trace, Wire.elim,
        BitString.indexBits, BitString.equivFin_symm_apply] at h2
      exact absurd h2 (by decide)
  · exact Fin.elim0 g

/-- At `N = 2`, the Korten threshold is `2 / (2 * 1) = 1`, and every `2`-bit string is computed by
a `1`-gate De Morgan circuit, illustrating why `HardTruthTableSearch` admits `256 ≤ N`. -/
example : ¬∃ x, HardTruthTable 2 x := by
  rintro ⟨x, hlen, hnot⟩
  rcases List.length_eq_two.mp hlen with ⟨a, b, rfl⟩
  apply hnot
  have hthr : hardTruthTableThreshold 2 = 1 := by decide
  rw [hthr]
  cases a <;> cases b
  · refine ⟨⟨Program.empty.gate ⟨Op.const false, Fin.elim0⟩, ![Wire.gate 0]⟩, le_rfl, fun i => ?_⟩
    fin_cases i <;> decide
  · refine ⟨⟨Program.empty, ![Wire.input ⟨0, by decide⟩]⟩, by decide, fun i => ?_⟩
    fin_cases i <;> decide
  · refine ⟨⟨Program.empty.gate ⟨Op.not, ![Wire.input ⟨0, by decide⟩]⟩, ![Wire.gate 0]⟩, le_rfl,
      fun i => ?_⟩
    fin_cases i <;> decide
  · refine ⟨⟨Program.empty.gate ⟨Op.const true, Fin.elim0⟩, ![Wire.gate 0]⟩, le_rfl, fun i => ?_⟩
    fin_cases i <;> decide

/-- On powers of `2`, `ComputedByCircuitOfSize` specializes identically to `Cslib.MCSP`. -/
example (f : BooleanFunction 3) (s : ℕ) :
    ComputedByCircuitOfSize (List.ofFn (MCSP.truthTable 3 f)) s ↔
      ⟨3, MCSP.truthTable 3 f, s⟩ ∈ MCSP :=
  computedByCircuitOfSize_truthTable_iff f

/-- At `N = 272`, the rounded integer threshold is `17` (strictly exceeding `⌊272 / (2 log₂ 272)⌋ =
16`), and every `HardTruthTableSearch` witness satisfies Korten's exact real-logarithm cutoff over
the constant-free `{∧, ∨, ¬}` basis. -/
example : hardTruthTableThreshold 272 = 17 := by decide

example (N : HardTruthTableInstance) (x : List Bool) (hx : HardTruthTableSearch N x) :
    ¬∃ c : Circuit DeMorgan.signature (Nat.clog 2 x.length) 1,
      (c.size : ℝ) ≤ (N.val : ℝ) / (2 * Real.logb 2 (N.val : ℝ)) ∧
      ∀ i : Fin x.length,
        c.eval DeMorgan.interpretation (BitString.indexBits i) 0 = x[i.val] :=
  HardTruthTable.not_exists_deMorganCircuit_of_le_real_logb (by have := N.property; omega) hx

/-! ### Library-level totality, `TFΣ₂^P`, and `APEPP` checks -/

example : IsTotalSearch HardTruthTableSearch :=
  isTotalSearch_HardTruthTableSearch

example : HardTruthTableSearch ∈ TFSigma2P encHardTruthTable :=
  HardTruthTableSearch_mem_TFSigma2P

example :
    SearchReducible encHardTruthTable encRangeAvoidance HardTruthTableSearch RangeAvoidance :=
  HardTruthTableSearch_searchReducible_RangeAvoidance

example : HardTruthTableSearch ∈ APEPP encHardTruthTable :=
  HardTruthTableSearch_mem_APEPP

end CslibFrontierTests.HardTruthTable
