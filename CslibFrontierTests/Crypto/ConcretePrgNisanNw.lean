/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

public import CslibFrontier.Crypto.Primitives.PRG.Nisan.Concrete
public import CslibFrontier.Crypto.Primitives.PRG.NisanWigderson.Concrete
public import CslibFrontier.Crypto.Primitives.PRG.Parallel.Concrete
import CslibFrontier.Crypto.Primitives.PRG.Deterministic

/-!
# Checked tests for concrete PRG bounds and sharpness attacks (Nisan, NW, Parallel)

Exercises all three concrete PRG modules (`Nisan/Concrete.lean`, `NisanWigderson/Concrete.lean`,
`Parallel/Concrete.lean`) on concrete finite instances and parametric transfer witnesses:

1. **Nisan (`Nisan/Concrete.lean`)**:
   * `bitGenerator_indistinguishableWithin` at `k = 0` (`0`-error boundary) and `(n, k) = (4, 2)`.
   * `bitGenerator_exp_indistinguishableWithin` at `k = 1`, `a = d`.
   * Width-`2` read-once parity break (`IsReadOnceTest 2`) for `bitGenerator 1 2` (`1 / 4`
     advantage, refuting `ε = 1 / 5`).
   * Expanding support-avoidance break for `bitGenerator 1 3` (`≥ 1 / 2`, refuting `ε = 1 / 3`).
2. **Nisan–Wigderson (`NisanWigderson/Concrete.lean`)**:
   * Explicit `(4, 2, 1, 6)` combinatorial stretching design (`design4216`) and
     repeated-block design (`designDup`).
   * `0`-gate projection bias break (`1 / 4` on `x ↦ x 0 && x 1`, refuting `ε = 1 / 5`).
   * `5`-gate block-coincidence break on balanced `x ↦ x 0` (`1 / 2`, refuting `ε = 1 / 3`).
   * Stretching support-avoidance break on `design4216` (`≥ 3 / 4`, refuting `ε = 2 / 3`).
   * Parametric `nwGenerator_indistinguishableWithin` witness under circuit-approximation hardness.
3. **Parallel composition (`Parallel/Concrete.lean`)**:
   * `pairRepeat : Bool → Bool × Bool` (`b ↦ (b, b)`) with `n = 0` boundary (`0` advantage),
     `n = 1` single-coordinate projection (`1 / 2`), and `n = 3` conjunction amplification (`7 / 8`,
     refuting `ε = 3 / 4`).
   * Parametric `parallel_indistinguishableWithin_of_reduction_le` witness at multiplicity `3`.
-/

namespace CslibFrontierTests.Crypto.ConcretePrgNisanNw

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Crypto Cslib.Crypto.PRG Finset
open scoped NNReal

public section

/-! ### 1. Nisan concrete bounds and width-`2` / support breaks -/

/-- `k = 0` boundary: `bitGenerator 2 0` fools all read-once tests with `0` advantage. -/
theorem nisan_k0_zero_error :
    Game.IndistinguishableWithin
      (fun (A : ℕ → PRG.Adversary (BitString (2 ^ 0 * 2))) m =>
        (Nisan.bitGenerator 2 0).realExperiment (A m))
      (fun (A : ℕ → PRG.Adversary (BitString (2 ^ 0 * 2))) m =>
        Generator.idealExperiment (A m))
      (fun m (w : ℕ) A => IsReadOnceTest w (A m))
      (fun _ _ => (0 : ℝ≥0)) := by
  have h := Nisan.bitGenerator_indistinguishableWithin (fun _ => 2) (fun _ => 0)
  refine h.mono ?_
  intro m w
  simp

/-- Concrete `bitGenerator` instantiation at `n = 4, k = 2` (`(2 ^ 2 - 1) * w / 8`). -/
theorem nisan_bitGenerator_4_2 :
    Game.IndistinguishableWithin
      (fun (A : ℕ → PRG.Adversary (BitString (2 ^ 2 * 4))) m =>
        (Nisan.bitGenerator 4 2).realExperiment (A m))
      (fun (A : ℕ → PRG.Adversary (BitString (2 ^ 2 * 4))) m =>
        Generator.idealExperiment (A m))
      (fun m (w : ℕ) A => IsReadOnceTest w (A m))
      (fun _ w => (3 * w : ℝ≥0) / 8) := by
  have h := Nisan.bitGenerator_indistinguishableWithin (fun _ => 4) (fun _ => 2)
  refine h.mono ?_
  intro m w
  have hsq : NNReal.sqrt (2 ^ 4 : ℝ≥0) = 4 := by
    rw [← NNReal.coe_inj]
    norm_num [Real.sqrt_eq_iff_mul_self_eq]
  rw [← NNReal.coe_le_coe]
  push_cast [hsq, NNReal.coe_sub (show (1 : ℝ≥0) ≤ 2 ^ 2 by norm_num)]
  norm_num

/-- Concrete exponential-decay witness for `bitGenerator` at `k = 1`, `a = d`. -/
theorem nisan_bitGenerator_exp_d :
    Game.IndistinguishableWithin
      (fun (A : ∀ d, PRG.Adversary (BitString (2 ^ 1 * (2 * (1 + d + d))))) d =>
        (Nisan.bitGenerator (2 * (1 + d + d)) 1).realExperiment (A d))
      (fun (A : ∀ d, PRG.Adversary (BitString (2 ^ 1 * (2 * (1 + d + d))))) d =>
        Generator.idealExperiment (A d))
      (fun d (w : ℕ) A => w ≤ 2 ^ d ∧ IsReadOnceTest w (A d))
      (fun d _ => (2 ^ d)⁻¹) :=
  Nisan.bitGenerator_exp_indistinguishableWithin (fun _ => 1) id

/-- `bitGenerator 1 2` is broken with exact advantage `1 / 4` by a width-`2` read-once program,
refuting `ε = 1 / 5`. -/
theorem nisan_bitGenerator_1_2_width2_break :
    (Nisan.bitGenerator 1 2).advantage (Nisan.firstFourParityAdv (2 ^ 2 * 1)) = 1 / 4 ∧
      ¬ Game.IndistinguishableWithin
        (fun (A : ℕ → PRG.Adversary (BitString (2 ^ 2 * 1))) m =>
          (Nisan.bitGenerator 1 2).realExperiment (A m))
        (fun (A : ℕ → PRG.Adversary (BitString (2 ^ 2 * 1))) m =>
          Generator.idealExperiment (A m))
        (fun m (w : ℕ) A => IsReadOnceTest w (A m))
        (fun _ _ => (1 / 5 : ℝ≥0)) := by
  refine ⟨Nisan.advantage_bitGenerator_one_firstFourParity (k := 2) (by decide), ?_⟩
  exact Nisan.not_bitGenerator_one_indistinguishableWithin_two (fun _ => 2) (d := 0)
    (by decide) (ε := fun _ _ => (1 / 5 : ℝ≥0)) (by norm_num)

/-- Expanding support-avoidance break for `bitGenerator 1 3` (`seed = 7`, `out = 8`, gap `≥ 1 / 2`,
refuting `ε = 1 / 3`). -/
theorem nisan_bitGenerator_1_3_support_break :
    (1 / 2 : ℝ) ≤ (Nisan.bitGenerator 1 3).advantage (Nisan.bitGeneratorSupportTest 1 3) ∧
      ¬ Game.IndistinguishableWithin
        (fun (A : ℕ → PRG.Adversary (BitString (2 ^ 3 * 1))) j =>
          (Nisan.bitGenerator 1 3).realExperiment (A j))
        (fun (A : ℕ → PRG.Adversary (BitString (2 ^ 3 * 1))) j =>
          Generator.idealExperiment (A j))
        (fun _ (_ : Unit) _ => True)
        (fun _ _ => (1 / 3 : ℝ≥0)) := by
  have h1 : (1 / 2 : ℝ) ≤ (Nisan.bitGenerator 1 3).advantage (Nisan.bitGeneratorSupportTest 1 3) :=
    (by norm_num : (1 / 2 : ℝ) ≤ 1 - (2 : ℝ) ^ (1 + 3 * (3 * 1 - 1)) / 2 ^ (2 ^ 3 * 1)).trans
      (Nisan.one_sub_div_le_advantage_bitGenerator_support 1 3)
  refine ⟨h1, Nisan.not_bitGenerator_indistinguishableWithin_unbounded
    (fun _ => 1) (fun _ => 3) (fun _ (_ : Unit) _ => True) (m := 0) (r := ()) trivial
    (ε := fun _ _ => (1 / 3 : ℝ≥0)) (by norm_num)⟩

/-! ### 2. Nisan–Wigderson concrete designs, attacks, and fooling witness -/

/-- Explicit `(4, 2, 1, 6)` combinatorial stretching design: all six `2`-subsets of `Fin 4`
have pairwise intersection size at most `1`. -/
def design4216 : NisanWigderson.Design 4 2 1 6 where
  block
    | ⟨0, _⟩ => {0, 1}
    | ⟨1, _⟩ => {0, 2}
    | ⟨2, _⟩ => {0, 3}
    | ⟨3, _⟩ => {1, 2}
    | ⟨4, _⟩ => {1, 3}
    | ⟨5, _⟩ => {2, 3}
  card_block i := by fin_cases i <;> decide
  card_inter_le {i j} hij := by
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide

/-- Degenerate repeated-block `(2, 2, 2, 2)` design where blocks `0` and `1` coincide. -/
def designDup : NisanWigderson.Design 2 2 2 2 where
  block _ := {0, 1}
  card_block _ := by decide
  card_inter_le _ := by decide

/-- Biased `2`-bit predicate `x ↦ x 0 && x 1` (`dens = 1 / 4`). -/
def fAnd : BooleanFunction 2 := fun x => x 0 && x 1

/-- Balanced `2`-bit predicate `x ↦ x 0` (`dens = 1 / 2`). -/
def fBal : BooleanFunction 2 := fun x => x 0

/-- `0`-gate projection bias break: `nwWireTest` distinguishes `generator design4216 fAnd` with
exact advantage `1 / 4`, refuting `ε = 1 / 5` at `S = 0`. -/
theorem nw_wire_bias_break :
    (NisanWigderson.generator design4216 fAnd).advantage (NisanWigderson.nwWireTest 6 0) = 1 / 4 ∧
      ¬ Game.IndistinguishableWithin
        (fun (A : ℕ → PRG.Adversary (BitString 6)) j =>
          (NisanWigderson.generator design4216 fAnd).realExperiment (A j))
        (fun (A : ℕ → PRG.Adversary (BitString 6)) j =>
          Generator.idealExperiment (A j))
        (fun j (S : ℕ) A => IsCircuitTest S (A j))
        (fun _ _ => (1 / 5 : ℝ≥0)) := by
  have hdens : (Finset.dens {x : Fin 2 → Bool | fAnd x = true} : ℝ) = 1 / 4 := by
    rw [Finset.dens_eq_card_div_card]
    have hcard : #{x : Fin 2 → Bool | fAnd x = true} = 1 := by decide
    have htot : Fintype.card (Fin 2 → Bool) = 4 := by decide
    rw [hcard, htot]
    norm_num
  have hadv : (NisanWigderson.generator design4216 fAnd).advantage
      (NisanWigderson.nwWireTest 6 0) = 1 / 4 := by
    rw [NisanWigderson.advantage_nwGenerator_nwWireTest, hdens]
    norm_num
  refine ⟨hadv, NisanWigderson.not_nwGenerator_indistinguishableWithin_of_bias
    (fun _ => design4216) (fun _ => fAnd) (k := 0) (0 : Fin 6) (ε := fun _ _ => (1 / 5 : ℝ≥0)) ?_⟩
  rw [hdens]
  norm_num

/-- `5`-gate block-equality break: even with balanced `fBal`, coinciding blocks in `designDup`
yield exact advantage `1 / 2`, refuting `ε = 1 / 3` at `S = 5`. -/
theorem nw_block_eq_break :
    (NisanWigderson.generator designDup fBal).advantage
        (NisanWigderson.nwBlockEqTest 2 0 1) = 1 / 2 ∧
      ¬ Game.IndistinguishableWithin
        (fun (A : ℕ → PRG.Adversary (BitString 2)) r =>
          (NisanWigderson.generator designDup fBal).realExperiment (A r))
        (fun (A : ℕ → PRG.Adversary (BitString 2)) r =>
          Generator.idealExperiment (A r))
        (fun r (S : ℕ) A => IsCircuitTest S (A r))
        (fun _ _ => (1 / 3 : ℝ≥0)) := by
  refine ⟨NisanWigderson.advantage_nwGenerator_nwBlockEqTest_of_block_eq
    designDup fBal (i := 0) (j := 1) (by decide) rfl, ?_⟩
  exact NisanWigderson.not_nwGenerator_indistinguishableWithin_of_block_eq
    (fun _ => designDup) (fun _ => fBal) (k := 0) (i := 0) (j := 1) (by decide) rfl
    (ε := fun _ _ => (1 / 3 : ℝ≥0)) (by norm_num)

/-- Support-avoidance break on `design4216` (`ℓ = 4`, `m = 6`): advantage `≥ 3 / 4`, refuting
`ε = 2 / 3`. -/
theorem nw_design4216_support_break :
    (3 / 4 : ℝ) ≤ (NisanWigderson.generator design4216 fBal).advantage
        (NisanWigderson.nwSupportTest design4216 fBal) ∧
      ¬ Game.IndistinguishableWithin
        (fun (A : ℕ → PRG.Adversary (BitString 6)) j =>
          (NisanWigderson.generator design4216 fBal).realExperiment (A j))
        (fun (A : ℕ → PRG.Adversary (BitString 6)) j =>
          Generator.idealExperiment (A j))
        (fun _ (_ : Unit) _ => True)
        (fun _ _ => (2 / 3 : ℝ≥0)) := by
  have h1 : (3 / 4 : ℝ) ≤ (NisanWigderson.generator design4216 fBal).advantage
      (NisanWigderson.nwSupportTest design4216 fBal) :=
    (by norm_num : (3 / 4 : ℝ) ≤ 1 - (2 : ℝ) ^ 4 / 2 ^ 6).trans
      (NisanWigderson.one_sub_div_le_advantage_nwSupport design4216 fBal)
  refine ⟨h1, NisanWigderson.not_nwGenerator_indistinguishableWithin_unbounded
    (fun _ => design4216) (fun _ => fBal) (fun _ (_ : Unit) _ => True) (k := 0) (r := ()) trivial
    (ε := fun _ _ => (2 / 3 : ℝ≥0)) (by norm_num)⟩

/-- Positive Nisan–Wigderson circuit-fooling instantiation on `design4216` under explicit
approximation hardness (`S ≤ SMax k`). -/
theorem nw_design4216_fooling_witness (f : ℕ → BooleanFunction 2) (SMax : ℕ → ℕ)
    (ε : ℕ → ℝ≥0)
    (hf : ∀ k (g : BooleanFunction 2),
      complexity interpretation (single g) ≤
          SMax k + 1 + 6 * (2 ^ 1 * (2 * 1 + 3) + 1) + 1 →
        (#{x | g x = f k x} : ℝ) / 2 ^ 2 < 1 / 2 + (ε k : ℝ) / 6) :
    Game.IndistinguishableWithin
      (fun (A : ℕ → PRG.Adversary (BitString 6)) k =>
        (NisanWigderson.generator design4216 (f k)).realExperiment (A k))
      (fun (A : ℕ → PRG.Adversary (BitString 6)) k =>
        Generator.idealExperiment (A k))
      (fun k (S : ℕ) A => S ≤ SMax k ∧ IsCircuitTest S (A k))
      (fun k _ => ε k) :=
  NisanWigderson.nwGenerator_indistinguishableWithin
    (fun _ => design4216) f (fun _ => by decide) SMax ε hf

/-! ### 3. Parallel PRG composition bounds and amplification breaks -/

/-- Simple non-uniform PRG mapping `b : Bool` to `(b, b)`. -/
def pairRepeat : Generator Bool (Bool × Bool) :=
  ⟨fun b => (b, b)⟩

/-- Equality test on `Bool × Bool`: true for `(false, false)` and `(true, true)`. -/
def eqBoolTest (p : Bool × Bool) : Bool :=
  decide (p.1 = p.2)

private theorem ideal_eqBoolTest :
    (Generator.idealExperiment (fun x => PMF.pure (eqBoolTest x)) true).toReal = 1 / 2 := by
  rw [Generator.toReal_idealExperiment_pure, Finset.dens_eq_card_div_card]
  have hc : #{x : Bool × Bool | eqBoolTest x = true} = 2 := by decide
  have ht : Fintype.card (Bool × Bool) = 4 := by decide
  rw [hc, ht]
  norm_num

/-- `n = 0` boundary: `pairRepeat.parallel 0` has `0` distinguishing advantage against any
adversary. -/
theorem parallel_zero_pairRepeat :
    Game.IndistinguishableWithin
      (fun (A : ℕ → PRG.Adversary (Fin 0 → Bool × Bool)) k =>
        (pairRepeat.parallel 0).realExperiment (A k))
      (fun (A : ℕ → PRG.Adversary (Fin 0 → Bool × Bool)) k =>
        Generator.idealExperiment (A k))
      (fun _ (_ : Unit) _ => True) (fun _ _ => (0 : ℝ≥0)) :=
  Generator.parallel_zero_indistinguishableWithin (fun _ => pairRepeat)

/-- Single-copy and `n = 1` projection/all-pass checks on `pairRepeat` (`1 / 2` advantage). -/
theorem parallel_one_proj_and_allPass :
    pairRepeat.advantage (fun x => PMF.pure (eqBoolTest x)) = 1 / 2 ∧
      (pairRepeat.parallel 1).advantage
          (Generator.parallelProjAdv 1 (fun x => PMF.pure (eqBoolTest x))) = 1 / 2 ∧
      (pairRepeat.parallel 1).advantage (Generator.parallelAllPassAdv 1 eqBoolTest) = 1 / 2 := by
  have hsingle : pairRepeat.advantage (fun x => PMF.pure (eqBoolTest x)) = 1 / 2 := by
    rw [Generator.advantage, Generator.toReal_realExperiment_pure,
      Generator.toReal_idealExperiment_pure]
    have h1 : (Finset.dens {s : Bool | eqBoolTest (pairRepeat s) = true} : ℝ) = 1 := by
      rw [Finset.dens_eq_card_div_card]
      have hc : #{s : Bool | eqBoolTest (pairRepeat s) = true} = 2 := by decide
      have ht : Fintype.card Bool = 2 := by decide
      rw [hc, ht]
      norm_num
    have h2 : (Finset.dens {x : Bool × Bool | eqBoolTest x = true} : ℝ) = 1 / 2 := by
      rw [Finset.dens_eq_card_div_card]
      have hc : #{x : Bool × Bool | eqBoolTest x = true} = 2 := by decide
      have ht : Fintype.card (Bool × Bool) = 4 := by decide
      rw [hc, ht]
      norm_num
    rw [h1, h2]
    norm_num
  have hproj : (pairRepeat.parallel 1).advantage
      (Generator.parallelProjAdv 1 (fun x => PMF.pure (eqBoolTest x))) = 1 / 2 := by
    rw [Generator.advantage_parallel_proj_eq, hsingle]
  have hall : (pairRepeat.parallel 1).advantage (Generator.parallelAllPassAdv 1 eqBoolTest) =
      1 / 2 := by
    rw [Generator.advantage_parallel_allPass_of_support pairRepeat 1 eqBoolTest
      (fun b => by cases b <;> decide) (δ := 1 / 2)
      (by rw [ideal_eqBoolTest]; norm_num) (by norm_num)]
    norm_num
  exact ⟨hsingle, hproj, hall⟩

/-- `n = 3` conjunction amplification on `pairRepeat`: exact advantage `1 - (1 / 2) ^ 3 = 7 / 8`,
refuting `ε = 3 / 4`. -/
theorem parallel_three_amplification_break {Resource : Type*}
    (Within : ℕ → Resource → (ℕ → PRG.Adversary (Fin 3 → Bool × Bool)) → Prop)
    {r : Resource}
    (hw : Within 0 r (fun _ => Generator.parallelAllPassAdv 3 eqBoolTest)) :
    (pairRepeat.parallel 3).advantage (Generator.parallelAllPassAdv 3 eqBoolTest) = 7 / 8 ∧
      ¬ Game.IndistinguishableWithin
        (Generator.parallelFamilyRealGame (fun _ => pairRepeat) (fun _ => 3))
        (Generator.parallelFamilyIdealGame (fun _ => 3))
        Within (fun _ _ => (3 / 4 : ℝ≥0)) := by
  have hadv : (pairRepeat.parallel 3).advantage (Generator.parallelAllPassAdv 3 eqBoolTest) =
      7 / 8 := by
    rw [Generator.advantage_parallel_allPass_of_support pairRepeat 3 eqBoolTest
      (fun b => by cases b <;> decide) (δ := 1 / 2)
      (by rw [ideal_eqBoolTest]; norm_num) (by norm_num)]
    norm_num
  refine ⟨hadv, Generator.not_parallel_indistinguishableWithin_of_allPass
    (fun _ => pairRepeat) (fun _ => 3) Within (fun _ => eqBoolTest) (k := 0) (r := r)
    (ε := fun _ _ => (3 / 4 : ℝ≥0)) (δ := 1 / 2)
    (fun b => by cases b <;> decide) (by rw [ideal_eqBoolTest]; norm_num)
    (by norm_num) hw (by norm_num)⟩

/-- Positive parallel transfer witness at multiplicity `n = 3`: scales source bound `ε` to
`3 * ε`. -/
theorem parallel_three_transfer_witness
    {Seed Output : ℕ → Type*} {Resource SrcResource : Type*}
    [∀ k, Fintype (Seed k)] [∀ k, Nonempty (Seed k)]
    [∀ k, Fintype (Output k)] [∀ k, Nonempty (Output k)]
    (G : ∀ k, Generator (Seed k) (Output k))
    (Within : ℕ → Resource → (∀ k, PRG.Adversary (Fin 3 → Output k)) → Prop)
    (SrcWithin : ℕ → SrcResource → (∀ k, PRG.Adversary (Output k)) → Prop)
    {ε : ℕ → SrcResource → ℝ≥0}
    (hsrc : Game.IndistinguishableWithin
      (fun (B : ∀ k, PRG.Adversary (Output k)) k => (G k).realExperiment (B k))
      (fun (B : ∀ k, PRG.Adversary (Output k)) k => Generator.idealExperiment (B k))
      SrcWithin ε)
    (mapRes : ℕ → Resource → SrcResource)
    (hwithin : ∀ k r A, Within k r A →
      SrcWithin k (mapRes k r) (Generator.parallelFamilyReduction G (fun _ => 3) A)) :
    Game.IndistinguishableWithin
      (Generator.parallelFamilyRealGame G (fun _ => 3))
      (Generator.parallelFamilyIdealGame (fun _ => 3))
      Within (fun k r => 3 * ε k (mapRes k r)) := by
  simpa using Generator.parallel_indistinguishableWithin_of_reduction_le
    G (fun _ => 3) Within SrcWithin hsrc mapRes hwithin

end

end CslibFrontierTests.Crypto.ConcretePrgNisanNw
