/-
Copyright (c) 2026 Karn Seth, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Computability.Circuit.Boolean.Basic
public import CslibFrontier.Computability.Circuit.Boolean.Encoding
public import CslibFrontier.Computability.Circuit.Boolean.TC0
public import CslibFrontier.Computability.Circuit.Boolean.Threshold
public import CslibFrontier.Computability.Circuit.Boolean.Threshold.TC0NWReconstruction
public import CslibFrontier.Computability.Circuit.Boolean.Unbounded.Encoding
public import CslibFrontier.Computability.Circuit.FanIn
public import CslibFrontier.Computability.Circuit.Replication
public import CslibFrontier.Computability.Circuit.SatCount
public import CslibFrontier.Computability.Complexity.Classes.ArthurMerlin
public import CslibFrontier.Computability.Complexity.Classes.BPP.TargetedHSGRefutation
public import CslibFrontier.Computability.Complexity.Classes.EXP
public import CslibFrontier.Computability.Complexity.Classes.InfinitelyOften
public import CslibFrontier.Computability.Complexity.Classes.NQuasiP
public import CslibFrontier.Computability.Complexity.Classes.Oracle.Exponential
public import CslibFrontier.Computability.Complexity.Classes.Promise.Basic
public import CslibFrontier.Computability.Complexity.Classes.QuasiP
public import CslibFrontier.Computability.Complexity.Classes.Time
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.NthRoot.Defs
import Cslib.Foundations.Data.Polynomial.Monotone
import CslibFrontier.Computability.Circuit.Boolean.ACC0.CodeLength
import CslibFrontier.Computability.Circuit.Boolean.Combinators
import CslibFrontier.Computability.Circuit.Boolean.ConstDepth.Closure
import CslibFrontier.Computability.Circuit.Boolean.Encoding.PolyTime
import CslibFrontier.Computability.Circuit.Boolean.TCSubsetNC
import CslibFrontier.Computability.Circuit.Boolean.Threshold.IteratedArithmetic
import CslibFrontier.Computability.Circuit.Boolean.Unbounded.Decoding
import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.SmallWeights
import CslibFrontier.Computability.Circuit.Encoding.Combinators
import CslibFrontier.Computability.Circuit.Encoding.PolyTime
import CslibFrontier.Computability.Circuit.ReplicationDepth
import CslibFrontier.Computability.Complexity.Classes.ArthurMerlin.Amplification
import CslibFrontier.Computability.Complexity.Classes.EasyWitness.NEXPEqEXP
import CslibFrontier.Computability.Complexity.Classes.Hierarchy.NondeterministicExponentialTime
import CslibFrontier.Computability.Complexity.Classes.Inclusions
import CslibFrontier.Computability.Complexity.Classes.Padding.NondeterministicExponential
import CslibFrontier.Computability.Complexity.Classes.Time.Verifier
import CslibFrontier.Computability.Complexity.HardnessEncoding.PolyTime
import CslibFrontier.Computability.Complexity.Problems.CircuitValue.Completeness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolynomialPadding
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.TwoPow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString.Dot
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Crypto.Primitives.PRG.NisanWigderson.GreedyDesignSize
import CslibFrontier.Foundations.Analysis.SpecialFunctions.NthRoot
import CslibFrontier.Foundations.Data.Nat.LogRpow
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Log
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# `FP`-source black-box NW targeted HSG/`TC⁰` PRG, `TC⁰`-GapCAPP closure, and dense SAT search

This module connects `FP` multi-output hardness sources and the abstract targeted-HSG / refutation
framework (`TargetedHSGRefutation`) to black-box Nisan–Wigderson targeted HSGs and `TC⁰` PRGs,
closes `HasForallSubexpTC0GapCAPP` (and `HasQuantifiedSubexpTC0CAPP`) via `OR_16` error
amplification, and extracts a white-box deterministic dense De Morgan SAT witness finder
([ChenTell2019]; [ChenTell2021]; [ChenTellWilliams2023]; [Williams2014];
[ImpagliazzoKabanetsWigderson2002]):

1. **Canonical sentinel padding & slice truth tables (`ttSlice`, `padSentinel`):**
   Maps any input `x : List Bool` injectively to `padSentinel x len` of bit length `len` (when
   `|x| + 1 ≤ len`, and injectively for arbitrary `len`), and extracts the `⌊log₂ |y|⌋`-variable
   Boolean function `ttSlice F y` from `F y`.
2. **Non-uniform De Morgan hardness of `F ∈ FP` ⇒ black-box NW `TargetedHSGExists`**
   (`targetedHSGExists_of_instanceWise_FP_deMorgan_hard`,
   `frequentlyTargetedHSG_of_instanceWise_FP_deMorgan_hard`):
   A polynomial-time multi-output `F : List Bool → List Bool` whose slices `ttSlice F y` require
   non-uniform De Morgan circuits of size `2 ^ (γ * ⌊log₂ |y|⌋)` (`γ > 0`) for all sufficiently
   long `y` yields `TargetedHSGExists` via black-box Nisan–Wigderson reconstruction, hence
   `SingleWitnessRefuterExists`, `PromiseBPP encBits ⊆ PromiseP encBits`, and
   `BPP encBits = P encBits`. An infinitely-often variant yields `FrequentlyTargetedHSGExists` and
   `RP encBits ⊆ InfinitelyOften encBits (P encBits)`.
3. **Non-uniform `TC⁰` wire hardness of `F ∈ FP` ⇒ quasipolynomial targeted `TC⁰`-PRG & win-win**
   (`exists_quasipolyTargetedTC0PRG_of_instanceWise_tc0_hard`,
   `winWin_P_not_subset_TC0_or_quasipoly_derand_of_FP_tc0_hard`):
   Using `exists_thrCircuit_of_nw_distinguisher_multilinearXor` (`+18` depth), an `F ∈ FP` whose
   slices require `2 ^ (ε(d) * ⌊log₂ |y|⌋)` non-uniform `TC⁰` wires at every constant depth `d`
   produces an explicit `2 ^ O((log M) ^ 8)`-time targeted `TC⁰`-PRG and the win-win disjunction
   `P encBits ⊄ TC0 ∨ ∀ enc, (PromiseBPP enc ⊆ PromiseQP enc ∧ BPP enc ⊆ QP enc ∧`
   `MA enc ⊆ NQuasiP enc)`.
4. **Closure of `HasForallSubexpTC0GapCAPP` via `orAmp`** ([Williams2014];
   [ImpagliazzoKabanetsWigderson2002]; [ChenTell2019]):
   Applying `orAmp 16` (`(11/12) ^ 16 < 1/3`) to the Williams Lemma 3.1 De Morgan gate-consistency
   verifier closes `HasForallSubexpTC0GapCAPP` (and `HasQuantifiedSubexpTC0CAPP`) to unconditional
   `NEXP, NTIME(2 ^ (n ^ (1/t))), NE, E^NP ⊄ TC0`, along with the win-win subexponential
   nondeterministic derandomization (`MA ⊆ NSUBEXP`, `BPP ⊆ NSUBEXP`, and
   `PromiseBPP ⊆ promiseClass (NTIME (2 ^ ⌈n^ε⌉₊))`).
5. **White-box `Search-BPP ⊆ FP` dense SAT witness finder**
   (`exists_polyTime_deMorgan_dense_sat_finder_of_refutation`):
   From `SingleWitnessRefuterExists`, constructs an explicit deterministic polynomial-time
   algorithm mapping any De Morgan circuit `c = ⟨n, C⟩` (`Boolean.encCircuit 1`) with at least
   `2 ^ (n - 1)` satisfying assignments to a valid length-`n` satisfying assignment.

## Scope & deviation note

* **Deviation from `[ChenTell2021]` (Sections 2–3):** `[ChenTell2021]` derives targeted PRGs/HSGs
  from *uniform* hardness assumptions via non-black-box doubly-efficient interactive proofs / GKR
  reconstruction. Sections 2–3 here instead use the library's *black-box* Nisan–Wigderson
  reconstruction (`NisanWigderson`, `TC0NWReconstruction`) from *non-uniform* circuit / `TC⁰` wire
  hardness of an `FP` function `F` (which is equivalent to worst-case `E` hardness as in
  [ChenTell2019] for `TC⁰` bootstrapping and [ChenTellWilliams2023] for the targeted-HSG /
  refutation equivalence). Every theorem hypothesis states the non-uniform hardness condition
  explicitly; no uniform-hardness or non-black-box GKR claim is made.
* **Non-vacuity & conditional framing:** Every implication here is stated as a conditional theorem
  naming its exact hypothesis (`hhard`, `hGap`, `hQ`, `href`). The two `FP`-source hardness
  win-win/HSG theorems (`targetedHSGExists_of_instanceWise_FP_deMorgan_hard` and
  `winWin_P_not_subset_TC0_or_quasipoly_derand_of_FP_tc0_hard`) are logically equivalent to
  standard worst-case `E` circuit-lower-bound premises via `padSentinel` and `ttSlice`.
* **Deviation in `winWin_P_not_subset_TC0_or_subexp_nondet_derand_of_hasForallSubexpTC0GapCAPP`:**
  Instead of `P/poly`-advice deterministic derandomization (`BPP ⊆ DTIME(2^{n^ε})/O(n^c)`),
  zero-advice `HasForallSubexpTC0GapCAPP` yields nondeterministic `NSUBEXP` simulation of `MA`,
  `BPP`, and `PromiseBPP` (guessing and checking the `TC⁰` wire-evaluator circuit `E` via
  `orAmp 16`), which directly closes via IKW (`NEXP_eq_MA_of_NEXP_subset_PPoly`) to
  `NEXP, NTIME(2^{n^{1/t}}), NE, E^NP ⊄ TC0`.

## Main definitions

* `Cslib.Circuits.Boolean.Threshold.HasForallSubexpDepthGapCAPP`
* `Cslib.Circuits.Boolean.Threshold.HasForallSubexpTC0GapCAPP`
* `Cslib.Circuits.Boolean.Threshold.HasQuantifiedSubexpDepthCAPP`
* `Cslib.Circuits.Boolean.Threshold.HasQuantifiedSubexpTC0CAPP`
* `Cslib.Circuits.Boolean.Threshold.ttSlice`
* `Cslib.Circuits.Boolean.Threshold.padSentinel`
* `Cslib.Circuits.Boolean.Threshold.orAmp`

## Main results

* `Cslib.Circuits.Boolean.Threshold.targetedHSGExists_of_instanceWise_FP_deMorgan_hard`
* `Cslib.Circuits.Boolean.Threshold.frequentlyTargetedHSG_of_instanceWise_FP_deMorgan_hard`
* `Cslib.Circuits.Boolean.Threshold.exists_quasipolyTargetedTC0PRG_of_instanceWise_tc0_hard`
* `Cslib.Circuits.Boolean.Threshold.winWin_P_not_subset_TC0_or_quasipoly_derand_of_FP_tc0_hard`
* `Threshold.winWin_P_not_subset_TC0_or_subexp_nondet_derand_of_hasForallSubexpTC0GapCAPP`
* `Threshold.exists_mem_NEXP_NTIME_NE_ENP_notMem_TC0_of_hasForallSubexpTC0GapCAPP`
* `Threshold.exists_mem_NEXP_NTIME_NE_ENP_notMem_TC0_of_hasQuantifiedSubexpTC0CAPP`
* `Cslib.Circuits.Boolean.Threshold.exists_polyTime_deMorgan_dense_sat_finder_of_refutation`

## References

* [L. Chen, R. Tell, *Bootstrapping Results for Threshold Circuits "Just Beyond" Known Lower
  Bounds*][ChenTell2019]
* [L. Chen, R. Tell, *Hardness vs Randomness, Revised: Uniform, Non-Black-Box, and
  Instance-Wise*][ChenTell2021]
* [L. Chen, R. Tell, R. Williams, *Derandomization vs Refutation: A Unified Framework for
  Characterizing Derandomization*][ChenTellWilliams2023]
* [R. Impagliazzo, V. Kabanets, A. Wigderson, *In Search of an Easy Witness: Exponential Time vs.
  Probabilistic Polynomial Time*][ImpagliazzoKabanetsWigderson2002]
* [R. Williams, *Nonuniform ACC Circuit Lower Bounds*][Williams2014]
-/

public section

namespace Cslib.Circuits.Boolean.Threshold

open Filter Finset _root_.Turing.MultiTapeTM
open Cslib Cslib.BinaryField Cslib.BitString
open Cslib.Circuits Cslib.Circuits.Boolean
open Cslib.Complexity Cslib.HardnessEncoding Cslib.Crypto.PRG

attribute [local irreducible] ComputableInO


/-! ### Classical `TC⁰ = TC0Wires` normalization, universal simulation, and padding helpers -/

section ClassicalTC0Helpers

private def multMajorityCount (total count : ℕ) : Bool :=
  decide ((total + 1) / 2 ≤ count)

private theorem weightBound_sum_lt_two_pow (N : ℕ) :
    (N + 1) * SmallWeights.weightBound N + 1 < 2 ^ ((N + 2) ^ 2) := by
  have hfact : (N + 1).factorial ≤ (N + 1) ^ (N + 1) := Nat.factorial_le_pow _
  have hpow : N + 1 < 2 ^ (N + 1) := Nat.lt_two_pow_self
  have h1 : SmallWeights.weightBound N ≤ 2 ^ ((N + 1) * (N + 1)) := by
    rw [SmallWeights.weightBound, pow_mul]
    exact hfact.trans (Nat.pow_le_pow_left hpow.le _)
  have hprod : (N + 1) * SmallWeights.weightBound N ≤ 2 ^ (N + 1 + (N + 1) * (N + 1)) := by
    rw [pow_add]
    exact Nat.mul_le_mul hpow.le h1
  have hpos : 1 ≤ 2 ^ (N + 1 + (N + 1) * (N + 1)) := Nat.one_le_two_pow
  calc (N + 1) * SmallWeights.weightBound N + 1
      ≤ 2 ^ (N + 1 + (N + 1) * (N + 1)) + 2 ^ (N + 1 + (N + 1) * (N + 1)) :=
        Nat.add_le_add hprod hpos
    _ = 2 ^ (N + 1 + (N + 1) * (N + 1) + 1) := by rw [pow_succ]; ring
    _ < 2 ^ ((N + 2) ^ 2) := Nat.pow_lt_pow_right (by norm_num) (by nlinarith)

private def thrConstGate (n : ℕ) (b : Bool) : Circuit Threshold.signature n 1 :=
  Circuit.oneGate (σ := Threshold.signature) (.threshold 0 (if b then 0 else 1)) Fin.elim0

private theorem eval_thrConstGate (n : ℕ) (b : Bool) (x : BitString n) (o : Fin 1) :
    (thrConstGate n b).eval Threshold.interpretation x o = b := by
  cases b <;> simp [thrConstGate, Circuit.eval_oneGate, Threshold.interpretation, threshold,
    BitString.weight]

private theorem depth_thrConstGate (n : ℕ) (b : Bool) :
    (thrConstGate n b).depth = 1 :=
  Circuit.depth_oneGate _ _

private theorem size_thrConstGate (n : ℕ) (b : Bool) :
    (thrConstGate n b).size = 1 :=
  Circuit.size_oneGate _ _

private theorem totalFanIn_thrConstGate (n : ℕ) (b : Bool) :
    (thrConstGate n b).totalFanIn = 0 := by
  cases b <;> rfl

private def weightedBaseLayer (N : ℕ) : Circuit Threshold.signature N (2 + N + N) :=
  Circuit.pi fun idx : Fin (2 + N + N) =>
    if _h0 : idx.val = 0 then thrConstGate N false
    else if _h1 : idx.val = 1 then thrConstGate N true
    else if hlt : idx.val < 2 + N then
      Circuit.wiring Threshold.signature fun _ : Fin 1 => ⟨idx.val - 2, by omega⟩
    else
      Circuit.oneGate (σ := Threshold.signature) .not fun _ => ⟨idx.val - (2 + N), by omega⟩

private theorem depth_weightedBaseLayer_le (N : ℕ) :
    (weightedBaseLayer N).depth ≤ 1 := by
  refine Circuit.depth_pi_le _ fun idx => ?_
  split_ifs
  · exact (depth_thrConstGate N false).le
  · exact (depth_thrConstGate N true).le
  · simp [Circuit.depth_wiring]
  · simp [Circuit.depth_oneGate]

private theorem size_weightedBaseLayer_le (N : ℕ) :
    (weightedBaseLayer N).size ≤ 2 + N + N := by
  rw [weightedBaseLayer, Circuit.size_pi]
  refine (Finset.sum_le_card_nsmul Finset.univ _ 1 fun idx _ => ?_).trans (by simp)
  split_ifs
  · exact (size_thrConstGate N false).le
  · exact (size_thrConstGate N true).le
  · simp [Circuit.size_wiring]
  · simp [Circuit.size_oneGate]

private theorem totalFanIn_weightedBaseLayer_le (N : ℕ) :
    (weightedBaseLayer N).totalFanIn ≤ 2 + N + N := by
  rw [weightedBaseLayer, Circuit.totalFanIn, Circuit.cost_program_pi]
  refine (Finset.sum_le_card_nsmul Finset.univ _ 1 fun idx _ => ?_).trans (by simp)
  dsimp only
  by_cases h0 : idx.val = 0
  · rw [dite_eq_left h0]
    change (thrConstGate N false).totalFanIn ≤ 1; rw [totalFanIn_thrConstGate]; omega
  · rw [dite_eq_right h0]
    by_cases h1 : idx.val = 1
    · rw [dite_eq_left h1]
      change (thrConstGate N true).totalFanIn ≤ 1; rw [totalFanIn_thrConstGate]; omega
    · rw [dite_eq_right h1]
      by_cases hlt : idx.val < 2 + N
      · rw [dite_eq_left hlt, Circuit.cost_program_wiring]; omega
      · rw [dite_eq_right hlt, Circuit.cost_program_oneGate]

private theorem eval_weightedBaseLayer_zero (N : ℕ) (x : BitString N) :
    (weightedBaseLayer N).eval Threshold.interpretation x ⟨0, by omega⟩ = false := by
  rw [weightedBaseLayer, Circuit.eval_pi]
  simpa using eval_thrConstGate N false x 0

private theorem eval_weightedBaseLayer_one (N : ℕ) (x : BitString N) :
    (weightedBaseLayer N).eval Threshold.interpretation x ⟨1, by omega⟩ = true := by
  rw [weightedBaseLayer, Circuit.eval_pi]
  simpa using eval_thrConstGate N true x 0

private theorem eval_weightedBaseLayer_pos (N : ℕ) (x : BitString N) (i : Fin N) :
    (weightedBaseLayer N).eval Threshold.interpretation x ⟨2 + i.val, by omega⟩ = x i := by
  rw [weightedBaseLayer, Circuit.eval_pi]
  have h0 : 2 + i.val ≠ 0 := by omega
  have h1 : 2 + i.val ≠ 1 := by omega
  have hlt : 2 + i.val < 2 + N := by omega
  simp only [h0, h1, hlt, ↓reduceDIte, Circuit.eval_wiring, Function.comp_apply]
  congr 1; ext; simp

private theorem eval_weightedBaseLayer_neg (N : ℕ) (x : BitString N) (i : Fin N) :
    (weightedBaseLayer N).eval Threshold.interpretation x ⟨2 + N + i.val, by omega⟩ = !x i := by
  rw [weightedBaseLayer, Circuit.eval_pi]
  have h0 : 2 + N + i.val ≠ 0 := by omega
  have h1 : 2 + N + i.val ≠ 1 := by omega
  have hlt : ¬ (2 + N + i.val < 2 + N) := by omega
  simp only [h0, h1, hlt, ↓reduceDIte, Circuit.eval_oneGate, Threshold.interpretation]
  congr 2; ext; simp

private def weightedAddWire (N outW : ℕ) (u : Fin N → ℤ) (pad : ℕ)
    (idx : Fin ((N + 1) * outW)) : Fin (2 + N + N) :=
  let aj := finProdFinEquiv.symm idx
  if ha : aj.1.val < N then
    let i : Fin N := ⟨aj.1.val, ha⟩
    if ((u i).natAbs).testBit aj.2.val then
      if u i < 0 then ⟨2 + N + i.val, by omega⟩ else ⟨2 + i.val, by omega⟩
    else ⟨0, by omega⟩
  else
    if pad.testBit aj.2.val then ⟨1, by omega⟩ else ⟨0, by omega⟩

private def weightedAddPrep (N outW : ℕ) (u : Fin N → ℤ) (pad : ℕ) :
    Circuit Threshold.signature N ((N + 1) * outW) :=
  (Circuit.wiring Threshold.signature (weightedAddWire N outW u pad)).comp (weightedBaseLayer N)

private theorem equivFin_eq_of_testBit {w m : ℕ} (hm : m < 2 ^ w) (v : BitString w)
    (hv : ∀ j : Fin w, v j = m.testBit j.val) : (BitString.equivFin w v : ℕ) = m := by
  refine Nat.eq_of_testBit_eq fun k => ?_
  by_cases hk : k < w
  · exact (BitString.testBit_equivFin v ⟨k, hk⟩).trans (hv ⟨k, hk⟩)
  · have h1 : (BitString.equivFin w v : ℕ) < 2 ^ k :=
      lt_of_lt_of_le (BitString.equivFin w v).isLt
        (Nat.pow_le_pow_right two_pos (Nat.le_of_not_lt hk))
    have h2 : m < 2 ^ k :=
      lt_of_lt_of_le hm (Nat.pow_le_pow_right two_pos (Nat.le_of_not_lt hk))
    rw [Nat.testBit_lt_two_pow h1, Nat.testBit_lt_two_pow h2]

private theorem iteratedAddVal_weightedAddPrep {N outW : ℕ} {u : Fin N → ℤ} {pad : ℕ}
    (hu : ∀ i, (u i).natAbs < 2 ^ outW) (hpad : pad < 2 ^ outW) (x : BitString N) :
    Threshold.iteratedAddVal (N + 1) outW
        ((weightedAddPrep N outW u pad).eval Threshold.interpretation x) =
      (∑ i : Fin N, (u i).natAbs * (if u i < 0 then (!x i).toNat else (x i).toNat)) + pad := by
  unfold Threshold.iteratedAddVal
  rw [Fin.sum_univ_castSucc]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    let b : Bool := if u i < 0 then !x i else x i
    have hterm_lt : (u i).natAbs * b.toNat < 2 ^ outW := by
      cases b
      · simp
      · simpa using hu i
    refine (equivFin_eq_of_testBit hterm_lt _ fun j => ?_).trans (by
      dsimp only [b]; split_ifs <;> rfl)
    simp only [BitString.block_apply, weightedAddPrep, Circuit.eval_comp, Circuit.eval_wiring,
      Function.comp_apply, weightedAddWire, Equiv.symm_apply_apply, Fin.val_castSucc, i.isLt,
      ↓reduceDIte]
    have hfi : (⟨i.val, i.isLt⟩ : Fin N) = i := Fin.ext rfl
    rw [hfi]
    by_cases htb : ((u i).natAbs).testBit j.val = true
    · simp only [htb, ↓reduceIte]
      by_cases hneg : u i < 0
      · simp only [hneg, ↓reduceIte, eval_weightedBaseLayer_neg]
        dsimp only [b]; rw [ite_eq_left hneg]
        cases hxi : !x i <;> simp [htb]
      · simp only [hneg, ↓reduceIte, eval_weightedBaseLayer_pos]
        dsimp only [b]; rw [ite_eq_right hneg]
        cases hxi : x i <;> simp [htb]
    · have htbF : ((u i).natAbs).testBit j.val = false := Bool.eq_false_iff.2 htb
      simp only [htbF, Bool.false_eq_true, ↓reduceIte, eval_weightedBaseLayer_zero]
      cases b <;> simp [htbF]
  · refine equivFin_eq_of_testBit hpad _ fun j => ?_
    simp only [BitString.block_apply, weightedAddPrep, Circuit.eval_comp, Circuit.eval_wiring,
      Function.comp_apply, weightedAddWire, Equiv.symm_apply_apply, Fin.val_last,
      lt_self_iff_false, ↓reduceDIte]
    cases htb : pad.testBit j.val
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact eval_weightedBaseLayer_zero N x
    · simp only [↓reduceIte]; exact eval_weightedBaseLayer_one N x

private noncomputable def smallMajorityThr {N : ℕ} (mult : Fin N → ℕ) :
    Circuit Threshold.signature N 1 :=
  let h := SmallWeights.exists_small_threshold mult (((∑ i, mult i) + 1) / 2)
  let u := h.choose
  let θ := h.choose_spec.choose
  let outW := (N + 2) ^ 2
  let negSum : ℕ := ∑ i : Fin N, if u i < 0 then (u i).natAbs else 0
  let T_int : ℤ := θ + 1 + (negSum : ℤ)
  if T_int ≤ 0 then thrConstGate N true
  else if (2 ^ outW : ℤ) ≤ T_int then thrConstGate N false
  else
    let pad := 2 ^ outW - T_int.toNat
    ((Circuit.wiring Threshold.signature fun _ : Fin 1 => Fin.last outW).comp
      (Threshold.iteratedAddCircuit (N + 1) outW (outW + 1))).comp
      (weightedAddPrep N outW u pad)

private theorem computes_smallMajorityThr {N : ℕ} (mult : Fin N → ℕ) :
    (smallMajorityThr mult).Computes Threshold.interpretation
      (single (Unbounded.multInterpretation multMajorityCount (.gate N mult))) := by
  classical
  intro x
  funext o
  rw [Subsingleton.elim o 0]
  set h := SmallWeights.exists_small_threshold mult (((∑ i, mult i) + 1) / 2)
  set u := h.choose
  set θ := h.choose_spec.choose
  have hspec := h.choose_spec.choose_spec
  obtain ⟨hu_bd, hθ_bd, hiff⟩ := hspec
  set outW := (N + 2) ^ 2
  set negSum : ℕ := ∑ i : Fin N, if u i < 0 then (u i).natAbs else 0
  set posSum : ℕ := ∑ i : Fin N, (u i).natAbs * (if u i < 0 then (!x i).toNat else (x i).toNat)
  set T_int : ℤ := θ + 1 + (negSum : ℤ)
  have hWlt : (N + 1) * SmallWeights.weightBound N + 1 < 2 ^ outW := weightBound_sum_lt_two_pow N
  have hu_lt (i : Fin N) : (u i).natAbs < 2 ^ outW := by
    have h1 : (u i).natAbs ≤ SmallWeights.weightBound N :=
      Int.ofNat_le.1 (by simpa [Int.natCast_natAbs] using hu_bd i)
    have h2 : SmallWeights.weightBound N ≤ (N + 1) * SmallWeights.weightBound N :=
      Nat.le_mul_of_pos_left _ (Nat.succ_pos N)
    omega
  have hpos_lt : posSum < 2 ^ outW := by
    have h1 : posSum ≤ ∑ _i : Fin N, SmallWeights.weightBound N := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hbi : (u i).natAbs ≤ SmallWeights.weightBound N :=
        Int.ofNat_le.1 (by simpa [Int.natCast_natAbs] using hu_bd i)
      have hbit : (if u i < 0 then (!x i).toNat else (x i).toNat) ≤ 1 := by
        split_ifs <;> cases x i <;> decide
      exact (Nat.mul_le_mul hbi hbit).trans (by simp)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h1
    have h2 : N * SmallWeights.weightBound N ≤ (N + 1) * SmallWeights.weightBound N :=
      Nat.mul_le_mul_right _ (Nat.le_succ N)
    omega
  have hshift : (∑ i : Fin N, u i * ((x i).toNat : ℤ)) + (negSum : ℤ) = (posSum : ℤ) := by
    dsimp only [negSum, posSum]
    push_cast
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hneg : u i < 0
    · simp only [hneg, ↓reduceIte]
      have hui : u i = -((u i).natAbs : ℤ) := by
        have := Int.ofNat_natAbs_of_nonpos hneg.le; omega
      rw [hui]
      cases x i <;> simp
    · simp only [hneg, ↓reduceIte, add_zero, abs_of_nonneg (not_lt.1 hneg)]
  have htarget_iff : (((∑ i, mult i) + 1) / 2 ≤ Unbounded.multWeight mult x) ↔
      T_int ≤ (posSum : ℤ) := by
    unfold Unbounded.multWeight
    rw [hiff x]
    dsimp only [T_int, u, θ] at hshift ⊢
    omega
  change (if T_int ≤ 0 then thrConstGate N true
    else if (2 ^ outW : ℤ) ≤ T_int then thrConstGate N false
    else ((Circuit.wiring Threshold.signature fun _ : Fin 1 => Fin.last outW).comp
      (Threshold.iteratedAddCircuit (N + 1) outW (outW + 1))).comp
      (weightedAddPrep N outW u (2 ^ outW - T_int.toNat))).eval Threshold.interpretation x 0 =
    decide (((∑ i, mult i) + 1) / 2 ≤ Unbounded.multWeight mult x)
  rw [show decide (((∑ i, mult i) + 1) / 2 ≤ Unbounded.multWeight mult x) =
      decide (T_int ≤ (posSum : ℤ)) from decide_eq_decide.2 htarget_iff]
  by_cases hT0 : T_int ≤ 0
  · rw [ite_eq_left hT0, eval_thrConstGate]
    have hle : T_int ≤ (posSum : ℤ) := hT0.trans (Int.natCast_nonneg posSum)
    simp [hle]
  · rw [ite_eq_right hT0]
    by_cases hThi : (2 ^ outW : ℤ) ≤ T_int
    · rw [ite_eq_left hThi, eval_thrConstGate]
      have hnot : ¬ T_int ≤ (posSum : ℤ) := by
        have hposZ : (posSum : ℤ) < (2 ^ outW : ℤ) := by exact_mod_cast hpos_lt
        omega
      simp [hnot]
    · rw [ite_eq_right hThi]
      have hT_pos : 0 < T_int := lt_of_not_ge hT0
      have hT_lt_Z : T_int < (2 ^ outW : ℤ) := lt_of_not_ge hThi
      have hT_nat_eq : (T_int.toNat : ℤ) = T_int := Int.toNat_of_nonneg hT_pos.le
      have hT_nat_pos : 0 < T_int.toNat := by omega
      have hT_nat_lt : T_int.toNat < 2 ^ outW :=
        Int.ofNat_lt.1 (by simpa [hT_nat_eq] using hT_lt_Z)
      set pad := 2 ^ outW - T_int.toNat
      have hpad_lt : pad < 2 ^ outW := by omega
      rw [Circuit.eval_comp, Circuit.eval_comp, Circuit.eval_wiring, Function.comp_apply]
      have hev_add := Threshold.eval_iteratedAddCircuit (N + 1) outW (outW + 1)
        ((weightedAddPrep N outW u pad).eval Threshold.interpretation x) (Fin.last outW)
      rw [hev_add, iteratedAddVal_weightedAddPrep hu_lt hpad_lt x, Fin.val_last]
      have hsum_lt : posSum + pad < 2 ^ (outW + 1) := by rw [pow_succ]; omega
      have htb_iff : (posSum + pad).testBit outW = true ↔ 2 ^ outW ≤ posSum + pad := by
        rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
        have hdiv_lt : (posSum + pad) / 2 ^ outW < 2 := by
          rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos outW)]
          simpa [pow_succ'] using hsum_lt
        constructor
        · intro hmod
          have h1 : (posSum + pad) / 2 ^ outW = 1 := by
            rcases Nat.eq_zero_or_pos ((posSum + pad) / 2 ^ outW) with h0 | hpos
            · rw [h0] at hmod; simp at hmod
            · exact Nat.le_antisymm (Nat.lt_succ_iff.mp hdiv_lt) hpos
          have hle : 1 * 2 ^ outW ≤ ((posSum + pad) / 2 ^ outW) * 2 ^ outW :=
            Nat.mul_le_mul_right (2 ^ outW) (le_of_eq h1.symm)
          have hdm := Nat.div_mul_le_self (posSum + pad) (2 ^ outW)
          omega
        · intro hge
          have h1 : 1 ≤ (posSum + pad) / 2 ^ outW :=
            (Nat.le_div_iff_mul_le (Nat.two_pow_pos outW)).2 (by simpa using hge)
          have hEq : (posSum + pad) / 2 ^ outW = 1 :=
            Nat.le_antisymm (Nat.lt_succ_iff.mp hdiv_lt) h1
          simp [hEq]
      rw [Bool.eq_iff_iff, htb_iff, decide_eq_true_iff]
      omega

private theorem bounds_smallMajorityThr {N K : ℕ} (mult : Fin N → ℕ) (hK : N ≤ K) :
    (smallMajorityThr mult).depth ≤ 15 ∧
    (smallMajorityThr mult).size ≤
      30 * ((K + 2) ^ 2 + 2 * (K + 1) + 2) * (K + 2) ^ 2 +
        20 * ((K + 2) ^ 2 + 2) ^ 3 + 30 * ((K + 2) ^ 2 + 1) * (K + 2) + 20 + (2 + K + K) ∧
    (smallMajorityThr mult).totalFanIn ≤
      60 * ((K + 2) ^ 2 + 2 * (K + 1) + 2) * (K + 2) ^ 4 +
        20 * ((K + 2) ^ 2 + 2) ^ 3 + 100 * ((K + 2) ^ 2 + 1) * (K + 2) ^ 2 +
        20 * ((K + 2) ^ 2 + 2) * (K + 2) + 20 + (2 + K + K) := by
  unfold smallMajorityThr
  dsimp only
  split_ifs
  · refine ⟨by rw [depth_thrConstGate]; omega, by rw [size_thrConstGate]; omega,
      by rw [totalFanIn_thrConstGate]; omega⟩
  · refine ⟨by rw [depth_thrConstGate]; omega, by rw [size_thrConstGate]; omega,
      by rw [totalFanIn_thrConstGate]; omega⟩
  · set h := SmallWeights.exists_small_threshold mult (((∑ i, mult i) + 1) / 2)
    set u := h.choose
    set θ := h.choose_spec.choose
    set outW := (N + 2) ^ 2
    set pad := 2 ^ outW - (θ + 1 + ↑(∑ i : Fin N, if u i < 0 then (u i).natAbs else 0)).toNat
    have houtW : outW ≤ (K + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have hd_add := Threshold.depth_iteratedAddCircuit_le (N + 1) outW (outW + 1)
    have hs_add := Threshold.size_iteratedAddCircuit_le (N + 1) outW (outW + 1)
    have hf_add := Threshold.totalFanIn_iteratedAddCircuit_le (N + 1) outW (outW + 1)
    refine ⟨?_, ?_, ?_⟩
    · have h1 := Circuit.depth_comp_le
        ((Circuit.wiring Threshold.signature fun _ : Fin 1 => Fin.last outW).comp
          (Threshold.iteratedAddCircuit (N + 1) outW (outW + 1)))
        (weightedAddPrep N outW u pad)
      have h2 := Circuit.depth_comp_le
        (Circuit.wiring Threshold.signature fun _ : Fin 1 => Fin.last outW)
        (Threshold.iteratedAddCircuit (N + 1) outW (outW + 1))
      have h3 : (weightedAddPrep N outW u pad).depth ≤ 1 :=
        (Circuit.depth_comp_le _ _).trans (by
          rw [Circuit.depth_wiring, zero_add]; exact depth_weightedBaseLayer_le N)
      rw [Circuit.depth_wiring, zero_add] at h2
      have h13 : (((Circuit.wiring Threshold.signature fun _ : Fin 1 => Fin.last outW).comp
          (Threshold.iteratedAddCircuit (N + 1) outW (outW + 1))).comp
          (weightedAddPrep N outW u pad)).depth ≤ 15 := by omega
      exact h13
    · rw [Circuit.size_comp, Circuit.size_comp, Circuit.size_wiring, add_zero,
        weightedAddPrep, Circuit.size_comp, Circuit.size_wiring, add_zero]
      have hbase := (size_weightedBaseLayer_le N).trans (by omega : 2 + N + N ≤ 2 + K + K)
      refine (Nat.add_le_add hbase hs_add).trans ?_
      rw [Nat.add_comm]
      have hN1 : N + 1 ≤ K + 1 := by omega
      have hN2 : N + 1 + 1 ≤ K + 2 := by omega
      gcongr
    · rw [Circuit.totalFanIn, Circuit.cost_program_comp, Circuit.cost_program_comp,
        Circuit.cost_program_wiring, add_zero, weightedAddPrep, Circuit.cost_program_comp,
        Circuit.cost_program_wiring, add_zero]
      change (weightedBaseLayer N).totalFanIn +
        (Threshold.iteratedAddCircuit (N + 1) outW (outW + 1)).totalFanIn ≤ _
      have hbase := (totalFanIn_weightedBaseLayer_le N).trans (by omega : 2 + N + N ≤ 2 + K + K)
      refine (Nat.add_le_add hbase hf_add).trans ?_
      rw [Nat.add_comm]
      have hN1 : N + 1 ≤ K + 1 := by omega
      have hN2 : N + 1 + 1 ≤ K + 2 := by omega
      gcongr

private noncomputable def multToThr :
    (op : Unbounded.MultOp) → Circuit Threshold.signature op.arity 1
  | .ac op => Circuit.oneGate (σ := Threshold.signature) (Threshold.ofUnbounded op)
      (Fin.cast (Threshold.ofUnbounded.arity_eq op))
  | .gate _ mult => smallMajorityThr mult

private theorem computes_multToThr (op : Unbounded.MultOp) :
    (multToThr op).Computes Threshold.interpretation
      (single (Unbounded.multInterpretation multMajorityCount op)) := by
  cases op with
  | ac op =>
    intro x; funext o; rw [Subsingleton.elim o 0]
    simp only [multToThr, Circuit.eval_oneGate, single_apply, Unbounded.multInterpretation_ac]
    exact (Threshold.preserves_ofUnbounded.interpret_eq op _).trans (by congr 1)
  | gate _ mult => exact computes_smallMajorityThr mult

/-- **`TC0 = TC0Wires`**: every constant-depth polynomial-gate majority circuit has an equivalent
constant-depth polynomial-gate, polynomial-wire threshold circuit (via `Unbounded.multCircuit`,
`SmallWeights.exists_small_threshold`, and `Threshold.iteratedAddCircuit`). -/
private theorem TC0_eq_TC0Wires : TC0 = TC0Wires := by
  refine Set.Subset.antisymm (fun L hL => ?_) TC0Wires_subset_TC0
  rw [TC0Wires_eq_constDepthWires_threshold]
  obtain ⟨d, s, hs, hC⟩ := ConstDepth.mem_iff.1 hL
  let pSz (K : ℕ) : ℕ :=
    30 * ((K + 2) ^ 2 + 2 * (K + 1) + 2) * (K + 2) ^ 2 +
      20 * ((K + 2) ^ 2 + 2) ^ 3 + 30 * ((K + 2) ^ 2 + 1) * (K + 2) + 20 + (2 + K + K) + K + 1
  let pFi (K : ℕ) : ℕ :=
    60 * ((K + 2) ^ 2 + 2 * (K + 1) + 2) * (K + 2) ^ 4 +
      20 * ((K + 2) ^ 2 + 2) ^ 3 + 100 * ((K + 2) ^ 2 + 1) * (K + 2) ^ 2 +
      20 * ((K + 2) ^ 2 + 2) * (K + 2) + 20 + (2 + K + K) + K + 1
  have hpSz_mono : Monotone pSz := fun a b h => by dsimp only [pSz]; gcongr
  have hpFi_mono : Monotone pFi := fun a b h => by dsimp only [pFi]; gcongr
  refine ⟨15 * d, fun n => s n * pSz (n + s n) + s n * pFi (n + s n),
    by dsimp only [pSz, pFi]; fun_prop, fun n => ?_⟩
  obtain ⟨C, hCc, hCd, hCs⟩ := hC n
  let M := Unbounded.multCircuit C
  let D := M.simulate multToThr
  have hK : n + C.size ≤ n + s n := Nat.add_le_add_left hCs n
  have hbounds (op : Unbounded.MultOp) (hop : op.arity ≤ n + C.size) :
      (multToThr op).depth ≤ 15 ∧
      (multToThr op).size ≤ pSz (n + C.size) ∧
      (multToThr op).totalFanIn ≤ pFi (n + C.size) := by
    cases op with
    | ac op =>
      refine ⟨by simp [multToThr], by dsimp only [multToThr, pSz]; rw [Circuit.size_oneGate]; omega,
        ?_⟩
      dsimp only [multToThr, pFi]
      rw [Circuit.totalFanIn, Circuit.cost_program_oneGate]
      have har : Threshold.signature.Arity (Threshold.ofUnbounded op) = op.arity :=
        Threshold.ofUnbounded.arity_eq op
      rw [har]
      change op.arity ≤ _
      change op.arity ≤ n + C.size at hop
      omega
    | gate N mult =>
      obtain ⟨hd1, hs1, hf1⟩ := bounds_smallMajorityThr mult hop
      exact ⟨hd1, hs1.trans (by dsimp only [pSz]; omega), hf1.trans (by dsimp only [pFi]; omega)⟩
  refine ⟨D, ?_, ?_, ?_, ?_⟩
  · intro x
    have h1 := congrFun (Circuit.eval_simulate M multToThr computes_multToThr) x
    have h2 := congrFun (Unbounded.eval_multCircuit (G := multMajorityCount) (fun _ _ => rfl) C) x
    exact h1.trans (h2.trans (hCc x))
  · exact (Circuit.depth_simulate_le M multToThr).trans <|
      (Circuit.depthWith_le_mul_depth M fun k =>
        (hbounds _ (Unbounded.arity_lines_multCircuit_le C k)).1).trans <|
      Nat.mul_le_mul_left 15 ((Unbounded.depth_multCircuit_le C).trans hCd)
  · rw [Circuit.size_simulate, Program.cost_eq_sum]
    have hsum : (∑ k : Fin M.size, (multToThr (M.program.lines k).op).size) ≤
        M.size * pSz (n + C.size) := by
      calc (∑ k : Fin M.size, (multToThr (M.program.lines k).op).size)
          ≤ ∑ _k : Fin M.size, pSz (n + C.size) :=
            Finset.sum_le_sum fun k _ =>
              (hbounds _ (Unbounded.arity_lines_multCircuit_le C k)).2.1
        _ = M.size * pSz (n + C.size) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    change (∑ k : Fin M.size, (multToThr (M.program.lines k).op).size) ≤
        C.size * pSz (n + C.size) at hsum
    exact hsum.trans ((Nat.mul_le_mul hCs (hpSz_mono hK)).trans (Nat.le_add_right _ _))
  · rw [Circuit.totalFanIn_simulate, Program.cost_eq_sum]
    have hsum : (∑ k : Fin M.size, (multToThr (M.program.lines k).op).totalFanIn) ≤
        M.size * pFi (n + C.size) := by
      calc (∑ k : Fin M.size, (multToThr (M.program.lines k).op).totalFanIn)
          ≤ ∑ _k : Fin M.size, pFi (n + C.size) :=
            Finset.sum_le_sum fun k _ =>
              (hbounds _ (Unbounded.arity_lines_multCircuit_le C k)).2.2
        _ = M.size * pFi (n + C.size) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    change (∑ k : Fin M.size, (multToThr (M.program.lines k).op).totalFanIn) ≤
        C.size * pFi (n + C.size) at hsum
    exact hsum.trans ((Nat.mul_le_mul hCs (hpFi_mono hK)).trans (Nat.le_add_left _ _))

/-- Polynomial `Circuit.encCode Unbounded.encExtOp` bit-length bound from `C.size` and
`C.totalFanIn`, via `Unbounded.length_encCode_le_of_arity_le`. -/
private theorem length_encCode_ext_le_of_totalFanIn {n k : ℕ}
    (C : Circuit Unbounded.extSignature n k) :
    (Circuit.encCode Unbounded.encExtOp C.code).length ≤
      32 * (C.size + k + 1) * (C.totalFanIn + 1) * (n + C.size + 2) := by
  have hF : ∀ j : Fin C.size,
      Unbounded.extSignature.Arity (C.program.lines j).op ≤ C.totalFanIn := fun j => by
    rw [Circuit.totalFanIn, Program.cost_eq_sum]
    exact Finset.single_le_sum (f := fun k => Unbounded.extSignature.Arity (C.program.lines k).op)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  have h := Unbounded.length_encCode_le_of_arity_le C hF
  have h1 : n + C.size + 1 ≤ n + C.size + 2 := by omega
  calc (Circuit.encCode Unbounded.encExtOp C.code).length
      ≤ 32 * (C.totalFanIn + 1) * (n + C.size + 1) * (C.size + k + 1) := h
    _ = 32 * (C.size + k + 1) * (C.totalFanIn + 1) * (n + C.size + 1) := by ring
    _ ≤ 32 * (C.size + k + 1) * (C.totalFanIn + 1) * (n + C.size + 2) :=
        Nat.mul_le_mul_left _ h1

/-- Fixed-depth polynomial-wire `TC⁰` collapse of `P/poly` under `P ⊆ TC⁰` ([Williams2014],
Lemma 5.1). -/
private theorem exists_uniform_depth_TC0Wires_of_P_subset_TC0
    (hP : ∀ L : Language Bool, (L : Set (List Bool)) ∈ P encBits → L ∈ TC0) :
    ∃ d₀ : ℕ, ∀ L ∈ PPoly, ∃ s : ℕ → ℕ, PolynomiallyBounded s ∧ ∀ n,
      ∃ C : Circuit Unbounded.extSignature n 1,
        C.Computes (Unbounded.extInterpretation majority) (single (L.slice n)) ∧
        C.depth ≤ d₀ ∧ C.size ≤ s n ∧ C.totalFanIn ≤ s n := by
  have hEval_w : circuitEvalLanguage ∈ TC0Wires :=
    TC0_eq_TC0Wires ▸ hP circuitEvalLanguage circuitEvalLanguage_mem_P
  obtain ⟨d, sE, hsE, hU⟩ := hEval_w
  obtain ⟨cE, kE, hsE_le⟩ := polynomiallyBounded_iff_le.1 hsE
  refine ⟨d + 1, fun L hL => ?_⟩
  obtain ⟨Cfam, p, hp, hCfam⟩ := mem_PPoly_iff_exists_circuits.1 hL
  let Nbound : ℕ → ℕ := fun n => n + 124 * (p n + 1) * (n + p n + 2)
  refine ⟨fun n => cE * (Nbound n + 1) ^ kE + 2, by dsimp only [Nbound]; fun_prop, fun n => ?_⟩
  obtain ⟨hCs, hCc⟩ := hCfam n
  obtain ⟨U, hUc, hUd, hUs, hUw⟩ := hU ((evalPrefix (Cfam n)).length + n)
  let ρ : Fin ((evalPrefix (Cfam n)).length + n) → Fin n ⊕ Bool :=
    prependInputs (n := n) fun i : Fin (evalPrefix (Cfam n)).length => (evalPrefix (Cfam n))[i]
  obtain ⟨C, hC_eval, hC_d, hC_s, hC_w⟩ :=
    Unbounded.exists_comp_sources (I := Unbounded.extInterpretation majority) Unbounded.toExt U ρ
  have hNle : (evalPrefix (Cfam n)).length + n ≤ Nbound n := by
    have h1 := length_evalPrefix_le (Cfam n)
    have hlog : Nat.log 2 (n + (Cfam n).size + 1) + 1 ≤ n + p n + 2 :=
      Nat.add_le_add_right ((Nat.log_le_self 2 _).trans (by omega)) 1
    have h2 := Nat.mul_le_mul (Nat.mul_le_mul_left 124 (Nat.add_le_add_right hCs 1)) hlog
    dsimp only [Nbound]
    omega
  have hUs_le : U.size ≤ cE * (Nbound n + 1) ^ kE :=
    (hUs.trans (hsE_le _)).trans
      (Nat.mul_le_mul_left cE (Nat.pow_le_pow_left (Nat.add_le_add_right hNle 1) kE))
  have hUw_le : U.totalFanIn ≤ cE * (Nbound n + 1) ^ kE :=
    (hUw.trans (hsE_le _)).trans
      (Nat.mul_le_mul_left cE (Nat.pow_le_pow_left (Nat.add_le_add_right hNle 1) kE))
  refine ⟨C, fun x => ?_, by omega, by dsimp only; omega, by dsimp only; omega⟩
  funext o
  rw [Subsingleton.elim o 0, congrFun (hC_eval x) 0, Circuit.computes_single_iff.mp hUc,
    single_apply, Bool.eq_iff_iff, Language.slice_eq_true_iff]
  have hofFn : List.ofFn (substitute ρ x) = evalPrefix (Cfam n) ++ List.ofFn x := by
    dsimp only [ρ]
    rw [substitute_prependInputs, List.ofFn_fin_append]
    congr 1
    exact List.ofFn_getElem
  rw [hofFn, mem_circuitEvalLanguage_evalPrefix, ← Circuit.computes_single_iff.mp hCc x]

private theorem exists_mul_pow_le_two_pow_nthRoot (A d : ℕ) {r : ℕ} (hr : 1 ≤ r) :
    ∃ C₀ : ℕ, ∀ n : ℕ, A * (n + 1) ^ d ≤ C₀ * 2 ^ Nat.nthRoot r n + C₀ := by
  have hr0 : r ≠ 0 := by omega
  have hQev : ∀ᶠ n : ℕ in atTop, A * (n + 1) ^ d ≤ 2 ^ Nat.nthRoot r n := by
    have hlog := Nat.eventually_mul_log_add_pow_le_rpow (b := 2) Nat.one_lt_two 1 1 1
      (K := (A.size + d + 2 : ℝ)) (by positivity)
      (by positivity : (0 : ℝ) < (r : ℝ)⁻¹)
    filter_upwards [hlog] with n hln
    rw [pow_one] at hln
    have hnat : A * (n + 1) ^ d ≤ 2 ^ (A.size + d * (Nat.log 2 (n + 1) + 1)) := by
      rw [pow_add 2 A.size]
      refine Nat.mul_le_mul (Nat.lt_size_self A).le ?_
      exact (Nat.pow_le_pow_left
        (Nat.lt_pow_succ_log_self Nat.one_lt_two (n + 1)).le d).trans_eq
        (by rw [← pow_mul, mul_comm])
    refine hnat.trans (Nat.pow_le_pow_right two_pos ?_)
    have hreal : (((A.size + d * (Nat.log 2 (n + 1) + 1) : ℕ) : ℝ)) + 1 ≤
        (n : ℝ) ^ ((r : ℝ)⁻¹) := by
      push_cast at hln ⊢
      have : (0 : ℝ) ≤ (Nat.log 2 (n + 1) : ℝ) := Nat.cast_nonneg _
      nlinarith
    have hlt := Real.rpow_lt_natCast_nthRoot_add_one r n hr0
    have hlt' : (((A.size + d * (Nat.log 2 (n + 1) + 1) : ℕ) : ℝ)) <
        (Nat.nthRoot r n : ℝ) := by
      linarith
    exact (Nat.cast_lt.mp hlt').le
  obtain ⟨N_q, hN_q⟩ := eventually_atTop.1 hQev
  refine ⟨max 1 (A * (N_q + 1) ^ d), fun n => ?_⟩
  by_cases hn : N_q ≤ n
  · have h1 := hN_q n hn
    have h2 : 1 ≤ max 1 (A * (N_q + 1) ^ d) := le_max_left _ _
    have h3 : 2 ^ Nat.nthRoot r n ≤ max 1 (A * (N_q + 1) ^ d) * 2 ^ Nat.nthRoot r n :=
      Nat.le_mul_of_pos_left _ (by omega)
    omega
  · have h1 : A * (n + 1) ^ d ≤ A * (N_q + 1) ^ d :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) d)
    exact h1.trans ((le_max_right 1 _).trans (Nat.le_add_left _ _))

/-- Polynomial padding transfer for `TC⁰` from `NTIME (2 ^ Nat.nthRoot t n)`. -/
private theorem NEXP_subset_TC0_of_NTIME_two_pow_nthRoot_subset_TC0 {t : ℕ} (ht : 1 ≤ t)
    (h : ∀ L : Language Bool,
      (L : Set (List Bool)) ∈ NTIME encBits (fun n => 2 ^ Nat.nthRoot t n) → L ∈ TC0) :
    ∀ L : Language Bool, (L : Set (List Bool)) ∈ NEXP encBits → L ∈ TC0 := by
  intro L hL
  obtain ⟨k, hk⟩ := mem_NEXP_iff.1 hL
  have hk1 : (L : Set (List Bool)) ∈ NTIME encBits (fun n => 2 ^ n ^ (k + 1)) :=
    NTIME_mono_of_le_mul_add (C := 2) (fun n => by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · have : 2 ^ 0 ^ k ≤ 2 := by
          rcases Nat.eq_zero_or_pos k with rfl | hk0 <;> simp [*]
        omega
      · have : 2 ^ n ^ k ≤ 2 ^ n ^ (k + 1) :=
          Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right hn (by omega))
        omega) hk
  set e : ℕ := t * (k + 2)
  have hpad_nt : polynomialPadded (L : Set (List Bool)) e ∈
      NTIME encBits (fun n => 2 ^ Nat.nthRoot t n) := by
    classical
    obtain ⟨V, c, hV, hc⟩ := exists_verifier_of_mem_NTIME hk1
    let guard (x : List Bool) : Bool := decide (((undelimit x).length + 1) ^ e ≤ x.length)
    let ex (x : List Bool) : ℕ := (undelimit x).length ^ (k + 1) + (c + 1)
    let ℓ (x : List Bool) : ℕ := if guard x then 2 ^ ex x else 0
    let V' (p : List Bool × List Bool) : Bool := if guard p.1 then V (undelimit p.1, p.2) else false
    have hLbd (m : ℕ) : c * 2 ^ m ^ (k + 1) + c ≤ 2 ^ (m ^ (k + 1) + (c + 1)) := by
      have hc' : c ≤ 2 ^ c := Nat.lt_two_pow_self.le
      have h1 : 1 ≤ 2 ^ m ^ (k + 1) := Nat.one_le_two_pow
      calc c * 2 ^ m ^ (k + 1) + c
          ≤ 2 ^ c * 2 ^ m ^ (k + 1) + 2 ^ c * 2 ^ m ^ (k + 1) :=
            Nat.add_le_add (Nat.mul_le_mul_right _ hc') (hc'.trans (Nat.le_mul_of_pos_right _ h1))
        _ = 2 ^ (m ^ (k + 1) + (c + 1)) := by ring
    have he_pos : 1 ≤ e := Nat.mul_pos ht (by omega)
    have he_eq : e = (e - 1) + 1 := by omega
    have hset : polynomialPadded (L : Set (List Bool)) e =
        {x | ∃ w : List Bool, w.length = ℓ x ∧ V' (x, w) = true} := by
      rw [he_eq]
      simpa only [← he_eq] using polynomialPadded_eq_setOf_exists (k := e - 1)
        (t := fun n => 2 ^ n ^ (k + 1))
        (Lc := fun m => 2 ^ (m ^ (k + 1) + (c + 1))) hc hLbd
    rw [hset]
    have hex_poly : ComputableInPolyTime ex encBits encUnary := by simp only [ex]; fun_prop
    obtain ⟨Tex, Sex, hTex, hSex, hexO⟩ := hex_poly.exists_computableInO
    obtain ⟨Cex1, dex1, hCex1⟩ := hTex.exists_le
    obtain ⟨Cex2, dex2, hCex2⟩ := hSex.exists_le
    let Cex : ℕ := Cex1 + Cex2
    let dex : ℕ := max dex1 dex2 + 2
    have hdex1 : dex1 ≤ dex := (le_max_left dex1 dex2).trans (by dsimp only [dex]; omega)
    have hdex2 : dex2 ≤ dex := (le_max_right dex1 dex2).trans (by dsimp only [dex]; omega)
    have hexp : ComputableInO (fun x => 2 ^ ex x) encBits encUnary
        (fun x => Cex * (x.length + 1) ^ dex + 4 ^ ex x)
        (fun x => Cex * (x.length + 1) ^ dex + 2 ^ ex x) :=
      (ComputableInO.unary_two_pow.comp hexO).mono_le
        (fun x => by
          have h1 : Tex x ≤ Cex * (x.length + 1) ^ dex :=
            (hCex1 x).trans (Nat.mul_le_mul (Nat.le_add_right _ _)
              (Nat.pow_le_pow_right (Nat.succ_pos _) hdex1))
          have h2 : (ex x + 1) * 2 ^ ex x ≤ 4 ^ ex x := by
            rw [show (4 : ℕ) = 2 * 2 from rfl, mul_pow]
            exact Nat.mul_le_mul_right _ (ex x).lt_two_pow_self
          omega)
        (fun x => by
          have h1 : Sex x ≤ Cex * (x.length + 1) ^ dex :=
            (hCex2 x).trans (Nat.mul_le_mul (Nat.le_add_left _ _)
              (Nat.pow_le_pow_right (Nat.succ_pos _) hdex2))
          omega)
    have hguard := computableInO_polynomialPaddingGuard e
    have hℓ := hguard.ite hexp (ComputableInO.const (encIn := encBits) (encMid := encUnary) 0)
    have hpair := (ComputableInO.undelimit.comp (ComputableInO.fst encBits encBits)).prod
      (ComputableInO.snd encBits encBits)
    have hV' := (hguard.comp (ComputableInO.fst encBits encBits)).ite (hV.comp hpair)
      (ComputableInO.const (encIn := encProd encBits encBits) (encMid := encBool) false)
    have ht0 : t ≠ 0 := by omega
    obtain ⟨CQ, hCQ⟩ := exists_mul_pow_le_two_pow_nthRoot (Cex + 14) dex ht
    refine setOf_exists_mem_NTIME (ℓ := ℓ) (V := V') hℓ hV'
      (C := CQ + 4 ^ (c + 1) + 4 * 2 ^ (c + 1)) fun x w hw => ?_
    simp only [Function.comp_apply, encBits_apply, length_encProd] at hw ⊢
    set n := x.length with hn
    set m := (undelimit x).length with hm
    have hmn : m ≤ n := length_undelimit_le x
    have hQ := hCQ n
    rw [add_mul] at hQ
    have hsq : n + 1 ≤ (n + 1) ^ 2 := Nat.le_self_pow (by norm_num) _
    have hpow2 : (n + 1) ^ 2 ≤ (n + 1) ^ dex :=
      Nat.pow_le_pow_right (Nat.succ_pos n) (by dsimp only [dex]; omega)
    have h14 : 14 * (n + 1) ^ 2 ≤ 14 * (n + 1) ^ dex := Nat.mul_le_mul_left 14 hpow2
    by_cases hg : (m + 1) ^ e ≤ n
    · simp only [ℓ, guard, ← hn, ← hm, decide_eq_true_eq, hg, ↓reduceIte] at hw ⊢
      have hroot_ge : (m + 1) ^ (k + 2) ≤ Nat.nthRoot t n := by
        rw [Nat.le_nthRoot_iff ht0, ← pow_mul, mul_comm (k + 2) t]
        exact hg
      have hmk : 2 * m ^ (k + 1) ≤ Nat.nthRoot t n := by
        rcases Nat.eq_zero_or_pos m with h0 | h0
        · simp [h0, Nat.zero_pow (Nat.succ_pos k)]
        · calc 2 * m ^ (k + 1) ≤ (m + 1) * (m + 1) ^ (k + 1) :=
              Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) (k + 1))
            _ = (m + 1) ^ (k + 2) := (pow_succ' _ _).symm
            _ ≤ Nat.nthRoot t n := hroot_ge
      have hs : m ^ (k + 1) ≤ Nat.nthRoot t n := by omega
      have h2e : 2 ^ ex x ≤ 2 ^ (c + 1) * 2 ^ Nat.nthRoot t n := by
        change 2 ^ (m ^ (k + 1) + (c + 1)) ≤ _
        rw [pow_add, Nat.mul_comm]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right two_pos hs)
      have h4e : 4 ^ ex x ≤ 4 ^ (c + 1) * 2 ^ Nat.nthRoot t n := by
        change 4 ^ (m ^ (k + 1) + (c + 1)) ≤ _
        rw [pow_add, Nat.mul_comm]
        refine Nat.mul_le_mul_left _ ?_
        calc 4 ^ m ^ (k + 1) = 2 ^ (2 * m ^ (k + 1)) := by rw [pow_mul]; norm_num
          _ ≤ 2 ^ Nat.nthRoot t n := Nat.pow_le_pow_right two_pos hmk
      have h4_2e : 4 * 2 ^ ex x ≤ 4 * 2 ^ (c + 1) * 2 ^ Nat.nthRoot t n := by
        rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 4 h2e
      have hpoly :
          n + (n + 1) ^ 2 + (2 * n + 1 + (n + 1) ^ 2 + (2 * n + 1 + n + (2 * n + 1) + (2 * m + 1)))
            ≤ 14 * (n + 1) ^ 2 := by nlinarith
      calc n + ((n + 1) ^ 2 + (Cex * (n + 1) ^ dex + 4 ^ ex x)) +
            (2 * n + 1 + w.length + (n + 1) ^ 2 +
              (2 * n + 1 + w.length + n + (2 * n + 1 + w.length) + (2 * m + 1 + w.length)))
          = (n + (n + 1) ^ 2 +
                (2 * n + 1 + (n + 1) ^ 2 + (2 * n + 1 + n + (2 * n + 1) + (2 * m + 1)))) +
              Cex * (n + 1) ^ dex + 4 ^ ex x + 4 * 2 ^ ex x := by rw [hw]; ring
        _ ≤ 14 * (n + 1) ^ dex + Cex * (n + 1) ^ dex +
              4 ^ (c + 1) * 2 ^ Nat.nthRoot t n + 4 * 2 ^ (c + 1) * 2 ^ Nat.nthRoot t n :=
            Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (hpoly.trans h14) le_rfl) h4e) h4_2e
        _ ≤ (CQ * 2 ^ Nat.nthRoot t n + CQ) +
              4 ^ (c + 1) * 2 ^ Nat.nthRoot t n + 4 * 2 ^ (c + 1) * 2 ^ Nat.nthRoot t n := by
            have hQ' : 14 * (n + 1) ^ dex + Cex * (n + 1) ^ dex ≤
                CQ * 2 ^ Nat.nthRoot t n + CQ := by
              rw [Nat.add_comm]; exact hQ
            exact Nat.add_le_add (Nat.add_le_add hQ' le_rfl) le_rfl
        _ ≤ (CQ + 4 ^ (c + 1) + 4 * 2 ^ (c + 1)) * 2 ^ Nat.nthRoot t n +
              (CQ + 4 ^ (c + 1) + 4 * 2 ^ (c + 1)) := by
            have hring : (CQ + 4 ^ (c + 1) + 4 * 2 ^ (c + 1)) * 2 ^ Nat.nthRoot t n +
                (CQ + 4 ^ (c + 1) + 4 * 2 ^ (c + 1)) =
                (CQ * 2 ^ Nat.nthRoot t n + CQ) + 4 ^ (c + 1) * 2 ^ Nat.nthRoot t n +
                  4 * 2 ^ (c + 1) * 2 ^ Nat.nthRoot t n + (4 ^ (c + 1) + 4 * 2 ^ (c + 1)) := by ring
            rw [hring]
            exact Nat.le_add_right _ _
    · simp only [ℓ, guard, ← hn, ← hm, decide_eq_true_eq, hg, ↓reduceIte] at hw ⊢
      have hpoly :
          n + ((n + 1) ^ 2 + n) + (2 * n + 1 + 0 + (n + 1) ^ 2 + (2 * n + 1 + 0))
            ≤ 14 * (n + 1) ^ 2 := by nlinarith
      calc n + ((n + 1) ^ 2 + n) + (2 * n + 1 + w.length + (n + 1) ^ 2 + (2 * n + 1 + w.length))
          ≤ 14 * (n + 1) ^ dex := by rw [hw]; exact hpoly.trans h14
        _ ≤ Cex * (n + 1) ^ dex + 14 * (n + 1) ^ dex := Nat.le_add_left _ _
        _ ≤ CQ * 2 ^ Nat.nthRoot t n + CQ := hQ
        _ ≤ (CQ + 4 ^ (c + 1) + 4 * 2 ^ (c + 1)) * 2 ^ Nat.nthRoot t n +
              (CQ + 4 ^ (c + 1) + 4 * 2 ^ (c + 1)) := by
            have hring : (CQ + 4 ^ (c + 1) + 4 * 2 ^ (c + 1)) * 2 ^ Nat.nthRoot t n +
                (CQ + 4 ^ (c + 1) + 4 * 2 ^ (c + 1)) =
                (CQ * 2 ^ Nat.nthRoot t n + CQ) +
                  ((4 ^ (c + 1) + 4 * 2 ^ (c + 1)) * 2 ^ Nat.nthRoot t n +
                    (4 ^ (c + 1) + 4 * 2 ^ (c + 1))) := by ring
            rw [hring]
            exact Nat.le_add_right _ _
  have hpad_tc0 : (polynomialPadded (L : Set (List Bool)) e : Language Bool) ∈ TC0 :=
    h _ hpad_nt
  let padSub (n : ℕ) : Fin (2 * n + 1 + (n + 1) ^ e) → Fin n ⊕ Bool := fun j =>
    (frameWiring n ((n + 1) ^ e) j).elim (appendInputs fun _ => true) .inr
  refine ConstDepth.of_substitute Unbounded.toExt
    (N := fun n => 2 * n + 1 + (n + 1) ^ e) (by fun_prop) padSub (fun n x => ?_) hpad_tc0
  rw [Bool.eq_iff_iff]
  refine Language.slice_eq_true_iff.trans (Iff.trans ?_ Language.slice_eq_true_iff.symm)
  have hsub : List.ofFn (substitute (padSub n) x) =
      delimit (List.ofFn x) ++ List.replicate ((n + 1) ^ e) true := by
    dsimp only [padSub]
    rw [substitute_bind, substitute_appendInputs, ofFn_substitute_frameWiring, List.ofFn_const]
  rw [hsub]
  exact (delimit_append_replicate_mem_polynomialPadded_iff (by simp)).symm

private theorem exists_mem_NEXP_NTIME_NE_ENP_notMem_TC0_of_winWin_MA_NTIME_two_pow
    (hwin : (¬ ∀ A : Language Bool, (A : Set (List Bool)) ∈ P encBits → A ∈ TC0) ∨
      MA encBits ⊆ NTIME encBits (fun n => 2 ^ (1 * n))) :
    (∃ A : Language Bool, (A : Set (List Bool)) ∈ NEXP encBits ∧ A ∉ TC0) ∧
    (∀ t : ℕ, 1 ≤ t →
      ∃ A : Language Bool,
        (A : Set (List Bool)) ∈ NTIME encBits (fun n => 2 ^ Nat.nthRoot t n) ∧ A ∉ TC0) ∧
    (∃ A : Language Bool, (A : Set (List Bool)) ∈ NE encBits ∧ A ∉ TC0) ∧
    (∃ A : Language Bool, (A : Set (List Bool)) ∈ ENP encBits ∧ A ∉ TC0) := by
  have hNEXP : ∃ A : Language Bool, (A : Set (List Bool)) ∈ NEXP encBits ∧ A ∉ TC0 := by
    by_contra hAll
    push Not at hAll
    have hP : ∀ A : Language Bool, (A : Set (List Bool)) ∈ P encBits → A ∈ TC0 := fun A hA =>
      hAll A (EXP_subset_NEXP (E_subset_EXP (P_subset_E hA)))
    have hNEXP_PPoly : ∀ A : Language Bool, (A : Set (List Bool)) ∈ NEXP encBits → A ∈ PPoly :=
      fun A hA => NC_subset_PPoly 1 (TC0_subset_NC_one (hAll A hA))
    have hNEXP_eq_MA : NEXP encBits = MA encBits :=
      NEXP_eq_MA_of_NEXP_subset_PPoly hNEXP_PPoly
    rcases hwin with hnoP | hMA_nt
    · exact hnoP hP
    · obtain ⟨H, hH_NE, hH_not⟩ := exists_mem_NE_notMem_NTIME_two_pow 1
      exact hH_not (hMA_nt (hNEXP_eq_MA ▸ NE_subset_NEXP hH_NE))
  have hNTIME : ∀ t : ℕ, 1 ≤ t →
      ∃ A : Language Bool,
        (A : Set (List Bool)) ∈ NTIME encBits (fun n => 2 ^ Nat.nthRoot t n) ∧ A ∉ TC0 := by
    intro t ht
    by_contra hAll
    push Not at hAll
    obtain ⟨A, hA_NEXP, hA_not⟩ := hNEXP
    exact hA_not (NEXP_subset_TC0_of_NTIME_two_pow_nthRoot_subset_TC0 ht hAll A hA_NEXP)
  have hNE : ∃ A : Language Bool, (A : Set (List Bool)) ∈ NE encBits ∧ A ∉ TC0 := by
    obtain ⟨A, hA, hnot⟩ := hNTIME 1 le_rfl
    have h1 (n : ℕ) : Nat.nthRoot 1 n = n := by
      have hle : (Nat.nthRoot 1 n) ^ 1 ≤ n := Nat.pow_nthRoot_le (Or.inl (by decide))
      have hlt : n < (Nat.nthRoot 1 n + 1) ^ 1 := Nat.lt_pow_nthRoot_add_one (by decide) n
      rw [pow_one] at hle hlt; omega
    have hA1 : (A : Set (List Bool)) ∈ NTIME encBits (fun n => 2 ^ (1 * n)) := by
      simpa only [one_mul, h1] using hA
    exact ⟨A, Set.mem_iUnion.2 ⟨1, hA1⟩, hnot⟩
  obtain ⟨A_NE, hA_NE, hA_not⟩ := hNE
  exact ⟨hNEXP, hNTIME, ⟨A_NE, hA_NE, hA_not⟩, ⟨A_NE, NE_subset_ENP encBits hA_NE, hA_not⟩⟩

end ClassicalTC0Helpers

section QuantifiedTC0CAPP

/-- Majority-amplified `TC⁰` circuit on `t * n` inputs: runs `t` disjoint copies of `C` via
`Circuit.replicateScalar` and takes their majority in a single top gate (`depth + 1`,
`totalFanIn = t * C.totalFanIn + t`). -/
private def ampMajorityCircuit {n : ℕ} (t : ℕ) (C : Circuit Unbounded.extSignature n 1) :
    Circuit Unbounded.extSignature (t * n) 1 :=
  (Circuit.oneGate (σ := Unbounded.extSignature) (.gate t) id).comp (C.replicateScalar t)

private theorem eval_ampMajorityCircuit {n : ℕ} (t : ℕ) (C : Circuit Unbounded.extSignature n 1)
    (x : BitString (t * n)) :
    (ampMajorityCircuit t C).eval (Unbounded.extInterpretation majority) x 0 =
      majority t fun j =>
        C.eval (Unbounded.extInterpretation majority) (BitString.block x j) 0 := by
  simp only [ampMajorityCircuit, Circuit.eval_comp, Circuit.eval_oneGate,
    Unbounded.extInterpretation_gate, id_eq, Circuit.eval_replicateScalar]
  rfl

private theorem depth_ampMajorityCircuit_le {n : ℕ} (t : ℕ)
    (C : Circuit Unbounded.extSignature n 1) :
    (ampMajorityCircuit t C).depth ≤ C.depth + 1 := by
  unfold ampMajorityCircuit
  have h1 := Circuit.depth_comp_le (Circuit.oneGate (σ := Unbounded.extSignature) (.gate t) id)
    (C.replicateScalar t)
  have h2 := Circuit.depth_replicateScalar_le C t
  rw [Circuit.depth_oneGate] at h1
  omega

private theorem size_ampMajorityCircuit {n : ℕ} (t : ℕ) (C : Circuit Unbounded.extSignature n 1) :
    (ampMajorityCircuit t C).size = t * C.size + 1 := by
  simp only [ampMajorityCircuit, Circuit.size_comp, Circuit.size_replicateScalar,
    Circuit.size_oneGate]

private theorem totalFanIn_ampMajorityCircuit {n : ℕ} (t : ℕ)
    (C : Circuit Unbounded.extSignature n 1) :
    (ampMajorityCircuit t C).totalFanIn = t * C.totalFanIn + t := by
  unfold ampMajorityCircuit Circuit.totalFanIn Circuit.replicateScalar
  rw [Circuit.cost_program_comp, Circuit.cost_program_oneGate, Circuit.cost_program_pi]
  have hterm : ∀ j : Fin t,
      (C.comp (Circuit.wiring Unbounded.extSignature
        fun i : Fin n => finProdFinEquiv (j, i))).program.cost Unbounded.extSignature.Arity =
        C.program.cost Unbounded.extSignature.Arity := fun _ => by
    rw [Circuit.cost_program_comp, Circuit.cost_program_wiring, zero_add]
  rw [Finset.sum_congr rfl fun j _ => hterm j, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]

/-- Elementary rational Chernoff/Markov bound for independent biased trials:
if `#B * 3 ≤ N` (failure probability `≤ 1 / 3`) and `t = 12 * u`, then the fraction of `t`-tuples
with at least `t / 2` failures is at most `2 ^ (-u)` (using `2 * 4 ^ 12 ≤ 2 ^ 6 * 3 ^ 12`). -/
private theorem two_pow_mul_card_many_bad_le {α : Type*} [Fintype α] [DecidableEq α]
    (B : Finset α) (hB : 3 * #B ≤ Fintype.card α) (u : ℕ) :
    2 ^ u * #{xs : Fin (12 * u) → α | 6 * u ≤ #{j : Fin (12 * u) | xs j ∈ B}} ≤
      (Fintype.card α) ^ (12 * u) := by
  set t := 12 * u
  set N := Fintype.card α
  have hmgf : (∑ xs : Fin t → α, 2 ^ #{j : Fin t | xs j ∈ B}) = (N + #B) ^ t := by
    have hterm (xs : Fin t → α) :
        2 ^ #{j : Fin t | xs j ∈ B} = ∏ j : Fin t, if xs j ∈ B then 2 else 1 := by
      rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
    simp_rw [hterm]
    rw [← Fintype.prod_sum (fun (_ : Fin t) (a : α) => if a ∈ B then (2 : ℕ) else 1)]
    have hinner : (∑ a : α, if a ∈ B then (2 : ℕ) else 1) = N + #B := by
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul, mul_one]
      have hsplit := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset α))
        (fun a => a ∈ B)
      have hB' : #{a : α | a ∈ B} = #B := by
        convert rfl; ext a; simp
      rw [hB', Finset.card_univ] at hsplit
      omega
    simp only [hinner, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hmarkov : 2 ^ (6 * u) * #{xs : Fin t → α | 6 * u ≤ #{j : Fin t | xs j ∈ B}} ≤
      (N + #B) ^ t := by
    rw [← hmgf]
    calc 2 ^ (6 * u) * #{xs : Fin t → α | 6 * u ≤ #{j : Fin t | xs j ∈ B}}
        = ∑ _xs ∈ Finset.univ.filter (fun xs : Fin t → α => 6 * u ≤ #{j : Fin t | xs j ∈ B}),
            2 ^ (6 * u) := by
          rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ xs ∈ Finset.univ.filter (fun xs : Fin t → α => 6 * u ≤ #{j : Fin t | xs j ∈ B}),
            2 ^ #{j : Fin t | xs j ∈ B} :=
          Finset.sum_le_sum fun xs hxs =>
            Nat.pow_le_pow_right two_pos (Finset.mem_filter.mp hxs).2
      _ ≤ ∑ xs : Fin t → α, 2 ^ #{j : Fin t | xs j ∈ B} :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  have hnum : 2 * 4 ^ 12 ≤ 2 ^ 6 * 3 ^ 12 := by decide
  have h3NB : (3 * (N + #B)) ^ t ≤ (4 * N) ^ t :=
    Nat.pow_le_pow_left (by omega) t
  have h3pow : 0 < 3 ^ t := by positivity
  refine Nat.le_of_mul_le_mul_right ?_ h3pow
  have hstep1 :
      2 ^ u * #{xs : Fin t → α | 6 * u ≤ #{j : Fin t | xs j ∈ B}} * 3 ^ t * 2 ^ (6 * u) ≤
        (2 ^ u * 4 ^ t) * N ^ t := by
    calc 2 ^ u * #{xs : Fin t → α | 6 * u ≤ #{j : Fin t | xs j ∈ B}} * 3 ^ t * 2 ^ (6 * u)
        = 2 ^ u * 3 ^ t *
            (2 ^ (6 * u) * #{xs : Fin t → α | 6 * u ≤ #{j : Fin t | xs j ∈ B}}) := by
          ring
      _ ≤ 2 ^ u * 3 ^ t * (N + #B) ^ t := Nat.mul_le_mul_left _ hmarkov
      _ = 2 ^ u * (3 * (N + #B)) ^ t := by rw [mul_pow]; ring
      _ ≤ 2 ^ u * (4 * N) ^ t := Nat.mul_le_mul_left _ h3NB
      _ = (2 ^ u * 4 ^ t) * N ^ t := by rw [mul_pow]; ring
  have hstep2 : 2 ^ u * 4 ^ t ≤ 2 ^ (6 * u) * 3 ^ t := by
    have hpow := Nat.pow_le_pow_left hnum u
    rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul] at hpow
    simpa only [t, mul_comm 12 u, mul_comm 6 u] using hpow
  have hstep3 : (2 ^ u * 4 ^ t) * N ^ t ≤ (N ^ t * 3 ^ t) * 2 ^ (6 * u) := by
    calc (2 ^ u * 4 ^ t) * N ^ t ≤ (2 ^ (6 * u) * 3 ^ t) * N ^ t :=
          Nat.mul_le_mul_right _ hstep2
      _ = (N ^ t * 3 ^ t) * 2 ^ (6 * u) := by ring
  exact Nat.le_of_mul_le_mul_right (hstep1.trans hstep3) (Nat.two_pow_pos (6 * u))

/-- **Exact exponential amplification of `ampMajorityCircuit`**: for `t = 12 * u` (`u ≥ 1`),
if `C` accepts at least `2 / 3` of its inputs, then `ampMajorityCircuit (12 * u) C` rejects at most
a `2 ^ (-u)` fraction of its `12 * u * n`-bit inputs; if `C` accepts at most `1 / 3` of its inputs,
then `ampMajorityCircuit (12 * u) C` accepts at most a `2 ^ (-u)` fraction of its inputs. -/
private theorem satCount_ampMajorityCircuit_exceptional_le {n : ℕ} (u : ℕ)
    (C : Circuit Unbounded.extSignature n 1) :
    let I := Unbounded.extInterpretation majority
    let t := 12 * u
    (2 * 2 ^ n ≤ 3 * C.satCount I →
      2 ^ u * (2 ^ (t * n) - (ampMajorityCircuit t C).satCount I) ≤ 2 ^ (t * n)) ∧
    (3 * C.satCount I ≤ 2 ^ n →
      2 ^ u * (ampMajorityCircuit t C).satCount I ≤ 2 ^ (t * n)) := by
  intro I t
  set f : BitString n → Bool := fun x => C.eval I x 0
  have hsc_C : C.satCount I = #{x : BitString n | f x = true} := rfl
  have hsc_amp : (ampMajorityCircuit t C).satCount I =
      #{x : BitString (t * n) | majority t (fun j => f (BitString.block x j)) = true} := by
    unfold Circuit.satCount
    refine congrArg Finset.card (Finset.filter_congr fun x _ => ?_)
    rw [eval_ampMajorityCircuit]
  have hcard_blocks (P : (Fin t → BitString n) → Prop) [DecidablePred P] :
      #{x : BitString (t * n) | P (fun j => BitString.block x j)} =
        #{xs : Fin t → BitString n | P xs} :=
    Finset.card_equiv BitString.blocksEquiv fun x => by simp
  constructor
  · intro hge
    let B : Finset (BitString n) := Finset.univ.filter fun x => f x = false
    have hsplit_C := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (BitString n))) (fun x => f x = true)
    have hB_eq : #B = 2 ^ n - C.satCount I := by
      have hneg : #{x : BitString n | ¬ f x = true} = #B :=
        congrArg Finset.card (Finset.filter_congr fun x _ => by cases f x <;> decide)
      rw [Finset.card_univ, BitString.card] at hsplit_C
      rw [hsc_C]
      omega
    have hB3 : 3 * #B ≤ Fintype.card (BitString n) := by
      rw [BitString.card, hB_eq]; omega
    have hamp_le : 2 ^ (t * n) - (ampMajorityCircuit t C).satCount I ≤
        #{xs : Fin t → BitString n | 6 * u ≤ #{j : Fin t | xs j ∈ B}} := by
      have hsplit_A := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (BitString (t * n))))
        (fun x => majority t (fun j => f (BitString.block x j)) = true)
      rw [Finset.card_univ, BitString.card, ← hsc_amp] at hsplit_A
      have hsub_eq : 2 ^ (t * n) - (ampMajorityCircuit t C).satCount I =
          #{x : BitString (t * n) | ¬ majority t (fun j => f (BitString.block x j)) = true} := by
        omega
      rw [hsub_eq, hcard_blocks (fun xs => ¬ majority t (fun j => f (xs j)) = true)]
      refine Finset.card_le_card fun xs hxs => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxs ⊢
      have hmaj : ¬ (t + 1) / 2 ≤ #{j : Fin t | f (xs j) = true} := by
        simpa only [majority, threshold_apply, BitString.weight, decide_eq_true_eq] using hxs
      have hsp := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin t)))
        (fun j => f (xs j) = true)
      have hBxs : #{j : Fin t | xs j ∈ B} = #{j : Fin t | ¬ f (xs j) = true} :=
        congrArg Finset.card (Finset.filter_congr fun j _ => by
          simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]; cases f (xs j) <;> decide)
      rw [Finset.card_univ, Fintype.card_fin] at hsp
      rw [hBxs]
      have ht_eq : t = 12 * u := rfl
      omega
    have hbd := two_pow_mul_card_many_bad_le B hB3 u
    rw [BitString.card, ← pow_mul, mul_comm n t] at hbd
    exact (Nat.mul_le_mul_left _ hamp_le).trans hbd
  · intro hle
    let B : Finset (BitString n) := Finset.univ.filter fun x => f x = true
    have hB3 : 3 * #B ≤ Fintype.card (BitString n) := by
      rw [BitString.card]; exact hle
    have hamp_le : (ampMajorityCircuit t C).satCount I ≤
        #{xs : Fin t → BitString n | 6 * u ≤ #{j : Fin t | xs j ∈ B}} := by
      rw [hsc_amp, hcard_blocks (fun xs => majority t (fun j => f (xs j)) = true)]
      refine Finset.card_le_card fun xs hxs => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxs ⊢
      have hmaj : (t + 1) / 2 ≤ #{j : Fin t | f (xs j) = true} := by
        simpa only [majority, threshold_apply, BitString.weight, decide_eq_true_eq] using hxs
      have hBxs : #{j : Fin t | xs j ∈ B} = #{j : Fin t | f (xs j) = true} :=
        congrArg Finset.card (Finset.filter_congr fun j _ => by
          simp only [B, Finset.mem_filter, Finset.mem_univ, true_and])
      rw [hBxs]
      have ht_eq : t = 12 * u := rfl
      omega
    have hbd := two_pow_mul_card_many_bad_le B hB3 u
    rw [BitString.card, ← pow_mul, mul_comm n t] at hbd
    exact (Nat.mul_le_mul_left _ hamp_le).trans hbd

private theorem computableInPolyTime_range_nat {α : Type} {enc : α ↪ List Bool} {k : α → ℕ}
    (hk : ComputableInPolyTime k enc encUnary) :
    ComputableInPolyTime (fun a => List.range (k a)) enc (encList encNat) := by
  open ComputableInPolyTime in
  exact reencodeList (encA := encUnary) (encA' := encNat) (unary_range' hk) unary_to_binary

private theorem computableInPolyTime_replicateScalar_code {α : Type} {enc : α ↪ List Bool}
    {n : α → ℕ} {c : (a : α) → Circuit Unbounded.extSignature (n a) 1} {t : α → ℕ}
    (hn : ComputableInPolyTime n enc encUnary)
    (ht : ComputableInPolyTime t enc encUnary)
    (hc : ComputableInPolyTime (fun a => (c a).code) enc (Circuit.encCode Unbounded.encExtOp)) :
    ComputableInPolyTime (fun a => ((c a).replicateScalar (t a)).code) enc
      (Circuit.encCode Unbounded.encExtOp) := by
  open ComputableInPolyTime in
  have htn : ComputableInPolyTime (fun a => t a * n a) enc encNat :=
    unary_to_binary.comp (unary_mul.comp (ht.prod hn))
  let encQ := Circuit.encWithFinUnary enc t
  have hqView : ComputableInPolyTime (fun q : Σ a, Fin (t a) => (q.1, q.2.val))
      encQ (encProd enc encUnary) :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have hfst : ComputableInPolyTime (fun q : Σ a, Fin (t a) => q.1) encQ enc :=
    (fst enc encUnary).comp hqView
  have hsnd : ComputableInPolyTime (fun q : Σ a, Fin (t a) => q.2.val) encQ encUnary :=
    (snd enc encUnary).comp hqView
  have hq_tn : ComputableInPolyTime (fun q : Σ a, Fin (t a) => t q.1 * n q.1) encQ encNat :=
    htn.comp hfst
  have hq_n : ComputableInPolyTime (fun q : Σ a, Fin (t a) => n q.1) encQ encUnary :=
    hn.comp hfst
  have hq_c : ComputableInPolyTime (fun q : Σ a, Fin (t a) => (c q.1).code) encQ
      (Circuit.encCode Unbounded.encExtOp) :=
    hc.comp hfst
  have hwire : ComputableInPolyTime
      (fun q : Σ a, Fin (t a) =>
        (Circuit.wiring Unbounded.extSignature
          fun i : Fin (n q.1) => finProdFinEquiv (q.2, i)).code)
      encQ (Circuit.encCode Unbounded.encExtOp) := by
    refine Circuit.computableInPolyTime_code_wiring hq_n ?_
    let encR := Circuit.encWithFinUnary encQ (fun q => n q.1)
    have hrView : ComputableInPolyTime
        (fun r : Σ q : Σ a, Fin (t a), Fin (n q.1) => (r.1, r.2.val))
        encR (encProd encQ encUnary) :=
      ComputableInPolyTime.of_eq fun _ => rfl
    have hr1 : ComputableInPolyTime (fun r : Σ q : Σ a, Fin (t a), Fin (n q.1) => r.1)
        encR encQ :=
      (fst encQ encUnary).comp hrView
    have hr2 : ComputableInPolyTime (fun r : Σ q : Σ a, Fin (t a), Fin (n q.1) => r.2.val)
        encR encUnary :=
      (snd encQ encUnary).comp hrView
    have hcalc : ComputableInPolyTime
        (fun r : Σ q : Σ a, Fin (t a), Fin (n q.1) => r.1.2.val * n r.1.1 + r.2.val)
        encR encNat :=
      unary_to_binary.comp
        (unary_add' (unary_mul.comp ((hsnd.comp hr1).prod (hq_n.comp hr1))) hr2)
    exact hcalc.of_enc_eq fun r => congrArg encNat <| by
      simp only [finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_mk]
      ring
  have hcomp_q : ComputableInPolyTime
      (fun q : Σ a, Fin (t a) =>
        ((c q.1).comp (Circuit.wiring Unbounded.extSignature
          fun i : Fin (n q.1) => finProdFinEquiv (q.2, i))).code)
      encQ (Circuit.encCode Unbounded.encExtOp) :=
    Circuit.computableInPolyTime_code_comp hq_tn hq_c hwire
  exact Circuit.computableInPolyTime_code_pi htn ht hcomp_q

private theorem computableInPolyTime_extCircuit_arity :
    ComputableInPolyTime (fun c : Σ n, Circuit Unbounded.extSignature n 1 => c.1)
      (Unbounded.encExtCircuit 1) encUnary :=
  (ComputableInPolyTime.fst encUnary (Circuit.encCode Unbounded.encExtOp)).comp
    (Circuit.computableInPolyTime_arity_code (σ := Unbounded.extSignature) Unbounded.encExtOp 1)

private theorem computableInPolyTime_extCircuit_code :
    ComputableInPolyTime (fun c : Σ n, Circuit Unbounded.extSignature n 1 => c.2.code)
      (Unbounded.encExtCircuit 1) (Circuit.encCode Unbounded.encExtOp) :=
  (ComputableInPolyTime.snd encUnary (Circuit.encCode Unbounded.encExtOp)).comp
    (Circuit.computableInPolyTime_arity_code (σ := Unbounded.extSignature) Unbounded.encExtOp 1)

/-- Polynomial-time circuit code compiler for `ampMajorityCircuit` on `Unbounded.encExtCircuit 1`:
given a `ComputableInPolyTime` repetition count `t(c)` in unary, produces the encoded circuit
`⟨t c * c.1, ampMajorityCircuit (t c) c.2⟩` in polynomial time. -/
private theorem computableInPolyTime_ampMajorityCircuit
    {t : (Σ n, Circuit Unbounded.extSignature n 1) → ℕ}
    (ht : ComputableInPolyTime t (Unbounded.encExtCircuit 1) encUnary) :
    ComputableInPolyTime
      (fun c : Σ n, Circuit Unbounded.extSignature n 1 =>
        (⟨t c * c.1, ampMajorityCircuit (t c) c.2⟩ : Σ n, Circuit Unbounded.extSignature n 1))
      (Unbounded.encExtCircuit 1) (Unbounded.encExtCircuit 1) := by
  open ComputableInPolyTime in
  let encC := Unbounded.encExtCircuit 1
  have hn := computableInPolyTime_extCircuit_arity
  have hcode := computableInPolyTime_extCircuit_code
  have htn : ComputableInPolyTime (fun c : Σ n, Circuit Unbounded.extSignature n 1 => t c * c.1)
      encC encUnary :=
    unary_mul.comp (ht.prod hn)
  have hrep : ComputableInPolyTime
      (fun c : Σ n, Circuit Unbounded.extSignature n 1 => (c.2.replicateScalar (t c)).code)
      encC (Circuit.encCode Unbounded.encExtOp) :=
    computableInPolyTime_replicateScalar_code hn ht hcode
  have hgate : ComputableInPolyTime
      (fun c : Σ n, Circuit Unbounded.extSignature n 1 =>
        (Circuit.oneGate (σ := Unbounded.extSignature) (.gate (t c)) id).code)
      encC (Circuit.encCode Unbounded.encExtOp) := by
    have hop : ComputableInPolyTime
        (fun c : Σ n, Circuit Unbounded.extSignature n 1 =>
          (Unbounded.ExtOp.gate (t c) : Unbounded.ExtOp))
        encC Unbounded.encExtOp :=
      (unary_add' (unary_mul.comp ((const 3).prod ht)) (const 3)).of_enc_eq fun _ => rfl
    have hpair : ComputableInPolyTime
        (fun c : Σ n, Circuit Unbounded.extSignature n 1 =>
          (Unbounded.ExtOp.gate (t c), List.range (t c)))
        encC (Circuit.encGate Unbounded.encExtOp) :=
      hop.prod (computableInPolyTime_range_nat ht)
    have hgates : ComputableInPolyTime
        (fun c : Σ n, Circuit Unbounded.extSignature n 1 =>
          [(Unbounded.ExtOp.gate (t c), List.range (t c))])
        encC (encList (Circuit.encGate Unbounded.encExtOp)) :=
      (ComputableInPolyTime.cons (Circuit.encGate Unbounded.encExtOp)).comp (hpair.prod (const []))
    have hout : ComputableInPolyTime
        (fun c : Σ n, Circuit Unbounded.extSignature n 1 => [t c])
        encC (encList encNat) :=
      (ComputableInPolyTime.cons encNat).comp ((unary_to_binary.comp ht).prod (const []))
    exact (hgates.prod hout).of_enc_eq fun c =>
      congrArg (Circuit.encCode Unbounded.encExtOp) <| by
        simp only [Circuit.code_oneGate]
        congr 1
        · congr 1
          congr 1
          refine List.ext_getElem (by simp) fun i _ _ => by simp
  have htop : ComputableInPolyTime
      (fun c : Σ n, Circuit Unbounded.extSignature n 1 => (ampMajorityCircuit (t c) c.2).code)
      encC (Circuit.encCode Unbounded.encExtOp) :=
    Circuit.computableInPolyTime_code_comp (unary_to_binary.comp htn) hgate hrep
  exact (htn.prod htop).of_enc_eq fun _ => rfl

/-- In `Circuit.encCircuit encOp m`, total incoming wire count `c.2.totalFanIn` is bounded by
the encoded circuit length `(Circuit.encCircuit encOp m c).length`. -/
private theorem totalFanIn_le_length_encCircuit {σ : Signature.{0}}
    (encOp : σ.Op ↪ List Bool) {m : ℕ}
    (c : Σ n, Circuit σ n m) :
    c.2.totalFanIn ≤ (Circuit.encCircuit encOp m c).length := by
  have hlen_list {α : Type} (e : α ↪ List Bool) (l : List α) : l.length ≤ (encList e l).length := by
    induction l with
    | nil => simp [encList]
    | cons a t ih =>
      simp only [encList_cons, List.length_append, List.length_cons, length_delimit]
      omega
  have hprog : ∀ {n g : ℕ} (p : Program σ n g),
      p.cost σ.Arity ≤ (encList (Circuit.encGate encOp) p.code).length := by
    intro n g p
    induction p with
    | empty => simp [Program.cost, Program.code]
    | gate q line ih =>
      rw [Program.cost_gate, Program.code_gate, encList_append, List.length_append,
        encList_cons, List.length_append, length_delimit]
      have hw : σ.Arity line.op ≤ (Circuit.encGate encOp line.code).length := by
        have h1 := hlen_list encNat line.code.2
        have h2 : σ.Arity line.op ≤ (encList encNat line.code.2).length := by
          simpa only [Line.code, List.length_ofFn] using h1
        simp only [Circuit.encGate, encProd_apply, List.length_append]
        omega
      omega
  have htop : (encList (Circuit.encGate encOp) c.2.program.code).length ≤
      (Circuit.encCircuit encOp m c).length := by
    simp only [Circuit.encCircuit_apply, Circuit.encCode, Circuit.code, encProd_apply,
      List.length_append, length_delimit]
    omega
  exact (hprog c.2.program).trans htop

/-- **Fixed-depth subexponential `TC⁰` gap CAPP** (Chen–Tell [ChenTell2019]): for fixed depth
`d`, every encoding-length exponent `k`, and every root exponent `r ≥ 1`, there is a deterministic
`O(2 ^ Nat.nthRoot r n)`-time/space algorithm on `Unbounded.encExtCircuit 1` distinguishing
depth-`≤ d`, `(Unbounded.encExtCircuit 1 c).length ≤ (c.1 + 1) ^ k` `TC⁰` circuits with acceptance
probability `≥ 2 / 3` from those with acceptance probability `≤ 1 / 3`. -/
@[expose] def HasForallSubexpDepthGapCAPP (d : ℕ) : Prop :=
  ∀ (k r : ℕ), 1 ≤ r →
    ∃ (dec : (Σ n, Circuit Unbounded.extSignature n 1) → Bool)
      (T : (Σ n, Circuit Unbounded.extSignature n 1) → ℕ) (C₀ : ℕ),
      ComputableInO dec (Unbounded.encExtCircuit 1) encBool T T ∧
      ∀ c, c.2.depth ≤ d → (Unbounded.encExtCircuit 1 c).length ≤ (c.1 + 1) ^ k →
        (2 * 2 ^ c.1 ≤ 3 * c.2.satCount (Unbounded.extInterpretation majority) → dec c = true) ∧
        (3 * c.2.satCount (Unbounded.extInterpretation majority) ≤ 2 ^ c.1 → dec c = false) ∧
        T c ≤ C₀ * 2 ^ Nat.nthRoot r c.1 + C₀

/-- **All-depth subexponential `TC⁰` gap CAPP** (Chen–Tell [ChenTell2019]): for every constant
depth `d`, encoding-length exponent `k`, and root exponent `r ≥ 1`, there is a deterministic
`O(2 ^ Nat.nthRoot r n)`-time/space algorithm on `Unbounded.encExtCircuit 1` distinguishing
depth-`≤ d`, `(Unbounded.encExtCircuit 1 c).length ≤ (c.1 + 1) ^ k` `TC⁰` circuits with acceptance
probability `≥ 2 / 3` from those with acceptance probability `≤ 1 / 3`. -/
@[expose] def HasForallSubexpTC0GapCAPP : Prop :=
  ∀ d : ℕ, HasForallSubexpDepthGapCAPP d

/-- **Fixed-depth quantified subexponential `TC⁰`-CAPP** (Tell, STOC 2018; Chen–Tell
[ChenTell2019]): for fixed depth `d`, there exist size/wire excess `α > 0` and exceptional-input
exponent `δ ∈ (0, 1)` such that for every `r ≥ 1`, there is a deterministic
`O(2 ^ Nat.nthRoot r m)`-time and space algorithm on `Unbounded.encExtCircuit 1` distinguishing
depth-`≤ d` circuits with `size ≤ m ^ (1 + α)` gates and `totalFanIn ≤ m ^ (1 + α)` wires having
at most `2 ^ (m - ⌊m ^ (1 - δ)⌋₊)` rejecting inputs from those having at most
`2 ^ (m - ⌊m ^ (1 - δ)⌋₊)` accepting inputs (for all sufficiently large `m`). Bounding both `size`
and `totalFanIn` ensures polynomial encoding length `O(m ^ (1 + α) log m)` and prevents vacuous
dummy `0`-arity gates. -/
@[expose] def HasQuantifiedSubexpDepthCAPP (d : ℕ) : Prop :=
  ∃ (α δ : ℝ) (M₀ : ℕ), 0 < α ∧ 0 < δ ∧ δ < 1 ∧
    ∀ r : ℕ, 1 ≤ r →
      ∃ (dec : (Σ m, Circuit Unbounded.extSignature m 1) → Bool)
        (T : (Σ m, Circuit Unbounded.extSignature m 1) → ℕ) (C₀ : ℕ),
        ComputableInO dec (Unbounded.encExtCircuit 1) encBool T T ∧
        ∀ c, M₀ ≤ c.1 → c.2.depth ≤ d →
          (c.2.size : ℝ) ≤ (c.1 : ℝ) ^ (1 + α) →
          (c.2.totalFanIn : ℝ) ≤ (c.1 : ℝ) ^ (1 + α) →
          (2 ^ ⌊(c.1 : ℝ) ^ (1 - δ)⌋₊ *
              (2 ^ c.1 - c.2.satCount (Unbounded.extInterpretation majority)) ≤ 2 ^ c.1 →
            dec c = true) ∧
          (2 ^ ⌊(c.1 : ℝ) ^ (1 - δ)⌋₊ *
              c.2.satCount (Unbounded.extInterpretation majority) ≤ 2 ^ c.1 →
            dec c = false) ∧
          T c ≤ C₀ * 2 ^ Nat.nthRoot r c.1 + C₀

/-- **Quantified subexponential `TC⁰`-CAPP** (Tell, STOC 2018; Chen–Tell [ChenTell2019]):
`HasQuantifiedSubexpDepthCAPP d` for every constant depth `d`. -/
@[expose] def HasQuantifiedSubexpTC0CAPP : Prop :=
  ∀ d : ℕ, HasQuantifiedSubexpDepthCAPP d

private theorem nthRoot_mul_pow_le {r ℓ n : ℕ} (hr : 1 ≤ r) (hℓ : 1 ≤ ℓ) :
    Nat.nthRoot (r * (ℓ + 2)) (12 * n ^ (ℓ + 1)) ≤ Nat.nthRoot r n + 12 := by
  have hr0 : r ≠ 0 := by omega
  have htot0 : r * (ℓ + 2) ≠ 0 := by positivity
  by_cases h12 : 12 ≤ n
  · have hmul : 12 * n ^ (ℓ + 1) ≤ n ^ (ℓ + 2) := by
      have hp : n ^ (ℓ + 2) = n * n ^ (ℓ + 1) := by rw [pow_succ']
      rw [hp]
      exact Nat.mul_le_mul_right _ h12
    have hle : Nat.nthRoot (r * (ℓ + 2)) (12 * n ^ (ℓ + 1)) ≤ Nat.nthRoot r n := by
      rw [Nat.le_nthRoot_iff hr0]
      have hpow := Nat.pow_nthRoot_le (n := r * (ℓ + 2)) (a := 12 * n ^ (ℓ + 1)) (Or.inl htot0)
      rw [pow_mul] at hpow
      have hcmp : ((Nat.nthRoot (r * (ℓ + 2)) (12 * n ^ (ℓ + 1))) ^ r) ^ (ℓ + 2) ≤ n ^ (ℓ + 2) :=
        hpow.trans hmul
      exact le_of_pow_le_pow_left₀ (by omega) (Nat.zero_le _) hcmp
    omega
  · have hn_le : n ≤ 12 := by omega
    have hpow : 12 * n ^ (ℓ + 1) ≤ 12 ^ (ℓ + 2) := by
      have hp : 12 ^ (ℓ + 2) = 12 * 12 ^ (ℓ + 1) := by rw [pow_succ']
      rw [hp]
      exact Nat.mul_le_mul_left 12 (Nat.pow_le_pow_left hn_le (ℓ + 1))
    have hle : Nat.nthRoot (r * (ℓ + 2)) (12 * n ^ (ℓ + 1)) ≤ 12 := by
      have h1 : (Nat.nthRoot (r * (ℓ + 2)) (12 * n ^ (ℓ + 1))) ^ (r * (ℓ + 2)) ≤ 12 ^ (ℓ + 2) :=
        (Nat.pow_nthRoot_le (Or.inl htot0)).trans hpow
      have h2 : 12 ^ (ℓ + 2) ≤ 12 ^ (r * (ℓ + 2)) :=
        Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_left _ hr)
      exact le_of_pow_le_pow_left₀ htot0 (Nat.zero_le _) (h1.trans h2)
    omega

private theorem nthRoot_add_le {r n K : ℕ} (hr : 1 ≤ r) :
    Nat.nthRoot r (n + K) ≤ Nat.nthRoot r n + K + 1 := by
  have hr0 : r ≠ 0 := by omega
  have hpow : n + K < (Nat.nthRoot r n + K + 1) ^ r := by
    have hlt := Nat.lt_pow_nthRoot_add_one hr0 n
    have hsub : (Nat.nthRoot r n + 1) ^ r + K ≤ (Nat.nthRoot r n + 1 + K) ^ r := by
      clear hlt
      induction K with
      | zero => simp
      | succ m ih =>
        have hlt' : (Nat.nthRoot r n + 1 + m) ^ r < (Nat.nthRoot r n + 1 + m + 1) ^ r :=
          Nat.pow_lt_pow_left (Nat.lt_succ_self _) hr0
        have heq' : Nat.nthRoot r n + 1 + (m + 1) = Nat.nthRoot r n + 1 + m + 1 := by omega
        rw [heq']
        omega
    have heq : Nat.nthRoot r n + 1 + K = Nat.nthRoot r n + K + 1 := by omega
    rw [heq] at hsub
    omega
  by_contra hge
  have hge' : Nat.nthRoot r n + K + 1 ≤ Nat.nthRoot r (n + K) := by omega
  have hp := (Nat.pow_le_pow_left hge' r).trans (Nat.pow_nthRoot_le (Or.inl hr0))
  omega

private theorem exists_poly_le_two_pow_nthRoot (C d r : ℕ) (hr : 1 ≤ r) :
    ∃ M : ℕ, ∀ n : ℕ, C * (n + 1) ^ d ≤ M * 2 ^ Nat.nthRoot r n + M := by
  have hr0 : r ≠ 0 := by omega
  have hev : ∀ᶠ n : ℕ in atTop, C * (n + 1) ^ d ≤ 2 ^ Nat.nthRoot r n := by
    have hlog := Nat.eventually_mul_log_add_pow_le_rpow (b := 2) Nat.one_lt_two 1 1 1
      (K := (C.size + d + 2 : ℝ)) (by positivity) (by positivity : (0 : ℝ) < (r : ℝ)⁻¹)
    filter_upwards [hlog] with n hln
    rw [pow_one] at hln
    have hnat : C * (n + 1) ^ d ≤ 2 ^ (C.size + d * (Nat.log 2 (n + 1) + 1)) := by
      rw [pow_add]
      refine Nat.mul_le_mul (Nat.lt_size_self C).le ?_
      exact (Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self Nat.one_lt_two (n + 1)).le d).trans_eq
        (by rw [← pow_mul, mul_comm])
    refine hnat.trans (Nat.pow_le_pow_right two_pos ?_)
    have hreal : (((C.size + d * (Nat.log 2 (n + 1) + 1) : ℕ) : ℝ)) + 1 ≤
        (n : ℝ) ^ ((r : ℝ)⁻¹) := by
      push_cast at hln ⊢
      have : (0 : ℝ) ≤ (Nat.log 2 (n + 1) : ℝ) := Nat.cast_nonneg _
      nlinarith
    have hlt := Real.rpow_lt_natCast_nthRoot_add_one r n hr0
    have hlt' : (((C.size + d * (Nat.log 2 (n + 1) + 1) : ℕ) : ℝ)) < (Nat.nthRoot r n : ℝ) := by
      linarith
    exact (Nat.cast_lt.mp hlt').le
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hev
  refine ⟨max 1 (C * (N₀ + 1) ^ d), fun n => ?_⟩
  by_cases hn : N₀ ≤ n
  · have h1 := hN₀ n hn
    have h2 : 1 ≤ max 1 (C * (N₀ + 1) ^ d) := le_max_left _ _
    have h3 : 2 ^ Nat.nthRoot r n ≤ max 1 (C * (N₀ + 1) ^ d) * 2 ^ Nat.nthRoot r n :=
      Nat.le_mul_of_pos_left _ (by omega)
    omega
  · have h1 : C * (n + 1) ^ d ≤ C * (N₀ + 1) ^ d :=
      Nat.mul_le_mul_left C (Nat.pow_le_pow_left (by omega) d)
    exact h1.trans ((le_max_right 1 _).trans (Nat.le_add_left _ _))

private theorem eventually_amp_wire_le {k ℓ : ℕ} {α : ℝ} (hα : 0 < α)
    (hℓ_alpha : ((k + 1 : ℕ) : ℝ) / ((ℓ + 1 : ℕ) : ℝ) < α) :
    ∀ᶠ n : ℕ in atTop,
      ((12 * n ^ ℓ * ((n + 1) ^ k + 1) : ℕ) : ℝ) ≤ ((12 * n ^ (ℓ + 1) : ℕ) : ℝ) ^ (1 + α) := by
  have hexp : 0 < ((ℓ + 1 : ℕ) : ℝ) * α - (k : ℝ) := by
    have := (div_lt_iff₀ (by positivity : (0 : ℝ) < ((ℓ + 1 : ℕ) : ℝ))).1 hℓ_alpha
    push_cast at this ⊢; linarith
  have hlim : Tendsto (fun n : ℕ => (2 ^ (k + 1) : ℝ) / (n : ℝ) ^ (((ℓ + 1 : ℕ) : ℝ) * α - k))
      atTop (nhds 0) := by
    have h0 : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(((ℓ + 1 : ℕ) : ℝ) * α - (k : ℝ))))
        atTop (nhds 0) :=
      (tendsto_rpow_neg_atTop hexp).comp tendsto_natCast_atTop_atTop
    simpa only [div_eq_mul_inv, Real.rpow_neg (Nat.cast_nonneg _), mul_zero] using
      h0.const_mul (2 ^ (k + 1) : ℝ)
  filter_upwards [eventually_ge_atTop 2, hlim.eventually (gt_mem_nhds zero_lt_one)] with n hn hlt
  have hn_pos : (0 : ℝ) < n := by positivity
  have h1 : (n + 1) ^ k + 1 ≤ 2 ^ (k + 1) * n ^ k := by
    have hn1 : n + 1 ≤ 2 * n := by omega
    have hnk : (n + 1) ^ k ≤ 2 ^ k * n ^ k := (Nat.pow_le_pow_left hn1 k).trans_eq (mul_pow 2 n k)
    have hpos : 1 ≤ 2 ^ k * n ^ k := Nat.mul_pos (Nat.two_pow_pos k) (Nat.pow_pos (by omega))
    rw [pow_succ']
    nlinarith
  have hlhs : ((12 * n ^ ℓ * ((n + 1) ^ k + 1) : ℕ) : ℝ) ≤
      12 * (2 ^ (k + 1) : ℝ) * (n : ℝ) ^ (ℓ + k) := by
    have hnat : 12 * n ^ ℓ * ((n + 1) ^ k + 1) ≤ 12 * 2 ^ (k + 1) * n ^ (ℓ + k) := by
      calc 12 * n ^ ℓ * ((n + 1) ^ k + 1)
          ≤ 12 * n ^ ℓ * (2 ^ (k + 1) * n ^ k) := Nat.mul_le_mul_left _ h1
        _ = 12 * 2 ^ (k + 1) * n ^ (ℓ + k) := by rw [pow_add]; ring
    exact_mod_cast hnat
  have hrhs : (12 : ℝ) * (n : ℝ) ^ (((ℓ + 1 : ℕ) : ℝ) * (1 + α)) ≤
      ((12 * n ^ (ℓ + 1) : ℕ) : ℝ) ^ (1 + α) := by
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
      Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast (n : ℝ),
      ← Real.rpow_mul hn_pos.le]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hn_pos.le _)
    exact (Real.rpow_one 12).symm.trans_le
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
  have hratio :
      (2 ^ (k + 1) : ℝ) * (n : ℝ) ^ (ℓ + k) ≤ (n : ℝ) ^ (((ℓ + 1 : ℕ) : ℝ) * (1 + α)) := by
    have hlt' : (2 ^ (k + 1) : ℝ) ≤ (n : ℝ) ^ (((ℓ + 1 : ℕ) : ℝ) * α - (k : ℝ)) :=
      le_of_lt ((div_lt_one (by positivity)).1 hlt)
    calc (2 ^ (k + 1) : ℝ) * (n : ℝ) ^ (ℓ + k)
        ≤ (n : ℝ) ^ (((ℓ + 1 : ℕ) : ℝ) * α - (k : ℝ)) * (n : ℝ) ^ ((ℓ + k : ℕ) : ℝ) := by
          rw [Real.rpow_natCast]
          exact mul_le_mul_of_nonneg_right hlt' (by positivity)
      _ = (n : ℝ) ^ ((((ℓ + 1 : ℕ) : ℝ) * α - (k : ℝ)) + ((ℓ + k : ℕ) : ℝ)) :=
          (Real.rpow_add hn_pos _ _).symm
      _ ≤ (n : ℝ) ^ (((ℓ + 1 : ℕ) : ℝ) * (1 + α)) := by
          refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) ?_
          push_cast; linarith
  calc ((12 * n ^ ℓ * ((n + 1) ^ k + 1) : ℕ) : ℝ)
      ≤ 12 * ((2 ^ (k + 1) : ℝ) * (n : ℝ) ^ (ℓ + k)) := by linarith
    _ ≤ 12 * (n : ℝ) ^ (((ℓ + 1 : ℕ) : ℝ) * (1 + α)) :=
        mul_le_mul_of_nonneg_left hratio (by norm_num)
    _ ≤ ((12 * n ^ (ℓ + 1) : ℕ) : ℝ) ^ (1 + α) := hrhs

private theorem eventually_amp_exc_le {ℓ : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (hℓ_delta : (1 : ℝ) / ((ℓ + 1 : ℕ) : ℝ) < δ) :
    ∀ᶠ n : ℕ in atTop,
      ((12 * n ^ (ℓ + 1) : ℕ) : ℝ) ^ (1 - δ) ≤ ((n ^ ℓ : ℕ) : ℝ) := by
  have hexp : 0 < (ℓ : ℝ) - ((ℓ + 1 : ℕ) : ℝ) * (1 - δ) := by
    have := (div_lt_iff₀ (by positivity : (0 : ℝ) < ((ℓ + 1 : ℕ) : ℝ))).1 hℓ_delta
    push_cast at this ⊢; linarith
  have hlim :
      Tendsto (fun n : ℕ => (12 : ℝ) / (n : ℝ) ^ ((ℓ : ℝ) - ((ℓ + 1 : ℕ) : ℝ) * (1 - δ)))
        atTop (nhds 0) := by
    have h0 : Tendsto (fun n : ℕ => (n : ℝ) ^ (-((ℓ : ℝ) - ((ℓ + 1 : ℕ) : ℝ) * (1 - δ))))
        atTop (nhds 0) :=
      (tendsto_rpow_neg_atTop hexp).comp tendsto_natCast_atTop_atTop
    simpa only [div_eq_mul_inv, Real.rpow_neg (Nat.cast_nonneg _), mul_zero] using
      h0.const_mul (12 : ℝ)
  filter_upwards [eventually_ge_atTop 2, hlim.eventually (gt_mem_nhds zero_lt_one)] with n hn hlt
  have hn_pos : (0 : ℝ) < n := by positivity
  have h12 : (12 : ℝ) ≤ (n : ℝ) ^ ((ℓ : ℝ) - ((ℓ + 1 : ℕ) : ℝ) * (1 - δ)) :=
    le_of_lt ((div_lt_one (by positivity)).1 hlt)
  have h12pow : (12 : ℝ) ^ (1 - δ) ≤ 12 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)).trans_eq (Real.rpow_one 12)
  push_cast
  rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast (n : ℝ),
    ← Real.rpow_mul hn_pos.le, ← Real.rpow_natCast (n : ℝ) ℓ]
  calc (12 : ℝ) ^ (1 - δ) * (n : ℝ) ^ (((ℓ + 1 : ℕ) : ℝ) * (1 - δ))
      ≤ (n : ℝ) ^ ((ℓ : ℝ) - ((ℓ + 1 : ℕ) : ℝ) * (1 - δ)) *
          (n : ℝ) ^ (((ℓ + 1 : ℕ) : ℝ) * (1 - δ)) :=
        mul_le_mul_of_nonneg_right (h12pow.trans h12) (by positivity)
    _ = (n : ℝ) ^ (ℓ : ℝ) := by
        rw [← Real.rpow_add hn_pos]; congr 1; ring

private def padExtCirc (N₁ : ℕ) (c : Σ n, Circuit Unbounded.extSignature n 1) :
    Σ n, Circuit Unbounded.extSignature n 1 :=
  ⟨c.1 + N₁, c.2.comp (Circuit.wiring Unbounded.extSignature (Fin.castAdd N₁))⟩

private theorem satCount_padExtCirc (N₁ : ℕ) (c : Σ n, Circuit Unbounded.extSignature n 1) :
    (padExtCirc N₁ c).2.satCount (Unbounded.extInterpretation majority) =
      c.2.satCount (Unbounded.extInterpretation majority) * 2 ^ N₁ := by
  set I := Unbounded.extInterpretation majority
  dsimp only [padExtCirc]
  unfold Circuit.satCount
  have heq : Finset.univ.filter (fun x : BitString (c.1 + N₁) =>
      (c.2.comp (Circuit.wiring Unbounded.extSignature (Fin.castAdd N₁))).eval I x 0 = true) =
      Finset.univ.filter (fun x : BitString (c.1 + N₁) =>
        c.2.eval I (fun i => x (Fin.castAdd N₁ i)) 0 = true) := by
    refine Finset.filter_congr fun x _ => ?_
    simp only [Circuit.eval_comp, Circuit.eval_wiring]
    rfl
  rw [heq]
  have hcard := Finset.card_equiv (Fin.appendEquiv c.1 N₁).symm
    (s := Finset.univ.filter fun x : BitString (c.1 + N₁) =>
      c.2.eval I (fun i => x (Fin.castAdd N₁ i)) 0 = true)
    (t := (Finset.univ.filter fun y : BitString c.1 => c.2.eval I y 0 = true) ×ˢ
      (Finset.univ : Finset (BitString N₁)))
    fun x => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, and_true]
      rfl
  rw [hcard, Finset.card_product, Finset.card_univ, BitString.card]

private theorem size_padExtCirc (N₁ : ℕ) (c : Σ n, Circuit Unbounded.extSignature n 1) :
    (padExtCirc N₁ c).2.size = c.2.size := by
  simp only [padExtCirc, Circuit.size_comp, Circuit.size_wiring, zero_add]

private theorem size_le_length_encExtCircuit (c : Σ n, Circuit Unbounded.extSignature n 1) :
    c.2.size ≤ (Unbounded.encExtCircuit 1 c).length :=
  Circuit.size_le_length_encCircuit (σ := Unbounded.extSignature) Unbounded.encExtOp c

private theorem totalFanIn_padExtCirc (N₁ : ℕ) (c : Σ n, Circuit Unbounded.extSignature n 1) :
    (padExtCirc N₁ c).2.totalFanIn = c.2.totalFanIn := by
  unfold padExtCirc Circuit.totalFanIn
  rw [Circuit.cost_program_comp, Circuit.cost_program_wiring, zero_add]

private theorem totalFanIn_le_length_encExtCircuit (c : Σ n, Circuit Unbounded.extSignature n 1) :
    c.2.totalFanIn ≤ (Unbounded.encExtCircuit 1 c).length :=
  totalFanIn_le_length_encCircuit (σ := Unbounded.extSignature) Unbounded.encExtOp (m := 1) c

private theorem computableInPolyTime_padExtCirc (N₁ : ℕ) :
    ComputableInPolyTime (padExtCirc N₁)
      (Unbounded.encExtCircuit 1) (Unbounded.encExtCircuit 1) := by
  open ComputableInPolyTime in
  let encC := Unbounded.encExtCircuit 1
  have hn := computableInPolyTime_extCircuit_arity
  have hcode := computableInPolyTime_extCircuit_code
  have hwire : ComputableInPolyTime
      (fun c : Σ n, Circuit Unbounded.extSignature n 1 =>
        (Circuit.wiring Unbounded.extSignature (Fin.castAdd N₁ : Fin c.1 → Fin (c.1 + N₁))).code)
      encC (Circuit.encCode Unbounded.encExtOp) := by
    have hpair : ComputableInPolyTime
        (fun c : Σ n, Circuit Unbounded.extSignature n 1 =>
          (([] : List (Unbounded.ExtOp × List ℕ)), List.range c.1))
        encC (Circuit.encCode Unbounded.encExtOp) :=
      (const ([] : List (Unbounded.ExtOp × List ℕ))).prod (computableInPolyTime_range_nat hn)
    exact hpair.of_enc_eq fun c => congrArg (Circuit.encCode Unbounded.encExtOp) <| by
      simp only [Circuit.code_wiring_castAdd]
  have hcomp_c : ComputableInPolyTime
      (fun c : Σ n, Circuit Unbounded.extSignature n 1 => (padExtCirc N₁ c).2.code)
      encC (Circuit.encCode Unbounded.encExtOp) :=
    Circuit.computableInPolyTime_code_comp (unary_to_binary.comp (unary_add' hn (const N₁)))
      hcode hwire
  exact ((unary_add' hn (const N₁)).prod hcomp_c).of_enc_eq fun _ => rfl

private theorem exists_amp_exponent {k : ℕ} {α δ : ℝ} (hα : 0 < α) (hδ : 0 < δ) :
    ∃ ℓ : ℕ, 1 ≤ ℓ ∧ ((k + 1 : ℕ) : ℝ) / ((ℓ + 1 : ℕ) : ℝ) < α ∧
      (1 : ℝ) / ((ℓ + 1 : ℕ) : ℝ) < δ := by
  obtain ⟨ℓ₁, hℓ₁⟩ := exists_nat_gt ((k + 2 : ℝ) / α)
  obtain ⟨ℓ₂, hℓ₂⟩ := exists_nat_gt (1 / δ)
  let ℓ : ℕ := max (max ℓ₁ ℓ₂) 2
  refine ⟨ℓ, by dsimp only [ℓ]; omega, ?_, ?_⟩
  · have h1 : (k + 2 : ℝ) < ℓ * α := (div_lt_iff₀ hα).1 <|
      hℓ₁.trans_le (by exact_mod_cast (le_max_left ℓ₁ ℓ₂).trans (le_max_left _ 2))
    rw [div_lt_iff₀ (by positivity)]; push_cast; nlinarith
  · have h2 : (1 : ℝ) < ℓ * δ := (div_lt_iff₀ hδ).1 <|
      hℓ₂.trans_le (by exact_mod_cast (le_max_right ℓ₁ ℓ₂).trans (le_max_left _ 2))
    rw [div_lt_iff₀ (by positivity)]; push_cast; nlinarith

private def ampPadCirc (ℓ N₁ : ℕ) (c : Σ n, Circuit Unbounded.extSignature n 1) :
    Σ n, Circuit Unbounded.extSignature n 1 :=
  let p := padExtCirc N₁ c; ⟨12 * p.1 ^ ℓ * p.1, ampMajorityCircuit (12 * p.1 ^ ℓ) p.2⟩

private theorem ampPadCirc_params {d k ℓ M₀ N₁ : ℕ} {α δ : ℝ}
    (c : Σ n, Circuit Unbounded.extSignature n 1)
    (hcd : c.2.depth ≤ d) (hclen : (Unbounded.encExtCircuit 1 c).length ≤ (c.1 + 1) ^ k)
    (hM_n' : max M₀ 2 ≤ c.1 + N₁)
    (hwire_n' : ((12 * (c.1 + N₁) ^ ℓ * ((c.1 + N₁ + 1) ^ k + 1) : ℕ) : ℝ) ≤
      ((12 * (c.1 + N₁) ^ (ℓ + 1) : ℕ) : ℝ) ^ (1 + α))
    (hexc_n' : ((12 * (c.1 + N₁) ^ (ℓ + 1) : ℕ) : ℝ) ^ (1 - δ) ≤ (((c.1 + N₁) ^ ℓ : ℕ) : ℝ)) :
    (ampPadCirc ℓ N₁ c).1 = 12 * (c.1 + N₁) ^ (ℓ + 1) ∧ M₀ ≤ (ampPadCirc ℓ N₁ c).1 ∧
    (ampPadCirc ℓ N₁ c).2.depth ≤ d + 1 ∧
    ((ampPadCirc ℓ N₁ c).2.size : ℝ) ≤ ((ampPadCirc ℓ N₁ c).1 : ℝ) ^ (1 + α) ∧
    ((ampPadCirc ℓ N₁ c).2.totalFanIn : ℝ) ≤ ((ampPadCirc ℓ N₁ c).1 : ℝ) ^ (1 + α) ∧
    ⌊((ampPadCirc ℓ N₁ c).1 : ℝ) ^ (1 - δ)⌋₊ ≤ (c.1 + N₁) ^ ℓ := by
  set n' := c.1 + N₁
  have hM₀_le : M₀ ≤ n' := (le_max_left M₀ 2).trans hM_n'
  have hbuild_n : (ampPadCirc ℓ N₁ c).1 = 12 * n' ^ (ℓ + 1) := by
    dsimp only [ampPadCirc, padExtCirc, n']; rw [pow_succ]; ring
  have hbuild_M₀ : M₀ ≤ (ampPadCirc ℓ N₁ c).1 := by
    rw [hbuild_n]; have := Nat.le_self_pow (by omega : ℓ + 1 ≠ 0) n'; nlinarith
  have hpad_depth : (padExtCirc N₁ c).2.depth ≤ d := by
    dsimp only [padExtCirc]
    exact (Circuit.depth_comp_le _ _).trans (by rw [Circuit.depth_wiring, add_zero]; exact hcd)
  have hbuild_depth : (ampPadCirc ℓ N₁ c).2.depth ≤ d + 1 :=
    (depth_ampMajorityCircuit_le _ _).trans (Nat.add_le_add_right hpad_depth 1)
  have hpad_size : (padExtCirc N₁ c).2.size ≤ (n' + 1) ^ k := by
    rw [size_padExtCirc]
    exact ((size_le_length_encExtCircuit c).trans hclen).trans (Nat.pow_le_pow_left (by omega) k)
  have hbuild_size : ((ampPadCirc ℓ N₁ c).2.size : ℝ) ≤ ((ampPadCirc ℓ N₁ c).1 : ℝ) ^ (1 + α) := by
    have hs_eq : (ampPadCirc ℓ N₁ c).2.size = 12 * n' ^ ℓ * (padExtCirc N₁ c).2.size + 1 := by
      dsimp only [ampPadCirc]; rw [size_ampMajorityCircuit]; rfl
    rw [hs_eq, hbuild_n]
    have hle : 12 * n' ^ ℓ * (padExtCirc N₁ c).2.size + 1 ≤ 12 * n' ^ ℓ * ((n' + 1) ^ k + 1) := by
      rw [Nat.mul_add, mul_one]
      exact Nat.add_le_add (Nat.mul_le_mul_left _ hpad_size)
        (Nat.mul_pos (by decide) (Nat.pow_pos (by omega : 0 < n')))
    exact (by exact_mod_cast hle :
      ((12 * n' ^ ℓ * (padExtCirc N₁ c).2.size + 1 : ℕ) : ℝ) ≤ _).trans hwire_n'
  have hpad_wire : (padExtCirc N₁ c).2.totalFanIn ≤ (n' + 1) ^ k := by
    rw [totalFanIn_padExtCirc]
    exact ((totalFanIn_le_length_encExtCircuit c).trans hclen).trans
      (Nat.pow_le_pow_left (by omega) k)
  have hbuild_wire :
      ((ampPadCirc ℓ N₁ c).2.totalFanIn : ℝ) ≤ ((ampPadCirc ℓ N₁ c).1 : ℝ) ^ (1 + α) := by
    have hw_eq : (ampPadCirc ℓ N₁ c).2.totalFanIn =
        12 * n' ^ ℓ * ((padExtCirc N₁ c).2.totalFanIn + 1) := by
      dsimp only [ampPadCirc]; rw [totalFanIn_ampMajorityCircuit]
      change 12 * n' ^ ℓ * (padExtCirc N₁ c).2.totalFanIn + 12 * n' ^ ℓ = _; ring
    rw [hw_eq, hbuild_n]
    have hle := Nat.mul_le_mul_left (12 * n' ^ ℓ) (Nat.add_le_add_right hpad_wire 1)
    exact (by exact_mod_cast hle :
      ((12 * n' ^ ℓ * ((padExtCirc N₁ c).2.totalFanIn + 1) : ℕ) : ℝ) ≤ _).trans hwire_n'
  exact ⟨hbuild_n, hbuild_M₀, hbuild_depth, hbuild_size, hbuild_wire,
    by rw [hbuild_n]; exact Nat.floor_le_of_le hexc_n'⟩

private theorem ampPadCirc_satCount_bounds {ℓ N₁ : ℕ} {δ : ℝ}
    (c : Σ n, Circuit Unbounded.extSignature n 1)
    (hfloor_le : ⌊((ampPadCirc ℓ N₁ c).1 : ℝ) ^ (1 - δ)⌋₊ ≤ (c.1 + N₁) ^ ℓ) :
    (2 * 2 ^ c.1 ≤ 3 * c.2.satCount (Unbounded.extInterpretation majority) →
      2 ^ ⌊((ampPadCirc ℓ N₁ c).1 : ℝ) ^ (1 - δ)⌋₊ * (2 ^ (ampPadCirc ℓ N₁ c).1 -
        (ampPadCirc ℓ N₁ c).2.satCount (Unbounded.extInterpretation majority)) ≤
        2 ^ (ampPadCirc ℓ N₁ c).1) ∧
    (3 * c.2.satCount (Unbounded.extInterpretation majority) ≤ 2 ^ c.1 →
      2 ^ ⌊((ampPadCirc ℓ N₁ c).1 : ℝ) ^ (1 - δ)⌋₊ *
        (ampPadCirc ℓ N₁ c).2.satCount (Unbounded.extInterpretation majority) ≤
        2 ^ (ampPadCirc ℓ N₁ c).1) := by
  have hpad_sat := satCount_padExtCirc N₁ c
  have hmono := Nat.pow_le_pow_right two_pos hfloor_le
  have hamp := satCount_ampMajorityCircuit_exceptional_le ((c.1 + N₁) ^ ℓ) (padExtCirc N₁ c).2
  refine ⟨fun hyes => (Nat.mul_le_mul_right _ hmono).trans (hamp.1 ?_),
    fun hno => (Nat.mul_le_mul_right _ hmono).trans (hamp.2 ?_)⟩
  · rw [hpad_sat]; simp only [padExtCirc, pow_add]; linarith [Nat.mul_le_mul_right (2 ^ N₁) hyes]
  · rw [hpad_sat]; simp only [padExtCirc, pow_add]; linarith [Nat.mul_le_mul_right (2 ^ N₁) hno]

private theorem ampPadCirc_time_bound {k r ℓ N₁ Cb db Cs ds Mp C₀ : ℕ}
    (hr : 1 ≤ r) (hℓ_pos : 1 ≤ ℓ)
    {Tb Sb TQ : (Σ n, Circuit Unbounded.extSignature n 1) → ℕ}
    (c : Σ n, Circuit Unbounded.extSignature n 1)
    (hclen : (Unbounded.encExtCircuit 1 c).length ≤ (c.1 + 1) ^ k)
    (hbuild_n : (ampPadCirc ℓ N₁ c).1 = 12 * (c.1 + N₁) ^ (ℓ + 1))
    (hCb : Tb c ≤ Cb * ((Unbounded.encExtCircuit 1 c).length + 1) ^ db)
    (hCs : Sb c ≤ Cs * ((Unbounded.encExtCircuit 1 c).length + 1) ^ ds)
    (hMp : (Cb + Cs) * 2 ^ max db ds * (c.1 + 1) ^ (k * max db ds) ≤
      Mp * 2 ^ Nat.nthRoot r c.1 + Mp)
    (hq_time : TQ (ampPadCirc ℓ N₁ c) ≤
      C₀ * 2 ^ Nat.nthRoot (r * (ℓ + 2)) (ampPadCirc ℓ N₁ c).1 + C₀) :
    max (Tb c) (Sb c) + TQ (ampPadCirc ℓ N₁ c) ≤
      (Mp + C₀ * 2 ^ (12 + N₁ + 1) + C₀) * 2 ^ Nat.nthRoot r c.1 +
        (Mp + C₀ * 2 ^ (12 + N₁ + 1) + C₀) := by
  have hlen1 : (Unbounded.encExtCircuit 1 c).length + 1 ≤ 2 * (c.1 + 1) ^ k := by
    have := Nat.one_le_pow k (c.1 + 1) (Nat.succ_pos _); omega
  have hpow_le (e : ℕ) (he : e ≤ max db ds) :
      ((Unbounded.encExtCircuit 1 c).length + 1) ^ e ≤
        2 ^ max db ds * (c.1 + 1) ^ (k * max db ds) :=
    calc ((Unbounded.encExtCircuit 1 c).length + 1) ^ e
        ≤ (2 * (c.1 + 1) ^ k) ^ e := Nat.pow_le_pow_left hlen1 e
      _ = 2 ^ e * (c.1 + 1) ^ (k * e) := by rw [mul_pow, ← pow_mul]
      _ ≤ 2 ^ max db ds * (c.1 + 1) ^ (k * max db ds) :=
          Nat.mul_le_mul (Nat.pow_le_pow_right two_pos he)
            (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.mul_le_mul_left k he))
  have hTb_le : max (Tb c) (Sb c) ≤ (Cb + Cs) * 2 ^ max db ds * (c.1 + 1) ^ (k * max db ds) := by
    have h1 := hCb.trans (Nat.mul_le_mul_left Cb (hpow_le db (le_max_left db ds)))
    have h2 := hCs.trans (Nat.mul_le_mul_left Cs (hpow_le ds (le_max_right db ds)))
    simpa only [mul_assoc] using max_le
      (h1.trans (Nat.mul_le_mul_right _ (Nat.le_add_right Cb Cs)))
      (h2.trans (Nat.mul_le_mul_right _ (Nat.le_add_left Cs Cb)))
  have hpoly_part := hTb_le.trans hMp
  have hroot : Nat.nthRoot (r * (ℓ + 2)) (ampPadCirc ℓ N₁ c).1 ≤
      Nat.nthRoot r c.1 + (12 + N₁ + 1) := by
    rw [hbuild_n]
    have := nthRoot_mul_pow_le (r := r) (ℓ := ℓ) (n := c.1 + N₁) hr hℓ_pos
    have := nthRoot_add_le (r := r) (n := c.1) (K := N₁) hr; omega
  have hTQ_le : TQ (ampPadCirc ℓ N₁ c) ≤
      C₀ * 2 ^ (12 + N₁ + 1) * 2 ^ Nat.nthRoot r c.1 + C₀ :=
    calc TQ (ampPadCirc ℓ N₁ c)
        ≤ C₀ * 2 ^ Nat.nthRoot (r * (ℓ + 2)) (ampPadCirc ℓ N₁ c).1 + C₀ := hq_time
      _ ≤ C₀ * 2 ^ (Nat.nthRoot r c.1 + (12 + N₁ + 1)) + C₀ :=
          Nat.add_le_add_right (Nat.mul_le_mul_left C₀ (Nat.pow_le_pow_right two_pos hroot)) C₀
      _ = C₀ * 2 ^ (12 + N₁ + 1) * 2 ^ Nat.nthRoot r c.1 + C₀ := by rw [pow_add]; ring
  exact (Nat.add_le_add hpoly_part hTQ_le).trans (by rw [add_mul, add_mul]; omega)

/-- **Fixed-depth Chen–Tell (2019) Quantified `TC⁰`-CAPP Bootstrapping**:
quantified `TC⁰`-CAPP at depth `d + 1` implies subexponential gap `TC⁰`-CAPP at depth `d`. -/
private theorem hasForallSubexpDepthGapCAPP_of_quantified {d : ℕ}
    (hQ : HasQuantifiedSubexpDepthCAPP (d + 1)) : HasForallSubexpDepthGapCAPP d := by
  intro k r hr
  obtain ⟨α, δ, M₀, hα, hδ, hδ1, halg⟩ := hQ
  obtain ⟨ℓ, hℓ_pos, hℓ_alpha, hℓ_delta⟩ := exists_amp_exponent (k := k) hα hδ
  obtain ⟨decQ, TQ, C₀, hdecQ_O, hdecQ_spec⟩ := halg (r * (ℓ + 2)) (by nlinarith)
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 (((eventually_amp_wire_le hα hℓ_alpha).and
    (eventually_amp_exc_le hδ hℓ_delta)).and (eventually_ge_atTop (max M₀ 2)))
  have ht_pt : ComputableInPolyTime (fun c : Σ n, Circuit Unbounded.extSignature n 1 =>
      12 * c.1 ^ ℓ) (Unbounded.encExtCircuit 1) encUnary := by
    open ComputableInPolyTime in
    have hn := (fst encUnary (Circuit.encCode Unbounded.encExtOp)).comp
      (Circuit.computableInPolyTime_arity_code (σ := Unbounded.extSignature) Unbounded.encExtOp 1)
    exact unary_mul.comp ((const 12).prod ((unary_pow ℓ).comp hn))
  obtain ⟨Tb, Sb, hTb, hSb, hbuildO⟩ := ((computableInPolyTime_ampMajorityCircuit ht_pt).comp
    (computableInPolyTime_padExtCirc N₁)).exists_computableInO
  obtain ⟨Cb, db, hCb⟩ := hTb.exists_le; obtain ⟨Cs, ds, hCs⟩ := hSb.exists_le
  let Ttot (c : Σ n, Circuit Unbounded.extSignature n 1) : ℕ :=
    max (Tb c) (Sb c) + TQ (ampPadCirc ℓ N₁ c)
  have hdec_O : ComputableInO (fun c => decQ (ampPadCirc ℓ N₁ c)) (Unbounded.encExtCircuit 1)
      encBool Ttot Ttot := (hdecQ_O.comp hbuildO).mono_le
    (fun c => Nat.add_le_add_right (le_max_left _ _) _)
    (fun c => Nat.add_le_add_right (le_max_right _ _) _)
  obtain ⟨Mp, hMp⟩ := exists_poly_le_two_pow_nthRoot
    ((Cb + Cs) * 2 ^ max db ds) (k * max db ds) r hr
  refine ⟨fun c => decQ (ampPadCirc ℓ N₁ c), Ttot, Mp + C₀ * 2 ^ (12 + N₁ + 1) + C₀, hdec_O,
    fun c hcd hclen => ?_⟩
  obtain ⟨⟨hwire_n', hexc_n'⟩, hM_n'⟩ := hN₁ (c.1 + N₁) (Nat.le_add_left N₁ c.1)
  obtain ⟨hbuild_n, hbuild_M₀, hbuild_depth, hbuild_size, hbuild_wire, hfloor_le⟩ :=
    ampPadCirc_params c hcd hclen hM_n' hwire_n' hexc_n'
  obtain ⟨hq_yes, hq_no, hq_time⟩ :=
    hdecQ_spec (ampPadCirc ℓ N₁ c) hbuild_M₀ hbuild_depth hbuild_size hbuild_wire
  obtain ⟨hsat_yes, hsat_no⟩ := ampPadCirc_satCount_bounds c hfloor_le
  exact ⟨fun hyes => hq_yes (hsat_yes hyes), fun hno => hq_no (hsat_no hno),
    ampPadCirc_time_bound hr hℓ_pos c hclen hbuild_n (hCb c) (hCs c) (hMp c.1) hq_time⟩

/-- **Tell (2018) / Chen–Tell (2019) Quantified `TC⁰`-CAPP Bootstrapping**:
quantified `TC⁰`-CAPP at all depths implies standard subexponential gap `TC⁰`-CAPP. -/
private theorem hasForallSubexpTC0GapCAPP_of_quantified (hQ : HasQuantifiedSubexpTC0CAPP) :
    HasForallSubexpTC0GapCAPP := fun d => hasForallSubexpDepthGapCAPP_of_quantified (hQ (d + 1))
end QuantifiedTC0CAPP

section QuasipolyDerandHelpers

private theorem polynomiallyBounded_polyEval (p : Polynomial ℕ) :
    PolynomiallyBounded (fun N => p.eval N) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simpa only [Polynomial.eval_add] using hp.add hq
  | monomial n a =>
    simpa only [Polynomial.eval_monomial] using
      (PolynomiallyBounded.const a).mul (PolynomiallyBounded.id.pow n)

/-- Under `P ⊆ TC0`, every polynomial-time verifier `(p, V)` on `enc` admits non-uniform
`Threshold.signature` circuits: for each hard-wired `x : α` and every `M ≥ p.eval |enc x|`,
there is a circuit on `M` inputs computing `r ↦ V (x, (List.ofFn r).take (p.eval |enc x|))`
with depth at most `d_U` (independent of `x`) and at most `c_U * (|enc x| + 1) ^ a_U` wires. -/
private theorem exists_tc0_verifier_circuits_of_P_subset_TC0
    (hP : ∀ A : Language Bool, (A : Set (List Bool)) ∈ P encBits → A ∈ TC0)
    {α : Type} (enc : α ↪ List Bool) (p : Polynomial ℕ) {V : α × List Bool → Bool}
    (hV : ComputableInPolyTime V (encProd enc encBits) encBool) :
    ∃ d_U c_U a_U : ℕ, ∀ x : α,
      let N := (enc x).length
      let m := p.eval N
      m ≤ c_U * (N + 1) ^ a_U ∧
      ∀ M : ℕ, m ≤ M →
        ∃ T : Circuit Threshold.signature M 1,
          (∀ r : BitString M, T.eval Threshold.interpretation r 0 =
            V (x, (List.ofFn r).take m)) ∧
          T.depth ≤ d_U ∧ T.totalFanIn ≤ c_U * (N + 1) ^ a_U := by
  obtain ⟨d₀, hU⟩ := exists_uniform_depth_TC0Wires_of_P_subset_TC0 hP
  obtain ⟨L', hL'_PPoly, hVL'⟩ := PPoly.exists_of_polyTime hV
  obtain ⟨sL, hsL_poly, hCL⟩ := hU L' hL'_PPoly
  have hp_poly : PolynomiallyBounded (fun N => p.eval N) := polynomiallyBounded_polyEval p
  have hcomp_poly : PolynomiallyBounded (fun N => p.eval N + sL (2 * N + 1 + p.eval N)) := by
    have h1 : PolynomiallyBounded (fun N => 2 * N + 1 + p.eval N) :=
      (((PolynomiallyBounded.const 2).mul PolynomiallyBounded.id).add
        (PolynomiallyBounded.const 1)).add hp_poly
    exact hp_poly.add (hsL_poly.comp h1)
  obtain ⟨c_U, a_U, hcU⟩ := polynomiallyBounded_iff_le.1 hcomp_poly
  refine ⟨d₀ + 1, c_U, a_U, fun x => ⟨?_, fun M hM => ?_⟩⟩
  · have := hcU (enc x).length; omega
  · set N := (enc x).length
    set m := p.eval N
    set pref := delimit (enc x)
    have hplen : pref.length = 2 * N + 1 := length_delimit (enc x)
    obtain ⟨Cext, hCext_comp, hCext_d, _, hCext_w⟩ := hCL (pref.length + m)
    let Cthr : Circuit Threshold.signature (pref.length + m) 1 :=
      Cext.mapOp Threshold.ofMajority
    let ρ : Fin (pref.length + m) → Fin M ⊕ Bool := fun j =>
      if hj : j.val < pref.length then .inr (pref[j.val]'hj)
      else .inl ⟨j.val - pref.length, by omega⟩
    obtain ⟨T, hT_eval, hT_d, _, hT_w⟩ :=
      Unbounded.exists_comp_sources (I := Threshold.interpretation) Threshold.ofUnbounded Cthr ρ
    refine ⟨T, fun r => ?_, ?_, ?_⟩
    · have hsub : List.ofFn (substitute ρ r) = pref ++ (List.ofFn r).take m := by
        refine List.ext_getElem ?_ fun j hj₁ hj₂ => ?_
        · simp only [List.length_ofFn, List.length_append, List.length_take, Nat.min_eq_left hM]
        · simp only [List.getElem_ofFn, substitute, ρ]
          by_cases hj : j < pref.length
          · simp only [hj, ↓reduceDIte, Sum.elim_inr, id_eq, List.getElem_append_left hj]
          · simp only [hj, ↓reduceDIte, Sum.elim_inl,
              List.getElem_append_right (Nat.le_of_not_lt hj), List.getElem_take, List.getElem_ofFn]
      have hCe : Cthr.eval Threshold.interpretation (substitute ρ r) 0 =
          L'.slice (pref.length + m) (substitute ρ r) := by
        have hmap := Circuit.eval_mapOp (φ := Threshold.ofMajority)
          (I := Unbounded.extInterpretation majority)
          (J := Threshold.interpretation) Cext (substitute ρ r)
        simpa only [Cthr, Circuit.computes_single_iff.mp hCext_comp] using congrFun hmap 0
      rw [congrFun (hT_eval r) 0, hCe, Bool.eq_iff_iff, Language.slice_eq_true_iff, hsub]
      have hpair : pref ++ (List.ofFn r).take m = encProd enc encBits (x, (List.ofFn r).take m) :=
        rfl
      rw [hpair, hVL']
    · have hd1 : Cthr.depth ≤ d₀ := (Circuit.depth_mapOp _).trans_le hCext_d
      omega
    · have hw1 : Cthr.totalFanIn ≤ sL (2 * N + 1 + p.eval N) := by
        rw [Circuit.totalFanIn_mapOp, ← hplen]
        exact hCext_w
      have h2 := hcU N
      omega

/-- Arithmetic bound collapsing `C₁ * 2 ^ (D₁ * s) * (L + 1) ^ D₁` into a single
`C₁ * 2 ^ (K * (log₂ L + 1) ^ 8) + C₁` quasipolynomial envelope with
`K = D₁ * K_s * (e_M + 1) ^ 8 + D₁`, whenever `s ≤ K_s * (log₂ M + 1) ^ 8` and
`log₂ M + 1 ≤ (e_M + 1) * (log₂ L + 1)`. -/
private theorem two_pow_mul_len_pow_le_two_pow_log8 {s M L K_s e_M D₁ C₁ : ℕ}
    (hs : s ≤ K_s * (Nat.log 2 M + 1) ^ 8)
    (hlogM : Nat.log 2 M + 1 ≤ (e_M + 1) * (Nat.log 2 L + 1)) :
    C₁ * 2 ^ (D₁ * s) * (L + 1) ^ D₁ ≤
      C₁ * 2 ^ ((D₁ * K_s * (e_M + 1) ^ 8 + D₁) * (Nat.log 2 L + 1) ^ 8) + C₁ := by
  have hs_le : s ≤ K_s * (e_M + 1) ^ 8 * (Nat.log 2 L + 1) ^ 8 := by
    calc s ≤ K_s * (Nat.log 2 M + 1) ^ 8 := hs
      _ ≤ K_s * ((e_M + 1) * (Nat.log 2 L + 1)) ^ 8 :=
          Nat.mul_le_mul_left K_s (Nat.pow_le_pow_left hlogM 8)
      _ = K_s * (e_M + 1) ^ 8 * (Nat.log 2 L + 1) ^ 8 := by rw [mul_pow]; ring
  have hlen_pow : (L + 1) ^ D₁ ≤ 2 ^ (D₁ * (Nat.log 2 L + 1)) :=
    (Nat.pow_le_pow_left
      (Nat.succ_le_of_lt (Nat.lt_pow_succ_log_self Nat.one_lt_two L)) D₁).trans_eq
      (by rw [← pow_mul, mul_comm])
  have hL1 : Nat.log 2 L + 1 ≤ (Nat.log 2 L + 1) ^ 8 := Nat.le_self_pow (by decide) _
  have hexp : D₁ * s + D₁ * (Nat.log 2 L + 1) ≤
      (D₁ * K_s * (e_M + 1) ^ 8 + D₁) * (Nat.log 2 L + 1) ^ 8 := by
    have h1 := Nat.mul_le_mul_left D₁ hs_le
    have h2 := Nat.mul_le_mul_left D₁ hL1
    nlinarith
  calc C₁ * 2 ^ (D₁ * s) * (L + 1) ^ D₁
      ≤ C₁ * 2 ^ (D₁ * s) * 2 ^ (D₁ * (Nat.log 2 L + 1)) := Nat.mul_le_mul_left _ hlen_pow
    _ = C₁ * 2 ^ (D₁ * s + D₁ * (Nat.log 2 L + 1)) := by rw [mul_assoc, ← pow_add]
    _ ≤ C₁ * 2 ^ ((D₁ * K_s * (e_M + 1) ^ 8 + D₁) * (Nat.log 2 L + 1) ^ 8) :=
        Nat.mul_le_mul_left C₁ (Nat.pow_le_pow_right two_pos hexp)
    _ ≤ _ := Nat.le_add_right _ _

private theorem pow_mul_log_pow8_le {K n : ℕ} (hn : 2 ^ K ≤ n) :
    2 ^ (K * (Nat.log 2 n + 1) ^ 8) ≤ 2 ^ (Nat.log 2 n + 1) ^ 9 := by
  have hlg : K ≤ Nat.log 2 n + 1 := by
    have := (Nat.le_log_iff_pow_le Nat.one_lt_two (by
      have := Nat.one_le_two_pow (n := K); omega)).2 hn
    omega
  have hexp : K * (Nat.log 2 n + 1) ^ 8 ≤ (Nat.log 2 n + 1) ^ 9 := by
    have hp : (Nat.log 2 n + 1) ^ 9 = (Nat.log 2 n + 1) * (Nat.log 2 n + 1) ^ 8 := by
      rw [pow_succ']
    rw [hp]
    exact Nat.mul_le_mul_right _ hlg
  exact Nat.pow_le_pow_right two_pos hexp

/-- **Shared win-win quasipolynomial derandomization core**: if assuming `P encBits ⊆ TC0` yields a
`2 ^ (O(log^8 n))`-time deterministic bounded-error decider for every polynomial-time verifier
`(p, V)` on every encoding `enc`, then either `P encBits ⊄ TC0`, or across every encoding `enc`,
`PromiseBPP enc ⊆ PromiseQP enc`, `BPP enc ⊆ QP enc`, and `MA enc ⊆ NQuasiP enc`. -/
private theorem winWin_P_not_subset_TC0_or_quasipoly_derand_of_seedDecider
    (hdec : ∀ (_hP : ∀ A : Language Bool, (A : Set (List Bool)) ∈ P encBits → A ∈ TC0)
      {α : Type} (enc : α ↪ List Bool) (p : Polynomial ℕ) {V : α × List Bool → Bool},
      ComputableInPolyTime V (encProd enc encBits) encBool →
      ∃ (f : α → Bool) (C K : ℕ),
        ComputableInO f enc encBool
          (fun x => C * 2 ^ (K * (Nat.log 2 (enc x).length + 1) ^ 8) + C)
          (fun x => C * 2 ^ (K * (Nat.log 2 (enc x).length + 1) ^ 8) + C) ∧
        ∀ x ans, BoundedErrorAt enc p V x ans → f x = ans) :
    (¬ ∀ A : Language Bool, (A : Set (List Bool)) ∈ P encBits → A ∈ TC0) ∨
    (∀ {α : Type} (enc : α ↪ List Bool),
      PromiseBPP enc ⊆ PromiseQP enc ∧ BPP enc ⊆ QP enc ∧ MA enc ⊆ NQuasiP enc) := by
  by_cases hP : ∀ A : Language Bool, (A : Set (List Bool)) ∈ P encBits → A ∈ TC0
  · right
    intro α enc
    have hPBPP : PromiseBPP enc ⊆ PromiseQP enc := by
      rintro Q ⟨p, V, hV, hQ⟩
      obtain ⟨f, C, K, hfO, hf_spec⟩ := hdec hP enc p hV
      -- `K * (log₂ n + 1) ^ 8 ≤ (log₂ n + 1) ^ 9` eventually (for `n ≥ 2 ^ K`).
      have hev : ∀ᶠ n : ℕ in atTop,
          C * 2 ^ (K * (Nat.log 2 n + 1) ^ 8) + C ≤
            (C + 1) * 2 ^ (Nat.log 2 n + 1) ^ 9 + (C + 1) := by
        filter_upwards [eventually_ge_atTop (2 ^ K)] with n hn
        have hmul := Nat.mul_le_mul_left C (pow_mul_log_pow8_le hn)
        have h1 : 1 ≤ 2 ^ (Nat.log 2 n + 1) ^ 9 := Nat.one_le_two_pow
        rw [add_mul, one_mul]
        omega
      have hD_mem : {x : α | f x = true} ∈ DTIME enc (fun n => 2 ^ (Nat.log 2 n + 1) ^ 9) := by
        have h1 : {x : α | f x = true} ∈
            DTIME enc (fun n => C * 2 ^ (K * (Nat.log 2 n + 1) ^ 8) + C) :=
          setOf_mem_DTIME_of_computableInO hfO fun _ => le_rfl
        exact DTIME_mono_of_le_mul_add (C := C + 1) (fun _ => le_rfl)
          (DTIME_mono_of_eventually_le hev h1)
      refine ⟨{x : α | f x = true}, mem_QP_iff.2 ⟨9, hD_mem⟩, fun x hx => ?_, ?_⟩
      · exact hf_spec x true ((hQ x).1 hx)
      · exact Set.disjoint_left.2 fun x hfx hno =>
          Bool.false_ne_true ((hf_spec x false ((hQ x).2 hno)).symm.trans hfx)
    have hBPP : BPP enc ⊆ QP enc := fun _ hA =>
      ofSet_mem_PromiseQP.1 (hPBPP (ofSet_mem_PromiseBPP.2 hA))
    have hMA : MA enc ⊆ NQuasiP enc := by
      rintro A ⟨q, p, V, hV, hMA⟩
      let V' : (α × List Bool) × List Bool → Bool := fun z =>
        V (z.1.1, z.1.2 ++ z.2.take (p.eval (enc z.1.1).length))
      have hV' : ComputableInPolyTime V' (encProd (encProd enc encBits) encBits) encBool :=
        hV.comp (ComputableInPolyTime.prod (by fun_prop)
          (ComputableInPolyTime.bitsAppend (by fun_prop)
            (ComputableInPolyTime.bitsTakeWithInput (by fun_prop) (by fun_prop))))
      obtain ⟨f, C, K, hfO, hf_spec⟩ := hdec hP (encProd enc encBits) p hV'
      have hℓ_pt : ComputableInPolyTime (fun x : α => q.eval (enc x).length) enc encUnary :=
        (ComputableInPolyTime.unary_eval q).comp (ComputableInPolyTime.encoding_length enc)
      obtain ⟨Tℓ, Sℓ, hTℓ, _, hℓO⟩ := hℓ_pt.exists_computableInO
      obtain ⟨Cℓ, dℓ, hCℓ⟩ := hTℓ.exists_le
      have hpair_poly : PolynomiallyBounded (fun N => 2 * N + 1 + q.eval N) :=
        (((PolynomiallyBounded.const 2).mul PolynomiallyBounded.id).add
          (PolynomiallyBounded.const 1)).add (polynomiallyBounded_polyEval q)
      obtain ⟨e_q, he_q⟩ := hpair_poly.exists_clog_le_mul_log
      let K_m : ℕ := K * (e_q + 1) ^ 8
      have hev_nt : ∀ᶠ n : ℕ in atTop,
          n + Cℓ * (n + 1) ^ dℓ + (C * 2 ^ (K_m * (Nat.log 2 n + 1) ^ 8) + C) ≤
            (C + 2) * 2 ^ (Nat.log 2 n + 1) ^ 9 + (C + 2) := by
        have hpoly_lt : ∀ᶠ n : ℕ in atTop, n + Cℓ * (n + 1) ^ dℓ ≤ 2 ^ (Nat.log 2 n + 1) ^ 9 := by
          filter_upwards [eventually_ge_atTop (2 ^ (Cℓ.size + dℓ + 4))] with n hn
          have hL : Cℓ.size + dℓ + 4 ≤ Nat.log 2 n + 1 := by
            have := (Nat.le_log_iff_pow_le Nat.one_lt_two (by
              have := Nat.one_le_two_pow (n := Cℓ.size + dℓ + 4); omega)).2 hn
            omega
          have hM1 : n + 1 ≤ 2 ^ (Nat.log 2 n + 1) :=
            Nat.succ_le_of_lt (Nat.lt_pow_succ_log_self Nat.one_lt_two n)
          have hpow1 : (n + 1) ^ dℓ ≤ 2 ^ (dℓ * (Nat.log 2 n + 1)) :=
            (Nat.pow_le_pow_left hM1 dℓ).trans_eq (by rw [← pow_mul, mul_comm])
          have hC1 : Cℓ ≤ 2 ^ Cℓ.size := (Nat.lt_size_self Cℓ).le
          have hterm1 : Cℓ * (n + 1) ^ dℓ ≤ 2 ^ (Cℓ.size + (dℓ + 1) * (Nat.log 2 n + 1)) := by
            have hstep : Cℓ * (n + 1) ^ dℓ ≤ 2 ^ (Cℓ.size + dℓ * (Nat.log 2 n + 1)) :=
              (Nat.mul_le_mul hC1 hpow1).trans_eq (pow_add 2 _ _).symm
            exact hstep.trans (Nat.pow_le_pow_right two_pos (by nlinarith))
          have hL1 : 1 ≤ Nat.log 2 n + 1 := Nat.succ_pos _
          have hexp1 : Cℓ.size + (dℓ + 1) * (Nat.log 2 n + 1) + 1 ≤ (Nat.log 2 n + 1) ^ 9 := by
            have hsq : (Nat.log 2 n + 1) ^ 2 ≤ (Nat.log 2 n + 1) ^ 9 :=
              Nat.pow_le_pow_right hL1 (by decide)
            have hquad : Cℓ.size + (dℓ + 1) * (Nat.log 2 n + 1) + 1 ≤
                (Nat.log 2 n + 1) ^ 2 := by
              rw [sq]; nlinarith
            exact hquad.trans hsq
          have hn_le : n ≤ 2 ^ (Cℓ.size + (dℓ + 1) * (Nat.log 2 n + 1)) := by
            have : n ≤ 2 ^ (Nat.log 2 n + 1) := (Nat.lt_pow_succ_log_self Nat.one_lt_two n).le
            exact this.trans (Nat.pow_le_pow_right two_pos (by nlinarith))
          have hsum2 : n + Cℓ * (n + 1) ^ dℓ ≤
              2 ^ (Cℓ.size + (dℓ + 1) * (Nat.log 2 n + 1) + 1) := by
            rw [pow_succ']; omega
          exact hsum2.trans (Nat.pow_le_pow_right two_pos hexp1)
        filter_upwards [hpoly_lt, eventually_ge_atTop (2 ^ K_m)] with n hp hn
        have hmul := Nat.mul_le_mul_left C (pow_mul_log_pow8_le hn)
        rw [add_mul]
        omega
      obtain ⟨N_nt, hN_nt⟩ := eventually_atTop.1 hev_nt
      let B_fin : ℕ :=
        N_nt + Cℓ * (N_nt + 1) ^ dℓ + (C * 2 ^ (K_m * (Nat.log 2 N_nt + 1) ^ 8) + C)
      have hset : A = {a | ∃ w : List Bool, w.length = q.eval (enc a).length ∧
          f (a, w) = true} := by
        ext a
        have htransfer (w : List Bool) (b : Bool) :
            BoundedErrorAt (encProd enc encBits) p V' (a, w) b ↔
              BoundedErrorAt enc p (fun y => V (y.1, w ++ y.2)) a b := by
          set K_p := p.eval (encProd enc encBits (a, w)).length
          set k_p := p.eval (enc a).length
          have hlen_le : (enc a).length ≤ (encProd enc encBits (a, w)).length := by
            rw [encProd_apply, List.length_append, length_delimit]; dsimp only; omega
          have hkK : k_p ≤ K_p := Polynomial.monotone_eval p hlen_le
          change 2 * 2 ^ K_p ≤ 3 * #{r : Fin K_p → Bool |
              V (a, w ++ (List.ofFn r).take k_p) = b} ↔
            2 * 2 ^ k_p ≤ 3 * #{r : Fin k_p → Bool | V (a, w ++ List.ofFn r) = b}
          rw [BitString.card_filter_take hkK fun u => V (a, w ++ u) = b,
            ← Nat.sub_add_cancel hkK, pow_add, Nat.add_sub_cancel, mul_left_comm 2,
            mul_left_comm 3, mul_le_mul_iff_right₀ (Nat.two_pow_pos _)]
        constructor
        · intro ha
          obtain ⟨y, hy⟩ := (hMA a).1 ha
          exact ⟨List.ofFn y, List.length_ofFn, hf_spec (a, List.ofFn y) true
            ((htransfer (List.ofFn y) true).2 hy)⟩
        · rintro ⟨w, hw, hfw⟩
          by_contra ha
          have hno := (hMA a).2 ha (BitString.ofList _ w)
          have hno' : BoundedErrorAt enc p (fun y => V (y.1, w ++ y.2)) a false := by
            rwa [BitString.ofFn_ofList hw] at hno
          exact Bool.false_ne_true
            ((hf_spec (a, w) false ((htransfer w false).2 hno')).symm.trans hfw)
      refine mem_NQuasiP_iff.2 ⟨9, ?_⟩
      rw [hset]
      refine setOf_exists_mem_NTIME hℓO hfO (C := C + 2 + B_fin) fun a w hw => ?_
      set n := (enc a).length
      have hpw_len : (encProd enc encBits (a, w)).length = 2 * n + 1 + q.eval n := by
        simp only [encProd_apply, encBits_apply, List.length_append, length_delimit, hw, n]
      have hlog_pw : Nat.log 2 (encProd enc encBits (a, w)).length + 1 ≤
          (e_q + 1) * (Nat.log 2 n + 1) := by
        rw [hpw_len]
        have h1 : Nat.log 2 (2 * n + 1 + q.eval n) ≤ Nat.clog 2 (2 * n + 1 + q.eval n) :=
          Nat.log_le_clog 2 _
        have h2 := he_q n
        have h3 : 1 ≤ Nat.log 2 n + 1 := Nat.succ_pos _
        nlinarith
      have hKf : K * (Nat.log 2 (encProd enc encBits (a, w)).length + 1) ^ 8 ≤
          K_m * (Nat.log 2 n + 1) ^ 8 := by
        dsimp only [K_m]
        calc K * (Nat.log 2 (encProd enc encBits (a, w)).length + 1) ^ 8
            ≤ K * ((e_q + 1) * (Nat.log 2 n + 1)) ^ 8 :=
              Nat.mul_le_mul_left K (Nat.pow_le_pow_left hlog_pw 8)
          _ = K * (e_q + 1) ^ 8 * (Nat.log 2 n + 1) ^ 8 := by rw [mul_pow]; ring
      have hT_le : n + Tℓ a +
            (C * 2 ^ (K * (Nat.log 2 (encProd enc encBits (a, w)).length + 1) ^ 8) + C) ≤
          n + Cℓ * (n + 1) ^ dℓ + (C * 2 ^ (K_m * (Nat.log 2 n + 1) ^ 8) + C) :=
        Nat.add_le_add (Nat.add_le_add_left (hCℓ a) n)
          (Nat.add_le_add_right (Nat.mul_le_mul_left C (Nat.pow_le_pow_right two_pos hKf)) C)
      refine hT_le.trans ?_
      by_cases hbig : N_nt ≤ n
      · have h1 := hN_nt n hbig
        have h2 : (C + 2) * 2 ^ (Nat.log 2 n + 1) ^ 9 + (C + 2) ≤
            (C + 2 + B_fin) * 2 ^ (Nat.log 2 n + 1) ^ 9 + (C + 2 + B_fin) := by
          have := Nat.mul_le_mul_right (2 ^ (Nat.log 2 n + 1) ^ 9) (Nat.le_add_right (C + 2) B_fin)
          omega
        exact h1.trans h2
      · have hle : n ≤ N_nt := by omega
        have h1 : n + Cℓ * (n + 1) ^ dℓ + (C * 2 ^ (K_m * (Nat.log 2 n + 1) ^ 8) + C) ≤ B_fin := by
          dsimp only [B_fin]
          have hlg := Nat.log_mono_right (b := 2) hle
          have hp1 := Nat.mul_le_mul_left Cℓ (Nat.pow_le_pow_left (by omega : n + 1 ≤ N_nt + 1) dℓ)
          have hlg1 : Nat.log 2 n + 1 ≤ Nat.log 2 N_nt + 1 := by omega
          have hp2 := Nat.mul_le_mul_left C (Nat.pow_le_pow_right two_pos
            (Nat.mul_le_mul_left K_m (Nat.pow_le_pow_left hlg1 8)))
          omega
        omega
    exact ⟨hPBPP, hBPP, hMA⟩
  · exact Or.inl hP

end QuasipolyDerandHelpers


section GateMismatchHelpers
open Cslib.Circuits.Boolean.Unbounded

/-- Unary negation formula over `Unbounded.extSignature`. -/
private def fNot {k : ℕ} (a : Formula extSignature k) : Formula extSignature k :=
  .gate (.ac .not) fun _ => a

/-- Binary conjunction formula over `Unbounded.extSignature`. -/
private def fAnd2 {k : ℕ} (a b : Formula extSignature k) : Formula extSignature k :=
  .gate (.ac (.and 2)) ![a, b]

/-- Ternary conjunction formula over `Unbounded.extSignature`. -/
private def fAnd3 {k : ℕ} (a b c : Formula extSignature k) : Formula extSignature k :=
  .gate (.ac (.and 3)) ![a, b, c]

/-- Binary disjunction formula over `Unbounded.extSignature`. -/
private def fOr2 {k : ℕ} (a b : Formula extSignature k) : Formula extSignature k :=
  .gate (.ac (.or 2)) ![a, b]

/-- Ternary disjunction formula over `Unbounded.extSignature`. -/
private def fOr3 {k : ℕ} (a b c : Formula extSignature k) : Formula extSignature k :=
  .gate (.ac (.or 3)) ![a, b, c]

/-- Mismatch formula for `.const false`: outputs `v 0 != false`. -/
private def mismatchConstFalse : Formula extSignature 1 :=
  .input 0

/-- Mismatch formula for `.const true`: outputs `v 0 != true`. -/
private def mismatchConstTrue : Formula extSignature 1 :=
  fNot (.input 0)

/-- Depth-`≤ 3` mismatch formula for `.not`: outputs `v 0 != !v 1`. -/
private def mismatchNot : Formula extSignature 2 :=
  fOr2 (fAnd2 (.input 0) (.input 1)) (fAnd2 (fNot (.input 0)) (fNot (.input 1)))

/-- Depth-`≤ 3` mismatch formula for `.and`: outputs `v 0 != (v 1 && v 2)`. -/
private def mismatchAnd : Formula extSignature 3 :=
  fOr3 (fAnd2 (.input 0) (fNot (.input 1)))
    (fAnd2 (.input 0) (fNot (.input 2)))
    (fAnd3 (fNot (.input 0)) (.input 1) (.input 2))

/-- Depth-`≤ 3` mismatch formula for `.or`: outputs `v 0 != (v 1 || v 2)`. -/
private def mismatchOr : Formula extSignature 3 :=
  fOr3 (fAnd2 (fNot (.input 0)) (.input 1))
    (fAnd2 (fNot (.input 0)) (.input 2))
    (fAnd3 (.input 0) (fNot (.input 1)) (fNot (.input 2)))

/-- `fNot` negates its subformula under `extInterpretation g` for every extra gate family `g`. -/
private theorem eval_fNot (g : ∀ m, BooleanFunction m) {k : ℕ}
    (a : Formula extSignature k) (v : BitString k) :
    (fNot a).eval (extInterpretation g) v = !(a.eval (extInterpretation g) v) := by
  simp only [fNot, Formula.eval_gate, extInterpretation_ac, Unbounded.interpretation_not]

/-- `fAnd2` computes binary conjunction under `extInterpretation g`. -/
private theorem eval_fAnd2 (g : ∀ m, BooleanFunction m) {k : ℕ}
    (a b : Formula extSignature k) (v : BitString k) :
    (fAnd2 a b).eval (extInterpretation g) v =
      (a.eval (extInterpretation g) v && b.eval (extInterpretation g) v) := by
  simp only [fAnd2, Formula.eval_gate, extInterpretation_ac, interpretation_and,
    Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  cases a.eval (extInterpretation g) v <;> cases b.eval (extInterpretation g) v <;> rfl

/-- `fAnd3` computes ternary conjunction under `extInterpretation g`. -/
private theorem eval_fAnd3 (g : ∀ m, BooleanFunction m) {k : ℕ}
    (a b c : Formula extSignature k) (v : BitString k) :
    (fAnd3 a b c).eval (extInterpretation g) v =
      (a.eval (extInterpretation g) v &&
        b.eval (extInterpretation g) v &&
        c.eval (extInterpretation g) v) := by
  simp only [fAnd3, Formula.eval_gate, extInterpretation_ac, interpretation_and,
    Fin.forall_fin_succ, Fin.forall_fin_zero, and_true, Matrix.cons_val_zero]
  change decide (a.eval (extInterpretation g) v = true ∧
      b.eval (extInterpretation g) v = true ∧
      c.eval (extInterpretation g) v = true) = _
  cases a.eval (extInterpretation g) v <;>
    cases b.eval (extInterpretation g) v <;>
    cases c.eval (extInterpretation g) v <;> rfl

/-- `fOr2` computes binary disjunction under `extInterpretation g`. -/
private theorem eval_fOr2 (g : ∀ m, BooleanFunction m) {k : ℕ}
    (a b : Formula extSignature k) (v : BitString k) :
    (fOr2 a b).eval (extInterpretation g) v =
      (a.eval (extInterpretation g) v || b.eval (extInterpretation g) v) := by
  simp only [fOr2, Formula.eval_gate, extInterpretation_ac, interpretation_or,
    Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  cases a.eval (extInterpretation g) v <;> cases b.eval (extInterpretation g) v <;> rfl

/-- `fOr3` computes ternary disjunction under `extInterpretation g`. -/
private theorem eval_fOr3 (g : ∀ m, BooleanFunction m) {k : ℕ}
    (a b c : Formula extSignature k) (v : BitString k) :
    (fOr3 a b c).eval (extInterpretation g) v =
      (a.eval (extInterpretation g) v ||
        b.eval (extInterpretation g) v ||
        c.eval (extInterpretation g) v) := by
  simp only [fOr3, Formula.eval_gate, extInterpretation_ac, interpretation_or,
    Fin.exists_fin_succ, IsEmpty.exists_iff, or_false, Matrix.cons_val_zero]
  change decide (a.eval (extInterpretation g) v = true ∨
      b.eval (extInterpretation g) v = true ∨
      c.eval (extInterpretation g) v = true) = _
  cases a.eval (extInterpretation g) v <;>
    cases b.eval (extInterpretation g) v <;>
    cases c.eval (extInterpretation g) v <;> rfl

/-- `mismatchConstFalse` evaluates to `v 0 != false`. -/
private theorem eval_mismatchConstFalse (g : ∀ m, BooleanFunction m) (v : BitString 1) :
    mismatchConstFalse.eval (extInterpretation g) v = (v 0 != false) := by
  simp only [mismatchConstFalse, Formula.eval_input]
  cases v 0 <;> rfl

/-- `mismatchConstTrue` evaluates to `v 0 != true`. -/
private theorem eval_mismatchConstTrue (g : ∀ m, BooleanFunction m) (v : BitString 1) :
    mismatchConstTrue.eval (extInterpretation g) v = (v 0 != true) := by
  simp only [mismatchConstTrue, eval_fNot, Formula.eval_input]
  cases v 0 <;> rfl

/-- `mismatchNot` evaluates to `v 0 != !v 1`. -/
private theorem eval_mismatchNot (g : ∀ m, BooleanFunction m) (v : BitString 2) :
    mismatchNot.eval (extInterpretation g) v = (v 0 != !v 1) := by
  simp only [mismatchNot, eval_fOr2, eval_fAnd2, eval_fNot, Formula.eval_input]
  cases v 0 <;> cases v 1 <;> rfl

/-- `mismatchAnd` evaluates to `v 0 != (v 1 && v 2)`. -/
private theorem eval_mismatchAnd (g : ∀ m, BooleanFunction m) (v : BitString 3) :
    mismatchAnd.eval (extInterpretation g) v = (v 0 != (v 1 && v 2)) := by
  simp only [mismatchAnd, eval_fOr3, eval_fAnd3, eval_fAnd2, eval_fNot, Formula.eval_input]
  cases v 0 <;> cases v 1 <;> cases v 2 <;> rfl

/-- `mismatchOr` evaluates to `v 0 != (v 1 || v 2)`. -/
private theorem eval_mismatchOr (g : ∀ m, BooleanFunction m) (v : BitString 3) :
    mismatchOr.eval (extInterpretation g) v = (v 0 != (v 1 || v 2)) := by
  simp only [mismatchOr, eval_fOr3, eval_fAnd3, eval_fAnd2, eval_fNot, Formula.eval_input]
  cases v 0 <;> cases v 1 <;> cases v 2 <;> rfl

/-- Indexing `Fin.append x e` by `Wire.equivFin q s w` recovers `Wire.elim x e w`. -/
private theorem finAppend_equivFin {q s : ℕ} (x : BitString q) (e : Fin s → Bool) (w : Wire q s) :
    Fin.append x e (Wire.equivFin q s w) = Wire.elim x e w := by
  cases w with
  | input i => simp only [Wire.equivFin_input, Fin.append_left, Wire.elim_input]
  | gate k => simp only [Wire.equivFin_gate, Fin.append_right, Wire.elim_gate]

/-- Constant-depth (`≤ 3`) mismatch circuit on `q + Q.size` wires checking whether gate `k` of a
De Morgan circuit `Q` violates its gate equation. -/
private def gateMismatch {q m_out : ℕ} (Q : Circuit Boolean.signature q m_out) (k : Fin Q.size) :
    Circuit extSignature (q + Q.size) 1 :=
  let outFin : Fin (q + Q.size) := ⟨q + k.val, by omega⟩
  match Q.program.lines k with
  | ⟨.const false, _⟩ => (mismatchConstFalse.rename fun _ => outFin).toCircuit
  | ⟨.const true, _⟩ => (mismatchConstTrue.rename fun _ => outFin).toCircuit
  | ⟨.not, ws⟩ => (mismatchNot.rename ![outFin, Wire.equivFin q Q.size (ws 0)]).toCircuit
  | ⟨.and, ws⟩ =>
    (mismatchAnd.rename
      ![outFin, Wire.equivFin q Q.size (ws 0), Wire.equivFin q Q.size (ws 1)]).toCircuit
  | ⟨.or, ws⟩ =>
    (mismatchOr.rename
      ![outFin, Wire.equivFin q Q.size (ws 0), Wire.equivFin q Q.size (ws 1)]).toCircuit

private theorem depth_rename_toCircuit_le {σ : Signature} {n m d : ℕ} (f : Fin n → Fin m)
    (F : Formula σ n) (hd : F.depth ≤ d) : (F.rename f).toCircuit.depth ≤ d :=
  (Formula.depth_toCircuit_le _).trans
    ((Formula.depth_bind_le (c := 0) (fun _ => le_rfl) F).trans hd)

/-- Every single-gate mismatch circuit `gateMismatch Q k` has depth at most `3`. -/
private theorem depth_gateMismatch_le {q m_out : ℕ} (Q : Circuit Boolean.signature q m_out)
    (k : Fin Q.size) : (gateMismatch Q k).depth ≤ 3 := by
  unfold gateMismatch
  rcases Q.program.lines k with ⟨op, ws⟩
  cases op with
  | const b => cases b <;> exact depth_rename_toCircuit_le _ _ (by decide)
  | not => exact depth_rename_toCircuit_le _ _ (by decide)
  | and => exact depth_rename_toCircuit_le _ _ (by decide)
  | or => exact depth_rename_toCircuit_le _ _ (by decide)

/-- Every single-gate mismatch circuit `gateMismatch Q k` has at most `8` gates. -/
private theorem size_gateMismatch_le {q m_out : ℕ} (Q : Circuit Boolean.signature q m_out)
    (k : Fin Q.size) : (gateMismatch Q k).size ≤ 8 := by
  unfold gateMismatch
  rcases Q.program.lines k with ⟨op, ws⟩
  cases op with
  | const b =>
    cases b <;> (rw [Formula.size_toCircuit, ← Formula.cost_one, Formula.cost_rename]; decide)
  | not => rw [Formula.size_toCircuit, ← Formula.cost_one, Formula.cost_rename]; decide
  | and => rw [Formula.size_toCircuit, ← Formula.cost_one, Formula.cost_rename]; decide
  | or => rw [Formula.size_toCircuit, ← Formula.cost_one, Formula.cost_rename]; decide

/-- Every single-gate mismatch circuit `gateMismatch Q k` has total wire fan-in at most `16`. -/
private theorem cost_program_gateMismatch_le {q m_out : ℕ} (Q : Circuit Boolean.signature q m_out)
    (k : Fin Q.size) : (gateMismatch Q k).program.cost extSignature.Arity ≤ 16 := by
  unfold gateMismatch
  rcases Q.program.lines k with ⟨op, ws⟩
  cases op with
  | const b =>
    cases b <;> (rw [Formula.cost_toCircuit, Formula.cost_rename]; decide)
  | not => rw [Formula.cost_toCircuit, Formula.cost_rename]; decide
  | and => rw [Formula.cost_toCircuit, Formula.cost_rename]; decide
  | or => rw [Formula.cost_toCircuit, Formula.cost_rename]; decide

/-- Under `extInterpretation g` (for any extra gate family `g`), `gateMismatch Q k` evaluates to
`true` on `Fin.append x e` iff `e k` disagrees with `Q`'s gate equation at line `k`. -/
private theorem eval_gateMismatch (g : ∀ m, BooleanFunction m) {q m_out : ℕ}
    (Q : Circuit Boolean.signature q m_out) (k : Fin Q.size)
    (x : BitString q) (e : Fin Q.size → Bool) :
    (gateMismatch Q k).eval (extInterpretation g) (Fin.append x e) 0 =
      (e k != Boolean.interpretation (Q.program.lines k).op
        fun a => Wire.elim x e ((Q.program.lines k).wires a)) := by
  have hout : Fin.append x e ⟨q + k.val, by omega⟩ = e k := by
    change Fin.append x e (Fin.natAdd q k) = e k
    exact Fin.append_right x e k
  unfold gateMismatch
  rcases Q.program.lines k with ⟨op, ws⟩
  cases op with
  | const b =>
    cases b <;> simp only [Formula.eval_toCircuit, Formula.eval_rename, eval_mismatchConstFalse,
      eval_mismatchConstTrue, Function.comp_apply, hout, Boolean.interpretation]
  | not =>
    simp only [Formula.eval_toCircuit, Formula.eval_rename, eval_mismatchNot,
      Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      hout, finAppend_equivFin, Boolean.interpretation]
  | and =>
    simp only [Formula.eval_toCircuit, Formula.eval_rename, eval_mismatchAnd,
      Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, hout, finAppend_equivFin, Boolean.interpretation]
  | or =>
    simp only [Formula.eval_toCircuit, Formula.eval_rename, eval_mismatchOr,
      Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, hout, finAppend_equivFin, Boolean.interpretation]

/-- Raw circuit code builder over `Unbounded.ExtOp` matching `(gateMismatch Q k).code` for total
wire count `nW`, input count `q`, gate index `k`, and raw De Morgan gate `g`. -/
private def gateMismatchCode (nW q k : ℕ) (g : Boolean.Op × List ℕ) :
    List (ExtOp × List ℕ) × List ℕ :=
  match g.1 with
  | .const false => Circuit.formulaCode nW mismatchConstFalse fun _ => q + k
  | .const true => Circuit.formulaCode nW mismatchConstTrue fun _ => q + k
  | .not => Circuit.formulaCode nW mismatchNot ![q + k, g.2.getD 0 0]
  | .and => Circuit.formulaCode nW mismatchAnd ![q + k, g.2.getD 0 0, g.2.getD 1 0]
  | .or => Circuit.formulaCode nW mismatchOr ![q + k, g.2.getD 0 0, g.2.getD 1 0]

/-- `(gateMismatch Q k).code` equals `gateMismatchCode` applied to `(Q.program.lines k).code`. -/
private theorem code_gateMismatch {q m_out : ℕ} (Q : Circuit Boolean.signature q m_out)
    (k : Fin Q.size) :
    (gateMismatch Q k).code =
      gateMismatchCode (q + Q.size) q k.val (Q.program.lines k).code := by
  unfold gateMismatch gateMismatchCode
  rcases Q.program.lines k with ⟨op, ws⟩
  cases op with
  | const b =>
    cases b <;> (rw [← Circuit.formulaCode_eq_code]; rfl)
  | not =>
    rw [← Circuit.formulaCode_eq_code]
    congr 1; funext i
    match i with
    | 0 => rfl
    | 1 => simp only [Line.code, List.ofFn_succ, List.getD_cons_zero, Wire.toNat]; rfl
  | and =>
    rw [← Circuit.formulaCode_eq_code]
    congr 1; funext i
    match i with
    | 0 => rfl
    | 1 => simp only [Line.code, List.ofFn_succ, List.getD_cons_zero, Wire.toNat]; rfl
    | 2 =>
      simp only [Line.code, List.ofFn_succ, List.getD_cons_succ, List.getD_cons_zero, Wire.toNat]
      rfl
  | or =>
    rw [← Circuit.formulaCode_eq_code]
    congr 1; funext i
    match i with
    | 0 => rfl
    | 1 => simp only [Line.code, List.ofFn_succ, List.getD_cons_zero, Wire.toNat]; rfl
    | 2 =>
      simp only [Line.code, List.ofFn_succ, List.getD_cons_succ, List.getD_cons_zero, Wire.toNat]
      rfl

/-- Mapping `gateMismatchCode` across `Q.code.1.zipIdx` produces the list of codes of all
single-gate mismatch circuits `gateMismatch Q k`. -/
private theorem map_zipIdx_gateMismatchCode {q m_out : ℕ} (Q : Circuit Boolean.signature q m_out) :
    Q.code.1.zipIdx.map (fun gk => gateMismatchCode (q + Q.size) q gk.2 gk.1) =
      List.ofFn fun k : Fin Q.size => (gateMismatch Q k).code := by
  have hlen : Q.code.1.length = Q.size := Circuit.length_code_fst Q
  refine List.ext_getElem (by simp only [List.length_map, List.length_zipIdx, List.length_ofFn,
    hlen]) fun i hi₁ hi₂ => ?_
  have hi : i < Q.size := by simpa only [List.length_ofFn] using hi₂
  have hcode_eq := Program.code_eq_ofFn_lines Q.program
  have hget : Q.code.1[i]'(hlen ▸ hi) = (Q.program.lines ⟨i, hi⟩).code := by
    change Q.program.code[i]'(by rw [Program.length_code]; exact hi) = _
    simp only [hcode_eq, List.getElem_ofFn]
  simp only [List.getElem_map, List.getElem_zipIdx, List.getElem_ofFn, zero_add, hget,
    code_gateMismatch]

/-- Compiling `(nW, q, g, k)` to `gateMismatchCode nW q k g` is computable in polynomial time on a
multi-tape Turing machine. -/
private theorem computableInPolyTime_gateMismatchCode :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × ((Boolean.Op × List ℕ) × ℕ) =>
        gateMismatchCode p.1.1 p.1.2 p.2.2 p.2.1)
      (encProd (encProd encNat encNat) (encProd Boolean.encGate encUnary))
      (Circuit.encCode encExtOp) := by
  open ComputableInPolyTime in
  let In := (ℕ × ℕ) × ((Boolean.Op × List ℕ) × ℕ)
  let encIn := encProd (encProd encNat encNat) (encProd Boolean.encGate encUnary)
  have hnW : ComputableInPolyTime (fun p : In => p.1.1) encIn encNat := (fst _ _).fst'
  have hq : ComputableInPolyTime (fun p : In => p.1.2) encIn encNat := (fst _ _).snd'
  have hk : ComputableInPolyTime (fun p : In => p.2.2) encIn encNat :=
    unary_to_binary.comp (snd _ _).snd'
  have hout : ComputableInPolyTime (fun p : In => p.1.2 + p.2.2) encIn encNat :=
    binary_add' hq hk
  have hop : ComputableInPolyTime (fun p : In => p.2.1.1) encIn Boolean.encOp :=
    (snd _ _).fst'.fst'
  have hws : ComputableInPolyTime (fun p : In => p.2.1.2) encIn (encList encNat) :=
    (snd _ _).fst'.snd'
  have hw0 : ComputableInPolyTime (fun p : In => p.2.1.2.getD 0 0) encIn encNat :=
    ((headD (encA := encNat) (encL := encList encNat) 0).comp hws).of_enc_eq fun p =>
      congrArg encNat (by dsimp only [Function.comp_apply]; cases p.2.1.2 <;> rfl)
  have hw1 : ComputableInPolyTime (fun p : In => p.2.1.2.getD 1 0) encIn encNat :=
    ((headD (encA := encNat) (encL := encList encNat) 0).comp
      ((tail (encA := encNat) (encL := encList encNat)).comp hws)).of_enc_eq fun p =>
      congrArg encNat (by
        dsimp only [Function.comp_apply]
        rcases p.2.1.2 with _ | ⟨_, _ | ⟨_, _⟩⟩ <;> rfl)
  have hfFalse := Circuit.computableInPolyTime_formulaCode (encOp := encExtOp)
    mismatchConstFalse hnW (fun _ => hout)
  have hfTrue := Circuit.computableInPolyTime_formulaCode (encOp := encExtOp)
    mismatchConstTrue hnW (fun _ => hout)
  have hfNot := Circuit.computableInPolyTime_formulaCode (encOp := encExtOp)
    (wires := fun p : In => ![p.1.2 + p.2.2, p.2.1.2.getD 0 0]) mismatchNot hnW fun i => by
      fin_cases i
      · exact hout
      · exact hw0
  have hfAnd := Circuit.computableInPolyTime_formulaCode (encOp := encExtOp)
    (wires := fun p : In => ![p.1.2 + p.2.2, p.2.1.2.getD 0 0, p.2.1.2.getD 1 0])
    mismatchAnd hnW fun i => by
      fin_cases i
      · exact hout
      · exact hw0
      · exact hw1
  have hfOr := Circuit.computableInPolyTime_formulaCode (encOp := encExtOp)
    (wires := fun p : In => ![p.1.2 + p.2.2, p.2.1.2.getD 0 0, p.2.1.2.getD 1 0])
    mismatchOr hnW fun i => by
      fin_cases i
      · exact hout
      · exact hw0
      · exact hw1
  have isOp (target : Boolean.Op) :
      ComputableInPolyTime (fun p : In => decide (p.2.1.1 = target)) encIn encBool :=
    (of_finite (encIn := Boolean.encOp) (encOut := encBool) fun op =>
      decide (op = target)).comp hop
  exact ((isOp (.const false)).ite hfFalse
    ((isOp (.const true)).ite hfTrue
      ((isOp .not).ite hfNot
        ((isOp .and).ite hfAnd hfOr)))).of_enc_eq fun p => congrArg _ <| by
    dsimp only [gateMismatchCode]
    cases p.2.1.1 with
    | const b => cases b <;> rfl
    | not => rfl
    | and => rfl
    | or => rfl

private def allWiresExt {q s : ℕ} (E : Circuit Unbounded.extSignature q s) :
    Circuit Unbounded.extSignature q (q + s) :=
  (Circuit.wiring Unbounded.extSignature id).append E

private def verifyDeMorganExtGen {q m_out : ℕ} (Q : Circuit Boolean.signature q m_out)
    (E : Circuit Unbounded.extSignature q Q.size) :
    Circuit Unbounded.extSignature q 1 :=
  ((Circuit.oneGate (σ := Unbounded.extSignature) (.ac (.or Q.size)) id).comp
    (Circuit.pi (gateMismatch Q))).comp (allWiresExt E)

private theorem depth_verifyDeMorganExtGen_le {q m_out : ℕ} (Q : Circuit Boolean.signature q m_out)
    (E : Circuit Unbounded.extSignature q Q.size) :
    (verifyDeMorganExtGen Q E).depth ≤ E.depth + 4 := by
  unfold verifyDeMorganExtGen allWiresExt
  have hpi : (Circuit.pi (gateMismatch Q)).depth ≤ 3 :=
    Circuit.depth_pi_le _ fun k => depth_gateMismatch_le Q k
  have hor : ((Circuit.oneGate (σ := Unbounded.extSignature) (.ac (.or Q.size)) id).comp
      (Circuit.pi (gateMismatch Q))).depth ≤ 4 := by
    have h := Circuit.depth_comp_le
      (Circuit.oneGate (σ := Unbounded.extSignature) (.ac (.or Q.size)) id)
      (Circuit.pi (gateMismatch Q))
    simp only [Circuit.depth_oneGate] at h
    omega
  have hall : ((Circuit.wiring Unbounded.extSignature id).append E).depth ≤ E.depth := by
    have h := Circuit.depth_append_le (Circuit.wiring Unbounded.extSignature (id : Fin q → Fin q)) E
    simp only [Circuit.depth_wiring, Nat.zero_max] at h
    exact h
  have hcomp := Circuit.depth_comp_le
    ((Circuit.oneGate (σ := Unbounded.extSignature) (.ac (.or Q.size)) id).comp
      (Circuit.pi (gateMismatch Q)))
    ((Circuit.wiring Unbounded.extSignature id).append E)
  omega

/-- `verifyDeMorganExtGen Q E` has size at most `E.size + 8 * Q.size + 1`. -/
private theorem size_verifyDeMorganExtGen_le {q m_out : ℕ} (Q : Circuit Boolean.signature q m_out)
    (E : Circuit Unbounded.extSignature q Q.size) :
    (verifyDeMorganExtGen Q E).size ≤ E.size + 8 * Q.size + 1 := by
  unfold verifyDeMorganExtGen allWiresExt
  rw [Circuit.size_comp, Circuit.size_comp, Circuit.size_append, Circuit.size_wiring,
    Circuit.size_oneGate, Circuit.size_pi]
  have hsum : (∑ k : Fin Q.size, (gateMismatch Q k).size) ≤ 8 * Q.size :=
    (Finset.sum_le_card_nsmul Finset.univ (fun k => (gateMismatch Q k).size) 8
      fun k _ => size_gateMismatch_le Q k).trans
      (by simp [Finset.card_univ, Fintype.card_fin, Nat.mul_comm])
  change 0 + E.size + (∑ k : Fin Q.size, (gateMismatch Q k).size + 1) ≤ _
  omega

/-- `verifyDeMorganExtGen Q E` has total fan-in at most `E.totalFanIn + 17 * Q.size`. -/
private theorem totalFanIn_verifyDeMorganExtGen_le {q m_out : ℕ}
    (Q : Circuit Boolean.signature q m_out)
    (E : Circuit Unbounded.extSignature q Q.size) :
    (verifyDeMorganExtGen Q E).totalFanIn ≤ E.totalFanIn + 17 * Q.size := by
  unfold verifyDeMorganExtGen allWiresExt
  rw [Circuit.totalFanIn, Circuit.cost_program_comp, Circuit.cost_program_comp]
  have happ : ((Circuit.wiring Unbounded.extSignature (id : Fin q → Fin q)).append E).program.cost
      Unbounded.extSignature.Arity = E.totalFanIn := by
    change ((Circuit.wiring Unbounded.extSignature (id : Fin q → Fin q)).program.append
      Wire.input E.program).cost Unbounded.extSignature.Arity = E.totalFanIn
    rw [Program.cost_append, Circuit.cost_program_wiring, Nat.zero_add]
    rfl
  rw [happ, Circuit.cost_program_pi, Circuit.cost_program_oneGate]
  have hsum : (∑ k : Fin Q.size,
      (gateMismatch Q k).program.cost Unbounded.extSignature.Arity) ≤ 16 * Q.size :=
    (Finset.sum_le_card_nsmul Finset.univ _ 16
      fun k _ => cost_program_gateMismatch_le Q k).trans
      (by simp [Finset.card_univ, Fintype.card_fin, Nat.mul_comm])
  have har : Unbounded.extSignature.Arity (.ac (.or Q.size)) = Q.size := rfl
  linarith


private theorem eval_verifyDeMorganExtGen_eq_false_iff (g : ∀ k, BooleanFunction k) {q m_out : ℕ}
    (Q : Circuit Boolean.signature q m_out) (E : Circuit Unbounded.extSignature q Q.size)
    (idx : BitString q) :
    (verifyDeMorganExtGen Q E).eval (Unbounded.extInterpretation g) idx 0 = false ↔
      E.eval (Unbounded.extInterpretation g) idx = Q.program.eval Boolean.interpretation idx := by
  set I := Unbounded.extInterpretation g
  have hval : (verifyDeMorganExtGen Q E).eval I idx 0 =
       decide (∃ k : Fin Q.size,
        (E.eval I idx k != Boolean.interpretation (Q.program.lines k).op
          fun a => Wire.elim idx (E.eval I idx) ((Q.program.lines k).wires a)) = true) := by
    simp only [I, verifyDeMorganExtGen, allWiresExt, Circuit.eval_comp, Circuit.eval_oneGate,
      Circuit.eval_pi, Circuit.eval_append, Circuit.eval_wiring, Function.comp_id, id_eq,
      Unbounded.extInterpretation_ac, Unbounded.interpretation_or, eval_gateMismatch]
  rw [hval, decide_eq_false_iff_not, not_exists]
  simp only [bne_iff_ne, ne_eq, not_not]
  constructor
  · intro hall
    have htr := Q.program.eq_trace_of_forall_gate (I := Boolean.interpretation)
      (v := Wire.elim idx (E.eval I idx)) (x := idx) (fun _ => rfl) hall
    funext k
    exact congrFun htr (.gate k)
  · intro heq k
    rw [heq]
    exact Q.program.trace_gate Boolean.interpretation idx k


private def verifyDeMorganExtGenCode (q : ℕ)
    (qGates : List (Boolean.Op × List ℕ))
    (eCode : List (Unbounded.ExtOp × List ℕ) × List ℕ) :
    List (Unbounded.ExtOp × List ℕ) × List ℕ :=
  let s := qGates.length
  let nW := q + s
  let checks := qGates.zipIdx.map fun gk => gateMismatchCode nW q gk.2 gk.1
  let piCode := Circuit.appendCodes nW checks
  let orCode : List (Unbounded.ExtOp × List ℕ) × List ℕ :=
    ([(.ac (.or s), List.range s)], [s])
  let allW := Circuit.appendCode q ([], List.range q) eCode
  Circuit.compCode q (Circuit.compCode nW orCode piCode) allW

/-- Raw circuit code expansion of `verifyDeMorganExtGen Q E`. -/
private theorem code_verifyDeMorganExtGen {q m_out : ℕ}
    (Q : Circuit Boolean.signature q m_out) (E : Circuit Unbounded.extSignature q Q.size) :
    (verifyDeMorganExtGen Q E).code = verifyDeMorganExtGenCode q Q.code.1 E.code := by
  have hchecks := map_zipIdx_gateMismatchCode Q
  have hall : (allWiresExt E).code = Circuit.appendCode q ([], List.range q) E.code := by
    unfold allWiresExt
    rw [Circuit.code_append,
      Circuit.code_wiring_eq_map (f := (id : Fin q → Fin q)) (g := id) (fun _ => rfl), List.map_id]
  have horS : (Circuit.oneGate (σ := Unbounded.extSignature) (.ac (.or Q.size)) id).code =
      ([(.ac (.or Q.size), List.range Q.size)], [Q.size]) := by
    rw [Circuit.code_oneGate]
    congr 1
    simp only [List.cons.injEq, Prod.mk.injEq, true_and, and_true]
    exact List.ext_getElem (by simp) fun i hi₁ _ => by simp
  unfold verifyDeMorganExtGen verifyDeMorganExtGenCode
  dsimp only
  rw [Circuit.code_comp, Circuit.code_comp, Circuit.code_pi, hall, horS,
    Circuit.length_code_fst, hchecks]


private theorem computableInPolyTime_verifyDeMorganExtGenCode :
    ComputableInPolyTime
      (fun p : ℕ × (List (Boolean.Op × List ℕ) ×
          (List (Unbounded.ExtOp × List ℕ) × List ℕ)) =>
        verifyDeMorganExtGenCode p.1 p.2.1 p.2.2)
      (encProd encUnary (encProd (encList Boolean.encGate) (Circuit.encCode Unbounded.encExtOp)))
      (Circuit.encCode Unbounded.encExtOp) := by
  open ComputableInPolyTime in
  let encE := Circuit.encCode Unbounded.encExtOp
  let In := ℕ × (List (Boolean.Op × List ℕ) × (List (Unbounded.ExtOp × List ℕ) × List ℕ))
  let encIn := encProd encUnary (encProd (encList Boolean.encGate) encE)
  have hqU : ComputableInPolyTime (fun p : In => p.1) encIn encUnary := fst _ _
  have hqB : ComputableInPolyTime (fun p : In => p.1) encIn encNat := unary_to_binary.comp hqU
  have hQgates : ComputableInPolyTime (fun p : In => p.2.1) encIn (encList Boolean.encGate) :=
    (snd _ _).fst'
  have hsU : ComputableInPolyTime (fun p : In => p.2.1.length) encIn encUnary :=
    (length Boolean.encGate).comp hQgates
  have hsB : ComputableInPolyTime (fun p : In => p.2.1.length) encIn encNat :=
    unary_to_binary.comp hsU
  have hnWB : ComputableInPolyTime (fun p : In => p.1 + p.2.1.length) encIn encNat :=
    binary_add' hqB hsB
  have hE : ComputableInPolyTime (fun p : In => p.2.2) encIn encE := (snd _ _).snd'
  have hzip : ComputableInPolyTime (fun p : In => p.2.1.zipIdx) encIn
      (encList (encProd Boolean.encGate encUnary)) :=
    (zipIdx Boolean.encGate).comp hQgates
  have hchecks : ComputableInPolyTime
      (fun p : In => p.2.1.zipIdx.map fun gk =>
        gateMismatchCode (p.1 + p.2.1.length) p.1 gk.2 gk.1)
      encIn (encList encE) :=
    mapWithInput hzip
      (computableInPolyTime_gateMismatchCode.comp
        (((hnWB.prod hqB).comp (fst _ _)).prod (snd _ _)))
  have hpi := Circuit.computableInPolyTime_appendCodes hnWB hchecks
  have hrangeS : ComputableInPolyTime (fun p : In => List.range p.2.1.length)
      encIn (encList encNat) :=
    (unary_to_binary.map.comp (range.comp hsU)).of_enc_eq fun p =>
      congrArg (encList encNat) (by simp only [Function.comp_apply, List.map_id'])
  have horCode : ComputableInPolyTime
      (fun p : In => ([((Unbounded.ExtOp.ac (.or p.2.1.length)),
          List.range p.2.1.length)], [p.2.1.length]))
      encIn encE :=
    (((Unbounded.computableInPolyTime_extOr.comp hsU).prod hrangeS).cons' (const [])).prod
      (hsB.cons' (const []))
  have hrangeQ : ComputableInPolyTime (fun p : In => (([] : List (Unbounded.ExtOp × List ℕ)),
      List.range p.1)) encIn encE :=
    (const []).prod ((unary_to_binary.map.comp (range.comp hqU)).of_enc_eq fun p =>
      congrArg (encList encNat) (by simp only [Function.comp_apply, List.map_id']))
  have hallW := Circuit.computableInPolyTime_appendCode hqB hrangeQ hE
  exact Circuit.computableInPolyTime_compCode hqB
    (Circuit.computableInPolyTime_compCode hnWB horCode hpi) hallW

private theorem extArity_eq (op : Unbounded.ExtOp) :
    Unbounded.extSignature.Arity op = if op.toNat = 0 then 1 else (op.toNat - 1) / 3 := by
  rcases op with (_ | m | m) | m
  · rfl
  · simp [Unbounded.ExtOp.arity, Unbounded.Op.arity, Unbounded.ExtOp.toNat]
  · simp [Unbounded.ExtOp.arity, Unbounded.Op.arity, Unbounded.ExtOp.toNat]; omega
  · simp [Unbounded.ExtOp.arity, Unbounded.ExtOp.toNat]; omega

private theorem computableInPolyTime_extArity :
    ComputableInPolyTime Unbounded.extSignature.Arity Unbounded.encExtOp encNat := by
  have h1 : ComputableInPolyTime (fun op : Unbounded.ExtOp =>
      if op.toNat = 0 then 1 else (op.toNat - 1) / 3) Unbounded.encExtOp encNat := by
    realize_ppt
  exact h1.of_enc_eq fun op => congrArg encNat (extArity_eq op)

private theorem computableInPolyTime_restrictMask :
    ComputableInPolyTime (fun p : List Bool × List Bool => NisanWigderson.restrictMask p.1 p.2)
      (encProd encBits encBits) encBits := by
  unfold NisanWigderson.restrictMask
  fun_prop

end GateMismatchHelpers

/-- Truth table on `Nat.log 2 y.length` bits extracted from the output bitstring `F y` via
little-endian bit indexing `BitString.equivFin`. -/
def ttSlice (F : List Bool → List Bool) (y : List Bool) :
    BooleanFunction (Nat.log 2 y.length) :=
  fun i => (F y).getD (BitString.equivFin (Nat.log 2 y.length) i).val false

/-- Unfolding rule for `ttSlice`. -/
@[simp]
theorem ttSlice_apply (F : List Bool → List Bool) (y : List Bool)
    (i : BitString (Nat.log 2 y.length)) :
    ttSlice F y i = (F y).getD (BitString.equivFin (Nat.log 2 y.length) i).val false := by
  rfl

/-- Sentinel-padded query string `x ++ [true] ++ 0^(len - (|x| + 1))` of length `len` (when
`|x| + 1 ≤ len`). Injectively embeds `x` into fixed-length slices. -/
def padSentinel (x : List Bool) (len : ℕ) : List Bool :=
  x ++ [true] ++ List.replicate (len - (x.length + 1)) false

/-- Unfolding rule for `padSentinel`. -/
@[simp]
theorem padSentinel_apply (x : List Bool) (len : ℕ) :
    padSentinel x len = x ++ [true] ++ List.replicate (len - (x.length + 1)) false := by
  rfl

/-- Exact length of `padSentinel x len` when `x.length + 1 ≤ len`. -/
theorem length_padSentinel {x : List Bool} {len : ℕ} (h : x.length + 1 ≤ len) :
    (padSentinel x len).length = len := by
  simp only [padSentinel, List.length_append, List.length_singleton, List.length_replicate]
  omega

/-- For fixed `len`, `padSentinel · len` is injective. -/
theorem padSentinel_injective (len : ℕ) {x₁ x₂ : List Bool}
    (heq : padSentinel x₁ len = padSentinel x₂ len) : x₁ = x₂ := by
  have hle : ∀ {a b : List Bool}, padSentinel a len = padSentinel b len → b.length ≤ a.length := by
    intro a b hab
    by_contra h
    have hlt : a.length < b.length := by omega
    have hidx := congrArg (·[b.length]?) hab
    have hsub : b.length - a.length = (b.length - (a.length + 1)) + 1 := by omega
    simp only [padSentinel, List.append_assoc, List.singleton_append] at hidx
    rw [List.getElem?_append_right (by omega), hsub, List.getElem?_cons_succ,
      List.getElem?_replicate,
      List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero] at hidx
    split_ifs at hidx
    cases hidx
  have hlen : x₁.length = x₂.length := le_antisymm (hle heq.symm) (hle heq)
  have htake := congrArg (List.take x₁.length) heq
  simpa only [padSentinel, List.append_assoc, List.take_left', hlen] using htake

/-- Computing `padSentinel (xFn a) (lenFn a)` runs in polynomial time whenever `xFn` is polytime
and `lenFn` is polytime in unary (hence polynomially bounded). -/
private theorem computableInPolyTime_padSentinel {α : Type} {enc : α ↪ List Bool}
    {xFn : α → List Bool} {lenFn : α → ℕ}
    (hx : ComputableInPolyTime xFn enc encBits)
    (hlen : ComputableInPolyTime lenFn enc encUnary) :
    ComputableInPolyTime (fun a => padSentinel (xFn a) (lenFn a)) enc encBits := by
  open ComputableInPolyTime in
  have htail : ComputableInPolyTime (fun a => List.replicate (lenFn a - ((xFn a).length + 1)) false)
      enc encBits :=
    (bitsReplicate false).comp
      (unary_sub' hlen (unary_add' (length_bits.comp hx) (const 1)))
  exact (bitsAppend (bitsAppend hx (const [true])) htail).of_enc_eq fun _ => rfl

/-- Polynomial-time computation of `BitString.lsbValue` capped by a unary table length. -/
private theorem computableInPolyTime_boundedLsb {α : Type} {enc : α ↪ List Bool}
    {cap : α → ℕ} {w : α → List Bool}
    (hcap : ComputableInPolyTime cap enc encUnary)
    (hw : ComputableInPolyTime w enc encBits) :
    ComputableInPolyTime (fun a => BitString.boundedBinaryValue (cap a) (w a).reverse)
      enc encUnary := by
  open ComputableInPolyTime in
  exact bitsBoundedBinaryValueWithInput hcap (bitsReverseWithInput hw)

private theorem boundedBinaryValue_reverse_eq_lsbValue {cap : ℕ} {w : List Bool}
    (hlt : BitString.lsbValue w ≤ cap) :
    BitString.boundedBinaryValue cap w.reverse = BitString.lsbValue w := by
  rw [BitString.boundedBinaryValue_eq, ← BitString.lsbValue_eq_binaryValue_reverse,
    Nat.min_eq_right hlt]

/-- On inputs padded so `2 ^ (M * b + |pref|) ≤ |tbl|`, computing
`encodedProgramAt M (fun v => decide (v.length = M * b) && tbl.getD (lsbValue (pref ++ v)) false)`
runs in polynomial time whenever `2 ^ (M * b)` and `2 ^ (4 * b)` are polynomially bounded. -/
private theorem computableInPolyTime_encodedProgFromTable {α : Type} {enc : α ↪ List Bool}
    (M : ℕ) (hM : 1 ≤ M) {bFn : α → ℕ} {tbl pref w : α → List Bool}
    (hb : ComputableInPolyTime bFn enc encUnary)
    (htbl : ComputableInPolyTime tbl enc encBits)
    (hpref : ComputableInPolyTime pref enc encBits)
    (hw : ComputableInPolyTime w enc encBits)
    (h2b_bound : ComputableInPolyTime (fun a => 2 ^ (4 * bFn a)) enc encUnary)
    (h2mb_s_bound : ComputableInPolyTime (fun a => 2 ^ (M * bFn a + (pref a).length)) enc encUnary)
    (h2mb_bound : PolyBounded (fun a => (enc a).length) (fun a => 2 ^ (M * bFn a)))
    (hb_pos : ∀ a, 1 ≤ bFn a) :
    ComputableInPolyTime
      (fun a => encodedProgramAt M (fun v => decide (v.length = M * bFn a) &&
        (tbl a).getD (BitString.lsbValue (pref a ++ v)) false) (w a) (bFn a))
      enc encBool := by
  open ComputableInPolyTime in
  have hMb : ComputableInPolyTime (fun a => M * bFn a) enc encUnary := unary_mul' (const M) hb
  have h4b : ComputableInPolyTime (fun a => 4 * bFn a) enc encUnary := unary_mul' (const 4) hb
  have h2b_poly : PolyBounded (fun a => (enc a).length) (fun a => 2 ^ bFn a) :=
    h2mb_bound.mono fun a =>
      Nat.pow_le_pow_right two_pos (Nat.le_mul_of_pos_left _ hM)
  have hE : ComputableInPolyTime (fun a => BitString.enumList (bFn a)) enc (encList encBits) :=
    bitsEnumList_of_polyBounded hb h2b_poly
  have hEn : ComputableInPolyTime (fun a => BitString.enumList (M * bFn a)) enc
      (encList encBits) :=
    bitsEnumList_of_polyBounded hMb h2mb_bound
  have htest_raw : ComputableInPolyTime
      (fun p : α × List Bool => (tbl p.1).getD
        (BitString.boundedBinaryValue (2 ^ (M * bFn p.1 + (pref p.1).length))
          (pref p.1 ++ p.2).reverse) false)
      (encProd enc encBits) encBool :=
    bitsGetDWithInput (htbl.comp (fst enc encBits))
      (computableInPolyTime_boundedLsb (h2mb_s_bound.comp (fst enc encBits))
        (bitsAppend (hpref.comp (fst enc encBits)) (snd enc encBits))) false
  have hpts_raw : ComputableInPolyTime
      (fun a => (BitString.enumList (M * bFn a)).filter fun z => (tbl a).getD
        (BitString.boundedBinaryValue (2 ^ (M * bFn a + (pref a).length))
          (pref a ++ z).reverse) false)
      enc (encList encBits) :=
    filterWithInput hEn htest_raw
  have hpts : ComputableInPolyTime
      (fun a => (BitString.enumList (M * bFn a)).filter fun z =>
        (decide ((z.take (M * bFn a)).length = M * bFn a) &&
          (tbl a).getD (BitString.lsbValue (pref a ++ z.take (M * bFn a))) false))
      enc (encList encBits) := by
    refine hpts_raw.of_enc_eq fun a => congrArg (encList encBits) ?_
    refine List.filter_congr fun z hz => ?_
    have hzlen := BitString.length_of_mem_enumList hz
    have hlt : BitString.lsbValue (pref a ++ z) ≤ 2 ^ (M * bFn a + (pref a).length) :=
      (BitString.lsbValue_lt _).le.trans_eq (by rw [List.length_append, hzlen, add_comm])
    rw [List.take_of_length_le hzlen.le, boundedBinaryValue_reverse_eq_lsbValue hlt]
    simp only [hzlen, decide_true, Bool.true_and]
  have hpow : ComputableInPolyTime (fun a => 2 ^ (4 * bFn a + 1)) enc encUnary :=
    (unary_mul' (const 2) h2b_bound).of_enc_eq fun a => congrArg encUnary (by rw [pow_succ'])
  have hmod : ComputableInPolyTime (fun a => modulusBits (4 * bFn a)) enc encBits := by
    simpa only [modulusBits, Function.comp_def] using
      computableInPolyTime_bits_unary.comp
        (computableInPolyTime_leastIrreducibleCode.comp (hpow.prod h4b))
  have htab : ComputableInPolyTime (fun a => fieldTable (4 * bFn a)) enc encTable := by
    unfold fieldTable
    exact computableInPolyTime_powerMulTable.comp hmod
  have hxs : ComputableInPolyTime
      (fun a => (List.range M).map (BitString.listBlock (4 * bFn a) (w a)))
      enc (encList encBits) := by
    unfold BitString.listBlock
    exact mapWithInput (unary_range' (const M))
      (bitsTakeWithInput
        (bitsDropWithInput (hw.comp (fst enc encUnary))
          (unary_mul.comp ((snd enc encUnary).prod (h4b.comp (fst enc encUnary)))))
        (h4b.comp (fst enc encUnary)))
  have helse : ComputableInPolyTime
      (fun a => BitString.listDot (BitString.listBlock (4 * bFn a) (w a) M)
        (ldeVal (fieldTable (4 * bFn a)) (4 * bFn a) (bFn a) M (BitString.enumList (bFn a))
          ((BitString.enumList (M * bFn a)).filter fun z =>
            (decide ((z.take (M * bFn a)).length = M * bFn a) &&
              (tbl a).getD (BitString.lsbValue (pref a ++ z.take (M * bFn a))) false))
          ((List.range M).map (BitString.listBlock (4 * bFn a) (w a)))))
      enc encBool := by
    unfold BitString.listBlock
    exact bitsListDot
      (bitsTakeWithInput (bitsDropWithInput hw (unary_mul' (const M) h4b)) h4b)
      (computableInPolyTime_ldeVal' htab h4b hb (const M) hE hpts hxs)
  exact helse.of_enc_eq fun a => congrArg encBool <| by
    unfold encodedProgramAt encodedProgramFromPts
    simp only [show bFn a ≠ 0 by have := hb_pos a; omega, ↓reduceIte]
    rfl

/-! ### 2. Instance-Wise `FP` De Morgan Hardness ⇒ `TargetedHSGExists` -/

private theorem encodedSlice_ofFn (L : Language Bool) (M N : ℕ) (w : BitString N) :
    encodedSlice L M (List.ofFn w).length (fun i => (List.ofFn w)[i]) =
      encodedSlice L M N w := by
  have hlen : (List.ofFn w).length = N := List.length_ofFn
  have hgen : ∀ (k : ℕ) (hk : k = N) (u : BitString k),
      (∀ i : Fin k, u i = w ⟨i.val, hk ▸ i.isLt⟩) →
      encodedSlice L M k u = encodedSlice L M N w := by
    rintro k rfl u hu
    congr 1; funext i; exact hu i
  exact hgen _ hlen _ fun i => by simp

private theorem complexity_cast_eq {n m : ℕ} (h : n = m) (f : BooleanFunction m) :
    complexity Boolean.interpretation
        (single fun w : BitString n => f (fun j => w (Fin.cast h.symm j))) =
      complexity Boolean.interpretation (single f) := by
  subst h; rfl

private theorem two_mul_add_three_le_two_pow {u : ℕ} (hu : 5 ≤ u) :
    2 * (u - 1) + 3 ≤ 2 ^ u := by
  induction u with
  | zero => omega
  | succ k ih =>
    rcases le_or_gt 5 k with hk | hk
    · have := ih hk
      rw [pow_succ']
      omega
    · have : k = 4 := by omega
      subst this
      decide

private theorem nwHit_of_tableSliceHard {M u b_len ℓ_seed p_eval : ℕ}
    (tbl : List Bool) (pref : List Bool)
    (hM : 1 ≤ M) (hu5 : 5 ≤ u) (hb_pos : 1 ≤ b_len) (h50 : 50 * (4 * u) ≤ b_len + 1)
    (hsch : (2 ^ 27 * M ^ 3 + 4608 * M + 128) * b_len ^ 6 ≤ 2 ^ (b_len / 4))
    (hp_le : p_eval ≤ 2 ^ u)
    (h10 : 10 * (4 * (M + 1) * b_len) ^ 2 < ℓ_seed * (u - 1))
    (htbl_hard : 2 ^ (40 * b_len) ≤ complexity Boolean.interpretation
      (single (Language.slice {w : List Bool | w.length = M * b_len ∧
        tbl.getD (BitString.lsbValue (pref ++ w)) false = true} (M * b_len))))
    (V_slice : BooleanFunction p_eval)
    (hV_comp : complexity Boolean.interpretation (single V_slice) ≤ 2 ^ u)
    (hdens : 2 ^ p_eval ≤ 2 * #{r : BitString p_eval | V_slice r = true}) :
    ∃ r ∈ (BitString.enumList ℓ_seed).map (fun z =>
        NisanWigderson.listGenerator
          (fun w => encodedProgramAt M (fun v =>
            decide (v.length = M * b_len) && tbl.getD (BitString.lsbValue (pref ++ v)) false)
            w b_len)
          (4 * (M + 1) * b_len)
          ((NisanWigderson.greedyMasks ℓ_seed (4 * (M + 1) * b_len) (u - 1)).take p_eval) z),
      r.length = p_eval ∧ V_slice (BitString.ofList p_eval r) = true := by
  let L_x : Language Bool := {w | w.length = M * b_len ∧
    tbl.getD (BitString.lsbValue (pref ++ w)) false = true}
  let g_x : List Bool → Bool := fun v =>
    decide (v.length = M * b_len) && tbl.getD (BitString.lsbValue (pref ++ v)) false
  have hg_x : ∀ v, v ∈ L_x ↔ g_x v = true := fun v => by
    simp only [L_x, g_x, Bool.and_eq_true, decide_eq_true_eq]
    rfl
  set N_enc := 4 * (M + 1) * b_len
  have hb_eq : blockLength M N_enc = b_len := by
    unfold blockLength N_enc
    have h4M : 0 < 4 * (M + 1) := by positivity
    rw [Nat.mul_div_cancel_left _ h4M]
  have hhard_enc : IsAverageCaseHard (encodedSlice L_x M N_enc) (2 ^ (4 * u)) :=
    isAverageCaseHard_encodedSlice_of hM (hb_eq ▸ hb_pos) (hb_eq ▸ hsch) (hb_eq ▸ h50)
      (hb_eq ▸ htbl_hard)
  have hdn : u - 1 < N_enc := by
    have h8b : 8 * b_len ≤ N_enc := by dsimp only [N_enc]; nlinarith
    omega
  have hlen_masks : p_eval ≤
      (NisanWigderson.greedyMasks ℓ_seed N_enc (u - 1)).length := by
    have h2p : p_eval ≤ 2 ^ ((u - 1) + 1) := by
      rwa [Nat.sub_add_cancel (by omega)]
    exact h2p.trans (NisanWigderson.two_pow_succ_le_length_greedyMasks hdn h10)
  let Des := NisanWigderson.Design.greedy ℓ_seed N_enc (u - 1) p_eval hlen_masks
  have h2_3u : 2 ^ u + 1 + p_eval * (2 ^ (u - 1) * (2 * (u - 1) + 3) + 1) + 1 ≤
      2 ^ (4 * u) := by
    have h2a3 := two_mul_add_three_le_two_pow hu5
    have h2u1 : 2 ^ (u - 1) ≤ 2 ^ u := Nat.pow_le_pow_right two_pos (by omega)
    have hp1 : p_eval * (2 ^ (u - 1) * (2 * (u - 1) + 3) + 1) ≤
        2 ^ u * (2 ^ u * 2 ^ u + 1) :=
      Nat.mul_le_mul hp_le (Nat.add_le_add_right (Nat.mul_le_mul h2u1 h2a3) 1)
    have h32 : 32 ≤ 2 ^ u :=
      (show 32 = 2 ^ 5 by decide) ▸ Nat.pow_le_pow_right two_pos hu5
    have h4 : 2 ^ (4 * u) = 2 ^ u * (2 ^ u * (2 ^ u * 2 ^ u)) := by
      rw [show 4 * u = u + (u + (u + u)) by ring, pow_add, pow_add, pow_add]
    have hcub : 2 ^ u * 2 ^ u + 3 ≤ 2 ^ u * (2 ^ u * 2 ^ u) := by
      have : 1 ≤ 2 ^ u * 2 ^ u := Nat.mul_pos (Nat.two_pow_pos u) (Nat.two_pow_pos u)
      nlinarith
    have hstep : 2 ^ u + 1 + 2 ^ u * (2 ^ u * 2 ^ u + 1) + 1 ≤
        2 ^ u * (2 ^ u * 2 ^ u + 3) := by
      have : 2 ≤ 2 ^ u := by omega
      nlinarith
    have hfinal : 2 ^ u * (2 ^ u * 2 ^ u + 3) ≤ 2 ^ u * (2 ^ u * (2 ^ u * 2 ^ u)) :=
      Nat.mul_le_mul_left _ hcub
    omega
  have hm_lt : (p_eval : ℝ) < (1 / 6 : ℝ) * ((2 ^ (4 * u) : ℕ) : ℝ) := by
    have h32 : 32 ≤ 2 ^ u :=
      (show 32 = 2 ^ 5 by decide) ▸ Nat.pow_le_pow_right two_pos hu5
    have h4 : 2 ^ (4 * u) = 2 ^ u * (2 ^ u * (2 ^ u * 2 ^ u)) := by
      rw [show 4 * u = u + (u + (u + u)) by ring, pow_add, pow_add, pow_add]
    have h6lt : 6 < 2 ^ u * (2 ^ u * 2 ^ u) := by
      have hpos : 0 < 2 ^ u := Nat.two_pow_pos u
      nlinarith
    have h6 : 6 * p_eval < 2 ^ (4 * u) := by
      rw [h4]
      calc 6 * p_eval ≤ 6 * 2 ^ u := Nat.mul_le_mul_left 6 hp_le
        _ = 2 ^ u * 6 := Nat.mul_comm _ _
        _ < 2 ^ u * (2 ^ u * (2 ^ u * 2 ^ u)) := Nat.mul_lt_mul_of_pos_left h6lt (by positivity)
    have h6r : (6 * p_eval : ℝ) < ((2 ^ (4 * u) : ℕ) : ℝ) := by exact_mod_cast h6
    linarith
  have hgap := NisanWigderson.abs_card_div_sub_card_div_lt Des
    hhard_enc h2_3u hm_lt V_slice hV_comp
  have hreal_dense : (1 / 2 : ℝ) ≤
      (#{r : BitString p_eval | V_slice r = true} : ℝ) / (2 : ℝ) ^ p_eval := by
    rw [le_div_iff₀ (by positivity)]
    have hd : ((2 ^ p_eval : ℕ) : ℝ) ≤ 2 * (#{r : BitString p_eval | V_slice r = true} : ℝ) := by
      exact_mod_cast hdens
    push_cast at hd
    linarith
  have hgen_pos : (0 : ℝ) <
      (#{z : BitString ℓ_seed |
        V_slice (NisanWigderson.generator Des (encodedSlice L_x M N_enc) z) = true} : ℝ) /
        (2 : ℝ) ^ ℓ_seed := by
    rcases abs_sub_lt_iff.1 hgap with ⟨_, hlt⟩
    linarith
  have hcard_pos : 0 < #{z : BitString ℓ_seed |
      V_slice (NisanWigderson.generator Des (encodedSlice L_x M N_enc) z) = true} := by
    by_contra h0
    have hzero : #{z : BitString ℓ_seed |
        V_slice (NisanWigderson.generator Des (encodedSlice L_x M N_enc) z) = true} = 0 := by
      omega
    rw [hzero, Nat.cast_zero, zero_div] at hgen_pos
    exact lt_irrefl _ hgen_pos
  obtain ⟨z, hz⟩ := Finset.card_pos.1 hcard_pos
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
  refine ⟨NisanWigderson.listGenerator (fun w => encodedProgramAt M g_x w b_len)
    N_enc ((NisanWigderson.greedyMasks ℓ_seed N_enc (u - 1)).take p_eval) (List.ofFn z),
    List.mem_map.2 ⟨List.ofFn z, BitString.mem_enumList.2 List.length_ofFn, rfl⟩, ?_, ?_⟩
  · simp [NisanWigderson.listGenerator, hlen_masks]
  · have hprog : (fun w : BitString N_enc => encodedProgramAt M g_x (List.ofFn w) b_len) =
        encodedSlice L_x M N_enc := by
      funext w
      have h1 := encodedProgram_eq hg_x M (List.ofFn w)
      have h2 : encodedProgram M g_x (List.ofFn w) N_enc =
          encodedProgramAt M g_x (List.ofFn w) b_len := by
        rw [encodedProgram, hb_eq]
      have h3 : encodedProgram M g_x (List.ofFn w) N_enc =
          encodedProgram M g_x (List.ofFn w) (List.ofFn w).length := by
        rw [List.length_ofFn]
      rw [← h2, h3, h1, encodedSlice_ofFn]
    have hlist : NisanWigderson.listGenerator (fun w => encodedProgramAt M g_x w b_len)
        N_enc ((NisanWigderson.greedyMasks ℓ_seed N_enc (u - 1)).take p_eval) (List.ofFn z) =
        List.ofFn (NisanWigderson.generator Des (encodedSlice L_x M N_enc) z) := by
      rw [NisanWigderson.listGenerator_take_greedyMasks hlen_masks]
      simp only [Des]
      rw [hprog]
    rw [hlist, BitString.ofList_ofFn]
    exact hz

/-- Complexity decomposition over prefix restrictions: for any `f : BitString (s + n) → Bool`,
there exists a prefix `z₀ : BitString s` such that restricting to `z₀` drops circuit size by at
most a factor of `2 ^ s` (plus `4`). -/
private theorem exists_prefix_complexity_ge :
    ∀ {s n : ℕ} (f : BitString (s + n) → Bool),
      ∃ z₀ : BitString s,
        complexity Boolean.interpretation (single f) + 4 ≤
          2 ^ s * (complexity Boolean.interpretation (single fun w : BitString n =>
            f (Fin.append z₀ w)) + 4)
  | 0, n, f => by
    refine ⟨Fin.elim0, ?_⟩
    have hcast : (fun w : BitString n => f (Fin.append Fin.elim0 w)) =
        fun w => f (fun i => w (Fin.cast (zero_add n) i)) := by
      funext w; congr 1; ext i; simp [Fin.append, Fin.addCases]
    have hcomp := complexity_cast_eq (zero_add n).symm f
    rw [hcast, hcomp, pow_zero, one_mul]
  | s + 1, n, f => by
    let f_t : BitString (s + n) → Bool := fun u =>
      f (fun i => (Fin.cons true u : BitString (s + n + 1))
        (Fin.cast (by omega : s + 1 + n = s + n + 1) i))
    let f_f : BitString (s + n) → Bool := fun u =>
      f (fun i => (Fin.cons false u : BitString (s + n + 1))
        (Fin.cast (by omega : s + 1 + n = s + n + 1) i))
    have hsplit : f = fun x : BitString (s + 1 + n) =>
        if x ⟨0, by omega⟩ then f_t (fun j : Fin (s + n) => x ⟨j.val + 1, by omega⟩)
        else f_f (fun j : Fin (s + n) => x ⟨j.val + 1, by omega⟩) := by
      funext x
      cases h0 : x ⟨0, by omega⟩ with
      | true =>
        simp only [ite_true, f_t]
        congr 1; ext ⟨_ | k, hk⟩
        · simpa [Fin.cons_zero] using h0.symm
        · rfl
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, f_f]
        congr 1; ext ⟨_ | k, hk⟩
        · simpa [Fin.cons_zero] using h0.symm
        · rfl
    have hite := complexity_ite_le
      (fun x : BitString (s + 1 + n) => x ⟨0, by omega⟩)
      (fun x => f_t (fun j : Fin (s + n) => x ⟨j.val + 1, by omega⟩))
      (fun x => f_f (fun j : Fin (s + n) => x ⟨j.val + 1, by omega⟩))
    rw [← hsplit] at hite
    have hsel : complexity Boolean.interpretation
        (single fun x : BitString (s + 1 + n) => x ⟨0, by omega⟩) = 0 := by
      have h0 : complexity Boolean.interpretation
          (single fun x : BitString (s + 1 + n) => x ⟨0, by omega⟩) ≤ 0 := by
        simpa only [Circuit.size_wiring] using complexity_le_of_computes
          (I := Boolean.interpretation)
          (Circuit.wiring Boolean.signature fun _ : Fin 1 => (⟨0, by omega⟩ : Fin (s + 1 + n)))
          fun x => funext fun o => by simp [Circuit.eval_wiring, single]
      omega
    have hproj_le (g : BitString (s + n) → Bool) : complexity Boolean.interpretation
        (single fun x : BitString (s + 1 + n) =>
          g (fun j : Fin (s + n) => x ⟨j.val + 1, by omega⟩)) ≤
        complexity Boolean.interpretation (single g) := by
      have h := complexity_comp_le (I := Boolean.interpretation)
        (fun (x : BitString (s + 1 + n)) (j : Fin (s + n)) => x ⟨j.val + 1, by omega⟩)
        (single g)
      have hin : complexity Boolean.interpretation
          (fun (x : BitString (s + 1 + n)) (j : Fin (s + n)) => x ⟨j.val + 1, by omega⟩) ≤
          0 := by
        simpa only [Circuit.size_wiring] using complexity_le_of_computes
          (I := Boolean.interpretation)
          (Circuit.wiring Boolean.signature fun j : Fin (s + n) =>
            (⟨j.val + 1, by omega⟩ : Fin (s + 1 + n)))
          fun x => funext fun j => by simp [Circuit.eval_wiring]
      have heq_comp : (single g ∘
          fun (x : BitString (s + 1 + n)) (j : Fin (s + n)) => x ⟨j.val + 1, by omega⟩) =
          single fun x : BitString (s + 1 + n) =>
            g (fun j : Fin (s + n) => x ⟨j.val + 1, by omega⟩) := rfl
      rw [heq_comp] at h
      omega
    have ht_le := hproj_le f_t
    have hf_le := hproj_le f_f
    rw [hsel, zero_add] at hite
    have hcons_app (b : Bool) (z₀ : BitString s) (w : BitString n) :
        (fun i : Fin (s + 1 + n) =>
          (Fin.cons b (Fin.append z₀ w) : BitString (s + n + 1))
            (Fin.cast (by omega : s + 1 + n = s + n + 1) i)) =
          Fin.append (Fin.cons b z₀) w := by
      ext ⟨_ | k, hk⟩
      · have h0l : (Fin.cons b (Fin.append z₀ w) : BitString (s + n + 1))
            (Fin.cast (by omega : s + 1 + n = s + n + 1) ⟨0, hk⟩) = b :=
          Fin.cons_zero (α := fun _ => Bool) b (Fin.append z₀ w)
        have h0r : Fin.append (Fin.cons b z₀) w ⟨0, hk⟩ = b := by
          have hr1 : Fin.append (Fin.cons b z₀) w ⟨0, hk⟩ =
              (Fin.cons b z₀ : BitString (s + 1)) ⟨0, Nat.zero_lt_succ s⟩ := by
            simp only [Fin.append, Fin.addCases, Nat.zero_lt_succ, ↓reduceDIte]
            rfl
          exact hr1.trans (Fin.cons_zero (α := fun _ => Bool) b z₀)
        rw [h0l, h0r]
      · by_cases hks : k < s
        · have hk1 : k + 1 < s + 1 := by omega
          have lhs_eq : (Fin.cons b (Fin.append z₀ w) : BitString (s + n + 1))
              (Fin.cast (by omega : s + 1 + n = s + n + 1) ⟨k + 1, hk⟩) =
              Fin.append z₀ w ⟨k, by omega⟩ :=
            Fin.cons_succ (α := fun _ => Bool) b (Fin.append z₀ w) ⟨k, by omega⟩
          have rhs_eq : Fin.append (Fin.cons b z₀) w ⟨k + 1, hk⟩ =
              (Fin.cons b z₀ : BitString (s + 1)) ⟨k + 1, hk1⟩ := by
            simp [Fin.append, Fin.addCases, hk1]
          have rhs2 : (Fin.cons b z₀ : BitString (s + 1)) ⟨k + 1, hk1⟩ = z₀ ⟨k, hks⟩ :=
            Fin.cons_succ (α := fun _ => Bool) b z₀ ⟨k, hks⟩
          rw [lhs_eq, rhs_eq, rhs2]
          simp [Fin.append, Fin.addCases, hks]
        · have hk1 : ¬ k + 1 < s + 1 := by omega
          have lhs_eq : (Fin.cons b (Fin.append z₀ w) : BitString (s + n + 1))
              (Fin.cast (by omega : s + 1 + n = s + n + 1) ⟨k + 1, hk⟩) =
              Fin.append z₀ w ⟨k, by omega⟩ :=
            Fin.cons_succ (α := fun _ => Bool) b (Fin.append z₀ w) ⟨k, by omega⟩
          rw [lhs_eq]
          simp [Fin.append, Fin.addCases, hks, hk1]
    have hstep (b : Bool) (fb : BitString (s + n) → Bool)
        (hfb_eq : ∀ u, fb u = f (fun i =>
          (Fin.cons b u : BitString (s + n + 1)) (Fin.cast (by omega) i)))
        (hfb : complexity Boolean.interpretation (single f) + 4 ≤
          2 * (complexity Boolean.interpretation (single fb) + 4)) :
        ∃ z : BitString (s + 1), complexity Boolean.interpretation (single f) + 4 ≤
          2 ^ (s + 1) * (complexity Boolean.interpretation
            (single fun w : BitString n => f (Fin.append z w)) + 4) := by
      obtain ⟨z₀, hz₀⟩ := exists_prefix_complexity_ge fb
      refine ⟨Fin.cons b z₀, ?_⟩
      have heq : (fun w : BitString n => f (Fin.append (Fin.cons b z₀) w)) =
          fun w => fb (Fin.append z₀ w) := by
        funext w; rw [hfb_eq, hcons_app]
      calc complexity Boolean.interpretation (single f) + 4
          ≤ 2 * (complexity Boolean.interpretation (single fb) + 4) := hfb
        _ ≤ 2 * (2 ^ s * (complexity Boolean.interpretation (single fun w : BitString n =>
              fb (Fin.append z₀ w)) + 4)) := Nat.mul_le_mul_left 2 hz₀
        _ = 2 ^ (s + 1) * (complexity Boolean.interpretation
              (single fun w : BitString n => f (Fin.append (Fin.cons b z₀) w)) + 4) := by
            rw [heq, pow_succ', mul_assoc]
    by_cases hcmp : complexity Boolean.interpretation (single f_t) ≤
        complexity Boolean.interpretation (single f_f)
    · exact hstep false f_f (fun _ => rfl) (by omega)
    · exact hstep true f_t (fun _ => rfl) (by omega)

/-- Shared `FP`-based Nisan–Wigderson hitting-set generator family parameterized by `pairs`. -/
private def fpNWHsg (F : List Bool → List Bool) (M_blk D_max C_off K q_seed : ℕ)
    (p : Polynomial ℕ) (pairs : List (ℕ × List Bool)) (x : List Bool) : List (List Bool) :=
  let u := D_max * (Nat.log 2 x.length + 1) + C_off
  let b := K * (Nat.log 2 x.length + 1) + x.length % K
  let seed := (20 * q_seed ^ 2 + 1) * u
  pairs.flatMap fun pr =>
    let tbl := F (padSentinel x (2 ^ (M_blk * b + pr.1)))
    let g := fun v => decide (v.length = M_blk * b) &&
      tbl.getD (BitString.lsbValue (pr.2 ++ v)) false
    let masks := (NisanWigderson.greedyMasks
      seed (4 * (M_blk + 1) * b) (u - 1)).take (p.eval x.length)
    (BitString.enumList seed).map fun z =>
      NisanWigderson.listGenerator (fun w => encodedProgramAt M_blk g w b)
        (4 * (M_blk + 1) * b) masks z

/-- Core shared polytime NW generator on `F ∈ FP` over a finite list of `(s, z₀)` prefix
pairs (`offPairs`), evaluating `F (padSentinel x (2 ^ (M * b x + s)))` once per pair and
enumerating `2 ^ ℓ_seed(x)` seeds. Used by the all-lengths and `i.o.` HSG theorems. -/
private theorem computableInPolyTime_fpNW_hsg {F : List Bool → List Bool}
    (hF : ComputableInPolyTime F encBits encBits)
    (M D_max C_off K q_seed : ℕ) (hM : 1 ≤ M) (_hC5 : 5 ≤ C_off) (hK1 : 1 ≤ K)
    (p : Polynomial ℕ) (pairs : List (ℕ × List Bool))
    (hpairs_s : ∀ pr ∈ pairs, pr.1 < M ∧ pr.2.length = pr.1) :
    ComputableInPolyTime (fpNWHsg F M D_max C_off K q_seed p pairs) encBits (encList encBits) := by
  let uFn : List Bool → ℕ := fun x => D_max * (Nat.log 2 x.length + 1) + C_off
  let bFn : List Bool → ℕ := fun x => K * (Nat.log 2 x.length + 1) + x.length % K
  let seedFn : List Bool → ℕ := fun x => (20 * q_seed ^ 2 + 1) * uFn x
  open ComputableInPolyTime in
  have hlen : ComputableInPolyTime (fun x : List Bool => x.length) encBits encUnary :=
    length_bits
  have hlog : ComputableInPolyTime (fun x : List Bool => Nat.log 2 x.length) encBits encUnary :=
    binary_log_two.comp (unary_to_binary.comp hlen)
  have hu : ComputableInPolyTime uFn encBits encUnary :=
    unary_add' (unary_mul' (const D_max) (unary_add' hlog (const 1))) (const C_off)
  have hb : ComputableInPolyTime bFn encBits encUnary :=
    unary_add' (unary_mul' (const K) (unary_add' hlog (const 1)))
      (unary_mod' hlen (const K))
  have hseed : ComputableInPolyTime seedFn encBits encUnary :=
    unary_mul' (const (20 * q_seed ^ 2 + 1)) hu
  have hp : ComputableInPolyTime (fun x : List Bool => p.eval x.length) encBits encUnary :=
    (unary_eval p).comp hlen
  have hpow_log_bd (C A : ℕ) :
      ComputableInPolyTime (fun x : List Bool => C * (x.length + 1) ^ A) encBits encUnary :=
    unary_mul' (const C) ((unary_pow A).comp (unary_add' hlen (const 1)))
  have h2pow_mul_le (C₀ A₀ : ℕ) (e : List Bool → ℕ)
      (he : ∀ x : List Bool, e x ≤ C₀ * Nat.log 2 x.length + A₀) :
      ∀ x : List Bool, 2 ^ e x ≤ 2 ^ A₀ * (x.length + 1) ^ C₀ := fun x => by
    have h2l : 2 ^ Nat.log 2 x.length ≤ x.length + 1 := by
      rcases eq_or_ne x.length 0 with h0 | hne
      · simp [h0]
      · exact (Nat.pow_log_le_self 2 hne).trans (Nat.le_succ _)
    calc 2 ^ e x ≤ 2 ^ (C₀ * Nat.log 2 x.length + A₀) :=
          Nat.pow_le_pow_right two_pos (he x)
      _ = 2 ^ A₀ * (2 ^ Nat.log 2 x.length) ^ C₀ := by
          rw [pow_add, mul_comm C₀, pow_mul, mul_comm (2 ^ A₀)]
      _ ≤ 2 ^ A₀ * (x.length + 1) ^ C₀ :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2l C₀)
  have h_one (pr : ℕ × List Bool) (hpr : pr ∈ pairs) :
      ComputableInPolyTime (fun x : List Bool =>
        let tbl := F (padSentinel x (2 ^ (M * bFn x + pr.1)))
        let g := fun v => decide (v.length = M * bFn x) &&
          tbl.getD (BitString.lsbValue (pr.2 ++ v)) false
        let masks := (NisanWigderson.greedyMasks
          (seedFn x) (4 * (M + 1) * bFn x) (uFn x - 1)).take (p.eval x.length)
        (BitString.enumList (seedFn x)).map fun z =>
          NisanWigderson.listGenerator (fun w => encodedProgramAt M g w (bFn x))
            (4 * (M + 1) * bFn x) masks z)
        encBits (encList encBits) := by
    have hmod_lt : ∀ x : List Bool, x.length % K < K := fun x => Nat.mod_lt _ hK1
    have hb_le : ∀ x : List Bool, bFn x ≤ K * Nat.log 2 x.length + 2 * K := fun x => by
      dsimp only [bFn]
      rw [Nat.mul_add, Nat.mul_one]
      have := hmod_lt x
      omega
    have h2mb_s : ComputableInPolyTime (fun x => 2 ^ (M * bFn x + pr.1)) encBits encUnary :=
      binary_to_unary_bounded
        (binary_two_pow.comp (unary_add' (unary_mul' (const M) hb) (const pr.1)))
        (hpow_log_bd (2 ^ (2 * M * K + pr.1)) (M * K))
        (h2pow_mul_le (M * K) (2 * M * K + pr.1) (fun x => M * bFn x + pr.1) fun x => by
          have := hb_le x; nlinarith)
    have htbl : ComputableInPolyTime (fun x => F (padSentinel x (2 ^ (M * bFn x + pr.1))))
        encBits encBits :=
      hF.comp (computableInPolyTime_padSentinel (id' (encIn := encBits)) h2mb_s)
    have h2seed_poly : PolyBounded (fun x : List Bool => x.length) (fun x => 2 ^ seedFn x) :=
      (PolyBounded.of_polynomiallyBounded _
        (by fun_prop : PolynomiallyBounded fun n =>
          2 ^ ((20 * q_seed ^ 2 + 1) * (D_max + C_off)) *
            (n + 1) ^ ((20 * q_seed ^ 2 + 1) * D_max))).mono fun x =>
        h2pow_mul_le ((20 * q_seed ^ 2 + 1) * D_max)
          ((20 * q_seed ^ 2 + 1) * (D_max + C_off)) seedFn
          (fun x => by dsimp only [seedFn, uFn]; nlinarith) x
    have hmasks : ComputableInPolyTime (fun x =>
        (NisanWigderson.greedyMasks (seedFn x) (4 * (M + 1) * bFn x) (uFn x - 1)).take
          (p.eval x.length))
        encBits (encList encBits) :=
      listTakeWithInput (NisanWigderson.computableInPolyTime_greedyMasks hseed
        (unary_mul' (const (4 * (M + 1))) hb) (unary_sub' hu (const 1)) h2seed_poly) hp
    have hseeds : ComputableInPolyTime (fun x => BitString.enumList (seedFn x))
        encBits (encList encBits) :=
      bitsEnumList_of_polyBounded hseed h2seed_poly
    let encP := encProd (encProd (encProd encBits (encList encBits)) encBits) encBits
    have hlen_le_P (p : ((List Bool × List (List Bool)) × List Bool) × List Bool) :
        p.1.1.1.length ≤ (encP p).length := by
      simp only [encP, encProd_apply, encBits_apply, length_delimit, List.length_append]
      omega
    have hxP : ComputableInPolyTime
        (fun p : ((List Bool × List (List Bool)) × List Bool) × List Bool => p.1.1.1)
        encP encBits :=
      ((fst _ _).fst').fst'
    have htblP : ComputableInPolyTime
        (fun p : ((List Bool × List (List Bool)) × List Bool) × List Bool =>
          F (padSentinel p.1.1.1 (2 ^ (M * bFn p.1.1.1 + pr.1))))
        encP encBits :=
      htbl.comp hxP
    have hmaskP : ComputableInPolyTime
        (fun p : ((List Bool × List (List Bool)) × List Bool) × List Bool => p.2)
        encP encBits :=
      snd _ _
    have hseedP : ComputableInPolyTime
        (fun p : ((List Bool × List (List Bool)) × List Bool) × List Bool => p.1.2)
        encP encBits :=
      (fst _ _).snd'
    have h4b_P : ComputableInPolyTime (fun p => 4 * bFn p.1.1.1) encP encUnary :=
      unary_mul' (const 4) (hb.comp hxP)
    have hb_P : ComputableInPolyTime (fun p => bFn p.1.1.1) encP encUnary := hb.comp hxP
    have h2_4b_P : ComputableInPolyTime (fun p => 2 ^ (4 * bFn p.1.1.1)) encP encUnary :=
      binary_to_unary_bounded (binary_two_pow.comp h4b_P)
        ((hpow_log_bd (2 ^ (8 * K)) (4 * K)).comp hxP)
        (fun p => h2pow_mul_le (4 * K) (8 * K) (fun x => 4 * bFn x)
          (fun x => by have := hb_le x; nlinarith) p.1.1.1)
    have h2mb_poly_P : PolyBounded (fun p => (encP p).length)
        (fun p => 2 ^ (M * bFn p.1.1.1)) := by
      refine (PolyBounded.of_polynomiallyBounded _
        (by fun_prop : PolynomiallyBounded fun n =>
          2 ^ (2 * M * K) * (n + 1) ^ (M * K))).mono fun p => ?_
      refine (h2pow_mul_le (M * K) (2 * M * K) (fun x => M * bFn x)
        (fun x => by have := hb_le x; nlinarith) p.1.1.1).trans ?_
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right (hlen_le_P p) 1) _)
    have hw_P : ComputableInPolyTime
        (fun p => (NisanWigderson.restrictMask p.2 p.1.2).take (4 * (M + 1) * bFn p.1.1.1))
        encP encBits :=
      bitsTakeWithInput
        (computableInPolyTime_restrictMask.comp (hmaskP.prod hseedP))
        (unary_mul' (const (4 * (M + 1))) hb_P)
    have h2mb_s_P' : ComputableInPolyTime
        (fun p : ((List Bool × List (List Bool)) × List Bool) × List Bool =>
          2 ^ (M * bFn p.1.1.1 + pr.2.length)) encP encUnary :=
      (h2mb_s.comp hxP).of_enc_eq fun p => congrArg encUnary <| by
        simp only [Function.comp_def, (hpairs_s pr hpr).2]
    have hstep := computableInPolyTime_encodedProgFromTable M hM hb_P htblP (const pr.2) hw_P
      h2_4b_P h2mb_s_P' h2mb_poly_P
      (fun p => by
        dsimp only [bFn]
        have : 1 ≤ K * (Nat.log 2 p.1.1.1.length + 1) := Nat.mul_pos hK1 (Nat.succ_pos _)
        omega)
    have hpar : ComputableInPolyTime
        (fun x : List Bool =>
          (x, (NisanWigderson.greedyMasks (seedFn x) (4 * (M + 1) * bFn x) (uFn x - 1)).take
            (p.eval x.length)))
        encBits (encProd encBits (encList encBits)) :=
      (id' (encIn := encBits)).prod hmasks
    have hgen_z : ComputableInPolyTime
        (fun q : (List Bool × List (List Bool)) × List Bool =>
          NisanWigderson.listGenerator
            (fun w => encodedProgramAt M (fun v => decide (v.length = M * bFn q.1.1) &&
              (F (padSentinel q.1.1 (2 ^ (M * bFn q.1.1 + pr.1)))).getD
                (BitString.lsbValue (pr.2 ++ v)) false) w (bFn q.1.1))
            (4 * (M + 1) * bFn q.1.1) q.1.2 q.2)
        (encProd (encProd encBits (encList encBits)) encBits) encBits := by
      have hlist_q : ComputableInPolyTime
          (fun q : (List Bool × List (List Bool)) × List Bool => q.1.2)
          (encProd (encProd encBits (encList encBits)) encBits) (encList encBits) :=
        (snd encBits (encList encBits)).comp (fst (encProd encBits (encList encBits)) encBits)
      have hm := mapToBitsWithInput
        (f := fun (q : (List Bool × List (List Bool)) × List Bool) (w : List Bool) =>
          encodedProgramAt M (fun v => decide (v.length = M * bFn q.1.1) &&
            (F (padSentinel q.1.1 (2 ^ (M * bFn q.1.1 + pr.1)))).getD
              (BitString.lsbValue (pr.2 ++ v)) false)
            ((NisanWigderson.restrictMask w q.2).take (4 * (M + 1) * bFn q.1.1)) (bFn q.1.1))
        hlist_q hstep
      exact hm.of_enc_eq fun q => rfl
    have hmap := mapWithInput
      (f := fun (p : List Bool × List (List Bool)) (z : List Bool) =>
        NisanWigderson.listGenerator
          (fun w => encodedProgramAt M (fun v => decide (v.length = M * bFn p.1) &&
            (F (padSentinel p.1 (2 ^ (M * bFn p.1 + pr.1)))).getD
              (BitString.lsbValue (pr.2 ++ v)) false) w (bFn p.1))
          (4 * (M + 1) * bFn p.1) p.2 z)
      (hseeds.comp (fst encBits (encList encBits))) hgen_z
    exact (hmap.comp hpar).of_enc_eq fun _ => rfl
  clear hpairs_s
  induction pairs with
  | nil => exact (const []).of_enc_eq fun _ => rfl
  | cons hd tl ih =>
    have hhd := h_one hd (List.mem_cons_self ..)
    have htl := ih (fun pr hpr => h_one pr (List.mem_cons_of_mem _ hpr))
    exact ((listAppend encBits).comp (hhd.prod htl)).of_enc_eq fun _ => rfl

/-- Shared schedule setup from `F ∈ FP`, `(γ, y₀)`, and `(p, V)`: constructs uniform polynomial
parameters `(M_blk, D_max, C_off, K, q_seed)` guaranteeing the `Schedule` side-condition,
`y₀ ≤ 2 ^ (M_blk * b)`, `x.length + 1 ≤ 2 ^ (M_blk * b)`, and `Tc n + 2 ≤ 2 ^ u(n)`. -/
private theorem exists_fpNW_schedule {γ : ℝ} (hγ : 0 < γ) (y₀ : ℕ)
    (p : Polynomial ℕ) {V : List Bool × List Bool → Bool}
    (hV : ComputableInPolyTime V (encProd encBits encBits) encBool) :
    ∃ (M_blk D_max C_off K q_seed : ℕ) (L' : Language Bool),
      1 ≤ M_blk ∧ (40 : ℝ) ≤ γ * (M_blk : ℝ) ∧
      1 ≤ D_max ∧ 5 ≤ C_off ∧ y₀ ≤ C_off ∧ 200 * (D_max + C_off) ≤ K ∧
      8 * (M_blk + 1) * K ≤ q_seed ∧
      (∀ x r, V (x, r) = true ↔ encProd encBits encBits (x, r) ∈ L') ∧
      (∀ n, complexity Boolean.interpretation (single (L'.slice (2 * n + 1 + p.eval n))) + 2 ≤
        2 ^ (D_max * (Nat.log 2 n + 1) + C_off)) ∧
      (∀ n, p.eval n ≤ 2 ^ (D_max * (Nat.log 2 n + 1) + C_off)) ∧
      (∀ b_len, K ≤ b_len →
        (2 ^ 27 * M_blk ^ 3 + 4608 * M_blk + 128) * b_len ^ 6 ≤ 2 ^ (b_len / 4)) := by
  set M_blk := blockFactor γ
  have hM1 : 1 ≤ M_blk := by dsimp only [M_blk, blockFactor]; omega
  have hγM : (40 : ℝ) ≤ γ * (M_blk : ℝ) := by
    have hceil := Nat.le_ceil (40 / γ)
    rw [div_le_iff₀ hγ] at hceil
    have : ((⌈40 / γ⌉₊ : ℕ) : ℝ) ≤ (M_blk : ℝ) := by
      dsimp only [M_blk, blockFactor]; push_cast; linarith
    nlinarith
  obtain ⟨L', hL', hVL'⟩ := PPoly.exists_of_polyTime hV
  set Tc : ℕ → ℕ :=
    fun N => complexity Boolean.interpretation (single (L'.slice (2 * N + 1 + p.eval N)))
  have hTc : PolynomiallyBounded Tc :=
    (mem_PPoly.1 hL').comp (g := fun N => 2 * N + 1 + p.eval N) (by fun_prop)
  have hB : PolynomiallyBounded (fun N => Tc N + 2 + p.eval N) := by fun_prop
  obtain ⟨C_B, d_B, hCB⟩ := polynomiallyBounded_iff_le.1 hB
  have hP_sch : PolynomiallyBounded fun k =>
      (2 ^ 27 * M_blk ^ 3 + 4608 * M_blk + 128) * (4 * (k + 1)) ^ 6 := by fun_prop
  obtain ⟨k_sch, hk_sch⟩ := eventually_atTop.1 (PolynomiallyBounded.eventually_lt_two_pow hP_sch)
  set D_max := d_B + 1
  set C_off := max 5 (max y₀ (max k_sch (Nat.log 2 (C_B + 1) + 2)))
  set K := 200 * (D_max + C_off)
  set q_seed := 8 * (M_blk + 1) * K
  have hbound (n : ℕ) : C_B * (n + 1) ^ d_B ≤ 2 ^ (D_max * (Nat.log 2 n + 1) + C_off) := by
    have hlog_n : n + 1 ≤ 2 ^ (Nat.log 2 n + 1) :=
      Nat.succ_le_of_lt (Nat.lt_pow_succ_log_self one_lt_two n)
    have hd : (n + 1) ^ d_B ≤ 2 ^ (D_max * (Nat.log 2 n + 1)) := by
      refine (Nat.pow_le_pow_left hlog_n d_B).trans ?_
      rw [← pow_mul]
      exact Nat.pow_le_pow_right two_pos (by dsimp only [D_max]; nlinarith)
    have hC : C_B ≤ 2 ^ C_off := by
      have hlg : C_B + 1 ≤ 2 ^ (Nat.log 2 (C_B + 1) + 1) :=
        (Nat.lt_pow_succ_log_self one_lt_two (C_B + 1)).le
      have hc : Nat.log 2 (C_B + 1) + 1 ≤ C_off :=
        (by omega : Nat.log 2 (C_B + 1) + 1 ≤ Nat.log 2 (C_B + 1) + 2).trans
          ((le_max_right k_sch _).trans ((le_max_right y₀ _).trans (le_max_right 5 _)))
      exact (Nat.le_succ C_B).trans (hlg.trans (Nat.pow_le_pow_right two_pos hc))
    have hmul := Nat.mul_le_mul hC hd
    rwa [← pow_add, add_comm C_off] at hmul
  refine ⟨M_blk, D_max, C_off, K, q_seed, L', hM1, hγM, by omega, by omega,
    (le_max_left _ _).trans (le_max_right 5 _), le_rfl, le_rfl, fun x r => hVL' (x, r), ?_, ?_, ?_⟩
  · intro n
    have h1 : complexity Boolean.interpretation
        (single (L'.slice (2 * n + 1 + p.eval n))) + 2 + p.eval n ≤ C_B * (n + 1) ^ d_B :=
      hCB n
    have := hbound n
    omega
  · intro n
    have h1 := hCB n
    have := hbound n
    omega
  · intro b_len hb_len
    have hkb : k_sch ≤ b_len / 4 := by
      have hc : k_sch ≤ C_off :=
        (le_max_left _ _).trans ((le_max_right y₀ _).trans (le_max_right 5 _))
      have : 4 * C_off ≤ K := by dsimp only [K]; omega
      omega
    have hlt := hk_sch (b_len / 4) hkb
    have h4 : b_len ≤ 4 * (b_len / 4 + 1) := by omega
    calc (2 ^ 27 * M_blk ^ 3 + 4608 * M_blk + 128) * b_len ^ 6
        ≤ (2 ^ 27 * M_blk ^ 3 + 4608 * M_blk + 128) * (4 * (b_len / 4 + 1)) ^ 6 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h4 6)
      _ ≤ 2 ^ (b_len / 4) := hlt.le

/-- Shared parameter inequalities for the `FP`-based NW hitting-set generator schedule. -/
private theorem fpNW_param_bounds {M_blk D_max C_off K q_seed : ℕ}
    (hD1 : 1 ≤ D_max) (hC5 : 5 ≤ C_off) (hK1 : 1 ≤ K)
    (hDC : 200 * (D_max + C_off) ≤ K) (hq_seed : 8 * (M_blk + 1) * K ≤ q_seed) (n : ℕ) :
    let u := D_max * (Nat.log 2 n + 1) + C_off
    let b := K * (Nat.log 2 n + 1) + n % K
    let seed := (20 * q_seed ^ 2 + 1) * u
    200 * u ≤ b ∧ b ≤ 2 * K * u ∧
      10 * (4 * (M_blk + 1) * b) ^ 2 < seed * (u - 1) ∧ u - 1 < 4 * (M_blk + 1) * b := by
  intro u b seed
  have h200 : 200 * u ≤ b := by
    dsimp only [u, b]
    have hL1 : C_off ≤ C_off * (Nat.log 2 n + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    have hKL : 200 * (D_max + C_off) * (Nat.log 2 n + 1) ≤ K * (Nat.log 2 n + 1) :=
      Nat.mul_le_mul_right _ hDC
    have hdist : 200 * (D_max * (Nat.log 2 n + 1) + C_off) ≤
        200 * (D_max + C_off) * (Nat.log 2 n + 1) := by
      nlinarith
    omega
  have hbu : b ≤ 2 * K * u := by
    have hmod : n % K < K := Nat.mod_lt _ hK1
    have hKu : K ≤ K * (Nat.log 2 n + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    have hlog_u : Nat.log 2 n + 1 ≤ u := by
      dsimp only [u]
      have : Nat.log 2 n + 1 ≤ D_max * (Nat.log 2 n + 1) := Nat.le_mul_of_pos_left _ hD1
      omega
    dsimp only [b]
    calc K * (Nat.log 2 n + 1) + n % K
        ≤ K * (Nat.log 2 n + 1) + K := by omega
      _ ≤ 2 * K * (Nat.log 2 n + 1) := by nlinarith
      _ ≤ 2 * K * u := Nat.mul_le_mul_left _ hlog_u
  have hu5 : 5 ≤ u := by dsimp only [u]; omega
  have h10 : 10 * (4 * (M_blk + 1) * b) ^ 2 < seed * (u - 1) := by
    have hq : 4 * (M_blk + 1) * b ≤ q_seed * u := by
      calc 4 * (M_blk + 1) * b ≤ 4 * (M_blk + 1) * (2 * K * u) := Nat.mul_le_mul_left _ hbu
        _ = (8 * (M_blk + 1) * K) * u := by ring
        _ ≤ q_seed * u := Nat.mul_le_mul_right _ hq_seed
    have hsq : 10 * (4 * (M_blk + 1) * b) ^ 2 ≤ 10 * q_seed ^ 2 * u ^ 2 := by
      calc 10 * (4 * (M_blk + 1) * b) ^ 2 ≤ 10 * (q_seed * u) ^ 2 :=
            Nat.mul_le_mul_left 10 (Nat.pow_le_pow_left hq 2)
        _ = 10 * q_seed ^ 2 * u ^ 2 := by ring
    have h4u : 4 * u ≤ 5 * (u - 1) := by omega
    have hpos : 0 < u := by omega
    have hlt : 10 * q_seed ^ 2 * u ^ 2 < (20 * q_seed ^ 2 + 1) * u * (u - 1) := by nlinarith
    exact hsq.trans_lt hlt
  have hdn : u - 1 < 4 * (M_blk + 1) * b := by
    have h4b : b ≤ 4 * (M_blk + 1) * b := Nat.le_mul_of_pos_left _ (by positivity)
    omega
  exact ⟨h200, hbu, h10, hdn⟩

/-- Length of each bitstring emitted by `NisanWigderson.listGenerator` on truncated greedy masks. -/
private theorem length_listGenerator_take_greedyMasks {f : List Bool → Bool} {seed m u k : ℕ}
    (hu : 1 ≤ u) (hdm : u - 1 < m) (h10 : 10 * m ^ 2 < seed * (u - 1)) (hk : k ≤ 2 ^ u)
    (z : List Bool) :
    (NisanWigderson.listGenerator f m
      ((NisanWigderson.greedyMasks seed m (u - 1)).take k) z).length = k := by
  have h2k : k ≤ 2 ^ (u - 1 + 1) := by rwa [Nat.sub_add_cancel hu]
  have hm := h2k.trans (NisanWigderson.two_pow_succ_le_length_greedyMasks hdm h10)
  simp [NisanWigderson.listGenerator, hm]

/-- Upper bound on the De Morgan circuit complexity of fixing `x` in the verifier `V (x, ·)`. -/
private theorem complexity_verifier_slice_le {L' : Language Bool} {p : Polynomial ℕ}
    {V : List Bool × List Bool → Bool}
    (hVL' : ∀ x r, V (x, r) = true ↔ encProd encBits encBits (x, r) ∈ L') {u : ℕ}
    (x : List Bool)
    (hTc_u : complexity Boolean.interpretation
      (single (L'.slice (2 * x.length + 1 + p.eval x.length))) + 2 ≤ 2 ^ u) :
    complexity Boolean.interpretation
      (single fun r : BitString (p.eval x.length) => V (x, List.ofFn r)) ≤ 2 ^ u := by
  have hsub := complexity_le_of_append_take L' (delimit x) le_rfl
    (f := fun r : BitString (p.eval x.length) => V (x, List.ofFn r)) fun r => by
      rw [List.take_of_length_le (List.length_ofFn (f := r)).le, hVL']
      rfl
  have hlen_f : (delimit x).length + p.eval x.length = 2 * x.length + 1 + p.eval x.length := by
    rw [length_delimit]
  rw [hlen_f] at hsub
  exact hsub.trans hTc_u

private theorem length_mem_fpNWHsg {F : List Bool → List Bool}
    {M_blk D_max C_off K q_seed : ℕ} {p : Polynomial ℕ} {pairs : List (ℕ × List Bool)}
    (hD1 : 1 ≤ D_max) (hC5 : 5 ≤ C_off) (hK1 : 1 ≤ K)
    (hDC : 200 * (D_max + C_off) ≤ K) (hq_seed : 8 * (M_blk + 1) * K ≤ q_seed)
    (hp_u : ∀ n, p.eval n ≤ 2 ^ (D_max * (Nat.log 2 n + 1) + C_off))
    {x r : List Bool} (hr : r ∈ fpNWHsg F M_blk D_max C_off K q_seed p pairs x) :
    r.length = p.eval x.length := by
  have hpar := fpNW_param_bounds hD1 hC5 hK1 hDC hq_seed x.length
  simp only [fpNWHsg, List.mem_flatMap, List.mem_map] at hr
  obtain ⟨pr, _, z, _, rfl⟩ := hr
  exact length_listGenerator_take_greedyMasks (by omega) hpar.2.2.2 hpar.2.2.1 (hp_u x.length) z

/-- **Non-uniform De Morgan hardness of `F ∈ FP` ⇒ black-box NW `TargetedHSGExists`**:
if a polynomial-time multi-output function `F : List Bool → List Bool` has extracted truth tables
`ttSlice F y` requiring non-uniform De Morgan circuits of size at least `2 ^ (γ * ⌊log₂ |y|⌋)`
(`γ > 0`) for all sufficiently long `y` (equivalent to worst-case `E` non-uniform De Morgan
hardness), then black-box Nisan–Wigderson reconstruction yields `TargetedHSGExists`, hence via
[ChenTellWilliams2023] `SingleWitnessRefuterExists`, `PromiseBPP encBits ⊆ PromiseP encBits`, and
`BPP encBits = P encBits`. (Unlike [ChenTell2021]'s uniform non-black-box reconstruction, the
hardness premise here is non-uniform and reconstruction is black-box.) -/
theorem targetedHSGExists_of_instanceWise_FP_deMorgan_hard
    {F : List Bool → List Bool} (hF : ComputableInPolyTime F encBits encBits)
    {γ : ℝ} (hγ : 0 < γ) {y₀ : ℕ}
    (hhard : ∀ y : List Bool, y₀ ≤ y.length →
      (2 : ℝ) ^ (γ * (Nat.log 2 y.length : ℝ)) ≤
        complexity Boolean.interpretation (single (ttSlice F y))) :
    TargetedHSGExists ∧ SingleWitnessRefuterExists ∧
      PromiseBPP encBits ⊆ PromiseP encBits ∧ BPP encBits = P encBits := by
  have hHSG : TargetedHSGExists := by
    intro p V hV
    obtain ⟨M_blk, D_max, C_off, K, q_seed, L', hM1, hγM, hD1, hC5, hy₀C, hDC, hq_seed, hVL',
      hTc_u, hp_u, hsch⟩ := exists_fpNW_schedule hγ y₀ p hV
    let uFn : List Bool → ℕ := fun x => D_max * (Nat.log 2 x.length + 1) + C_off
    let bFn : List Bool → ℕ := fun x => K * (Nat.log 2 x.length + 1) + x.length % K
    let H : List Bool → List (List Bool) :=
      fpNWHsg F M_blk D_max C_off K q_seed p [(0, ([] : List Bool))]
    have hK1 : 1 ≤ K := by omega
    have hb_ge_K : ∀ x : List Bool, K ≤ bFn x := fun x => by
      dsimp only [bFn]
      exact (Nat.le_mul_of_pos_right K (Nat.succ_pos _)).trans (Nat.le_add_right _ _)
    have hMb_ge_pad (x : List Bool) : x.length + 1 ≤ 2 ^ (M_blk * bFn x) := by
      have h1 : x.length + 1 ≤ 2 ^ (Nat.log 2 x.length + 1) :=
        Nat.succ_le_of_lt (Nat.lt_pow_succ_log_self one_lt_two _)
      have h2 : Nat.log 2 x.length + 1 ≤ M_blk * bFn x := by
        have hk : Nat.log 2 x.length + 1 ≤ bFn x :=
          (Nat.le_mul_of_pos_left _ hK1).trans (Nat.le_add_right _ _)
        exact hk.trans (Nat.le_mul_of_pos_left _ hM1)
      exact h1.trans (Nat.pow_le_pow_right two_pos h2)
    have hF_pt := computableInPolyTime_fpNW_hsg hF M_blk D_max C_off K q_seed hM1 hC5 hK1 p
      [(0, [])] (fun pr hpr => by
        simp only [List.mem_singleton] at hpr; subst hpr; exact ⟨hM1, rfl⟩)
    have hpar (x : List Bool) :
        200 * uFn x ≤ bFn x ∧ bFn x ≤ 2 * K * uFn x ∧
          10 * (4 * (M_blk + 1) * bFn x) ^ 2 < ((20 * q_seed ^ 2 + 1) * uFn x) * (uFn x - 1) ∧
          uFn x - 1 < 4 * (M_blk + 1) * bFn x :=
      fpNW_param_bounds hD1 hC5 hK1 hDC hq_seed x.length
    refine ⟨H, hF_pt, fun x r hr =>
      length_mem_fpNWHsg hD1 hC5 hK1 hDC hq_seed hp_u hr, fun x hdens => ?_⟩
    · set y_x := padSentinel x (2 ^ (M_blk * bFn x))
      have hy_len : y_x.length = 2 ^ (M_blk * bFn x) := length_padSentinel (hMb_ge_pad x)
      have hy_y0 : y₀ ≤ y_x.length := by
        have : y₀ ≤ M_blk * bFn x :=
          hy₀C.trans ((by omega : C_off ≤ K).trans
            ((hb_ge_K x).trans (Nat.le_mul_of_pos_left _ hM1)))
        exact hy_len.symm ▸ this.trans Nat.lt_two_pow_self.le
      have hlog_y : Nat.log 2 y_x.length = M_blk * bFn x := by
        rw [hy_len, Nat.log_pow one_lt_two]
      have hhard_y : 2 ^ (40 * bFn x) ≤ complexity Boolean.interpretation
          (single (Language.slice {w : List Bool | w.length = M_blk * bFn x ∧
            (F y_x).getD (BitString.lsbValue ([] ++ w)) false = true} (M_blk * bFn x))) := by
        have hL_eq : (Language.slice ({w : List Bool | w.length = M_blk * bFn x ∧
            (F y_x).getD (BitString.lsbValue ([] ++ w)) false = true} : Language Bool)
              (M_blk * bFn x)) =
            fun w => ttSlice F y_x (fun j => w (Fin.cast hlog_y j)) := by
          funext w
          have hval : BitString.lsbValue ([] ++ List.ofFn w) =
              (BitString.equivFin (Nat.log 2 y_x.length)
                (fun j => w (Fin.cast hlog_y j))).val := by
            rw [List.nil_append]
            have hr_rhs : (BitString.equivFin (Nat.log 2 y_x.length)
                (fun j => w (Fin.cast hlog_y j))).val =
                BitString.lsbValue (List.ofFn (fun j => w (Fin.cast hlog_y j))) :=
              (BitString.lsbValue_ofFn _).symm
            rw [hr_rhs]
            refine congrArg BitString.lsbValue (List.ext_getElem
              (by rw [List.length_ofFn, List.length_ofFn, hlog_y]) fun j hj₁ _ => ?_)
            simp only [List.getElem_ofFn, Fin.cast_mk]
          rw [Bool.eq_iff_iff]
          simp only [Language.slice, ttSlice_apply, decide_eq_true_eq]
          change ((List.ofFn w).length = M_blk * bFn x ∧
            (F y_x).getD (BitString.lsbValue ([] ++ List.ofFn w)) false = true) ↔ _
          simp only [List.length_ofFn, true_and, hval]
        rw [hL_eq, complexity_cast_eq hlog_y.symm (ttSlice F y_x)]
        have h40_r : ((40 * bFn x : ℕ) : ℝ) ≤ γ * (Nat.log 2 y_x.length : ℝ) := by
          rw [hlog_y]; push_cast
          calc (40 : ℝ) * (bFn x : ℝ) ≤ (γ * (M_blk : ℝ)) * (bFn x : ℝ) :=
                mul_le_mul_of_nonneg_right hγM (Nat.cast_nonneg _)
            _ = γ * ((M_blk : ℝ) * (bFn x : ℝ)) := by ring
        have h2r : ((2 ^ (40 * bFn x) : ℕ) : ℝ) ≤
            (2 : ℝ) ^ (γ * (Nat.log 2 y_x.length : ℝ)) := by
          calc ((2 ^ (40 * bFn x) : ℕ) : ℝ) = (2 : ℝ) ^ ((40 * bFn x : ℕ) : ℝ) := by
                rw [Real.rpow_natCast, Nat.cast_pow, Nat.cast_ofNat]
            _ ≤ (2 : ℝ) ^ (γ * (Nat.log 2 y_x.length : ℝ)) :=
                Real.rpow_le_rpow_of_exponent_le one_le_two h40_r
        exact_mod_cast h2r.trans (hhard y_x hy_y0)
      have hV_comp := complexity_verifier_slice_le hVL' x (hTc_u x.length)
      have hdens' : 2 ^ p.eval x.length ≤
          2 * #{r : BitString (p.eval x.length) | V (x, List.ofFn r) = true} := hdens
      have hu5 : 5 ≤ uFn x := by dsimp only [uFn]; omega
      have h50 : 50 * (4 * uFn x) ≤ bFn x + 1 := by
        have := (hpar x).1; omega
      obtain ⟨r, hr_mem, -, hr_hit⟩ := nwHit_of_tableSliceHard (F y_x) [] hM1 hu5
        (hb_ge_K x |>.trans' (by omega)) h50 (hsch _ (hb_ge_K x)) (hp_u x.length) (hpar x).2.2.1
        hhard_y (fun r => V (x, List.ofFn r)) hV_comp hdens'
      have hof : List.ofFn (BitString.ofList (p.eval x.length) r) = r := by
        refine BitString.ofFn_ofList ?_
        obtain ⟨z, _, rfl⟩ := List.mem_map.1 hr_mem
        exact length_listGenerator_take_greedyMasks (by omega)
          (hpar x).2.2.2 (hpar x).2.2.1 (hp_u x.length) z
      rw [hof] at hr_hit
      refine ⟨r, ?_, hr_hit⟩
      simpa only [H, fpNWHsg, List.flatMap_cons, List.flatMap_nil, List.append_nil, add_zero,
        List.nil_append] using hr_mem
  have h1 := PromiseBPP_subset_PromiseP_iff_targetedHSG_iff_refutation
  exact ⟨hHSG, h1.2.mp hHSG, h1.1.mpr hHSG, BPP_eq_P_of_targetedHSGExists hHSG⟩

private theorem exists_length_mod_eq_of_ge {K N₀ b : ℕ} (hK1 : 1 ≤ K)
    (hb_KK : K * (K + 2) ≤ b) (hb_N0 : K * (N₀ + 2) ≤ b) :
    ∃ N : ℕ, N₀ ≤ N ∧ K * (Nat.log 2 N + 1) + N % K = b := by
  have hq_ge : K + 2 ≤ b / K := (Nat.le_div_iff_mul_le hK1).2 (by nlinarith)
  have hN₀_q : N₀ + 1 ≤ b / K - 1 := by
    have h2 : N₀ + 2 ≤ b / K := (Nat.le_div_iff_mul_le hK1).2 (by nlinarith)
    omega
  set P := 2 ^ (b / K - 1)
  have hKP : K < P :=
    (Nat.lt_two_pow_self (n := K)).trans_le (Nat.pow_le_pow_right two_pos (by omega))
  set d_off := (b % K + K - P % K) % K
  have hd_off : d_off < K := Nat.mod_lt _ hK1
  set N := P + d_off
  have hNP : P ≤ N := Nat.le_add_right P d_off
  have hN₀_le : N₀ ≤ N := by
    have hlg : Nat.log 2 N₀ ≤ N₀ := Nat.log_le_self 2 N₀
    have : N₀ < P := (Nat.lt_pow_succ_log_self one_lt_two N₀).trans_le
      (Nat.pow_le_pow_right two_pos (by omega))
    omega
  have hlog : Nat.log 2 N = b / K - 1 := by
    rw [Nat.log_eq_iff (Or.inr ⟨by decide, by omega⟩)]
    refine ⟨hNP, ?_⟩
    rw [show b / K - 1 + 1 = b / K by omega, show b / K = b / K - 1 + 1 by omega,
      pow_succ', show 2 ^ (b / K - 1) = P from rfl]
    omega
  have hmod : N % K = b % K := by
    have hPmod : P % K < K := Nat.mod_lt P hK1
    have hbr : b % K < K := Nat.mod_lt b hK1
    dsimp only [N, d_off]
    rw [Nat.add_mod, Nat.mod_mod, Nat.add_mod_mod,
      show P % K + (b % K + K - P % K) = b % K + K by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hbr]
  refine ⟨N, hN₀_le, ?_⟩
  rw [hlog, show b / K - 1 + 1 = b / K by omega, hmod]
  exact Nat.div_add_mod b K

private theorem exists_prefix_slice_hard_of_ttSlice_hard
    {F : List Bool → List Bool} {y_x : List Bool} {γ : ℝ} (hγ : 0 < γ)
    {M_blk b s e : ℕ} (he_eq : M_blk * b + s = e) (hs_lt : s < M_blk)
    (hb_M5 : M_blk + 5 ≤ b) (hγM : 40 ≤ γ / 2 * (M_blk : ℝ))
    (hy_len : y_x.length = 2 ^ e)
    (hFy_hard : (2 : ℝ) ^ (γ * (e : ℝ)) ≤
      complexity Boolean.interpretation (single (ttSlice F y_x))) :
    ∃ z₀ : BitString s,
      2 ^ (40 * b) ≤ complexity Boolean.interpretation (single (Language.slice
        ({w : List Bool | w.length = M_blk * b ∧
          (F y_x).getD (BitString.lsbValue (List.ofFn z₀ ++ w)) false = true} : Language Bool)
        (M_blk * b))) := by
  have hlog_y : Nat.log 2 y_x.length = e := by rw [hy_len, Nat.log_pow one_lt_two]
  let f_full : BitString (s + M_blk * b) → Bool := fun w =>
    ttSlice F y_x (fun j => w (Fin.cast (by rw [hlog_y, ← he_eq, add_comm]) j))
  have hf_full_hard : 2 ^ (40 * b + M_blk + 3) ≤
      complexity Boolean.interpretation (single f_full) := by
    have hlen_e : s + M_blk * b = Nat.log 2 y_x.length := by rw [hlog_y, ← he_eq, add_comm]
    have h1 := complexity_substitute_le
      (fun j : Fin (s + M_blk * b) =>
        (.inl (Fin.cast hlen_e j) : Fin (Nat.log 2 y_x.length) ⊕ Bool)) f_full
    have hsub : (fun w : BitString (Nat.log 2 y_x.length) => f_full (substitute
        (fun j : Fin (s + M_blk * b) =>
          (.inl (Fin.cast hlen_e j) : Fin (Nat.log 2 y_x.length) ⊕ Bool)) w)) =
        ttSlice F y_x := by
      funext w; dsimp only [f_full]; congr 1
    rw [hsub] at h1
    have h80_r : ((40 * b + M_blk + 5 : ℕ) : ℝ) ≤ γ * (e : ℝ) := by
      have hMb_e : ((M_blk * b : ℕ) : ℝ) ≤ (e : ℝ) := by
        exact_mod_cast (by omega : M_blk * b ≤ e)
      have h80 : ((40 * b + M_blk + 5 : ℕ) : ℝ) ≤ (80 : ℝ) * (b : ℝ) := by
        exact_mod_cast (by omega : 40 * b + M_blk + 5 ≤ 80 * b)
      have h80' : (80 : ℝ) ≤ γ * (M_blk : ℝ) := by linarith
      calc ((40 * b + M_blk + 5 : ℕ) : ℝ) ≤ (80 : ℝ) * (b : ℝ) := h80
        _ ≤ (γ * (M_blk : ℝ)) * (b : ℝ) := mul_le_mul_of_nonneg_right h80' (Nat.cast_nonneg _)
        _ = γ * ((M_blk * b : ℕ) : ℝ) := by push_cast; ring
        _ ≤ γ * (e : ℝ) := mul_le_mul_of_nonneg_left hMb_e hγ.le
    have h2r : ((2 ^ (40 * b + M_blk + 5) : ℕ) : ℝ) ≤ (2 : ℝ) ^ (γ * (e : ℝ)) := by
      calc ((2 ^ (40 * b + M_blk + 5) : ℕ) : ℝ) =
            (2 : ℝ) ^ ((40 * b + M_blk + 5 : ℕ) : ℝ) := by
            rw [Real.rpow_natCast, Nat.cast_pow, Nat.cast_ofNat]
        _ ≤ (2 : ℝ) ^ (γ * (e : ℝ)) := Real.rpow_le_rpow_of_exponent_le one_le_two h80_r
    have h2nat : 2 ^ (40 * b + M_blk + 5) ≤
        complexity Boolean.interpretation (single (ttSlice F y_x)) := by
      exact_mod_cast h2r.trans hFy_hard
    have h4 : 2 ≤ 2 ^ (40 * b + M_blk + 3) :=
      (show 2 = 2 ^ 1 by decide) ▸ Nat.pow_le_pow_right two_pos (by omega)
    have hpow5 : 2 ^ (40 * b + M_blk + 5) = 4 * 2 ^ (40 * b + M_blk + 3) := by
      rw [show 40 * b + M_blk + 5 = (40 * b + M_blk + 3) + 2 by ring, pow_add]; ring
    omega
  obtain ⟨z₀, hz₀⟩ := exists_prefix_complexity_ge f_full
  let f_res : BitString (M_blk * b) → Bool := fun w => f_full (Fin.append z₀ w)
  have hf_res_hard : 2 ^ (40 * b) ≤ complexity Boolean.interpretation (single f_res) := by
    change complexity Boolean.interpretation (single f_full) + 4 ≤
      2 ^ s * (complexity Boolean.interpretation (single f_res) + 4) at hz₀
    have hge : 2 ^ (40 * b + M_blk + 3) ≤
        2 ^ s * (complexity Boolean.interpretation (single f_res) + 4) :=
      (Nat.le_add_right _ 4).trans ((Nat.add_le_add_right hf_full_hard 4).trans hz₀)
    have h2s : 2 ^ s ≤ 2 ^ M_blk := Nat.pow_le_pow_right two_pos hs_lt.le
    have hmul : 2 ^ (40 * b + M_blk + 3) = 2 ^ M_blk * (8 * 2 ^ (40 * b)) := by
      rw [show 40 * b + M_blk + 3 = M_blk + (40 * b + 3) by ring, pow_add, pow_add]
      ring
    have h4s : 4 ≤ 4 * 2 ^ (40 * b) := by
      have := Nat.one_le_two_pow (n := 40 * b); omega
    have hc : 8 * 2 ^ (40 * b) ≤ complexity Boolean.interpretation (single f_res) + 4 := by
      have : 2 ^ M_blk * (8 * 2 ^ (40 * b)) ≤
          2 ^ M_blk * (complexity Boolean.interpretation (single f_res) + 4) :=
        hmul ▸ hge.trans (Nat.mul_le_mul_right _ h2s)
      exact Nat.le_of_mul_le_mul_left this (Nat.two_pow_pos M_blk)
    omega
  have hres_eq : f_res = Language.slice ({w : List Bool | w.length = M_blk * b ∧
      (F y_x).getD (BitString.lsbValue (List.ofFn z₀ ++ w)) false = true} : Language Bool)
      (M_blk * b) := by
    funext w
    have hcat_ofFn : List.ofFn z₀ ++ List.ofFn w = List.ofFn (Fin.append z₀ w) :=
      (List.ofFn_fin_append z₀ w).symm
    have hval_eq : BitString.lsbValue (List.ofFn z₀ ++ List.ofFn w) =
        (BitString.equivFin (Nat.log 2 y_x.length)
          (fun j => Fin.append z₀ w (Fin.cast (by rw [hlog_y, ← he_eq, add_comm]) j))).val := by
      rw [hcat_ofFn]
      let g : BitString (Nat.log 2 y_x.length) :=
        fun j => Fin.append z₀ w (Fin.cast (by rw [hlog_y, ← he_eq, add_comm]) j)
      change _ = (BitString.equivFin (Nat.log 2 y_x.length) g).val
      rw [(BitString.lsbValue_ofFn g).symm]
      refine congrArg BitString.lsbValue (List.ext_getElem
        (by rw [List.length_ofFn, List.length_ofFn, hlog_y, ← he_eq, add_comm])
        fun j hj₁ _ => ?_)
      simp only [List.getElem_ofFn, g, Fin.cast_mk]
    rw [Bool.eq_iff_iff]
    simp only [f_res, f_full, ttSlice_apply, Language.slice, decide_eq_true_eq]
    change _ ↔ ((List.ofFn w).length = M_blk * b ∧
      (F y_x).getD (BitString.lsbValue (List.ofFn z₀ ++ List.ofFn w)) false = true)
    simp only [List.length_ofFn, true_and, hval_eq]
  exact ⟨z₀, hres_eq ▸ hf_res_hard⟩

/-- **Infinitely-often non-uniform De Morgan hardness of `F ∈ FP` ⇒ black-box NW
`FrequentlyTargetedHSGExists`**: if `F ∈ FP` has extracted truth tables `ttSlice F y` requiring
non-uniform De Morgan circuit size at least `2 ^ (γ * e)` on all words `y` of length `2 ^ e` for
infinitely many `e : ℕ` (equivalent to i.o. `E` non-uniform De Morgan hardness), then black-box
Nisan–Wigderson reconstruction yields `FrequentlyTargetedHSGExists` and
`RP encBits ⊆ InfinitelyOften encBits (P encBits)` (distinct from [ChenTell2021]'s uniform
non-black-box setting). -/
theorem frequentlyTargetedHSG_of_instanceWise_FP_deMorgan_hard
    {F : List Bool → List Bool} (hF : ComputableInPolyTime F encBits encBits)
    {γ : ℝ} (hγ : 0 < γ)
    (hio : ∃ᶠ e : ℕ in atTop, ∀ y : List Bool, y.length = 2 ^ e →
      (2 : ℝ) ^ (γ * (e : ℝ)) ≤ complexity Boolean.interpretation (single (ttSlice F y))) :
    FrequentlyTargetedHSGExists ∧ RP encBits ⊆ InfinitelyOften encBits (P encBits) := by
  have hFT : FrequentlyTargetedHSGExists := by
    intro p V hV
    obtain ⟨M_blk, D_max, C_off, K, q_seed, L', hM1, hγM, hD1, hC5, _, hDC, hq_seed, hVL',
      hTc_u, hp_u, hsch⟩ := exists_fpNW_schedule (half_pos hγ) 0 p hV
    have hK1 : 1 ≤ K := by omega
    let pairs : List (ℕ × List Bool) :=
      (List.range M_blk).flatMap fun s =>
        (BitString.enumList s).map fun z₀ => (s, z₀)
    have hpairs : ∀ pr ∈ pairs, pr.1 < M_blk ∧ pr.2.length = pr.1 := by
      intro pr hpr
      simp only [pairs, List.mem_flatMap, List.mem_range, List.mem_map] at hpr
      obtain ⟨s, hs, z₀, hz₀, rfl⟩ := hpr
      exact ⟨hs, BitString.length_of_mem_enumList hz₀⟩
    let uFn : List Bool → ℕ := fun x => D_max * (Nat.log 2 x.length + 1) + C_off
    let bFn : List Bool → ℕ := fun x => K * (Nat.log 2 x.length + 1) + x.length % K
    let H : List Bool → List (List Bool) :=
      fpNWHsg F M_blk D_max C_off K q_seed p pairs
    have hF_pt := computableInPolyTime_fpNW_hsg hF M_blk D_max C_off K q_seed hM1 hC5 hK1 p
      pairs hpairs
    have hpar (x : List Bool) :
        200 * uFn x ≤ bFn x ∧ bFn x ≤ 2 * K * uFn x ∧
          10 * (4 * (M_blk + 1) * bFn x) ^ 2 < ((20 * q_seed ^ 2 + 1) * uFn x) * (uFn x - 1) ∧
          uFn x - 1 < 4 * (M_blk + 1) * bFn x :=
      fpNW_param_bounds hD1 hC5 hK1 hDC hq_seed x.length
    refine ⟨H, hF_pt, fun x r hr =>
      length_mem_fpNWHsg hD1 hC5 hK1 hDC hq_seed hp_u hr, ?_⟩
    · rw [Filter.frequently_atTop]
      intro N₀
      set b₀ := max (K * (K + 2)) (max (M_blk + 5) (K * (N₀ + 2)))
      set E₀ := M_blk * b₀ + M_blk
      obtain ⟨e, he₀, he_hard⟩ := (Filter.frequently_atTop.1 hio) E₀
      set b := e / M_blk
      set s := e % M_blk
      have he_eq : M_blk * b + s = e := Nat.div_add_mod e M_blk
      have hs_lt : s < M_blk := Nat.mod_lt e (by omega)
      have hb_ge : b₀ ≤ b := by
        have hM_mul : M_blk * b₀ ≤ M_blk * b := by
          have : M_blk * b₀ + M_blk ≤ M_blk * b + M_blk := by omega
          exact Nat.le_of_add_le_add_right this
        exact Nat.le_of_mul_le_mul_left hM_mul (by omega)
      have hb_KK : K * (K + 2) ≤ b := (le_max_left _ _).trans hb_ge
      have hb_M5 : M_blk + 5 ≤ b := (le_max_left _ _).trans ((le_max_right _ _).trans hb_ge)
      have hb_N0 : K * (N₀ + 2) ≤ b := (le_max_right _ _).trans ((le_max_right _ _).trans hb_ge)
      have hb_K : K ≤ b := by nlinarith
      obtain ⟨N, hN₀_le, hNb⟩ := exists_length_mod_eq_of_ge hK1 hb_KK hb_N0
      refine ⟨N, hN₀_le, fun x hx hdens => ?_⟩
      have hb_x : bFn x = b := by simpa only [bFn, hx] using hNb
      have hpad_len : x.length + 1 ≤ 2 ^ e := by
        have h1 : x.length + 1 ≤ 2 ^ (Nat.log 2 x.length + 1) :=
          Nat.succ_le_of_lt (Nat.lt_pow_succ_log_self one_lt_two _)
        have h2 : Nat.log 2 x.length + 1 ≤ bFn x :=
          (Nat.le_mul_of_pos_left _ hK1).trans (Nat.le_add_right _ _)
        have h3 : bFn x ≤ e := by
          rw [hb_x, ← he_eq]
          exact (Nat.le_mul_of_pos_left _ hM1).trans (Nat.le_add_right _ _)
        exact h1.trans (Nat.pow_le_pow_right two_pos (h2.trans h3))
      set y_x := padSentinel x (2 ^ e)
      have hy_len : y_x.length = 2 ^ e := length_padSentinel hpad_len
      obtain ⟨z₀, hf_res_hard⟩ := exists_prefix_slice_hard_of_ttSlice_hard hγ he_eq hs_lt hb_M5
        hγM hy_len (he_hard y_x hy_len)
      have hu5 : 5 ≤ uFn x := by dsimp only [uFn]; omega
      have h50 : 50 * (4 * uFn x) ≤ b + 1 := by
        have := hb_x ▸ (hpar x).1; omega
      have hV_comp := complexity_verifier_slice_le hVL' x (hTc_u x.length)
      have hdens' : 2 ^ p.eval x.length ≤
          2 * #{r : BitString (p.eval x.length) | V (x, List.ofFn r) = true} := hdens
      have h10x := hb_x ▸ (hpar x).2.2.1
      obtain ⟨r, hr_mem, -, hr_hit⟩ := nwHit_of_tableSliceHard (F y_x) (List.ofFn z₀) hM1 hu5
        (hb_K.trans' (by omega)) h50 (hsch _ hb_K) (hp_u x.length) h10x
        hf_res_hard (fun r => V (x, List.ofFn r)) hV_comp hdens'
      have hof : List.ofFn (BitString.ofList (p.eval x.length) r) = r := by
        refine BitString.ofFn_ofList ?_
        obtain ⟨z, _, rfl⟩ := List.mem_map.1 hr_mem
        exact length_listGenerator_take_greedyMasks (by omega)
          (hb_x ▸ (hpar x).2.2.2) h10x (hp_u x.length) z
      rw [hof] at hr_hit
      refine ⟨r, ?_, hr_hit⟩
      simp only [H, fpNWHsg, List.mem_flatMap, List.mem_map]
      refine ⟨(s, List.ofFn z₀), ?_, ?_⟩
      · simp only [pairs, List.mem_flatMap, List.mem_range, List.mem_map]
        exact ⟨s, hs_lt, List.ofFn z₀, BitString.mem_enumList.2 List.length_ofFn, rfl⟩
      · have hb_x' : K * (Nat.log 2 x.length + 1) + x.length % K = b := hb_x
        simpa only [hb_x', ← he_eq, y_x, uFn] using List.mem_map.1 hr_mem
  exact ⟨hFT, fun _ hA => RP_subset_InfinitelyOften_P_of_isFrequentlyTargetedHSG hFT hA⟩

/-! ### 3. Instance-Wise `TC⁰` Wire Hardness ⇒ Targeted `TC⁰`-PRG & Win-Win `QP` Derandomization -/

section InstanceWiseTC0PRG

open Cslib.Crypto.PRG.NisanWigderson

private theorem mul_log_twelve_le (M : ℕ) :
    Nat.log 2 (12 * M) + 1 ≤ 4 * (Nat.log 2 M + 1) := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · decide
  · rcases eq_or_ne (Nat.log 2 M) 0 with h0 | hpos
    · have hM1 : M = 1 := by
        have := Nat.lt_pow_succ_log_self Nat.one_lt_two M
        rw [h0] at this; omega
      rw [hM1]; decide
    · have hm : M < 2 ^ (Nat.log 2 M + 1) := Nat.lt_pow_succ_log_self Nat.one_lt_two M
      have h12 : 12 * M < 2 ^ (Nat.log 2 M + 5) := by
        rw [show Nat.log 2 M + 5 = 4 + (Nat.log 2 M + 1) by omega, pow_add]
        nlinarith [show (2 : ℕ) ^ 4 = 16 by decide]
      have hlg := Nat.log_lt_of_lt_pow (by positivity) h12
      omega

private theorem fp_nXor_le (C_ell M : ℕ) (_hM : 1 ≤ M) :
    let L := Nat.log 2 M + 1
    let ℓ₀ := C_ell * L
    multilinearXorInputLen ℓ₀ M ≤ 1024 * (C_ell + 4) ^ 3 * L ^ 4 := by
  intro L ℓ₀
  set p := multilinearXorParams ℓ₀ M
  have hL1 : 1 ≤ L := Nat.succ_pos _
  have hℓ1 : ℓ₀ + 1 ≤ (C_ell + 1) * L := by
    dsimp only [ℓ₀]; nlinarith
  have hlog12 : Nat.log 2 (12 * M) + 1 ≤ 4 * L := mul_log_twelve_le M
  have hw_bd : (C_ell + 1) ^ 2 * 4 * p.w ≤ (C_ell + 4) ^ 3 * L := by
    rcases le_or_gt p.w 5 with hw5 | hw6
    · have h20 : 20 * (C_ell + 1) ^ 2 ≤ (C_ell + 4) ^ 3 := by
        rcases lt_or_ge C_ell 8 with hC8 | hC8
        · interval_cases C_ell <;> norm_num
        · have hC3 : 8 * C_ell ^ 2 ≤ C_ell ^ 3 := by nlinarith
          nlinarith
      calc (C_ell + 1) ^ 2 * 4 * p.w
          ≤ 20 * (C_ell + 1) ^ 2 := by nlinarith
        _ ≤ (C_ell + 4) ^ 3 := h20
        _ ≤ (C_ell + 4) ^ 3 * L := Nat.le_mul_of_pos_right _ hL1
    · have hw_eq : p.w = Nat.log 2 (ℓ₀ + 2) + 1 := by
        dsimp only [p, multilinearXorParams] at hw6 ⊢
        exact max_eq_right (by omega)
      have hlog5 : 5 ≤ Nat.log 2 (ℓ₀ + 2) := by omega
      have h4w : 4 * p.w ≤ (C_ell + 2) * L := by
        have h4mul : ∀ k : ℕ, 5 ≤ k → 4 * (k + 1) ≤ 2 ^ k := by
          intro k hk
          induction k, hk using Nat.le_induction with
          | base => decide
          | succ m hm ih =>
            have h4 : 4 ≤ 2 ^ m :=
              (by decide : 4 ≤ 2 ^ 5).trans (Nat.pow_le_pow_right two_pos hm)
            rw [pow_succ']
            omega
        have hpow : 4 * p.w ≤ 2 ^ Nat.log 2 (ℓ₀ + 2) := by
          rw [hw_eq]; exact h4mul _ hlog5
        have hle : 2 ^ Nat.log 2 (ℓ₀ + 2) ≤ ℓ₀ + 2 :=
          Nat.pow_log_le_self 2 (by omega)
        have hL2 : ℓ₀ + 2 ≤ (C_ell + 2) * L := by dsimp only [ℓ₀]; nlinarith
        exact hpow.trans (hle.trans hL2)
      have hC_cube : (C_ell + 1) ^ 2 * (C_ell + 2) ≤ (C_ell + 4) ^ 3 := by nlinarith
      calc (C_ell + 1) ^ 2 * 4 * p.w
          = (C_ell + 1) ^ 2 * (4 * p.w) := by ring
        _ ≤ (C_ell + 1) ^ 2 * ((C_ell + 2) * L) := Nat.mul_le_mul_left _ h4w
        _ = (C_ell + 1) ^ 2 * (C_ell + 2) * L := by ring
        _ ≤ (C_ell + 4) ^ 3 * L := Nat.mul_le_mul_right L hC_cube
  have hfac : (ℓ₀ + 1) ^ 2 * (Nat.log 2 (12 * M) + 1) * p.w ≤ (C_ell + 4) ^ 3 * L ^ 4 := by
    calc (ℓ₀ + 1) ^ 2 * (Nat.log 2 (12 * M) + 1) * p.w
        ≤ ((C_ell + 1) * L) ^ 2 * (4 * L) * p.w :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.pow_le_pow_left hℓ1 2) hlog12)
      _ = ((C_ell + 1) ^ 2 * 4 * p.w) * L ^ 3 := by ring
      _ ≤ ((C_ell + 4) ^ 3 * L) * L ^ 3 := Nat.mul_le_mul_right _ hw_bd
      _ = (C_ell + 4) ^ 3 * L ^ 4 := by ring
  have hlen_eq : multilinearXorInputLen ℓ₀ M =
      1024 * ((ℓ₀ + 1) ^ 2 * (Nat.log 2 (12 * M) + 1) * (multilinearXorParams ℓ₀ M).w) := by
    dsimp only [multilinearXorInputLen, multilinearXorParams]; ring
  have hmul : 1024 * ((ℓ₀ + 1) ^ 2 * (Nat.log 2 (12 * M) + 1) * (multilinearXorParams ℓ₀ M).w) ≤
      1024 * ((C_ell + 4) ^ 3 * L ^ 4) := by
    dsimp only [p] at hfac
    exact Nat.mul_le_mul_left 1024 hfac
  have hres : 1024 * ((C_ell + 4) ^ 3 * L ^ 4) = 1024 * (C_ell + 4) ^ 3 * L ^ 4 :=
    (mul_assoc _ _ _).symm
  exact ((Nat.le_of_eq hlen_eq).trans hmul).trans_eq hres

private theorem fp_seed_le_bound (C_ell M : ℕ) (hM : 1 ≤ M) :
    let L := Nat.log 2 M + 1
    let nXor := multilinearXorInputLen (C_ell * L) M
    10 * nXor ^ 2 / L + 1 ≤ 2 ^ 25 * (C_ell + 4) ^ 6 * L ^ 8 := by
  intro L nXor
  have hnXor := fp_nXor_le C_ell M hM
  change nXor ≤ 1024 * (C_ell + 4) ^ 3 * L ^ 4 at hnXor
  have hsq : 10 * nXor ^ 2 ≤ (10 * 2 ^ 20 * (C_ell + 4) ^ 6 * L ^ 7) * L := by
    calc 10 * nXor ^ 2
        ≤ 10 * (1024 * (C_ell + 4) ^ 3 * L ^ 4) ^ 2 :=
          Nat.mul_le_mul_left 10 (Nat.pow_le_pow_left hnXor 2)
      _ = (10 * 2 ^ 20 * (C_ell + 4) ^ 6 * L ^ 7) * L := by
          have : (1024 : ℕ) ^ 2 = 2 ^ 20 := by decide
          nlinarith [sq L, sq (L ^ 2), sq ((C_ell + 4) ^ 3)]
  have hdiv : 10 * nXor ^ 2 / L ≤ 10 * 2 ^ 20 * (C_ell + 4) ^ 6 * L ^ 7 :=
    Nat.div_le_of_le_mul (by rwa [mul_comm L])
  have hL1 : 1 ≤ L := Nat.succ_pos _
  have hLpow : L ^ 7 ≤ L ^ 8 := Nat.pow_le_pow_right hL1 (by decide)
  have hpos : 1 ≤ (C_ell + 4) ^ 6 * L ^ 8 :=
    Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos hL1)
  have h25 : 10 * 2 ^ 20 ≤ 2 ^ 24 := by decide
  have h24 : 2 ^ 24 + 2 ^ 24 = 2 ^ 25 := by decide
  have h1 : 10 * 2 ^ 20 * (C_ell + 4) ^ 6 * L ^ 7 ≤ 2 ^ 24 * (C_ell + 4) ^ 6 * L ^ 8 := by
    calc 10 * 2 ^ 20 * (C_ell + 4) ^ 6 * L ^ 7
        ≤ 2 ^ 24 * (C_ell + 4) ^ 6 * L ^ 7 := by nlinarith
      _ ≤ 2 ^ 24 * (C_ell + 4) ^ 6 * L ^ 8 := Nat.mul_le_mul_left _ hLpow
  have h2 : 1 ≤ 2 ^ 24 * (C_ell + 4) ^ 6 * L ^ 8 := by
    have : 1 ≤ 2 ^ 24 := Nat.one_le_two_pow
    nlinarith
  nlinarith

private theorem fp_design_params_ok (C_ell M : ℕ) :
    let a_ov := Nat.log 2 M + 1
    let ℓ₀ := C_ell * a_ov
    let nXor := multilinearXorInputLen ℓ₀ M
    let ℓ_seed := 10 * nXor ^ 2 / a_ov + 1
    ℓ₀ ≤ ℓ_seed ∧ a_ov < nXor ∧ 10 * nXor ^ 2 < ℓ_seed * a_ov ∧
      M ≤ (greedyMasks ℓ_seed nXor a_ov).length := by
  intro a_ov ℓ₀ nXor ℓ_seed
  have ha1 : 1 ≤ a_ov := Nat.succ_pos _
  have hw2 : 2 ≤ (multilinearXorParams ℓ₀ M).w := (multilinearXorParams_w_bounds ℓ₀ M).1
  have hlog12 : a_ov ≤ Nat.log 2 (12 * M) + 1 :=
    Nat.add_le_add_right (Nat.log_mono_right (by omega)) 1
  have hk_ge : 1024 * (ℓ₀ + 1) * a_ov ≤ (multilinearXorParams ℓ₀ M).k := by
    dsimp only [multilinearXorParams]
    exact Nat.mul_le_mul_left _ hlog12
  have hnH_ge : 2 * (ℓ₀ + 1) ≤ (multilinearXorParams ℓ₀ M).nH := by
    dsimp only [multilinearXorParams]
    have hmul : ℓ₀ * 2 ≤ ℓ₀ * (multilinearXorParams ℓ₀ M).w := Nat.mul_le_mul_left ℓ₀ hw2
    have hw2' : 2 ≤ (multilinearXorParams ℓ₀ M).w := hw2
    dsimp only [multilinearXorParams] at hmul hw2'
    omega
  have hnXor_ge1 : 2048 * (ℓ₀ + 1) * a_ov ≤ nXor := by
    dsimp only [nXor, multilinearXorInputLen]
    calc 2048 * (ℓ₀ + 1) * a_ov
        = (1024 * (ℓ₀ + 1) * a_ov) * 2 := by ring
      _ ≤ (multilinearXorParams ℓ₀ M).k * 2 := Nat.mul_le_mul_right 2 hk_ge
      _ ≤ (multilinearXorParams ℓ₀ M).k * (multilinearXorParams ℓ₀ M).nH :=
          Nat.mul_le_mul_left _ (by omega)
  have hlt : a_ov < nXor := by
    have h2048 : 1 < 2048 * (ℓ₀ + 1) := by omega
    have hmul : 1 * a_ov < 2048 * (ℓ₀ + 1) * a_ov :=
      Nat.mul_lt_mul_of_pos_right h2048 ha1
    rw [one_mul] at hmul
    exact hmul.trans_le hnXor_ge1
  have h10 : 10 * nXor ^ 2 < ℓ_seed * a_ov := by
    dsimp only [ℓ_seed]
    rw [add_mul, one_mul]
    have hdm := Nat.div_add_mod (10 * nXor ^ 2) a_ov
    have hmlt := Nat.mod_lt (10 * nXor ^ 2) ha1
    rw [mul_comm (10 * nXor ^ 2 / a_ov) a_ov]
    omega
  have hℓ_le : ℓ₀ ≤ ℓ_seed := by
    have hprod : ℓ₀ * a_ov ≤ 10 * nXor ^ 2 := by
      have h1 : ℓ₀ ≤ nXor := by
        have h2048 : ℓ₀ ≤ 2048 * (ℓ₀ + 1) := by omega
        exact (h2048.trans (Nat.le_mul_of_pos_right _ ha1)).trans hnXor_ge1
      have h2 : a_ov ≤ nXor := hlt.le
      calc ℓ₀ * a_ov ≤ nXor * nXor := Nat.mul_le_mul h1 h2
        _ = nXor ^ 2 := (sq nXor).symm
        _ ≤ 10 * nXor ^ 2 := Nat.le_mul_of_pos_left _ (by decide)
    have hmul : ℓ₀ * a_ov < ℓ_seed * a_ov := hprod.trans_lt h10
    exact (Nat.lt_of_mul_lt_mul_right hmul).le
  have h2M : M ≤ 2 ^ (a_ov + 1) :=
    (Nat.lt_pow_succ_log_self Nat.one_lt_two M).le.trans (Nat.pow_le_pow_right two_pos (by omega))
  exact ⟨hℓ_le, hlt, h10, h2M.trans (two_pow_succ_le_length_greedyMasks hlt h10)⟩

private def fpNWℓ (C_ell M P_pad : ℕ) : ℕ :=
  min (C_ell * (Nat.log 2 M + 1)) (Nat.log 2 P_pad)

private def fpNWw (C_ell M P_pad : ℕ) : ℕ :=
  max 2 (Nat.log 2 (fpNWℓ C_ell M P_pad + 2) + 1)

private def fpNWnH (C_ell M P_pad : ℕ) : ℕ :=
  fpNWℓ C_ell M P_pad * fpNWw C_ell M P_pad + fpNWw C_ell M P_pad

private def fpNWk (C_ell M P_pad : ℕ) : ℕ :=
  1024 * (fpNWℓ C_ell M P_pad + 1) * (Nat.log 2 (12 * M) + 1)

private def fpNWnXor (C_ell M P_pad : ℕ) : ℕ :=
  fpNWk C_ell M P_pad * fpNWnH C_ell M P_pad

private def fpNWs (C_ell M P_pad : ℕ) : ℕ :=
  min (10 * (fpNWnXor C_ell M P_pad) ^ 2 / (Nat.log 2 M + 1) + 1) (Nat.log 2 P_pad)

private def fpNWBit (tab : List (List (List Bool))) (w ℓ₀ nH k nXor : ℕ)
    (pts : List (List Bool)) (z m : List Bool) : Bool :=
  (List.range k).foldl (fun acc j =>
    xor acc (multilinearHardnessBlock tab w ℓ₀ pts
      ((((NisanWigderson.restrictMask m z).take nXor).drop (j * nH)).take nH))) false

private def fpNWRow (F : List Bool → List Bool) (C_ell : ℕ)
    (x : List Bool) (M P_pad : ℕ) (z : List Bool) : List Bool :=
  let a_ov := Nat.log 2 M + 1
  let ℓ₀ := fpNWℓ C_ell M P_pad
  let enumℓ := BitString.enumList ℓ₀
  let tbl := F (padSentinel x enumℓ.length)
  let pts := enumℓ.filter fun v => tbl.getD (BitString.lsbValue v) false
  let w := fpNWw C_ell M P_pad
  let tab := BinaryField.fieldTable w
  let nH := fpNWnH C_ell M P_pad
  let k := fpNWk C_ell M P_pad
  let nXor := fpNWnXor C_ell M P_pad
  let s_cap := fpNWs C_ell M P_pad
  let masks := (NisanWigderson.greedyMasks s_cap nXor a_ov).take M
  masks.map fun m => fpNWBit tab w ℓ₀ nH k nXor pts z m

private def fpNWOutRaw (F : List Bool → List Bool) (C_ell : ℕ)
    (x : List Bool) (M P_pad : ℕ) : List (List Bool) :=
  (BitString.enumList (fpNWs C_ell M P_pad)).map (fpNWRow F C_ell x M P_pad)

private theorem fpNWOutRaw_eq (F : List Bool → List Bool) (C_ell : ℕ)
    (x : List Bool) (M P_pad : ℕ) :
    fpNWOutRaw F C_ell x M P_pad =
      (BitString.enumList (fpNWs C_ell M P_pad)).map fun z => fpNWRow F C_ell x M P_pad z :=
  rfl

private def fpXorStep
    (par : (((List (List (List Bool)) × ℕ) × (ℕ × ℕ)) × (List (List Bool) × List Bool)))
    (acc : Bool) (j : ℕ) : Bool :=
  xor acc (multilinearHardnessBlock par.1.1.1 par.1.1.2 par.1.2.1 par.2.1
    ((par.2.2.drop (j * par.1.2.2)).take par.1.2.2))

private theorem computableInPolyTime_fpXorFold :
    ComputableInPolyTime
      (fun q :
          (((List (List (List Bool)) × ℕ) × (ℕ × ℕ)) × (List (List Bool) × List Bool)) × ℕ =>
        (List.range q.2).foldl (fun acc j =>
          xor acc (multilinearHardnessBlock q.1.1.1.1 q.1.1.1.2 q.1.1.2.1 q.1.2.1
            ((q.1.2.2.drop (j * q.1.1.2.2)).take q.1.1.2.2))) false)
      (encProd (encProd (encProd (encProd encTable encUnary) (encProd encUnary encUnary))
        (encProd (encList encBits) encBits)) encUnary)
      encBool := by
  open ComputableInPolyTime in
  let encTW := encProd encTable encUnary
  let encLN := encProd encUnary encUnary
  let encHead := encProd encTW encLN
  let encTail := encProd (encList encBits) encBits
  let encPar := encProd encHead encTail
  let encIn := encProd encPar encUnary
  let encQ := encProd (encProd encPar encBool) encUnary
  have hpar : ComputableInPolyTime
      (fun q :
          (((List (List (List Bool)) × ℕ) × (ℕ × ℕ)) × (List (List Bool) × List Bool)) × ℕ =>
        q.1)
      encIn encPar := fst _ _
  have hlist : ComputableInPolyTime
      (fun q :
          (((List (List (List Bool)) × ℕ) × (ℕ × ℕ)) × (List (List Bool) × List Bool)) × ℕ =>
        List.range q.2)
      encIn (encList encUnary) := unary_range' (snd _ _)
  have hstep : ComputableInPolyTime (fun q => fpXorStep q.1.1 q.1.2 q.2) encQ encBool := by
    have hqP : ComputableInPolyTime
        (fun q :
            ((((List (List (List Bool)) × ℕ) × (ℕ × ℕ)) × (List (List Bool) × List Bool)) ×
              Bool) × ℕ => q.1.1)
        encQ encPar := (fst _ _).comp (fst _ _)
    have hqAcc : ComputableInPolyTime
        (fun q :
            ((((List (List (List Bool)) × ℕ) × (ℕ × ℕ)) × (List (List Bool) × List Bool)) ×
              Bool) × ℕ => q.1.2)
        encQ encBool := (snd _ _).comp (fst _ _)
    have hqJ : ComputableInPolyTime
        (fun q :
            ((((List (List (List Bool)) × ℕ) × (ℕ × ℕ)) × (List (List Bool) × List Bool)) ×
              Bool) × ℕ => q.2)
        encQ encUnary := snd _ _
    have hhead := (fst encHead encTail).comp hqP
    have htail := (snd encHead encTail).comp hqP
    have htab := (fst encTable encUnary).comp ((fst encTW encLN).comp hhead)
    have hw := (snd encTable encUnary).comp ((fst encTW encLN).comp hhead)
    have hℓ₀ := (fst encUnary encUnary).comp ((snd encTW encLN).comp hhead)
    have hnH := (snd encUnary encUnary).comp ((snd encTW encLN).comp hhead)
    have hpts := (fst (encList encBits) encBits).comp htail
    have hy := (snd (encList encBits) encBits).comp htail
    have hblk := bitsTakeWithInput (bitsDropWithInput hy (unary_mul.comp (hqJ.prod hnH))) hnH
    have hw' : ComputableInPolyTime
        (fun p :
            (((((List (List (List Bool)) × ℕ) × (ℕ × ℕ)) × (List (List Bool) × List Bool)) ×
              Bool) × ℕ) × ℕ =>
          p.1.1.1.1.1.2)
        (encProd encQ encUnary) encUnary := hw.comp (fst _ _)
    have hxs : ComputableInPolyTime
        (fun q :
            ((((List (List (List Bool)) × ℕ) × (ℕ × ℕ)) × (List (List Bool) × List Bool)) ×
              Bool) × ℕ =>
          (List.range q.1.1.1.2.1).map fun i =>
            (((q.1.1.2.2.drop (q.2 * q.1.1.1.2.2)).take q.1.1.1.2.2).drop
              (i * q.1.1.1.1.2)).take q.1.1.1.1.2)
        encQ (encList encBits) :=
      mapWithInput
        (f := fun q i =>
          (((q.1.1.2.2.drop (q.2 * q.1.1.1.2.2)).take q.1.1.1.2.2).drop
            (i * q.1.1.1.1.2)).take q.1.1.1.1.2)
        (unary_range' hℓ₀)
        ((bitsTakeWithInput
          (bitsDropWithInput (hblk.comp (fst _ _)) (unary_mul.comp ((snd _ _).prod hw')))
          hw').of_enc_eq fun _ => rfl)
    have hlde := computableInPolyTime_ldeVal' htab hw (const 1) hℓ₀
      (const (BitString.enumList 1)) hpts hxs
    have hmask := bitsTakeWithInput (bitsDropWithInput hblk (unary_mul.comp (hℓ₀.prod hw))) hw
    have hbit := bitsListDot hmask hlde
    have hxor : ComputableInPolyTime (fun p : Bool × Bool => xor p.1 p.2)
        (encProd encBool encBool) encBool :=
      ComputableInPolyTime.of_finite (fun p : Bool × Bool => xor p.1 p.2)
    exact (hxor.comp (hqAcc.prod hbit)).of_enc_eq fun q => congrArg encBool (by
      unfold fpXorStep multilinearHardnessBlock; rfl)
  have hfold := foldlWith (encA := encUnary) (encB := encBool) (encL := encList encUnary)
    (step := fpXorStep) hpar hlist (const (encOut := encBool) false) hstep
    (B := fun _ => 1) (PolyBounded.of_forall_le 1 0 fun _ => by simp)
    (fun _ _ _ => by simp only [encBool_apply, List.length_singleton, le_rfl])
  exact hfold.of_enc_eq fun q => congrArg encBool (by
    change (List.range q.2).foldl (fun acc j => fpXorStep q.1 acc j) false = _
    rfl)

private theorem computableInPolyTime_fpNWBit :
    ComputableInPolyTime
      (fun p : ((((List (List (List Bool)) × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) ×
          (List (List Bool) × (List Bool × List Bool))) =>
        fpNWBit p.1.1.1.1 p.1.1.1.2 p.1.1.2.1 p.1.1.2.2 p.1.2.1 p.1.2.2 p.2.1 p.2.2.1 p.2.2.2)
      (encProd (encProd (encProd (encProd encTable encUnary) (encProd encUnary encUnary))
        (encProd encUnary encUnary)) (encProd (encList encBits) (encProd encBits encBits)))
      encBool := by
  open ComputableInPolyTime in
  let encTW := encProd encTable encUnary
  let encLN := encProd encUnary encUnary
  let encHead := encProd encTW encLN
  let encKX := encProd encUnary encUnary
  let encPZM := encProd (encList encBits) (encProd encBits encBits)
  let encIn := encProd (encProd encHead encKX) encPZM
  have hhead : ComputableInPolyTime (fun p => p.1.1) encIn encHead := (fst _ _).comp (fst _ _)
  have hk : ComputableInPolyTime (fun p => p.1.2.1) encIn encUnary :=
    (fst _ _).comp ((snd _ _).comp (fst _ _))
  have hnXor : ComputableInPolyTime (fun p => p.1.2.2) encIn encUnary :=
    (snd _ _).comp ((snd _ _).comp (fst _ _))
  have hpts : ComputableInPolyTime (fun p => p.2.1) encIn (encList encBits) :=
    (fst _ _).comp (snd _ _)
  have hz : ComputableInPolyTime (fun p => p.2.2.1) encIn encBits :=
    (fst _ _).comp ((snd _ _).comp (snd _ _))
  have hm : ComputableInPolyTime (fun p => p.2.2.2) encIn encBits :=
    (snd _ _).comp ((snd _ _).comp (snd _ _))
  have hy := bitsTakeWithInput (computableInPolyTime_restrictMask.comp (hm.prod hz)) hnXor
  have hpar := hhead.prod (hpts.prod hy)
  exact (computableInPolyTime_fpXorFold.comp (hpar.prod hk)).of_enc_eq fun p =>
    congrArg encBool (by dsimp only [fpNWBit, Function.comp_apply])

private theorem polyBounded_two_pow_min_log {α : Type} {enc : α ↪ List Bool}
    (f P : α → ℕ) (hP : ∀ q, P q ≤ (enc q).length) :
    PolyBounded (fun q => (enc q).length) (fun q => 2 ^ min (f q) (Nat.log 2 (P q))) := by
  refine (PolyBounded.self.add (.const 1)).mono fun q => ?_
  have h2 : 2 ^ min (f q) (Nat.log 2 (P q)) ≤ P q + 1 := by
    rcases Nat.eq_zero_or_pos (P q) with h0 | hpos
    · simp [h0]
    · exact ((Nat.pow_le_pow_right two_pos (min_le_right _ _)).trans
        (Nat.pow_log_le_self 2 hpos.ne')).trans (Nat.le_succ _)
  exact h2.trans (Nat.add_le_add_right (hP q) 1)

private theorem computableInPolyTime_fpNWPts {F : List Bool → List Bool}
    (hF : ComputableInPolyTime F encBits encBits) (C_ell : ℕ) :
    ComputableInPolyTime
      (fun q : List Bool × (ℕ × ℕ) =>
        (BitString.enumList (fpNWℓ C_ell q.2.1 q.2.2)).filter fun z =>
          (F (padSentinel q.1
            (BitString.enumList (fpNWℓ C_ell q.2.1 q.2.2)).length)).getD
              (BitString.lsbValue z) false)
      (encProd encBits (encProd encUnary encUnary)) (encList encBits) := by
  open ComputableInPolyTime in
  let encIn := encProd encBits (encProd encUnary encUnary)
  have hxQ : ComputableInPolyTime (fun q : List Bool × (ℕ × ℕ) => q.1) encIn encBits := fst _ _
  have hMQ : ComputableInPolyTime (fun q : List Bool × (ℕ × ℕ) => q.2.1) encIn encUnary :=
    (fst _ _).comp (snd _ _)
  have hPQ : ComputableInPolyTime (fun q : List Bool × (ℕ × ℕ) => q.2.2) encIn encUnary :=
    (snd _ _).comp (snd _ _)
  have hov := unary_add' (binary_log_two.comp (unary_to_binary.comp hMQ)) (const 1)
  have hlogP := binary_log_two.comp (unary_to_binary.comp hPQ)
  have hℓ₀ : ComputableInPolyTime (fun q : List Bool × (ℕ × ℕ) => fpNWℓ C_ell q.2.1 q.2.2)
      encIn encUnary :=
    (unary_min.comp ((unary_mul' (const C_ell) hov).prod hlogP)).of_enc_eq fun _ => rfl
  have hℓ₀_bd : PolyBounded (fun q : List Bool × (ℕ × ℕ) => (encIn q).length)
      (fun q => 2 ^ fpNWℓ C_ell q.2.1 q.2.2) :=
    polyBounded_two_pow_min_log (enc := encIn) (fun q => C_ell * (Nat.log 2 q.2.1 + 1))
      (fun q => q.2.2) fun q => by
        simp only [encIn, length_encProd, encUnary_apply, List.length_replicate]; omega
  have henumℓ := bitsEnumList_of_polyBounded hℓ₀ hℓ₀_bd
  have hpowℓ := (length encBits).comp henumℓ
  have htbl := hF.comp (computableInPolyTime_padSentinel hxQ hpowℓ)
  have htest : ComputableInPolyTime (fun p : List Bool × List Bool =>
      p.1.getD (BitString.lsbValue p.2) false) (encProd encBits encBits) encBool := by
    have hidx := bitsBoundedBinaryValueWithInput
      ((length encBool).comp (fst encBits encBits) |>.of_enc_eq fun _ => rfl)
      (bitsReverse.comp (snd encBits encBits))
    exact (bitsGetDWithInput (fst encBits encBits) hidx false).of_enc_eq fun p =>
      congrArg encBool <| by
        dsimp only [Function.comp_apply]
        rw [BitString.boundedBinaryValue_eq, ← BitString.lsbValue_eq_binaryValue_reverse]
        rcases le_or_gt p.1.length (BitString.lsbValue p.2) with hge | hlt
        · rw [min_eq_left hge, List.getD_eq_default _ _ hge, List.getD_eq_default _ _ le_rfl]
        · rw [min_eq_right hlt.le]
  exact filterWith htest htbl henumℓ

private theorem computableInPolyTime_fpNWℓ (C_ell : ℕ) :
    ComputableInPolyTime (fun q : ℕ × ℕ => fpNWℓ C_ell q.1 q.2)
      (encProd encUnary encUnary) encUnary := by
  open ComputableInPolyTime in
  have hov := unary_add' (binary_log_two.comp (unary_to_binary.comp (fst encUnary encUnary)))
    (const 1)
  have hlogP := binary_log_two.comp (unary_to_binary.comp (snd encUnary encUnary))
  exact (unary_min.comp ((unary_mul' (const C_ell) hov).prod hlogP)).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_fpNWw (C_ell : ℕ) :
    ComputableInPolyTime (fun q : ℕ × ℕ => fpNWw C_ell q.1 q.2)
      (encProd encUnary encUnary) encUnary := by
  open ComputableInPolyTime in
  exact (unary_max.comp ((const 2).prod
    (unary_add' (binary_log_two.comp (unary_to_binary.comp
      (unary_add' (computableInPolyTime_fpNWℓ C_ell) (const 2)))) (const 1)))).of_enc_eq
    fun _ => rfl

private theorem computableInPolyTime_fpNWnH (C_ell : ℕ) :
    ComputableInPolyTime (fun q : ℕ × ℕ => fpNWnH C_ell q.1 q.2)
      (encProd encUnary encUnary) encUnary := by
  open ComputableInPolyTime in
  exact (unary_add' (unary_mul' (computableInPolyTime_fpNWℓ C_ell)
    (computableInPolyTime_fpNWw C_ell)) (computableInPolyTime_fpNWw C_ell)).of_enc_eq
    fun _ => rfl

private theorem computableInPolyTime_fpNWk (C_ell : ℕ) :
    ComputableInPolyTime (fun q : ℕ × ℕ => fpNWk C_ell q.1 q.2)
      (encProd encUnary encUnary) encUnary := by
  open ComputableInPolyTime in
  have hlog12 := unary_add'
    (binary_log_two.comp (unary_to_binary.comp (unary_mul' (const 12) (fst encUnary encUnary))))
    (const 1)
  exact (unary_mul' (unary_mul' (const 1024)
    (unary_add' (computableInPolyTime_fpNWℓ C_ell) (const 1))) hlog12).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_fpNWnXor (C_ell : ℕ) :
    ComputableInPolyTime (fun q : ℕ × ℕ => fpNWnXor C_ell q.1 q.2)
      (encProd encUnary encUnary) encUnary := by
  open ComputableInPolyTime in
  exact (unary_mul' (computableInPolyTime_fpNWk C_ell)
    (computableInPolyTime_fpNWnH C_ell)).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_fpNWs (C_ell : ℕ) :
    ComputableInPolyTime (fun q : ℕ × ℕ => fpNWs C_ell q.1 q.2)
      (encProd encUnary encUnary) encUnary := by
  open ComputableInPolyTime in
  have hov := unary_add' (binary_log_two.comp (unary_to_binary.comp (fst encUnary encUnary)))
    (const 1)
  have hlogP := binary_log_two.comp (unary_to_binary.comp (snd encUnary encUnary))
  exact (unary_min.comp ((unary_add' (unary_div' (unary_mul' (const 10)
    ((unary_pow 2).comp (computableInPolyTime_fpNWnXor C_ell))) hov) (const 1)).prod
    hlogP)).of_enc_eq fun _ => rfl

private theorem polyBounded_two_pow_fpNWs (C_ell : ℕ) :
    PolyBounded (fun q : ℕ × ℕ => (encProd encUnary encUnary q).length)
      (fun q => 2 ^ fpNWs C_ell q.1 q.2) :=
  polyBounded_two_pow_min_log (enc := encProd encUnary encUnary)
    (fun q => 10 * (fpNWnXor C_ell q.1 q.2) ^ 2 / (Nat.log 2 q.1 + 1) + 1) (fun q => q.2)
    fun q => by simp only [length_encProd, encUnary_apply, List.length_replicate]; omega

private theorem computableInPolyTime_fpNWSeeds (C_ell : ℕ) :
    ComputableInPolyTime (fun q : ℕ × ℕ => BitString.enumList (fpNWs C_ell q.1 q.2))
      (encProd encUnary encUnary) (encList encBits) :=
  ComputableInPolyTime.bitsEnumList_of_polyBounded (computableInPolyTime_fpNWs C_ell)
    (polyBounded_two_pow_fpNWs C_ell)

private theorem computableInPolyTime_fpNWTab (C_ell : ℕ) :
    ComputableInPolyTime
      (fun q : ℕ × ℕ => BinaryField.fieldTable (fpNWw C_ell q.1 q.2))
      (encProd encUnary encUnary) encTable := by
  open ComputableInPolyTime in
  let encIn := encProd encUnary encUnary
  have hℓ₀ := computableInPolyTime_fpNWℓ C_ell
  have hw := computableInPolyTime_fpNWw C_ell
  have htwoW1 : ComputableInPolyTime
      (fun q : ℕ × ℕ => 2 ^ (fpNWw C_ell q.1 q.2 + 1)) encIn encUnary := by
    refine binary_to_unary_bounded
      (binary_two_pow.comp (unary_add' hw (const 1)))
      (unary_mul' (const 8) (unary_add' hℓ₀ (const 2))) fun q => ?_
    set ℓq := fpNWℓ C_ell q.1 q.2
    have h2w := (multilinearXorParams_w_bounds ℓq q.1).2.2.1
    change 2 ^ (fpNWw C_ell q.1 q.2 + 1) ≤ 8 * (ℓq + 2)
    rw [pow_succ']
    have hmul : 2 * 2 ^ (multilinearXorParams ℓq q.1).w ≤ 2 * (4 * (ℓq + 2)) :=
      Nat.mul_le_mul_left 2 h2w
    exact hmul.trans_eq (by ring)
  have hmod : ComputableInPolyTime
      (fun q : ℕ × ℕ => BinaryField.modulusBits (fpNWw C_ell q.1 q.2)) encIn encBits :=
    (computableInPolyTime_bits_unary.comp
      (computableInPolyTime_leastIrreducibleCode.comp (htwoW1.prod hw))).of_enc_eq fun q =>
      congrArg encBits (by unfold BinaryField.modulusBits; dsimp only [Function.comp_apply])
  exact (computableInPolyTime_powerMulTable.comp hmod).of_enc_eq fun q =>
    congrArg encTable (by unfold BinaryField.fieldTable; dsimp only [Function.comp_apply])

private theorem computableInPolyTime_fpNWMasks (C_ell : ℕ) :
    ComputableInPolyTime
      (fun q : ℕ × ℕ =>
        (NisanWigderson.greedyMasks (fpNWs C_ell q.1 q.2) (fpNWnXor C_ell q.1 q.2)
          (Nat.log 2 q.1 + 1)).take q.1)
      (encProd encUnary encUnary) (encList encBits) := by
  open ComputableInPolyTime in
  have hMQ := fst encUnary encUnary
  have hov := unary_add' (binary_log_two.comp (unary_to_binary.comp hMQ)) (const 1)
  exact listTakeWithInput (computableInPolyTime_greedyMasks
    (computableInPolyTime_fpNWs C_ell) (computableInPolyTime_fpNWnXor C_ell) hov
    (polyBounded_two_pow_fpNWs C_ell)) hMQ

private theorem computableInPolyTime_fpNWRow {F : List Bool → List Bool}
    (hF : ComputableInPolyTime F encBits encBits) (C_ell : ℕ) :
    ComputableInPolyTime
      (fun p : (List Bool × (ℕ × ℕ)) × List Bool => fpNWRow F C_ell p.1.1 p.1.2.1 p.1.2.2 p.2)
      (encProd (encProd encBits (encProd encUnary encUnary)) encBits) encBits := by
  open ComputableInPolyTime in
  let encQ := encProd encBits (encProd encUnary encUnary)
  let encPZ := encProd encQ encBits
  let encPZM := encProd encPZ encBits
  have hq0 : ComputableInPolyTime (fun p : ((List Bool × (ℕ × ℕ)) × List Bool) × List Bool =>
      p.1.1) encPZM encQ := (fst _ _).comp (fst _ _)
  have hMP0 : ComputableInPolyTime (fun p => p.1.1.2) encPZM (encProd encUnary encUnary) :=
    (snd _ _).comp hq0
  have hℓ₀0 := (computableInPolyTime_fpNWℓ C_ell).comp hMP0
  have hw0 := (computableInPolyTime_fpNWw C_ell).comp hMP0
  have hnH0 := (computableInPolyTime_fpNWnH C_ell).comp hMP0
  have hk0 := (computableInPolyTime_fpNWk C_ell).comp hMP0
  have hnXor0 := (computableInPolyTime_fpNWnXor C_ell).comp hMP0
  have htab0 := (computableInPolyTime_fpNWTab C_ell).comp hMP0
  have hpts0 := (computableInPolyTime_fpNWPts hF C_ell).comp hq0
  have hz0 : ComputableInPolyTime (fun p : ((List Bool × (ℕ × ℕ)) × List Bool) × List Bool =>
      p.1.2) encPZM encBits := (snd _ _).comp (fst _ _)
  have hm0 : ComputableInPolyTime (fun p : ((List Bool × (ℕ × ℕ)) × List Bool) × List Bool =>
      p.2) encPZM encBits := snd _ _
  have hbit := (computableInPolyTime_fpNWBit.comp
    ((((htab0.prod hw0).prod (hℓ₀0.prod hnH0)).prod (hk0.prod hnXor0)).prod
      (hpts0.prod (hz0.prod hm0)))).of_enc_eq fun p =>
    congrArg encBool (by dsimp only [Function.comp_apply])
  have hmasks : ComputableInPolyTime
      (fun pz : (List Bool × (ℕ × ℕ)) × List Bool =>
        (NisanWigderson.greedyMasks (fpNWs C_ell pz.1.2.1 pz.1.2.2)
          (fpNWnXor C_ell pz.1.2.1 pz.1.2.2) (Nat.log 2 pz.1.2.1 + 1)).take pz.1.2.1)
      encPZ (encList encBits) :=
    (computableInPolyTime_fpNWMasks C_ell).comp ((snd _ _).comp (fst _ _))
  exact (mapToBitsWithInput
    (f := fun pz m =>
      fpNWBit (BinaryField.fieldTable (fpNWw C_ell pz.1.2.1 pz.1.2.2))
        (fpNWw C_ell pz.1.2.1 pz.1.2.2) (fpNWℓ C_ell pz.1.2.1 pz.1.2.2)
        (fpNWnH C_ell pz.1.2.1 pz.1.2.2) (fpNWk C_ell pz.1.2.1 pz.1.2.2)
        (fpNWnXor C_ell pz.1.2.1 pz.1.2.2)
        ((BitString.enumList (fpNWℓ C_ell pz.1.2.1 pz.1.2.2)).filter fun v =>
          (F (padSentinel pz.1.1
            (BitString.enumList (fpNWℓ C_ell pz.1.2.1 pz.1.2.2)).length)).getD
              (BitString.lsbValue v) false)
        pz.2 m)
    hmasks (hbit.of_enc_eq fun p =>
      congrArg encBool (by dsimp only [Function.comp_apply]))).of_enc_eq fun p =>
    congrArg encBits (by unfold fpNWRow; dsimp only [Function.comp_apply])

private theorem computableInPolyTime_fpNWOutRaw_seeds (C_ell : ℕ) :
    ComputableInPolyTime
      (fun q : List Bool × (ℕ × ℕ) => BitString.enumList (fpNWs C_ell q.2.1 q.2.2))
      (encProd encBits (encProd encUnary encUnary)) (encList encBits) :=
  ((computableInPolyTime_fpNWSeeds C_ell).comp
    (ComputableInPolyTime.snd encBits (encProd encUnary encUnary))).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_fpNWOutRaw_map {F : List Bool → List Bool}
    (hF : ComputableInPolyTime F encBits encBits) (C_ell : ℕ) :
    ComputableInPolyTime
      (fun q : List Bool × (ℕ × ℕ) =>
        (BitString.enumList (fpNWs C_ell q.2.1 q.2.2)).map fun z =>
          fpNWRow F C_ell q.1 q.2.1 q.2.2 z)
      (encProd encBits (encProd encUnary encUnary)) (encList encBits) :=
  ComputableInPolyTime.mapWithInput
    (f := fun (q : List Bool × (ℕ × ℕ)) (z : List Bool) => fpNWRow F C_ell q.1 q.2.1 q.2.2 z)
    (computableInPolyTime_fpNWOutRaw_seeds C_ell)
    (computableInPolyTime_fpNWRow hF C_ell)

private theorem computableInPolyTime_fpNWOutRaw {F : List Bool → List Bool}
    (hF : ComputableInPolyTime F encBits encBits) (C_ell : ℕ) :
    ComputableInPolyTime
      (fun q : List Bool × (ℕ × ℕ) => fpNWOutRaw F C_ell q.1 q.2.1 q.2.2)
      (encProd encBits (encProd encUnary encUnary)) (encList encBits) :=
  (computableInPolyTime_fpNWOutRaw_map hF C_ell).of_enc_eq fun q =>
    congrArg (encList encBits) (fpNWOutRaw_eq F C_ell q.1 q.2.1 q.2.2)

private theorem fp_seed_zero_le (C_ell : ℕ) :
    10 * (multilinearXorInputLen (C_ell * (Nat.log 2 0 + 1)) 0) ^ 2 / (Nat.log 2 0 + 1) + 1 ≤
      2 ^ 25 * (C_ell + 4) ^ 6 * (Nat.log 2 0 + 1) ^ 8 := by
  have hl0 : Nat.log 2 0 = 0 := Nat.log_of_lt (by decide)
  have hl1 : Nat.log 2 1 = 0 := Nat.log_of_lt (by decide)
  have h1 : multilinearXorInputLen (C_ell * (Nat.log 2 0 + 1)) 0 ≤
      multilinearXorInputLen (C_ell * (Nat.log 2 1 + 1)) 1 := by
    dsimp only [multilinearXorInputLen, multilinearXorParams]
    rw [hl0, hl1]
    have h12 : Nat.log 2 (12 * 0) + 1 ≤ Nat.log 2 (12 * 1) + 1 :=
      Nat.add_le_add_right (Nat.log_mono_right (by decide)) 1
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h12)
  have h2 : 10 * (multilinearXorInputLen (C_ell * (Nat.log 2 1 + 1)) 1) ^ 2 /
        (Nat.log 2 1 + 1) + 1 ≤
      2 ^ 25 * (C_ell + 4) ^ 6 * (Nat.log 2 1 + 1) ^ 8 :=
    fp_seed_le_bound C_ell 1 le_rfl
  rw [hl1, Nat.zero_add, Nat.div_one, one_pow, mul_one] at h2
  rw [hl0, hl1, Nat.zero_add, mul_one] at h1
  rw [hl0, Nat.zero_add, Nat.div_one, one_pow, mul_one]
  have hpow : 10 * (multilinearXorInputLen C_ell 0) ^ 2 ≤
      10 * (multilinearXorInputLen C_ell 1) ^ 2 :=
    Nat.mul_le_mul_left 10 (Nat.pow_le_pow_left h1 2)
  exact (Nat.add_le_add_right hpow 1).trans h2

private def fpSeedNu (C_ell M : ℕ) : ℕ :=
  let a_ov := Nat.log 2 M + 1
  let nXor := multilinearXorInputLen (C_ell * a_ov) M
  10 * nXor ^ 2 / a_ov + 1

private theorem computableInPolyTime_fpSeedNu (C_ell : ℕ) :
    ComputableInPolyTime (fpSeedNu C_ell) encUnary encUnary := by
  open ComputableInPolyTime in
  have hov := unary_add' (binary_log_two.comp (unary_to_binary.comp (id' (encIn := encUnary))))
    (const 1)
  have hℓ₀ := unary_mul' (const C_ell) hov
  have hw := unary_max.comp ((const 2).prod
    (unary_add' (binary_log_two.comp (unary_to_binary.comp (unary_add' hℓ₀ (const 2))))
      (const 1)))
  have hnH := unary_add' (unary_mul' hℓ₀ hw) hw
  have hlog12 := unary_add'
    (binary_log_two.comp (unary_to_binary.comp (unary_mul' (const 12) (id' (encIn := encUnary)))))
    (const 1)
  have hk := unary_mul' (unary_mul' (const 1024) (unary_add' hℓ₀ (const 1))) hlog12
  have hnXor := unary_mul' hk hnH
  exact (unary_add' (unary_div' (unary_mul' (const 10) ((unary_pow 2).comp hnXor)) hov)
    (const 1)).of_enc_eq fun _ => rfl

private theorem fpNWOutRaw_fools_and_eq
    {F : List Bool → List Bool} {d₀ C_ell : ℕ}
    (W : ℕ → ℕ) :
    ∀ M : ℕ, 1 ≤ M →
      let ℓ₀ := C_ell * (Nat.log 2 M + 1)
      let nXor := multilinearXorInputLen ℓ₀ M
      let a_ov := Nat.log 2 M + 1
      let ℓ_seed := 10 * nXor ^ 2 / a_ov + 1
      ℓ_seed ≤ 2 ^ 25 * (C_ell + 4) ^ 6 * (Nat.log 2 M + 1) ^ 8 ∧
      ∃ D : NisanWigderson.Design ℓ_seed nXor a_ov M,
        (∀ (y : List Bool) (hy : y.length = 2 ^ ℓ₀),
          (∀ C : Circuit Threshold.signature (Nat.log 2 y.length) 1,
            C.depth ≤ d₀ + 18 →
            C.Computes Threshold.interpretation (single (ttSlice F y)) →
            2 ^ 36 * (ℓ₀ + 2) ^ 6 * (M + 2) ^ 2 *
              (W M + M * (Nat.log 2 M + 2) * 2 ^ a_ov + 2) < C.totalFanIn) →
          ∀ T : Circuit Threshold.signature M 1,
            T.depth ≤ d₀ → T.totalFanIn ≤ W M →
            (NisanWigderson.generator D
              (multilinearXorFun (fun i => ttSlice F y fun j =>
                i (Fin.cast (by rw [hy, Nat.log_pow Nat.one_lt_two]) j)) M)).advantage
              (fun u => PMF.pure (T.eval Threshold.interpretation u 0)) < 1 / 6) ∧
        (∀ x : List Bool, ∀ hx : x.length + 1 ≤ 2 ^ ℓ₀,
          let y := padSentinel x (2 ^ ℓ₀)
          fpNWOutRaw F C_ell x M (2 ^ ℓ_seed) = (BitString.enumList ℓ_seed).map fun z =>
            List.ofFn (NisanWigderson.generator D
              (multilinearXorFun (fun i => ttSlice F y fun j =>
                i (Fin.cast (by rw [length_padSentinel hx, Nat.log_pow Nat.one_lt_two]) j)) M)
              (BitString.ofList ℓ_seed z))) := by
  intro M hM1
  set ℓ₀ := C_ell * (Nat.log 2 M + 1)
  set nXor := multilinearXorInputLen ℓ₀ M
  set a_ov := Nat.log 2 M + 1
  set ℓ_seed := 10 * nXor ^ 2 / a_ov + 1
  have ⟨hℓ_le, hlt, h10, hmasks⟩ := fp_design_params_ok C_ell M
  let D : NisanWigderson.Design ℓ_seed nXor a_ov M :=
    NisanWigderson.Design.greedy ℓ_seed nXor a_ov M hmasks
  refine ⟨fp_seed_le_bound C_ell M hM1, D, fun y hy hhard T hTd hTW => ?_,
    fun x hx => ?_⟩
  · by_contra hadv
    have hge := not_lt.1 hadv
    let hlog : Nat.log 2 y.length = ℓ₀ := by rw [hy, Nat.log_pow Nat.one_lt_two]
    let f : BooleanFunction ℓ₀ := fun i => ttSlice F y fun j => i (Fin.cast hlog j)
    obtain ⟨C, hC_comp, hC_d, hC_w⟩ := exists_thrCircuit_of_nw_distinguisher_multilinearXor
      hM1 f D T hTd hTW hge
    let C' : Circuit Threshold.signature (Nat.log 2 y.length) 1 :=
      C.comp (Circuit.wiring Threshold.signature fun i => Fin.cast hlog.symm i)
    have hC'_comp : C'.Computes Threshold.interpretation (single (ttSlice F y)) := by
      intro u; funext j
      obtain rfl : j = 0 := Subsingleton.elim j 0
      simp only [C', Circuit.eval_comp, Circuit.eval_wiring]
      rw [Circuit.computes_single_iff.mp hC_comp]
      dsimp only [single, f, ttSlice_apply]
      have harg : (fun j => (u ∘ fun i => Fin.cast hlog.symm i) (Fin.cast hlog j)) = u :=
        funext fun k => by simp only [Function.comp_apply, Fin.cast_cast, Fin.cast_refl, id_eq]
      rw [harg]
    have hC'_d : C'.depth ≤ d₀ + 18 := by
      have := Circuit.depth_comp_le C
        (Circuit.wiring Threshold.signature fun i => Fin.cast hlog.symm i)
      dsimp only [C'] at ⊢
      rw [Circuit.depth_wiring] at this
      omega
    have hC'_w : C'.totalFanIn = C.totalFanIn := by
      dsimp only [C', Circuit.totalFanIn]
      rw [Circuit.cost_program_comp, Circuit.cost_program_wiring, zero_add]
    have hlb := hhard C' hC'_d hC'_comp
    rw [hC'_w] at hlb
    have h2 := hlb.trans_le hC_w
    have h2' : 2 ^ 36 * (ℓ₀ + 2) ^ 6 * (M + 2) ^ 2 *
        (W M + M * (Nat.log 2 M + 2) * 2 ^ a_ov + 2) <
      2 ^ 36 * (ℓ₀ + 2) ^ 6 * (M + 2) ^ 2 *
        (W M + M * (a_ov + 1) * 2 ^ a_ov + 2) := h2
    have ha_eq : a_ov + 1 = Nat.log 2 M + 2 := rfl
    rw [ha_eq] at h2'
    exact lt_irrefl _ h2'
  · set y := padSentinel x (2 ^ ℓ₀)
    have hy : y.length = 2 ^ ℓ₀ := length_padSentinel hx
    have hlog_y : Nat.log 2 y.length = ℓ₀ := by rw [hy, Nat.log_pow Nat.one_lt_two]
    let gL : List Bool → Bool := fun u => (F y).getD (BitString.lsbValue u) false
    let L_y : Language Bool := {u | gL u = true}
    have hgL : ∀ u, u ∈ L_y ↔ gL u = true := fun _ => Iff.rfl
    have hprog_eq : ∀ u : BitString nXor,
        (List.range (multilinearXorParams ℓ₀ M).k).foldl (fun acc j =>
          xor acc (multilinearHardnessBlock (BinaryField.fieldTable (multilinearXorParams ℓ₀ M).w)
            (multilinearXorParams ℓ₀ M).w ℓ₀
            ((BitString.enumList ℓ₀).filter fun v => gL (v.take ℓ₀))
            (((List.ofFn u).drop (j * (multilinearXorParams ℓ₀ M).nH)).take
              (multilinearXorParams ℓ₀ M).nH))) false =
          multilinearXorFun (fun i => ttSlice F y fun j => i (Fin.cast hlog_y j)) M u := by
      intro u
      have h1 := multilinearXorProgram_eq hgL ℓ₀ M u
      have hslice : L_y.slice ℓ₀ = fun i => ttSlice F y fun j => i (Fin.cast hlog_y j) := by
        funext i
        rw [Bool.eq_iff_iff, Language.slice_eq_true_iff]
        change gL (List.ofFn i) = true ↔ ttSlice F y (fun j => i (Fin.cast hlog_y j)) = true
        have hev : (BitString.equivFin ℓ₀ i).val =
            (BitString.equivFin (Nat.log 2 y.length) fun j => i (Fin.cast hlog_y j)).val := by
          have hlist : List.ofFn i = List.ofFn (fun j => i (Fin.cast hlog_y j)) :=
            List.ext_getElem (by rw [List.length_ofFn, List.length_ofFn, hlog_y])
              fun j hj _ => by simp only [List.getElem_ofFn, Fin.cast_mk]
          rw [← BitString.lsbValue_ofFn, ← BitString.lsbValue_ofFn, hlist]
        simp only [gL, ttSlice_apply, BitString.lsbValue_ofFn, hev]
      simpa only [multilinearXorProgram, hslice] using h1
    have hℓeq : fpNWℓ C_ell M (2 ^ ℓ_seed) = ℓ₀ := by
      dsimp only [fpNWℓ]; rw [Nat.log_pow Nat.one_lt_two]; exact min_eq_left hℓ_le
    have hweq : fpNWw C_ell M (2 ^ ℓ_seed) = (multilinearXorParams ℓ₀ M).w := by
      dsimp only [fpNWw, multilinearXorParams]; rw [hℓeq]
    have hnHeq : fpNWnH C_ell M (2 ^ ℓ_seed) = (multilinearXorParams ℓ₀ M).nH := by
      dsimp only [fpNWnH]; rw [hℓeq, hweq]; rfl
    have hkeq : fpNWk C_ell M (2 ^ ℓ_seed) = (multilinearXorParams ℓ₀ M).k := by
      dsimp only [fpNWk, multilinearXorParams]; rw [hℓeq]
    have hnXoreq : fpNWnXor C_ell M (2 ^ ℓ_seed) = nXor := by
      dsimp only [fpNWnXor, nXor, multilinearXorInputLen]; rw [hkeq, hnHeq]; rfl
    have hseq : fpNWs C_ell M (2 ^ ℓ_seed) = ℓ_seed := by
      dsimp only [fpNWs, ℓ_seed]
      rw [hnXoreq, Nat.log_pow Nat.one_lt_two]
      exact min_eq_left le_rfl
    unfold fpNWOutRaw fpNWRow fpNWBit
    dsimp only
    rw [hℓeq, hweq, hnHeq, hkeq, hnXoreq, hseq, BitString.length_enumList]
    refine List.map_congr_left fun z hz => ?_
    have hfilt : (BitString.enumList ℓ₀).filter (fun v => (F y).getD (BitString.lsbValue v) false) =
        (BitString.enumList ℓ₀).filter (fun v => gL (v.take ℓ₀)) :=
      List.filter_congr fun v hv => by
        rw [List.take_of_length_le (BitString.mem_enumList.1 hv).le]
    change NisanWigderson.listGenerator (fun u =>
        (List.range (multilinearXorParams ℓ₀ M).k).foldl (fun acc j =>
          xor acc (multilinearHardnessBlock (BinaryField.fieldTable (multilinearXorParams ℓ₀ M).w)
            (multilinearXorParams ℓ₀ M).w ℓ₀
            ((BitString.enumList ℓ₀).filter fun v => (F y).getD (BitString.lsbValue v) false)
            ((u.drop (j * (multilinearXorParams ℓ₀ M).nH)).take
              (multilinearXorParams ℓ₀ M).nH))) false)
        nXor ((NisanWigderson.greedyMasks ℓ_seed nXor a_ov).take M) z = _
    have hz_len : z.length = ℓ_seed := BitString.mem_enumList.1 hz
    conv_lhs => arg 4; rw [← BitString.ofFn_ofList hz_len]
    rw [NisanWigderson.listGenerator_take_greedyMasks hmasks]
    refine congrArg (fun fn => List.ofFn (NisanWigderson.generator
      (NisanWigderson.Design.greedy ℓ_seed nXor a_ov M hmasks) fn
      (BitString.ofList ℓ_seed z))) (funext fun u => ?_)
    rw [hfilt]
    exact hprog_eq u

/-- **Per-instance black-box NW `TC⁰`-PRG from an `FP` multi-output source**:
for any `F ∈ FP` (`ComputableInPolyTime F encBits encBits`), depth `d₀`, blowup `C_ell`, and wire
budget `W`, builds a deterministic `ComputableInO` generator enumerating `NisanWigderson.generator`
outputs on `multilinearXorFun (ttSlice F y) M` (`y = padSentinel x (2 ^ ℓ₀)`,
`ℓ₀ = C_ell * (⌊log₂ M⌋ + 1)`) in time and space `O(2 ^ (c * (⌊log₂ M⌋ + 1) ^ 8) * |x| ^ c)` with
seed length `ℓ_seed = 10 * nXor ^ 2 / a_ov + 1 ≤ 2 ^ 25 * (C_ell + 4) ^ 6 * (⌊log₂ M⌋ + 1) ^ 8`.
For any individual `y` of length `2 ^ ℓ₀` whose truth table `ttSlice F y` requires more than
`2 ^ 36 * (ℓ₀ + 2) ^ 6 * (M + 2) ^ 2 * (W M + M * (⌊log₂ M⌋ + 2) * 2 ^ a_ov + 2)` wires at
depth `≤ d₀ + 18`, black-box NW reconstruction (`TC0NWReconstruction`) guarantees `< 1 / 6`
advantage against every depth-`≤ d₀`, `W M`-wire threshold circuit (non-uniform hardness,
black-box NW reconstruction; cf. [ChenTell2019]). -/
theorem exists_quasipolyTargetedTC0PRG_of_instanceWise_tc0_hard
    {F : List Bool → List Bool} (hF : ComputableInPolyTime F encBits encBits)
    {d₀ C_ell : ℕ} (W : ℕ → ℕ) :
    ∃ (G_out : List Bool × ℕ → List (List Bool)) (K c : ℕ),
      (∀ M : ℕ, 1 ≤ M →
        let ℓ₀ := C_ell * (Nat.log 2 M + 1)
        let nXor := multilinearXorInputLen ℓ₀ M
        let a_ov := Nat.log 2 M + 1
        let ℓ_seed := 10 * nXor ^ 2 / a_ov + 1
        ℓ_seed ≤ 2 ^ 25 * (C_ell + 4) ^ 6 * (Nat.log 2 M + 1) ^ 8 ∧
        ∃ D : NisanWigderson.Design ℓ_seed nXor a_ov M,
          (∀ (y : List Bool) (hy : y.length = 2 ^ ℓ₀),
            (∀ C : Circuit Threshold.signature (Nat.log 2 y.length) 1,
              C.depth ≤ d₀ + 18 →
              C.Computes Threshold.interpretation (single (ttSlice F y)) →
              2 ^ 36 * (ℓ₀ + 2) ^ 6 * (M + 2) ^ 2 *
                (W M + M * (Nat.log 2 M + 2) * 2 ^ a_ov + 2) < C.totalFanIn) →
            ∀ T : Circuit Threshold.signature M 1,
              T.depth ≤ d₀ → T.totalFanIn ≤ W M →
              (NisanWigderson.generator D
                (multilinearXorFun (fun i => ttSlice F y fun j =>
                  i (Fin.cast (by rw [hy, Nat.log_pow Nat.one_lt_two]) j)) M)).advantage
                (fun u => PMF.pure (T.eval Threshold.interpretation u 0)) < 1 / 6) ∧
          (∀ x : List Bool, ∀ hx : x.length + 1 ≤ 2 ^ ℓ₀,
            let y := padSentinel x (2 ^ ℓ₀)
            G_out (x, M) = (BitString.enumList ℓ_seed).map fun z =>
              List.ofFn (NisanWigderson.generator D
                (multilinearXorFun (fun i => ttSlice F y fun j =>
                  i (Fin.cast (by rw [length_padSentinel hx, Nat.log_pow Nat.one_lt_two]) j)) M)
                (BitString.ofList ℓ_seed z)))) ∧
      ComputableInO G_out (encProd encBits encUnary) (encList encBits)
        (fun p => K * 2 ^ (c * (Nat.log 2 p.2 + 1) ^ 8) * (p.1.length + 1) ^ c + K)
        (fun p => K * 2 ^ (c * (Nat.log 2 p.2 + 1) ^ 8) * (p.1.length + 1) ^ c + K) := by
  let ν : List Bool × ℕ → ℕ := fun p => fpSeedNu C_ell p.2
  let G_out : List Bool × ℕ → List (List Bool) := fun p =>
    fpNWOutRaw F C_ell p.1 p.2 (2 ^ ν p)
  have hν_pt : ComputableInPolyTime ν (encProd encBits encUnary) encUnary :=
    (computableInPolyTime_fpSeedNu C_ell).comp (ComputableInPolyTime.snd encBits encUnary)
  have hraw_pt : ComputableInPolyTime
      (fun q : (List Bool × ℕ) × ℕ => fpNWOutRaw F C_ell q.1.1 q.1.2 q.2)
      (encProd (encProd encBits encUnary) encUnary) (encList encBits) :=
    ((computableInPolyTime_fpNWOutRaw hF C_ell).comp
      (((ComputableInPolyTime.fst encBits encUnary).comp (ComputableInPolyTime.fst _ _)).prod
        (((ComputableInPolyTime.snd encBits encUnary).comp (ComputableInPolyTime.fst _ _)).prod
          (ComputableInPolyTime.snd _ _)))).of_enc_eq
      fun _ => rfl
  obtain ⟨C₁, D₁, hO_raw⟩ := ComputableInPolyTime.exists_computableInO_pad hraw_pt hν_pt
  let c := D₁ * (2 ^ 25 * (C_ell + 4) ^ 6) + 4 * D₁ + 1
  refine ⟨G_out, C₁ * 4 ^ D₁ + C₁, c, fpNWOutRaw_fools_and_eq W, ?_⟩
  · refine hO_raw.mono_le (fun p => ?_) (fun p => ?_)
    all_goals
      set M := p.2
      set x := p.1
      have hlen_p : (encProd encBits encUnary p).length + 1 ≤
          4 * 2 ^ (Nat.log 2 M + 1) ^ 8 * (x.length + 1) := by
        have hm : M < 2 ^ (Nat.log 2 M + 1) := Nat.lt_pow_succ_log_self Nat.one_lt_two M
        have hpow : 2 ^ (Nat.log 2 M + 1) ≤ 2 ^ (Nat.log 2 M + 1) ^ 8 :=
          Nat.pow_le_pow_right two_pos (Nat.le_self_pow (by decide) _)
        rw [length_encProd, encBits_apply, encUnary_apply, List.length_replicate]
        nlinarith
      have hp_pow : ((encProd encBits encUnary p).length + 1) ^ D₁ ≤
          4 ^ D₁ * 2 ^ (D₁ * (Nat.log 2 M + 1) ^ 8) * (x.length + 1) ^ D₁ := by
        calc ((encProd encBits encUnary p).length + 1) ^ D₁
            ≤ (4 * 2 ^ (Nat.log 2 M + 1) ^ 8 * (x.length + 1)) ^ D₁ :=
              Nat.pow_le_pow_left hlen_p D₁
          _ = 4 ^ D₁ * (2 ^ (Nat.log 2 M + 1) ^ 8) ^ D₁ * (x.length + 1) ^ D₁ := by
              rw [mul_pow, mul_pow]
          _ = 4 ^ D₁ * 2 ^ (D₁ * (Nat.log 2 M + 1) ^ 8) * (x.length + 1) ^ D₁ := by
              rw [← pow_mul, mul_comm _ D₁]
      have hν_le : ν p ≤ 2 ^ 25 * (C_ell + 4) ^ 6 * (Nat.log 2 M + 1) ^ 8 := by
        rcases Nat.eq_zero_or_pos M with hM0 | hM1
        · have hp2 : p.2 = 0 := hM0
          dsimp only [ν]
          rw [hp2, hM0]
          exact fp_seed_zero_le C_ell
        · exact fp_seed_le_bound C_ell M hM1
      have hhexp : D₁ * ν p + D₁ * (Nat.log 2 M + 1) ^ 8 ≤ c * (Nat.log 2 M + 1) ^ 8 := by
        have h1 : D₁ * ν p ≤ D₁ * (2 ^ 25 * (C_ell + 4) ^ 6) * (Nat.log 2 M + 1) ^ 8 := by
          have := Nat.mul_le_mul_left D₁ hν_le
          linarith [this]
        dsimp only [c]
        have : 1 ≤ (Nat.log 2 M + 1) ^ 8 := Nat.one_le_pow _ _ (Nat.succ_pos _)
        nlinarith
      have hcD : (x.length + 1) ^ D₁ ≤ (x.length + 1) ^ c :=
        Nat.pow_le_pow_right (Nat.succ_pos _) (by dsimp only [c]; omega)
      have hpow2 : 2 ^ (D₁ * ν p + D₁ * (Nat.log 2 M + 1) ^ 8) ≤
          2 ^ (c * (Nat.log 2 M + 1) ^ 8) := Nat.pow_le_pow_right two_pos hhexp
      calc C₁ * 2 ^ (D₁ * ν p) * ((encProd encBits encUnary p).length + 1) ^ D₁
          ≤ C₁ * 2 ^ (D₁ * ν p) *
              (4 ^ D₁ * 2 ^ (D₁ * (Nat.log 2 M + 1) ^ 8) * (x.length + 1) ^ D₁) :=
            Nat.mul_le_mul_left _ hp_pow
        _ = (C₁ * 4 ^ D₁) * 2 ^ (D₁ * ν p + D₁ * (Nat.log 2 M + 1) ^ 8) *
              (x.length + 1) ^ D₁ := by rw [pow_add]; ring
        _ ≤ (C₁ * 4 ^ D₁) * 2 ^ (c * (Nat.log 2 M + 1) ^ 8) * (x.length + 1) ^ c := by
            exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hpow2) hcD
        _ ≤ (C₁ * 4 ^ D₁ + C₁) * 2 ^ (c * (Nat.log 2 M + 1) ^ 8) * (x.length + 1) ^ c +
              (C₁ * 4 ^ D₁ + C₁) := by
            have hC1le : C₁ * 4 ^ D₁ ≤ C₁ * 4 ^ D₁ + C₁ := Nat.le_add_right _ _
            exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hC1le)).trans
              (Nat.le_add_right _ _)

private theorem polylog_seven_lt_two_pow_three {K : ℕ} :
    ∃ L₀ : ℕ, 40 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L → K * (L + 3) ^ 7 < 2 ^ (3 * L) := by
  have h40 : ∀ n : ℕ, 40 ≤ n → (n + 3) ^ 7 < 2 ^ (2 * n) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => decide
    | succ m hm ih =>
      have hmul : (m + 4) * 43 ≤ 44 * (m + 3) := by omega
      have h44 : 44 ^ 7 < 4 * 43 ^ 7 := by decide
      have hpow : (m + 4) ^ 7 * 43 ^ 7 ≤ 44 ^ 7 * (m + 3) ^ 7 := by
        rw [← mul_pow, ← mul_pow]
        exact Nat.pow_le_pow_left hmul 7
      have h4m : (m + 4) ^ 7 * 43 ^ 7 < (4 * (m + 3) ^ 7) * 43 ^ 7 := by
        calc (m + 4) ^ 7 * 43 ^ 7 ≤ 44 ^ 7 * (m + 3) ^ 7 := hpow
          _ < (4 * 43 ^ 7) * (m + 3) ^ 7 := Nat.mul_lt_mul_of_pos_right h44 (by positivity)
          _ = (4 * (m + 3) ^ 7) * 43 ^ 7 := by ring
      have hlt4 : (m + 4) ^ 7 < 4 * (m + 3) ^ 7 :=
        Nat.lt_of_mul_lt_mul_right h4m
      rw [show 2 * (m + 1) = 2 * m + 2 by omega, pow_add, show 2 ^ 2 = 4 by decide]
      linarith
  have hL_pow : ∀ n : ℕ, n + 1 ≤ 2 ^ n := by
    intro n
    induction n with
    | zero => decide
    | succ m ihm =>
      have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      rw [pow_succ']; omega
  refine ⟨max 40 (K + 1), le_max_left _ _, fun L hL => ?_⟩
  have hKL : K < 2 ^ L := by
    have h1 : K + 1 ≤ L + 1 := by omega
    exact (Nat.lt_of_succ_le (h1.trans (hL_pow L)))
  have h7 := h40 L ((le_max_left _ _).trans hL)
  rw [show 3 * L = L + 2 * L by omega, pow_add]
  calc K * (L + 3) ^ 7 ≤ 2 ^ L * (L + 3) ^ 7 := Nat.mul_le_mul_right _ hKL.le
    _ < 2 ^ L * 2 ^ (2 * L) := Nat.mul_lt_mul_of_pos_left h7 (by positivity)

private theorem computableInPolyTime_fpSeedDecRaw {α : Type} {enc : α ↪ List Bool}
    {F : List Bool → List Bool} (hF : ComputableInPolyTime F encBits encBits)
    (C_ell : ℕ) {M_fn : α → ℕ} (hM : ComputableInPolyTime M_fn enc encUnary)
    (p : Polynomial ℕ) {V : α × List Bool → Bool}
    (hV : ComputableInPolyTime V (encProd enc encBits) encBool) :
    ComputableInPolyTime (fun q : α × ℕ =>
      decide ((fpNWOutRaw F C_ell (enc q.1) (M_fn q.1) q.2).length ≤ 2 *
        ((fpNWOutRaw F C_ell (enc q.1) (M_fn q.1) q.2).filter fun r =>
          V (q.1, r.take (p.eval (enc q.1).length))).length))
      (encProd enc encUnary) encBool := by
  open ComputableInPolyTime in
  have houts : ComputableInPolyTime
      (fun q : α × ℕ => fpNWOutRaw F C_ell (enc q.1) (M_fn q.1) q.2)
      (encProd enc encUnary) (encList encBits) :=
    ((computableInPolyTime_fpNWOutRaw hF C_ell).comp
      (((encoding_comp (id' (encIn := enc))).comp (fst enc encUnary)).prod
        ((hM.comp (fst enc encUnary)).prod (snd enc encUnary)))).of_enc_eq fun _ => rfl
  have hplen : ComputableInPolyTime (fun q : α × ℕ => p.eval (enc q.1).length)
      (encProd enc encUnary) encUnary :=
    (unary_eval p).comp ((encoding_length enc).comp (fst enc encUnary))
  have htest : ComputableInPolyTime
      (fun s : (α × ℕ) × List Bool => V (s.1.1, s.2.take (p.eval (enc s.1.1).length)))
      (encProd (encProd enc encUnary) encBits) encBool :=
    hV.comp (((fst _ _).comp (fst _ _)).prod
      (bitsTakeWithInput (snd _ _) (hplen.comp (fst _ _))))
  have hcnt := (length encBits).comp (filterWith htest (id' (encIn := encProd enc encUnary)) houts)
  exact unary_le' ((length encBits).comp houts) (unary_mul' (const 2) hcnt)

private theorem fpSeedDecRaw_wire_lb
    {F : List Bool → List Bool}
    (hhard : ∀ d : ℕ, ∃ (ε : ℝ) (y₀ : ℕ), 0 < ε ∧
      ∀ y : List Bool, y₀ ≤ y.length →
        ∀ C : Circuit Threshold.signature (Nat.log 2 y.length) 1,
          C.depth ≤ d → C.Computes Threshold.interpretation (single (ttSlice F y)) →
          (2 : ℝ) ^ (ε * (Nat.log 2 y.length : ℝ)) ≤ (C.totalFanIn : ℝ))
    (d_U : ℕ) :
    ∃ C_ell M₀ : ℕ, 1 ≤ C_ell ∧ 1 ≤ M₀ ∧
      ∀ (M : ℕ) (y : List Bool), M₀ ≤ M →
        y.length = 2 ^ (C_ell * (Nat.log 2 M + 1)) →
        ∀ C : Circuit Threshold.signature (Nat.log 2 y.length) 1,
          C.depth ≤ d_U + 18 →
          C.Computes Threshold.interpretation (single (ttSlice F y)) →
          2 ^ 36 * (C_ell * (Nat.log 2 M + 1) + 2) ^ 6 * (M + 2) ^ 2 *
            (M + M * (Nat.log 2 M + 2) * 2 ^ (Nat.log 2 M + 1) + 2) < C.totalFanIn := by
  obtain ⟨ε, y₀, hε, hhard_d⟩ := hhard (d_U + 18)
  let C_ell : ℕ := max 1 (Nat.ceil (7 / ε) + 1)
  have hCell1 : 1 ≤ C_ell := le_max_left _ _
  have h7_le : (7 : ℝ) ≤ ε * (C_ell : ℝ) := by
    have h1 : 7 / ε ≤ (C_ell : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_succ _).trans (le_max_right 1 _))
    exact (div_le_iff₀ hε).1 h1 |>.trans_eq (mul_comm _ _)
  let K_w : ℕ := 9 * 2 ^ 36 * (C_ell + 2) ^ 6 + 1
  obtain ⟨L₀, _, hL₀⟩ := polylog_seven_lt_two_pow_three (K := K_w)
  let M₀ : ℕ := max 4 (max y₀ (2 ^ L₀))
  refine ⟨C_ell, M₀, hCell1, by omega, fun M y hMM₀ hy C hCd hCc => ?_⟩
  set L := Nat.log 2 M + 1
  have hM4 : 4 ≤ M := (le_max_left _ _).trans hMM₀
  have hML₀ : 2 ^ L₀ ≤ M := (le_max_right _ _).trans ((le_max_right _ _).trans hMM₀)
  have hL_ge : L₀ ≤ L := by
    have := (Nat.le_log_iff_pow_le Nat.one_lt_two (by omega)).2 hML₀
    dsimp only [L]; omega
  have hy₀_le : y₀ ≤ y.length := by
    have hy₀M : y₀ ≤ M := (le_max_left y₀ (2 ^ L₀)).trans ((le_max_right 4 _).trans hMM₀)
    have hm_lt₀ : M < 2 ^ L := Nat.lt_pow_succ_log_self Nat.one_lt_two M
    have h2L_le : 2 ^ L ≤ 2 ^ (C_ell * L) :=
      Nat.pow_le_pow_right two_pos (Nat.le_mul_of_pos_left L hCell1)
    omega
  have hlog_y : Nat.log 2 y.length = C_ell * L := by rw [hy, Nat.log_pow Nat.one_lt_two]
  have hlb_real := hhard_d y hy₀_le C hCd hCc
  have h2_7 : 2 ^ (7 * L) ≤ C.totalFanIn := by
    have h7R : ((7 * L : ℕ) : ℝ) ≤ ε * (Nat.log 2 y.length : ℝ) := by
      rw [hlog_y]; push_cast
      calc (7 : ℝ) * (L : ℝ) ≤ (ε * (C_ell : ℝ)) * (L : ℝ) :=
            mul_le_mul_of_nonneg_right h7_le (Nat.cast_nonneg _)
        _ = ε * ((C_ell : ℝ) * (L : ℝ)) := by ring
    have hpowR : ((2 ^ (7 * L) : ℕ) : ℝ) ≤ (C.totalFanIn : ℝ) := by
      calc ((2 ^ (7 * L) : ℕ) : ℝ) = (2 : ℝ) ^ ((7 * L : ℕ) : ℝ) := by norm_cast
        _ ≤ (2 : ℝ) ^ (ε * (Nat.log 2 y.length : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) h7R
        _ ≤ (C.totalFanIn : ℝ) := hlb_real
    exact_mod_cast hpowR
  have hm_lt : M < 2 ^ L := Nat.lt_pow_succ_log_self Nat.one_lt_two M
  have h2L4 : 4 ≤ 2 ^ L := by omega
  have hM2_sq : (M + 2) ^ 2 ≤ 9 * 2 ^ (2 * L) := by
    have h1 : M + 2 ≤ 3 * 2 ^ L := by omega
    calc (M + 2) ^ 2 ≤ (3 * 2 ^ L) ^ 2 := Nat.pow_le_pow_left h1 2
      _ = 9 * 2 ^ (2 * L) := by rw [mul_pow, ← pow_mul, mul_comm L 2]; norm_num
  have hinner : M + M * (Nat.log 2 M + 2) * 2 ^ L + 2 ≤ (L + 3) * 2 ^ (2 * L) := by
    have h1 : M * (L + 1) * 2 ^ L ≤ 2 ^ L * (L + 1) * 2 ^ L :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hm_lt.le)
    have h2 : M + 2 ≤ 2 * 2 ^ (2 * L) := by
      have : 2 ^ L ≤ 2 ^ (2 * L) := Nat.pow_le_pow_right two_pos (by omega)
      nlinarith
    have heq : 2 ^ L * (L + 1) * 2 ^ L = (L + 1) * 2 ^ (2 * L) := by
      rw [mul_assoc, mul_comm (L + 1), ← mul_assoc, ← pow_add, ← two_mul, mul_comm]
    dsimp only [L] at h1 heq ⊢
    linarith
  have hℓ_le : C_ell * L + 2 ≤ (C_ell + 2) * (L + 3) := by nlinarith
  have hRHS_bd : 2 ^ 36 * (C_ell * L + 2) ^ 6 * (M + 2) ^ 2 *
        (M + M * (Nat.log 2 M + 2) * 2 ^ L + 2) ≤
      9 * 2 ^ 36 * (C_ell + 2) ^ 6 * (L + 3) ^ 7 * 2 ^ (4 * L) := by
    calc 2 ^ 36 * (C_ell * L + 2) ^ 6 * (M + 2) ^ 2 *
          (M + M * (Nat.log 2 M + 2) * 2 ^ L + 2)
        ≤ 2 ^ 36 * ((C_ell + 2) * (L + 3)) ^ 6 * (9 * 2 ^ (2 * L)) *
            ((L + 3) * 2 ^ (2 * L)) := by
          gcongr
      _ = 9 * 2 ^ 36 * (C_ell + 2) ^ 6 * (L + 3) ^ 7 * (2 ^ (2 * L) * 2 ^ (2 * L)) := by
          rw [mul_pow]; ring
      _ = 9 * 2 ^ 36 * (C_ell + 2) ^ 6 * (L + 3) ^ 7 * 2 ^ (4 * L) := by
          rw [← pow_add, show 2 * L + 2 * L = 4 * L by omega]
  have hKL : 9 * 2 ^ 36 * (C_ell + 2) ^ 6 * (L + 3) ^ 7 < 2 ^ (3 * L) := by
    have := hL₀ L hL_ge
    have : 9 * 2 ^ 36 * (C_ell + 2) ^ 6 ≤ K_w := by dsimp only [K_w]; omega
    exact (Nat.mul_le_mul_right _ this).trans_lt (hL₀ L hL_ge)
  have hlt_7 : 9 * 2 ^ 36 * (C_ell + 2) ^ 6 * (L + 3) ^ 7 * 2 ^ (4 * L) < 2 ^ (7 * L) := by
    rw [show 7 * L = 3 * L + 4 * L by omega, pow_add]
    exact Nat.mul_lt_mul_of_pos_right hKL (by positivity)
  exact (hRHS_bd.trans_lt hlt_7).trans_le h2_7

private theorem generator_majority_correct
    {α : Type} {enc : α ↪ List Bool} {p : Polynomial ℕ} {V : α × List Bool → Bool}
    {x : α} {M ℓ_seed : ℕ} (hmM : p.eval (enc x).length ≤ M)
    (T : Circuit Threshold.signature M 1)
    (hTeval_V : ∀ r : BitString M,
      T.eval Threshold.interpretation r 0 = V (x, (List.ofFn r).take (p.eval (enc x).length)))
    (G : BitString ℓ_seed → BitString M) (outs : List (List Bool))
    (hG_eq : outs = (BitString.enumList ℓ_seed).map fun z =>
      List.ofFn (G (BitString.ofList ℓ_seed z)))
    (hadv : |((#{z : BitString ℓ_seed | T.eval Threshold.interpretation (G z) 0 = true} : ℝ) /
        (2 : ℝ) ^ ℓ_seed) -
      ((#{y : BitString M | T.eval Threshold.interpretation y 0 = true} : ℝ) /
        (2 : ℝ) ^ M)| < 1 / 6)
    {ans : Bool} (hans : BoundedErrorAt enc p V x ans) :
    decide (outs.length ≤ 2 * (outs.filter fun r =>
      V (x, r.take (p.eval (enc x).length))).length) = ans := by
  set m := p.eval (enc x).length
  have hcard_gen :
      (outs.filter fun r => V (x, r.take m)).length =
      #{z : BitString ℓ_seed | T.eval Threshold.interpretation (G z) 0 = true} := by
    rw [hG_eq, ← List.countP_eq_length_filter, List.countP_map]
    have hpred : (fun z => (fun r => V (x, r.take m)) (List.ofFn (G (BitString.ofList ℓ_seed z)))) =
        fun z => T.eval Threshold.interpretation (G (BitString.ofList ℓ_seed z)) 0 :=
      funext fun z => (hTeval_V _).symm
    change (BitString.enumList ℓ_seed).countP
      (fun z => (fun r => V (x, r.take m)) (List.ofFn (G (BitString.ofList ℓ_seed z)))) = _
    rw [hpred, BitString.countP_enumList]
    simp only [BitString.ofList_ofFn]
  have hideal : acceptCount V x m * 2 ^ (M - m) =
      #{y : BitString M | T.eval Threshold.interpretation y 0 = true} := by
    have h1 : #{y : BitString M | T.eval Threshold.interpretation y 0 = true} =
        #{y : BitString M | V (x, (List.ofFn y).take m) = true} :=
      congrArg Finset.card (Finset.filter_congr fun y _ => by rw [hTeval_V])
    rw [h1, BitString.card_filter_take hmM fun u => V (x, u) = true, mul_comm]
    rfl
  have hfrac : (acceptCount V x m : ℝ) / (2 : ℝ) ^ m =
      (#{y : BitString M | T.eval Threshold.interpretation y 0 = true} : ℝ) / (2 : ℝ) ^ M := by
    have h2split : (2 : ℝ) ^ M = (2 : ℝ) ^ m * (2 : ℝ) ^ (M - m) := by
      rw [← pow_add, Nat.add_sub_cancel' hmM]
    rw [← hideal, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, h2split,
      mul_div_mul_right _ _ (by positivity)]
  have hlen_outs : outs.length = 2 ^ ℓ_seed := by
    rw [hG_eq, List.length_map, BitString.length_enumList]
  have hreal_diff :
      |((#{z : BitString ℓ_seed | T.eval Threshold.interpretation (G z) 0 = true} : ℝ) /
      (2 : ℝ) ^ ℓ_seed) - ((acceptCount V x m : ℝ) / (2 : ℝ) ^ m)| < 1 / 6 := by
    rw [hfrac]; exact hadv
  cases ans
  · have hno := boundedErrorAt_false_iff.1 hans
    have hnoR : (acceptCount V x m : ℝ) / (2 : ℝ) ^ m ≤ 1 / 3 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      exact_mod_cast (by linarith : acceptCount V x m * 3 ≤ 1 * 2 ^ m)
    have hgen_lt : ((#{z : BitString ℓ_seed | T.eval Threshold.interpretation (G z) 0 = true} : ℝ) /
        (2 : ℝ) ^ ℓ_seed) < 1 / 2 := by
      linarith [(abs_lt.1 hreal_diff).2]
    have hnat_lt : 2 * (outs.filter fun r => V (x, r.take m)).length < outs.length := by
      rw [hcard_gen, hlen_outs]
      have : (2 : ℝ) * (#{z : BitString ℓ_seed |
          T.eval Threshold.interpretation (G z) 0 = true} : ℝ) < (2 : ℝ) ^ ℓ_seed := by
        rw [div_lt_iff₀ (by positivity)] at hgen_lt; linarith
      exact_mod_cast this
    rw [decide_eq_false_iff_not]; omega
  · have hyes := boundedErrorAt_true_iff.1 hans
    have hyesR : 2 / 3 ≤ (acceptCount V x m : ℝ) / (2 : ℝ) ^ m := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      exact_mod_cast (by linarith : 2 * 2 ^ m ≤ acceptCount V x m * 3)
    have hgen_gt :
        1 / 2 < ((#{z : BitString ℓ_seed | T.eval Threshold.interpretation (G z) 0 = true} : ℝ) /
        (2 : ℝ) ^ ℓ_seed) := by
      linarith [(abs_lt.1 hreal_diff).1]
    have hnat_lt : outs.length < 2 * (outs.filter fun r => V (x, r.take m)).length := by
      rw [hcard_gen, hlen_outs]
      have : (2 : ℝ) ^ ℓ_seed < (2 : ℝ) * (#{z : BitString ℓ_seed |
          T.eval Threshold.interpretation (G z) 0 = true} : ℝ) := by
        rw [lt_div_iff₀ (by positivity)] at hgen_gt; linarith
      exact_mod_cast this
    rw [decide_eq_true_eq]; omega

private theorem exists_quasipoly_seedDecider_of_FP_tc0_hard
    {F : List Bool → List Bool} (hF : ComputableInPolyTime F encBits encBits)
    (hhard : ∀ d : ℕ, ∃ (ε : ℝ) (y₀ : ℕ), 0 < ε ∧
      ∀ y : List Bool, y₀ ≤ y.length →
        ∀ C : Circuit Threshold.signature (Nat.log 2 y.length) 1,
          C.depth ≤ d → C.Computes Threshold.interpretation (single (ttSlice F y)) →
          (2 : ℝ) ^ (ε * (Nat.log 2 y.length : ℝ)) ≤ (C.totalFanIn : ℝ))
    (hP : ∀ A : Language Bool, (A : Set (List Bool)) ∈ P encBits → A ∈ TC0)
    {α : Type} (enc : α ↪ List Bool) (p : Polynomial ℕ) {V : α × List Bool → Bool}
    (hV : ComputableInPolyTime V (encProd enc encBits) encBool) :
    ∃ (f : α → Bool) (C K : ℕ),
      ComputableInO f enc encBool
        (fun x => C * 2 ^ (K * (Nat.log 2 (enc x).length + 1) ^ 8) + C)
        (fun x => C * 2 ^ (K * (Nat.log 2 (enc x).length + 1) ^ 8) + C) ∧
      ∀ x ans, BoundedErrorAt enc p V x ans → f x = ans := by
  obtain ⟨d_U, c_U, a_U, hCirc⟩ := exists_tc0_verifier_circuits_of_P_subset_TC0 hP enc p hV
  obtain ⟨C_ell, M₀, hCell1, hM₀1, hhard_W⟩ := fpSeedDecRaw_wire_lb hhard d_U
  have hPRG := fpNWOutRaw_fools_and_eq (F := F) (d₀ := d_U) (C_ell := C_ell) id
  let M_fn : α → ℕ := fun x => c_U * ((enc x).length + 1) ^ a_U + ((enc x).length + 1) + M₀
  have hM_pt : ComputableInPolyTime M_fn enc encUnary := by
    open ComputableInPolyTime in
    have hN1 := unary_add' (encoding_length enc) (const 1)
    exact unary_add' (unary_add' (unary_mul' (const c_U) ((unary_pow a_U).comp hN1)) hN1) (const M₀)
  let ν : α → ℕ := fun x => fpSeedNu C_ell (M_fn x)
  have hν_pt : ComputableInPolyTime ν enc encUnary :=
    (computableInPolyTime_fpSeedNu C_ell).comp hM_pt
  let decRaw : α × ℕ → Bool := fun q =>
    decide ((fpNWOutRaw F C_ell (enc q.1) (M_fn q.1) q.2).length ≤ 2 *
      ((fpNWOutRaw F C_ell (enc q.1) (M_fn q.1) q.2).filter fun r =>
        V (q.1, r.take (p.eval (enc q.1).length))).length)
  have hdecRaw_pt : ComputableInPolyTime decRaw (encProd enc encUnary) encBool :=
    computableInPolyTime_fpSeedDecRaw hF C_ell hM_pt p hV
  obtain ⟨C₁, D₁, hO_raw⟩ := ComputableInPolyTime.exists_computableInO_pad hdecRaw_pt hν_pt
  have hM_poly : PolynomiallyBounded (fun N => c_U * (N + 1) ^ a_U + (N + 1) + M₀) :=
    (((PolynomiallyBounded.const c_U).mul ((PolynomiallyBounded.id.add (.const 1)).pow a_U)).add
      (PolynomiallyBounded.id.add (.const 1))).add (.const M₀)
  obtain ⟨e_M, he_M⟩ := hM_poly.exists_clog_le_mul_log
  let K_tot : ℕ := D₁ * (2 ^ 25 * (C_ell + 4) ^ 6) * (e_M + 1) ^ 8 + D₁
  have htime_bd (x : α) :
      C₁ * 2 ^ (D₁ * ν x) * ((enc x).length + 1) ^ D₁ ≤
        C₁ * 2 ^ (K_tot * (Nat.log 2 (enc x).length + 1) ^ 8) + C₁ := by
    have hM1 : 1 ≤ M_fn x := hM₀1.trans (Nat.le_add_left _ _)
    have hlogM : Nat.log 2 (M_fn x) + 1 ≤ (e_M + 1) * (Nat.log 2 (enc x).length + 1) := by
      have h1 : Nat.log 2 (M_fn x) ≤ Nat.clog 2 (M_fn x) := Nat.log_le_clog 2 (M_fn x)
      have h2 : Nat.clog 2 (M_fn x) ≤ e_M * (Nat.log 2 (enc x).length + 1) := he_M (enc x).length
      have h3 : 1 ≤ Nat.log 2 (enc x).length + 1 := Nat.succ_pos _
      exact (Nat.add_le_add_right (h1.trans h2) 1).trans
        ((Nat.add_le_add_left h3 _).trans_eq (by rw [add_mul, one_mul]))
    exact two_pow_mul_len_pow_le_two_pow_log8 (fp_seed_le_bound C_ell (M_fn x) hM1) hlogM
  have hdecO : ComputableInO (fun x => decRaw (x, 2 ^ ν x)) enc encBool
      (fun x => C₁ * 2 ^ (K_tot * (Nat.log 2 (enc x).length + 1) ^ 8) + C₁)
      (fun x => C₁ * 2 ^ (K_tot * (Nat.log 2 (enc x).length + 1) ^ 8) + C₁) :=
    hO_raw.mono_le htime_bd htime_bd
  refine ⟨_, C₁, K_tot, hdecO, fun x ans hans => ?_⟩
  set M := M_fn x
  have hM1 : 1 ≤ M := by dsimp only [M, M_fn]; omega
  have hMM₀ : M₀ ≤ M := by dsimp only [M, M_fn]; omega
  set N := (enc x).length
  set m := p.eval N
  obtain ⟨hm_le, hTx⟩ := hCirc x
  have hmM : m ≤ M := by dsimp only [M, M_fn, N, m] at hm_le ⊢; omega
  have hx1M : N + 1 ≤ M := by dsimp only [M, M_fn, N]; omega
  have hx1_2ℓ : (enc x).length + 1 ≤ 2 ^ (C_ell * (Nat.log 2 M + 1)) := by
    have h1 : N + 1 ≤ 2 ^ (Nat.log 2 M + 1) :=
      hx1M.trans (Nat.lt_pow_succ_log_self Nat.one_lt_two M).le
    have h2 : Nat.log 2 M + 1 ≤ C_ell * (Nat.log 2 M + 1) :=
      Nat.le_mul_of_pos_left _ hCell1
    exact h1.trans (Nat.pow_le_pow_right two_pos h2)
  obtain ⟨T, hTeval_V, hTd', hTw_u⟩ := hTx M hmM
  have hTw' : T.totalFanIn ≤ M := by dsimp only [M, M_fn, N] at hTw_u ⊢; omega
  obtain ⟨_, D, hDfools, hDG_eq⟩ := hPRG M hM1
  have hadv := hDfools (padSentinel (enc x) (2 ^ (C_ell * (Nat.log 2 M + 1))))
    (length_padSentinel hx1_2ℓ) (hhard_W M _ hMM₀ (length_padSentinel hx1_2ℓ)) T hTd' hTw'
  rw [Generator.advantage_pure_eq] at hadv
  have hG_eq := hDG_eq (enc x) hx1_2ℓ
  exact generator_majority_correct hmM T hTeval_V _ _
    (by
      change fpNWOutRaw F C_ell (enc x) M (2 ^ fpSeedNu C_ell M) = _
      rw [show fpSeedNu C_ell M = _ from rfl]
      exact hG_eq)
    hadv hans

/-- **Win-win quasipolynomial derandomization from non-uniform `TC⁰` wire hardness of `F ∈ FP`**:
if `F ∈ FP` has extracted truth tables `ttSlice F y` requiring non-uniform `2 ^ (ε(d) * ⌊log₂ |y|⌋)`
wires at every constant depth `d` for all sufficiently long `y` (equivalent to worst-case `E`
non-uniform `TC⁰` wire hardness; cf. [ChenTell2019]), then black-box NW reconstruction yields
either `P encBits ⊄ TC0`, or across every encoding `enc`, `PromiseBPP enc ⊆ PromiseQP enc`,
`BPP enc ⊆ QP enc`, and `MA enc ⊆ NQuasiP enc`. -/
theorem winWin_P_not_subset_TC0_or_quasipoly_derand_of_FP_tc0_hard
    {F : List Bool → List Bool} (hF : ComputableInPolyTime F encBits encBits)
    (hhard : ∀ d : ℕ, ∃ (ε : ℝ) (y₀ : ℕ), 0 < ε ∧
      ∀ y : List Bool, y₀ ≤ y.length →
        ∀ C : Circuit Threshold.signature (Nat.log 2 y.length) 1,
          C.depth ≤ d → C.Computes Threshold.interpretation (single (ttSlice F y)) →
          (2 : ℝ) ^ (ε * (Nat.log 2 y.length : ℝ)) ≤ (C.totalFanIn : ℝ)) :
    (¬ ∀ A : Language Bool, (A : Set (List Bool)) ∈ P encBits → A ∈ TC0) ∨
    (∀ {α : Type} (enc : α ↪ List Bool),
      PromiseBPP enc ⊆ PromiseQP enc ∧ BPP enc ⊆ QP enc ∧ MA enc ⊆ NQuasiP enc) :=
  winWin_P_not_subset_TC0_or_quasipoly_derand_of_seedDecider
    (exists_quasipoly_seedDecider_of_FP_tc0_hard hF hhard)

end InstanceWiseTC0PRG

/-! ### Section 4: `orAmp` error amplification and closure of `HasForallSubexpTC0GapCAPP` -/

section GapCAPPClosure


/-- `t`-fold disjoint `OR` amplifier on single-output extended `AC⁰`/`TC⁰` circuits: runs `C` on
`t` independent `n`-bit input blocks and takes their unbounded-fan-in disjunction `OR_t`. -/
def orAmp {n : ℕ} (t : ℕ) (C : Circuit Unbounded.extSignature n 1) :
    Circuit Unbounded.extSignature (t * n) 1 :=
  (Circuit.oneGate (σ := Unbounded.extSignature) (.ac (.or t)) id).comp (C.replicateScalar t)

/-- Unfolding formula for `orAmp t C`. -/
@[simp] theorem orAmp_apply {n : ℕ} (t : ℕ) (C : Circuit Unbounded.extSignature n 1) :
    orAmp t C =
      (Circuit.oneGate (σ := Unbounded.extSignature) (.ac (.or t)) id).comp
        (C.replicateScalar t) := by
  rfl

/-- Evaluation of `orAmp t C`: outputs `true` iff `C` outputs `true` on at least one of the `t`
disjoint input blocks. -/
theorem eval_orAmp (g : ∀ k, BooleanFunction k) {n : ℕ} (t : ℕ)
    (C : Circuit Unbounded.extSignature n 1) (x : BitString (t * n)) :
    (orAmp t C).eval (Unbounded.extInterpretation g) x 0 =
      decide (∃ j : Fin t,
        C.eval (Unbounded.extInterpretation g) (BitString.block x j) 0 = true) := by
  rw [orAmp_apply, Circuit.eval_comp, Circuit.eval_oneGate, Circuit.eval_replicateScalar]
  rfl

/-- `orAmp t C` outputs `false` iff `C` outputs `false` on every input block. -/
theorem eval_orAmp_eq_false_iff (g : ∀ k, BooleanFunction k) {n : ℕ} (t : ℕ)
    (C : Circuit Unbounded.extSignature n 1) (x : BitString (t * n)) :
    (orAmp t C).eval (Unbounded.extInterpretation g) x 0 = false ↔
      ∀ j : Fin t, C.eval (Unbounded.extInterpretation g) (BitString.block x j) 0 = false := by
  rw [eval_orAmp, decide_eq_false_iff_not, not_exists]
  simp only [Bool.not_eq_true]

/-- `orAmp t C` adds at most `1` to the depth of `C`. -/
theorem depth_orAmp_le {n : ℕ} (t : ℕ) (C : Circuit Unbounded.extSignature n 1) :
    (orAmp t C).depth ≤ C.depth + 1 := by
  rw [orAmp_apply]
  calc ((Circuit.oneGate (σ := Unbounded.extSignature) (.ac (.or t)) id).comp
        (C.replicateScalar t)).depth
      ≤ (Circuit.oneGate (σ := Unbounded.extSignature) (.ac (.or t)) id).depth +
          (C.replicateScalar t).depth := Circuit.depth_comp_le _ _
    _ ≤ 1 + C.depth := Nat.add_le_add (Circuit.depth_oneGate _ _).le
        (Circuit.depth_replicateScalar_le C t)
    _ = C.depth + 1 := Nat.add_comm 1 _

/-- Exact gate count of `orAmp t C`. -/
theorem size_orAmp {n : ℕ} (t : ℕ) (C : Circuit Unbounded.extSignature n 1) :
    (orAmp t C).size = t * C.size + 1 := by
  rw [orAmp_apply, Circuit.size_comp, Circuit.size_replicateScalar, Circuit.size_oneGate]

/-- Exact total fan-in of `orAmp t C`. -/
theorem totalFanIn_orAmp {n : ℕ} (t : ℕ) (C : Circuit Unbounded.extSignature n 1) :
    (orAmp t C).totalFanIn = t * C.totalFanIn + t := by
  rw [orAmp_apply, Circuit.totalFanIn, Circuit.cost_program_comp,
    Circuit.cost_program_replicateScalar, Circuit.cost_program_oneGate]
  rfl

/-- Exact complementary satisfying count of `orAmp t C` across `t` independent `n`-bit blocks:
`2 ^ (t * n) - satCount (orAmp t C) = (2 ^ n - satCount C) ^ t`. -/
theorem satCount_orAmp_compl (g : ∀ k, BooleanFunction k) {n : ℕ} (t : ℕ)
    (C : Circuit Unbounded.extSignature n 1) :
    2 ^ (t * n) - (orAmp t C).satCount (Unbounded.extInterpretation g) =
      (2 ^ n - C.satCount (Unbounded.extInterpretation g)) ^ t := by
  let I := Unbounded.extInterpretation g
  let B : Finset (BitString n) := Finset.univ.filter fun y => C.eval I y 0 = false
  have hB : #B = 2 ^ n - C.satCount I := by
    have hsum := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (fun y : BitString n => C.eval I y 0 = true)
    simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      Bool.not_eq_true] at hsum
    change C.satCount I + #B = 2 ^ n at hsum
    omega
  have hO : 2 ^ (t * n) - (orAmp t C).satCount I =
      #{x : BitString (t * n) | ∀ j : Fin t, C.eval I (BitString.block x j) 0 = false} := by
    have hsum := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (fun x : BitString (t * n) => (orAmp t C).eval I x 0 = true)
    simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      Bool.not_eq_true] at hsum
    change (orAmp t C).satCount I + #{x | (orAmp t C).eval I x 0 = false} = 2 ^ (t * n) at hsum
    have hcongr : #{x : BitString (t * n) | (orAmp t C).eval I x 0 = false} =
        #{x : BitString (t * n) | ∀ j : Fin t, C.eval I (BitString.block x j) 0 = false} :=
      congrArg Finset.card (Finset.filter_congr fun x _ => eval_orAmp_eq_false_iff g t C x)
    rw [hcongr] at hsum
    omega
  rw [hO, ← hB]
  have heqv : #{x : BitString (t * n) | ∀ j : Fin t, C.eval I (BitString.block x j) 0 = false} =
      #{xs : Fin t → BitString n | ∀ j : Fin t, xs j ∈ B} := by
    refine Finset.card_equiv BitString.blocksEquiv (fun x => ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, B]
    rfl
  rw [heqv]
  have hpi : (Finset.univ.filter fun xs : Fin t → BitString n => ∀ j : Fin t, xs j ∈ B) =
      Fintype.piFinset fun _ : Fin t => B := by
    ext xs; simp
  rw [hpi, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- If `C` accepts `0` inputs, `orAmp t C` also accepts `0` inputs. -/
theorem satCount_orAmp_zero (g : ∀ k, BooleanFunction k) {n : ℕ} (t : ℕ)
    {C : Circuit Unbounded.extSignature n 1}
    (hzero : C.satCount (Unbounded.extInterpretation g) = 0) :
    (orAmp t C).satCount (Unbounded.extInterpretation g) = 0 := by
  have hcompl := satCount_orAmp_compl g t C
  rw [hzero, Nat.sub_zero] at hcompl
  have hpow : (2 ^ n) ^ t = 2 ^ (t * n) := by rw [← pow_mul, mul_comm]
  rw [hpow] at hcompl
  have hle : (orAmp t C).satCount (Unbounded.extInterpretation g) ≤ 2 ^ (t * n) := by
    simpa only [Circuit.satCount] using
      (Finset.card_filter_le (Finset.univ : Finset (BitString (t * n)))
        (fun x => (orAmp t C).eval (Unbounded.extInterpretation g) x 0 = true)).trans_eq
        (by simp)
  omega

/-- Because `(11 / 12) ^ 16 < 1 / 3`, whenever `C` rejects consistency on at least `1 / 12` of
inputs, `orAmp 16 C` accepts at least `2 / 3` of its `16 * n`-bit inputs. -/
theorem satCount_orAmp_cheating (g : ∀ k, BooleanFunction k) {n : ℕ}
    {C : Circuit Unbounded.extSignature n 1}
    (hcheat : 2 ^ n ≤ 12 * C.satCount (Unbounded.extInterpretation g)) :
    2 * 2 ^ (16 * n) ≤ 3 * (orAmp 16 C).satCount (Unbounded.extInterpretation g) := by
  let I := Unbounded.extInterpretation g
  change 2 ^ n ≤ 12 * C.satCount I at hcheat
  have hle : C.satCount I ≤ 2 ^ n := by
    simpa only [Circuit.satCount] using
      (Finset.card_filter_le (Finset.univ : Finset (BitString n))
        (fun x => C.eval I x 0 = true)).trans_eq (by simp)
  have hOr_le : (orAmp 16 C).satCount I ≤ 2 ^ (16 * n) := by
    simpa only [Circuit.satCount] using
      (Finset.card_filter_le (Finset.univ : Finset (BitString (16 * n)))
        (fun x => (orAmp 16 C).eval I x 0 = true)).trans_eq (by simp)
  have hbad : 12 * (2 ^ n - C.satCount I) ≤ 11 * 2 ^ n := by omega
  have hpow : (12 * (2 ^ n - C.satCount I)) ^ 16 ≤ (11 * 2 ^ n) ^ 16 :=
    Nat.pow_le_pow_left hbad 16
  rw [mul_pow, mul_pow, ← satCount_orAmp_compl g 16 C] at hpow
  have hpow2 : (2 ^ n) ^ 16 = 2 ^ (16 * n) := by rw [← pow_mul, mul_comm]
  rw [hpow2] at hpow
  have hconst : 3 * 11 ^ 16 < 12 ^ 16 := by decide
  have h1 : 3 * 12 ^ 16 * (2 ^ (16 * n) - (orAmp 16 C).satCount I) ≤
      3 * 11 ^ 16 * 2 ^ (16 * n) := by
    nlinarith
  have h2 : 3 * 11 ^ 16 * 2 ^ (16 * n) ≤ 12 ^ 16 * 2 ^ (16 * n) :=
    Nat.mul_le_mul_right _ hconst.le
  have h3 : 12 ^ 16 * (3 * (2 ^ (16 * n) - (orAmp 16 C).satCount I)) ≤
      12 ^ 16 * 2 ^ (16 * n) := by linarith
  have h4 : 3 * (2 ^ (16 * n) - (orAmp 16 C).satCount I) ≤ 2 ^ (16 * n) :=
    Nat.le_of_mul_le_mul_left h3 (by decide)
  omega

/-- Compiling `orAmp t C` for any fixed `t` is polynomial-time from unary input length and
the serialized code of `C`. -/
theorem computableInPolyTime_orAmp {α : Type} {enc : α ↪ List Bool}
    {n : α → ℕ} {C : (a : α) → Circuit Unbounded.extSignature (n a) 1}
    (t : ℕ) (hn : ComputableInPolyTime n enc encUnary)
    (hC : ComputableInPolyTime (fun a => (C a).code) enc
      (Circuit.encCode Unbounded.encExtOp)) :
    ComputableInPolyTime (fun a => ⟨t * n a, orAmp t (C a)⟩) enc
      (Unbounded.encExtCircuit 1) := by
  open ComputableInPolyTime in
  let encExtC := Circuit.encCode Unbounded.encExtOp
  have htnU : ComputableInPolyTime (fun a => t * n a) enc encUnary :=
    unary_mul.comp ((const t).prod hn)
  have htn : ComputableInPolyTime (fun a => t * n a) enc encNat :=
    unary_to_binary.comp htnU
  have hrep := computableInPolyTime_replicateScalar_code hn (const t) hC
  have hgate : ComputableInPolyTime
      (fun _ : α => (Circuit.oneGate (σ := Unbounded.extSignature) (.ac (.or t)) id).code)
      enc encExtC :=
    const _
  have hraw : ComputableInPolyTime
      (fun a => Circuit.compCode (t * n a)
        (Circuit.oneGate (σ := Unbounded.extSignature) (.ac (.or t)) id).code
        ((C a).replicateScalar t).code)
      enc encExtC :=
    Circuit.computableInPolyTime_compCode htn hgate hrep
  have hcode : ComputableInPolyTime (fun a => (orAmp t (C a)).code) enc encExtC :=
    hraw.of_enc_eq fun a =>
      congrArg encExtC (by rw [orAmp_apply, Circuit.code_comp])
  have hpair : ComputableInPolyTime (fun a => (t * n a, (orAmp t (C a)).code)) enc
      (encProd encUnary (Circuit.encCode Unbounded.encExtOp)) :=
    htnU.prod hcode
  exact ComputableInPolyTime.of_enc_eq
    (δ := Σ k, Circuit Unbounded.extSignature k 1)
    (encD := Unbounded.encExtCircuit 1)
    (g := fun a => ⟨t * n a, orAmp t (C a)⟩)
    hpair
    (fun a => by rw [Unbounded.encExtCircuit, Circuit.encCircuit_apply])

/-! #### Depth decoding and encoding-length bounds -/

private theorem length_encExtCircuit_le
    (c : (n : ℕ) × Circuit Unbounded.extSignature n 1) :
    (Unbounded.encExtCircuit 1 c).length ≤
      35 * (c.2.size + 2) * (c.2.totalFanIn + 1) * (c.1 + c.2.size + 2) := by
  have h := length_encCode_ext_le_of_totalFanIn c.2
  rw [Unbounded.encExtCircuit, Circuit.encCircuit_apply, length_encProd,
    encUnary_apply, List.length_replicate]
  dsimp only
  have h1 : 2 ≤ (c.2.size + 2) * (c.2.totalFanIn + 1) := by nlinarith
  have h2 : 2 * c.1 + 1 ≤
      3 * (c.2.size + 2) * (c.2.totalFanIn + 1) * (c.1 + c.2.size + 2) := by nlinarith
  nlinarith

private def rawWireDepth (n : ℕ) (ds : List ℕ) (w : ℕ) : ℕ :=
  if w < n then 0 else ds.getD (w - n) 0

private def rawGateDepths {Op : Type} (n : ℕ) (gates : List (Op × List ℕ)) : List ℕ :=
  gates.foldl (fun ds g =>
    ds ++ [1 + g.2.foldl (fun acc w => max acc (rawWireDepth n ds w)) 0]) []

private def rawCodeDepth {Op : Type} (n : ℕ) (code : List (Op × List ℕ) × List ℕ) : ℕ :=
  let ds := rawGateDepths n code.1
  code.2.foldl (fun acc o => max acc (rawWireDepth n ds o)) 0

private theorem list_foldl_eq_fin_foldl {α β : Type*} (step : α → β → α) (g : ℕ → β)
    (l : List ℕ) (m : ℕ) (hm : l.length = m) (h : Fin m → β)
    (hh : ∀ (j : Fin m) (hj : j.val < l.length), g l[j.val] = h j) (init : α) :
    l.foldl (fun acc w => step acc (g w)) init =
      Fin.foldl m (fun acc j => step acc (h j)) init := by
  induction l generalizing m init with
  | nil => subst hm; rfl
  | cons x xs ih =>
    cases m with
    | zero => simp at hm
    | succ m =>
      rw [List.foldl_cons, Fin.foldl_succ]
      have h0 := hh 0 (by simp)
      simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, List.getElem_cons_zero] at h0
      rw [← h0]
      exact ih m (by simpa using hm) (fun j => h j.succ)
        (fun j hj => hh j.succ (Nat.succ_lt_succ hj)) _

private theorem rawGateDepths_program {σ : Signature} {n : ℕ} :
    ∀ {g : ℕ} (p : Program σ n g),
      rawGateDepths n p.code = List.ofFn p.depths
  | _, .empty => by simp [rawGateDepths, Program.code_empty]
  | _, .gate p line => by
    have ih := rawGateDepths_program p
    simp only [rawGateDepths, Program.code_gate, List.foldl_append, List.foldl_cons,
      List.foldl_nil] at ih ⊢
    rw [ih]
    have hline : 1 + line.code.2.foldl (fun acc w =>
        max acc (rawWireDepth n (List.ofFn p.depths) w)) 0 =
        line.depth p.wireDepths := by
      have hstep := list_foldl_eq_fin_foldl max
        (rawWireDepth n (List.ofFn p.depths))
        line.code.2 (σ.Arity line.op) (Line.length_code_snd line)
        (fun j => p.wireDepths (line.wires j))
        (fun j hj => by
          have hget : line.code.2[j.val] = (line.wires j).toNat := by simp [Line.code]
          rw [hget]
          rcases line.wires j with i | k
          · simp [rawWireDepth, Wire.toNat, i.isLt, Program.wireDepths]
          · have hw_nat : (Wire.gate (inputCount := n) k).toNat = n + k.val := by
              simp [Wire.toNat]
            rw [hw_nat]
            simp only [rawWireDepth, Program.wireDepths]
            split_ifs
            · omega
            · rw [Nat.add_sub_cancel_left]
              simp [k.isLt])
        0
      rw [hstep]
      simp [Line.depth, Nat.add_comm]
    change List.ofFn p.depths ++ [1 + _] = _
    rw [hline, List.ofFn_succ' fun j => (p.gate line).depths j]
    simp [Program.depths, Program.wireDepths, List.concat_eq_append, Line.depth, Line.eval,
      depthInterpretation]

private theorem rawCodeDepth_eq_depth {σ : Signature} {n m : ℕ} (c : Circuit σ n m) :
    rawCodeDepth n c.code = c.depth := by
  dsimp only [rawCodeDepth, Circuit.depth]
  have hds : rawGateDepths n c.code.1 = List.ofFn c.program.depths :=
    rawGateDepths_program c.program
  change (c.code.2.foldl (fun acc o => max acc (rawWireDepth n (rawGateDepths n c.code.1) o)) 0) = _
  rw [hds]
  refine list_foldl_eq_fin_foldl max
    (rawWireDepth n (List.ofFn c.program.depths))
    c.code.2 m (by simp [Circuit.code]) c.outputDepths
    (fun j hj => by
      have hget : c.code.2[j.val] = (c.outputs j).toNat := by simp [Circuit.code]
      rw [hget]
      dsimp only [Circuit.outputDepths, Program.wireDepths, Function.comp_apply]
      rcases c.outputs j with i | k
      · simp [rawWireDepth, Wire.toNat, i.isLt]
      · have hw_nat : (Wire.gate (inputCount := n) k).toNat = n + k.val := by simp [Wire.toNat]
        rw [hw_nat]
        simp only [rawWireDepth]
        split_ifs
        · omega
        · rw [Nat.add_sub_cancel_left]
          simp [k.isLt])
    0

private theorem length_rawGateDepths_take {Op : Type} (n : ℕ) (gates : List (Op × List ℕ))
    (i : ℕ) (hi : i ≤ gates.length) :
    (rawGateDepths n (gates.take i)).length = i ∧
      ∀ d ∈ rawGateDepths n (gates.take i), d ≤ i := by
  induction i with
  | zero => simp [rawGateDepths]
  | succ i ih =>
    obtain ⟨hlen, hbd⟩ := ih (Nat.le_of_succ_le hi)
    have hr : rawGateDepths n (gates.take (i + 1)) =
        rawGateDepths n (gates.take i) ++
          [1 + gates[i].2.foldl
            (fun acc w => max acc (rawWireDepth n (rawGateDepths n (gates.take i)) w)) 0] := by
      dsimp only [rawGateDepths]
      rw [List.take_add_one, List.foldl_append,
        List.getElem?_eq_getElem (show i < gates.length by omega)]
      rfl
    rw [hr]
    have hfold_bd : ∀ (l : List ℕ) (acc : ℕ), acc ≤ i →
        l.foldl (fun a w => max a (rawWireDepth n (rawGateDepths n (gates.take i)) w)) acc ≤ i := by
      intro l acc hacc
      induction l generalizing acc with
      | nil => exact hacc
      | cons w ws ihws =>
        refine ihws _ (max_le hacc ?_)
        dsimp only [rawWireDepth]
        split_ifs
        · omega
        · by_cases hw : w - n < (rawGateDepths n (gates.take i)).length
          · rw [List.getD_eq_getElem _ _ hw]
            exact hbd _ (List.getElem_mem hw)
          · rw [List.getD_eq_default _ _ (not_lt.1 hw)]
            omega
    refine ⟨by simp [hlen], fun d hd => ?_⟩
    rcases List.mem_append.1 hd with hm | hm
    · exact (hbd d hm).trans (Nat.le_succ i)
    · rw [List.mem_singleton.1 hm]
      have hgate := hfold_bd gates[i].2 0 (Nat.zero_le i)
      omega

private theorem computableInPolyTime_rawWireDepth {γ : Type} {encIn : γ ↪ List Bool}
    {n : γ → ℕ} {ds : γ → List ℕ} {w : γ → ℕ}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hds : ComputableInPolyTime ds encIn (encList encUnary))
    (hw : ComputableInPolyTime w encIn encNat) :
    ComputableInPolyTime (fun x => rawWireDepth (n x) (ds x) (w x)) encIn encUnary := by
  open ComputableInPolyTime in
  have hnB : ComputableInPolyTime n encIn encNat := unary_to_binary.comp hn
  have hget : ComputableInPolyTime (fun x => (ds x).getD (w x - n x) 0) encIn encUnary :=
    listGetD_binary 0 hds (binary_sub' hw hnB)
  exact (ComputableInPolyTime.ite (binary_lt' hw hnB) (const 0) hget).of_enc_eq fun x => by
    by_cases hlt : w x < n x <;> simp [rawWireDepth, hlt]

private theorem computableInPolyTime_rawCodeDepth {Op : Type} {encOp : Op ↪ List Bool}
    {γ : Type} {encIn : γ ↪ List Bool} {n : γ → ℕ}
    {code : γ → List (Op × List ℕ) × List ℕ}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hcode : ComputableInPolyTime code encIn (Circuit.encCode encOp)) :
    ComputableInPolyTime (fun x => rawCodeDepth (n x) (code x)) encIn encUnary := by
  open ComputableInPolyTime in
  have hgates : ComputableInPolyTime (fun x => (code x).1) encIn
      (encList (Circuit.encGate encOp)) :=
    (fst _ _).comp hcode
  have houts : ComputableInPolyTime (fun x => (code x).2) encIn (encList encNat) :=
    (snd _ _).comp hcode
  have hmax_step_bin : ComputableInPolyTime
      (fun q : ((γ × List ℕ) × ℕ) × ℕ =>
        max q.1.2 (rawWireDepth (n q.1.1.1) q.1.1.2 q.2))
      (encProd (encProd (encProd encIn (encList encUnary)) encUnary) encNat) encUnary := by
    let encQ := encProd (encProd (encProd encIn (encList encUnary)) encUnary) encNat
    have h1 : ComputableInPolyTime (fun q : ((γ × List ℕ) × ℕ) × ℕ => q.1.2) encQ encUnary :=
      (snd _ _).comp (fst _ _)
    have h2 : ComputableInPolyTime (fun q : ((γ × List ℕ) × ℕ) × ℕ =>
        rawWireDepth (n q.1.1.1) q.1.1.2 q.2) encQ encUnary :=
      computableInPolyTime_rawWireDepth
        (hn.comp ((fst _ _).comp ((fst _ _).comp (fst _ _))))
        ((snd _ _).comp ((fst _ _).comp (fst _ _)))
        (snd _ _)
    exact unary_max.comp (h1.prod h2)
  have hrow : ComputableInPolyTime
      (fun p : (γ × List ℕ) × (Op × List ℕ) =>
        p.1.2 ++ [1 + p.2.2.foldl (fun acc w => max acc (rawWireDepth (n p.1.1) p.1.2 w)) 0])
      (encProd (encProd encIn (encList encUnary)) (Circuit.encGate encOp))
      (encList encUnary) := by
    let encP := encProd (encProd encIn (encList encUnary)) (Circuit.encGate encOp)
    have hws : ComputableInPolyTime
        (fun p : (γ × List ℕ) × (Op × List ℕ) => p.2.2) encP (encList encNat) :=
      (snd _ _).comp (snd _ _)
    have hfold : ComputableInPolyTime
        (fun p : (γ × List ℕ) × (Op × List ℕ) =>
          p.2.2.foldl (fun acc w => max acc (rawWireDepth (n p.1.1) p.1.2 w)) 0)
        encP encUnary := by
      refine foldlWith_of_bounded_growth (encA := encNat) (encL := encList encNat)
        (encB := encUnary) (encP := encProd encIn (encList encUnary))
        (par := fun p : (γ × List ℕ) × (Op × List ℕ) => p.1)
        (list := fun p : (γ × List ℕ) × (Op × List ℕ) => p.2.2) (init := fun _ => 0)
        (step := fun p' acc w => max acc (rawWireDepth (n p'.1) p'.2 w))
        (fst _ _) hws (const 0) hmax_step_bin
        (growth := fun p : (γ × List ℕ) × (Op × List ℕ) =>
          (encList encUnary p.1.2).length + 1)
        (((snd _ _).comp (fst _ _)).polyBounded_length.add (.const 1))
        (fun p state w _ => by
          simp only [encUnary_apply, List.length_replicate]
          have hbd : rawWireDepth (n p.1.1) p.1.2 w ≤ (encList encUnary p.1.2).length := by
            dsimp only [rawWireDepth]
            split_ifs
            · exact Nat.zero_le _
            · by_cases hlt : w - n p.1.1 < p.1.2.length
              · rw [List.getD_eq_getElem _ _ hlt]
                have hmem : p.1.2[w - n p.1.1] ∈ p.1.2 := List.getElem_mem hlt
                have hlen_m := length_le_encList_of_mem encUnary hmem
                simp only [encUnary_apply, List.length_replicate] at hlen_m
                omega
              · rw [List.getD_eq_default _ _ (not_lt.1 hlt)]
                exact Nat.zero_le _
          omega)
    have h1add : ComputableInPolyTime
        (fun p : (γ × List ℕ) × (Op × List ℕ) =>
          1 + p.2.2.foldl (fun acc w => max acc (rawWireDepth (n p.1.1) p.1.2 w)) 0)
        encP encUnary :=
      unary_add.comp ((const 1).prod hfold)
    exact (listAppend encUnary).comp
      (((snd _ _).comp (fst _ _)).prod
        ((ComputableInPolyTime.cons encUnary).comp (h1add.prod (const []))))
  have hds : ComputableInPolyTime (fun x => rawGateDepths (n x) (code x).1) encIn
      (encList encUnary) := by
    have hcl : PolyBounded (fun x => (encIn x).length) (fun x => (code x).1.length) :=
      ((length (Circuit.encGate encOp)).comp hgates).polyBounded
    have hB : PolyBounded (fun x => (encIn x).length) (fun x =>
        ((code x).1.length + 1) * (2 * ((code x).1.length + 1) + 1)) :=
      (hcl.add (PolyBounded.const 1)).mul
        (((PolyBounded.const 2).mul (hcl.add (PolyBounded.const 1))).add (PolyBounded.const 1))
    refine foldlWith (encA := Circuit.encGate encOp) (encL := encList (Circuit.encGate encOp))
      (encB := encList encUnary) (encP := encIn)
      (par := fun x : γ => x) (list := fun x => (code x).1) (init := fun _ => [])
      (step := fun x ds g =>
        ds ++ [1 + g.2.foldl (fun acc w => max acc (rawWireDepth (n x) ds w)) 0])
      id' hgates (const []) hrow hB (fun x i hi => by
        obtain ⟨hlen, hbd⟩ := length_rawGateDepths_take (n x) (code x).1 i hi
        refine (length_encList_le encUnary _ (b := (code x).1.length + 1) fun d hd => ?_).trans ?_
        · simp only [encUnary_apply, List.length_replicate]
          exact ((hbd d hd).trans hi).trans (Nat.le_succ _)
        · change (rawGateDepths (n x) ((code x).1.take i)).length *
              (2 * ((code x).1.length + 1) + 1) ≤ _
          rw [hlen]
          exact Nat.mul_le_mul_right _ (hi.trans (Nat.le_succ _)))
  have hB_out : PolyBounded (fun x => (encIn x).length) (fun x => (code x).1.length + 1) :=
    (((length (Circuit.encGate encOp)).comp hgates).polyBounded).add (PolyBounded.const 1)
  refine foldlWith (encA := encNat) (encL := encList encNat) (encB := encUnary)
    (encP := encProd encIn (encList encUnary))
    (par := fun x : γ => (x, rawGateDepths (n x) (code x).1))
    (list := fun x => (code x).2) (init := fun _ => 0)
    (step := fun p acc o => max acc (rawWireDepth (n p.1) p.2 o))
    (id'.prod hds) houts (const 0) hmax_step_bin hB_out (fun x i hi => by
      simp only [encUnary_apply, List.length_replicate]
      obtain ⟨_, hbd⟩ := length_rawGateDepths_take (n x) (code x).1 (code x).1.length le_rfl
      rw [List.take_length] at hbd
      have hfold_bd : ∀ (l : List ℕ) (acc : ℕ), acc ≤ (code x).1.length →
          l.foldl (fun a o => max a (rawWireDepth (n x) (rawGateDepths (n x) (code x).1) o)) acc ≤
            (code x).1.length := by
        intro l acc hacc
        induction l generalizing acc with
        | nil => exact hacc
        | cons o os ihos =>
          refine ihos _ (max_le hacc ?_)
          dsimp only [rawWireDepth]
          split_ifs
          · exact Nat.zero_le _
          · by_cases hlt : o - n x < (rawGateDepths (n x) (code x).1).length
            · rw [List.getD_eq_getElem _ _ hlt]
              exact hbd _ (List.getElem_mem hlt)
            · rw [List.getD_eq_default _ _ (not_lt.1 hlt)]
              exact Nat.zero_le _
      exact (hfold_bd ((code x).2.take i) 0 (Nat.zero_le _)).trans (Nat.le_succ _))

/-! #### Prefix hardwiring, wire-evaluator extraction, and gap-CAPP closure -/

private def hardwireBoolPrefix (pref : List Bool) (m : ℕ) :
    Circuit Boolean.signature m (pref.length + m) :=
  Circuit.pi (Fin.addCases
    (fun i : Fin pref.length =>
      Circuit.oneGate (σ := Boolean.signature) (.const pref[i.val]) Fin.elim0)
    (fun j : Fin m => Circuit.wiring Boolean.signature fun _ => j))

private theorem eval_hardwireBoolPrefix (pref : List Bool) (m : ℕ) (r : BitString m) :
    (hardwireBoolPrefix pref m).eval Boolean.interpretation r =
      Fin.append (fun i : Fin pref.length => pref[i.val]) r := by
  funext k
  dsimp only [hardwireBoolPrefix]
  rw [Circuit.eval_pi]
  induction k using Fin.addCases with
  | left i =>
    simp only [Fin.addCases_left, Fin.append_left, Circuit.eval_oneGate]
    rfl
  | right j =>
    simp [Fin.addCases_right, Fin.append_right]

private theorem size_hardwireBoolPrefix (pref : List Bool) (m : ℕ) :
    (hardwireBoolPrefix pref m).size = pref.length := by
  dsimp only [hardwireBoolPrefix]
  rw [Circuit.size_pi, Fin.sum_univ_add]
  simp [Circuit.size_oneGate, Circuit.size_wiring]

private def hardwireBoolPrefixCode (pref : List Bool) (m : ℕ) :
    List (Boolean.Op × List ℕ) × List ℕ :=
  Circuit.appendCodes m
    ((pref.map fun b => ([(.const b, [])], [m])) ++ ((List.range m).map fun j => ([], [j])))

private theorem hardwireBoolPrefix_code (pref : List Bool) (m : ℕ) :
    (hardwireBoolPrefix pref m).code = hardwireBoolPrefixCode pref m := by
  dsimp only [hardwireBoolPrefix, hardwireBoolPrefixCode]
  rw [Circuit.code_pi]
  congr 1
  apply List.ext_getElem
  · simp
  · intro k hk₁ hk₂
    have hk' : k < pref.length + m := by simpa using hk₁
    rw [List.getElem_ofFn, List.getElem_append]
    split_ifs with hlt
    · simp only [List.length_map] at hlt
      have hcast : (⟨k, hk'⟩ : Fin (pref.length + m)) = Fin.castAdd m ⟨k, hlt⟩ := rfl
      rw [hcast, Fin.addCases_left, Circuit.code_oneGate, List.getElem_map]
      simp [List.ofFn_zero]
    · simp only [List.length_map] at hlt
      have hkm : k - pref.length < m := by simp at hk₂; omega
      have hcast : (⟨k, hk'⟩ : Fin (pref.length + m)) =
          Fin.natAdd pref.length ⟨k - pref.length, hkm⟩ := by
        ext; simp; omega
      rw [hcast, Fin.addCases_right, Circuit.code_wiring, List.getElem_map]
      simp [List.ofFn_succ, List.ofFn_zero]

private theorem computableInPolyTime_hardwireBoolPrefixCode {γ : Type} {encIn : γ ↪ List Bool}
    {pref : γ → List Bool} {m : γ → ℕ}
    (hpref : ComputableInPolyTime pref encIn encBits)
    (hm : ComputableInPolyTime m encIn encUnary) :
    ComputableInPolyTime (fun x => hardwireBoolPrefixCode (pref x) (m x)) encIn
      Boolean.encCode := by
  open ComputableInPolyTime in
  let encBC := Boolean.encCode
  have hmB : ComputableInPolyTime m encIn encNat := unary_to_binary.comp hm
  have hconst_op : ComputableInPolyTime (fun b : Bool => Boolean.Op.const b) encBool
      Boolean.encOp :=
    of_finite _
  have hprefPart : ComputableInPolyTime
      (fun x => (pref x).map fun b => ([(.const b, [])], [m x])) encIn (encList encBC) := by
    let encP := encProd encIn encBool
    have hstep : ComputableInPolyTime
        (fun p : γ × Bool => ([(.const p.2, [])], [m p.1])) encP encBC :=
      (((ComputableInPolyTime.cons _).comp
        (((hconst_op.comp (snd _ _)).prod (const [])).prod (const [])))).prod
        ((ComputableInPolyTime.cons encNat).comp ((hmB.comp (fst _ _)).prod (const [])))
    exact mapWith hstep id' ((bits_encList_polyTime encBool).1.comp hpref)
  have hwirePart : ComputableInPolyTime
      (fun x => (List.range (m x)).map fun j => ([], [j])) encIn (encList encBC) := by
    have hstep : ComputableInPolyTime
        (fun j : ℕ => (([] : List (Boolean.Op × List ℕ)), [j])) encUnary encBC :=
      (const []).prod ((ComputableInPolyTime.cons encNat).comp (unary_to_binary.prod (const [])))
    exact (hstep.map.comp (range.comp hm)).of_enc_eq fun x => by simp
  exact Circuit.computableInPolyTime_appendCodes hmB
    ((listAppend encBC).comp (hprefPart.prod hwirePart))

private def queryCircuit {pref : List Bool} {m : ℕ}
    (C₀ : Circuit Boolean.signature (pref.length + m) 1) :
    Circuit Boolean.signature m 1 :=
  (Circuit.oneGate (σ := Boolean.signature) .or fun _ => 0).comp
    (C₀.comp (hardwireBoolPrefix pref m))

private theorem eval_queryCircuit {pref : List Bool} {m : ℕ}
    (C₀ : Circuit Boolean.signature (pref.length + m) 1) (r : BitString m) :
    (queryCircuit C₀).eval Boolean.interpretation r 0 =
      C₀.eval Boolean.interpretation (Fin.append (fun i : Fin pref.length => pref[i.val]) r) 0 := by
  dsimp only [queryCircuit]
  rw [Circuit.eval_comp, Circuit.eval_oneGate, Circuit.eval_comp, eval_hardwireBoolPrefix]
  simp [Boolean.interpretation]

private theorem size_queryCircuit {pref : List Bool} {m : ℕ}
    (C₀ : Circuit Boolean.signature (pref.length + m) 1) :
    (queryCircuit C₀).size = pref.length + C₀.size + 1 := by
  dsimp only [queryCircuit]
  rw [Circuit.size_comp, Circuit.size_comp, size_hardwireBoolPrefix, Circuit.size_oneGate]

private theorem outputs_queryCircuit {pref : List Bool} {m : ℕ}
    (C₀ : Circuit Boolean.signature (pref.length + m) 1) :
    (queryCircuit C₀).outputs 0 =
      .gate ⟨pref.length + C₀.size, by rw [size_queryCircuit]; omega⟩ := by
  have hc : (Circuit.oneGate (σ := Boolean.signature) .or fun _ : Fin 2 => (0 : Fin 1)).code.2 =
      [1] := by
    rw [Circuit.code_oneGate]
  have htoNat :
      ((Circuit.oneGate (σ := Boolean.signature) .or
        fun _ : Fin 2 => (0 : Fin 1)).outputs 0).toNat = 1 := by
    have h0 := congrArg (fun l : List ℕ => l.getD 0 0) hc
    simpa [Circuit.code] using h0
  dsimp only [queryCircuit, Circuit.outputs_comp, Function.comp_apply]
  rcases hw : (Circuit.oneGate (σ := Boolean.signature) .or fun _ => 0).outputs 0 with i | k
  · rw [hw, Wire.toNat_input] at htoNat
    have := i.isLt
    omega
  · rw [hw, Wire.toNat_gate] at htoNat
    dsimp only [Program.appendedWire]
    congr 1
    ext
    rw [Fin.val_natAdd]
    dsimp only
    have hsz : (C₀.comp (hardwireBoolPrefix pref m)).size = pref.length + C₀.size := by
      rw [Circuit.size_comp, size_hardwireBoolPrefix]
    omega

private theorem queryCircuit_program_last {pref : List Bool} {m : ℕ}
    (C₀ : Circuit Boolean.signature (pref.length + m) 1) (r : BitString m) :
    (queryCircuit C₀).program.eval Boolean.interpretation r
        ⟨pref.length + C₀.size, by rw [size_queryCircuit]; omega⟩ =
      (queryCircuit C₀).eval Boolean.interpretation r 0 := by
  conv_rhs => rw [Circuit.eval]; dsimp only [Function.comp_apply]; rw [outputs_queryCircuit]
  rfl

private def queryCircuitCode (pref : List Bool) (m : ℕ)
    (c₀ : List (Boolean.Op × List ℕ) × List ℕ) :
    List (Boolean.Op × List ℕ) × List ℕ :=
  Circuit.compCode m ([(.or, [0, 0])], [1])
    (Circuit.compCode m c₀ (hardwireBoolPrefixCode pref m))

private theorem queryCircuit_code {pref : List Bool} {m : ℕ}
    (C₀ : Circuit Boolean.signature (pref.length + m) 1) :
    (queryCircuit C₀).code = queryCircuitCode pref m C₀.code := by
  dsimp only [queryCircuit, queryCircuitCode]
  rw [Circuit.code_comp, Circuit.code_comp, hardwireBoolPrefix_code, Circuit.code_oneGate]
  simp [List.ofFn_succ]

private theorem computableInPolyTime_queryCircuitCode {γ : Type} {encIn : γ ↪ List Bool}
    {pref : γ → List Bool} {m : γ → ℕ} {c₀ : γ → List (Boolean.Op × List ℕ) × List ℕ}
    (hpref : ComputableInPolyTime pref encIn encBits)
    (hm : ComputableInPolyTime m encIn encUnary)
    (hc₀ : ComputableInPolyTime c₀ encIn Boolean.encCode) :
    ComputableInPolyTime (fun x => queryCircuitCode (pref x) (m x) (c₀ x)) encIn
      Boolean.encCode := by
  open ComputableInPolyTime in
  have hmB : ComputableInPolyTime m encIn encNat := unary_to_binary.comp hm
  have hinner := Circuit.computableInPolyTime_compCode hmB hc₀
    (computableInPolyTime_hardwireBoolPrefixCode hpref hm)
  exact Circuit.computableInPolyTime_compCode hmB (const _) hinner

private theorem exists_wireEvaluator_of_TC0Wires
    (hP : ∀ A : Language Bool, (A : Set (List Bool)) ∈ P encBits → A ∈ TC0) :
    ∃ d₀ cE kE : ℕ, ∀ {q m_out : ℕ} (Q : Circuit Boolean.signature q m_out),
      ∃ E : Circuit Unbounded.extSignature q Q.size,
        E.eval (Unbounded.extInterpretation majority) = Q.program.eval Boolean.interpretation ∧
        E.depth ≤ d₀ + 1 ∧
        (Circuit.encCode Unbounded.encExtOp E.code).length ≤
          cE * (q + Q.size + 1) ^ kE := by
  classical
  have hEvalPPoly : circuitEvalLanguage ∈ PPoly :=
    NC_subset_PPoly 1 (TC0_subset_NC_one (hP circuitEvalLanguage circuitEvalLanguage_mem_P))
  obtain ⟨d₀, hd₀⟩ := exists_uniform_depth_TC0Wires_of_P_subset_TC0 hP
  obtain ⟨s, hs_poly, hU⟩ := hd₀ circuitEvalLanguage hEvalPPoly
  obtain ⟨Cs, ds, hs_le⟩ := polynomiallyBounded_iff_le.1 hs_poly
  let prefCap : ℕ → ℕ → ℕ := fun q sz => 124 * (sz + 1) * (q + sz + 2)
  let bCap : ℕ → ℕ → ℕ := fun q sz => Cs * (q + prefCap q sz + 1) ^ ds + prefCap q sz
  have hpref_le (q sz : ℕ) : prefCap q sz ≤ 124 * (q + sz + 2) ^ 2 := by
    have h1 : sz + 1 ≤ q + sz + 2 := by omega
    calc 124 * (sz + 1) * (q + sz + 2)
        ≤ 124 * (q + sz + 2) * (q + sz + 2) := Nat.mul_le_mul_right _ (by omega)
      _ = 124 * (q + sz + 2) ^ 2 := by ring
  let bigB := fun n => Cs * (n + 124 * (n + 2) ^ 2 + 1) ^ ds + 124 * (n + 2) ^ 2
  have hbigB_poly : PolynomiallyBounded bigB := by dsimp [bigB]; fun_prop
  obtain ⟨Cb, db, hbigB_le⟩ := polynomiallyBounded_iff_le.1 hbigB_poly
  let K : ℕ := 32 * (Cb + 2) * (Cb + 1) * (Cb + 2)
  refine ⟨d₀, K, (db + 2) * 3, fun {q m_out} Q => ?_⟩
  have hb_le (q sz : ℕ) : bCap q sz ≤ Cb * (q + sz + 1) ^ db := by
    refine le_trans ?_ (hbigB_le (q + sz))
    dsimp only [bCap, bigB]
    have hp := hpref_le q sz
    have hq1 : q ≤ q + sz := Nat.le_add_right q sz
    have hq2 : q + sz + 2 = (q + sz) + 2 := by omega
    rw [← hq2]
    have hp' : prefCap q sz ≤ 124 * (q + sz + 2) ^ 2 := hp
    gcongr
  have hgate : ∀ k : Fin Q.size, ∃ Ek : Circuit Unbounded.extSignature q 1,
      (∀ idx, Ek.eval (Unbounded.extInterpretation majority) idx 0 =
        Q.program.eval Boolean.interpretation idx k) ∧
      Ek.depth ≤ d₀ + 1 ∧ Ek.size ≤ bCap q Q.size ∧ Ek.totalFanIn ≤ bCap q Q.size := by
    intro k
    let Qk : Circuit Boolean.signature q 1 := ⟨Q.program, fun _ => .gate k⟩
    have hQk_sz : Qk.size = Q.size := rfl
    obtain ⟨U, hUc, hUd, hUs, hUw⟩ := hU ((evalPrefix Qk).length + q)
    let a : Fin (evalPrefix Qk).length → Bool := fun i => (evalPrefix Qk)[i.val]
    obtain ⟨Ek, hEk_ev, hEk_d, hEk_s, hEk_w⟩ :=
      Unbounded.exists_comp_sources (I := Unbounded.extInterpretation majority)
        Unbounded.toExt U (prependInputs a)
    have hlog : Nat.log 2 (q + Q.size + 1) + 1 ≤ q + Q.size + 2 :=
      Nat.add_le_add_right ((Nat.log_le_self 2 _).trans (by omega)) 1
    have hpref : (evalPrefix Qk).length ≤ prefCap q Q.size := by
      dsimp only [prefCap]
      simpa only [hQk_sz] using (length_evalPrefix_le Qk).trans
        (Nat.mul_le_mul_left _ (by simpa only [hQk_sz] using hlog))
    have hUs' := hUs.trans (hs_le _)
    have hUw' := hUw.trans (hs_le _)
    have hbound : Cs * ((evalPrefix Qk).length + q + 1) ^ ds ≤
        Cs * (q + prefCap q Q.size + 1) ^ ds := by
      rw [Nat.add_comm (evalPrefix Qk).length q]
      gcongr
    have hpref2 : 2 ≤ prefCap q Q.size := by dsimp only [prefCap]; nlinarith
    refine ⟨Ek, fun idx => ?_, hEk_d.trans (Nat.add_le_add_right hUd 1), ?_, ?_⟩
    · rw [hEk_ev idx, substitute_prependInputs]
      have hofFn : List.ofFn (Fin.append a idx) = evalPrefix Qk ++ List.ofFn idx := by
        rw [List.ofFn_fin_append, List.ofFn_getElem]
      have hslice : (circuitEvalLanguage.slice ((evalPrefix Qk).length + q))
          (Fin.append a idx) =
          decide (evalPrefix Qk ++ List.ofFn idx ∈ circuitEvalLanguage) := by
        rw [Language.slice, hofFn]
      have hU_0 := congrFun (hUc (Fin.append a idx)) 0
      rw [hU_0, single, hslice, Bool.eq_iff_iff, decide_eq_true_iff,
        mem_circuitEvalLanguage_evalPrefix]
      rfl
    · rw [hEk_s]; dsimp only [bCap]; omega
    · rw [hEk_w]; exact (hUw'.trans hbound).trans (Nat.le_add_right _ _)
  choose Ek hEk_eval hEk_depth hEk_size hEk_wires using hgate
  let E : Circuit Unbounded.extSignature q Q.size := Circuit.pi Ek
  have hE_size : E.size ≤ Q.size * (Cb * (q + Q.size + 1) ^ db) := by
    rw [Circuit.size_pi]
    exact (Finset.sum_le_card_nsmul Finset.univ (fun k => (Ek k).size)
      (Cb * (q + Q.size + 1) ^ db) fun k _ => (hEk_size k).trans (hb_le q Q.size)).trans
      (by simp)
  have hE_wires : E.totalFanIn ≤ Q.size * (Cb * (q + Q.size + 1) ^ db) := by
    rw [Circuit.totalFanIn, Circuit.cost_program_pi]
    change ∑ k : Fin Q.size, (Ek k).totalFanIn ≤ _
    exact (Finset.sum_le_card_nsmul Finset.univ (fun k => (Ek k).totalFanIn)
      (Cb * (q + Q.size + 1) ^ db) fun k _ => (hEk_wires k).trans (hb_le q Q.size)).trans
      (by simp)
  refine ⟨E, funext fun idx => funext fun k => by rw [Circuit.eval_pi]; exact hEk_eval k idx,
    Circuit.depth_pi_le Ek hEk_depth, ?_⟩
  have hlen := length_encCode_ext_le_of_totalFanIn E
  have hm_pow : Q.size + 1 ≤ q + Q.size + 1 := by omega
  have hpow1 : 1 ≤ (q + Q.size + 1) ^ (db + 1) := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hqsz1 : q + Q.size + 1 ≤ (q + Q.size + 1) ^ (db + 1) :=
    Nat.le_self_pow (Nat.succ_ne_zero db) _
  have hS1 : E.size ≤ Cb * (q + Q.size + 1) ^ (db + 1) := by
    calc E.size ≤ Q.size * (Cb * (q + Q.size + 1) ^ db) := hE_size
      _ ≤ (q + Q.size + 1) * (Cb * (q + Q.size + 1) ^ db) := Nat.mul_le_mul_right _ (by omega)
      _ = Cb * (q + Q.size + 1) ^ (db + 1) := by ring
  have hW1 : E.totalFanIn ≤ Cb * (q + Q.size + 1) ^ (db + 1) := by
    calc E.totalFanIn ≤ Q.size * (Cb * (q + Q.size + 1) ^ db) := hE_wires
      _ ≤ (q + Q.size + 1) * (Cb * (q + Q.size + 1) ^ db) := Nat.mul_le_mul_right _ (by omega)
      _ = Cb * (q + Q.size + 1) ^ (db + 1) := by ring
  have hP1 : E.size + Q.size + 1 ≤ (Cb + 2) * (q + Q.size + 1) ^ (db + 1) := by nlinarith
  have hP2 : E.totalFanIn + 1 ≤ (Cb + 1) * (q + Q.size + 1) ^ (db + 1) := by nlinarith
  have hP3 : q + E.size + 2 ≤ (Cb + 2) * (q + Q.size + 1) ^ (db + 1) := by nlinarith
  calc (Circuit.encCode Unbounded.encExtOp E.code).length
      ≤ 32 * (E.size + Q.size + 1) * (E.totalFanIn + 1) * (q + E.size + 2) := hlen
    _ ≤ 32 * ((Cb + 2) * (q + Q.size + 1) ^ (db + 1)) *
          ((Cb + 1) * (q + Q.size + 1) ^ (db + 1)) *
          ((Cb + 2) * (q + Q.size + 1) ^ (db + 1)) := by gcongr
    _ = K * (q + Q.size + 1) ^ ((db + 1) * 3) := by dsimp only [K]; ring
    _ ≤ K * (q + Q.size + 1) ^ ((db + 2) * 3) :=
        Nat.mul_le_mul_left K (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega))

private theorem size_add_totalFanIn_le_length_encCode {q m : ℕ}
    (c : Circuit Unbounded.extSignature q m) :
    c.size + c.totalFanIn ≤ (Circuit.encCode Unbounded.encExtOp c.code).length := by
  have hprog : ∀ {g : ℕ} (p : Program Unbounded.extSignature q g),
      g + p.cost Unbounded.ExtOp.arity ≤
        (encList (Circuit.encGate Unbounded.encExtOp) p.code).length := by
    intro g p
    induction p with
    | empty => simp [Program.code_empty]
    | @gate g p line ih =>
      rw [Program.cost_gate, Program.code_gate, length_encList, List.map_append,
        List.sum_append, ← length_encList]
      have hgate : 1 + Unbounded.ExtOp.arity line.op ≤
          2 * (Circuit.encGate Unbounded.encExtOp line.code).length + 1 := by
        have hws : Unbounded.ExtOp.arity line.op ≤ (encList encNat line.code.2).length := by
          simpa only [Line.length_code_snd] using length_le_length_encList encNat line.code.2
        rw [Circuit.encGate, length_encProd, Line.code_fst]
        omega
      simp only [List.map_cons, List.sum_cons, List.map_nil, List.sum_nil, Nat.add_zero]
      omega
  have hp := hprog c.program
  change c.size + c.totalFanIn ≤
      (encList (Circuit.encGate Unbounded.encExtOp) c.code.1).length at hp
  rw [Circuit.encCode, length_encProd]
  omega

private theorem nthRoot_poly_le_ceil_rpow (K d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    let r := Nat.ceil ((d + 2 : ℝ) / ε)
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ n : ℕ, N₀ ≤ n → r.nthRoot (K * (n + 1) ^ d) ≤ ⌈(n : ℝ) ^ ε⌉₊ := by
  intro r
  have hr_ge : (d + 2 : ℝ) / ε ≤ r := Nat.le_ceil _
  have hr_pos : 1 ≤ r := Nat.ceil_pos.2 (by positivity)
  have hr_mul : (d + 2 : ℝ) ≤ (r : ℝ) * ε := by
    have hmul := mul_le_mul_of_nonneg_right hr_ge hε.le
    rwa [div_mul_cancel₀ _ hε.ne'] at hmul
  have hexp : (d : ℝ) + 1 ≤ ε * (r : ℝ) := by linarith
  refine ⟨max 1 (K * 2 ^ d + 1), le_max_left _ _, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := (le_max_left _ _).trans hn
  have hnK : K * 2 ^ d + 1 ≤ n := (le_max_right _ _).trans hn
  have hpoly : K * (n + 1) ^ d ≤ K * 2 ^ d * n ^ d := by
    have h2 : n + 1 ≤ 2 * n := by omega
    calc K * (n + 1) ^ d ≤ K * (2 * n) ^ d := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2 d)
      _ = K * 2 ^ d * n ^ d := by rw [mul_pow, mul_assoc]
  have hlt_nat : K * (n + 1) ^ d < n ^ (d + 1) := by
    have hpos_nd : 0 < n ^ d := Nat.pow_pos (by omega)
    calc K * (n + 1) ^ d ≤ K * 2 ^ d * n ^ d := hpoly
      _ < n * n ^ d := Nat.mul_lt_mul_of_pos_right (by omega) hpos_nd
      _ = n ^ (d + 1) := by rw [pow_succ']
  have hrpow : ((n ^ (d + 1) : ℕ) : ℝ) ≤ (⌈(n : ℝ) ^ ε⌉₊ : ℝ) ^ r := by
    have h1 : (n : ℝ) ^ ((d + 1 : ℕ) : ℝ) ≤ (n : ℝ) ^ (ε * (r : ℝ)) := by
      refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) ?_
      push_cast; exact hexp
    have h2 : (n : ℝ) ^ (ε * (r : ℝ)) = ((n : ℝ) ^ ε) ^ (r : ℝ) := by
      rw [Real.rpow_mul (by positivity)]
    have h3 : ((n : ℝ) ^ ε) ^ (r : ℝ) ≤ ((⌈(n : ℝ) ^ ε⌉₊ : ℝ) ^ r) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow (by positivity) (Nat.le_ceil _) (by positivity)
    rw [Real.rpow_natCast] at h1
    exact_mod_cast h1.trans (h2 ▸ h3)
  have hpow_nat : K * (n + 1) ^ d < (⌈(n : ℝ) ^ ε⌉₊ + 1) ^ r := by
    have hle : n ^ (d + 1) ≤ ⌈(n : ℝ) ^ ε⌉₊ ^ r := by exact_mod_cast hrpow
    have hlt2 := hlt_nat.trans_le hle
    exact hlt2.trans_le (Nat.pow_le_pow_left (Nat.le_succ _) r)
  have hroot := (Nat.nthRoot_lt_iff (Nat.ne_of_gt hr_pos)).2 hpow_nat
  omega

private theorem exists_uniformQueryCircuits {α : Type} (enc : α ↪ List Bool) (q p : Polynomial ℕ)
    {V : α × List Bool → Bool} (hV : ComputableInPolyTime V (encProd enc encBits) encBool) :
    ∃ circuits : ∀ N : ℕ, Circuit Boolean.signature N 1,
      ComputableInPolyTime (fun N => (circuits N).code) encUnary Boolean.encCode ∧
      (∀ z : α × List Bool,
        (circuits (encProd enc encBits z).length).eval Boolean.interpretation
          (fun i => (encProd enc encBits z)[i]) 0 =
          V (z.1, z.2.take (q.eval (enc z.1).length + p.eval (enc z.1).length))) ∧
      PolynomiallyBounded (fun N => (circuits N).size) := by
  open ComputableInPolyTime in
  let V' : α × List Bool → Bool := fun z =>
    V (z.1, z.2.take (q.eval (enc z.1).length + p.eval (enc z.1).length))
  have hV' : ComputableInPolyTime V' (encProd enc encBits) encBool := by
    have hn_len : ComputableInPolyTime (fun z : α × List Bool => (enc z.1).length)
        (encProd enc encBits) encUnary :=
      (encoding_length enc).comp (fst enc encBits)
    have htakeLen : ComputableInPolyTime
        (fun z : α × List Bool => q.eval (enc z.1).length + p.eval (enc z.1).length)
        (encProd enc encBits) encUnary :=
      unary_add.comp (((unary_eval q).comp hn_len).prod ((unary_eval p).comp hn_len))
    exact hV.comp ((fst enc encBits).prod (bitsTakeWithInput (snd enc encBits) htakeLen))
  obtain ⟨circuits, hcircuits_poly, hcircuits_ev⟩ := CircuitValue.exists_uniformCircuits hV'
  have hcirc_sz_poly : PolynomiallyBounded (fun N => (circuits N).size) := by
    obtain ⟨C, d, hbd⟩ := hcircuits_poly.polyBounded_length.exists_le
    refine polynomiallyBounded_iff_le.2 ⟨C, d, fun N => ?_⟩
    have h1 : (circuits N).code.1.length ≤
        (encList (Circuit.encGate Boolean.encOp) (circuits N).code.1).length :=
      SizedListEncoding.length_le (encA := Circuit.encGate Boolean.encOp)
        (encL := encList (Circuit.encGate Boolean.encOp)) _
    rw [Circuit.length_code_fst] at h1
    have hsz : (circuits N).size ≤ (Circuit.encCode Boolean.encOp (circuits N).code).length := by
      rw [Circuit.encCode, length_encProd]
      omega
    have hN := hbd N
    simp only [encUnary_apply, List.length_replicate] at hN
    exact hsz.trans hN
  exact ⟨circuits, hcircuits_poly, hcircuits_ev, hcirc_sz_poly⟩

private theorem eventually_mul_pow_le_two_pow_ceil_rpow (K_ov d_ov : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ M_poly : ℕ, 1 ≤ M_poly ∧ ∀ n : ℕ, M_poly ≤ n →
      K_ov * (n + 1) ^ d_ov ≤ 2 ^ ⌈(n : ℝ) ^ ε⌉₊ := by
  let r_dom : ℕ := Nat.ceil ((1 : ℝ) / ε)
  have hrdom_pos : 1 ≤ r_dom := Nat.ceil_pos.2 (by positivity)
  have hrdom_mul : 1 ≤ (r_dom : ℝ) * ε := by
    have hmul := mul_le_mul_of_nonneg_right (Nat.le_ceil (1 / ε)) hε.le
    rwa [div_mul_cancel₀ 1 hε.ne'] at hmul
  have hev_dom : ∀ᶠ m : ℕ in atTop, K_ov * (m + 1) ^ (r_dom * d_ov) < 2 ^ m :=
    PolynomiallyBounded.eventually_lt_two_pow
      (f := fun m => K_ov * (m + 1) ^ (r_dom * d_ov)) (by fun_prop)
  obtain ⟨M₁, hM₁⟩ := eventually_atTop.1 hev_dom
  let M_poly : ℕ := max 1 ((max M₁ 1) ^ r_dom)
  refine ⟨M_poly, le_max_left _ _, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := (le_max_left _ _).trans hn
  have hnM : (max M₁ 1) ^ r_dom ≤ n := (le_max_right _ _).trans hn
  have hceil_ge_M₁ : M₁ ≤ ⌈(n : ℝ) ^ ε⌉₊ := by
    have hbase0 : ((max M₁ 1 : ℕ) : ℝ) ^ (r_dom : ℝ) ≤ (n : ℝ) := by
      rw [Real.rpow_natCast]; exact_mod_cast hnM
    have hbase : (max (M₁ : ℝ) 1) ^ (r_dom : ℝ) ≤ (n : ℝ) := by
      simpa only [Nat.cast_max, Nat.cast_one] using hbase0
    have hpow : max (M₁ : ℝ) 1 ≤ (n : ℝ) ^ ε := by
      have h1 : max (M₁ : ℝ) 1 = (max (M₁ : ℝ) 1 ^ (r_dom : ℝ)) ^ (1 / (r_dom : ℝ)) := by
        rw [← Real.rpow_mul (by positivity), mul_one_div_cancel (by positivity), Real.rpow_one]
      have h2 : (max (M₁ : ℝ) 1 ^ (r_dom : ℝ)) ^ (1 / (r_dom : ℝ)) ≤
          (n : ℝ) ^ (1 / (r_dom : ℝ)) :=
        Real.rpow_le_rpow (by positivity) hbase (by positivity)
      have h3 : (n : ℝ) ^ (1 / (r_dom : ℝ)) ≤ (n : ℝ) ^ ε := by
        refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) ?_
        have hdiv : 1 ≤ (r_dom : ℝ) * ε := hrdom_mul
        exact (div_le_iff₀ (by positivity : (0 : ℝ) < r_dom)).2 (by linarith)
      exact h1.trans_le (h2.trans h3)
    have hM_le : (M₁ : ℝ) ≤ max (M₁ : ℝ) 1 := le_max_left _ _
    have h_ceil : (M₁ : ℝ) ≤ (⌈(n : ℝ) ^ ε⌉₊ : ℝ) := hM_le.trans (hpow.trans (Nat.le_ceil _))
    exact_mod_cast h_ceil
  have hpow_n : n + 1 ≤ (⌈(n : ℝ) ^ ε⌉₊ + 1) ^ r_dom := by
    have h1 : (n : ℝ) ≤ (⌈(n : ℝ) ^ ε⌉₊ : ℝ) ^ r_dom := by
      have ha : (n : ℝ) = ((n : ℝ) ^ ε) ^ (1 / ε) := by
        rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hε.ne', Real.rpow_one]
      have hc : 1 ≤ (n : ℝ) ^ ε := Real.one_le_rpow (by exact_mod_cast hn1) hε.le
      have h_exp := Real.rpow_le_rpow_of_exponent_le hc (Nat.le_ceil (1 / ε))
      have he : ((n : ℝ) ^ ε) ^ (r_dom : ℝ) ≤ (⌈(n : ℝ) ^ ε⌉₊ : ℝ) ^ r_dom := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow (by positivity) (Nat.le_ceil _) (by positivity)
      exact_mod_cast (ha.trans_le (h_exp.trans he))
    have hnat : n ≤ ⌈(n : ℝ) ^ ε⌉₊ ^ r_dom := by exact_mod_cast h1
    have hpow_ge : ⌈(n : ℝ) ^ ε⌉₊ ^ r_dom + 1 ≤ (⌈(n : ℝ) ^ ε⌉₊ + 1) ^ r_dom := by
      have hr_eq : r_dom = (r_dom - 1) + 1 := (Nat.sub_add_cancel hrdom_pos).symm
      have hlt : ⌈(n : ℝ) ^ ε⌉₊ ^ r_dom < (⌈(n : ℝ) ^ ε⌉₊ + 1) ^ r_dom := by
        rw [hr_eq]
        exact Nat.pow_lt_pow_left (Nat.lt_succ_self _) (Nat.succ_ne_zero _)
      omega
    omega
  calc K_ov * (n + 1) ^ d_ov
      ≤ K_ov * ((⌈(n : ℝ) ^ ε⌉₊ + 1) ^ r_dom) ^ d_ov :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hpow_n d_ov)
    _ = K_ov * (⌈(n : ℝ) ^ ε⌉₊ + 1) ^ (r_dom * d_ov) := by rw [← pow_mul]
    _ ≤ 2 ^ ⌈(n : ℝ) ^ ε⌉₊ := (hM₁ _ hceil_ge_M₁).le

private theorem satCount_queryCircuit_eq {α : Type} (enc : α ↪ List Bool) (q p : Polynomial ℕ)
    {V : α × List Bool → Bool}
    (circuits : ∀ N : ℕ, Circuit Boolean.signature N 1)
    (hcircuits_ev : ∀ z : α × List Bool,
      (circuits (encProd enc encBits z).length).eval Boolean.interpretation
        (fun i => (encProd enc encBits z)[i]) 0 =
        V (z.1, z.2.take (q.eval (enc z.1).length + p.eval (enc z.1).length)))
    (a : α) (w : List Bool) (y : BitString (q.eval (enc a).length))
    (hy_unf : undelimit w = List.ofFn y) :
    (queryCircuit (circuits ((delimit (enc a) ++ undelimit w).length +
        (p + Polynomial.X + 1).eval (enc a).length))).satCount Boolean.interpretation =
      (#{r : BitString (p.eval (enc a).length) |
        V (a, List.ofFn y ++ List.ofFn r) = true}) * 2 ^ ((enc a).length + 1) := by
  classical
  let n : ℕ := (enc a).length
  let m : ℕ := (p + Polynomial.X + 1).eval n
  let q_n : ℕ := q.eval n
  let pref : List Bool := delimit (enc a) ++ undelimit w
  let Q_w : Circuit Boolean.signature m 1 := queryCircuit (circuits (pref.length + m))
  have hm_ge : p.eval n + (n + 1) = m := by
    simp only [m, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
    omega
  have hcirc_congr {N₁ N₂ : ℕ} (hN : N₁ = N₂)
      (x₁ : BitString N₁) (x₂ : BitString N₂)
      (hx : ∀ (i : ℕ) (h₁ : i < N₁) (h₂ : i < N₂), x₁ ⟨i, h₁⟩ = x₂ ⟨i, h₂⟩) :
      (circuits N₁).eval Boolean.interpretation x₁ 0 =
        (circuits N₂).eval Boolean.interpretation x₂ 0 := by
    subst hN
    congr 1; funext i; exact hx i.val i.isLt i.isLt
  have heval_pt (r' : BitString m) :
      Q_w.eval Boolean.interpretation r' 0 =
        V (a, List.ofFn y ++ List.ofFn fun i : Fin (p.eval n) =>
          r' ⟨i.val, by omega⟩) := by
    let r₀ : BitString (p.eval n) := fun i => r' ⟨i.val, by omega⟩
    let tail : List Bool := List.ofFn y ++ List.ofFn r'
    have htake : tail.take (q_n + p.eval n) = List.ofFn y ++ List.ofFn r₀ := by
      refine List.ext_getElem ?_ fun k hk₁ hk₂ => ?_
      · simp only [tail, List.length_take, List.length_append, List.length_ofFn]
        dsimp only [q_n, n, m] at hm_ge ⊢
        omega
      · simp only [tail, List.getElem_take, List.getElem_append, List.length_ofFn]
        split_ifs with hlt
        · rfl
        · simp only [List.getElem_ofFn, r₀]
    have hlen_eq : (encProd enc encBits (a, tail)).length = pref.length + m := by
      simp only [length_encProd, length_delimit, encBits_apply, pref, List.length_append, hy_unf,
        tail, List.length_ofFn]
      change 2 * n + 1 + (q_n + m) = 2 * n + 1 + q_n + m
      omega
    have hx_eq (i : ℕ) (h₁ : i < (encProd enc encBits (a, tail)).length)
        (h₂ : i < pref.length + m) :
        (encProd enc encBits (a, tail))[i] =
          Fin.append (fun j : Fin pref.length => pref[j.val]) r' ⟨i, h₂⟩ := by
      have happ : encProd enc encBits (a, tail) = pref ++ List.ofFn r' := by
        rw [encProd_apply, encBits_apply]
        simp only [pref, hy_unf, tail, List.append_assoc]
      simp_rw [happ]
      rw [List.getElem_append]
      split_ifs with hlt
      · have hcast : (⟨i, h₂⟩ : Fin (pref.length + m)) = Fin.castAdd m ⟨i, hlt⟩ := rfl
        rw [hcast, Fin.append_left]
      · have him : i - pref.length < m := by omega
        have hcast : (⟨i, h₂⟩ : Fin (pref.length + m)) =
            Fin.natAdd pref.length ⟨i - pref.length, him⟩ := by
          ext; simp; omega
        rw [hcast, Fin.append_right, List.getElem_ofFn]
    have h1 := eval_queryCircuit (circuits (pref.length + m)) r'
    have h2 := hcircuits_ev (a, tail)
    have h3 := hcirc_congr hlen_eq.symm
      (Fin.append (fun j : Fin pref.length => pref[j.val]) r')
      (fun i => (encProd enc encBits (a, tail))[i])
      (fun i h₁ h₂ => (hx_eq i h₂ h₁).symm)
    dsimp only [Q_w]
    rw [h1, h3, h2, htake]
  let splitEquiv : BitString m ≃ BitString (p.eval n) × BitString (n + 1) :=
    { toFun := fun r' =>
        (fun i => r' ⟨i.val, by omega⟩, fun j => r' ⟨p.eval n + j.val, by omega⟩)
      invFun := fun rp => fun k =>
        if hk : k.val < p.eval n then rp.1 ⟨k.val, hk⟩
        else rp.2 ⟨k.val - p.eval n, by omega⟩
      left_inv := fun r' => by
        funext k
        dsimp only
        split_ifs with hk
        · rfl
        · congr 1; ext; dsimp; omega
      right_inv := fun rp => by
        ext i
        · simp
        · dsimp only
          have hlt : ¬ (p.eval n + i.val < p.eval n) := by omega
          rw [dite_eq_right hlt]
          exact congrArg rp.2 (Fin.ext (by dsimp only; omega)) }
  unfold Circuit.satCount
  have hcard := Finset.card_equiv splitEquiv
    (s := Finset.univ.filter fun r' : BitString m =>
      Q_w.eval Boolean.interpretation r' 0 = true)
    (t := (Finset.univ.filter fun r : BitString (p.eval n) =>
      V (a, List.ofFn y ++ List.ofFn r) = true) ×ˢ
      (Finset.univ : Finset (BitString (n + 1))))
    fun r' => by
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, and_true, heval_pt r']
      rfl
  rw [hcard, Finset.card_product, Finset.card_univ, BitString.card]

private theorem exists_tc0_query_k_tot (q p : Polynomial ℕ)
    {circuits : ∀ N : ℕ, Circuit Boolean.signature N 1}
    (hcirc_sz_poly : PolynomiallyBounded (fun N => (circuits N).size)) (cE kE : ℕ) :
    let m_len : ℕ → ℕ := fun n => (p + Polynomial.X + 1).eval n
    let L_pref : ℕ → ℕ := fun n => 2 * n + 1 + q.eval n
    let s_Q : ℕ → ℕ := fun n => L_pref n + (circuits (L_pref n + m_len n)).size + 1
    let L_E : ℕ → ℕ := fun n => cE * (m_len n + s_Q n + 1) ^ kE
    let c1_cap : ℕ → ℕ := fun n =>
      35 * (16 * (L_E n + 8 * s_Q n + 1) + 3) * (16 * (L_E n + 17 * s_Q n) + 17) *
        (16 * m_len n + (16 * (L_E n + 8 * s_Q n + 1) + 1) + 2)
    let c2_cap : ℕ → ℕ := fun n =>
      35 * (L_E n + 2) * (L_E n + 1) * (m_len n + L_E n + 2)
    ∃ k_tot : ℕ,
      (∀ n : ℕ, c1_cap n ≤ (16 * m_len n + 1) ^ k_tot) ∧
      (∀ n : ℕ, c2_cap n ≤ (m_len n + 1) ^ k_tot) ∧
      PolynomiallyBounded L_E := by
  intro m_len L_pref s_Q L_E c1_cap c2_cap
  have hm_ge (n : ℕ) : p.eval n + (n + 1) = m_len n := by
    simp [m_len, Polynomial.eval_add]
    omega
  have hm_ge1 (n : ℕ) : 1 ≤ m_len n := by have := hm_ge n; omega
  have hm_ge_n1 (n : ℕ) : n + 1 ≤ m_len n := by have := hm_ge n; omega
  have hm_poly : PolynomiallyBounded m_len := by dsimp [m_len]; fun_prop
  have hLp_poly : PolynomiallyBounded L_pref := by dsimp [L_pref]; fun_prop
  have hsQ_poly : PolynomiallyBounded s_Q := by
    have hcsz : PolynomiallyBounded (fun n => (circuits (L_pref n + m_len n)).size) :=
      hcirc_sz_poly.comp (hLp_poly.add hm_poly)
    dsimp [s_Q]
    fun_prop
  have hLE_poly : PolynomiallyBounded L_E := by dsimp [L_E]; fun_prop
  have hc1_poly : PolynomiallyBounded c1_cap := by dsimp [c1_cap]; fun_prop
  have hc2_poly : PolynomiallyBounded c2_cap := by dsimp [c2_cap]; fun_prop
  obtain ⟨C_tot, d_tot, hCtot_le⟩ := polynomiallyBounded_iff_le.1 (hc1_poly.add hc2_poly)
  let k_tot : ℕ := C_tot.size + d_tot
  have hpow_bd (n : ℕ) {b M : ℕ} (hb : b ≤ C_tot * (n + 1) ^ d_tot)
      (h2 : 2 ≤ M) (hn : n + 1 ≤ M) : b ≤ M ^ k_tot := by
    have hC : C_tot ≤ M ^ C_tot.size := (Nat.lt_size_self C_tot).le.trans (Nat.pow_le_pow_left h2 _)
    calc b ≤ C_tot * (n + 1) ^ d_tot := hb
      _ ≤ M ^ C_tot.size * M ^ d_tot := Nat.mul_le_mul hC (Nat.pow_le_pow_left hn _)
      _ = M ^ k_tot := (pow_add _ _ _).symm
  refine ⟨k_tot, fun n => ?_, fun n => ?_, hLE_poly⟩
  · exact hpow_bd n ((Nat.le_add_right _ _).trans (hCtot_le n))
      (by have := hm_ge1 n; omega) (by have := hm_ge_n1 n; omega)
  · exact hpow_bd n ((Nat.le_add_left _ _).trans (hCtot_le n))
      (by have := hm_ge1 n; omega) (by have := hm_ge_n1 n; omega)

private theorem mem_NTIME_subexp_of_two_gapCAPP_deciders
    {α : Type} (enc : α ↪ List Bool) {ε : ℝ} (hε : 0 < ε)
    {r C_m d_m N₀ : ℕ} (hr_pos : 1 ≤ r)
    (hroot : ∀ n : ℕ, N₀ ≤ n → r.nthRoot ((16 * C_m) * (n + 1) ^ d_m) ≤ ⌈(n : ℝ) ^ ε⌉₊)
    {ℓ_raw : α → ℕ} {ℓ_len : ℕ → ℕ}
    (hℓ_eq : ∀ a, ℓ_raw a = ℓ_len (enc a).length)
    (hℓ_len_poly : PolynomiallyBounded ℓ_len)
    (hℓ_raw_poly : ComputableInPolyTime ℓ_raw enc encUnary)
    {ok : α × List Bool → Bool}
    (hok_poly : ComputableInPolyTime ok (encProd enc encBits) encBool)
    {c₁Fn c₂Fn : α × List Bool → Σ n, Circuit Unbounded.extSignature n 1}
    (hc₁_poly : ComputableInPolyTime c₁Fn (encProd enc encBits) (Unbounded.encExtCircuit 1))
    (hc₂_poly : ComputableInPolyTime c₂Fn (encProd enc encBits) (Unbounded.encExtCircuit 1))
    (hc₁_arity : ∀ p, (c₁Fn p).1 ≤ (16 * C_m) * ((enc p.1).length + 1) ^ d_m)
    (hc₂_arity : ∀ p, (c₂Fn p).1 ≤ (16 * C_m) * ((enc p.1).length + 1) ^ d_m)
    {dec₁ dec₂ : (Σ n, Circuit Unbounded.extSignature n 1) → Bool}
    {T₁ T₂ : (Σ n, Circuit Unbounded.extSignature n 1) → ℕ} {C₁ C₂ : ℕ}
    (hdec₁O : ComputableInO dec₁ (Unbounded.encExtCircuit 1) encBool T₁ T₁)
    (hdec₂O : ComputableInO dec₂ (Unbounded.encExtCircuit 1) encBool T₂ T₂)
    (hT₁_le : ∀ p, T₁ (c₁Fn p) ≤ C₁ * 2 ^ r.nthRoot (c₁Fn p).1 + C₁)
    (hT₂_le : ∀ p, T₂ (c₂Fn p) ≤ C₂ * 2 ^ r.nthRoot (c₂Fn p).1 + C₂) :
    {a : α | ∃ w : List Bool, w.length = ℓ_raw a ∧
      (if ok (a, w) = true then (if dec₁ (c₁Fn (a, w)) = true then false else dec₂ (c₂Fn (a, w)))
        else false) = true} ∈
      NTIME enc fun n => 2 ^ ⌈(n : ℝ) ^ ε⌉₊ := by
  classical
  obtain ⟨Tℓ, Sℓ, hTℓ, _, hℓO⟩ := hℓ_raw_poly.exists_computableInO
  obtain ⟨Tok, Sok, hTok, _, hokO⟩ := hok_poly.exists_computableInO
  obtain ⟨Tc1, Sc1, hTc1, _, hc1O⟩ := hc₁_poly.exists_computableInO
  obtain ⟨Tc2, Sc2, hTc2, _, hc2O⟩ := hc₂_poly.exists_computableInO
  let V_mid : α × List Bool → Bool := fun z =>
    if ok z = true then (if dec₁ (c₁Fn z) = true then false else dec₂ (c₂Fn z)) else false
  have hdec1_comp := hdec₁O.comp hc1O
  have hdec2_comp := hdec₂O.comp hc2O
  have hVmid_O := (hokO.ite (hdec1_comp.ite (ComputableInO.const false) hdec2_comp)
    (ComputableInO.const false)).of_enc_eq (g := V_mid) fun _ => rfl
  let ovRaw : α × List Bool → ℕ := fun z =>
    (enc z.1).length + Tℓ z.1 + Tok z + Tc1 z + Tc2 z + (encProd enc encBits z).length
  obtain ⟨Cℓ, dℓ, hTℓ_le⟩ := hTℓ.exists_le
  obtain ⟨Cok, dok, hTok_le⟩ := hTok.exists_le
  obtain ⟨Cc1, dc1, hTc1_le⟩ := hTc1.exists_le
  obtain ⟨Cc2, dc2, hTc2_le⟩ := hTc2.exists_le
  obtain ⟨Cℓv, dℓv, hℓv_le⟩ := polynomiallyBounded_iff_le.1 hℓ_len_poly
  let P_pair : ℕ → ℕ := fun n => 2 * n + 1 + Cℓv * (n + 1) ^ dℓv + 1
  let P_ov : ℕ → ℕ := fun n =>
    n + Cℓ * (n + 1) ^ dℓ + Cok * (P_pair n) ^ dok +
      Cc1 * (P_pair n) ^ dc1 + Cc2 * (P_pair n) ^ dc2 + P_pair n
  have hPov_poly : PolynomiallyBounded P_ov := by dsimp [P_ov, P_pair]; fun_prop
  obtain ⟨K_ov, d_ov, hKov_le⟩ := polynomiallyBounded_iff_le.1 hPov_poly
  obtain ⟨M_poly, -, hPov_dom⟩ := eventually_mul_pow_le_two_pow_ceil_rpow K_ov d_ov hε
  let M₀ : ℕ := max N₀ M_poly
  have hfin_aw :
      {p : α × List Bool | (enc p.1).length < M₀ ∧ p.2.length = ℓ_raw p.1}.Finite := by
    let words : Finset (List Bool) :=
      ((List.range (2 * M₀ + 1 + Cℓv * (M₀ + 1) ^ dℓv + 1)).flatMap BitString.enumList).toFinset
    refine ((words.finite_toSet.preimage (encProd enc encBits).injective.injOn)).subset ?_
    rintro ⟨a, w⟩ ⟨ha, hw⟩
    dsimp only [Set.mem_ofPred_eq] at ha hw
    simp only [Set.mem_preimage, Finset.mem_coe, List.mem_toFinset, List.mem_flatMap,
      List.mem_range, BitString.mem_enumList, words]
    refine ⟨(encProd enc encBits (a, w)).length, ?_, rfl⟩
    rw [length_encProd, encBits_apply]
    have h1 : ℓ_raw a ≤ Cℓv * ((enc a).length + 1) ^ dℓv :=
      (hℓ_eq a).trans_le (hℓv_le (enc a).length)
    have h2 : Cℓv * ((enc a).length + 1) ^ dℓv ≤ Cℓv * (M₀ + 1) ^ dℓv :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    dsimp only at hw ⊢
    omega
  let midRuntime : α × List Bool → ℕ := fun p =>
    (enc p.1).length + Tℓ p.1 + (Tok p + if ok p = true then Tc1 p + T₁ (c₁Fn p) +
      (if (dec₁ ∘ c₁Fn) p = true then (encProd enc encBits p).length else Tc2 p + T₂ (c₂Fn p))
      else (encProd enc encBits p).length)
  obtain ⟨C_mid_fin, hC_mid_fin⟩ := (hfin_aw.image midRuntime).exists_le
  let C_fin_bound : ℕ := max C_mid_fin (1 + C₁ + C₂)
  refine setOf_exists_mem_NTIME (C := C_fin_bound) hℓO hVmid_O fun a w hw => ?_
  by_cases hM₀ : M₀ ≤ (enc a).length
  · have hN₀ : N₀ ≤ (enc a).length := (le_max_left _ _).trans hM₀
    have hMp : M_poly ≤ (enc a).length := (le_max_right _ _).trans hM₀
    have hpair_le : (encProd enc encBits (a, w)).length + 1 ≤ P_pair (enc a).length := by
      rw [length_encProd, encBits_apply]
      dsimp only [P_pair]
      have hlen_w : ℓ_raw a ≤ Cℓv * ((enc a).length + 1) ^ dℓv :=
        (hℓ_eq a).trans_le (hℓv_le (enc a).length)
      omega
    have hnth_le {m T_val C : ℕ} (hT : T_val ≤ C * 2 ^ r.nthRoot m + C)
        (hm_b : m ≤ (16 * C_m) * ((enc a).length + 1) ^ d_m) :
        T_val ≤ C * 2 ^ ⌈((enc a).length : ℝ) ^ ε⌉₊ + C :=
      hT.trans (Nat.add_le_add_right (Nat.mul_le_mul_left C
        (Nat.pow_le_pow_right two_pos
          ((Nat.nthRoot_mono (Nat.ne_of_gt hr_pos) hm_b).trans (hroot _ hN₀)))) C)
    have hc1_le := hnth_le (hT₁_le (a, w)) (hc₁_arity (a, w))
    have hc2_le := hnth_le (hT₂_le (a, w)) (hc₂_arity (a, w))
    have hpow_dom : ovRaw (a, w) ≤ 2 ^ ⌈((enc a).length : ℝ) ^ ε⌉₊ := by
      have h1 : ovRaw (a, w) ≤ P_ov (enc a).length := by
        dsimp only [ovRaw, P_ov]
        have a1 := hTℓ_le a
        have a2 :=
          (hTok_le (a, w)).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hpair_le _))
        have a3 :=
          (hTc1_le (a, w)).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hpair_le _))
        have a4 :=
          (hTc2_le (a, w)).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hpair_le _))
        omega
      exact h1.trans ((hKov_le _).trans (hPov_dom _ hMp))
    have hmid_le : midRuntime (a, w) ≤ ovRaw (a, w) + T₁ (c₁Fn (a, w)) + T₂ (c₂Fn (a, w)) := by
      dsimp only [midRuntime, ovRaw]; split_ifs <;> omega
    have hC_ge : 1 + C₁ + C₂ ≤ C_fin_bound := le_max_right _ _
    change midRuntime (a, w) ≤ _
    have hbound : midRuntime (a, w) ≤
        (1 + C₁ + C₂) * 2 ^ ⌈((enc a).length : ℝ) ^ ε⌉₊ + (C₁ + C₂) := by
      linarith
    exact hbound.trans (Nat.add_le_add (Nat.mul_le_mul_right _ hC_ge) (by omega))
  · exact (hC_mid_fin _ ⟨(a, w), ⟨Nat.lt_of_not_le hM₀, hw⟩, rfl⟩).trans
      ((le_max_left _ _).trans (Nat.le_add_left _ _))

private theorem subexp_no_soundness_of_gapCAPP {m : ℕ}
    (Q_real : Circuit Boolean.signature m 1)
    (E : Circuit Unbounded.extSignature m Q_real.size)
    (c₂ : Circuit Unbounded.extSignature m 1)
    (hc2_agree : ∀ r' : BitString m,
      E.eval (Unbounded.extInterpretation majority) r' =
        Q_real.program.eval Boolean.interpretation r' →
      c₂.eval (Unbounded.extInterpretation majority) r' 0 =
        Q_real.eval Boolean.interpretation r' 0)
    (hno_y : 16 * Q_real.satCount Boolean.interpretation ≤ 2 ^ m)
    (hc1_lt : 3 * (orAmp 16 (verifyDeMorganExtGen Q_real E)).satCount
        (Unbounded.extInterpretation majority) < 2 * 2 ^ (16 * m))
    (hc2_gt : 2 ^ m < 3 * c₂.satCount (Unbounded.extInterpretation majority)) :
    False := by
  have hdm_lt : 12 * (verifyDeMorganExtGen Q_real E).satCount
      (Unbounded.extInterpretation majority) < 2 ^ m := by
    by_contra hge
    have hcheat := satCount_orAmp_cheating majority
      (C := verifyDeMorganExtGen Q_real E) (by omega)
    omega
  have hc2_sub : c₂.satCount (Unbounded.extInterpretation majority) ≤
      Q_real.satCount Boolean.interpretation +
        (verifyDeMorganExtGen Q_real E).satCount (Unbounded.extInterpretation majority) := by
    unfold Circuit.satCount
    refine (Finset.card_le_card fun r' hr' => ?_).trans (Finset.card_union_le _ _)
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hr' ⊢
    cases hdm : (verifyDeMorganExtGen Q_real E).eval
        (Unbounded.extInterpretation majority) r' 0 with
    | true => exact Or.inr rfl
    | false =>
      left
      have hE_r := (eval_verifyDeMorganExtGen_eq_false_iff majority Q_real E r').1 hdm
      rw [← hc2_agree r' hE_r]
      exact hr'
  omega

private theorem exists_subexp_ok_c1_c2_compilers
    {α : Type} (enc : α ↪ List Bool) (q p : Polynomial ℕ)
    (circuits : ∀ N : ℕ, Circuit Boolean.signature N 1)
    (hcircuits_poly : ComputableInPolyTime (fun N => (circuits N).code) encUnary Boolean.encCode)
    (d₀ : ℕ) (L_E : ℕ → ℕ) (hLE_u : ComputableInPolyTime L_E encUnary encUnary)
    (k_tot : ℕ)
    (hk_tot_c1 : ∀ n : ℕ,
      let m := (p + Polynomial.X + 1).eval n
      let s_Q := 2 * n + 1 + q.eval n + (circuits (2 * n + 1 + q.eval n + m)).size + 1
      35 * (16 * (L_E n + 8 * s_Q + 1) + 3) * (16 * (L_E n + 17 * s_Q) + 17) *
        (16 * m + (16 * (L_E n + 8 * s_Q + 1) + 1) + 2) ≤ (16 * m + 1) ^ k_tot)
    (hk_tot_c2 : ∀ n : ℕ,
      let m := (p + Polynomial.X + 1).eval n
      35 * (L_E n + 2) * (L_E n + 1) * (m + L_E n + 2) ≤ (m + 1) ^ k_tot) :
    let m_len : ℕ → ℕ := fun n => (p + Polynomial.X + 1).eval n
    let prefFn : α × List Bool → List Bool := fun z => delimit (enc z.1) ++ undelimit z.2
    let Q_real : ∀ z : α × List Bool, Circuit Boolean.signature (m_len (enc z.1).length) 1 :=
      fun z => queryCircuit (circuits ((prefFn z).length + m_len (enc z.1).length))
    let eCode : List Bool → List (Unbounded.ExtOp × List ℕ) × List ℕ :=
      fun w => Unbounded.decExtCode.decode (undelimit (dropDelimited w))
    ∃ (ok : α × List Bool → Bool)
      (c₁Circ : ∀ z : α × List Bool, Circuit Unbounded.extSignature (16 * m_len (enc z.1).length) 1)
      (c₂Circ : ∀ z : α × List Bool, Circuit Unbounded.extSignature (m_len (enc z.1).length) 1),
      let c₁Fn : α × List Bool → Σ n, Circuit Unbounded.extSignature n 1 :=
        fun z => ⟨16 * m_len (enc z.1).length, c₁Circ z⟩
      let c₂Fn : α × List Bool → Σ n, Circuit Unbounded.extSignature n 1 :=
        fun z => ⟨m_len (enc z.1).length, c₂Circ z⟩
      ComputableInPolyTime ok (encProd enc encBits) encBool ∧
      ComputableInPolyTime c₁Fn (encProd enc encBits) (Unbounded.encExtCircuit 1) ∧
      ComputableInPolyTime c₂Fn (encProd enc encBits) (Unbounded.encExtCircuit 1) ∧
      (∀ z, (c₁Circ z).depth ≤ d₀ + 6 ∧
        (Unbounded.encExtCircuit 1 (c₁Fn z)).length ≤ (16 * m_len (enc z.1).length + 1) ^ k_tot) ∧
      (∀ z, (c₂Circ z).depth ≤ d₀ + 1 ∧
        (Unbounded.encExtCircuit 1 (c₂Fn z)).length ≤ (m_len (enc z.1).length + 1) ^ k_tot) ∧
      (∀ z, ok z = true →
        (undelimit z.2).length = q.eval (enc z.1).length ∧
        ∃ E : Circuit Unbounded.extSignature (m_len (enc z.1).length) (Q_real z).size,
          E.code = eCode z.2 ∧
          c₁Circ z = orAmp 16 (verifyDeMorganExtGen (Q_real z) E) ∧
          (∀ r' : BitString (m_len (enc z.1).length),
            E.eval (Unbounded.extInterpretation majority) r' =
              (Q_real z).program.eval Boolean.interpretation r' →
            (c₂Circ z).eval (Unbounded.extInterpretation majority) r' 0 =
              (Q_real z).eval Boolean.interpretation r' 0)) ∧
      (∀ z (E : Circuit Unbounded.extSignature (m_len (enc z.1).length) (Q_real z).size),
        (undelimit z.2).length = q.eval (enc z.1).length →
        eCode z.2 = E.code →
        E.depth ≤ d₀ + 1 →
        (Circuit.encCode Unbounded.encExtOp E.code).length ≤ L_E (enc z.1).length →
        ok z = true) := by
  classical
  open ComputableInPolyTime in
  let p' : Polynomial ℕ := p + Polynomial.X + 1
  let m_len : ℕ → ℕ := fun n => p'.eval n
  let q_len : ℕ → ℕ := fun n => q.eval n
  have hm_ge1 (n : ℕ) : 1 ≤ m_len n := by
    simp only [m_len, p', Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]; omega
  let L_pref : ℕ → ℕ := fun n => 2 * n + 1 + q_len n
  let N_circ : ℕ → ℕ := fun n => L_pref n + m_len n
  let s_Q : ℕ → ℕ := fun n => L_pref n + (circuits (N_circ n)).size + 1
  let eCode : List Bool → List (Unbounded.ExtOp × List ℕ) × List ℕ := fun w =>
    Unbounded.decExtCode.decode (undelimit (dropDelimited w))
  let prefFn : α × List Bool → List Bool := fun z => delimit (enc z.1) ++ undelimit z.2
  let qCodeFn : α × List Bool → List (Boolean.Op × List ℕ) × List ℕ := fun z =>
    queryCircuitCode (prefFn z) (m_len (enc z.1).length)
      (circuits ((prefFn z).length + m_len (enc z.1).length)).code
  let ok : α × List Bool → Bool := fun z =>
    let n := (enc z.1).length
    let m := m_len n
    let ec := eCode z.2
    let qc := qCodeFn z
    decide ((undelimit z.2).length = q_len n) &&
    codeCheck Unbounded.extSignature m ec.1 &&
    decide (ec.2.length = qc.1.length) &&
    ec.2.all (fun i => decide (i < m + ec.1.length)) &&
    decide (rawCodeDepth m ec ≤ d₀ + 1) &&
    decide ((Circuit.encCode Unbounded.encExtOp ec).length ≤ L_E n)
  let encExtC := Circuit.encCode Unbounded.encExtOp
  have heCode_poly : ComputableInPolyTime eCode encBits encExtC :=
    Unbounded.decExtCode.computableInPolyTime.comp (undelimit.comp dropDelimited)
  have hpref_poly : ComputableInPolyTime prefFn (encProd enc encBits) encBits :=
    bitsAppend (delimit.comp (encoding_comp (fst enc encBits))) (undelimit.comp (snd enc encBits))
  have hn_len_p : ComputableInPolyTime (fun z : α × List Bool => (enc z.1).length)
      (encProd enc encBits) encUnary := (encoding_length enc).comp (fst enc encBits)
  have hm_p : ComputableInPolyTime (fun z : α × List Bool => m_len (enc z.1).length)
      (encProd enc encBits) encUnary := (unary_eval p').comp hn_len_p
  have hq_p : ComputableInPolyTime (fun z : α × List Bool => q_len (enc z.1).length)
      (encProd enc encBits) encUnary := (unary_eval q).comp hn_len_p
  have hN_p : ComputableInPolyTime
      (fun z : α × List Bool => (prefFn z).length + m_len (enc z.1).length)
      (encProd enc encBits) encUnary :=
    unary_add' (length_bits.comp hpref_poly) hm_p
  have hqCode_poly : ComputableInPolyTime qCodeFn (encProd enc encBits) Boolean.encCode :=
    computableInPolyTime_queryCircuitCode hpref_poly hm_p (hcircuits_poly.comp hN_p)
  have heCode_p : ComputableInPolyTime (fun z : α × List Bool => eCode z.2)
      (encProd enc encBits) encExtC := heCode_poly.comp (snd enc encBits)
  have hLE_p : ComputableInPolyTime (fun z : α × List Bool => L_E (enc z.1).length)
      (encProd enc encBits) encUnary := hLE_u.comp hn_len_p
  have hok_poly : ComputableInPolyTime ok (encProd enc encBits) encBool := by
    have g1 := decide_eq' (length_bits.comp (undelimit.comp (snd enc encBits))) hq_p
    have g2 := Cslib.Circuits.computableInPolyTime_codeCheck
      computableInPolyTime_extArity hm_p ((fst _ _).comp heCode_p)
    have g3 := decide_eq' ((length encNat).comp ((snd _ _).comp heCode_p))
      ((length Boolean.encGate).comp ((fst _ _).comp hqCode_poly))
    have hbound := unary_to_binary.comp
      (unary_add' hm_p
        ((length (Circuit.encGate Unbounded.encExtOp)).comp ((fst _ _).comp heCode_p)))
    have g4 := allWith (binary_lt' (snd _ _) (fst _ _)) hbound ((snd _ _).comp heCode_p)
    have g5 := unary_le' (computableInPolyTime_rawCodeDepth hm_p heCode_p) (const (d₀ + 1))
    have g6 := unary_le' ((encoding_length encExtC).comp heCode_p) hLE_p
    exact ((((g1.bool_and' g2).bool_and' g3).bool_and' g4).bool_and' g5).bool_and' g6
  let Q_real (z : α × List Bool) :
      Circuit Boolean.signature (m_len (enc z.1).length) 1 :=
    queryCircuit (circuits ((prefFn z).length + m_len (enc z.1).length))
  have hQ_real_code (z : α × List Bool) : (Q_real z).code = qCodeFn z := queryCircuit_code _
  have hQ_real_sz (z : α × List Bool) : (Q_real z).size = (qCodeFn z).1.length := by
    rw [← hQ_real_code z, Circuit.length_code_fst]
  have hQ_real_pos (z : α × List Bool) : 1 ≤ (Q_real z).size := by
    dsimp only [Q_real]; rw [size_queryCircuit]; omega
  have hok_spec (z : α × List Bool) (hok : ok z = true) :
      (undelimit z.2).length = q_len (enc z.1).length ∧
      codeCheck Unbounded.extSignature (m_len (enc z.1).length) (eCode z.2).1 = true ∧
      (eCode z.2).2.length = (Q_real z).size ∧
      (∀ i ∈ (eCode z.2).2, i < m_len (enc z.1).length + (eCode z.2).1.length) ∧
      rawCodeDepth (m_len (enc z.1).length) (eCode z.2) ≤ d₀ + 1 ∧
      (Circuit.encCode Unbounded.encExtOp (eCode z.2)).length ≤ L_E (enc z.1).length := by
    dsimp only [ok] at hok
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hok
    rcases hok with ⟨⟨⟨⟨⟨hqL, hc⟩, hlen⟩, hall⟩, hdep⟩, hlenE⟩
    exact ⟨hqL, hc, hlen.trans (hQ_real_sz z).symm, hall, hdep, hlenE⟩
  let E_opt (z : α × List Bool) :
      Option (Circuit Unbounded.extSignature (m_len (enc z.1).length) (Q_real z).size) :=
    Circuit.ofCode (m_len (enc z.1).length) (Q_real z).size (eCode z.2)
  have hE_isSome (z : α × List Bool) (hok : ok z = true) : (E_opt z).isSome = true := by
    rw [Circuit.isSome_ofCode_iff]
    have ⟨_, hc, hlen, hall, _, _⟩ := hok_spec z hok
    exact ⟨(Cslib.Circuits.codeCheck_eq_true_iff).1 hc, hlen, hall⟩
  let E_of (z : α × List Bool) (hok : ok z = true) :
      Circuit Unbounded.extSignature (m_len (enc z.1).length) (Q_real z).size :=
    (E_opt z).get (hE_isSome z hok)
  have hE_of_code (z : α × List Bool) (hok : ok z = true) : (E_of z hok).code = eCode z.2 :=
    Circuit.code_of_ofCode_eq_some (Option.some_get (hE_isSome z hok)).symm
  have hE_of_bounds (z : α × List Bool) (hok : ok z = true) :
      (E_of z hok).depth ≤ d₀ + 1 ∧
        (E_of z hok).size + (E_of z hok).totalFanIn ≤ L_E (enc z.1).length := by
    have ⟨_, _, _, _, hdep, hlenE⟩ := hok_spec z hok
    refine ⟨by rw [← rawCodeDepth_eq_depth, hE_of_code z hok]; exact hdep, ?_⟩
    have h1 := size_add_totalFanIn_le_length_encCode (E_of z hok)
    rw [hE_of_code z hok] at h1
    exact h1.trans hlenE
  let gLast (z : α × List Bool) : Fin (Q_real z).size :=
    ⟨(Q_real z).size - 1, by have := hQ_real_pos z; omega⟩
  let c₁Body (z : α × List Bool) : Circuit Unbounded.extSignature (m_len (enc z.1).length) 1 :=
    if hok : ok z = true then verifyDeMorganExtGen (Q_real z) (E_of z hok)
    else Circuit.wiring Unbounded.extSignature fun _ => ⟨0, hm_ge1 (enc z.1).length⟩
  let c₁Circ (z : α × List Bool) :
      Circuit Unbounded.extSignature (16 * m_len (enc z.1).length) 1 :=
    orAmp 16 (c₁Body z)
  let c₂Circ (z : α × List Bool) : Circuit Unbounded.extSignature (m_len (enc z.1).length) 1 :=
    if hok : ok z = true then
      (Circuit.wiring Unbounded.extSignature fun _ => gLast z).comp (E_of z hok)
    else Circuit.wiring Unbounded.extSignature fun _ => ⟨0, hm_ge1 (enc z.1).length⟩
  let c₁Fn : α × List Bool → Σ n, Circuit Unbounded.extSignature n 1 := fun z =>
    ⟨16 * m_len (enc z.1).length, c₁Circ z⟩
  let c₂Fn : α × List Bool → Σ n, Circuit Unbounded.extSignature n 1 := fun z =>
    ⟨m_len (enc z.1).length, c₂Circ z⟩
  have hc₁_poly : ComputableInPolyTime c₁Fn (encProd enc encBits) (Unbounded.encExtCircuit 1) := by
    have hdm : ComputableInPolyTime
        (fun z => verifyDeMorganExtGenCode (m_len (enc z.1).length) (qCodeFn z).1 (eCode z.2))
        (encProd enc encBits) encExtC :=
      computableInPolyTime_verifyDeMorganExtGenCode.comp
        (hm_p.prod (((fst _ _).comp hqCode_poly).prod heCode_p))
    have hc1Body_code :
        ComputableInPolyTime (fun z => (c₁Body z).code) (encProd enc encBits) encExtC := by
      refine (hok_poly.ite hdm
        (const (([], [0]) : List (Unbounded.ExtOp × List ℕ) × List ℕ))).of_enc_eq fun z => ?_
      refine congrArg encExtC ?_
      by_cases hok : ok z = true
      · dsimp only [c₁Body]
        rw [dite_eq_left hok, ite_eq_left hok,
          code_verifyDeMorganExtGen, hQ_real_code, hE_of_code z hok]
      · dsimp only [c₁Body]; rw [dite_eq_right hok, ite_eq_right hok, Circuit.code_wiring]; simp
    exact computableInPolyTime_orAmp 16 hm_p hc1Body_code
  have hc₂_poly : ComputableInPolyTime c₂Fn (encProd enc encBits) (Unbounded.encExtCircuit 1) := by
    have hsz : ComputableInPolyTime (fun z : α × List Bool => (qCodeFn z).1.length - 1)
        (encProd enc encBits) encNat :=
      unary_to_binary.comp (unary_sub.comp
        (((length Boolean.encGate).comp ((fst _ _).comp hqCode_poly)).prod (const 1)))
    have hreal : ComputableInPolyTime
        (fun z : α × List Bool =>
          Circuit.compCode (m_len (enc z.1).length) ([], [(qCodeFn z).1.length - 1]) (eCode z.2))
        (encProd enc encBits) encExtC :=
      Circuit.computableInPolyTime_compCode (unary_to_binary.comp hm_p)
        ((const []).prod ((ComputableInPolyTime.cons encNat).comp (hsz.prod (const []))))
        heCode_p
    refine (hm_p.prod (hok_poly.ite hreal
      (const (([], [0]) : List (Unbounded.ExtOp × List ℕ) × List ℕ)))).of_enc_eq fun z => ?_
    rw [Unbounded.encExtCircuit, Circuit.encCircuit_apply]
    refine congrArg (encProd encUnary encExtC) (Prod.ext rfl ?_)
    by_cases hok : ok z = true
    · dsimp only [c₂Fn, c₂Circ]
      rw [dite_eq_left hok, ite_eq_left hok, Circuit.code_comp, Circuit.code_wiring,
        hE_of_code z hok]
      simp [Circuit.compCode, gLast, hQ_real_sz]
    · dsimp only [c₂Fn, c₂Circ]; rw [dite_eq_right hok, ite_eq_right hok, Circuit.code_wiring]; simp
  refine ⟨ok, c₁Circ, c₂Circ, hok_poly, hc₁_poly, hc₂_poly, fun z => ?_, fun z => ?_,
    fun z hok => ?_, fun z E hqL hec hdep hlenE => ?_⟩
  · have hbody : (c₁Body z).depth ≤ d₀ + 5 ∧
        (c₁Body z).size ≤ L_E (enc z.1).length + 8 * s_Q (enc z.1).length + 1 ∧
        (c₁Body z).totalFanIn ≤ L_E (enc z.1).length + 17 * s_Q (enc z.1).length := by
      by_cases hok : ok z = true
      · have ⟨hqL_eq, _, _, _, _, _⟩ := hok_spec z hok
        have ⟨hE_dep, hE_sz⟩ := hE_of_bounds z hok
        have hpref_len : (prefFn z).length = L_pref (enc z.1).length := by
          simp [prefFn, L_pref, length_delimit, hqL_eq]
        have hQ_sz_eq : (Q_real z).size = s_Q (enc z.1).length := by
          dsimp only [Q_real, s_Q, N_circ]; rw [size_queryCircuit, hpref_len]
        have hc1_dep := (depth_verifyDeMorganExtGen_le (Q_real z) (E_of z hok)).trans
          (by omega : (E_of z hok).depth + 4 ≤ d₀ + 5)
        have hc1_sz := size_verifyDeMorganExtGen_le (Q_real z) (E_of z hok)
        have hc1_fi := totalFanIn_verifyDeMorganExtGen_le (Q_real z) (E_of z hok)
        dsimp only [c₁Body]; rw [dite_eq_left hok]
        exact ⟨hc1_dep, by omega, by omega⟩
      · dsimp only [c₁Body]; rw [dite_eq_right hok]
        rw [Circuit.depth_wiring, Circuit.size_wiring, Circuit.totalFanIn,
          Circuit.cost_program_wiring]
        omega
    refine ⟨(depth_orAmp_le 16 (c₁Body z)).trans (Nat.add_le_add_right hbody.1 1), ?_⟩
    refine (length_encExtCircuit_le _).trans (le_trans ?_ (hk_tot_c1 (enc z.1).length))
    dsimp only [c₁Fn, c₁Circ]; rw [size_orAmp, totalFanIn_orAmp]
    rcases hbody with ⟨_, hsz1, hfi1⟩
    dsimp only [s_Q, L_pref, N_circ, q_len, m_len, p'] at hsz1 hfi1 ⊢
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 35 (by omega)) (by omega)) (by omega)
  · have hbd : (c₂Circ z).depth ≤ d₀ + 1 ∧
        (c₂Circ z).size ≤ L_E (enc z.1).length ∧
        (c₂Circ z).totalFanIn ≤ L_E (enc z.1).length := by
      by_cases hok : ok z = true
      · have ⟨hE_dep, hE_sz⟩ := hE_of_bounds z hok
        dsimp only [c₂Circ]; rw [dite_eq_left hok]
        let w₂ : Circuit Unbounded.extSignature (m_len (enc z.1).length) 1 :=
          (Circuit.wiring Unbounded.extSignature fun _ => gLast z).comp (E_of z hok)
        have hdep2 : w₂.depth ≤ d₀ + 1 :=
          (Circuit.depth_comp_le _ _).trans (by simpa [w₂, Circuit.depth_wiring] using hE_dep)
        have hsz2 : w₂.size = (E_of z hok).size := by
          simp [w₂, Circuit.size_comp, Circuit.size_wiring]
        have hfi2 : w₂.totalFanIn = (E_of z hok).totalFanIn := by
          rw [Circuit.totalFanIn, Circuit.cost_program_comp, Circuit.cost_program_wiring, add_zero]
          rfl
        change w₂.depth ≤ d₀ + 1 ∧
          w₂.size ≤ L_E (enc z.1).length ∧ w₂.totalFanIn ≤ L_E (enc z.1).length
        exact ⟨hdep2, by omega, by omega⟩
      · dsimp only [c₂Circ]; rw [dite_eq_right hok]
        rw [Circuit.depth_wiring, Circuit.size_wiring, Circuit.totalFanIn,
          Circuit.cost_program_wiring]
        omega
    refine ⟨hbd.1, (length_encExtCircuit_le _).trans
      (le_trans ?_ (hk_tot_c2 (enc z.1).length))⟩
    rcases hbd with ⟨_, hsz2, hfi2⟩
    dsimp only [m_len, p'] at hsz2 hfi2 ⊢
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 35 (by omega)) (by omega)) (by omega)
  · refine ⟨(hok_spec z hok).1, E_of z hok, hE_of_code z hok, ?_, fun r' hE_r => ?_⟩
    · dsimp only [c₁Circ, c₁Body]; rw [dite_eq_left hok]
    · have hdef : c₂Circ z =
          (Circuit.wiring Unbounded.extSignature fun _ => gLast z).comp (E_of z hok) := by
        dsimp only [c₂Circ]; rw [dite_eq_left hok]
      rw [hdef, Circuit.eval_comp, Circuit.eval_wiring]
      dsimp only [Function.comp_apply]
      have hlast_eq :
          gLast z = ⟨(prefFn z).length +
            (circuits ((prefFn z).length + m_len (enc z.1).length)).size,
            by dsimp only [Q_real]; rw [size_queryCircuit]; omega⟩ :=
        Fin.ext (by dsimp only [gLast, Q_real]; rw [size_queryCircuit]; omega)
      rw [hlast_eq, congrFun hE_r _]
      exact queryCircuit_program_last _ r'
  · change eCode z.2 = E.code at hec
    have hsome : (Circuit.ofCode (σ := Unbounded.extSignature) (m_len (enc z.1).length)
        (Q_real z).size (eCode z.2)).isSome = true := by
      rw [hec, Circuit.ofCode_code]; rfl
    obtain ⟨hc1, hc2, hc3⟩ := (Circuit.isSome_ofCode_iff).1 hsome
    have hdep_raw : rawCodeDepth (m_len (enc z.1).length) (eCode z.2) ≤ d₀ + 1 := by
      rw [hec, rawCodeDepth_eq_depth]; exact hdep
    dsimp only [ok]
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    refine ⟨⟨⟨⟨⟨hqL, (Cslib.Circuits.codeCheck_eq_true_iff).2 hc1⟩,
      hc2.trans (hQ_real_sz z)⟩, hc3⟩, hdep_raw⟩, ?_⟩
    rw [hec]; exact hlenE

private theorem exists_mem_NTIME_subexp_of_errorExponent_and_P_subset_TC0
    (hGap : HasForallSubexpTC0GapCAPP)
    (hP : ∀ A : Language Bool, (A : Set (List Bool)) ∈ P encBits → A ∈ TC0)
    {α : Type} (enc : α ↪ List Bool) {q p : Polynomial ℕ} {V : α × List Bool → Bool}
    (hV : ComputableInPolyTime V (encProd enc encBits) encBool)
    (Q : PromiseProblem α)
    (hyes : ∀ a ∈ Q.yes, ∃ y : BitString (q.eval (enc a).length),
      ErrorExponentAt enc 4 p (fun z => V (z.1, List.ofFn y ++ z.2)) a true)
    (hno : ∀ a ∈ Q.no, ∀ y : BitString (q.eval (enc a).length),
      ErrorExponentAt enc 4 p (fun z => V (z.1, List.ofFn y ++ z.2)) a false)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ B : Set α, B ∈ NTIME enc (fun n => 2 ^ ⌈(n : ℝ) ^ ε⌉₊) ∧
      Q.yes ⊆ B ∧ Disjoint B Q.no ∧ (Q.yes ∪ Q.no = Set.univ → B = Q.yes) := by
  classical
  open ComputableInPolyTime in
  let p' : Polynomial ℕ := p + Polynomial.X + 1
  let m_len : ℕ → ℕ := fun n => p'.eval n
  let q_len : ℕ → ℕ := fun n => q.eval n
  have hm_ge (n : ℕ) : p.eval n + (n + 1) = m_len n := by
    simp [m_len, p', Polynomial.eval_add]; omega
  obtain ⟨circuits, hcircuits_poly, hcircuits_ev, hcirc_sz_poly⟩ :=
    exists_uniformQueryCircuits enc q p hV
  obtain ⟨d₀, cE, kE, hWE⟩ := exists_wireEvaluator_of_TC0Wires hP
  let L_pref : ℕ → ℕ := fun n => 2 * n + 1 + q_len n
  let N_circ : ℕ → ℕ := fun n => L_pref n + m_len n
  let s_Q : ℕ → ℕ := fun n => L_pref n + (circuits (N_circ n)).size + 1
  let L_E : ℕ → ℕ := fun n => cE * (m_len n + s_Q n + 1) ^ kE
  have hm_poly : PolynomiallyBounded m_len := by dsimp [m_len, p']; fun_prop
  obtain ⟨k_tot, hk_tot_c1, hk_tot_c2, hLE_poly⟩ :=
    exists_tc0_query_k_tot q p hcirc_sz_poly cE kE
  obtain ⟨C_m, d_m, hm_le⟩ := polynomiallyBounded_iff_le.1 hm_poly
  let r : ℕ := Nat.ceil ((d_m + 2 : ℝ) / ε)
  have hr_pos : 1 ≤ r := Nat.ceil_pos.2 (by positivity)
  obtain ⟨N₀, -, hroot⟩ := nthRoot_poly_le_ceil_rpow (16 * C_m) d_m hε
  obtain ⟨dec₁, T₁, C₁, hdec₁O, hdec₁Spec⟩ := hGap (d₀ + 6) k_tot r hr_pos
  obtain ⟨dec₂, T₂, C₂, hdec₂O, hdec₂Spec⟩ := hGap (d₀ + 1) k_tot r hr_pos
  let ℓ_len : ℕ → ℕ := fun n => 2 * q_len n + 2 * L_E n + 4
  let ℓ_raw : α → ℕ := fun a => ℓ_len (enc a).length
  have hLE_u : ComputableInPolyTime L_E encUnary encUnary := by
    have hcsz : ComputableInPolyTime (fun n => (circuits (N_circ n)).size) encUnary encUnary := by
      have hN : ComputableInPolyTime N_circ encUnary encUnary := by
        dsimp [N_circ, L_pref, m_len, q_len, p']; fun_prop
      exact ((ComputableInPolyTime.length Boolean.encGate).comp
        ((fst _ _).comp (hcircuits_poly.comp hN))).of_enc_eq fun n =>
          congrArg encUnary (Circuit.length_code_fst _).symm
    have hsQ_u : ComputableInPolyTime s_Q encUnary encUnary := by
      dsimp [s_Q, L_pref, q_len]; fun_prop
    exact unary_mul' (const cE) ((unary_pow kE).comp
      (unary_add' (unary_add' (unary_eval p') hsQ_u) (const 1)))
  have hℓ_raw_poly : ComputableInPolyTime ℓ_raw enc encUnary :=
    let hn := encoding_length enc
    unary_add' (unary_add' (unary_mul' (const 2) ((unary_eval q).comp hn))
      (unary_mul' (const 2) (hLE_u.comp hn))) (const 4)
  have hℓ_len_poly : PolynomiallyBounded ℓ_len := by dsimp [ℓ_len]; fun_prop
  obtain ⟨ok, c₁Circ, c₂Circ, hok_poly, hc₁_poly, hc₂_poly, hc₁_prop, hc₂_prop, hok_use, hok_mk⟩ :=
    exists_subexp_ok_c1_c2_compilers enc q p circuits hcircuits_poly d₀ L_E hLE_u k_tot
      hk_tot_c1 hk_tot_c2
  let c₁Fn : α × List Bool → Σ n, Circuit Unbounded.extSignature n 1 :=
    fun z => ⟨16 * m_len (enc z.1).length, c₁Circ z⟩
  let c₂Fn : α × List Bool → Σ n, Circuit Unbounded.extSignature n 1 :=
    fun z => ⟨m_len (enc z.1).length, c₂Circ z⟩
  let V_mid : α × List Bool → Bool := fun z =>
    if ok z = true then (if dec₁ (c₁Fn z) = true then false else dec₂ (c₂Fn z)) else false
  let B : Set α := {a | ∃ w : List Bool, w.length = ℓ_raw a ∧ V_mid (a, w) = true}
  have hB_NTIME : B ∈ NTIME enc fun n => 2 ^ ⌈(n : ℝ) ^ ε⌉₊ :=
    mem_NTIME_subexp_of_two_gapCAPP_deciders enc hε hr_pos hroot (fun _ => rfl) hℓ_len_poly
      hℓ_raw_poly hok_poly hc₁_poly hc₂_poly
      (fun p => by dsimp only [c₁Fn]; nlinarith [hm_le (enc p.1).length])
      (fun p => by dsimp only [c₂Fn]; nlinarith [hm_le (enc p.1).length])
      hdec₁O hdec₂O
      (fun p => (hdec₁Spec _ (hc₁_prop p).1 (hc₁_prop p).2).2.2)
      (fun p => (hdec₂Spec _ (hc₂_prop p).1 (hc₂_prop p).2).2.2)
  have hQ_pow (n : ℕ) : 2 ^ m_len n = 2 ^ p.eval n * 2 ^ (n + 1) := by
    rw [← pow_add, hm_ge n]
  let prefFn : α × List Bool → List Bool := fun z => delimit (enc z.1) ++ undelimit z.2
  let Q_real (z : α × List Bool) : Circuit Boolean.signature (m_len (enc z.1).length) 1 :=
    queryCircuit (circuits ((prefFn z).length + m_len (enc z.1).length))
  let eCode : List Bool → List (Unbounded.ExtOp × List ℕ) × List ℕ := fun w =>
    Unbounded.decExtCode.decode (undelimit (dropDelimited w))
  have hyes_B : Q.yes ⊆ B := by
    intro a ha
    let n : ℕ := (enc a).length
    obtain ⟨y, hy⟩ := hyes a ha
    let Q_y : Circuit Boolean.signature (m_len n) 1 :=
      queryCircuit (circuits ((delimit (enc a) ++ List.ofFn y).length + m_len n))
    obtain ⟨E, hE_ev, hE_dep, hE_len⟩ := hWE Q_y
    have hpref_len_y : (delimit (enc a) ++ List.ofFn y).length = L_pref n := by
      simp [L_pref, length_delimit, q_len, n]
    have hQy_sz : Q_y.size = s_Q n := by
      dsimp only [Q_y, s_Q, N_circ]; rw [size_queryCircuit, hpref_len_y]
    have hE_len' : (Circuit.encCode Unbounded.encExtOp E.code).length ≤ L_E n := by
      simpa [L_E, hQy_sz] using hE_len
    let prefixW : List Bool :=
      delimit (List.ofFn y) ++ delimit (Circuit.encCode Unbounded.encExtOp E.code)
    have hprefW_le : prefixW.length ≤ ℓ_raw a := by
      dsimp only [prefixW, ℓ_raw, ℓ_len, q_len]
      dsimp only [n] at hE_len'
      simp only [List.length_append, length_delimit, List.length_ofFn]; omega
    let w : List Bool := prefixW ++ List.replicate (ℓ_raw a - prefixW.length) false
    have hw_len : w.length = ℓ_raw a := by
      simp only [w, List.length_append, List.length_replicate]; omega
    have hw_split : w = delimit (List.ofFn y) ++
        (delimit (Circuit.encCode Unbounded.encExtOp E.code) ++
          List.replicate (ℓ_raw a - prefixW.length) false) := by
      simp [w, prefixW, List.append_assoc]
    have hunf_w : undelimit w = List.ofFn y := by rw [hw_split, undelimit_delimit_append]
    have heCode_w : eCode w = E.code := by
      dsimp only [eCode]
      rw [hw_split, dropDelimited_delimit_append, undelimit_delimit_append]
      exact Unbounded.decExtCode.decode_enc E.code
    have hQreal_eq : Q_real (a, w) = Q_y := by
      dsimp only [Q_real, Q_y, prefFn]; rw [hunf_w]
    have hok_w : ok (a, w) = true := by
      have hcast : ∀ {Q₁ Q₂ : Circuit Boolean.signature (m_len n) 1} (hQ : Q₁ = Q₂)
          (E₂ : Circuit Unbounded.extSignature (m_len n) Q₂.size),
          eCode w = E₂.code → E₂.depth ≤ d₀ + 1 →
          (Circuit.encCode Unbounded.encExtOp E₂.code).length ≤ L_E n →
          ∃ E₁ : Circuit Unbounded.extSignature (m_len n) Q₁.size,
            eCode w = E₁.code ∧ E₁.depth ≤ d₀ + 1 ∧
            (Circuit.encCode Unbounded.encExtOp E₁.code).length ≤ L_E n := by
        intro Q₁ Q₂ hQ E₂ hec hd hl; subst hQ; exact ⟨E₂, hec, hd, hl⟩
      obtain ⟨E₁, hE₁c, hE₁d, hE₁l⟩ := hcast hQreal_eq E heCode_w hE_dep hE_len'
      exact hok_mk (a, w) E₁ (by rw [hunf_w, List.length_ofFn]) hE₁c hE₁d hE₁l
    obtain ⟨_, E', hE'_code, hc1_eq, hc2_agree⟩ := hok_use (a, w) hok_w
    have hE'_ev : E'.eval (Unbounded.extInterpretation majority) =
        (Q_real (a, w)).program.eval Boolean.interpretation := by
      have hev_congr : ∀ {Q₁ Q₂ : Circuit Boolean.signature (m_len n) 1} (hQ : Q₁ = Q₂)
          (E₁ : Circuit Unbounded.extSignature (m_len n) Q₁.size)
          (E₂ : Circuit Unbounded.extSignature (m_len n) Q₂.size),
          E₁.code = E₂.code →
          E₂.eval (Unbounded.extInterpretation majority) = Q₂.program.eval Boolean.interpretation →
          E₁.eval (Unbounded.extInterpretation majority) =
            Q₁.program.eval Boolean.interpretation := by
        intro Q₁ Q₂ hQ E₁ E₂ hc hev; subst hQ; rw [Circuit.code_injective hc]; exact hev
      exact hev_congr hQreal_eq E' E (hE'_code.trans heCode_w) hE_ev
    have hdm_zero : (verifyDeMorganExtGen (Q_real (a, w)) E').satCount
        (Unbounded.extInterpretation majority) = 0 := by
      unfold Circuit.satCount
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro r' _
      rw [(eval_verifyDeMorganExtGen_eq_false_iff majority (Q_real (a, w)) E' r').2
        (congrFun hE'_ev r')]
      decide
    have hdec1_false : dec₁ (c₁Fn (a, w)) = false := by
      have h1p := hc₁_prop (a, w)
      refine (hdec₁Spec (c₁Fn (a, w)) h1p.1 h1p.2).2.1 ?_
      have hc1_sat : (c₁Circ (a, w)).satCount (Unbounded.extInterpretation majority) = 0 := by
        rw [hc1_eq]; exact satCount_orAmp_zero majority 16 hdm_zero
      change 3 * (c₁Circ (a, w)).satCount _ ≤ 2 ^ (16 * m_len n)
      rw [hc1_sat]; exact Nat.zero_le _
    have hc2_sat : (c₂Circ (a, w)).satCount (Unbounded.extInterpretation majority) =
        (Q_real (a, w)).satCount Boolean.interpretation := by
      unfold Circuit.satCount
      exact congrArg Finset.card (Finset.filter_congr fun r' _ =>
        by rw [hc2_agree r' (congrFun hE'_ev r')])
    have hQ_hi : 2 * 2 ^ m_len n ≤ 3 * (Q_real (a, w)).satCount Boolean.interpretation := by
      have herr := errorExponentAt_true_iff.1 hy
      simp only [Polynomial.eval_ofNat, (by decide : 2 ^ 4 = 16)] at herr
      dsimp only [acceptCount] at herr
      have hs : (Q_real (a, w)).satCount Boolean.interpretation =
          (#{r : BitString (p.eval n) | V (a, List.ofFn y ++ List.ofFn r) = true}) *
            2 ^ (n + 1) :=
        satCount_queryCircuit_eq enc q p circuits hcircuits_ev a w y hunf_w
      have hmul := Nat.mul_le_mul_right (2 ^ (n + 1)) herr
      rw [Nat.mul_assoc, Nat.sub_mul, ← hQ_pow n, ← hs] at hmul
      change 16 * (2 ^ m_len n - (Q_real (a, w)).satCount Boolean.interpretation) ≤ 2 ^ m_len n
        at hmul
      omega
    have hdec2_true : dec₂ (c₂Fn (a, w)) = true := by
      have h2p := hc₂_prop (a, w)
      refine (hdec₂Spec (c₂Fn (a, w)) h2p.1 h2p.2).1 ?_
      change 2 * 2 ^ m_len n ≤ 3 * (c₂Circ (a, w)).satCount _
      rw [hc2_sat]; exact hQ_hi
    exact ⟨w, hw_len,
      by simp only [V_mid, hok_w, hdec1_false, Bool.false_eq_true, ↓reduceIte, hdec2_true]⟩
  have hno_B : Disjoint B Q.no := by
    refine Set.disjoint_left.2 fun a ⟨w, _, hVmid⟩ ha_no => ?_
    let n : ℕ := (enc a).length
    dsimp only [V_mid] at hVmid
    split_ifs at hVmid with hok hdec1
    have hdec2 : dec₂ (c₂Fn (a, w)) = true := hVmid
    obtain ⟨hqL, E', _, hc1_eq, hc2_agree⟩ := hok_use (a, w) hok
    let y : BitString (q_len n) := fun i => (undelimit w)[i.val]'(by rw [hqL]; exact i.isLt)
    have hy_unf : undelimit w = List.ofFn y :=
      List.ext_getElem (by simp [hqL, q_len, n]) fun i _ _ => by simp [y]
    have hno_y : 16 * (Q_real (a, w)).satCount Boolean.interpretation ≤ 2 ^ m_len n := by
      have herr := hno a ha_no y
      simp only [ErrorExponentAt, Polynomial.eval_ofNat, (by decide : 2 ^ 4 = 16),
        Bool.not_false] at herr
      have hs : (Q_real (a, w)).satCount Boolean.interpretation =
          (#{r : BitString (p.eval n) | V (a, List.ofFn y ++ List.ofFn r) = true}) *
            2 ^ (n + 1) :=
        satCount_queryCircuit_eq enc q p circuits hcircuits_ev a w y hy_unf
      have hmul := Nat.mul_le_mul_right (2 ^ (n + 1)) herr
      rw [Nat.mul_assoc, ← hs, ← hQ_pow n] at hmul
      exact hmul
    have h1p := hc₁_prop (a, w)
    have hc1_lt : 3 * (orAmp 16 (verifyDeMorganExtGen (Q_real (a, w)) E')).satCount
        (Unbounded.extInterpretation majority) < 2 * 2 ^ (16 * m_len n) := by
      by_contra hge
      have htrue := (hdec₁Spec (c₁Fn (a, w)) h1p.1 h1p.2).1
        (by
          change 2 * 2 ^ (16 * m_len n) ≤ 3 * (c₁Circ (a, w)).satCount _
          rw [hc1_eq]
          exact Nat.le_of_not_lt hge)
      simp [htrue] at hdec1
    have h2p := hc₂_prop (a, w)
    have hc2_gt : 2 ^ m_len n < 3 * (c₂Circ (a, w)).satCount
        (Unbounded.extInterpretation majority) := by
      by_contra hle
      have hfalse := (hdec₂Spec (c₂Fn (a, w)) h2p.1 h2p.2).2.1
        (by change 3 * (c₂Circ (a, w)).satCount _ ≤ 2 ^ m_len n; omega)
      rw [hfalse] at hdec2; cases hdec2
    exact subexp_no_soundness_of_gapCAPP (Q_real (a, w)) E' (c₂Circ (a, w)) hc2_agree
      hno_y hc1_lt hc2_gt
  exact ⟨B, hB_NTIME, hyes_B, hno_B, fun htot =>
    Set.Subset.antisymm (fun a ha => by
      rcases (htot.symm ▸ Set.mem_univ a : a ∈ Q.yes ∪ Q.no) with hy | hn
      · exact hy
      · exact (Set.disjoint_left.1 hno_B ha hn).elim) hyes_B⟩

/-- **Win-win subexponential nondeterministic derandomization from `HasForallSubexpTC0GapCAPP`**
([Williams2014]; [ImpagliazzoKabanetsWigderson2002]): if subexponential gap `TC⁰`-CAPP holds for
every constant depth and polynomial encoding size, then either `P encBits ⊄ TC0`, or across every
encoding `enc`, `PromiseBPP enc ⊆ promiseClass (NTIME enc fun n => 2 ^ ⌈(n : ℝ) ^ ε⌉₊)` for
every `ε > 0`, `BPP enc ⊆ NSUBEXP enc`, and `MA enc ⊆ NSUBEXP enc`. -/
theorem winWin_P_not_subset_TC0_or_subexp_nondet_derand_of_hasForallSubexpTC0GapCAPP
    (hGap : HasForallSubexpTC0GapCAPP) :
    (¬ ∀ A : Language Bool, (A : Set (List Bool)) ∈ P encBits → A ∈ TC0) ∨
    (∀ {α : Type} (enc : α ↪ List Bool),
      (∀ ε : ℝ, 0 < ε → PromiseBPP enc ⊆ promiseClass (NTIME enc fun n => 2 ^ ⌈(n : ℝ) ^ ε⌉₊)) ∧
      BPP enc ⊆ NSUBEXP enc ∧ MA enc ⊆ NSUBEXP enc) := by
  by_cases hP : ∀ A : Language Bool, (A : Set (List Bool)) ∈ P encBits → A ∈ TC0
  · right
    intro α enc
    have hPBPP : ∀ ε : ℝ, 0 < ε →
        PromiseBPP enc ⊆ promiseClass (NTIME enc fun n => 2 ^ ⌈(n : ℝ) ^ ε⌉₊) := by
      intro ε hε Q hQ
      obtain ⟨p, V, hV, hsol⟩ := mem_PromiseBPP_iff_forall_solvesWithErrorExponent.1 hQ 4
      let y₀ (a : α) : BitString ((0 : Polynomial ℕ).eval (enc a).length) := fun i =>
        False.elim (Nat.not_lt_zero i.val (by simpa using i.isLt))
      have hnil (a : α) (y : BitString ((0 : Polynomial ℕ).eval (enc a).length)) :
          List.ofFn y = [] := List.length_eq_zero_iff.1 (by simp)
      obtain ⟨B, hB_nt, hB_y, hB_n, _⟩ :=
        exists_mem_NTIME_subexp_of_errorExponent_and_P_subset_TC0 hGap hP enc (q := 0) hV Q
          (fun a ha => ⟨y₀ a,
            ((hsol a).1 ha).congr fun r => by rw [hnil a (y₀ a), List.nil_append]⟩)
          (fun a ha y =>
            ((hsol a).2 ha).congr fun r => by rw [hnil a y, List.nil_append])
          hε
      exact ⟨B, hB_nt, hB_y, hB_n⟩
    have hMA : MA enc ⊆ NSUBEXP enc := by
      intro A hA
      obtain ⟨q, hq⟩ := mem_MA_iff_exists_forall_errorExponent.1 hA
      obtain ⟨p, V, hV, hMA⟩ := hq 4
      rw [mem_NSUBEXP_iff]
      intro ε hε
      obtain ⟨B, hB_nt, _, _, hBeq⟩ :=
        exists_mem_NTIME_subexp_of_errorExponent_and_P_subset_TC0 hGap hP enc hV
          (PromiseProblem.ofSet A) (fun a ha => (hMA a).1 ha) (fun a ha => (hMA a).2 ha) hε
      have hBeqA : B = A := hBeq PromiseProblem.promise_ofSet
      exact hBeqA ▸ hB_nt
    have hBPP : BPP enc ⊆ NSUBEXP enc := fun _ hA => hMA (BPP_subset_MA hA)
    exact ⟨hPBPP, hBPP, hMA⟩
  · exact Or.inl hP

/-- **Closure of `HasForallSubexpTC0GapCAPP` to `NEXP`, `NTIME(2^{n^{1/t}})`, `NE`,
`E^NP ⊄ TC⁰`** ([Williams2014]; [ImpagliazzoKabanetsWigderson2002];
[ChenTell2019]): assuming `HasForallSubexpTC0GapCAPP`, without any PCP theorem or binary-search
overhead:
1. `NEXP encBits ⊄ TC0`,
2. `∀ t ≥ 1, NTIME encBits (fun n => 2 ^ Nat.nthRoot t n) ⊄ TC0`,
3. `NE encBits ⊄ TC0`, and
4. `ENP encBits ⊄ TC0`. -/
theorem exists_mem_NEXP_NTIME_NE_ENP_notMem_TC0_of_hasForallSubexpTC0GapCAPP
    (hGap : HasForallSubexpTC0GapCAPP) :
    (∃ A : Language Bool, (A : Set (List Bool)) ∈ NEXP encBits ∧ A ∉ TC0) ∧
    (∀ t : ℕ, 1 ≤ t →
      ∃ A : Language Bool,
        (A : Set (List Bool)) ∈ NTIME encBits (fun n => 2 ^ Nat.nthRoot t n) ∧ A ∉ TC0) ∧
    (∃ A : Language Bool, (A : Set (List Bool)) ∈ NE encBits ∧ A ∉ TC0) ∧
    (∃ A : Language Bool, (A : Set (List Bool)) ∈ ENP encBits ∧ A ∉ TC0) := by
  refine exists_mem_NEXP_NTIME_NE_ENP_notMem_TC0_of_winWin_MA_NTIME_two_pow ?_
  refine (winWin_P_not_subset_TC0_or_subexp_nondet_derand_of_hasForallSubexpTC0GapCAPP
    hGap).imp_right fun hder H hH_MA => ?_
  have hH_half := mem_NSUBEXP_iff.1 ((hder encBits).2.2 hH_MA) (1 / 2 : ℝ) (by norm_num)
  have hle : ∀ n : ℕ, 2 ^ ⌈(n : ℝ) ^ (1 / 2 : ℝ)⌉₊ ≤ 2 ^ (1 * n) := by
    intro n
    refine Nat.pow_le_pow_right two_pos ?_
    rw [one_mul]
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · refine Nat.ceil_le.2 ?_
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn0
      exact (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num : (1 / 2 : ℝ) ≤ 1)).trans_eq
        (Real.rpow_one _)
  exact NTIME_mono hle hH_half

/-- **Closure of `HasQuantifiedSubexpTC0CAPP` to `NEXP`, `NTIME(2^{n^{1/t}})`, `NE`, and
`E^NP ⊄ TC⁰`**: composes `hasForallSubexpTC0GapCAPP_of_quantified` with
`exists_mem_NEXP_NTIME_NE_ENP_notMem_TC0_of_hasForallSubexpTC0GapCAPP`. -/
theorem exists_mem_NEXP_NTIME_NE_ENP_notMem_TC0_of_hasQuantifiedSubexpTC0CAPP
    (hQ : HasQuantifiedSubexpTC0CAPP) :
    (∃ A : Language Bool, (A : Set (List Bool)) ∈ NEXP encBits ∧ A ∉ TC0) ∧
    (∀ t : ℕ, 1 ≤ t →
      ∃ A : Language Bool,
        (A : Set (List Bool)) ∈ NTIME encBits (fun n => 2 ^ Nat.nthRoot t n) ∧ A ∉ TC0) ∧
    (∃ A : Language Bool, (A : Set (List Bool)) ∈ NE encBits ∧ A ∉ TC0) ∧
    (∃ A : Language Bool, (A : Set (List Bool)) ∈ ENP encBits ∧ A ∉ TC0) :=
  exists_mem_NEXP_NTIME_NE_ENP_notMem_TC0_of_hasForallSubexpTC0GapCAPP
    (hasForallSubexpTC0GapCAPP_of_quantified hQ)

end GapCAPPClosure

/-! ### Section 5: White-box `Search-BPP ⊆ FP` dense SAT witness finder -/

section DenseSATFinder

private def boolOpOfNat : ℕ → Boolean.Op
  | 0 => .const false
  | 1 => .const true
  | 2 => .not
  | 3 => .and
  | _ => .or

private theorem boolOpOfNat_toNat (op : Boolean.Op) :
    boolOpOfNat op.toNat = op := by
  cases op with
  | const b => cases b <;> rfl
  | not => rfl
  | and => rfl
  | or => rfl

private theorem computableInPolyTime_boolOpOfNat :
    ComputableInPolyTime boolOpOfNat encUnary Boolean.encOp := by
  open ComputableInPolyTime in
  have h01 : ComputableInPolyTime
      (fun n : ℕ => if decide (n ≤ 0) = true then Boolean.Op.const false else
        if decide (n ≤ 1) = true then Boolean.Op.const true else
        if decide (n ≤ 2) = true then Boolean.Op.not else
        if decide (n ≤ 3) = true then Boolean.Op.and else Boolean.Op.or)
      encUnary Boolean.encOp :=
    ComputableInPolyTime.ite (unary_le' id' (const 0)) (const (Boolean.Op.const false))
      (ComputableInPolyTime.ite (unary_le' id' (const 1)) (const (Boolean.Op.const true))
        (ComputableInPolyTime.ite (unary_le' id' (const 2)) (const Boolean.Op.not)
          (ComputableInPolyTime.ite (unary_le' id' (const 3))
            (const Boolean.Op.and) (const Boolean.Op.or))))
  exact h01.of_enc_eq fun n => by
    rcases n with _ | _ | _ | _ | _ <;> rfl

private noncomputable def denseCircuitRawDecoder :
    Decoder (encProd encUnary
      (encProd (encList (encProd encUnary (encList encNat))) (encList encNat))) :=
  Decoder.pair Decoder.unary
    (Decoder.pair (Decoder.list (Decoder.pair Decoder.unary (Decoder.list Decoder.nat)))
      (Decoder.list Decoder.nat))

private noncomputable def denseSatEval : List Bool × List Bool → Bool := fun (x, w) =>
  let dec := denseCircuitRawDecoder.decode x
  let n := dec.1
  let gates := dec.2.1.map fun g => (boolOpOfNat g.1, g.2)
  let outs := dec.2.2
  Boolean.evalOutput (List.take n (w ++ List.replicate n false)) gates (outs.getD 0 0)

private theorem denseSatEval_encCircuit (c : Σ n, Circuit Boolean.signature n 1)
    (w : List Bool) :
    denseSatEval (Boolean.encCircuit 1 c, w) =
      c.2.eval Boolean.interpretation (BitString.ofList c.1 w) 0 := by
  let raw : ℕ × List (ℕ × List ℕ) × List ℕ :=
    (c.1, (c.2.code.1.map fun g => (g.1.toNat, g.2), c.2.code.2))
  have henc : Boolean.encCircuit 1 c =
      encProd encUnary
        (encProd (encList (encProd encUnary (encList encNat))) (encList encNat)) raw := by
    rw [Boolean.encCircuit_apply]
    change encProd encUnary (encProd (encList (encProd Boolean.encOp (encList encNat)))
        (encList encNat)) (c.1, c.2.code) = _
    simp only [encProd, encList, Function.Embedding.coeFn_mk, List.flatMap_map, raw]
    rfl
  have hdec : denseCircuitRawDecoder.decode (Boolean.encCircuit 1 c) = raw := by
    rw [henc, denseCircuitRawDecoder.decode_enc]
  dsimp only [denseSatEval]
  rw [hdec]
  have hgates : (raw.2.1.map fun g => (boolOpOfNat g.1, g.2)) = c.2.code.1 := by
    simp only [raw, List.map_map, Function.comp_def, boolOpOfNat_toNat, List.map_id']
  change Boolean.evalOutput (List.take c.1 (w ++ List.replicate c.1 false)) _
      (c.2.code.2.getD ((0 : Fin 1) : ℕ) 0) = _
  rw [hgates, ← Circuit.eval_ofList_eq_evalOutput (j := (0 : Fin 1))]

private theorem computableInPolyTime_denseSatEval :
    ComputableInPolyTime denseSatEval (encProd encBits encBits) encBool := by
  open ComputableInPolyTime in
  let encRaw := encProd encUnary
    (encProd (encList (encProd encUnary (encList encNat))) (encList encNat))
  have hdec : ComputableInPolyTime (fun p : List Bool × List Bool =>
      denseCircuitRawDecoder.decode p.1) (encProd encBits encBits) encRaw := by
    obtain ⟨d, e, hd⟩ := denseCircuitRawDecoder.computable
    exact hd.computableInPolyTime.comp (fst encBits encBits)
  have hn : ComputableInPolyTime (fun p : List Bool × List Bool =>
      (denseCircuitRawDecoder.decode p.1).1) (encProd encBits encBits) encUnary :=
    (fst _ _).comp hdec
  have hgatesNat : ComputableInPolyTime (fun p : List Bool × List Bool =>
      (denseCircuitRawDecoder.decode p.1).2.1)
      (encProd encBits encBits) (encList (encProd encUnary (encList encNat))) :=
    (fst _ _).comp ((snd _ _).comp hdec)
  have hgateStep : ComputableInPolyTime (fun g : ℕ × List ℕ => (boolOpOfNat g.1, g.2))
      (encProd encUnary (encList encNat)) Boolean.encGate :=
    ((computableInPolyTime_boolOpOfNat.comp (fst _ _)).prod (snd _ _))
  have hgates : ComputableInPolyTime (fun p : List Bool × List Bool =>
      (denseCircuitRawDecoder.decode p.1).2.1.map fun g => (boolOpOfNat g.1, g.2))
      (encProd encBits encBits) (encList Boolean.encGate) :=
    hgateStep.map.comp hgatesNat
  have houts : ComputableInPolyTime (fun p : List Bool × List Bool =>
      (denseCircuitRawDecoder.decode p.1).2.2)
      (encProd encBits encBits) (encList encNat) :=
    (snd _ _).comp ((snd _ _).comp hdec)
  have hout0 : ComputableInPolyTime (fun p : List Bool × List Bool =>
      (denseCircuitRawDecoder.decode p.1).2.2.getD 0 0)
      (encProd encBits encBits) encNat :=
    (listGetDWithInput houts (const 0) 0)
  have hrep : ComputableInPolyTime (fun p : List Bool × List Bool =>
      List.replicate (denseCircuitRawDecoder.decode p.1).1 false)
      (encProd encBits encBits) encBits := by
    have hL := replicate hn (const (encIn := encProd encBits encBits) (encOut := encBool) false)
    exact ((bits_encList_polyTime encBool).2.comp hL).of_enc_eq fun _ => rfl
  have hpad : ComputableInPolyTime (fun p : List Bool × List Bool =>
      List.take (denseCircuitRawDecoder.decode p.1).1
        (p.2 ++ List.replicate (denseCircuitRawDecoder.decode p.1).1 false))
      (encProd encBits encBits) encBits :=
    bitsTakeWithInput (bitsAppend (snd encBits encBits) hrep) hn
  exact (Boolean.computableInPolyTime_evalOutput hpad hgates hout0).of_enc_eq fun _ => rfl

/-- **White-box `Search-BPP ⊆ FP` dense SAT witness finder**: under `SingleWitnessRefuterExists`,
there exists a deterministic polynomial-time algorithm `R` mapping any De Morgan circuit
`c = ⟨n, C⟩` (`Boolean.encCircuit 1`) to a length-`n` assignment satisfying `C` whenever `C`
accepts at least half of its `2 ^ n` inputs (`2 ^ n ≤ 2 * C.satCount`). -/
theorem exists_polyTime_deMorgan_dense_sat_finder_of_refutation
    (href : SingleWitnessRefuterExists) :
    ∃ R : (Σ n, Circuit Boolean.signature n 1) → List Bool,
      ComputableInPolyTime R (Boolean.encCircuit 1) encBits ∧
        ∀ c : Σ n, Circuit Boolean.signature n 1,
          2 ^ c.1 ≤ 2 * c.2.satCount Boolean.interpretation →
            (R c).length = c.1 ∧
              c.2.eval Boolean.interpretation (BitString.ofList c.1 (R c)) 0 = true := by
  obtain ⟨R_raw, hR_comp, hR_spec⟩ :=
    href Polynomial.X denseSatEval computableInPolyTime_denseSatEval
  refine ⟨fun c => (R_raw (Boolean.encCircuit 1 c)).take c.1, ?_, ?_⟩
  · have harity : ComputableInPolyTime (fun c : Σ n, Circuit Boolean.signature n 1 => c.1)
        (Boolean.encCircuit 1) encUnary :=
      (ComputableInPolyTime.fst _ _).comp (Boolean.computableInPolyTime_arity_code 1)
    have hbits : ComputableInPolyTime (fun c : Σ n, Circuit Boolean.signature n 1 =>
        Boolean.encCircuit 1 c) (Boolean.encCircuit 1) encBits :=
      ComputableInPolyTime.of_eq fun _ => rfl
    exact ComputableInPolyTime.bitsTakeWithInput (hR_comp.comp hbits) harity
  · intro c hdense
    let x := Boolean.encCircuit 1 c
    have hcx : c.1 ≤ x.length := Boolean.le_length_encCircuit c
    have htake := BitString.card_filter_take hcx
      (fun u => c.2.eval Boolean.interpretation (BitString.ofList c.1 u) 0 = true)
    have heqv_card :
        #{u : BitString c.1 |
            c.2.eval Boolean.interpretation (BitString.ofList c.1 (List.ofFn u)) 0 = true} =
          c.2.satCount Boolean.interpretation := by
      refine congrArg Finset.card (Finset.filter_congr fun u _ => ?_)
      have hof : BitString.ofList c.1 (List.ofFn u) = u := by
        funext i
        simp only [BitString.ofList, List.getD_eq_getElem?_getD, List.getElem?_ofFn, i.isLt,
          ↓reduceDIte, Option.getD_some]
      rw [hof]
    have htake_eval :
        acceptCount denseSatEval x x.length =
          #{r : BitString x.length |
            c.2.eval Boolean.interpretation (BitString.ofList c.1 (List.take c.1 (List.ofFn r)))
              0 = true} := by
      refine congrArg Finset.card (Finset.filter_congr fun r _ => ?_)
      rw [denseSatEval_encCircuit]
      have hof : BitString.ofList c.1 (List.ofFn r) =
          BitString.ofList c.1 (List.take c.1 (List.ofFn r)) := by
        funext i
        simp only [BitString.ofList, List.getD_eq_getElem?_getD, List.getElem?_take,
          i.isLt, ↓reduceIte]
      rw [hof]
    have hacc : acceptCount denseSatEval x x.length =
        2 ^ (x.length - c.1) * c.2.satCount Boolean.interpretation := by
      rw [htake_eval, htake, heqv_card]
    have hpow : 2 ^ Polynomial.eval x.length Polynomial.X ≤
        2 * acceptCount denseSatEval x (Polynomial.eval x.length Polynomial.X) := by
      simp only [Polynomial.eval_X, hacc]
      calc 2 ^ x.length = 2 ^ (x.length - c.1) * 2 ^ c.1 := by
            rw [← pow_add, Nat.sub_add_cancel hcx]
        _ ≤ 2 ^ (x.length - c.1) * (2 * c.2.satCount Boolean.interpretation) :=
            Nat.mul_le_mul_left _ hdense
        _ = 2 * (2 ^ (x.length - c.1) * c.2.satCount Boolean.interpretation) := by ring
    obtain ⟨hlen, hsat⟩ := hR_spec x hpow
    simp only [Polynomial.eval_X] at hlen
    have hlen_take : ((R_raw x).take c.1).length = c.1 := by
      rw [List.length_take, hlen, min_eq_left hcx]
    refine ⟨hlen_take, ?_⟩
    rw [denseSatEval_encCircuit] at hsat
    have hof : BitString.ofList c.1 ((R_raw x).take c.1) = BitString.ofList c.1 (R_raw x) := by
      funext i
      simp only [BitString.ofList, List.getD_eq_getElem?_getD, List.getElem?_take,
        i.isLt, ↓reduceIte]
    rw [hof]
    exact hsat

end DenseSATFinder

/-! ### Checked boundary and non-vacuity witnesses -/

/-- Concrete `padSentinel` and `ttSlice` evaluation, length, and injectivity witnesses. -/
private example :
    padSentinel [true, false] 4 = [true, false, true, false] ∧
    padSentinel [] 1 = [true] ∧
    (padSentinel [true, false] 4).length = 4 ∧
    ttSlice id [true, false, true, true] ![false, false] = true ∧
    ttSlice id [true, false, true, true] ![true, false] = false := by
  decide

/-- Concrete `orAmp 16` amplification threshold (`(11 / 12) ^ 16 < 1 / 3`) and `orAmp 2`
evaluation / `satCount` checks on a 1-input circuit. -/
private example :
    let C : Circuit Unbounded.extSignature 1 1 := Circuit.oneGate (.ac (.and 1)) id
    3 * 11 ^ 16 < 12 ^ 16 ∧
    (orAmp 2 C).eval (Unbounded.extInterpretation majority) ![false, false] 0 = false ∧
    (orAmp 2 C).eval (Unbounded.extInterpretation majority) ![true, false] 0 = true ∧
    (orAmp 2 C).satCount (Unbounded.extInterpretation majority) = 3 := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  have h1 : (Circuit.oneGate (σ := Unbounded.extSignature) (.ac (.and 1)) id).satCount
      (Unbounded.extInterpretation majority) = 1 := by decide
  have hcompl := satCount_orAmp_compl majority 2
    (Circuit.oneGate (σ := Unbounded.extSignature) (.ac (.and 1)) id)
  rw [h1] at hcompl
  change 2 ^ 2 - _ = (2 ^ 1 - 1) ^ 2 at hcompl
  omega

/-- Concrete depth-1 `Unbounded.extSignature` YES and NO circuits for the CAPP promise regions. -/
private example :
    let cYes : Circuit Unbounded.extSignature 1 1 := Circuit.oneGate (.ac (.and 0)) Fin.elim0
    let cNo : Circuit Unbounded.extSignature 1 1 := Circuit.oneGate (.ac (.or 0)) Fin.elim0
    cYes.depth ≤ 1 ∧ cNo.depth ≤ 1 ∧
    2 * 2 ^ 1 ≤ 3 * cYes.satCount (Unbounded.extInterpretation majority) ∧
    3 * cNo.satCount (Unbounded.extInterpretation majority) ≤ 2 ^ 1 := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · have h : (Circuit.oneGate (σ := Unbounded.extSignature) (n := 1) (.ac (.and 0))
        Fin.elim0).satCount (Unbounded.extInterpretation majority) = 2 := by decide
    omega
  · have h : (Circuit.oneGate (σ := Unbounded.extSignature) (n := 1) (.ac (.or 0))
        Fin.elim0).satCount (Unbounded.extInterpretation majority) = 0 := by decide
    omega

private theorem one_le_program_depths {σ : Signature} {n g : ℕ}
    (p : Program σ n g) (k : Fin g) : 1 ≤ p.depths k := by
  induction p with
  | empty => exact Fin.elim0 k
  | gate q line ih =>
    cases k using Fin.lastCases with
    | last =>
      rw [Program.depths, Program.eval_gate_last, Line.eval, depthInterpretation]
      omega
    | cast j =>
      rw [Program.depths, Program.eval_gate_castSucc]
      exact ih j

/-- Helper for depth-0 CAPP witnesses: every depth-0 circuit outputs a single input coordinate,
hence has `2 * satCount = 2 ^ n`. -/
private theorem two_mul_satCount_eq_two_pow_of_depth_zero {n : ℕ}
    (C : Circuit Unbounded.extSignature n 1) (hd : C.depth ≤ 0) :
    2 * C.satCount (Unbounded.extInterpretation majority) = 2 ^ n := by
  cases hout : C.outputs 0 with
  | gate k =>
    have hge : 1 ≤ C.depth := by
      rw [Circuit.depth, Fin.foldl_succ_last, Fin.foldl_zero, Circuit.outputDepths,
        Function.comp_apply, Fin.last_zero, hout, Program.wireDepths, Wire.elim_gate, Nat.zero_max]
      exact one_le_program_depths C.program k
    omega
  | input i =>
    have hev (x : BitString n) :
        C.eval (Unbounded.extInterpretation majority) x 0 = x i := by
      simp [Circuit.eval, hout]
    have hcard_eq :
        #{x : BitString n | x i = true} = #{x : BitString n | x i = false} := by
      refine Finset.card_bij (fun x _ => Function.update x i (!x i))
        (fun x hx => by simp at hx ⊢; simp [hx])
        (fun x₁ _ x₂ _ heq => by
          funext j
          by_cases hj : j = i
          · subst hj
            have := congrFun heq j
            simp only [Function.update_self, Bool.not_inj_iff] at this
            exact this
          · have := congrFun heq j
            simpa [Function.update_of_ne hj] using this)
        (fun y hy => ⟨Function.update y i (!y i), by simp at hy ⊢; simp [hy], by
          funext j
          by_cases hj : j = i
          · subst hj; simp
          · simp [Function.update_of_ne hj]⟩)
    have hdisj : Disjoint (Finset.univ.filter fun x : BitString n => x i = true)
        (Finset.univ.filter fun x : BitString n => x i = false) := by
      rw [Finset.disjoint_filter]; intro x _ h1 h2; rw [h1] at h2; cases h2
    have hunion : (Finset.univ.filter fun x : BitString n => x i = true) ∪
        (Finset.univ.filter fun x : BitString n => x i = false) = Finset.univ := by
      ext x; simp
    have hsum : #{x : BitString n | x i = true} + #{x : BitString n | x i = false} = 2 ^ n := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_pi]
      simp
    have hsat : C.satCount (Unbounded.extInterpretation majority) =
        #{x : BitString n | x i = true} := by
      unfold Circuit.satCount
      exact congrArg Finset.card (Finset.filter_congr fun x _ => by rw [hev x])
    omega

/-- Non-vacuity witnesses for `HasForallSubexpDepthGapCAPP 0`, `HasQuantifiedSubexpDepthCAPP 0`,
and `NSUBEXP encBits`. -/
private example :
    HasForallSubexpDepthGapCAPP 0 ∧
    HasQuantifiedSubexpDepthCAPP 0 ∧
    (∅ : Set (List Bool)) ∈ NSUBEXP encBits ∧
    (Set.univ : Set (List Bool)) ∈ NSUBEXP encBits := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k r hr
    obtain ⟨C₀, hC₀⟩ := exists_mul_pow_le_two_pow_nthRoot 1 k hr
    refine ⟨fun _ => false, fun c => (Unbounded.encExtCircuit 1 c).length, C₀,
      ComputableInO.const false, fun c hd hlen => ?_⟩
    have h2 := two_mul_satCount_eq_two_pow_of_depth_zero c.2 hd
    have hpos : 0 < 2 ^ c.1 := Nat.two_pow_pos c.1
    exact ⟨fun h => by omega, fun _ => rfl, hlen.trans (by simpa using hC₀ c.1)⟩
  · refine ⟨1, 1 / 2, 4, by norm_num, by norm_num, by norm_num, fun r hr => ?_⟩
    obtain ⟨C₀, hC₀⟩ := exists_mul_pow_le_two_pow_nthRoot (35 * 4 * 4 * 4) 6 hr
    refine ⟨fun _ => false, fun c => (Unbounded.encExtCircuit 1 c).length, C₀,
      ComputableInO.const false, fun c hm hd hsz hfi => ?_⟩
    have h2 := two_mul_satCount_eq_two_pow_of_depth_zero c.2 hd
    have hpos : 0 < 2 ^ c.1 := Nat.two_pow_pos c.1
    have hfl : 2 ≤ ⌊(c.1 : ℝ) ^ (1 - (1 / 2 : ℝ))⌋₊ := by
      rw [Nat.le_floor_iff (by positivity), show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
      have h4 : (4 : ℝ) ≤ (c.1 : ℝ) := by exact_mod_cast hm
      have hsq : (2 : ℝ) = (4 : ℝ) ^ (1 / 2 : ℝ) := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
          ← Real.rpow_mul (by norm_num)]
        norm_num
      calc (2 : ℝ) = (4 : ℝ) ^ (1 / 2 : ℝ) := hsq
        _ ≤ (c.1 : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by norm_num) h4 (by norm_num)
    have hpow4 : 4 ≤ 2 ^ ⌊(c.1 : ℝ) ^ (1 - (1 / 2 : ℝ))⌋₊ :=
      (show 4 = 2 ^ 2 by decide) ▸ Nat.pow_le_pow_right two_pos hfl
    have hszN : c.2.size ≤ c.1 ^ 2 := by
      have : (c.2.size : ℝ) ≤ ((c.1 ^ 2 : ℕ) : ℝ) := by
        simpa [show (1 : ℝ) + 1 = (2 : ℝ) by norm_num] using hsz
      exact_mod_cast this
    have hfiN : c.2.totalFanIn ≤ c.1 ^ 2 := by
      have : (c.2.totalFanIn : ℝ) ≤ ((c.1 ^ 2 : ℕ) : ℝ) := by
        simpa [show (1 : ℝ) + 1 = (2 : ℝ) by norm_num] using hfi
      exact_mod_cast this
    have hlen : (Unbounded.encExtCircuit 1 c).length ≤ (35 * 4 * 4 * 4) * (c.1 + 1) ^ 6 := by
      have h1 := length_encExtCircuit_le c
      have hsq : c.1 ^ 2 ≤ (c.1 + 1) ^ 2 := Nat.pow_le_pow_left (Nat.le_succ _) 2
      have hp1 : c.2.size + 2 ≤ 4 * (c.1 + 1) ^ 2 := by
        have : 1 ≤ (c.1 + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos _); omega
      have hp2 : c.2.totalFanIn + 1 ≤ 4 * (c.1 + 1) ^ 2 := by
        have : 1 ≤ (c.1 + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos _); omega
      have hp3 : c.1 + c.2.size + 2 ≤ 4 * (c.1 + 1) ^ 2 := by
        have : c.1 ≤ (c.1 + 1) ^ 2 := by nlinarith
        have : 1 ≤ (c.1 + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos _); omega
      calc (Unbounded.encExtCircuit 1 c).length
          ≤ 35 * (c.2.size + 2) * (c.2.totalFanIn + 1) * (c.1 + c.2.size + 2) := h1
        _ ≤ 35 * (4 * (c.1 + 1) ^ 2) * (4 * (c.1 + 1) ^ 2) * (4 * (c.1 + 1) ^ 2) := by gcongr
        _ = (35 * 4 * 4 * 4) * (c.1 + 1) ^ 6 := by ring
    refine ⟨fun h => ?_, fun _ => rfl, hlen.trans (hC₀ c.1)⟩
    have h4 : 4 * (2 ^ c.1 - c.2.satCount (Unbounded.extInterpretation majority)) ≤ 2 ^ c.1 :=
      (Nat.mul_le_mul_right _ hpow4).trans h
    omega
  · refine SUBEXP_subset_NSUBEXP (mem_SUBEXP_iff.2 fun ε hε => ?_)
    obtain ⟨M, -, hdom⟩ := eventually_mul_pow_le_two_pow_ceil_rpow 1 1 hε
    have hset : (∅ : Set (List Bool)) =
        {x : List Bool | (fun _ : List Bool => false) x = true} := by ext; simp
    rw [hset]
    exact DTIME_mono_of_eventually_le (eventually_atTop.2 ⟨M, fun n hn => by
      have h1 := hdom n hn; simp only [one_mul, pow_one] at h1
      exact (Nat.le_succ n).trans h1⟩)
      (setOf_mem_DTIME_of_computableInO
        (ComputableInO.const (encIn := encBits) (encMid := encBool) false) (fun _ => le_rfl))
  · refine SUBEXP_subset_NSUBEXP (mem_SUBEXP_iff.2 fun ε hε => ?_)
    obtain ⟨M, -, hdom⟩ := eventually_mul_pow_le_two_pow_ceil_rpow 1 1 hε
    have hset : (Set.univ : Set (List Bool)) =
        {x : List Bool | (fun _ : List Bool => true) x = true} := by ext; simp
    rw [hset]
    exact DTIME_mono_of_eventually_le (eventually_atTop.2 ⟨M, fun n hn => by
      have h1 := hdom n hn; simp only [one_mul, pow_one] at h1
      exact (Nat.le_succ n).trans h1⟩)
      (setOf_mem_DTIME_of_computableInO
        (ComputableInO.const (encIn := encBits) (encMid := encBool) true) (fun _ => le_rfl))

end Cslib.Circuits.Boolean.Threshold
