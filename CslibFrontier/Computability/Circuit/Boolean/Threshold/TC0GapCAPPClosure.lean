/-
Copyright (c) 2026 Karn Seth, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.TC0
public import CslibFrontier.Computability.Circuit.Boolean.Unbounded.Encoding
public import CslibFrontier.Computability.Circuit.FanIn
public import CslibFrontier.Computability.Circuit.SatCount
public import CslibFrontier.Computability.Complexity.Classes.ArthurMerlin
public import CslibFrontier.Computability.Complexity.Classes.EXP
public import CslibFrontier.Computability.Complexity.Classes.InfinitelyOften
public import CslibFrontier.Computability.Complexity.Classes.Oracle.Exponential
public import CslibFrontier.Computability.Complexity.Classes.Promise.Basic
public import CslibFrontier.Computability.Complexity.Classes.Time
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.NthRoot.Defs
import CslibFrontier.Computability.Circuit.Boolean.ACC0.CodeLength
import CslibFrontier.Computability.Circuit.Boolean.ACC0.Padding
import CslibFrontier.Computability.Circuit.Boolean.ACC0.UniversalSimulation
import CslibFrontier.Computability.Circuit.Boolean.Encoding
import CslibFrontier.Computability.Circuit.Boolean.Encoding.PolyTime
import CslibFrontier.Computability.Circuit.Boolean.TCSubsetNC
import CslibFrontier.Computability.Circuit.Boolean.Threshold.WireEquivalence
import CslibFrontier.Computability.Circuit.Boolean.Unbounded.Decoding
import CslibFrontier.Computability.Circuit.Encoding.Check
import CslibFrontier.Computability.Circuit.Encoding.Combinators
import CslibFrontier.Computability.Circuit.Encoding.Depth
import CslibFrontier.Computability.Circuit.Encoding.PolyTime
import CslibFrontier.Computability.Circuit.Replication
import CslibFrontier.Computability.Circuit.ReplicationDepth
import CslibFrontier.Computability.Complexity.Classes.ArthurMerlin.Amplification
import CslibFrontier.Computability.Complexity.Classes.EasyWitness.NEXPEqEXP
import CslibFrontier.Computability.Complexity.Classes.Hierarchy.NondeterministicExponentialTime
import CslibFrontier.Computability.Complexity.Classes.Inclusions
import CslibFrontier.Computability.Complexity.Classes.Time.Verifier
import CslibFrontier.Computability.Complexity.Problems.CircuitValue.Completeness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Range
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Foundations.Analysis.SpecialFunctions.NthRoot
import CslibFrontier.Foundations.Data.Nat.NthRootGrowth
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Subexponential `TC⁰`-GapCAPP and Quantified `TC⁰`-CAPP Closure

This module formalizes the Chen–Tell–Williams closure from subexponential `TC⁰` circuit acceptance
probability approximation (`HasForallSubexpTC0GapCAPP`) and Tell / Chen–Tell quantified `TC⁰`-CAPP
(`HasQuantifiedSubexpTC0CAPP`) to subexponential nondeterministic derandomization and `NEXP` /
`NTIME(2^{n^{1/t}})` / `NE` / `E^NP ⊄ TC⁰` ([Williams2014]; [ImpagliazzoKabanetsWigderson2002];
[ChenTell2019]):

1. **Quantified `TC⁰`-CAPP bootstrapping:** `HasQuantifiedSubexpTC0CAPP` implies
   `HasForallSubexpTC0GapCAPP` via polynomial padding and `12 * u`-fold majority amplification
   (`ampMajorityCircuit`) with an explicit Chernoff/Markov exceptional-input bound.
2. **Win-win subexponential nondeterministic derandomization:**
   `winWin_P_not_subset_TC0_or_subexp_nondet_derand_of_hasForallSubexpTC0GapCAPP` shows that under
   `HasForallSubexpTC0GapCAPP`, either `P encBits ⊄ TC0`, or across every encoding `enc`,
   `PromiseBPP enc ⊆ promiseClass (NTIME enc fun n => 2 ^ ⌈(n : ℝ) ^ ε⌉₊)` for every `ε > 0`,
   `BPP enc ⊆ NSUBEXP enc`, and `MA enc ⊆ NSUBEXP enc`. The verifier guesses a polynomial-size
   `TC⁰` wire-evaluator circuit `E` for the hardwired De Morgan query circuit, checks gate-by-gate
   consistency via an `OR_16`-amplified mismatch circuit (`orAmp 16 (verifyDeMorganExtGen Q E)`),
   and evaluates `E`'s output wire using the gap-CAPP decider.
3. **Unconditional closure from CAPP hypotheses:**
   `exists_mem_NEXP_NTIME_NE_ENP_notMem_TC0_of_hasForallSubexpTC0GapCAPP` and
   `exists_mem_NEXP_NTIME_NE_ENP_notMem_TC0_of_hasQuantifiedSubexpTC0CAPP` combine the win-win
   with `NEXP_eq_MA_of_NEXP_subset_PPoly`, the nondeterministic exponential time hierarchy, and
   `NEXP_subset_constDepth_of_NTIME_two_pow_nthRoot_subset` to obtain languages outside `TC0` in
   `NEXP`, `NTIME(2^{n^{1/t}})` (for every `t ≥ 1`), `NE`, and `ENP`.
4. **Non-degenerate depth-1 CAPP witness:** a polynomial-time top-gate decider `decDepth1`
   establishes `HasForallSubexpDepthGapCAPP 1 ∧ HasQuantifiedSubexpDepthCAPP 1` together with
   inhabited YES and NO depth-1 circuits separated by `decDepth1`.

## Main results

* `HasForallSubexpDepthGapCAPP`
* `HasForallSubexpTC0GapCAPP`
* `HasQuantifiedSubexpDepthCAPP`
* `HasQuantifiedSubexpTC0CAPP`
* `winWin_P_not_subset_TC0_or_subexp_nondet_derand_of_hasForallSubexpTC0GapCAPP`
* `exists_mem_NEXP_NTIME_NE_ENP_notMem_TC0_of_hasForallSubexpTC0GapCAPP`
* `exists_mem_NEXP_NTIME_NE_ENP_notMem_TC0_of_hasQuantifiedSubexpTC0CAPP`

## References

* [R. Williams, *Non-Uniform ACC Circuit Lower Bounds*, JACM 2014][Williams2014]
* [R. Impagliazzo, V. Kabanets, A. Wigderson, *In Search of an Easy Witness*, JCSS 2002]
  [ImpagliazzoKabanetsWigderson2002]
* [L. Chen, R. Tell, *Bootstrapping Results for Threshold Circuits "Just Beyond" Known Lower
  Bounds*, STOC 2019][ChenTell2019]
-/

public section

namespace Cslib.Circuits.Boolean.Threshold

open Turing.MultiTapeTM Cslib.Complexity Cslib.Circuits.Boolean Filter
open scoped Finset

attribute [local irreducible] ComputableInO

/-! ### Public CAPP definitions -/

/-- **Fixed-depth subexponential `TC⁰` gap CAPP** ([ChenTell2019]): for fixed depth `d`, every
encoding-length exponent `k`, and every root exponent `r ≥ 1`, there is a deterministic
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

/-- **All-depth subexponential `TC⁰` gap CAPP** ([ChenTell2019]): `HasForallSubexpDepthGapCAPP d`
for every constant depth `d`. -/
@[expose] def HasForallSubexpTC0GapCAPP : Prop :=
  ∀ d : ℕ, HasForallSubexpDepthGapCAPP d

/-- **Fixed-depth quantified subexponential `TC⁰`-CAPP** (Tell, STOC 2018; [ChenTell2019]):
for fixed depth `d`, there exist size/wire excess `α > 0` and exceptional-input exponent
`δ ∈ (0, 1)` such that for every `r ≥ 1`, there is a deterministic `O(2 ^ Nat.nthRoot r m)`-time
and space algorithm on `Unbounded.encExtCircuit 1` distinguishing depth-`≤ d` circuits with
`size ≤ m ^ (1 + α)` gates and `totalFanIn ≤ m ^ (1 + α)` wires having at most
`2 ^ (m - ⌊m ^ (1 - δ)⌋₊)` rejecting inputs from those having at most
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

/-- **Quantified subexponential `TC⁰`-CAPP** (Tell, STOC 2018; [ChenTell2019]):
`HasQuantifiedSubexpDepthCAPP d` for every constant depth `d`. -/
@[expose] def HasQuantifiedSubexpTC0CAPP : Prop :=
  ∀ d : ℕ, HasQuantifiedSubexpDepthCAPP d

/-! ### Shared encoding-length and win-win closure helpers -/

section SharedHelpers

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

private theorem length_encExtCircuit_le
    (c : (n : ℕ) × Circuit Unbounded.extSignature n 1) :
    (Unbounded.encExtCircuit 1 c).length ≤
      35 * (c.2.size + 2) * (c.2.totalFanIn + 1) * (c.1 + c.2.size + 2) := by
  have h := length_encCode_ext_le_of_totalFanIn c.2
  rw [Unbounded.encExtCircuit, Circuit.encCircuit_apply]
  have hlen : (encProd encUnary (Circuit.encCode Unbounded.encExtOp) (c.1, c.2.code)).length =
      2 * c.1 + 1 + (Circuit.encCode Unbounded.encExtOp c.2.code).length := by
    enc_len
  rw [hlen]
  have hpos : 1 ≤ (c.2.size + 2) * (c.2.totalFanIn + 1) :=
    Nat.mul_pos (by omega) (by omega)
  have h2c : 2 * c.1 + 1 ≤ 3 * (c.2.size + 2) * (c.2.totalFanIn + 1) * (c.1 + c.2.size + 2) := by
    nlinarith
  nlinarith

private theorem exists_mul_pow_le_two_pow_nthRoot {r : ℕ} (hr : 1 ≤ r) (C d : ℕ) :
    ∃ M : ℕ, ∀ n : ℕ, C * (n + 1) ^ d ≤ M * 2 ^ Nat.nthRoot r n + M := by
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1
    (Nat.eventually_mul_pow_le_two_pow_nthRoot (by omega : 0 < r) C d)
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
    exact hA_not (NEXP_subset_constDepth_of_NTIME_two_pow_nthRoot_subset
      Unbounded.toExt ht hAll A hA_NEXP)
  have hNE : ∃ A : Language Bool, (A : Set (List Bool)) ∈ NE encBits ∧ A ∉ TC0 := by
    obtain ⟨A, hA, hnot⟩ := hNTIME 1 le_rfl
    have h1 (n : ℕ) : Nat.nthRoot 1 n = n := by
      have hle : (Nat.nthRoot 1 n) ^ 1 ≤ n := Nat.pow_nthRoot_le (Or.inl (by decide))
      have hlt : n < (Nat.nthRoot 1 n + 1) ^ 1 := Nat.lt_pow_nthRoot_add_one (by decide) n
      rw [pow_one] at hle hlt
      omega
    have hA1 : (A : Set (List Bool)) ∈ NTIME encBits (fun n => 2 ^ (1 * n)) := by
      simpa only [one_mul, h1] using hA
    exact ⟨A, Set.mem_iUnion.2 ⟨1, hA1⟩, hnot⟩
  obtain ⟨A_NE, hA_NE, hA_not⟩ := hNE
  exact ⟨hNEXP, hNTIME, ⟨A_NE, hA_NE, hA_not⟩, ⟨A_NE, NE_subset_ENP encBits hA_NE, hA_not⟩⟩

end SharedHelpers

/-! ### Quantified `TC⁰`-CAPP bootstrapping -/

section QuantifiedTC0CAPP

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
  have h1 := Circuit.depth_comp_le (Circuit.oneGate (σ := Unbounded.extSignature) (.gate t) id)
    (C.replicateScalar t)
  have h2 := Circuit.depth_replicateScalar_le C t
  rw [Circuit.depth_oneGate] at h1
  unfold ampMajorityCircuit
  omega

private theorem size_ampMajorityCircuit {n : ℕ} (t : ℕ) (C : Circuit Unbounded.extSignature n 1) :
    (ampMajorityCircuit t C).size = t * C.size + 1 := by
  simp only [ampMajorityCircuit, Circuit.size_comp, Circuit.size_replicateScalar,
    Circuit.size_oneGate]

private theorem totalFanIn_ampMajorityCircuit {n : ℕ} (t : ℕ)
    (C : Circuit Unbounded.extSignature n 1) :
    (ampMajorityCircuit t C).totalFanIn = t * C.totalFanIn + t := by
  rw [ampMajorityCircuit, Circuit.totalFanIn, Circuit.cost_program_comp,
    Circuit.cost_program_replicateScalar, Circuit.cost_program_oneGate]
  rfl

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
        convert rfl
        ext a
        simp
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
  have h3NB : (3 * (N + #B)) ^ t ≤ (4 * N) ^ t := Nat.pow_le_pow_left (by omega) t
  refine Nat.le_of_mul_le_mul_right ?_ (by positivity : 0 < 3 ^ t)
  have hstep1 :
      2 ^ u * #{xs : Fin t → α | 6 * u ≤ #{j : Fin t | xs j ∈ B}} * 3 ^ t * 2 ^ (6 * u) ≤
        (2 ^ u * 4 ^ t) * N ^ t := by
    calc 2 ^ u * #{xs : Fin t → α | 6 * u ≤ #{j : Fin t | xs j ∈ B}} * 3 ^ t * 2 ^ (6 * u)
        = 2 ^ u * 3 ^ t *
            (2 ^ (6 * u) * #{xs : Fin t → α | 6 * u ≤ #{j : Fin t | xs j ∈ B}}) := by ring
      _ ≤ 2 ^ u * 3 ^ t * (N + #B) ^ t := Nat.mul_le_mul_left _ hmarkov
      _ = 2 ^ u * (3 * (N + #B)) ^ t := by rw [mul_pow]; ring
      _ ≤ 2 ^ u * (4 * N) ^ t := Nat.mul_le_mul_left _ h3NB
      _ = (2 ^ u * 4 ^ t) * N ^ t := by rw [mul_pow]; ring
  have hstep2 : 2 ^ u * 4 ^ t ≤ 2 ^ (6 * u) * 3 ^ t := by
    have hpow := Nat.pow_le_pow_left hnum u
    rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul] at hpow
    simpa only [t, mul_comm 12 u, mul_comm 6 u] using hpow
  have hstep3 : (2 ^ u * 4 ^ t) * N ^ t ≤ (N ^ t * 3 ^ t) * 2 ^ (6 * u) :=
    (Nat.mul_le_mul_right _ hstep2).trans_eq (by ring)
  exact Nat.le_of_mul_le_mul_right (hstep1.trans hstep3) (Nat.two_pow_pos (6 * u))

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
  have hsc_amp : (ampMajorityCircuit t C).satCount I =
      #{x : BitString (t * n) | majority t (fun j => f (BitString.block x j)) = true} :=
    congrArg Finset.card (Finset.filter_congr fun x _ => by rw [eval_ampMajorityCircuit])
  have hcard_blocks (P : (Fin t → BitString n) → Prop) [DecidablePred P] :
      #{x : BitString (t * n) | P (fun j => BitString.block x j)} =
        #{xs : Fin t → BitString n | P xs} :=
    Finset.card_equiv BitString.blocksEquiv fun x => by simp
  have hbad_bound (B : Finset (BitString n)) (hB3 : 3 * #B ≤ 2 ^ n)
      {m : ℕ} (hm : m ≤ #{xs : Fin t → BitString n | 6 * u ≤ #{j : Fin t | xs j ∈ B}}) :
      2 ^ u * m ≤ 2 ^ (t * n) := by
    have hbd := two_pow_mul_card_many_bad_le B (by rw [BitString.card]; exact hB3) u
    rw [BitString.card, ← pow_mul, mul_comm n t] at hbd
    exact (Nat.mul_le_mul_left _ hm).trans hbd
  constructor
  · intro hge
    let B : Finset (BitString n) := Finset.univ.filter fun x => f x = false
    have hsplit_C := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (BitString n))) (fun x => f x = true)
    have hB_eq : #B = 2 ^ n - C.satCount I := by
      have hneg : #{x : BitString n | ¬ f x = true} = #B :=
        congrArg Finset.card (Finset.filter_congr fun x _ => by cases f x <;> decide)
      rw [Finset.card_univ, BitString.card] at hsplit_C
      change C.satCount I + #{x : BitString n | ¬ f x = true} = 2 ^ n at hsplit_C
      omega
    refine hbad_bound B (by omega) ?_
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
        simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
        cases f (xs j) <;> decide)
    rw [Finset.card_univ, Fintype.card_fin] at hsp
    rw [hBxs]
    have ht_eq : t = 12 * u := rfl
    omega
  · intro hle
    let B : Finset (BitString n) := Finset.univ.filter fun x => f x = true
    refine hbad_bound B hle ?_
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

private theorem computableInPolyTime_replicateScalar_code {α : Type} {enc : α ↪ List Bool}
    {n : α → ℕ} {c : (a : α) → Circuit Unbounded.extSignature (n a) 1} {t : α → ℕ}
    (hn : ComputableInPolyTime n enc encUnary)
    (ht : ComputableInPolyTime t enc encUnary)
    (hc : ComputableInPolyTime (fun a => (c a).code) enc (Circuit.encCode Unbounded.encExtOp)) :
    ComputableInPolyTime (fun a => ((c a).replicateScalar (t a)).code) enc
      (Circuit.encCode Unbounded.encExtOp) := by
  let encQ := Circuit.encWithFinUnary enc t
  have hqView : ComputableInPolyTime (fun q : Σ a, Fin (t a) => (q.1, q.2.val))
      encQ (encProd enc encUnary) :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have hfst : ComputableInPolyTime (fun q : Σ a, Fin (t a) => q.1) encQ enc := by polytime
  have hsnd : ComputableInPolyTime (fun q : Σ a, Fin (t a) => q.2.val) encQ encUnary := by
    polytime
  have htn : ComputableInPolyTime (fun a => t a * n a) enc encNat := by polytime
  have hq_tn : ComputableInPolyTime (fun q : Σ a, Fin (t a) => t q.1 * n q.1) encQ encNat := by
    polytime
  have hq_n : ComputableInPolyTime (fun q : Σ a, Fin (t a) => n q.1) encQ encUnary := by polytime
  have hq_c : ComputableInPolyTime (fun q : Σ a, Fin (t a) => (c q.1).code) encQ
      (Circuit.encCode Unbounded.encExtOp) := by
    polytime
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
        encR encQ := by
      polytime
    have hr2 : ComputableInPolyTime (fun r : Σ q : Σ a, Fin (t a), Fin (n q.1) => r.2.val)
        encR encUnary := by
      polytime
    have hcalc : ComputableInPolyTime
        (fun r : Σ q : Σ a, Fin (t a), Fin (n q.1) => r.1.2.val * n r.1.1 + r.2.val)
        encR encNat := by
      polytime
    exact hcalc.of_enc_eq fun r => congrArg encNat <| by
      simp only [finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_mk]
      ring
  exact Circuit.computableInPolyTime_code_pi htn ht
    (Circuit.computableInPolyTime_code_comp hq_tn hq_c hwire)

private theorem computableInPolyTime_ampMajorityCircuit
    {t : (Σ n, Circuit Unbounded.extSignature n 1) → ℕ}
    (ht : ComputableInPolyTime t (Unbounded.encExtCircuit 1) encUnary) :
    ComputableInPolyTime
      (fun c : Σ n, Circuit Unbounded.extSignature n 1 =>
        (⟨t c * c.1, ampMajorityCircuit (t c) c.2⟩ : Σ n, Circuit Unbounded.extSignature n 1))
      (Unbounded.encExtCircuit 1) (Unbounded.encExtCircuit 1) := by
  let encC := Unbounded.encExtCircuit 1
  have hn := Unbounded.computableInPolyTime_extCircuit_arity 1
  have hcode := Unbounded.computableInPolyTime_extCircuit_code 1
  have htn : ComputableInPolyTime (fun c : Σ n, Circuit Unbounded.extSignature n 1 => t c * c.1)
      encC encUnary := by
    polytime
  have hrep := computableInPolyTime_replicateScalar_code hn ht hcode
  have hgate : ComputableInPolyTime
      (fun c : Σ n, Circuit Unbounded.extSignature n 1 =>
        (Circuit.oneGate (σ := Unbounded.extSignature) (.gate (t c)) id).code)
      encC (Circuit.encCode Unbounded.encExtOp) := by
    have hop : ComputableInPolyTime
        (fun c : Σ n, Circuit Unbounded.extSignature n 1 =>
          (Unbounded.ExtOp.gate (t c) : Unbounded.ExtOp))
        encC Unbounded.encExtOp :=
      (by polytime : ComputableInPolyTime
        (fun c : Σ n, Circuit Unbounded.extSignature n 1 => 3 * t c + 3) encC encUnary).of_enc_eq
        fun _ => rfl
    have hrange : ComputableInPolyTime
        (fun c : Σ n, Circuit Unbounded.extSignature n 1 => List.range (t c))
        encC (encList encNat) :=
      ComputableInPolyTime.range_binary.comp ht
    have hraw : ComputableInPolyTime
        (fun c : Σ n, Circuit Unbounded.extSignature n 1 =>
          ([(Unbounded.ExtOp.gate (t c), List.range (t c))], [t c]))
        encC (Circuit.encCode Unbounded.encExtOp) := by
      polytime
    exact hraw.of_enc_eq fun c => congrArg (Circuit.encCode Unbounded.encExtOp) <| by
      simp only [Circuit.code_oneGate]
      congr 1
      congr 1
      congr 1
      refine List.ext_getElem (by simp) fun i _ _ => by simp
  have htop : ComputableInPolyTime
      (fun c : Σ n, Circuit Unbounded.extSignature n 1 => (ampMajorityCircuit (t c) c.2).code)
      encC (Circuit.encCode Unbounded.encExtOp) :=
    Circuit.computableInPolyTime_code_comp (by polytime) hgate hrep
  exact (htn.prod htop).of_enc_eq fun _ => rfl

private theorem totalFanIn_le_length_encCircuit {σ : Signature.{0}}
    (encOp : σ.Op ↪ List Bool) {m : ℕ}
    (c : Σ n, Circuit σ n m) :
    c.2.totalFanIn ≤ (Circuit.encCircuit encOp m c).length := by
  have hprog : ∀ {n g : ℕ} (p : Program σ n g),
      p.cost σ.Arity ≤ (encList (Circuit.encGate encOp) p.code).length := by
    intro n g p
    induction p with
    | empty => simp [Program.cost, Program.code]
    | gate q line ih =>
      rw [Program.cost_gate, Program.code_gate, encList_append, List.length_append,
        encList_cons, List.length_append, length_delimit]
      have h1 := length_le_length_encList encNat line.code.2
      have h2 : σ.Arity line.op ≤ (encList encNat line.code.2).length := by
        simpa only [Line.code, List.length_ofFn] using h1
      have h3 : (Circuit.encGate encOp line.code).length =
          2 * (encOp line.code.1).length + 1 + (encList encNat line.code.2).length := by
        simp only [Circuit.encGate]
        enc_len
      omega
  have htop : (encList (Circuit.encGate encOp) c.2.program.code).length ≤
      (Circuit.encCircuit encOp m c).length := by
    rw [Circuit.encCircuit_apply]
    simp only [Circuit.encCode, Circuit.code]
    enc_len
  exact (hprog c.2.program).trans htop

private theorem nthRoot_mul_pow_le {r ℓ n : ℕ} (hr : 1 ≤ r) (hℓ : 1 ≤ ℓ) :
    Nat.nthRoot (r * (ℓ + 2)) (12 * n ^ (ℓ + 1)) ≤ Nat.nthRoot r n + 12 := by
  have hr0 : r ≠ 0 := by omega
  have htot0 : r * (ℓ + 2) ≠ 0 := by positivity
  by_cases h12 : 12 ≤ n
  · have hmul : 12 * n ^ (ℓ + 1) ≤ n ^ (ℓ + 2) := by
      have hp : n ^ (ℓ + 2) = n * n ^ (ℓ + 1) := pow_succ' n (ℓ + 1)
      rw [hp]
      exact Nat.mul_le_mul_right _ h12
    have hle : Nat.nthRoot (r * (ℓ + 2)) (12 * n ^ (ℓ + 1)) ≤ Nat.nthRoot r n := by
      rw [Nat.le_nthRoot_iff hr0]
      have hpow := Nat.pow_nthRoot_le (n := r * (ℓ + 2)) (a := 12 * n ^ (ℓ + 1)) (Or.inl htot0)
      rw [pow_mul] at hpow
      exact le_of_pow_le_pow_left₀ (by omega) (Nat.zero_le _) (hpow.trans hmul)
    omega
  · have hpow : 12 * n ^ (ℓ + 1) ≤ 12 ^ (ℓ + 2) := by
      have hp : 12 ^ (ℓ + 2) = 12 * 12 ^ (ℓ + 1) := pow_succ' 12 (ℓ + 1)
      rw [hp]
      exact Nat.mul_le_mul_left 12 (Nat.pow_le_pow_left (by omega : n ≤ 12) (ℓ + 1))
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

private theorem eventually_amp_wire_le {k ℓ : ℕ} {α : ℝ} (hα : 0 < α)
    (hℓ_alpha : ((k + 1 : ℕ) : ℝ) / ((ℓ + 1 : ℕ) : ℝ) < α) :
    ∀ᶠ n : ℕ in atTop,
      ((12 * n ^ ℓ * ((n + 1) ^ k + 1) : ℕ) : ℝ) ≤ ((12 * n ^ (ℓ + 1) : ℕ) : ℝ) ^ (1 + α) := by
  have hexp : 0 < ((ℓ + 1 : ℕ) : ℝ) * α - (k : ℝ) := by
    have := (div_lt_iff₀ (by positivity : (0 : ℝ) < ((ℓ + 1 : ℕ) : ℝ))).1 hℓ_alpha
    cast_linarith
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
    have hnk : (n + 1) ^ k ≤ 2 ^ k * n ^ k :=
      (Nat.pow_le_pow_left (by omega) k).trans_eq (mul_pow 2 n k)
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
          cast_linarith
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
    cast_linarith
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
        rw [← Real.rpow_add hn_pos]
        congr 1
        ring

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
        c.2.eval I (fun i => x (Fin.castAdd N₁ i)) 0 = true) :=
    Finset.filter_congr fun x _ => by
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

private theorem computableInPolyTime_padExtCirc (N₁ : ℕ) :
    ComputableInPolyTime (padExtCirc N₁)
      (Unbounded.encExtCircuit 1) (Unbounded.encExtCircuit 1) := by
  let encC := Unbounded.encExtCircuit 1
  have hn := Unbounded.computableInPolyTime_extCircuit_arity 1
  have hcode := Unbounded.computableInPolyTime_extCircuit_code 1
  have hrange : ComputableInPolyTime
      (fun c : Σ n, Circuit Unbounded.extSignature n 1 => List.range c.1)
      encC (encList encNat) :=
    ComputableInPolyTime.range_binary.comp hn
  have hwire : ComputableInPolyTime
      (fun c : Σ n, Circuit Unbounded.extSignature n 1 =>
        (Circuit.wiring Unbounded.extSignature (Fin.castAdd N₁ : Fin c.1 → Fin (c.1 + N₁))).code)
      encC (Circuit.encCode Unbounded.encExtOp) :=
    (by polytime : ComputableInPolyTime
      (fun c : Σ n, Circuit Unbounded.extSignature n 1 =>
        (([] : List (Unbounded.ExtOp × List ℕ)), List.range c.1))
      encC (Circuit.encCode Unbounded.encExtOp)).of_enc_eq fun c =>
      congrArg (Circuit.encCode Unbounded.encExtOp) (by simp only [Circuit.code_wiring_castAdd])
  have hcomp_c : ComputableInPolyTime
      (fun c : Σ n, Circuit Unbounded.extSignature n 1 => (padExtCirc N₁ c).2.code)
      encC (Circuit.encCode Unbounded.encExtOp) :=
    Circuit.computableInPolyTime_code_comp (by polytime) hcode hwire
  have hadd : ComputableInPolyTime
      (fun c : Σ n, Circuit Unbounded.extSignature n 1 => c.1 + N₁) encC encUnary := by
    polytime
  exact (hadd.prod hcomp_c).of_enc_eq fun _ => rfl

private theorem exists_amp_exponent {k : ℕ} {α δ : ℝ} (hα : 0 < α) (hδ : 0 < δ) :
    ∃ ℓ : ℕ, 1 ≤ ℓ ∧ ((k + 1 : ℕ) : ℝ) / ((ℓ + 1 : ℕ) : ℝ) < α ∧
      (1 : ℝ) / ((ℓ + 1 : ℕ) : ℝ) < δ := by
  obtain ⟨ℓ₁, hℓ₁⟩ := exists_nat_gt ((k + 2 : ℝ) / α)
  obtain ⟨ℓ₂, hℓ₂⟩ := exists_nat_gt (1 / δ)
  let ℓ : ℕ := max (max ℓ₁ ℓ₂) 2
  refine ⟨ℓ, by dsimp only [ℓ]; omega, ?_, ?_⟩
  · have h1 : (k + 2 : ℝ) < ℓ * α := (div_lt_iff₀ hα).1 <|
      hℓ₁.trans_le (by exact_mod_cast (le_max_left ℓ₁ ℓ₂).trans (le_max_left _ 2))
    rw [div_lt_iff₀ (by positivity)]
    cast_nlinarith
  · have h2 : (1 : ℝ) < ℓ * δ := (div_lt_iff₀ hδ).1 <|
      hℓ₂.trans_le (by exact_mod_cast (le_max_right ℓ₁ ℓ₂).trans (le_max_left _ 2))
    rw [div_lt_iff₀ (by positivity)]
    cast_nlinarith

private def ampPadCirc (ℓ N₁ : ℕ) (c : Σ n, Circuit Unbounded.extSignature n 1) :
    Σ n, Circuit Unbounded.extSignature n 1 :=
  let p := padExtCirc N₁ c
  ⟨12 * p.1 ^ ℓ * p.1, ampMajorityCircuit (12 * p.1 ^ ℓ) p.2⟩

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
    dsimp only [ampPadCirc, padExtCirc, n']
    rw [pow_succ]
    ring
  have hbuild_M₀ : M₀ ≤ (ampPadCirc ℓ N₁ c).1 := by
    rw [hbuild_n]
    have := Nat.le_self_pow (by omega : ℓ + 1 ≠ 0) n'
    nlinarith
  have hpad_depth : (padExtCirc N₁ c).2.depth ≤ d := by
    dsimp only [padExtCirc]
    exact (Circuit.depth_comp_le _ _).trans (by rw [Circuit.depth_wiring, add_zero]; exact hcd)
  have hbuild_depth : (ampPadCirc ℓ N₁ c).2.depth ≤ d + 1 :=
    (depth_ampMajorityCircuit_le _ _).trans (Nat.add_le_add_right hpad_depth 1)
  have hpad_size : (padExtCirc N₁ c).2.size ≤ (n' + 1) ^ k := by
    have hsz : (padExtCirc N₁ c).2.size = c.2.size := by
      simp only [padExtCirc, Circuit.size_comp, Circuit.size_wiring, zero_add]
    rw [hsz]
    exact ((Circuit.size_le_length_encCircuit (σ := Unbounded.extSignature)
      Unbounded.encExtOp c).trans hclen).trans (Nat.pow_le_pow_left (by omega) k)
  have hbuild_size : ((ampPadCirc ℓ N₁ c).2.size : ℝ) ≤ ((ampPadCirc ℓ N₁ c).1 : ℝ) ^ (1 + α) := by
    have hs_eq : (ampPadCirc ℓ N₁ c).2.size = 12 * n' ^ ℓ * (padExtCirc N₁ c).2.size + 1 := by
      dsimp only [ampPadCirc]
      rw [size_ampMajorityCircuit]
      rfl
    rw [hs_eq, hbuild_n]
    have hle : 12 * n' ^ ℓ * (padExtCirc N₁ c).2.size + 1 ≤ 12 * n' ^ ℓ * ((n' + 1) ^ k + 1) := by
      rw [Nat.mul_add, mul_one]
      exact Nat.add_le_add (Nat.mul_le_mul_left _ hpad_size)
        (Nat.mul_pos (by decide) (Nat.pow_pos (by omega : 0 < n')))
    exact (by exact_mod_cast hle :
      ((12 * n' ^ ℓ * (padExtCirc N₁ c).2.size + 1 : ℕ) : ℝ) ≤ _).trans hwire_n'
  have hpad_wire : (padExtCirc N₁ c).2.totalFanIn ≤ (n' + 1) ^ k := by
    have hfi : (padExtCirc N₁ c).2.totalFanIn = c.2.totalFanIn := by
      unfold padExtCirc Circuit.totalFanIn
      rw [Circuit.cost_program_comp, Circuit.cost_program_wiring, zero_add]
    rw [hfi]
    exact ((totalFanIn_le_length_encCircuit (σ := Unbounded.extSignature)
      Unbounded.encExtOp c).trans hclen).trans (Nat.pow_le_pow_left (by omega) k)
  have hbuild_wire :
      ((ampPadCirc ℓ N₁ c).2.totalFanIn : ℝ) ≤ ((ampPadCirc ℓ N₁ c).1 : ℝ) ^ (1 + α) := by
    have hw_eq : (ampPadCirc ℓ N₁ c).2.totalFanIn =
        12 * n' ^ ℓ * ((padExtCirc N₁ c).2.totalFanIn + 1) := by
      dsimp only [ampPadCirc]
      rw [totalFanIn_ampMajorityCircuit]
      change 12 * n' ^ ℓ * (padExtCirc N₁ c).2.totalFanIn + 12 * n' ^ ℓ = _
      ring
    rw [hw_eq, hbuild_n]
    have hle := Nat.mul_le_mul_left (12 * n' ^ ℓ) (Nat.add_le_add_right hpad_wire 1)
    exact (by exact_mod_cast hle :
      ((12 * n' ^ ℓ * ((padExtCirc N₁ c).2.totalFanIn + 1) : ℕ) : ℝ) ≤ _).trans hwire_n'
  refine ⟨hbuild_n, hbuild_M₀, hbuild_depth, hbuild_size, hbuild_wire, ?_⟩
  rw [hbuild_n]
  exact Nat.floor_le_of_le hexc_n'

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
  · rw [hpad_sat]
    simp only [padExtCirc, pow_add]
    linarith [Nat.mul_le_mul_right (2 ^ N₁) hyes]
  · rw [hpad_sat]
    simp only [padExtCirc, pow_add]
    linarith [Nat.mul_le_mul_right (2 ^ N₁) hno]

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
    have := Nat.one_le_pow k (c.1 + 1) (Nat.succ_pos _)
    omega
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
    have h1 := nthRoot_mul_pow_le (r := r) (ℓ := ℓ) (n := c.1 + N₁) hr hℓ_pos
    have h2 := nthRoot_add_le (r := r) (n := c.1) (K := N₁) hr
    omega
  have hTQ_le : TQ (ampPadCirc ℓ N₁ c) ≤
      C₀ * 2 ^ (12 + N₁ + 1) * 2 ^ Nat.nthRoot r c.1 + C₀ :=
    calc TQ (ampPadCirc ℓ N₁ c)
        ≤ C₀ * 2 ^ Nat.nthRoot (r * (ℓ + 2)) (ampPadCirc ℓ N₁ c).1 + C₀ := hq_time
      _ ≤ C₀ * 2 ^ (Nat.nthRoot r c.1 + (12 + N₁ + 1)) + C₀ :=
          Nat.add_le_add_right (Nat.mul_le_mul_left C₀ (Nat.pow_le_pow_right two_pos hroot)) C₀
      _ = C₀ * 2 ^ (12 + N₁ + 1) * 2 ^ Nat.nthRoot r c.1 + C₀ := by rw [pow_add]; ring
  exact (Nat.add_le_add hpoly_part hTQ_le).trans (by rw [add_mul, add_mul]; omega)

private theorem hasForallSubexpDepthGapCAPP_of_quantified {d : ℕ}
    (hQ : HasQuantifiedSubexpDepthCAPP (d + 1)) : HasForallSubexpDepthGapCAPP d := by
  intro k r hr
  obtain ⟨α, δ, M₀, hα, hδ, -, halg⟩ := hQ
  obtain ⟨ℓ, hℓ_pos, hℓ_alpha, hℓ_delta⟩ := exists_amp_exponent (k := k) hα hδ
  obtain ⟨decQ, TQ, C₀, hdecQ_O, hdecQ_spec⟩ := halg (r * (ℓ + 2)) (by nlinarith)
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 (((eventually_amp_wire_le hα hℓ_alpha).and
    (eventually_amp_exc_le hδ hℓ_delta)).and (eventually_ge_atTop (max M₀ 2)))
  have hn := Unbounded.computableInPolyTime_extCircuit_arity 1
  have ht_pt : ComputableInPolyTime (fun c : Σ n, Circuit Unbounded.extSignature n 1 =>
      12 * c.1 ^ ℓ) (Unbounded.encExtCircuit 1) encUnary := by
    polytime
  obtain ⟨Tb, Sb, hTb, hSb, hbuildO⟩ := ((computableInPolyTime_ampMajorityCircuit ht_pt).comp
    (computableInPolyTime_padExtCirc N₁)).exists_computableInO
  obtain ⟨Cb, db, hCb⟩ := hTb.exists_le
  obtain ⟨Cs, ds, hCs⟩ := hSb.exists_le
  let Ttot (c : Σ n, Circuit Unbounded.extSignature n 1) : ℕ :=
    max (Tb c) (Sb c) + TQ (ampPadCirc ℓ N₁ c)
  have hdec_O : ComputableInO (fun c => decQ (ampPadCirc ℓ N₁ c)) (Unbounded.encExtCircuit 1)
      encBool Ttot Ttot := (hdecQ_O.comp hbuildO).mono_le
    (fun c => Nat.add_le_add_right (le_max_left _ _) _)
    (fun c => Nat.add_le_add_right (le_max_right _ _) _)
  obtain ⟨Mp, hMp⟩ := exists_mul_pow_le_two_pow_nthRoot hr
    ((Cb + Cs) * 2 ^ max db ds) (k * max db ds)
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

private theorem hasForallSubexpTC0GapCAPP_of_quantified (hQ : HasQuantifiedSubexpTC0CAPP) :
    HasForallSubexpTC0GapCAPP :=
  fun d => hasForallSubexpDepthGapCAPP_of_quantified (hQ (d + 1))

end QuantifiedTC0CAPP

/-! ### Constant-depth gate-consistency verification -/

section GateMismatchHelpers

open Cslib.Circuits.Boolean.Unbounded

private def fNot {k : ℕ} (a : Formula extSignature k) : Formula extSignature k :=
  .gate (.ac .not) fun _ => a

private def fAnd2 {k : ℕ} (a b : Formula extSignature k) : Formula extSignature k :=
  .gate (.ac (.and 2)) ![a, b]

private def fAnd3 {k : ℕ} (a b c : Formula extSignature k) : Formula extSignature k :=
  .gate (.ac (.and 3)) ![a, b, c]

private def fOr2 {k : ℕ} (a b : Formula extSignature k) : Formula extSignature k :=
  .gate (.ac (.or 2)) ![a, b]

private def fOr3 {k : ℕ} (a b c : Formula extSignature k) : Formula extSignature k :=
  .gate (.ac (.or 3)) ![a, b, c]

private def mismatchConstFalse : Formula extSignature 1 := .input 0

private def mismatchConstTrue : Formula extSignature 1 := fNot (.input 0)

private def mismatchNot : Formula extSignature 2 :=
  fOr2 (fAnd2 (.input 0) (.input 1)) (fAnd2 (fNot (.input 0)) (fNot (.input 1)))

private def mismatchAnd : Formula extSignature 3 :=
  fOr3 (fAnd2 (.input 0) (fNot (.input 1)))
    (fAnd2 (.input 0) (fNot (.input 2)))
    (fAnd3 (fNot (.input 0)) (.input 1) (.input 2))

private def mismatchOr : Formula extSignature 3 :=
  fOr3 (fAnd2 (fNot (.input 0)) (.input 1))
    (fAnd2 (fNot (.input 0)) (.input 2))
    (fAnd3 (.input 0) (fNot (.input 1)) (fNot (.input 2)))

private theorem eval_fNot (g : ∀ m, BooleanFunction m) {k : ℕ}
    (a : Formula extSignature k) (v : BitString k) :
    (fNot a).eval (extInterpretation g) v = !(a.eval (extInterpretation g) v) := by
  simp only [fNot, Formula.eval_gate, extInterpretation_ac, Unbounded.interpretation_not]

private theorem eval_fAnd2 (g : ∀ m, BooleanFunction m) {k : ℕ}
    (a b : Formula extSignature k) (v : BitString k) :
    (fAnd2 a b).eval (extInterpretation g) v =
      (a.eval (extInterpretation g) v && b.eval (extInterpretation g) v) := by
  simp only [fAnd2, Formula.eval_gate, extInterpretation_ac, interpretation_and,
    Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  cases a.eval (extInterpretation g) v <;> cases b.eval (extInterpretation g) v <;> rfl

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

private theorem eval_fOr2 (g : ∀ m, BooleanFunction m) {k : ℕ}
    (a b : Formula extSignature k) (v : BitString k) :
    (fOr2 a b).eval (extInterpretation g) v =
      (a.eval (extInterpretation g) v || b.eval (extInterpretation g) v) := by
  simp only [fOr2, Formula.eval_gate, extInterpretation_ac, interpretation_or,
    Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  cases a.eval (extInterpretation g) v <;> cases b.eval (extInterpretation g) v <;> rfl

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

private theorem eval_mismatchConstFalse (g : ∀ m, BooleanFunction m) (v : BitString 1) :
    mismatchConstFalse.eval (extInterpretation g) v = (v 0 != false) := by
  simp only [mismatchConstFalse, Formula.eval_input]
  cases v 0 <;> rfl

private theorem eval_mismatchConstTrue (g : ∀ m, BooleanFunction m) (v : BitString 1) :
    mismatchConstTrue.eval (extInterpretation g) v = (v 0 != true) := by
  simp only [mismatchConstTrue, eval_fNot, Formula.eval_input]
  cases v 0 <;> rfl

private theorem eval_mismatchNot (g : ∀ m, BooleanFunction m) (v : BitString 2) :
    mismatchNot.eval (extInterpretation g) v = (v 0 != !v 1) := by
  simp only [mismatchNot, eval_fOr2, eval_fAnd2, eval_fNot, Formula.eval_input]
  cases v 0 <;> cases v 1 <;> rfl

private theorem eval_mismatchAnd (g : ∀ m, BooleanFunction m) (v : BitString 3) :
    mismatchAnd.eval (extInterpretation g) v = (v 0 != (v 1 && v 2)) := by
  simp only [mismatchAnd, eval_fOr3, eval_fAnd3, eval_fAnd2, eval_fNot, Formula.eval_input]
  cases v 0 <;> cases v 1 <;> cases v 2 <;> rfl

private theorem eval_mismatchOr (g : ∀ m, BooleanFunction m) (v : BitString 3) :
    mismatchOr.eval (extInterpretation g) v = (v 0 != (v 1 || v 2)) := by
  simp only [mismatchOr, eval_fOr3, eval_fAnd3, eval_fAnd2, eval_fNot, Formula.eval_input]
  cases v 0 <;> cases v 1 <;> cases v 2 <;> rfl

private theorem finAppend_equivFin {q s : ℕ} (x : BitString q) (e : Fin s → Bool) (w : Wire q s) :
    Fin.append x e (Wire.equivFin q s w) = Wire.elim x e w := by
  cases w with
  | input i => simp only [Wire.equivFin_input, Fin.append_left, Wire.elim_input]
  | gate k => simp only [Wire.equivFin_gate, Fin.append_right, Wire.elim_gate]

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

private theorem depth_gateMismatch_le {q m_out : ℕ} (Q : Circuit Boolean.signature q m_out)
    (k : Fin Q.size) : (gateMismatch Q k).depth ≤ 3 := by
  unfold gateMismatch
  rcases Q.program.lines k with ⟨op, ws⟩
  cases op with
  | const b => cases b <;> exact depth_rename_toCircuit_le _ _ (by decide)
  | not => exact depth_rename_toCircuit_le _ _ (by decide)
  | and => exact depth_rename_toCircuit_le _ _ (by decide)
  | or => exact depth_rename_toCircuit_le _ _ (by decide)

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

private def gateMismatchCode (nW q k : ℕ) (g : Boolean.Op × List ℕ) :
    List (ExtOp × List ℕ) × List ℕ :=
  match g.1 with
  | .const false => Circuit.formulaCode nW mismatchConstFalse fun _ => q + k
  | .const true => Circuit.formulaCode nW mismatchConstTrue fun _ => q + k
  | .not => Circuit.formulaCode nW mismatchNot ![q + k, g.2.getD 0 0]
  | .and => Circuit.formulaCode nW mismatchAnd ![q + k, g.2.getD 0 0, g.2.getD 1 0]
  | .or => Circuit.formulaCode nW mismatchOr ![q + k, g.2.getD 0 0, g.2.getD 1 0]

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
    congr 1
    funext i
    match i with
    | 0 => rfl
    | 1 => simp only [Line.code, List.ofFn_succ, List.getD_cons_zero, Wire.toNat]; rfl
  | and =>
    rw [← Circuit.formulaCode_eq_code]
    congr 1
    funext i
    match i with
    | 0 => rfl
    | 1 => simp only [Line.code, List.ofFn_succ, List.getD_cons_zero, Wire.toNat]; rfl
    | 2 =>
      simp only [Line.code, List.ofFn_succ, List.getD_cons_succ, List.getD_cons_zero, Wire.toNat]
      rfl
  | or =>
    rw [← Circuit.formulaCode_eq_code]
    congr 1
    funext i
    match i with
    | 0 => rfl
    | 1 => simp only [Line.code, List.ofFn_succ, List.getD_cons_zero, Wire.toNat]; rfl
    | 2 =>
      simp only [Line.code, List.ofFn_succ, List.getD_cons_succ, List.getD_cons_zero, Wire.toNat]
      rfl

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

private theorem computableInPolyTime_gateMismatchCode :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × ((Boolean.Op × List ℕ) × ℕ) =>
        gateMismatchCode p.1.1 p.1.2 p.2.2 p.2.1)
      (encProd (encProd encNat encNat) (encProd Boolean.encGate encUnary))
      (Circuit.encCode encExtOp) := by
  let In := (ℕ × ℕ) × ((Boolean.Op × List ℕ) × ℕ)
  let encIn := encProd (encProd encNat encNat) (encProd Boolean.encGate encUnary)
  have hnW : ComputableInPolyTime (fun p : In => p.1.1) encIn encNat := by polytime
  have hout : ComputableInPolyTime (fun p : In => p.1.2 + p.2.2) encIn encNat := by polytime
  have hop : ComputableInPolyTime (fun p : In => p.2.1.1) encIn Boolean.encOp := by polytime
  have hws : ComputableInPolyTime (fun p : In => p.2.1.2) encIn (encList encNat) := by polytime
  have hw0 : ComputableInPolyTime (fun p : In => p.2.1.2.getD 0 0) encIn encNat :=
    ((ComputableInPolyTime.headD (encA := encNat) (encL := encList encNat) 0).comp hws).of_enc_eq
      fun p => congrArg encNat (by dsimp only [Function.comp_apply]; cases p.2.1.2 <;> rfl)
  have hw1 : ComputableInPolyTime (fun p : In => p.2.1.2.getD 1 0) encIn encNat :=
    ((ComputableInPolyTime.headD (encA := encNat) (encL := encList encNat) 0).comp
      ((ComputableInPolyTime.tail (encA := encNat) (encL := encList encNat)).comp hws)).of_enc_eq
      fun p => congrArg encNat (by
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
    (ComputableInPolyTime.of_finite (encIn := Boolean.encOp) (encOut := encBool) fun op =>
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
  have hor := Circuit.depth_comp_le
    (Circuit.oneGate (σ := Unbounded.extSignature) (.ac (.or Q.size)) id)
    (Circuit.pi (gateMismatch Q))
  rw [Circuit.depth_oneGate] at hor
  have hall := Circuit.depth_append_le
    (Circuit.wiring Unbounded.extSignature (id : Fin q → Fin q)) E
  rw [Circuit.depth_wiring, Nat.zero_max] at hall
  have hcomp := Circuit.depth_comp_le
    ((Circuit.oneGate (σ := Unbounded.extSignature) (.ac (.or Q.size)) id).comp
      (Circuit.pi (gateMismatch Q)))
    ((Circuit.wiring Unbounded.extSignature id).append E)
  omega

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
  let encE := Circuit.encCode Unbounded.encExtOp
  let In := ℕ × (List (Boolean.Op × List ℕ) × (List (Unbounded.ExtOp × List ℕ) × List ℕ))
  let encIn := encProd encUnary (encProd (encList Boolean.encGate) encE)
  have hqU : ComputableInPolyTime (fun p : In => p.1) encIn encUnary := by polytime
  have hqB : ComputableInPolyTime (fun p : In => p.1) encIn encNat := by polytime
  have hsU : ComputableInPolyTime (fun p : In => p.2.1.length) encIn encUnary := by polytime
  have hnWB : ComputableInPolyTime (fun p : In => p.1 + p.2.1.length) encIn encNat := by polytime
  have hE : ComputableInPolyTime (fun p : In => p.2.2) encIn encE := by polytime
  have hzip : ComputableInPolyTime (fun p : In => p.2.1.zipIdx) encIn
      (encList (encProd Boolean.encGate encUnary)) :=
    (ComputableInPolyTime.zipIdx Boolean.encGate).comp (by polytime)
  have hchecks : ComputableInPolyTime
      (fun p : In => p.2.1.zipIdx.map fun gk =>
        gateMismatchCode (p.1 + p.2.1.length) p.1 gk.2 gk.1)
      encIn (encList encE) :=
    ComputableInPolyTime.mapWithInput hzip
      (computableInPolyTime_gateMismatchCode.comp
        (((hnWB.prod hqB).comp (ComputableInPolyTime.fst _ _)).prod (ComputableInPolyTime.snd _ _)))
  have hpi := Circuit.computableInPolyTime_appendCodes hnWB hchecks
  have hrangeS : ComputableInPolyTime (fun p : In => List.range p.2.1.length)
      encIn (encList encNat) :=
    ComputableInPolyTime.range_binary.comp hsU
  have horOp : ComputableInPolyTime (fun p : In => Unbounded.ExtOp.ac (.or p.2.1.length))
      encIn Unbounded.encExtOp :=
    Unbounded.computableInPolyTime_extOr.comp hsU
  have horCode : ComputableInPolyTime
      (fun p : In => ([((Unbounded.ExtOp.ac (.or p.2.1.length)),
          List.range p.2.1.length)], [p.2.1.length]))
      encIn encE := by
    polytime
  have hrangeQList : ComputableInPolyTime (fun p : In => List.range p.1) encIn (encList encNat) :=
    ComputableInPolyTime.range_binary.comp hqU
  have hrangeQ : ComputableInPolyTime (fun p : In => (([] : List (Unbounded.ExtOp × List ℕ)),
      List.range p.1)) encIn encE := by
    polytime
  have hallW := Circuit.computableInPolyTime_appendCode hqB hrangeQ hE
  exact Circuit.computableInPolyTime_compCode hqB
    (Circuit.computableInPolyTime_compCode hnWB horCode hpi) hallW

end GateMismatchHelpers

/-! ### `OR_t` amplification, query circuits, and gap-CAPP closure -/

section GapCAPPClosure

private def orAmp {n : ℕ} (t : ℕ) (C : Circuit Unbounded.extSignature n 1) :
    Circuit Unbounded.extSignature (t * n) 1 :=
  (Circuit.oneGate (σ := Unbounded.extSignature) (.ac (.or t)) id).comp (C.replicateScalar t)

private theorem eval_orAmp (g : ∀ k, BooleanFunction k) {n : ℕ} (t : ℕ)
    (C : Circuit Unbounded.extSignature n 1) (x : BitString (t * n)) :
    (orAmp t C).eval (Unbounded.extInterpretation g) x 0 =
      decide (∃ j : Fin t,
        C.eval (Unbounded.extInterpretation g) (BitString.block x j) 0 = true) := by
  rw [orAmp, Circuit.eval_comp, Circuit.eval_oneGate, Circuit.eval_replicateScalar]
  rfl

private theorem eval_orAmp_eq_false_iff (g : ∀ k, BooleanFunction k) {n : ℕ} (t : ℕ)
    (C : Circuit Unbounded.extSignature n 1) (x : BitString (t * n)) :
    (orAmp t C).eval (Unbounded.extInterpretation g) x 0 = false ↔
      ∀ j : Fin t, C.eval (Unbounded.extInterpretation g) (BitString.block x j) 0 = false := by
  rw [eval_orAmp, decide_eq_false_iff_not, not_exists]
  simp only [Bool.not_eq_true]

private theorem depth_orAmp_le {n : ℕ} (t : ℕ) (C : Circuit Unbounded.extSignature n 1) :
    (orAmp t C).depth ≤ C.depth + 1 := by
  rw [orAmp]
  calc ((Circuit.oneGate (σ := Unbounded.extSignature) (.ac (.or t)) id).comp
        (C.replicateScalar t)).depth
      ≤ (Circuit.oneGate (σ := Unbounded.extSignature) (.ac (.or t)) id).depth +
          (C.replicateScalar t).depth := Circuit.depth_comp_le _ _
    _ ≤ 1 + C.depth := Nat.add_le_add (Circuit.depth_oneGate _ _).le
        (Circuit.depth_replicateScalar_le C t)
    _ = C.depth + 1 := Nat.add_comm 1 _

private theorem size_orAmp {n : ℕ} (t : ℕ) (C : Circuit Unbounded.extSignature n 1) :
    (orAmp t C).size = t * C.size + 1 := by
  rw [orAmp, Circuit.size_comp, Circuit.size_replicateScalar, Circuit.size_oneGate]

private theorem totalFanIn_orAmp {n : ℕ} (t : ℕ) (C : Circuit Unbounded.extSignature n 1) :
    (orAmp t C).totalFanIn = t * C.totalFanIn + t := by
  rw [orAmp, Circuit.totalFanIn, Circuit.cost_program_comp,
    Circuit.cost_program_replicateScalar, Circuit.cost_program_oneGate]
  rfl

private theorem satCount_orAmp_compl (g : ∀ k, BooleanFunction k) {n : ℕ} (t : ℕ)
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
      #{xs : Fin t → BitString n | ∀ j : Fin t, xs j ∈ B} :=
    Finset.card_equiv BitString.blocksEquiv fun x => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, B]
      rfl
  rw [heqv]
  have hpi : (Finset.univ.filter fun xs : Fin t → BitString n => ∀ j : Fin t, xs j ∈ B) =
      Fintype.piFinset fun _ : Fin t => B := by
    ext xs
    simp
  rw [hpi, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private theorem satCount_orAmp_zero (g : ∀ k, BooleanFunction k) {n : ℕ} (t : ℕ)
    {C : Circuit Unbounded.extSignature n 1}
    (hzero : C.satCount (Unbounded.extInterpretation g) = 0) :
    (orAmp t C).satCount (Unbounded.extInterpretation g) = 0 := by
  have hcompl := satCount_orAmp_compl g t C
  rw [hzero, Nat.sub_zero, ← pow_mul, mul_comm n t] at hcompl
  have hle : (orAmp t C).satCount (Unbounded.extInterpretation g) ≤ 2 ^ (t * n) := by
    simpa only [Circuit.satCount] using
      (Finset.card_filter_le (Finset.univ : Finset (BitString (t * n)))
        (fun x => (orAmp t C).eval (Unbounded.extInterpretation g) x 0 = true)).trans_eq
        (by simp)
  omega

private theorem satCount_orAmp_cheating (g : ∀ k, BooleanFunction k) {n : ℕ}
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
  rw [mul_pow, mul_pow, ← satCount_orAmp_compl g 16 C, ← pow_mul, mul_comm n 16] at hpow
  have hconst : 3 * 11 ^ 16 < 12 ^ 16 := by decide
  have h1 : 3 * 12 ^ 16 * (2 ^ (16 * n) - (orAmp 16 C).satCount I) ≤
      3 * 11 ^ 16 * 2 ^ (16 * n) := by
    nlinarith
  have h2 : 3 * 11 ^ 16 * 2 ^ (16 * n) ≤ 12 ^ 16 * 2 ^ (16 * n) :=
    Nat.mul_le_mul_right _ hconst.le
  have h3 : 12 ^ 16 * (3 * (2 ^ (16 * n) - (orAmp 16 C).satCount I)) ≤
      12 ^ 16 * 2 ^ (16 * n) := by
    linarith
  have h4 : 3 * (2 ^ (16 * n) - (orAmp 16 C).satCount I) ≤ 2 ^ (16 * n) :=
    Nat.le_of_mul_le_mul_left h3 (by decide)
  omega

private theorem computableInPolyTime_orAmp {α : Type} {enc : α ↪ List Bool}
    {n : α → ℕ} {C : (a : α) → Circuit Unbounded.extSignature (n a) 1}
    (t : ℕ) (hn : ComputableInPolyTime n enc encUnary)
    (hC : ComputableInPolyTime (fun a => (C a).code) enc
      (Circuit.encCode Unbounded.encExtOp)) :
    ComputableInPolyTime (fun a => ⟨t * n a, orAmp t (C a)⟩) enc
      (Unbounded.encExtCircuit 1) := by
  let encExtC := Circuit.encCode Unbounded.encExtOp
  have htnU : ComputableInPolyTime (fun a => t * n a) enc encUnary := by polytime
  have htn : ComputableInPolyTime (fun a => t * n a) enc encNat := by polytime
  have hrep := computableInPolyTime_replicateScalar_code hn (ComputableInPolyTime.const t) hC
  have hraw := Circuit.computableInPolyTime_compCode htn
    (ComputableInPolyTime.const (encIn := enc) (encOut := encExtC)
      (Circuit.oneGate (σ := Unbounded.extSignature) (.ac (.or t)) id).code)
    hrep
  have hcode : ComputableInPolyTime (fun a => (orAmp t (C a)).code) enc encExtC :=
    hraw.of_enc_eq fun a => congrArg encExtC (by rw [orAmp, Circuit.code_comp])
  exact (htnU.prod hcode).of_enc_eq fun a => by
    rw [Unbounded.encExtCircuit, Circuit.encCircuit_apply]

/-! #### De Morgan prefix hardwiring, query circuits, and wire-evaluator extraction -/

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
      have hkm : k - pref.length < m := by
        simp at hk₂
        omega
      have hcast : (⟨k, hk'⟩ : Fin (pref.length + m)) =
          Fin.natAdd pref.length ⟨k - pref.length, hkm⟩ := by
        ext
        simp
        omega
      rw [hcast, Fin.addCases_right, Circuit.code_wiring, List.getElem_map]
      simp [List.ofFn_succ, List.ofFn_zero]

private theorem computableInPolyTime_hardwireBoolPrefixCode {γ : Type} {encIn : γ ↪ List Bool}
    {pref : γ → List Bool} {m : γ → ℕ}
    (hpref : ComputableInPolyTime pref encIn encBits)
    (hm : ComputableInPolyTime m encIn encUnary) :
    ComputableInPolyTime (fun x => hardwireBoolPrefixCode (pref x) (m x)) encIn
      Boolean.encCode := by
  let encBC := Boolean.encCode
  have hmB : ComputableInPolyTime m encIn encNat := by polytime
  have hconst_op : ComputableInPolyTime (fun b : Bool => Boolean.Op.const b) encBool
      Boolean.encOp :=
    ComputableInPolyTime.of_finite _
  have hprefPart : ComputableInPolyTime
      (fun x => (pref x).map fun b => ([(.const b, [])], [m x])) encIn (encList encBC) := by
    have hstep : ComputableInPolyTime
        (fun p : γ × Bool => ([(.const p.2, [])], [m p.1])) (encProd encIn encBool) encBC := by
      polytime
    exact ComputableInPolyTime.mapWith hstep ComputableInPolyTime.id'
      ((bits_encList_polyTime encBool).1.comp hpref)
  have hwirePart : ComputableInPolyTime
      (fun x => (List.range (m x)).map fun j => ([], [j])) encIn (encList encBC) := by
    have hstep : ComputableInPolyTime
        (fun j : ℕ => (([] : List (Boolean.Op × List ℕ)), [j])) encUnary encBC := by
      polytime
    exact (hstep.map.comp (ComputableInPolyTime.range.comp hm)).of_enc_eq fun x => by simp
  exact Circuit.computableInPolyTime_appendCodes hmB
    ((ComputableInPolyTime.listAppend encBC).comp (hprefPart.prod hwirePart))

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
  conv_rhs =>
    rw [Circuit.eval]
    dsimp only [Function.comp_apply]
    rw [outputs_queryCircuit]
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
  have hmB : ComputableInPolyTime m encIn encNat := by polytime
  have hinner := Circuit.computableInPolyTime_compCode hmB hc₀
    (computableInPolyTime_hardwireBoolPrefixCode hpref hm)
  exact Circuit.computableInPolyTime_compCode hmB (ComputableInPolyTime.const _) hinner

private theorem exists_gateEvaluator_of_TC0Wires {d₀ Cs ds : ℕ}
    {s : ℕ → ℕ} (hs_le : ∀ n, s n ≤ Cs * (n + 1) ^ ds)
    (hU : ∀ n, ∃ C : Circuit Unbounded.extSignature n 1,
      C.Computes (Unbounded.extInterpretation majority) (single (circuitEvalLanguage.slice n)) ∧
      C.depth ≤ d₀ ∧ C.size ≤ s n ∧ C.totalFanIn ≤ s n)
    {q m_out : ℕ} (Q : Circuit Boolean.signature q m_out) (k : Fin Q.size) :
    let prefCap := 124 * (Q.size + 1) * (q + Q.size + 2)
    let bCap := Cs * (q + prefCap + 1) ^ ds + 2
    ∃ Ek : Circuit Unbounded.extSignature q 1,
      (∀ idx, Ek.eval (Unbounded.extInterpretation majority) idx 0 =
        Q.program.eval Boolean.interpretation idx k) ∧
      Ek.depth ≤ d₀ + 1 ∧ Ek.size ≤ bCap ∧ Ek.totalFanIn ≤ bCap := by
  classical
  intro prefCap bCap
  let Qk : Circuit Boolean.signature q 1 := ⟨Q.program, fun _ => .gate k⟩
  obtain ⟨U, hUc, hUd, hUs, hUw⟩ := hU ((evalPrefix Qk).length + q)
  let a : Fin (evalPrefix Qk).length → Bool := fun i => (evalPrefix Qk)[i.val]
  let Ek : Circuit Unbounded.extSignature q 1 :=
    U.comp (Unbounded.substituteCircuit Unbounded.toExt (prependInputs (n := q) a))
  have hlog : Nat.log 2 (q + Q.size + 1) + 1 ≤ q + Q.size + 2 :=
    Nat.add_le_add_right ((Nat.log_le_self 2 _).trans (by omega)) 1
  have hpref : (evalPrefix Qk).length ≤ prefCap :=
    (length_evalPrefix_le Qk).trans (Nat.mul_le_mul_left _ hlog)
  have hbound : Cs * ((evalPrefix Qk).length + q + 1) ^ ds ≤ Cs * (q + prefCap + 1) ^ ds := by
    rw [Nat.add_comm (evalPrefix Qk).length q]
    gcongr
  have hUs' : U.size ≤ Cs * (q + prefCap + 1) ^ ds := (hUs.trans (hs_le _)).trans hbound
  have hUw' : U.totalFanIn ≤ Cs * (q + prefCap + 1) ^ ds := (hUw.trans (hs_le _)).trans hbound
  have hEk_fi : Ek.totalFanIn = U.totalFanIn := by
    dsimp only [Ek]
    rw [Circuit.totalFanIn, Circuit.cost_program_comp]
    change (Unbounded.substituteCircuit Unbounded.toExt _).totalFanIn + U.totalFanIn = _
    rw [Unbounded.totalFanIn_substituteCircuit, zero_add]
  have hEk_d : Ek.depth ≤ d₀ + 1 := by
    have h1 := Circuit.depth_comp_le U
      (Unbounded.substituteCircuit Unbounded.toExt (prependInputs (n := q) a))
    have h2 := Unbounded.depth_substituteCircuit_le (φ := Unbounded.toExt)
      (prependInputs (n := q) a)
    dsimp only [Ek]
    omega
  refine ⟨Ek, fun idx => ?_, hEk_d, ?_, ?_⟩
  · have hof : List.ofFn (Fin.append a idx) = evalPrefix Qk ++ List.ofFn idx := by
      rw [List.ofFn_fin_append, List.ofFn_getElem]
    have hU0 := congrFun (hUc (Fin.append a idx)) 0
    dsimp only [Ek]
    rw [Circuit.eval_comp, Unbounded.eval_substituteCircuit, substitute_prependInputs, hU0]
    simp only [single, Language.slice]
    rw [hof, Bool.eq_iff_iff, decide_eq_true_iff, mem_circuitEvalLanguage_evalPrefix]
    rfl
  · dsimp only [Ek, bCap]
    rw [Circuit.size_comp, Unbounded.size_substituteCircuit]
    omega
  · rw [hEk_fi]
    dsimp only [bCap]
    omega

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
  let bigB := fun n => Cs * (n + 124 * (n + 2) ^ 2 + 1) ^ ds + 2
  have hbigB_poly : PolynomiallyBounded bigB := by
    dsimp [bigB]
    fun_prop
  obtain ⟨Cb, db, hbigB_le⟩ := polynomiallyBounded_iff_le.1 hbigB_poly
  let K : ℕ := 32 * (Cb + 2) * (Cb + 1) * (Cb + 2)
  refine ⟨d₀, K, (db + 2) * 3, fun {q m_out} Q => ?_⟩
  have hpref_le : 124 * (Q.size + 1) * (q + Q.size + 2) ≤ 124 * (q + Q.size + 2) ^ 2 := by
    calc 124 * (Q.size + 1) * (q + Q.size + 2)
        ≤ 124 * (q + Q.size + 2) * (q + Q.size + 2) := Nat.mul_le_mul_right _ (by omega)
      _ = 124 * (q + Q.size + 2) ^ 2 := by ring
  have hb_le : Cs * (q + 124 * (Q.size + 1) * (q + Q.size + 2) + 1) ^ ds + 2 ≤
      Cb * (q + Q.size + 1) ^ db := by
    refine le_trans ?_ (hbigB_le (q + Q.size))
    dsimp only [bigB]
    have hq1 : q ≤ q + Q.size := Nat.le_add_right q Q.size
    have hq2 : q + Q.size + 2 = (q + Q.size) + 2 := by omega
    rw [← hq2]
    gcongr
  choose Ek hEk_eval hEk_depth hEk_size hEk_wires using
    fun k : Fin Q.size => exists_gateEvaluator_of_TC0Wires hs_le hU Q k
  let E : Circuit Unbounded.extSignature q Q.size := Circuit.pi Ek
  have hE_size : E.size ≤ Cb * (q + Q.size + 1) ^ (db + 1) := by
    have hsum : E.size ≤ Q.size * (Cb * (q + Q.size + 1) ^ db) := by
      rw [Circuit.size_pi]
      exact (Finset.sum_le_card_nsmul Finset.univ (fun k => (Ek k).size)
        (Cb * (q + Q.size + 1) ^ db) fun k _ => (hEk_size k).trans hb_le).trans (by simp)
    calc E.size ≤ Q.size * (Cb * (q + Q.size + 1) ^ db) := hsum
      _ ≤ (q + Q.size + 1) * (Cb * (q + Q.size + 1) ^ db) := Nat.mul_le_mul_right _ (by omega)
      _ = Cb * (q + Q.size + 1) ^ (db + 1) := by ring
  have hE_wires : E.totalFanIn ≤ Cb * (q + Q.size + 1) ^ (db + 1) := by
    have hsum : E.totalFanIn ≤ Q.size * (Cb * (q + Q.size + 1) ^ db) := by
      rw [Circuit.totalFanIn, Circuit.cost_program_pi]
      change ∑ k : Fin Q.size, (Ek k).totalFanIn ≤ _
      exact (Finset.sum_le_card_nsmul Finset.univ (fun k => (Ek k).totalFanIn)
        (Cb * (q + Q.size + 1) ^ db) fun k _ => (hEk_wires k).trans hb_le).trans (by simp)
    calc E.totalFanIn ≤ Q.size * (Cb * (q + Q.size + 1) ^ db) := hsum
      _ ≤ (q + Q.size + 1) * (Cb * (q + Q.size + 1) ^ db) := Nat.mul_le_mul_right _ (by omega)
      _ = Cb * (q + Q.size + 1) ^ (db + 1) := by ring
  refine ⟨E, funext fun idx => funext fun k => by rw [Circuit.eval_pi]; exact hEk_eval k idx,
    Circuit.depth_pi_le Ek hEk_depth, ?_⟩
  have hpow1 : 1 ≤ (q + Q.size + 1) ^ (db + 1) := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hqsz1 : q + Q.size + 1 ≤ (q + Q.size + 1) ^ (db + 1) :=
    Nat.le_self_pow (Nat.succ_ne_zero db) _
  have hP1 : E.size + Q.size + 1 ≤ (Cb + 2) * (q + Q.size + 1) ^ (db + 1) := by nlinarith
  have hP2 : E.totalFanIn + 1 ≤ (Cb + 1) * (q + Q.size + 1) ^ (db + 1) := by nlinarith
  have hP3 : q + E.size + 2 ≤ (Cb + 2) * (q + Q.size + 1) ^ (db + 1) := by nlinarith
  calc (Circuit.encCode Unbounded.encExtOp E.code).length
      ≤ 32 * (E.size + Q.size + 1) * (E.totalFanIn + 1) * (q + E.size + 2) :=
        length_encCode_ext_le_of_totalFanIn E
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
        have hgl : (Circuit.encGate Unbounded.encExtOp line.code).length =
            2 * (Unbounded.encExtOp line.code.1).length + 1 +
              (encList encNat line.code.2).length := by
          simp only [Circuit.encGate]
          enc_len
        rw [Line.code_fst] at hgl
        omega
      simp only [List.map_cons, List.sum_cons, List.map_nil, List.sum_nil, Nat.add_zero]
      omega
  have hp := hprog c.program
  change c.size + c.totalFanIn ≤
      (encList (Circuit.encGate Unbounded.encExtOp) c.code.1).length at hp
  have hcl : (Circuit.encCode Unbounded.encExtOp c.code).length =
      2 * (encList (Circuit.encGate Unbounded.encExtOp) c.code.1).length + 1 +
        (encList encNat c.code.2).length := by
    simp only [Circuit.encCode]
    enc_len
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
  have hpoly : K * (n + 1) ^ d ≤ K * 2 ^ d * n ^ d :=
    calc K * (n + 1) ^ d
        ≤ K * (2 * n) ^ d := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) d)
      _ = K * 2 ^ d * n ^ d := by rw [mul_pow, mul_assoc]
  have hlt_nat : K * (n + 1) ^ d < n ^ (d + 1) :=
    calc K * (n + 1) ^ d ≤ K * 2 ^ d * n ^ d := hpoly
      _ < n * n ^ d := Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos (by omega))
      _ = n ^ (d + 1) := by rw [pow_succ']
  have hrpow : ((n ^ (d + 1) : ℕ) : ℝ) ≤ (⌈(n : ℝ) ^ ε⌉₊ : ℝ) ^ r := by
    have h1 : (n : ℝ) ^ ((d + 1 : ℕ) : ℝ) ≤ (n : ℝ) ^ (ε * (r : ℝ)) := by
      refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) ?_
      cast_linarith
    have h2 : (n : ℝ) ^ (ε * (r : ℝ)) = ((n : ℝ) ^ ε) ^ (r : ℝ) := by
      rw [Real.rpow_mul (by positivity)]
    have h3 : ((n : ℝ) ^ ε) ^ (r : ℝ) ≤ ((⌈(n : ℝ) ^ ε⌉₊ : ℝ) ^ r) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow (by positivity) (Nat.le_ceil _) (by positivity)
    rw [Real.rpow_natCast] at h1
    exact_mod_cast h1.trans (h2 ▸ h3)
  have hpow_nat : K * (n + 1) ^ d < (⌈(n : ℝ) ^ ε⌉₊ + 1) ^ r := by
    have hle : n ^ (d + 1) ≤ ⌈(n : ℝ) ^ ε⌉₊ ^ r := by exact_mod_cast hrpow
    exact (hlt_nat.trans_le hle).trans_le (Nat.pow_le_pow_left (Nat.le_succ _) r)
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
  let V' : α × List Bool → Bool := fun z =>
    V (z.1, z.2.take (q.eval (enc z.1).length + p.eval (enc z.1).length))
  have hV' : ComputableInPolyTime V' (encProd enc encBits) encBool := by
    have htakeLen : ComputableInPolyTime
        (fun z : α × List Bool => q.eval (enc z.1).length + p.eval (enc z.1).length)
        (encProd enc encBits) encUnary := by
      polytime
    exact hV.comp ((ComputableInPolyTime.fst enc encBits).prod
      (ComputableInPolyTime.bitsTakeWithInput (ComputableInPolyTime.snd enc encBits) htakeLen))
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
      have hcl : (Circuit.encCode Boolean.encOp (circuits N).code).length =
          2 * (encList (Circuit.encGate Boolean.encOp) (circuits N).code.1).length + 1 +
            (encList encNat (circuits N).code.2).length := by
        simp only [Circuit.encCode]
        enc_len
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
  refine ⟨max 1 ((max M₁ 1) ^ r_dom), le_max_left _ _, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := (le_max_left _ _).trans hn
  have hnM : (max M₁ 1) ^ r_dom ≤ n := (le_max_right _ _).trans hn
  have hceil_ge_M₁ : M₁ ≤ ⌈(n : ℝ) ^ ε⌉₊ := by
    have hbase : (max (M₁ : ℝ) 1) ^ (r_dom : ℝ) ≤ (n : ℝ) := by
      have h0 : ((max M₁ 1 : ℕ) : ℝ) ^ (r_dom : ℝ) ≤ (n : ℝ) := by
        rw [Real.rpow_natCast]
        exact_mod_cast hnM
      simpa only [Nat.cast_max, Nat.cast_one] using h0
    have hpow : max (M₁ : ℝ) 1 ≤ (n : ℝ) ^ ε := by
      have h1 : max (M₁ : ℝ) 1 = (max (M₁ : ℝ) 1 ^ (r_dom : ℝ)) ^ (1 / (r_dom : ℝ)) := by
        rw [← Real.rpow_mul (by positivity), mul_one_div_cancel (by positivity), Real.rpow_one]
      have h2 := Real.rpow_le_rpow (by positivity) hbase (by positivity : (0 : ℝ) ≤ 1 / r_dom)
      have h3 : (n : ℝ) ^ (1 / (r_dom : ℝ)) ≤ (n : ℝ) ^ ε :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1)
          ((div_le_iff₀ (by positivity : (0 : ℝ) < r_dom)).2 (by linarith))
      exact h1.trans_le (h2.trans h3)
    have h_ceil : (M₁ : ℝ) ≤ (⌈(n : ℝ) ^ ε⌉₊ : ℝ) :=
      (le_max_left (M₁ : ℝ) 1).trans (hpow.trans (Nat.le_ceil _))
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
    have hlt : ⌈(n : ℝ) ^ ε⌉₊ ^ r_dom < (⌈(n : ℝ) ^ ε⌉₊ + 1) ^ r_dom :=
      Nat.pow_lt_pow_left (Nat.lt_succ_self _) (by omega)
    omega
  calc K_ov * (n + 1) ^ d_ov
      ≤ K_ov * ((⌈(n : ℝ) ^ ε⌉₊ + 1) ^ r_dom) ^ d_ov :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hpow_n d_ov)
    _ = K_ov * (⌈(n : ℝ) ^ ε⌉₊ + 1) ^ (r_dom * d_ov) := by rw [← pow_mul]
    _ ≤ 2 ^ ⌈(n : ℝ) ^ ε⌉₊ := (hM₁ _ hceil_ge_M₁).le

private theorem eval_queryCircuit_of_uniform {α : Type} (enc : α ↪ List Bool) (q p : Polynomial ℕ)
    {V : α × List Bool → Bool}
    (circuits : ∀ N : ℕ, Circuit Boolean.signature N 1)
    (hcircuits_ev : ∀ z : α × List Bool,
      (circuits (encProd enc encBits z).length).eval Boolean.interpretation
        (fun i => (encProd enc encBits z)[i]) 0 =
        V (z.1, z.2.take (q.eval (enc z.1).length + p.eval (enc z.1).length)))
    (a : α) (w : List Bool) (y : BitString (q.eval (enc a).length))
    (hy_unf : undelimit w = List.ofFn y)
    (r' : BitString ((p + Polynomial.X + 1).eval (enc a).length)) :
    (queryCircuit (circuits ((delimit (enc a) ++ undelimit w).length +
        (p + Polynomial.X + 1).eval (enc a).length))).eval Boolean.interpretation r' 0 =
      V (a, List.ofFn y ++ List.ofFn fun i : Fin (p.eval (enc a).length) =>
        r' ⟨i.val, by
          have : p.eval (enc a).length + ((enc a).length + 1) =
              (p + Polynomial.X + 1).eval (enc a).length := by
            simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
            omega
          omega⟩) := by
  let n : ℕ := (enc a).length
  let m : ℕ := (p + Polynomial.X + 1).eval n
  let pref : List Bool := delimit (enc a) ++ undelimit w
  have hm_ge : p.eval n + (n + 1) = m := by
    simp only [m, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
    omega
  let r₀ : BitString (p.eval n) := fun i => r' ⟨i.val, by dsimp only [n, m] at hm_ge ⊢; omega⟩
  let tail : List Bool := List.ofFn y ++ List.ofFn r'
  have htake : tail.take (q.eval n + p.eval n) = List.ofFn y ++ List.ofFn r₀ := by
    refine List.ext_getElem ?_ fun k hk₁ hk₂ => ?_
    · simp only [tail, List.length_take, List.length_append, List.length_ofFn]
      dsimp only [n, m] at hm_ge ⊢
      omega
    · simp only [tail, List.getElem_take, List.getElem_append, List.length_ofFn]
      split_ifs with hlt
      · rfl
      · simp only [List.getElem_ofFn, r₀]
  have happ : encProd enc encBits (a, tail) = pref ++ List.ofFn r' := by
    rw [encProd_apply, encBits_apply]
    simp only [pref, hy_unf, tail, List.append_assoc]
  have hlen_eq : (encProd enc encBits (a, tail)).length = pref.length + m := by
    rw [happ, List.length_append, List.length_ofFn]
  have hx_eq (i : ℕ) (h₁ : i < (encProd enc encBits (a, tail)).length)
      (h₂ : i < pref.length + m) :
      (encProd enc encBits (a, tail))[i] =
        Fin.append (fun j : Fin pref.length => pref[j.val]) r' ⟨i, h₂⟩ := by
    simp_rw [happ]
    rw [List.getElem_append]
    split_ifs with hlt
    · have hcast : (⟨i, h₂⟩ : Fin (pref.length + m)) = Fin.castAdd m ⟨i, hlt⟩ := rfl
      rw [hcast, Fin.append_left]
    · have him : i - pref.length < m := by omega
      have hcast : (⟨i, h₂⟩ : Fin (pref.length + m)) =
          Fin.natAdd pref.length ⟨i - pref.length, him⟩ := by
        ext
        simp
        omega
      rw [hcast, Fin.append_right, List.getElem_ofFn]
  have hcirc_congr : ∀ {N₁ N₂ : ℕ} (hN : N₁ = N₂)
      (x₁ : BitString N₁) (x₂ : BitString N₂),
      (∀ (i : ℕ) (h₁ : i < N₁) (h₂ : i < N₂), x₁ ⟨i, h₁⟩ = x₂ ⟨i, h₂⟩) →
      (circuits N₁).eval Boolean.interpretation x₁ 0 =
        (circuits N₂).eval Boolean.interpretation x₂ 0 := by
    intro N₁ N₂ hN x₁ x₂ hx
    subst hN
    congr 1
    funext i
    exact hx i.val i.isLt i.isLt
  have h3 := hcirc_congr hlen_eq.symm
    (Fin.append (fun j : Fin pref.length => pref[j.val]) r')
    (fun i => (encProd enc encBits (a, tail))[i])
    (fun i h₁ h₂ => (hx_eq i h₂ h₁).symm)
  rw [eval_queryCircuit (circuits (pref.length + m)) r', h3, hcircuits_ev (a, tail), htake]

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
  have hm_ge : p.eval n + (n + 1) = m := by
    simp only [m, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
    omega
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
        · congr 1
          ext
          dsimp
          omega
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
      (queryCircuit (circuits ((delimit (enc a) ++ undelimit w).length + m))).eval
        Boolean.interpretation r' 0 = true)
    (t := (Finset.univ.filter fun r : BitString (p.eval n) =>
      V (a, List.ofFn y ++ List.ofFn r) = true) ×ˢ
      (Finset.univ : Finset (BitString (n + 1))))
    fun r' => by
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, and_true]
      rw [eval_queryCircuit_of_uniform enc q p circuits hcircuits_ev a w y hy_unf r']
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
  have hm_poly : PolynomiallyBounded m_len := by
    dsimp [m_len]
    fun_prop
  have hLp_poly : PolynomiallyBounded L_pref := by
    dsimp [L_pref]
    fun_prop
  have hsQ_poly : PolynomiallyBounded s_Q := by
    have hcsz : PolynomiallyBounded (fun n => (circuits (L_pref n + m_len n)).size) :=
      hcirc_sz_poly.comp (hLp_poly.add hm_poly)
    dsimp [s_Q]
    fun_prop
  have hLE_poly : PolynomiallyBounded L_E := by
    dsimp [L_E]
    fun_prop
  have hc1_poly : PolynomiallyBounded c1_cap := by
    dsimp [c1_cap]
    fun_prop
  have hc2_poly : PolynomiallyBounded c2_cap := by
    dsimp [c2_cap]
    fun_prop
  obtain ⟨C_tot, d_tot, hCtot_le⟩ := polynomiallyBounded_iff_le.1 (hc1_poly.add hc2_poly)
  let k_tot : ℕ := C_tot.size + d_tot
  have hpow_bd (n : ℕ) {b M : ℕ} (hb : b ≤ C_tot * (n + 1) ^ d_tot)
      (h2 : 2 ≤ M) (hn : n + 1 ≤ M) : b ≤ M ^ k_tot := by
    have hC : C_tot ≤ M ^ C_tot.size :=
      (Nat.lt_size_self C_tot).le.trans (Nat.pow_le_pow_left h2 _)
    calc b ≤ C_tot * (n + 1) ^ d_tot := hb
      _ ≤ M ^ C_tot.size * M ^ d_tot := Nat.mul_le_mul hC (Nat.pow_le_pow_left hn _)
      _ = M ^ k_tot := (pow_add _ _ _).symm
  refine ⟨k_tot, fun n => ?_, fun n => ?_, hLE_poly⟩
  · have hmn := hm_ge n
    exact hpow_bd n ((Nat.le_add_right _ _).trans (hCtot_le n)) (by omega) (by omega)
  · have hmn := hm_ge n
    exact hpow_bd n ((Nat.le_add_left _ _).trans (hCtot_le n)) (by omega) (by omega)

private theorem finite_short_witness_pairs {α : Type} (enc : α ↪ List Bool)
    {ℓ_raw : α → ℕ} {M₀ Cℓv dℓv : ℕ}
    (hℓ_le : ∀ a, ℓ_raw a ≤ Cℓv * ((enc a).length + 1) ^ dℓv) :
    {p : α × List Bool | (enc p.1).length < M₀ ∧ p.2.length = ℓ_raw p.1}.Finite := by
  let words : Finset (List Bool) :=
    ((List.range (2 * M₀ + 1 + Cℓv * (M₀ + 1) ^ dℓv + 1)).flatMap BitString.enumList).toFinset
  refine (words.finite_toSet.preimage (encProd enc encBits).injective.injOn).subset ?_
  rintro ⟨a, w⟩ ⟨ha, hw⟩
  dsimp only [Set.mem_ofPred_eq] at ha hw
  simp only [Set.mem_preimage, Finset.mem_coe, List.mem_toFinset, List.mem_flatMap,
    List.mem_range, BitString.mem_enumList, words]
  refine ⟨(encProd enc encBits (a, w)).length, ?_, rfl⟩
  have hlen : (encProd enc encBits (a, w)).length = 2 * (enc a).length + 1 + w.length := by
    enc_len
  have h1 := hℓ_le a
  have h2 : Cℓv * ((enc a).length + 1) ^ dℓv ≤ Cℓv * (M₀ + 1) ^ dℓv :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  omega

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
  have hVmid_O := (hokO.ite ((hdec₁O.comp hc1O).ite (ComputableInO.const false) (hdec₂O.comp hc2O))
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
  have hPov_poly : PolynomiallyBounded P_ov := by
    dsimp [P_ov, P_pair]
    fun_prop
  obtain ⟨K_ov, d_ov, hKov_le⟩ := polynomiallyBounded_iff_le.1 hPov_poly
  obtain ⟨M_poly, -, hPov_dom⟩ := eventually_mul_pow_le_two_pow_ceil_rpow K_ov d_ov hε
  let M₀ : ℕ := max N₀ M_poly
  have hfin_aw := finite_short_witness_pairs enc (M₀ := M₀) (Cℓv := Cℓv) (dℓv := dℓv)
    fun a => (hℓ_eq a).trans_le (hℓv_le (enc a).length)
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
      have hlen_w : ℓ_raw a ≤ Cℓv * ((enc a).length + 1) ^ dℓv :=
        (hℓ_eq a).trans_le (hℓv_le (enc a).length)
      dsimp only [P_pair]
      enc_len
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
      dsimp only [midRuntime, ovRaw]
      split_ifs <;> omega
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

/-! #### Modular witness-compiler definitions and properties -/

private structure SubexpCompilerCtx {α : Type} (enc : α ↪ List Bool) (q p : Polynomial ℕ) where
  circuits : ∀ N : ℕ, Circuit Boolean.signature N 1
  d₀ : ℕ
  L_E : ℕ → ℕ

namespace SubexpCompilerCtx

noncomputable section

private abbrev mLen (p : Polynomial ℕ) (n : ℕ) : ℕ := (p + Polynomial.X + 1).eval n

private theorem one_le_mLen (p : Polynomial ℕ) (n : ℕ) : 1 ≤ mLen p n := by
  simp only [mLen, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
  omega

private def pref {α : Type} (enc : α ↪ List Bool) (z : α × List Bool) : List Bool :=
  delimit (enc z.1) ++ undelimit z.2

private def eCode (w : List Bool) : List (Unbounded.ExtOp × List ℕ) × List ℕ :=
  Unbounded.decExtCode.decode (undelimit (dropDelimited w))

private def qReal {α : Type} {enc : α ↪ List Bool} {q p : Polynomial ℕ}
    (ctx : SubexpCompilerCtx enc q p) (z : α × List Bool) :
    Circuit Boolean.signature (mLen p (enc z.1).length) 1 :=
  queryCircuit (ctx.circuits ((pref enc z).length + mLen p (enc z.1).length))

private def qCode {α : Type} {enc : α ↪ List Bool} {q p : Polynomial ℕ}
    (ctx : SubexpCompilerCtx enc q p) (z : α × List Bool) : List (Boolean.Op × List ℕ) × List ℕ :=
  queryCircuitCode (pref enc z) (mLen p (enc z.1).length)
    (ctx.circuits ((pref enc z).length + mLen p (enc z.1).length)).code

private theorem qReal_code {α : Type} {enc : α ↪ List Bool} {q p : Polynomial ℕ}
    (ctx : SubexpCompilerCtx enc q p) (z : α × List Bool) :
    (ctx.qReal z).code = ctx.qCode z :=
  queryCircuit_code _

private theorem qReal_size {α : Type} {enc : α ↪ List Bool} {q p : Polynomial ℕ}
    (ctx : SubexpCompilerCtx enc q p) (z : α × List Bool) :
    (ctx.qReal z).size = (ctx.qCode z).1.length := by
  rw [← ctx.qReal_code z, Circuit.length_code_fst]

private theorem one_le_qReal_size {α : Type} {enc : α ↪ List Bool} {q p : Polynomial ℕ}
    (ctx : SubexpCompilerCtx enc q p) (z : α × List Bool) : 1 ≤ (ctx.qReal z).size := by
  dsimp only [qReal]
  rw [size_queryCircuit]
  omega

private def ok {α : Type} {enc : α ↪ List Bool} {q p : Polynomial ℕ}
    (ctx : SubexpCompilerCtx enc q p) (z : α × List Bool) : Bool :=
  let n := (enc z.1).length
  let m := mLen p n
  let ec := eCode z.2
  let qc := ctx.qCode z
  decide ((undelimit z.2).length = q.eval n) &&
  Cslib.Circuits.codeCheck Unbounded.extSignature m ec.1 &&
  decide (ec.2.length = qc.1.length) &&
  ec.2.all (fun i => decide (i < m + ec.1.length)) &&
  decide (Circuit.codeDepth m ec ≤ ctx.d₀ + 1) &&
  decide ((Circuit.encCode Unbounded.encExtOp ec).length ≤ ctx.L_E n)

private theorem ok_spec {α : Type} {enc : α ↪ List Bool} {q p : Polynomial ℕ}
    (ctx : SubexpCompilerCtx enc q p) {z : α × List Bool} (hok : ctx.ok z = true) :
    (undelimit z.2).length = q.eval (enc z.1).length ∧
    Cslib.Circuits.codeCheck Unbounded.extSignature (mLen p (enc z.1).length)
      (eCode z.2).1 = true ∧
    (eCode z.2).2.length = (ctx.qReal z).size ∧
    (∀ i ∈ (eCode z.2).2, i < mLen p (enc z.1).length + (eCode z.2).1.length) ∧
    Circuit.codeDepth (mLen p (enc z.1).length) (eCode z.2) ≤ ctx.d₀ + 1 ∧
    (Circuit.encCode Unbounded.encExtOp (eCode z.2)).length ≤ ctx.L_E (enc z.1).length := by
  dsimp only [ok] at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hok
  rcases hok with ⟨⟨⟨⟨⟨hqL, hc⟩, hlen⟩, hall⟩, hdep⟩, hlenE⟩
  exact ⟨hqL, hc, hlen.trans (ctx.qReal_size z).symm, hall, hdep, hlenE⟩

private theorem isSome_ofCode_of_ok {α : Type} {enc : α ↪ List Bool} {q p : Polynomial ℕ}
    (ctx : SubexpCompilerCtx enc q p) {z : α × List Bool} (hok : ctx.ok z = true) :
    (Circuit.ofCode (σ := Unbounded.extSignature)
      (mLen p (enc z.1).length) (ctx.qReal z).size (eCode z.2)).isSome = true := by
  rw [Circuit.isSome_ofCode_iff]
  have ⟨_, hc, hlen, hall, _, _⟩ := ctx.ok_spec hok
  exact ⟨(Cslib.Circuits.codeCheck_eq_true_iff).1 hc, hlen, hall⟩

private def evalCircOf {α : Type} {enc : α ↪ List Bool} {q p : Polynomial ℕ}
    (ctx : SubexpCompilerCtx enc q p) {z : α × List Bool} (hok : ctx.ok z = true) :
    Circuit Unbounded.extSignature (mLen p (enc z.1).length) (ctx.qReal z).size :=
  (Circuit.ofCode (mLen p (enc z.1).length) (ctx.qReal z).size (eCode z.2)).get
    (ctx.isSome_ofCode_of_ok hok)

private theorem evalCircOf_code {α : Type} {enc : α ↪ List Bool} {q p : Polynomial ℕ}
    (ctx : SubexpCompilerCtx enc q p) {z : α × List Bool} (hok : ctx.ok z = true) :
    (ctx.evalCircOf hok).code = eCode z.2 :=
  Circuit.code_of_ofCode_eq_some (Option.some_get (ctx.isSome_ofCode_of_ok hok)).symm

private theorem evalCircOf_bounds {α : Type} {enc : α ↪ List Bool} {q p : Polynomial ℕ}
    (ctx : SubexpCompilerCtx enc q p) {z : α × List Bool} (hok : ctx.ok z = true) :
    (ctx.evalCircOf hok).depth ≤ ctx.d₀ + 1 ∧
      (ctx.evalCircOf hok).size + (ctx.evalCircOf hok).totalFanIn ≤ ctx.L_E (enc z.1).length := by
  have ⟨_, _, _, _, hdep, hlenE⟩ := ctx.ok_spec hok
  refine ⟨by rw [← Circuit.codeDepth_eq_depth, ctx.evalCircOf_code hok]; exact hdep, ?_⟩
  have h1 := size_add_totalFanIn_le_length_encCode (ctx.evalCircOf hok)
  rw [ctx.evalCircOf_code hok] at h1
  exact h1.trans hlenE

private def gLast {α : Type} {enc : α ↪ List Bool} {q p : Polynomial ℕ}
    (ctx : SubexpCompilerCtx enc q p) (z : α × List Bool) : Fin (ctx.qReal z).size :=
  ⟨(ctx.qReal z).size - 1, by have := ctx.one_le_qReal_size z; omega⟩

private def c1Body {α : Type} {enc : α ↪ List Bool} {q p : Polynomial ℕ}
    (ctx : SubexpCompilerCtx enc q p) (z : α × List Bool) :
    Circuit Unbounded.extSignature (mLen p (enc z.1).length) 1 :=
  if hok : ctx.ok z = true then verifyDeMorganExtGen (ctx.qReal z) (ctx.evalCircOf hok)
  else Circuit.wiring Unbounded.extSignature fun _ => ⟨0, one_le_mLen p (enc z.1).length⟩

private def c1Circ {α : Type} {enc : α ↪ List Bool} {q p : Polynomial ℕ}
    (ctx : SubexpCompilerCtx enc q p) (z : α × List Bool) :
    Circuit Unbounded.extSignature (16 * mLen p (enc z.1).length) 1 :=
  orAmp 16 (ctx.c1Body z)

private def c2Circ {α : Type} {enc : α ↪ List Bool} {q p : Polynomial ℕ}
    (ctx : SubexpCompilerCtx enc q p) (z : α × List Bool) :
    Circuit Unbounded.extSignature (mLen p (enc z.1).length) 1 :=
  if hok : ctx.ok z = true then
    (Circuit.wiring Unbounded.extSignature fun _ => ctx.gLast z).comp (ctx.evalCircOf hok)
  else Circuit.wiring Unbounded.extSignature fun _ => ⟨0, one_le_mLen p (enc z.1).length⟩

private theorem ok_mk {α : Type} {enc : α ↪ List Bool} {q p : Polynomial ℕ}
    (ctx : SubexpCompilerCtx enc q p) {z : α × List Bool}
    (E : Circuit Unbounded.extSignature (mLen p (enc z.1).length) (ctx.qReal z).size)
    (hqL : (undelimit z.2).length = q.eval (enc z.1).length)
    (hec : eCode z.2 = E.code) (hdep : E.depth ≤ ctx.d₀ + 1)
    (hlenE : (Circuit.encCode Unbounded.encExtOp E.code).length ≤ ctx.L_E (enc z.1).length) :
    ctx.ok z = true := by
  have hsome : (Circuit.ofCode (σ := Unbounded.extSignature) (mLen p (enc z.1).length)
      (ctx.qReal z).size (eCode z.2)).isSome = true := by
    rw [hec, Circuit.ofCode_code]
    rfl
  obtain ⟨hc1, hc2, hc3⟩ := (Circuit.isSome_ofCode_iff).1 hsome
  have hdep_raw : Circuit.codeDepth (mLen p (enc z.1).length) (eCode z.2) ≤ ctx.d₀ + 1 := by
    rw [hec, Circuit.codeDepth_eq_depth]
    exact hdep
  dsimp only [ok]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨⟨⟨⟨hqL, (Cslib.Circuits.codeCheck_eq_true_iff).2 hc1⟩,
    hc2.trans (ctx.qReal_size z)⟩, hc3⟩, hdep_raw⟩, ?_⟩
  rw [hec]
  exact hlenE

private theorem computableInPolyTime_qCode {α : Type} {enc : α ↪ List Bool} {q p : Polynomial ℕ}
    (ctx : SubexpCompilerCtx enc q p)
    (hcircuits_poly :
      ComputableInPolyTime (fun N => (ctx.circuits N).code) encUnary Boolean.encCode) :
    ComputableInPolyTime ctx.qCode (encProd enc encBits) Boolean.encCode := by
  have hpref : ComputableInPolyTime (pref enc) (encProd enc encBits) encBits := by
    unfold pref
    polytime
  have hm : ComputableInPolyTime (fun z : α × List Bool => mLen p (enc z.1).length)
      (encProd enc encBits) encUnary := by
    polytime
  have hN : ComputableInPolyTime
      (fun z : α × List Bool => (pref enc z).length + mLen p (enc z.1).length)
      (encProd enc encBits) encUnary := by
    polytime
  exact computableInPolyTime_queryCircuitCode hpref hm (hcircuits_poly.comp hN)

private theorem computableInPolyTime_eCode {α : Type} (enc : α ↪ List Bool) :
    ComputableInPolyTime (fun z : α × List Bool => eCode z.2)
      (encProd enc encBits) (Circuit.encCode Unbounded.encExtOp) :=
  (Unbounded.decExtCode.computableInPolyTime.comp (by polytime :
    ComputableInPolyTime (fun w : List Bool => undelimit (dropDelimited w)) encBits encBits)).comp
    (by polytime)

private theorem computableInPolyTime_ok {α : Type} {enc : α ↪ List Bool} {q p : Polynomial ℕ}
    (ctx : SubexpCompilerCtx enc q p)
    (hcircuits_poly :
      ComputableInPolyTime (fun N => (ctx.circuits N).code) encUnary Boolean.encCode)
    (hLE_u : ComputableInPolyTime ctx.L_E encUnary encUnary) :
    ComputableInPolyTime ctx.ok (encProd enc encBits) encBool := by
  let encExtC := Circuit.encCode Unbounded.encExtOp
  have hm : ComputableInPolyTime (fun z : α × List Bool => mLen p (enc z.1).length)
      (encProd enc encBits) encUnary := by
    polytime
  have hqCode := ctx.computableInPolyTime_qCode hcircuits_poly
  have heCode := computableInPolyTime_eCode enc
  have hLE : ComputableInPolyTime (fun z : α × List Bool => ctx.L_E (enc z.1).length)
      (encProd enc encBits) encUnary := by
    polytime
  have g1 : ComputableInPolyTime
      (fun z : α × List Bool => decide ((undelimit z.2).length = q.eval (enc z.1).length))
      (encProd enc encBits) encBool := by
    polytime
  have g2 := Cslib.Circuits.computableInPolyTime_codeCheck
    Unbounded.computableInPolyTime_extArity hm ((ComputableInPolyTime.fst _ _).comp heCode)
  have g3 : ComputableInPolyTime
      (fun z : α × List Bool => decide ((eCode z.2).2.length = (ctx.qCode z).1.length))
      (encProd enc encBits) encBool := by
    polytime
  have hbound : ComputableInPolyTime
      (fun z : α × List Bool => mLen p (enc z.1).length + (eCode z.2).1.length)
      (encProd enc encBits) encNat := by
    polytime
  have g4 := ComputableInPolyTime.allWith
    (by polytime : ComputableInPolyTime (fun x : ℕ × ℕ => decide (x.2 < x.1))
      (encProd encNat encNat) encBool)
    hbound ((ComputableInPolyTime.snd _ _).comp heCode)
  have hdep := (Circuit.computableInPolyTime_codeDepth Unbounded.encExtOp).comp (hm.prod heCode)
  have g5 : ComputableInPolyTime
      (fun z : α × List Bool =>
        decide (Circuit.codeDepth (mLen p (enc z.1).length) (eCode z.2) ≤ ctx.d₀ + 1))
      (encProd enc encBits) encBool := by
    polytime
  have g6 : ComputableInPolyTime
      (fun z : α × List Bool => decide ((encExtC (eCode z.2)).length ≤ ctx.L_E (enc z.1).length))
      (encProd enc encBits) encBool := by
    polytime
  exact ((((g1.bool_and' g2).bool_and' g3).bool_and' g4).bool_and' g5).bool_and' g6

private theorem computableInPolyTime_c1_c2 {α : Type} {enc : α ↪ List Bool} {q p : Polynomial ℕ}
    (ctx : SubexpCompilerCtx enc q p)
    (hcircuits_poly :
      ComputableInPolyTime (fun N => (ctx.circuits N).code) encUnary Boolean.encCode)
    (hLE_u : ComputableInPolyTime ctx.L_E encUnary encUnary) :
    ComputableInPolyTime
      (fun z => (⟨16 * mLen p (enc z.1).length, ctx.c1Circ z⟩ :
        Σ n, Circuit Unbounded.extSignature n 1))
      (encProd enc encBits) (Unbounded.encExtCircuit 1) ∧
    ComputableInPolyTime
      (fun z => (⟨mLen p (enc z.1).length, ctx.c2Circ z⟩ :
        Σ n, Circuit Unbounded.extSignature n 1))
      (encProd enc encBits) (Unbounded.encExtCircuit 1) := by
  let encExtC := Circuit.encCode Unbounded.encExtOp
  have hm : ComputableInPolyTime (fun z : α × List Bool => mLen p (enc z.1).length)
      (encProd enc encBits) encUnary := by
    polytime
  have hqCode := ctx.computableInPolyTime_qCode hcircuits_poly
  have heCode := computableInPolyTime_eCode enc
  have hok_poly := ctx.computableInPolyTime_ok hcircuits_poly hLE_u
  constructor
  · have hdm : ComputableInPolyTime
        (fun z => verifyDeMorganExtGenCode (mLen p (enc z.1).length) (ctx.qCode z).1 (eCode z.2))
        (encProd enc encBits) encExtC :=
      computableInPolyTime_verifyDeMorganExtGenCode.comp
        (hm.prod (((ComputableInPolyTime.fst _ _).comp hqCode).prod heCode))
    have hc1Body : ComputableInPolyTime (fun z => (ctx.c1Body z).code)
        (encProd enc encBits) encExtC := by
      refine (hok_poly.ite hdm
        (ComputableInPolyTime.const (([], [0]) :
          List (Unbounded.ExtOp × List ℕ) × List ℕ))).of_enc_eq fun z => congrArg encExtC ?_
      by_cases hok : ctx.ok z = true
      · dsimp only [c1Body]
        rw [dite_eq_left hok, ite_eq_left hok, code_verifyDeMorganExtGen, ctx.qReal_code,
          ctx.evalCircOf_code hok]
      · dsimp only [c1Body]
        rw [dite_eq_right hok, ite_eq_right hok, Circuit.code_wiring]
        simp
    exact computableInPolyTime_orAmp 16 hm hc1Body
  · have hreal : ComputableInPolyTime
        (fun z : α × List Bool =>
          Circuit.compCode (mLen p (enc z.1).length) ([], [(ctx.qCode z).1.length - 1])
            (eCode z.2))
        (encProd enc encBits) encExtC :=
      Circuit.computableInPolyTime_compCode (by polytime) (by polytime) heCode
    refine (hm.prod (hok_poly.ite hreal
      (ComputableInPolyTime.const (([], [0]) :
        List (Unbounded.ExtOp × List ℕ) × List ℕ)))).of_enc_eq fun z => ?_
    rw [Unbounded.encExtCircuit, Circuit.encCircuit_apply]
    refine congrArg (encProd encUnary encExtC) (Prod.ext rfl ?_)
    by_cases hok : ctx.ok z = true
    · dsimp only [c2Circ]
      rw [dite_eq_left hok, ite_eq_left hok, Circuit.code_comp, Circuit.code_wiring,
        ctx.evalCircOf_code hok]
      simp [Circuit.compCode, gLast, ctx.qReal_size]
    · dsimp only [c2Circ]
      rw [dite_eq_right hok, ite_eq_right hok, Circuit.code_wiring]
      simp

private theorem c1_c2_bounds {α : Type} {enc : α ↪ List Bool} {q p : Polynomial ℕ}
    (ctx : SubexpCompilerCtx enc q p) {k_tot : ℕ}
    (hk_tot_c1 : ∀ n : ℕ,
      let m := mLen p n
      let s_Q := 2 * n + 1 + q.eval n + (ctx.circuits (2 * n + 1 + q.eval n + m)).size + 1
      35 * (16 * (ctx.L_E n + 8 * s_Q + 1) + 3) * (16 * (ctx.L_E n + 17 * s_Q) + 17) *
        (16 * m + (16 * (ctx.L_E n + 8 * s_Q + 1) + 1) + 2) ≤ (16 * m + 1) ^ k_tot)
    (hk_tot_c2 : ∀ n : ℕ,
      let m := mLen p n
      35 * (ctx.L_E n + 2) * (ctx.L_E n + 1) * (m + ctx.L_E n + 2) ≤ (m + 1) ^ k_tot)
    (z : α × List Bool) :
    ((ctx.c1Circ z).depth ≤ ctx.d₀ + 6 ∧
      (Unbounded.encExtCircuit 1 ⟨16 * mLen p (enc z.1).length, ctx.c1Circ z⟩).length ≤
        (16 * mLen p (enc z.1).length + 1) ^ k_tot) ∧
    ((ctx.c2Circ z).depth ≤ ctx.d₀ + 1 ∧
      (Unbounded.encExtCircuit 1 ⟨mLen p (enc z.1).length, ctx.c2Circ z⟩).length ≤
        (mLen p (enc z.1).length + 1) ^ k_tot) := by
  let n := (enc z.1).length
  let s_Q := 2 * n + 1 + q.eval n + (ctx.circuits (2 * n + 1 + q.eval n + mLen p n)).size + 1
  constructor
  · have hbody : (ctx.c1Body z).depth ≤ ctx.d₀ + 5 ∧
        (ctx.c1Body z).size ≤ ctx.L_E n + 8 * s_Q + 1 ∧
        (ctx.c1Body z).totalFanIn ≤ ctx.L_E n + 17 * s_Q := by
      by_cases hok : ctx.ok z = true
      · have ⟨hqL_eq, _, _, _, _, _⟩ := ctx.ok_spec hok
        have ⟨hE_dep, hE_sz⟩ := ctx.evalCircOf_bounds hok
        have hpref_len : (pref enc z).length = 2 * n + 1 + q.eval n := by
          simp [pref, length_delimit, hqL_eq, n]
        have hQ_sz_eq : (ctx.qReal z).size = s_Q := by
          dsimp only [qReal, s_Q]
          rw [size_queryCircuit, hpref_len]
        have hc1_dep := (depth_verifyDeMorganExtGen_le (ctx.qReal z) (ctx.evalCircOf hok)).trans
          (by omega : (ctx.evalCircOf hok).depth + 4 ≤ ctx.d₀ + 5)
        have hc1_sz := (size_verifyDeMorganExtGen_le (ctx.qReal z) (ctx.evalCircOf hok)).trans_eq
          (congrArg (fun k => (ctx.evalCircOf hok).size + 8 * k + 1) hQ_sz_eq)
        have hc1_fi :=
          (totalFanIn_verifyDeMorganExtGen_le (ctx.qReal z) (ctx.evalCircOf hok)).trans_eq
            (congrArg (fun k => (ctx.evalCircOf hok).totalFanIn + 17 * k) hQ_sz_eq)
        dsimp only [c1Body]
        rw [dite_eq_left hok]
        exact ⟨hc1_dep, by dsimp only [n] at hE_sz ⊢; omega, by dsimp only [n] at hE_sz ⊢; omega⟩
      · dsimp only [c1Body]
        rw [dite_eq_right hok, Circuit.depth_wiring, Circuit.size_wiring, Circuit.totalFanIn,
          Circuit.cost_program_wiring]
        omega
    refine ⟨(depth_orAmp_le 16 (ctx.c1Body z)).trans (Nat.add_le_add_right hbody.1 1), ?_⟩
    refine (length_encExtCircuit_le _).trans (le_trans ?_ (hk_tot_c1 n))
    dsimp only [c1Circ]
    rw [size_orAmp, totalFanIn_orAmp]
    rcases hbody with ⟨_, hsz1, hfi1⟩
    dsimp only [s_Q, n] at hsz1 hfi1 ⊢
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 35 (by omega)) (by omega)) (by omega)
  · have hbd : (ctx.c2Circ z).depth ≤ ctx.d₀ + 1 ∧
        (ctx.c2Circ z).size ≤ ctx.L_E n ∧ (ctx.c2Circ z).totalFanIn ≤ ctx.L_E n := by
      by_cases hok : ctx.ok z = true
      · have ⟨hE_dep, hE_sz⟩ := ctx.evalCircOf_bounds hok
        dsimp only [c2Circ]
        rw [dite_eq_left hok]
        let w₂ : Circuit Unbounded.extSignature (mLen p (enc z.1).length) 1 :=
          (Circuit.wiring Unbounded.extSignature fun _ => ctx.gLast z).comp (ctx.evalCircOf hok)
        have hdep2 : w₂.depth ≤ ctx.d₀ + 1 :=
          (Circuit.depth_comp_le _ _).trans (by simpa [w₂, Circuit.depth_wiring] using hE_dep)
        have hsz2 : w₂.size = (ctx.evalCircOf hok).size := by
          simp [w₂, Circuit.size_comp, Circuit.size_wiring]
        have hfi2 : w₂.totalFanIn = (ctx.evalCircOf hok).totalFanIn := by
          rw [Circuit.totalFanIn, Circuit.cost_program_comp, Circuit.cost_program_wiring, add_zero]
          rfl
        change w₂.depth ≤ ctx.d₀ + 1 ∧ w₂.size ≤ ctx.L_E n ∧ w₂.totalFanIn ≤ ctx.L_E n
        exact ⟨hdep2, by dsimp only [n] at hE_sz ⊢; omega, by dsimp only [n] at hE_sz ⊢; omega⟩
      · dsimp only [c2Circ]
        rw [dite_eq_right hok, Circuit.depth_wiring, Circuit.size_wiring, Circuit.totalFanIn,
          Circuit.cost_program_wiring]
        omega
    refine ⟨hbd.1, (length_encExtCircuit_le _).trans (le_trans ?_ (hk_tot_c2 n))⟩
    rcases hbd with ⟨_, hsz2, hfi2⟩
    dsimp only [n] at hsz2 hfi2 ⊢
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 35 (by omega)) (by omega)) (by omega)

private theorem c2Circ_eval_agree {α : Type} {enc : α ↪ List Bool} {q p : Polynomial ℕ}
    (ctx : SubexpCompilerCtx enc q p) {z : α × List Bool} (hok : ctx.ok z = true)
    (r' : BitString (mLen p (enc z.1).length))
    (hE_r : (ctx.evalCircOf hok).eval (Unbounded.extInterpretation majority) r' =
      (ctx.qReal z).program.eval Boolean.interpretation r') :
    (ctx.c2Circ z).eval (Unbounded.extInterpretation majority) r' 0 =
      (ctx.qReal z).eval Boolean.interpretation r' 0 := by
  have hdef : ctx.c2Circ z =
      (Circuit.wiring Unbounded.extSignature fun _ => ctx.gLast z).comp (ctx.evalCircOf hok) := by
    dsimp only [c2Circ]
    rw [dite_eq_left hok]
  rw [hdef, Circuit.eval_comp, Circuit.eval_wiring]
  dsimp only [Function.comp_apply]
  have hlast_eq : ctx.gLast z = ⟨(pref enc z).length +
      (ctx.circuits ((pref enc z).length + mLen p (enc z.1).length)).size,
      by dsimp only [qReal]; rw [size_queryCircuit]; omega⟩ :=
    Fin.ext (by dsimp only [gLast, qReal]; rw [size_queryCircuit]; omega)
  rw [hlast_eq, congrFun hE_r _]
  exact queryCircuit_program_last _ r'

end

end SubexpCompilerCtx

private theorem subexp_yes_witness_accepts {α : Type} (enc : α ↪ List Bool) (q p : Polynomial ℕ)
    {V : α × List Bool → Bool} (ctx : SubexpCompilerCtx enc q p)
    (hcircuits_ev : ∀ z : α × List Bool,
      (ctx.circuits (encProd enc encBits z).length).eval Boolean.interpretation
        (fun i => (encProd enc encBits z)[i]) 0 =
        V (z.1, z.2.take (q.eval (enc z.1).length + p.eval (enc z.1).length)))
    {dec₁ dec₂ : (Σ n, Circuit Unbounded.extSignature n 1) → Bool}
    (hdec₁_no : ∀ z,
      3 * (ctx.c1Circ z).satCount (Unbounded.extInterpretation majority) ≤
        2 ^ (16 * SubexpCompilerCtx.mLen p (enc z.1).length) →
      dec₁ ⟨16 * SubexpCompilerCtx.mLen p (enc z.1).length, ctx.c1Circ z⟩ = false)
    (hdec₂_yes : ∀ z,
      2 * 2 ^ SubexpCompilerCtx.mLen p (enc z.1).length ≤
        3 * (ctx.c2Circ z).satCount (Unbounded.extInterpretation majority) →
      dec₂ ⟨SubexpCompilerCtx.mLen p (enc z.1).length, ctx.c2Circ z⟩ = true)
    (a : α) (y : BitString (q.eval (enc a).length))
    (hy : ErrorExponentAt enc 4 p (fun z => V (z.1, List.ofFn y ++ z.2)) a true)
    (E : Circuit Unbounded.extSignature (SubexpCompilerCtx.mLen p (enc a).length)
      (queryCircuit (ctx.circuits ((delimit (enc a) ++ List.ofFn y).length +
        SubexpCompilerCtx.mLen p (enc a).length))).size)
    (hE_ev : E.eval (Unbounded.extInterpretation majority) =
      (queryCircuit (ctx.circuits ((delimit (enc a) ++ List.ofFn y).length +
        SubexpCompilerCtx.mLen p (enc a).length))).program.eval Boolean.interpretation)
    (hE_dep : E.depth ≤ ctx.d₀ + 1)
    (hE_len : (Circuit.encCode Unbounded.encExtOp E.code).length ≤ ctx.L_E (enc a).length) :
    ∃ w : List Bool, w.length = 2 * q.eval (enc a).length + 2 * ctx.L_E (enc a).length + 4 ∧
      (if ctx.ok (a, w) = true then
        (if dec₁ ⟨16 * SubexpCompilerCtx.mLen p (enc a).length, ctx.c1Circ (a, w)⟩ = true
          then false
          else dec₂ ⟨SubexpCompilerCtx.mLen p (enc a).length, ctx.c2Circ (a, w)⟩)
      else false) = true := by
  let n : ℕ := (enc a).length
  let m : ℕ := SubexpCompilerCtx.mLen p n
  let ℓ : ℕ := 2 * q.eval n + 2 * ctx.L_E n + 4
  let prefixW : List Bool :=
    delimit (List.ofFn y) ++ delimit (Circuit.encCode Unbounded.encExtOp E.code)
  have hprefW_le : prefixW.length ≤ ℓ := by
    dsimp only [prefixW, ℓ, n]
    rw [List.length_append, length_delimit, length_delimit, List.length_ofFn]
    linarith
  let w : List Bool := prefixW ++ List.replicate (ℓ - prefixW.length) false
  have hw_len : w.length = ℓ := by
    simp only [w, List.length_append, List.length_replicate]
    omega
  have hw_split : w = delimit (List.ofFn y) ++
      (delimit (Circuit.encCode Unbounded.encExtOp E.code) ++
        List.replicate (ℓ - prefixW.length) false) := by
    simp [w, prefixW, List.append_assoc]
  have hunf_w : undelimit w = List.ofFn y := by rw [hw_split, undelimit_delimit_append]
  have heCode_w : SubexpCompilerCtx.eCode w = E.code := by
    dsimp only [SubexpCompilerCtx.eCode]
    rw [hw_split, dropDelimited_delimit_append, undelimit_delimit_append]
    exact Unbounded.decExtCode.decode_enc E.code
  have hQreal_eq : ctx.qReal (a, w) =
      queryCircuit (ctx.circuits ((delimit (enc a) ++ List.ofFn y).length + m)) := by
    dsimp only [SubexpCompilerCtx.qReal, SubexpCompilerCtx.pref, m]
    rw [hunf_w]
  have hok_w : ctx.ok (a, w) = true := by
    have hcast : ∀ {Q₁ Q₂ : Circuit Boolean.signature m 1} (hQ : Q₁ = Q₂)
        (E₂ : Circuit Unbounded.extSignature m Q₂.size),
        SubexpCompilerCtx.eCode w = E₂.code → E₂.depth ≤ ctx.d₀ + 1 →
        (Circuit.encCode Unbounded.encExtOp E₂.code).length ≤ ctx.L_E n →
        ∃ E₁ : Circuit Unbounded.extSignature m Q₁.size,
          SubexpCompilerCtx.eCode w = E₁.code ∧ E₁.depth ≤ ctx.d₀ + 1 ∧
          (Circuit.encCode Unbounded.encExtOp E₁.code).length ≤ ctx.L_E n := by
      intro Q₁ Q₂ hQ E₂ hec hd hl
      subst hQ
      exact ⟨E₂, hec, hd, hl⟩
    obtain ⟨E₁, hE₁c, hE₁d, hE₁l⟩ := hcast hQreal_eq E heCode_w hE_dep hE_len
    exact ctx.ok_mk E₁ (by rw [hunf_w, List.length_ofFn]) hE₁c hE₁d hE₁l
  have hE'_ev : (ctx.evalCircOf hok_w).eval (Unbounded.extInterpretation majority) =
      (ctx.qReal (a, w)).program.eval Boolean.interpretation := by
    have hev_congr : ∀ {Q₁ Q₂ : Circuit Boolean.signature m 1} (hQ : Q₁ = Q₂)
        (E₁ : Circuit Unbounded.extSignature m Q₁.size)
        (E₂ : Circuit Unbounded.extSignature m Q₂.size),
        E₁.code = E₂.code →
        E₂.eval (Unbounded.extInterpretation majority) = Q₂.program.eval Boolean.interpretation →
        E₁.eval (Unbounded.extInterpretation majority) =
          Q₁.program.eval Boolean.interpretation := by
      intro Q₁ Q₂ hQ E₁ E₂ hc hev
      subst hQ
      rw [Circuit.code_injective hc]
      exact hev
    exact hev_congr hQreal_eq (ctx.evalCircOf hok_w) E
      ((ctx.evalCircOf_code hok_w).trans heCode_w) hE_ev
  have hdm_zero : (verifyDeMorganExtGen (ctx.qReal (a, w)) (ctx.evalCircOf hok_w)).satCount
      (Unbounded.extInterpretation majority) = 0 := by
    unfold Circuit.satCount
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro r' _
    rw [(eval_verifyDeMorganExtGen_eq_false_iff majority (ctx.qReal (a, w)) (ctx.evalCircOf hok_w)
      r').2 (congrFun hE'_ev r')]
    decide
  have hdec1_false : dec₁ ⟨16 * m, ctx.c1Circ (a, w)⟩ = false := by
    refine hdec₁_no (a, w) ?_
    have hc1_eq : ctx.c1Circ (a, w) =
        orAmp 16 (verifyDeMorganExtGen (ctx.qReal (a, w)) (ctx.evalCircOf hok_w)) := by
      dsimp only [SubexpCompilerCtx.c1Circ, SubexpCompilerCtx.c1Body]
      rw [dite_eq_left hok_w]
    rw [hc1_eq, satCount_orAmp_zero majority 16 hdm_zero]
    exact Nat.zero_le _
  have hc2_sat : (ctx.c2Circ (a, w)).satCount (Unbounded.extInterpretation majority) =
      (ctx.qReal (a, w)).satCount Boolean.interpretation :=
    congrArg Finset.card (Finset.filter_congr fun r' _ => by
      rw [ctx.c2Circ_eval_agree hok_w r' (congrFun hE'_ev r')])
  have hQ_pow : 2 ^ m = 2 ^ p.eval n * 2 ^ (n + 1) := by
    rw [← pow_add]
    congr 1
    simp only [m, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
    omega
  have hdec2_true : dec₂ ⟨m, ctx.c2Circ (a, w)⟩ = true := by
    refine hdec₂_yes (a, w) ?_
    rw [hc2_sat]
    have herr := errorExponentAt_true_iff.1 hy
    simp only [Polynomial.eval_ofNat, (by decide : 2 ^ 4 = 16)] at herr
    dsimp only [acceptCount] at herr
    have hs : (ctx.qReal (a, w)).satCount Boolean.interpretation =
        (#{r : BitString (p.eval n) | V (a, List.ofFn y ++ List.ofFn r) = true}) * 2 ^ (n + 1) :=
      satCount_queryCircuit_eq enc q p ctx.circuits hcircuits_ev a w y hunf_w
    have hmul := Nat.mul_le_mul_right (2 ^ (n + 1)) herr
    rw [Nat.mul_assoc, Nat.sub_mul, ← hQ_pow, ← hs] at hmul
    dsimp only [m, n] at hmul ⊢
    omega
  dsimp only [m, n] at hdec1_false hdec2_true
  exact ⟨w, hw_len, by simp only [hok_w, hdec1_false, Bool.false_eq_true, ↓reduceIte, hdec2_true]⟩

private theorem subexp_no_witness_rejects {α : Type} (enc : α ↪ List Bool) (q p : Polynomial ℕ)
    {V : α × List Bool → Bool} (ctx : SubexpCompilerCtx enc q p)
    (hcircuits_ev : ∀ z : α × List Bool,
      (ctx.circuits (encProd enc encBits z).length).eval Boolean.interpretation
        (fun i => (encProd enc encBits z)[i]) 0 =
        V (z.1, z.2.take (q.eval (enc z.1).length + p.eval (enc z.1).length)))
    {dec₁ dec₂ : (Σ n, Circuit Unbounded.extSignature n 1) → Bool}
    (hdec₁_yes : ∀ z,
      2 * 2 ^ (16 * SubexpCompilerCtx.mLen p (enc z.1).length) ≤
        3 * (ctx.c1Circ z).satCount (Unbounded.extInterpretation majority) →
      dec₁ ⟨16 * SubexpCompilerCtx.mLen p (enc z.1).length, ctx.c1Circ z⟩ = true)
    (hdec₂_no : ∀ z,
      3 * (ctx.c2Circ z).satCount (Unbounded.extInterpretation majority) ≤
        2 ^ SubexpCompilerCtx.mLen p (enc z.1).length →
      dec₂ ⟨SubexpCompilerCtx.mLen p (enc z.1).length, ctx.c2Circ z⟩ = false)
    (a : α) (w : List Bool)
    (hno : ∀ y : BitString (q.eval (enc a).length),
      ErrorExponentAt enc 4 p (fun z => V (z.1, List.ofFn y ++ z.2)) a false)
    (hacc : (if ctx.ok (a, w) = true then
        (if dec₁ ⟨16 * SubexpCompilerCtx.mLen p (enc a).length, ctx.c1Circ (a, w)⟩ = true
          then false
          else dec₂ ⟨SubexpCompilerCtx.mLen p (enc a).length, ctx.c2Circ (a, w)⟩)
      else false) = true) : False := by
  set n : ℕ := (enc a).length
  set m : ℕ := SubexpCompilerCtx.mLen p n
  split_ifs at hacc with hok hdec1
  have hqL : (undelimit w).length = q.eval n := (ctx.ok_spec hok).1
  let y : BitString (q.eval n) := fun i => (undelimit w)[i.val]'(by rw [hqL]; exact i.isLt)
  have hy_unf : undelimit w = List.ofFn y :=
    List.ext_getElem (by simp [hqL]) fun i _ _ => by simp [y]
  have hQ_pow : 2 ^ m = 2 ^ p.eval n * 2 ^ (n + 1) := by
    rw [← pow_add]
    congr 1
    simp only [m, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
    omega
  have hno_y : 16 * (ctx.qReal (a, w)).satCount Boolean.interpretation ≤ 2 ^ m := by
    have herr := hno y
    simp only [ErrorExponentAt, Polynomial.eval_ofNat, (by decide : 2 ^ 4 = 16),
      Bool.not_false] at herr
    have hs := satCount_queryCircuit_eq enc q p ctx.circuits hcircuits_ev a w y hy_unf
    have hmul := Nat.mul_le_mul_right (2 ^ (n + 1)) herr
    rw [Nat.mul_assoc, ← hQ_pow] at hmul
    exact (by simpa only [SubexpCompilerCtx.qReal, SubexpCompilerCtx.pref, m, n] using hs) ▸ hmul
  have hc1_eq : ctx.c1Circ (a, w) =
      orAmp 16 (verifyDeMorganExtGen (ctx.qReal (a, w)) (ctx.evalCircOf hok)) := by
    dsimp only [SubexpCompilerCtx.c1Circ, SubexpCompilerCtx.c1Body]
    rw [dite_eq_left hok]
  have hc1_lt : 3 * (orAmp 16 (verifyDeMorganExtGen (ctx.qReal (a, w))
      (ctx.evalCircOf hok))).satCount (Unbounded.extInterpretation majority) <
        2 * 2 ^ (16 * m) := by
    by_contra hge
    have htrue := hdec₁_yes (a, w) (by
      rw [hc1_eq]
      dsimp only [m, n] at hge ⊢
      omega)
    exact hdec1 htrue
  have hc2_gt : 2 ^ m <
      3 * (ctx.c2Circ (a, w)).satCount (Unbounded.extInterpretation majority) := by
    by_contra hle
    have hfalse := hdec₂_no (a, w) (by dsimp only [m, n] at hle ⊢; omega)
    rw [hfalse] at hacc
    cases hacc
  exact subexp_no_soundness_of_gapCAPP (ctx.qReal (a, w)) (ctx.evalCircOf hok) (ctx.c2Circ (a, w))
    (ctx.c2Circ_eval_agree hok) hno_y hc1_lt hc2_gt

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
  let m_len : ℕ → ℕ := SubexpCompilerCtx.mLen p
  obtain ⟨circuits, hcircuits_poly, hcircuits_ev, hcirc_sz_poly⟩ :=
    exists_uniformQueryCircuits enc q p hV
  obtain ⟨d₀, cE, kE, hWE⟩ := exists_wireEvaluator_of_TC0Wires hP
  let L_pref : ℕ → ℕ := fun n => 2 * n + 1 + q.eval n
  let N_circ : ℕ → ℕ := fun n => L_pref n + m_len n
  let s_Q : ℕ → ℕ := fun n => L_pref n + (circuits (N_circ n)).size + 1
  let L_E : ℕ → ℕ := fun n => cE * (m_len n + s_Q n + 1) ^ kE
  let ctx : SubexpCompilerCtx enc q p := ⟨circuits, d₀, L_E⟩
  have hm_poly : PolynomiallyBounded m_len := by
    dsimp [m_len, SubexpCompilerCtx.mLen]
    fun_prop
  obtain ⟨k_tot, hk_tot_c1, hk_tot_c2, hLE_poly⟩ :=
    exists_tc0_query_k_tot q p hcirc_sz_poly cE kE
  obtain ⟨C_m, d_m, hm_le⟩ := polynomiallyBounded_iff_le.1 hm_poly
  let r : ℕ := Nat.ceil ((d_m + 2 : ℝ) / ε)
  have hr_pos : 1 ≤ r := Nat.ceil_pos.2 (by positivity)
  obtain ⟨N₀, -, hroot⟩ := nthRoot_poly_le_ceil_rpow (16 * C_m) d_m hε
  obtain ⟨dec₁, T₁, C₁, hdec₁O, hdec₁Spec⟩ := hGap (d₀ + 6) k_tot r hr_pos
  obtain ⟨dec₂, T₂, C₂, hdec₂O, hdec₂Spec⟩ := hGap (d₀ + 1) k_tot r hr_pos
  let ℓ_len : ℕ → ℕ := fun n => 2 * q.eval n + 2 * L_E n + 4
  have hLE_u : ComputableInPolyTime L_E encUnary encUnary := by
    have hcsz : ComputableInPolyTime (fun n => (circuits (N_circ n)).size) encUnary encUnary := by
      have hN : ComputableInPolyTime N_circ encUnary encUnary := by
        dsimp [N_circ, L_pref, m_len, SubexpCompilerCtx.mLen]
        polytime
      exact ((ComputableInPolyTime.length Boolean.encGate).comp
        ((ComputableInPolyTime.fst _ _).comp (hcircuits_poly.comp hN))).of_enc_eq fun n =>
          congrArg encUnary (Circuit.length_code_fst _).symm
    dsimp only [L_E, s_Q, L_pref, m_len, SubexpCompilerCtx.mLen]
    polytime
  have hℓ_raw_poly : ComputableInPolyTime (fun a => ℓ_len (enc a).length) enc encUnary := by
    open ComputableInPolyTime in
    have hlen_u : ComputableInPolyTime ℓ_len encUnary encUnary :=
      unary_add' (unary_add' (unary_mul' (const 2) (unary_eval q))
        (unary_mul' (const 2) hLE_u)) (const 4)
    exact hlen_u.comp (encoding_length enc)
  have hℓ_len_poly : PolynomiallyBounded ℓ_len := by
    dsimp [ℓ_len]
    fun_prop
  have hok_poly := ctx.computableInPolyTime_ok hcircuits_poly hLE_u
  obtain ⟨hc₁_poly, hc₂_poly⟩ := ctx.computableInPolyTime_c1_c2 hcircuits_poly hLE_u
  have hbounds (z : α × List Bool) := ctx.c1_c2_bounds hk_tot_c1 hk_tot_c2 z
  let c₁Fn : α × List Bool → Σ n, Circuit Unbounded.extSignature n 1 :=
    fun z => ⟨16 * m_len (enc z.1).length, ctx.c1Circ z⟩
  let c₂Fn : α × List Bool → Σ n, Circuit Unbounded.extSignature n 1 :=
    fun z => ⟨m_len (enc z.1).length, ctx.c2Circ z⟩
  have hdec₁_all (z : α × List Bool) := hdec₁Spec (c₁Fn z) (hbounds z).1.1 (hbounds z).1.2
  have hdec₂_all (z : α × List Bool) := hdec₂Spec (c₂Fn z) (hbounds z).2.1 (hbounds z).2.2
  let B : Set α := {a | ∃ w : List Bool, w.length = ℓ_len (enc a).length ∧
    (if ctx.ok (a, w) = true then (if dec₁ (c₁Fn (a, w)) = true then false else dec₂ (c₂Fn (a, w)))
      else false) = true}
  have hB_NTIME : B ∈ NTIME enc fun n => 2 ^ ⌈(n : ℝ) ^ ε⌉₊ :=
    mem_NTIME_subexp_of_two_gapCAPP_deciders enc hε hr_pos hroot (fun _ => rfl) hℓ_len_poly
      hℓ_raw_poly hok_poly hc₁_poly hc₂_poly
      (fun p => by dsimp only [c₁Fn]; nlinarith [hm_le (enc p.1).length])
      (fun p => by dsimp only [c₂Fn]; nlinarith [hm_le (enc p.1).length])
      hdec₁O hdec₂O (fun p => (hdec₁_all p).2.2) (fun p => (hdec₂_all p).2.2)
  have hyes_B : Q.yes ⊆ B := by
    intro a ha
    obtain ⟨y, hy⟩ := hyes a ha
    let Q_y := queryCircuit
      (circuits ((delimit (enc a) ++ List.ofFn y).length + m_len (enc a).length))
    obtain ⟨E, hE_ev, hE_dep, hE_len⟩ := hWE Q_y
    have hQy_sz : Q_y.size = s_Q (enc a).length := by
      dsimp only [Q_y, s_Q, N_circ, L_pref]
      rw [size_queryCircuit, List.length_append, length_delimit, List.length_ofFn]
    have hE_len' : (Circuit.encCode Unbounded.encExtOp E.code).length ≤ ctx.L_E (enc a).length := by
      simpa [ctx, L_E, hQy_sz] using hE_len
    exact subexp_yes_witness_accepts enc q p ctx hcircuits_ev
      (fun z h => (hdec₁_all z).2.1 h) (fun z h => (hdec₂_all z).1 h)
      a y hy E hE_ev hE_dep hE_len'
  have hno_B : Disjoint B Q.no :=
    Set.disjoint_left.2 fun a ⟨w, _, hacc⟩ ha_no =>
      subexp_no_witness_rejects enc q p ctx hcircuits_ev
        (fun z h => (hdec₁_all z).1 h) (fun z h => (hdec₂_all z).2.1 h)
        a w (hno a ha_no) hacc
  exact ⟨B, hB_NTIME, hyes_B, hno_B, fun htot =>
    Set.Subset.antisymm (fun a ha => by
      rcases (htot.symm ▸ Set.mem_univ a : a ∈ Q.yes ∪ Q.no) with hy | hn
      · exact hy
      · exact (Set.disjoint_left.1 hno_B ha hn).elim) hyes_B⟩

/-! ### Public closure headlines -/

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
    exact ⟨hPBPP, fun _ hA => hMA (BPP_subset_MA hA), hMA⟩
  · exact Or.inl hP

/-- **Closure of `HasForallSubexpTC0GapCAPP` to `NEXP`, `NTIME(2^{n^{1/t}})`, `NE`, and
`E^NP ⊄ TC⁰`** ([Williams2014]; [ImpagliazzoKabanetsWigderson2002]; [ChenTell2019]): assuming
`HasForallSubexpTC0GapCAPP`, without any PCP theorem or binary-search overhead:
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

/-! ### Non-degenerate depth-1 CAPP witnesses and boundary checks -/

section DepthOneWitness

private def decDepth1Op (op : Unbounded.ExtOp) : Bool :=
  decide (op.toNat = 1) || (decide (2 < op.toNat) && decide (op.toNat % 3 ≠ 1))

private def decDepth1 (c : Σ n, Circuit Unbounded.extSignature n 1) : Bool :=
  let outIdx := c.2.code.2.getD 0 0
  if outIdx < c.1 then false
  else decDepth1Op (c.2.code.1.getD (outIdx - c.1) (.ac .not, [])).1

private theorem computableInPolyTime_decDepth1 :
    ComputableInPolyTime decDepth1 (Unbounded.encExtCircuit 1) encBool := by
  let encC := Unbounded.encExtCircuit 1
  have hn := Unbounded.computableInPolyTime_extCircuit_arity 1
  have hcode := Unbounded.computableInPolyTime_extCircuit_code 1
  have hout : ComputableInPolyTime
      (fun c : Σ n, Circuit Unbounded.extSignature n 1 => c.2.code.2.getD 0 0) encC encNat :=
    ((ComputableInPolyTime.headD (encA := encNat) (encL := encList encNat) 0).comp
      ((ComputableInPolyTime.snd _ _).comp hcode)).of_enc_eq fun c =>
      congrArg encNat (by dsimp only [Function.comp_apply]; cases c.2.code.2 <;> rfl)
  have hgate : ComputableInPolyTime
      (fun c : Σ n, Circuit Unbounded.extSignature n 1 =>
        c.2.code.1.getD (c.2.code.2.getD 0 0 - c.1) (.ac .not, []))
      encC (Circuit.encGate Unbounded.encExtOp) :=
    ComputableInPolyTime.listGetD_binary ((Unbounded.ExtOp.ac .not, []) : Unbounded.ExtOp × List ℕ)
      (by polytime) (by polytime)
  have hopNat : ComputableInPolyTime
      (fun c : Σ n, Circuit Unbounded.extSignature n 1 =>
        (c.2.code.1.getD (c.2.code.2.getD 0 0 - c.1) (.ac .not, [])).1.toNat) encC encNat :=
    ComputableInPolyTime.unary_to_binary.comp
      (Unbounded.computableInPolyTime_extOp_toNat.comp ((ComputableInPolyTime.fst _ _).comp hgate))
  have hdecOp : ComputableInPolyTime
      (fun t : ℕ => decide (t = 1) || (decide (2 < t) && decide (t % 3 ≠ 1))) encNat encBool := by
    realize_ppt
  have hcond : ComputableInPolyTime
      (fun c : Σ n, Circuit Unbounded.extSignature n 1 => decide (c.2.code.2.getD 0 0 < c.1))
      encC encBool :=
    ComputableInPolyTime.binary_lt' hout (ComputableInPolyTime.unary_to_binary.comp hn)
  exact (hcond.ite (ComputableInPolyTime.const false) (hdecOp.comp hopNat)).of_enc_eq fun c =>
    congrArg encBool (by
      by_cases h : c.2.code.2.getD 0 0 < c.1 <;>
        simp [decDepth1, decDepth1Op])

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

private theorem program_wire_input_of_depth_le_one {σ : Signature} {n g : ℕ}
    (p : Program σ n g) (k : Fin g) (hk : p.depths k ≤ 1)
    (a : Fin (σ.Arity (p.lines k).op)) :
    ∃ i : Fin n, (p.lines k).wires a = .input i := by
  have hval : p.depths k =
      Fin.foldl (σ.Arity (p.lines k).op)
        (fun acc j => max acc (p.wireDepths ((p.lines k).wires j))) 0 + 1 := by
    have htr := p.trace_gate (depthInterpretation (fun _ => 1)) (fun _ => 0) k
    simpa only [Program.depths, Program.wireDepths, Program.trace, Wire.elim_gate,
      depthInterpretation] using htr
  have hfold_ge : ∀ {m : ℕ} (f : Fin m → ℕ) (acc : ℕ) (j : Fin m),
      f j ≤ Fin.foldl m (fun x b => max x (f b)) acc := by
    intro m
    induction m with
    | zero => intro _ _ j; exact Fin.elim0 j
    | succ m ih =>
      intro f acc j
      rw [Fin.foldl_succ_last]
      cases j using Fin.lastCases with
      | last => exact le_max_right _ _
      | cast j' => exact (ih (f ∘ Fin.castSucc) acc j').trans (le_max_left _ _)
  have hwa : p.wireDepths ((p.lines k).wires a) = 0 := by
    have hle := hfold_ge (fun j => p.wireDepths ((p.lines k).wires j)) 0 a
    omega
  cases hw : (p.lines k).wires a with
  | input i => exact ⟨i, rfl⟩
  | gate k' =>
    rw [hw, Program.wireDepths, Wire.elim_gate] at hwa
    have := one_le_program_depths p k'
    omega

private theorem two_mul_card_of_neg_or {n : ℕ} (f : BitString n → Bool) :
    ((∀ x : BitString n, f x = true ∨ f (fun j => !x j) = true) →
      2 ^ n ≤ 2 * #{x : BitString n | f x = true}) ∧
    ((∀ x : BitString n, f x = false ∨ f (fun j => !x j) = false) →
      2 * #{x : BitString n | f x = true} ≤ 2 ^ n) := by
  let neg : BitString n ≃ BitString n :=
    Function.Involutive.toPerm (fun x j => !x j) (fun x => funext fun j => Bool.not_not (x j))
  have hsum : #{x : BitString n | f x = true} + #{x : BitString n | f x = false} = 2 ^ n := by
    have hs := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (BitString n)))
      (fun x => f x = true)
    simp only [Finset.card_univ, BitString.card, Bool.not_eq_true] at hs
    exact hs
  have hneg_card (b : Bool) :
      #{x : BitString n | f (neg x) = b} = #{x : BitString n | f x = b} :=
    Finset.card_equiv neg fun _ => by simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h
    have hle : #{x : BitString n | f x = false} ≤ #{x : BitString n | f (neg x) = true} :=
      Finset.card_le_card fun x hx => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        rcases h x with ht | ht
        · rw [ht] at hx
          cases hx
        · exact ht
    rw [hneg_card] at hle
    omega
  · intro h
    have hle : #{x : BitString n | f x = true} ≤ #{x : BitString n | f (neg x) = false} :=
      Finset.card_le_card fun x hx => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        rcases h x with hf | hf
        · rw [hf] at hx
          cases hx
        · exact hf
    rw [hneg_card] at hle
    omega

private theorem decDepth1Op_dichotomy {n : ℕ} (op : Unbounded.ExtOp)
    (idx : Fin (Unbounded.extSignature.Arity op) → Fin n) :
    let I := Unbounded.extInterpretation majority
    (decDepth1Op op = true →
      ∀ x : BitString n, I op (fun a => x (idx a)) = true ∨ I op (fun a => !x (idx a)) = true) ∧
    (decDepth1Op op = false →
      ∀ x : BitString n,
        I op (fun a => x (idx a)) = false ∨ I op (fun a => !x (idx a)) = false) := by
  intro I
  rcases op with (_ | m | m) | m
  · refine ⟨fun h => (by cases h), fun _ x => ?_⟩
    simp only [I, Unbounded.extInterpretation_ac, Unbounded.interpretation_not]
    cases x (idx 0) <;> simp
  · rcases m with _ | m
    · refine ⟨fun _ x => Or.inl ?_, fun h => (by cases h)⟩
      simp only [I, Unbounded.extInterpretation_ac, Unbounded.interpretation_and,
        decide_eq_true_eq]
      intro a
      exact Fin.elim0 a
    · have hdec : decDepth1Op (.ac (.and (m + 1))) = false := by
        simp only [decDepth1Op, Unbounded.ExtOp.toNat]
        have hmod : (3 * (m + 1) + 1) % 3 = 1 := by omega
        simp [hmod]
      refine ⟨fun h => (by rw [hdec] at h; cases h), fun _ x => ?_⟩
      simp only [I, Unbounded.extInterpretation_ac, Unbounded.interpretation_and,
        decide_eq_false_iff_not, not_forall, Bool.not_eq_true]
      cases hx : x (idx 0)
      · exact Or.inl ⟨0, hx⟩
      · exact Or.inr ⟨0, by simp [hx]⟩
  · rcases m with _ | m
    · refine ⟨fun h => (by cases h), fun _ x => Or.inl ?_⟩
      simp only [I, Unbounded.extInterpretation_ac, Unbounded.interpretation_or,
        decide_eq_false_iff_not, not_exists]
      intro a
      exact Fin.elim0 a
    · have hdec : decDepth1Op (.ac (.or (m + 1))) = true := by
        simp only [decDepth1Op, Unbounded.ExtOp.toNat]
        have hgt : 2 < 3 * (m + 1) + 2 := by omega
        simp [hgt]
      refine ⟨fun _ x => ?_, fun h => (by rw [hdec] at h; cases h)⟩
      simp only [I, Unbounded.extInterpretation_ac, Unbounded.interpretation_or,
        decide_eq_true_eq]
      cases hx : x (idx 0)
      · exact Or.inr ⟨0, by simp [hx]⟩
      · exact Or.inl ⟨0, hx⟩
  · have hdec : decDepth1Op (.gate m) = true := by
      simp only [decDepth1Op, Unbounded.ExtOp.toNat]
      have hgt : 2 < 3 * m + 3 := by omega
      simp [hgt]
    refine ⟨fun _ x => ?_, fun h => (by rw [hdec] at h; cases h)⟩
    simp only [I, Unbounded.extInterpretation_gate, majority, threshold_apply,
      BitString.weight, decide_eq_true_eq]
    have hsplit := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
      (fun a => x (idx a) = true)
    simp only [Finset.card_univ, Fintype.card_fin] at hsplit
    have hcomp : #{a : Fin m | (!x (idx a)) = true} = #{a : Fin m | ¬ x (idx a) = true} :=
      congrArg Finset.card (Finset.filter_congr fun a _ => by cases x (idx a) <;> decide)
    rw [hcomp]
    omega

private theorem decDepth1_dichotomy {n : ℕ} (C : Circuit Unbounded.extSignature n 1)
    (hd : C.depth ≤ 1) :
    (decDepth1 ⟨n, C⟩ = true → 2 ^ n ≤ 2 * C.satCount (Unbounded.extInterpretation majority)) ∧
    (decDepth1 ⟨n, C⟩ = false → 2 * C.satCount (Unbounded.extInterpretation majority) ≤ 2 ^ n) := by
  set I := Unbounded.extInterpretation majority
  have hout_idx : C.code.2.getD 0 0 = (C.outputs 0).toNat := by
    simp only [Circuit.code, List.ofFn_succ, List.getD_cons_zero]
  cases hout : C.outputs 0 with
  | input i =>
    have hdec : decDepth1 ⟨n, C⟩ = false := by
      simp only [decDepth1, hout_idx, hout, Wire.toNat_input, i.isLt, ↓reduceIte]
    refine ⟨fun h => (by rw [hdec] at h; cases h), fun _ => ?_⟩
    refine (two_mul_card_of_neg_or fun x => C.eval I x 0).2 fun x => ?_
    simp only [Circuit.eval, Function.comp_apply, hout, Program.trace, Wire.elim_input]
    cases x i <;> simp
  | gate k =>
    have hkd : C.program.depths k ≤ 1 := by
      have hC : C.depth = C.program.depths k := by
        rw [Circuit.depth, Fin.foldl_succ_last, Fin.foldl_zero, Circuit.outputDepths,
          Function.comp_apply, Fin.last_zero, hout, Program.wireDepths, Wire.elim_gate,
          Nat.zero_max]
      omega
    have hcode_k : (C.code.1.getD (C.code.2.getD 0 0 - n) (.ac .not, [])).1 =
        (C.program.lines k).op := by
      rw [hout_idx, hout, Wire.toNat_gate, Nat.add_sub_cancel_left]
      have hlen : k.val < C.code.1.length := by
        rw [Circuit.length_code_fst]
        exact k.isLt
      rw [List.getD_eq_getElem _ _ hlen]
      change (C.program.code[k.val]'(by rw [Program.length_code]; exact k.isLt)).1 = _
      simp only [Program.code_eq_ofFn_lines, List.getElem_ofFn, Line.code_fst]
    have hdec : decDepth1 ⟨n, C⟩ = decDepth1Op (C.program.lines k).op := by
      have hnotlt : ¬ n + k.val < n := by omega
      simp only [decDepth1, hout_idx, hout, Wire.toNat_gate, hnotlt, ↓reduceIte, ← hcode_k]
    choose idx hidx using fun a => program_wire_input_of_depth_le_one C.program k hkd a
    have heval_in (x : BitString n) :
        C.eval I x 0 = I (C.program.lines k).op fun a => x (idx a) := by
      simp only [Circuit.eval, Function.comp_apply, hout, Program.trace_gate]
      congr 1
      funext a
      rw [hidx a, Program.trace, Wire.elim_input]
    have hdich := decDepth1Op_dichotomy (C.program.lines k).op idx
    refine ⟨fun ht => (two_mul_card_of_neg_or fun x => C.eval I x 0).1 fun x => ?_,
      fun hf => (two_mul_card_of_neg_or fun x => C.eval I x 0).2 fun x => ?_⟩
    · simpa only [heval_in] using hdich.1 (hdec ▸ ht) x
    · simpa only [heval_in] using hdich.2 (hdec ▸ hf) x

/-- Concrete `orAmp` boundary witness on a 1-input conjunction gate. -/
private example :
    let c : Circuit Unbounded.extSignature 1 1 := Circuit.oneGate (.ac (.and 1)) id
    (orAmp 2 c).depth ≤ 2 ∧
    (orAmp 2 c).size = 3 ∧
    (orAmp 2 c).totalFanIn = 4 ∧
    (orAmp 2 c).satCount (Unbounded.extInterpretation majority) = 3 := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  have h1 : (Circuit.oneGate (σ := Unbounded.extSignature) (.ac (.and 1)) id).satCount
      (Unbounded.extInterpretation majority) = 1 := by decide
  have hcompl := satCount_orAmp_compl majority 2
    (Circuit.oneGate (σ := Unbounded.extSignature) (.ac (.and 1)) id)
  rw [h1] at hcompl
  change 2 ^ 2 - _ = (2 ^ 1 - 1) ^ 2 at hcompl
  omega

private theorem decDepth1_computableInO_poly :
    ∃ (T : (Σ n, Circuit Unbounded.extSignature n 1) → ℕ) (C d : ℕ),
      ComputableInO decDepth1 (Unbounded.encExtCircuit 1) encBool T T ∧
      ∀ c, T c ≤ C * ((Unbounded.encExtCircuit 1 c).length + 1) ^ d := by
  obtain ⟨Td, Sd, hTd, hSd, hdecO⟩ := computableInPolyTime_decDepth1.exists_computableInO
  obtain ⟨Cd, dd, hCd⟩ := hTd.exists_le
  obtain ⟨Cs, ds, hCs⟩ := hSd.exists_le
  refine ⟨fun c => max (Td c) (Sd c), Cd + Cs, max dd ds,
    hdecO.mono_le (fun _ => le_max_left _ _) (fun _ => le_max_right _ _), fun c => ?_⟩
  have h1 : Td c ≤ Cd * ((Unbounded.encExtCircuit 1 c).length + 1) ^ max dd ds :=
    (hCd c).trans (Nat.mul_le_mul_left Cd
      (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left dd ds)))
  have h2 : Sd c ≤ Cs * ((Unbounded.encExtCircuit 1 c).length + 1) ^ max dd ds :=
    (hCs c).trans (Nat.mul_le_mul_left Cs
      (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right dd ds)))
  rw [add_mul]
  exact max_le (h1.trans (Nat.le_add_right _ _)) (h2.trans (Nat.le_add_left _ _))

private theorem hasForallSubexpDepthGapCAPP_one : HasForallSubexpDepthGapCAPP 1 := by
  obtain ⟨Tmax, C, d, hdecO, hTmax_le⟩ := decDepth1_computableInO_poly
  intro k r hr
  obtain ⟨C₀, hC₀⟩ := exists_mul_pow_le_two_pow_nthRoot hr (C * 2 ^ d) (k * d)
  refine ⟨decDepth1, Tmax, C₀, hdecO, fun c hd hlen => ?_⟩
  have hdich := decDepth1_dichotomy c.2 hd
  have hlen1 : (Unbounded.encExtCircuit 1 c).length + 1 ≤ 2 * (c.1 + 1) ^ k := by
    have := Nat.one_le_pow k (c.1 + 1) (Nat.succ_pos _)
    omega
  have htime : Tmax c ≤ C₀ * 2 ^ Nat.nthRoot r c.1 + C₀ := by
    calc Tmax c
        ≤ C * ((Unbounded.encExtCircuit 1 c).length + 1) ^ d := hTmax_le c
      _ ≤ C * (2 * (c.1 + 1) ^ k) ^ d := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlen1 _)
      _ = C * 2 ^ d * (c.1 + 1) ^ (k * d) := by rw [mul_pow, ← pow_mul, mul_assoc]
      _ ≤ C₀ * 2 ^ Nat.nthRoot r c.1 + C₀ := hC₀ c.1
  refine ⟨fun hyes => ?_, fun hno => ?_, htime⟩
  · cases hdec : decDepth1 c
    · have hle := hdich.2 hdec
      have hpos : 0 < 2 ^ c.1 := Nat.two_pow_pos c.1
      omega
    · rfl
  · cases hdec : decDepth1 c
    · rfl
    · have hge := hdich.1 hdec
      have hpos : 0 < 2 ^ c.1 := Nat.two_pow_pos c.1
      omega

private theorem hasQuantifiedSubexpDepthCAPP_one : HasQuantifiedSubexpDepthCAPP 1 := by
  obtain ⟨Tmax, C, d, hdecO, hTmax_le⟩ := decDepth1_computableInO_poly
  refine ⟨1, 1 / 2, 4, by norm_num, by norm_num, by norm_num, fun r hr => ?_⟩
  obtain ⟨C₀, hC₀⟩ := exists_mul_pow_le_two_pow_nthRoot hr (C * (35 * 64 + 1) ^ d) (6 * d)
  refine ⟨decDepth1, Tmax, C₀, hdecO, fun c hm hd hsz hfi => ?_⟩
  have hdich := decDepth1_dichotomy c.2 hd
  have hfl : 2 ≤ ⌊(c.1 : ℝ) ^ (1 - (1 / 2 : ℝ))⌋₊ := by
    rw [Nat.le_floor_iff (by positivity), show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
    have h4 : (4 : ℝ) ≤ (c.1 : ℝ) := by exact_mod_cast hm
    have hsq : (2 : ℝ) = (4 : ℝ) ^ (1 / 2 : ℝ) := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num)]
      norm_num
    exact hsq.trans_le (Real.rpow_le_rpow (by norm_num) h4 (by norm_num))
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
  have hlen1 : (Unbounded.encExtCircuit 1 c).length + 1 ≤ (35 * 64 + 1) * (c.1 + 1) ^ 6 := by
    have hsq : c.1 ^ 2 ≤ (c.1 + 1) ^ 2 := Nat.pow_le_pow_left (Nat.le_succ _) 2
    have h1pos : 1 ≤ (c.1 + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have h6pos : 1 ≤ (c.1 + 1) ^ 6 := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have hp1 : c.2.size + 2 ≤ 4 * (c.1 + 1) ^ 2 := by omega
    have hp2 : c.2.totalFanIn + 1 ≤ 4 * (c.1 + 1) ^ 2 := by omega
    have hp3 : c.1 + c.2.size + 2 ≤ 4 * (c.1 + 1) ^ 2 := by nlinarith
    have hlen := (length_encExtCircuit_le c).trans
      (calc 35 * (c.2.size + 2) * (c.2.totalFanIn + 1) * (c.1 + c.2.size + 2)
          ≤ 35 * (4 * (c.1 + 1) ^ 2) * (4 * (c.1 + 1) ^ 2) * (4 * (c.1 + 1) ^ 2) := by gcongr
        _ = 35 * 64 * (c.1 + 1) ^ 6 := by ring)
    omega
  have htime : Tmax c ≤ C₀ * 2 ^ Nat.nthRoot r c.1 + C₀ := by
    calc Tmax c
        ≤ C * ((Unbounded.encExtCircuit 1 c).length + 1) ^ d := hTmax_le c
      _ ≤ C * ((35 * 64 + 1) * (c.1 + 1) ^ 6) ^ d :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlen1 _)
      _ = C * (35 * 64 + 1) ^ d * (c.1 + 1) ^ (6 * d) := by rw [mul_pow, ← pow_mul, mul_assoc]
      _ ≤ C₀ * 2 ^ Nat.nthRoot r c.1 + C₀ := hC₀ c.1
  refine ⟨fun hyes => ?_, fun hno => ?_, htime⟩
  · cases hdec : decDepth1 c
    · have hle := hdich.2 hdec
      have h4 := (Nat.mul_le_mul_right _ hpow4).trans hyes
      have hpos : 0 < 2 ^ c.1 := Nat.two_pow_pos c.1
      omega
    · rfl
  · cases hdec : decDepth1 c
    · rfl
    · have hge := hdich.1 hdec
      have h4 := (Nat.mul_le_mul_right _ hpow4).trans hno
      have hpos : 0 < 2 ^ c.1 := Nat.two_pow_pos c.1
      omega

/-- Non-degenerate depth-1 CAPP witness: `decDepth1` witnesses both
`HasForallSubexpDepthGapCAPP 1` and `HasQuantifiedSubexpDepthCAPP 1`, and genuinely separates
inhabited depth-1 YES circuits (`or 2` on 2 inputs: acceptance probability `3 / 4 ≥ 2 / 3`) from
inhabited depth-1 NO circuits (`and 2` on 2 inputs: acceptance probability `1 / 4 ≤ 1 / 3`). -/
private example :
    HasForallSubexpDepthGapCAPP 1 ∧
    HasQuantifiedSubexpDepthCAPP 1 ∧
    let cYes : Σ n, Circuit Unbounded.extSignature n 1 :=
      ⟨2, Circuit.oneGate (.ac (.or 2)) id⟩
    let cNo : Σ n, Circuit Unbounded.extSignature n 1 :=
      ⟨2, Circuit.oneGate (.ac (.and 2)) id⟩
    cYes.2.depth ≤ 1 ∧ cNo.2.depth ≤ 1 ∧
    2 * 2 ^ cYes.1 ≤ 3 * cYes.2.satCount (Unbounded.extInterpretation majority) ∧
    3 * cNo.2.satCount (Unbounded.extInterpretation majority) ≤ 2 ^ cNo.1 ∧
    decDepth1 cYes = true ∧ decDepth1 cNo = false := by
  refine ⟨hasForallSubexpDepthGapCAPP_one, hasQuantifiedSubexpDepthCAPP_one,
    by decide, by decide, ?_, ?_, by decide, by decide⟩
  · have h : (Circuit.oneGate (σ := Unbounded.extSignature) (.ac (.or 2)) id).satCount
        (Unbounded.extInterpretation majority) = 3 := by decide
    dsimp only
    omega
  · have h : (Circuit.oneGate (σ := Unbounded.extSignature) (.ac (.and 2)) id).satCount
        (Unbounded.extInterpretation majority) = 1 := by decide
    dsimp only
    omega

end DepthOneWitness

end Cslib.Circuits.Boolean.Threshold
