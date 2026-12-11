/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.AC0
public import CslibFrontier.Computability.Circuit.Boolean.ACC0.Basic
public import CslibFrontier.Computability.Circuit.Boolean.DepthClasses
public import CslibFrontier.Computability.Circuit.Boolean.NaturalProof
public import CslibFrontier.Computability.Circuit.Boolean.TC0
public import CslibFrontier.Computability.Complexity.Classes.Advice
public import CslibFrontier.Computability.Complexity.Classes.EXP
public import Mathlib.Data.Nat.Factorial.Basic

import CslibFrontier.Computability.Circuit.Boolean.ACC0.Simulation
import CslibFrontier.Computability.Circuit.Boolean.ACC0.UniversalSimulation
import CslibFrontier.Computability.Circuit.Boolean.Hierarchy
import CslibFrontier.Computability.Circuit.Boolean.NaturalProof.Williams
import CslibFrontier.Computability.Circuit.Boolean.SymAnd.ACC0.NEXPNotACC0
import CslibFrontier.Computability.Circuit.Boolean.TCSubsetNC
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Williams's Constructivity–Usefulness Equivalences Across Low-Depth Circuit Classes

This module extends the `P/poly` characterization in
`CslibFrontier.Computability.Circuit.Boolean.NaturalProof.Williams` [Williams2016, Theorem 1.1] to
the low-depth nonuniform circuit spine:

$$\mathcal{C} \in \bigl\{\mathsf{TC}^0,\;\; \mathsf{NC}^k\ (k \ge 0),\;\;
  \mathsf{NC}/\mathsf{poly} = \bigcup_k \mathsf{NC}^k,\;\; \mathsf{ACC}^0\bigr\}.$$

(Equivalent presentations such as `TC0Wires`, `ConstDepth WeightedThreshold.interpretation`, and
`BranchingPrograms.PolyLength Bool (Equiv.Perm (Fin 5))` follow immediately by rewriting along
existing class equalities.)

## Proof architecture

1. **Countable monotone exhaustions (`CircuitClassExhaustion Λ`) and `P/1`-constructivity:**
   A `CircuitClassExhaustion Λ` equips a nonuniform circuit class `Λ` with a monotone family of
   slice tiers `Level d n ⊆ BooleanFunction n` that eventually covers every language in `Λ` and
   absorbs finite prefixes (`complete`). Given any `L ∈ E \ Λ`, choosing a strictly increasing
   diagonalized length sequence `nSeq d` with `L.slice (nSeq d) ∉ Level d (nSeq d)` produces a
   singleton property `C n = {L.slice n}` on `n ∈ range nSeq` that is infinitely often nonempty,
   useful against `Λ`, decided in `P/1` (`exists_useful_PWithAdvice_one_of_mem_E_notMem`, reusing
   `truthTableLanguage_singletonSchedule_mem_PWithAdvice_one` from
   `CslibFrontier.Computability.Circuit.Boolean.NaturalProof.Williams`),
   and unconditionally non-large.
2. **Collapse dichotomy (`P ⊄ Λ` vs. `P ⊆ Λ`) without assuming `P`-reduction closure:**
   Restricted classes such as `TC⁰`, `NCᵏ`, and `ACC⁰` are not known to be closed under
   polynomial-time many-one reductions. Instead of applying `BoundedHalting` directly, we split on
   whether `P ⊆ Λ`: if `P ⊄ Λ`, some `L ∈ P \ Λ ⊆ E \ Λ` feeds directly into the `P/1` engine; if
   `P ⊆ Λ`, `circuitEvalLanguage ∈ P ⊆ Λ` triggers universal hardwiring collapse `P/poly ⊆ Λ`,
   reducing to the `P/poly` theorem (`exists_useful_PWithAdvice_one_of_not_EXP_subset_of_collapse`,
   `not_NEXP_subset_iff_exists_useful_PWithAdvice_log_of_collapse`).
3. **Concrete exhaustions and universal prefix-hardwiring collapses:**
   We build `CircuitClassExhaustion` instances for `TC0`, `NC k`, `⋃ k, NC k`, and `ACC0` (using
   factorial moduli `(d + 2)!` and `modMulCircuit` so `Level d` is simultaneously monotone,
   covering, and complete at a single uniform modulus), and prove the universal
   `circuitEvalLanguage` collapses for `NC k`, `⋃ k, NC k`, `TC0`, and `ACC0` directly from
   `ACC0.UniversalSimulation`.
4. **Unconditional `ACC⁰` witness and parity-thinning non-largeness remark:**
   For `ACC⁰`, Williams's unconditional `NEXP ⊄ ACC⁰` separation (`SymAnd.not_forall_NEXP_mem_ACC0`)
   yields an unconditional constructive useful property
   (`exists_useful_ACC0_PWithAdvice_log_unconditional`). As an original observation on the
   quantifier asymmetry between `∃ᶠ n` nonemptiness and `∀ᶠ n` density in `IsLarge`, parity
   thinning (`C' n = if n % 2 = b then C n else ∅`, tested in `P` via
   `Nat.log 2 T.length % 2 = b`) destroys `IsLarge` and `IsNatural PPoly` for any class `Λ` while
   preserving i.o.-nonemptiness, usefulness, and `P/O(log N)`-constructivity
   (`exists_parityThinned_nonLarge`, instantiated for `TC⁰` in
   `not_NEXP_subset_TC0_iff_exists_useful_nonLarge`).
5. **Sharpness witnesses:**
   * `exists_useful_PPoly_PWithAdvice_linear_unconditional`: hardwiring one Shannon-hard truth
     table per `n ≥ 16` unconditionally yields a `P/poly`-useful, non-large property in
     `PWithAdvice id` (`N` bits of advice), showing why relaxing `O(log N)` advice to linear advice
     trivializes the equivalence [Shannon1949].
   * `not_isUseful_unthinned_evenOdd_singleton`: an even-`false`/odd-`parity` language lies
     outside `AC⁰` [Hastad1986], yet its unthinned singleton property collides with `⊥ ∈ AC⁰` on
     all even lengths and fails `IsUseful AC0`, demonstrating why the thinned diagonal schedule
     `nSeq` is necessary.

## Model and scope notes

* Fixed-depth subclasses of `TC⁰` are intentionally excluded from the exact two-way equivalence:
  hardwiring `evalPrefix C` into depth-`d₀` `TC⁰` circuits for `circuitEvalLanguage` adds one
  constant-gate depth layer (`d₀ + 1`).
* All results use strictly standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `Cslib.Circuits.Boolean.CircuitClassExhaustion`: monotone countable slice exhaustion of a
  nonuniform circuit class.
* `Cslib.Circuits.Boolean.exhaustionTC0`, `Cslib.Circuits.Boolean.exhaustionNC`,
  `Cslib.Circuits.Boolean.exhaustionIUnionNC`, `Cslib.Circuits.Boolean.exhaustionACC0`:
  concrete exhaustions for `TC⁰`, `NCᵏ`, `⋃ k, NC k`, and `ACC⁰`.

## Main results

* `Cslib.Circuits.Boolean.exists_useful_PWithAdvice_one_of_mem_E_notMem`,
  `Cslib.Circuits.Boolean.exists_useful_PWithAdvice_one_of_not_EXP_subset_of_collapse`,
  `Cslib.Circuits.Boolean.not_NEXP_subset_iff_exists_useful_PWithAdvice_log_of_collapse`:
  abstract exhaustion-based Williams constructivity theorems.
* `Cslib.Circuits.Boolean.PPoly_eq_NC_of_P_subset_NC`,
  `Cslib.Circuits.Boolean.PPoly_subset_iUnion_NC_of_P_subset_iUnion_NC`:
  universal circuit-evaluation collapses for `NCᵏ` and `⋃ k, NC k`.
* `Cslib.Circuits.Boolean.not_NEXP_subset_TC0_iff_exists_useful_PWithAdvice_log`,
  `Cslib.Circuits.Boolean.not_NEXP_subset_NC_iff_exists_useful_PWithAdvice_log`,
  `Cslib.Circuits.Boolean.not_NEXP_subset_iUnion_NC_iff_exists_useful_PWithAdvice_log`,
  `Cslib.Circuits.Boolean.not_NEXP_subset_ACC0_iff_exists_useful_PWithAdvice_log`:
  constructivity-usefulness characterizations across the low-depth circuit spine.
* `Cslib.Circuits.Boolean.exists_useful_ACC0_PWithAdvice_log_unconditional`:
  unconditional `P/O(log N)`-constructive useful property against `ACC⁰`.
* `Cslib.Circuits.Boolean.not_NEXP_subset_TC0_iff_exists_useful_nonLarge`:
  original parity-thinning remark (`∃ᶠ n` vs. `∀ᶠ n` in `IsLarge`) instantiated at `TC⁰`.
* `Cslib.Circuits.Boolean.exists_useful_PPoly_PWithAdvice_linear_unconditional`,
  `Cslib.Circuits.Boolean.not_isUseful_unthinned_evenOdd_singleton`:
  advice-budget and diagonal-thinning sharpness witnesses.

## References

* [J. Håstad, *Almost optimal lower bounds for small depth circuits*][Hastad1986]
* [R. Impagliazzo, V. Kabanets, A. Wigderson, *In search of an easy witness: exponential time vs.
  probabilistic polynomial time*][ImpagliazzoKabanetsWigderson2002]
* [C. E. Shannon, *The synthesis of two-terminal switching circuits*][Shannon1949]
* [H. Vollmer, *Introduction to Circuit Complexity*][Vollmer1999]
* [R. R. Williams, *Nonuniform ACC circuit lower bounds*][Williams2014]
* [R. R. Williams, *Natural proofs versus derandomization*][Williams2016]
-/

public section

namespace Cslib.Circuits.Boolean

open Filter Finset MCSP NaturalProof Complexity
open _root_.Turing _root_.Turing.MultiTapeTM ComputableInPolyTime

/-! ### Part 1: Countable Exhaustions & General Williams Reduction -/

/-- A monotone countable slice-complexity exhaustion of a nonuniform circuit class `Λ`:
every language in `Λ` eventually fits in some fixed supply tier `Level d₀`, and any language
eventually fitting in some fixed tier `Level d` belongs to `Λ` (absorbing finite prefixes). -/
structure CircuitClassExhaustion (Λ : Set (Language Bool)) where
  /-- Slice-complexity tier `Level d n ⊆ BooleanFunction n`. -/
  Level : ℕ → ∀ n, Set (BooleanFunction n)
  /-- Monotonicity in the tier index `d`. -/
  mono : ∀ {d₁ d₂ n}, d₁ ≤ d₂ → Level d₁ n ⊆ Level d₂ n
  /-- Every language in `Λ` is eventually contained in some fixed tier `Level d₀`. -/
  covers : ∀ M ∈ Λ, ∃ d₀ N₀ : ℕ, ∀ n, N₀ ≤ n → M.slice n ∈ Level d₀ n
  /-- Any language whose slices eventually lie in some fixed tier belongs to `Λ`. -/
  complete : ∀ L : Language Bool,
    (∃ d N₀ : ℕ, ∀ n, N₀ ≤ n → L.slice n ∈ Level d n) → L ∈ Λ

private theorem exists_ge_notMem_level {Λ : Set (Language Bool)} (E : CircuitClassExhaustion Λ)
    {L : Language Bool} (hL : L ∉ Λ) (d M : ℕ) :
    ∃ n, M ≤ n ∧ L.slice n ∉ E.Level d n := by
  by_contra! hall
  exact hL (E.complete L ⟨d, M, hall⟩)

/-- **Dynamic-demand `P/1`-constructivity from any `E`-language outside an exhaustible class `Λ`**:
selecting a strictly increasing sequence `nSeq d` where `L.slice (nSeq d) ∉ E.Level d (nSeq d)`
yields an infinitely-often nonempty singleton property that is useful against `Λ`, decided in `P/1`,
and unconditionally non-large. -/
theorem exists_useful_PWithAdvice_one_of_mem_E_notMem
    {Λ : Set (Language Bool)} (E : CircuitClassExhaustion Λ)
    {L : Language Bool} (hL_E : (L : Set (List Bool)) ∈ Complexity.E encBits) (hL_not : L ∉ Λ) :
    ∃ C : ∀ n, Set (BooleanFunction n),
      (∃ᶠ n in Filter.atTop, (C n).Nonempty) ∧
      IsUseful Λ C ∧
      (truthTableLanguage C : Set (List Bool)) ∈ Complexity.PWithAdvice (fun _ => 1) ∧
      ¬ IsLarge C := by
  classical
  have hex (d M : ℕ) := exists_ge_notMem_level E hL_not d M
  let nSeq : ℕ → ℕ := Nat.rec
    (Classical.choose (hex 0 0))
    (fun d prev => Classical.choose (hex (d + 1) (prev + 1)))
  have hnSeq_step (d : ℕ) : nSeq d < nSeq (d + 1) :=
    Nat.lt_of_succ_le (Classical.choose_spec (hex (d + 1) (nSeq d + 1))).1
  have hnSeq_mono : StrictMono nSeq := strictMono_nat_of_lt_succ hnSeq_step
  have hnSeq_hard (d : ℕ) : L.slice (nSeq d) ∉ E.Level d (nSeq d) := by
    cases d with
    | zero => exact (Classical.choose_spec (hex 0 0)).2
    | succ d => exact (Classical.choose_spec (hex (d + 1) (nSeq d + 1))).2
  let C : ∀ n, Set (BooleanFunction n) := fun n =>
    {f | (∃ d, n = nSeq d) ∧ f = L.slice n}
  have hne : ∃ᶠ n in atTop, (C n).Nonempty := by
    rw [frequently_atTop]
    intro N
    exact ⟨nSeq N, hnSeq_mono.id_le N, L.slice (nSeq N), ⟨N, rfl⟩, rfl⟩
  have huseful : IsUseful Λ C := by
    intro M hM
    obtain ⟨d₀, N₀, hMcov⟩ := E.covers M hM
    refine (eventually_ge_atTop (max (nSeq d₀) N₀)).mono fun n hn hmem => ?_
    obtain ⟨⟨d, rfl⟩, heq⟩ := hmem
    have hd_ge : d₀ ≤ d := by
      by_contra! hlt
      exact (hnSeq_mono hlt).not_ge ((le_max_left _ _).trans hn)
    have hM_in : M.slice (nSeq d) ∈ E.Level d₀ (nSeq d) :=
      hMcov (nSeq d) ((le_max_right _ _).trans hn)
    have hL_in : L.slice (nSeq d) ∈ E.Level d (nSeq d) :=
      E.mono hd_ge (heq ▸ hM_in)
    exact hnSeq_hard d hL_in
  exact ⟨C, hne, huseful,
    truthTableLanguage_singletonSchedule_mem_PWithAdvice_one hL_E nSeq,
    not_isLarge_singletonSchedule L nSeq⟩

/-- `EXP ⊄ Λ` yields a `P/1`-constructive, non-large useful property for any `PPoly`-collapsing
exhaustible class `Λ` (splitting on `P ⊄ Λ` vs. `P ⊆ Λ`, avoiding any unproved closure of `Λ`
under polynomial-time reductions). -/
theorem exists_useful_PWithAdvice_one_of_not_EXP_subset_of_collapse
    {Λ : Set (Language Bool)} (E : CircuitClassExhaustion Λ)
    (hsub : Λ ⊆ PPoly)
    (hcol : (∀ L : Language Bool, (L : Set (List Bool)) ∈ Complexity.P encBits → L ∈ Λ) →
      PPoly ⊆ Λ)
    (hEXP : ∃ L : Language Bool, (L : Set (List Bool)) ∈ Complexity.EXP encBits ∧ L ∉ Λ) :
    ∃ C : ∀ n, Set (BooleanFunction n),
      (∃ᶠ n in Filter.atTop, (C n).Nonempty) ∧
      IsUseful Λ C ∧
      (truthTableLanguage C : Set (List Bool)) ∈ Complexity.PWithAdvice (fun _ => 1) ∧
      ¬ IsLarge C := by
  by_cases hP : ∀ L : Language Bool, (L : Set (List Bool)) ∈ Complexity.P encBits → L ∈ Λ
  · have hPPoly_sub : PPoly ⊆ Λ := hcol hP
    have hnotEXP_PPoly : ¬ (Complexity.EXP encBits ⊆ PPolyOn encBits) := by
      intro hEXP_sub
      obtain ⟨L, hL_EXP, hL_not⟩ := hEXP
      exact hL_not (hPPoly_sub (mem_PPolyOn_encBits_iff.1 (hEXP_sub hL_EXP)))
    obtain ⟨C, hne, huseful, hcons, hnotLarge⟩ :=
      exists_useful_PWithAdvice_one_of_not_EXP_subset_PPolyOn hnotEXP_PPoly
    exact ⟨C, hne, huseful.anti hsub (fun _ => le_rfl), hcons, hnotLarge⟩
  · push Not at hP
    obtain ⟨L, hL_P, hL_not⟩ := hP
    exact exists_useful_PWithAdvice_one_of_mem_E_notMem E (P_subset_E hL_P) hL_not

/-- **General Williams (2016) constructive-useful equivalence** for any `PPoly`-collapsing
exhaustible class `Λ`: `NEXP ⊄ Λ` iff there exists an i.o.-nonempty `P/O(log N)`-constructive
property useful against `Λ`. -/
theorem not_NEXP_subset_iff_exists_useful_PWithAdvice_log_of_collapse
    {Λ : Set (Language Bool)} (E : CircuitClassExhaustion Λ)
    (hsub : Λ ⊆ PPoly)
    (hcol : (∀ L : Language Bool, (L : Set (List Bool)) ∈ Complexity.P encBits → L ∈ Λ) →
      PPoly ⊆ Λ) :
    (∃ L : Language Bool, (L : Set (List Bool)) ∈ Complexity.NEXP encBits ∧ L ∉ Λ) ↔
      ∃ C : ∀ n, Set (BooleanFunction n),
        (∃ᶠ n in Filter.atTop, (C n).Nonempty) ∧
        IsUseful Λ C ∧
        ∃ c : ℕ, (truthTableLanguage C : Set (List Bool)) ∈
          Complexity.PWithAdvice (fun N => c * (Nat.log 2 N + 1)) := by
  constructor
  · rintro ⟨L, hL_NEXP, hL_not⟩
    by_cases hNP : Complexity.NEXP encBits ⊆ PPolyOn encBits
    · have hnotP : ¬ (∀ M : Language Bool, (M : Set (List Bool)) ∈ Complexity.P encBits → M ∈ Λ) :=
        fun hP => hL_not (hcol hP (mem_PPolyOn_encBits_iff.1 (hNP hL_NEXP)))
      push Not at hnotP
      obtain ⟨M, hM_P, hM_not⟩ := hnotP
      obtain ⟨C, hne, huseful, hcons, -⟩ :=
        exists_useful_PWithAdvice_one_of_mem_E_notMem E (P_subset_E hM_P) hM_not
      exact ⟨C, hne, huseful, 1, PWithAdvice_one_subset_log hcons⟩
    · obtain ⟨C, hne, huseful, c, hcons⟩ :=
        exists_useful_PWithAdvice_log_of_not_NEXP_subset_PPolyOn hNP
      exact ⟨C, hne, huseful.anti hsub (fun _ => le_rfl), c, hcons⟩
  · rintro ⟨C, hne, huseful, c, hcons⟩
    by_contra hAll
    push Not at hAll
    have hP : ∀ L : Language Bool, (L : Set (List Bool)) ∈ Complexity.P encBits → L ∈ Λ :=
      fun L hL => hAll L (EXP_subset_NEXP (E_subset_EXP (P_subset_E hL)))
    have hPPoly_sub : PPoly ⊆ Λ := hcol hP
    have hNP : Complexity.NEXP encBits ⊆ PPolyOn encBits := fun L hL =>
      mem_PPolyOn_encBits_iff.2 (hsub (hAll L hL))
    exact not_NEXP_subset_PPolyOn_of_useful_PWithAdvice_log hne
      (huseful.anti hPPoly_sub (fun _ => le_rfl)) hcons hNP

/-! ### Part 2: Concrete Exhaustions & `P ⊆ Λ → P/poly ⊆ Λ` Collapses -/

private theorem poly_mul_le_pow_add {C_s e_s n : ℕ} (hn : 1 ≤ n) :
    C_s * (n + 1) ^ e_s ≤ (n + 1) ^ (C_s + e_s) := by
  have hC : C_s ≤ (n + 1) ^ C_s :=
    Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega : 2 ≤ n + 1) C_s)
  rw [pow_add]
  exact Nat.mul_le_mul_right ((n + 1) ^ e_s) hC

private theorem exists_deMorganCircuit_of_booleanFunction {n : ℕ} (f : BooleanFunction n) :
    ∃ C : Circuit signature n 1,
      C.Computes interpretation (single f) ∧
      C.depth ≤ 2 ^ n * (2 * n + 3) + 1 ∧
      C.size ≤ 2 ^ n * (2 * n + 3) + 1 := by
  obtain ⟨C, hCc, hCs⟩ := complexity_le_iff.1 (complexity_le_two_pow_mul_add_one f)
  exact ⟨C, hCc, C.depth_le_size.trans hCs, hCs⟩

private theorem exists_extCircuit_of_booleanFunction (g : ∀ k, BooleanFunction k)
    {n : ℕ} (f : BooleanFunction n) :
    ∃ C : Circuit Unbounded.extSignature n 1,
      C.Computes (Unbounded.extInterpretation g) (single f) ∧
      C.depth ≤ 2 ^ n * (2 * n + 3) + 1 ∧
      C.size ≤ 2 ^ n * (2 * n + 3) + 1 := by
  obtain ⟨C, hCc, hCd, hCs⟩ := exists_deMorganCircuit_of_booleanFunction f
  let C1 : Circuit Unbounded.signature n 1 := C.mapOp Unbounded.deMorganToUnbounded
  let C2 : Circuit Unbounded.extSignature n 1 := C1.mapOp Unbounded.toExt
  have hC1 : C1.Computes Unbounded.interpretation (single f) := hCc.mapOp
  have hC2 : C2.Computes (Unbounded.extInterpretation g) (single f) := hC1.mapOp
  refine ⟨C2, hC2, ?_, ?_⟩
  · simpa only [C2, C1, Circuit.depth_mapOp] using hCd
  · simpa only [C2, C1, Circuit.size_mapOp] using hCs

private theorem simulate_modGate_of_dvd {q q' n : ℕ} (hq' : 0 < q') (hdvd : q ∣ q')
    (C : Circuit Unbounded.extSignature n 1) :
    ∃ C' : Circuit Unbounded.extSignature n 1,
      C'.eval (Unbounded.extInterpretation (modGate q')) =
        C.eval (Unbounded.extInterpretation (modGate q)) ∧
      C'.depth ≤ C.depth ∧
      C'.size ≤ C.size := by
  obtain ⟨k, rfl⟩ := hdvd
  have hk : 0 < k := Nat.pos_of_mul_pos_left hq'
  obtain ⟨C', heval, hsz, hdp⟩ := C.exists_simulation_depth_le (fun _ => 1) (fun _ => 1)
    (I := Unbounded.extInterpretation (modGate q))
    (J := Unbounded.extInterpretation (modGate (q * k))) fun op => by
      refine ⟨modMulCircuit k op, computes_modMulCircuit q hk op, ?_, ?_⟩
      · cases op <;> simp [modMulCircuit]
      · cases op <;> simp [modMulCircuit]
  refine ⟨C', heval, ?_, ?_⟩
  · exact hdp.trans
      (by simpa only [one_mul] using C.depthWith_le_mul_depth (b := 1) fun _ => le_rfl)
  · exact hsz.trans (by simpa only [one_mul] using (C.program.cost_const 1).le)

/-- Monotone countable exhaustion of `TC⁰` (`TC0`). -/
def exhaustionTC0 : CircuitClassExhaustion TC0 where
  Level d n := {f : BooleanFunction n |
    ∃ C : Circuit Unbounded.extSignature n 1,
      C.Computes (Unbounded.extInterpretation majority) (single f) ∧
      C.depth ≤ d ∧ C.size ≤ (n + 1) ^ d}
  mono {d₁ d₂ n} hd f := fun ⟨C, hCc, hCd, hCs⟩ =>
    ⟨C, hCc, hCd.trans hd, hCs.trans (Nat.pow_le_pow_right (Nat.succ_pos n) hd)⟩
  covers M hM := by
    obtain ⟨d, s, hs, hC⟩ := ConstDepth.mem_iff.1 hM
    obtain ⟨C_s, e_s, hsle⟩ := polynomiallyBounded_iff_le.1 hs
    refine ⟨max d (C_s + e_s), 1, fun n hn => ?_⟩
    obtain ⟨C, hCc, hCd, hCs⟩ := hC n
    refine ⟨C, hCc, hCd.trans (le_max_left _ _), ?_⟩
    exact hCs.trans ((hsle n).trans ((poly_mul_le_pow_add hn).trans
      (Nat.pow_le_pow_right (Nat.succ_pos n) (le_max_right _ _))))
  complete L := by
    rintro ⟨d, N₀, hL⟩
    let B : ℕ := (Finset.range N₀).sup fun m => 2 ^ m * (2 * m + 3) + 1
    refine ConstDepth.mem_iff.2 ⟨max d B, fun n => B + (n + 1) ^ d, by fun_prop, fun n => ?_⟩
    by_cases hn : N₀ ≤ n
    · obtain ⟨C, hCc, hCd, hCs⟩ := hL n hn
      exact ⟨C, hCc, hCd.trans (le_max_left _ _), hCs.trans (Nat.le_add_left _ _)⟩
    · push Not at hn
      obtain ⟨C, hCc, hCd, hCs⟩ := exists_extCircuit_of_booleanFunction majority (L.slice n)
      have hB : 2 ^ n * (2 * n + 3) + 1 ≤ B :=
        Finset.le_sup (f := fun m => 2 ^ m * (2 * m + 3) + 1) (Finset.mem_range.2 hn)
      exact ⟨C, hCc, (hCd.trans hB).trans (le_max_right _ _),
        (hCs.trans hB).trans (Nat.le_add_right _ _)⟩

/-- Tier characterization of `exhaustionTC0`. -/
theorem mem_exhaustionTC0_level_iff {d n : ℕ} {f : BooleanFunction n} :
    f ∈ exhaustionTC0.Level d n ↔
      ∃ C : Circuit Unbounded.extSignature n 1,
        C.Computes (Unbounded.extInterpretation majority) (single f) ∧
        C.depth ≤ d ∧ C.size ≤ (n + 1) ^ d :=
  Iff.rfl

/-- Monotone countable exhaustion of `NCᵏ` (`NC k`). -/
def exhaustionNC (k : ℕ) : CircuitClassExhaustion (NC k) where
  Level d n := {f : BooleanFunction n |
    ∃ C : Circuit signature n 1,
      C.Computes interpretation (single f) ∧
      C.depth ≤ d * (Nat.log 2 n + 1) ^ k ∧ C.size ≤ (n + 1) ^ d}
  mono {d₁ d₂ n} hd f := fun ⟨C, hCc, hCd, hCs⟩ =>
    ⟨C, hCc, hCd.trans (Nat.mul_le_mul_right _ hd),
      hCs.trans (Nat.pow_le_pow_right (Nat.succ_pos n) hd)⟩
  covers M hM := by
    obtain ⟨c, s, hs, hC⟩ := hM
    obtain ⟨C_s, e_s, hsle⟩ := polynomiallyBounded_iff_le.1 hs
    refine ⟨max c (C_s + e_s), 1, fun n hn => ?_⟩
    obtain ⟨C, hCc, hCd, hCs⟩ := hC n
    refine ⟨C, hCc, hCd.trans (Nat.mul_le_mul_right _ (le_max_left _ _)), ?_⟩
    exact hCs.trans ((hsle n).trans ((poly_mul_le_pow_add hn).trans
      (Nat.pow_le_pow_right (Nat.succ_pos n) (le_max_right _ _))))
  complete L := by
    rintro ⟨d, N₀, hL⟩
    let B : ℕ := (Finset.range N₀).sup fun m => 2 ^ m * (2 * m + 3) + 1
    refine ⟨max d B, fun n => B + (n + 1) ^ d, by fun_prop, fun n => ?_⟩
    by_cases hn : N₀ ≤ n
    · obtain ⟨C, hCc, hCd, hCs⟩ := hL n hn
      exact ⟨C, hCc, hCd.trans (Nat.mul_le_mul_right _ (le_max_left _ _)),
        hCs.trans (Nat.le_add_left _ _)⟩
    · push Not at hn
      obtain ⟨C, hCc, hCd, hCs⟩ := exists_deMorganCircuit_of_booleanFunction (L.slice n)
      have hB : 2 ^ n * (2 * n + 3) + 1 ≤ B :=
        Finset.le_sup (f := fun m => 2 ^ m * (2 * m + 3) + 1) (Finset.mem_range.2 hn)
      have hpow1 : 1 ≤ (Nat.log 2 n + 1) ^ k := Nat.one_le_pow k _ (Nat.succ_pos _)
      have hB_le : B ≤ max d B * (Nat.log 2 n + 1) ^ k :=
        (le_max_right d B).trans (Nat.le_mul_of_pos_right _ hpow1)
      exact ⟨C, hCc, (hCd.trans hB).trans hB_le, (hCs.trans hB).trans (Nat.le_add_right _ _)⟩

/-- Tier characterization of `exhaustionNC k`. -/
theorem mem_exhaustionNC_level_iff {k d n : ℕ} {f : BooleanFunction n} :
    f ∈ (exhaustionNC k).Level d n ↔
      ∃ C : Circuit signature n 1,
        C.Computes interpretation (single f) ∧
        C.depth ≤ d * (Nat.log 2 n + 1) ^ k ∧ C.size ≤ (n + 1) ^ d :=
  Iff.rfl

/-- Monotone countable exhaustion of `NC/poly = ⋃ k, NC k`. -/
def exhaustionIUnionNC : CircuitClassExhaustion (⋃ k, NC k) where
  Level d n := {f : BooleanFunction n |
    ∃ C : Circuit signature n 1,
      C.Computes interpretation (single f) ∧
      C.depth ≤ d * (Nat.log 2 n + 1) ^ d ∧ C.size ≤ (n + 1) ^ d}
  mono {d₁ d₂ n} hd f := fun ⟨C, hCc, hCd, hCs⟩ =>
    ⟨C, hCc,
      hCd.trans (Nat.mul_le_mul hd (Nat.pow_le_pow_right (Nat.succ_pos _) hd)),
      hCs.trans (Nat.pow_le_pow_right (Nat.succ_pos n) hd)⟩
  covers M hM := by
    obtain ⟨k, c, s, hs, hC⟩ := Set.mem_iUnion.1 hM
    obtain ⟨C_s, e_s, hsle⟩ := polynomiallyBounded_iff_le.1 hs
    refine ⟨max k (max c (C_s + e_s)), 1, fun n hn => ?_⟩
    obtain ⟨C, hCc, hCd, hCs⟩ := hC n
    have hk_le : k ≤ max k (max c (C_s + e_s)) := le_max_left _ _
    have hc_le : c ≤ max k (max c (C_s + e_s)) := (le_max_left _ _).trans (le_max_right _ _)
    have hse_le : C_s + e_s ≤ max k (max c (C_s + e_s)) :=
      (le_max_right _ _).trans (le_max_right _ _)
    refine ⟨C, hCc,
      hCd.trans (Nat.mul_le_mul hc_le (Nat.pow_le_pow_right (Nat.succ_pos _) hk_le)), ?_⟩
    exact hCs.trans ((hsle n).trans ((poly_mul_le_pow_add hn).trans
      (Nat.pow_le_pow_right (Nat.succ_pos n) hse_le)))
  complete L := by
    rintro ⟨d, N₀, hL⟩
    refine Set.mem_iUnion.2 ⟨d, ?_⟩
    let B : ℕ := (Finset.range N₀).sup fun m => 2 ^ m * (2 * m + 3) + 1
    refine ⟨max d B, fun n => B + (n + 1) ^ d, by fun_prop, fun n => ?_⟩
    by_cases hn : N₀ ≤ n
    · obtain ⟨C, hCc, hCd, hCs⟩ := hL n hn
      exact ⟨C, hCc, hCd.trans (Nat.mul_le_mul_right _ (le_max_left _ _)),
        hCs.trans (Nat.le_add_left _ _)⟩
    · push Not at hn
      obtain ⟨C, hCc, hCd, hCs⟩ := exists_deMorganCircuit_of_booleanFunction (L.slice n)
      have hB : 2 ^ n * (2 * n + 3) + 1 ≤ B :=
        Finset.le_sup (f := fun m => 2 ^ m * (2 * m + 3) + 1) (Finset.mem_range.2 hn)
      have hpow1 : 1 ≤ (Nat.log 2 n + 1) ^ d := Nat.one_le_pow d _ (Nat.succ_pos _)
      have hB_le : B ≤ max d B * (Nat.log 2 n + 1) ^ d :=
        (le_max_right d B).trans (Nat.le_mul_of_pos_right _ hpow1)
      exact ⟨C, hCc, (hCd.trans hB).trans hB_le, (hCs.trans hB).trans (Nat.le_add_right _ _)⟩

/-- Tier characterization of `exhaustionIUnionNC`. -/
theorem mem_exhaustionIUnionNC_level_iff {d n : ℕ} {f : BooleanFunction n} :
    f ∈ exhaustionIUnionNC.Level d n ↔
      ∃ C : Circuit signature n 1,
        C.Computes interpretation (single f) ∧
        C.depth ≤ d * (Nat.log 2 n + 1) ^ d ∧ C.size ≤ (n + 1) ^ d :=
  Iff.rfl

private def acc0Level (d n : ℕ) : Set (BooleanFunction n) :=
  {f : BooleanFunction n |
    ∃ C : Circuit Unbounded.extSignature n 1,
      C.Computes (Unbounded.extInterpretation (modGate (d + 2).factorial)) (single f) ∧
      C.depth ≤ d ∧ C.size ≤ (n + 1) ^ d}

private theorem acc0Level_mono {d₁ d₂ n : ℕ} (hd : d₁ ≤ d₂) :
    acc0Level d₁ n ⊆ acc0Level d₂ n := fun _ ⟨C, hCc, hCd, hCs⟩ => by
  obtain ⟨C', heval, hdp, hsz⟩ := simulate_modGate_of_dvd (Nat.factorial_pos (d₂ + 2))
    (Nat.factorial_dvd_factorial (by omega : d₁ + 2 ≤ d₂ + 2)) C
  exact ⟨C', fun x => (congrFun heval x).trans (hCc x),
    hdp.trans (hCd.trans hd),
    hsz.trans (hCs.trans (Nat.pow_le_pow_right (Nat.succ_pos n) hd))⟩

private theorem acc0Level_covers (M : Language Bool) (hM : M ∈ ACC0) :
    ∃ d₀ N₀ : ℕ, ∀ n, N₀ ≤ n → M.slice n ∈ acc0Level d₀ n := by
  obtain ⟨q, hq2, hMq⟩ := mem_ACC0_iff.1 hM
  obtain ⟨d, s, hs, hC⟩ := ConstDepth.mem_iff.1 hMq
  obtain ⟨C_s, e_s, hsle⟩ := polynomiallyBounded_iff_le.1 hs
  refine ⟨max q (max d (C_s + e_s)), 1, fun n hn => ?_⟩
  obtain ⟨C, hCc, hCd, hCs⟩ := hC n
  set d₀ := max q (max d (C_s + e_s))
  have hq_dvd : q ∣ (d₀ + 2).factorial :=
    Nat.dvd_factorial (by omega) ((le_max_left q _).trans (by omega : d₀ ≤ d₀ + 2))
  obtain ⟨C', heval, hdp, hsz⟩ :=
    simulate_modGate_of_dvd (Nat.factorial_pos (d₀ + 2)) hq_dvd C
  refine ⟨C', fun x => (congrFun heval x).trans (hCc x),
    hdp.trans (hCd.trans ((le_max_left d _).trans (le_max_right q _))), ?_⟩
  exact hsz.trans (hCs.trans ((hsle n).trans ((poly_mul_le_pow_add hn).trans
    (Nat.pow_le_pow_right (Nat.succ_pos n) ((le_max_right d _).trans (le_max_right q _))))))

private theorem acc0Level_complete (L : Language Bool)
    (h : ∃ d N₀ : ℕ, ∀ n, N₀ ≤ n → L.slice n ∈ acc0Level d n) : L ∈ ACC0 := by
  obtain ⟨d, N₀, hL⟩ := h
  have hfac2 : 2 ≤ (d + 2).factorial :=
    (show 2 ≤ d + 2 by omega).trans (Nat.self_le_factorial (d + 2))
  refine mem_ACC0_iff.2 ⟨(d + 2).factorial, hfac2, ?_⟩
  let B : ℕ := (Finset.range N₀).sup fun m => 2 ^ m * (2 * m + 3) + 1
  refine ConstDepth.mem_iff.2 ⟨max d B, fun n => B + (n + 1) ^ d, by fun_prop, fun n => ?_⟩
  by_cases hn : N₀ ≤ n
  · obtain ⟨C, hCc, hCd, hCs⟩ := hL n hn
    exact ⟨C, hCc, hCd.trans (le_max_left _ _), hCs.trans (Nat.le_add_left _ _)⟩
  · push Not at hn
    obtain ⟨C, hCc, hCd, hCs⟩ :=
      exists_extCircuit_of_booleanFunction (modGate (d + 2).factorial) (L.slice n)
    have hB : 2 ^ n * (2 * n + 3) + 1 ≤ B :=
      Finset.le_sup (f := fun m => 2 ^ m * (2 * m + 3) + 1) (Finset.mem_range.2 hn)
    exact ⟨C, hCc, (hCd.trans hB).trans (le_max_right _ _),
      (hCs.trans hB).trans (Nat.le_add_right _ _)⟩

/-- Monotone countable exhaustion of `ACC⁰` (`ACC0`) using factorial moduli `(d + 2)!`. -/
def exhaustionACC0 : CircuitClassExhaustion ACC0 where
  Level := acc0Level
  mono := acc0Level_mono
  covers := acc0Level_covers
  complete := acc0Level_complete

/-- Tier characterization of `exhaustionACC0`. -/
theorem mem_exhaustionACC0_level_iff {d n : ℕ} {f : BooleanFunction n} :
    f ∈ exhaustionACC0.Level d n ↔
      ∃ C : Circuit Unbounded.extSignature n 1,
        C.Computes (Unbounded.extInterpretation (modGate (d + 2).factorial)) (single f) ∧
        C.depth ≤ d ∧ C.size ≤ (n + 1) ^ d :=
  Iff.rfl

private def hardwireDeMorgan {n : ℕ} (p : List Bool) (U : Circuit signature (p.length + n) 1) :
    Circuit signature n 1 :=
  U.comp ((wordConstCircuit n fun i : Fin p.length => p[i]).append (Circuit.wiring signature id))

private theorem eval_hardwireDeMorgan {n : ℕ} (p : List Bool)
    (U : Circuit signature (p.length + n) 1) (x : BitString n) :
    (hardwireDeMorgan p U).eval interpretation x =
      U.eval interpretation (BitString.ofList (p.length + n) (p ++ List.ofFn x)) := by
  rw [hardwireDeMorgan, Circuit.eval_comp, Circuit.eval_append, eval_wordConstCircuit,
    Circuit.eval_wiring]
  congr 1
  funext k
  simp only [BitString.ofList, Fin.append, Fin.addCases, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (show k.val < (p ++ List.ofFn x).length by simp), Option.getD_some]
  split_ifs with hk
  · simp [List.getElem_append_left hk]
  · simp [List.getElem_append_right (Nat.not_lt.1 hk), Fin.subNat]

private theorem size_hardwireDeMorgan {n : ℕ} (p : List Bool)
    (U : Circuit signature (p.length + n) 1) :
    (hardwireDeMorgan p U).size = U.size + 2 := by
  simp only [hardwireDeMorgan, Circuit.size_comp, Circuit.size_append, size_wordConstCircuit,
    Circuit.size_wiring, add_zero, Nat.add_comm]

private theorem depth_hardwireDeMorgan_le {n : ℕ} (p : List Bool)
    (U : Circuit signature (p.length + n) 1) :
    (hardwireDeMorgan p U).depth ≤ U.depth + 1 := by
  have h1 : (wordConstCircuit n fun i : Fin p.length => p[i]).depth ≤ 1 :=
    depth_wordConstCircuit_le _ _
  have h2 : (Circuit.wiring signature (id : Fin n → Fin n)).depth ≤ 1 := by
    simp only [Circuit.depth_wiring, zero_le]
  exact (Circuit.depth_comp_le _ _).trans
    (Nat.add_le_add_left ((Circuit.depth_append_le _ _).trans (max_le h1 h2)) _)

private theorem hardwireDeMorgan_computes_eval {n : ℕ} (C : Circuit signature n 1)
    (U : Circuit signature ((evalPrefix C).length + n) 1)
    (hUc : U.Computes interpretation
      (single (circuitEvalLanguage.slice ((evalPrefix C).length + n)))) :
    (hardwireDeMorgan (evalPrefix C) U).Computes interpretation (C.eval interpretation) := by
  intro x
  funext o
  rw [Subsingleton.elim o 0, eval_hardwireDeMorgan,
    congrFun (hUc (BitString.ofList _ (evalPrefix C ++ List.ofFn x))) 0]
  simp [single, Language.slice, BitString.ofFn_ofList, mem_circuitEvalLanguage_evalPrefix]

private theorem PPoly_eq_NC_of_circuitEvalLanguage_mem_NC {k₀ : ℕ}
    (hEval : circuitEvalLanguage ∈ NC k₀) :
    PPoly = NC k₀ := by
  obtain ⟨cU, sU, hsU, hU⟩ := hEval
  obtain ⟨cE, dE, hsE⟩ := polynomiallyBounded_iff_le.1 hsU
  have hsub : PPoly ⊆ NC k₀ := by
    intro L hL
    obtain ⟨Cfam, p, hp, hCfam⟩ := mem_PPoly_iff_exists_circuits.1 hL
    let Nbound : ℕ → ℕ := fun n => n + 124 * (p n + 1) * (n + p n + 2)
    have hNpoly : PolynomiallyBounded Nbound := by
      dsimp only [Nbound]
      fun_prop
    obtain ⟨e, he⟩ := PolynomiallyBounded.exists_clog_le_mul_log (s := fun n => Nbound n + 1)
      (by fun_prop)
    refine ⟨cU * (e + 1) ^ k₀ + 1, fun n => cE * (Nbound n + 1) ^ dE + 2, by fun_prop, fun n => ?_⟩
    obtain ⟨hCs, hCc⟩ := hCfam n
    set N := (evalPrefix (Cfam n)).length + n
    obtain ⟨U, hUc, hUd, hUs⟩ := hU N
    have hNle : N ≤ Nbound n := by
      have hpre := length_evalPrefix_le (Cfam n)
      have hlog : Nat.log 2 (n + (Cfam n).size + 1) + 1 ≤ n + p n + 2 :=
        Nat.add_le_add_right ((Nat.log_le_self 2 _).trans (by omega)) 1
      have hmul := Nat.mul_le_mul (Nat.mul_le_mul_left 124 (Nat.add_le_add_right hCs 1)) hlog
      dsimp only [N, Nbound]
      omega
    refine ⟨hardwireDeMorgan (evalPrefix (Cfam n)) U,
      fun x => (hardwireDeMorgan_computes_eval (Cfam n) U hUc x).trans (hCc x), ?_, ?_⟩
    · have hlogN : Nat.log 2 N + 1 ≤ (e + 1) * (Nat.log 2 n + 1) := by
        have h1 : Nat.log 2 N ≤ Nat.clog 2 (Nbound n + 1) :=
          (Nat.log_mono_right hNle).trans
            ((Nat.log_le_clog 2 _).trans (Nat.clog_mono_right 2 (Nat.le_succ _)))
        have h2 := h1.trans (he n)
        have h3 : 1 ≤ Nat.log 2 n + 1 := Nat.succ_pos _
        nlinarith
      have hpow : (Nat.log 2 N + 1) ^ k₀ ≤ (e + 1) ^ k₀ * (Nat.log 2 n + 1) ^ k₀ := by
        rw [← Nat.mul_pow]
        exact Nat.pow_le_pow_left hlogN k₀
      have hbase : 1 ≤ (Nat.log 2 n + 1) ^ k₀ := Nat.one_le_pow k₀ _ (Nat.succ_pos _)
      calc (hardwireDeMorgan (evalPrefix (Cfam n)) U).depth
          ≤ U.depth + 1 := depth_hardwireDeMorgan_le _ _
        _ ≤ cU * (Nat.log 2 N + 1) ^ k₀ + 1 := Nat.add_le_add_right hUd 1
        _ ≤ cU * ((e + 1) ^ k₀ * (Nat.log 2 n + 1) ^ k₀) + (Nat.log 2 n + 1) ^ k₀ :=
            Nat.add_le_add (Nat.mul_le_mul_left cU hpow) hbase
        _ = (cU * (e + 1) ^ k₀ + 1) * (Nat.log 2 n + 1) ^ k₀ := by ring
    · rw [size_hardwireDeMorgan]
      exact Nat.add_le_add_right ((hUs.trans (hsE N)).trans
        (Nat.mul_le_mul_left cE (Nat.pow_le_pow_left (Nat.add_le_add_right hNle 1) dE))) 2
  exact hsub.antisymm (NC_subset_PPoly k₀)

/-- If `P ⊆ NC k`, then `PPoly = NC k`. -/
theorem PPoly_eq_NC_of_P_subset_NC {k : ℕ}
    (hP : ∀ L : Language Bool, (L : Set (List Bool)) ∈ Complexity.P encBits → L ∈ NC k) :
    PPoly = NC k :=
  PPoly_eq_NC_of_circuitEvalLanguage_mem_NC
    (hP circuitEvalLanguage circuitEvalLanguage_mem_P)

/-- If `P ⊆ ⋃ k, NC k`, then `PPoly ⊆ ⋃ k, NC k`. -/
theorem PPoly_subset_iUnion_NC_of_P_subset_iUnion_NC
    (hP : ∀ L : Language Bool, (L : Set (List Bool)) ∈ Complexity.P encBits → L ∈ ⋃ k, NC k) :
    PPoly ⊆ ⋃ k, NC k := by
  obtain ⟨k₀, hk₀⟩ := Set.mem_iUnion.1 (hP circuitEvalLanguage circuitEvalLanguage_mem_P)
  exact (PPoly_eq_NC_of_circuitEvalLanguage_mem_NC hk₀).le.trans (Set.subset_iUnion NC k₀)

private theorem PPoly_subset_TC0_of_P_subset_TC0
    (hP : ∀ L : Language Bool, (L : Set (List Bool)) ∈ Complexity.P encBits → L ∈ TC0) :
    PPoly ⊆ TC0 := by
  obtain ⟨d₀, sE, hsE, hU⟩ :=
    ConstDepth.mem_iff.1 (hP circuitEvalLanguage circuitEvalLanguage_mem_P)
  obtain ⟨cE, kE, hsE_le⟩ := polynomiallyBounded_iff_le.1 hsE
  intro L hL
  obtain ⟨Cfam, p, hp, hCfam⟩ := mem_PPoly_iff_exists_circuits.1 hL
  refine ConstDepth.mem_iff.2
    ⟨d₀ + 1, fun n => cE * (n + 124 * (p n + 1) * (n + p n + 2) + 1) ^ kE + 2, by fun_prop,
      fun n => ?_⟩
  obtain ⟨hCs, hCc⟩ := hCfam n
  set N := (evalPrefix (Cfam n)).length + n
  obtain ⟨U, hUc, hUd, hUs⟩ := hU N
  refine ⟨hardwirePrefix Unbounded.toExt (evalPrefix (Cfam n)) U, fun x => ?_,
    (depth_hardwirePrefix_le _ _ U).trans (Nat.add_le_add_right hUd 1), ?_⟩
  · funext o
    rw [Subsingleton.elim o 0, eval_hardwirePrefix,
      congrFun (hUc (BitString.ofList _ (evalPrefix (Cfam n) ++ List.ofFn x))) 0]
    have hlen : (evalPrefix (Cfam n) ++ List.ofFn x).length = N := by simp [N]
    rw [Bool.eq_iff_iff, single_apply, Language.slice_eq_true_iff, BitString.ofFn_ofList hlen,
      mem_circuitEvalLanguage_evalPrefix, congrFun (hCc x) 0, single_apply]
  · have hNle : N ≤ n + 124 * (p n + 1) * (n + p n + 2) := by
      have hpre := length_evalPrefix_le (Cfam n)
      have hlog : Nat.log 2 (n + (Cfam n).size + 1) + 1 ≤ n + p n + 2 :=
        Nat.add_le_add_right ((Nat.log_le_self 2 _).trans (by omega)) 1
      have hmul := Nat.mul_le_mul (Nat.mul_le_mul_left 124 (Nat.add_le_add_right hCs 1)) hlog
      dsimp only [N]
      omega
    rw [size_hardwirePrefix]
    exact Nat.add_le_add_right ((hUs.trans (hsE_le N)).trans
      (Nat.mul_le_mul_left cE (Nat.pow_le_pow_left (Nat.add_le_add_right hNle 1) kE))) 2

private theorem PPoly_subset_ACC0_of_P_subset_ACC0
    (hP : ∀ L : Language Bool, (L : Set (List Bool)) ∈ Complexity.P encBits → L ∈ ACC0) :
    PPoly ⊆ ACC0 := by
  obtain ⟨d, m, hm, hPP⟩ := exists_uniform_depth_ACC0_of_P_subset_ACC0 hP
  intro L hL
  obtain ⟨s, hs, hC⟩ := hPP L hL
  exact mem_ACC0_iff.2 ⟨m, hm, ConstDepth.mem_iff.2 ⟨d, s, hs, hC⟩⟩

/-! ### Part 3: Low-Depth Spine Equivalences -/

/-- **Williams (2016) constructive-useful equivalence for `TC⁰`**: `NEXP ⊄ TC⁰` iff there exists an
i.o.-nonempty `P/O(log N)`-constructive property useful against `TC⁰` [Williams2016]. -/
theorem not_NEXP_subset_TC0_iff_exists_useful_PWithAdvice_log :
    (∃ L : Language Bool, (L : Set (List Bool)) ∈ Complexity.NEXP encBits ∧ L ∉ TC0) ↔
      ∃ C : ∀ n, Set (BooleanFunction n),
        (∃ᶠ n in Filter.atTop, (C n).Nonempty) ∧
        IsUseful TC0 C ∧
        ∃ c : ℕ, (truthTableLanguage C : Set (List Bool)) ∈
          Complexity.PWithAdvice (fun N => c * (Nat.log 2 N + 1)) :=
  not_NEXP_subset_iff_exists_useful_PWithAdvice_log_of_collapse
    exhaustionTC0 (TC0_subset_NC_one.trans (NC_subset_PPoly 1)) PPoly_subset_TC0_of_P_subset_TC0

/-- **Williams (2016) constructive-useful equivalence for `NCᵏ`** (all `k : ℕ`). -/
theorem not_NEXP_subset_NC_iff_exists_useful_PWithAdvice_log (k : ℕ) :
    (∃ L : Language Bool, (L : Set (List Bool)) ∈ Complexity.NEXP encBits ∧ L ∉ NC k) ↔
      ∃ C : ∀ n, Set (BooleanFunction n),
        (∃ᶠ n in Filter.atTop, (C n).Nonempty) ∧
        IsUseful (NC k) C ∧
        ∃ c : ℕ, (truthTableLanguage C : Set (List Bool)) ∈
          Complexity.PWithAdvice (fun N => c * (Nat.log 2 N + 1)) :=
  not_NEXP_subset_iff_exists_useful_PWithAdvice_log_of_collapse
    (exhaustionNC k) (NC_subset_PPoly k) fun hP => (PPoly_eq_NC_of_P_subset_NC hP).le

/-- **Williams (2016) constructive-useful equivalence for `NC/poly = ⋃ k, NC k`**. -/
theorem not_NEXP_subset_iUnion_NC_iff_exists_useful_PWithAdvice_log :
    (∃ L : Language Bool, (L : Set (List Bool)) ∈ Complexity.NEXP encBits ∧ L ∉ ⋃ k, NC k) ↔
      ∃ C : ∀ n, Set (BooleanFunction n),
        (∃ᶠ n in Filter.atTop, (C n).Nonempty) ∧
        IsUseful (⋃ k, NC k) C ∧
        ∃ c : ℕ, (truthTableLanguage C : Set (List Bool)) ∈
          Complexity.PWithAdvice (fun N => c * (Nat.log 2 N + 1)) :=
  not_NEXP_subset_iff_exists_useful_PWithAdvice_log_of_collapse
    exhaustionIUnionNC (Set.iUnion_subset NC_subset_PPoly)
    PPoly_subset_iUnion_NC_of_P_subset_iUnion_NC

/-- **Williams (2016) constructive-useful equivalence for `ACC⁰`**. -/
theorem not_NEXP_subset_ACC0_iff_exists_useful_PWithAdvice_log :
    (∃ L : Language Bool, (L : Set (List Bool)) ∈ Complexity.NEXP encBits ∧ L ∉ ACC0) ↔
      ∃ C : ∀ n, Set (BooleanFunction n),
        (∃ᶠ n in Filter.atTop, (C n).Nonempty) ∧
        IsUseful ACC0 C ∧
        ∃ c : ℕ, (truthTableLanguage C : Set (List Bool)) ∈
          Complexity.PWithAdvice (fun N => c * (Nat.log 2 N + 1)) :=
  not_NEXP_subset_iff_exists_useful_PWithAdvice_log_of_collapse
    exhaustionACC0 ACC0_subset_PPoly PPoly_subset_ACC0_of_P_subset_ACC0

/-! ### Part 4: Unconditional `ACC⁰` Witness & Unconditional `TC⁰` Non-Largeness Equivalence -/

/-- **Unconditional non-vacuity on `ACC⁰`** (zero complexity assumptions): combining
`SymAnd.not_forall_NEXP_mem_ACC0` [Williams2014] with
`not_NEXP_subset_ACC0_iff_exists_useful_PWithAdvice_log` yields an unconditional i.o.-nonempty
`P/O(log N)`-constructive property useful against `ACC⁰`. -/
theorem exists_useful_ACC0_PWithAdvice_log_unconditional :
    ∃ C : ∀ n, Set (BooleanFunction n),
      (∃ᶠ n in Filter.atTop, (C n).Nonempty) ∧
      IsUseful ACC0 C ∧
      ∃ c : ℕ, (truthTableLanguage C : Set (List Bool)) ∈
        Complexity.PWithAdvice (fun N => c * (Nat.log 2 N + 1)) :=
  not_NEXP_subset_ACC0_iff_exists_useful_PWithAdvice_log.1
    (by have h := SymAnd.not_forall_NEXP_mem_ACC0; push Not at h; exact h)

private theorem exists_parityThinned_nonLarge
    {Λ : Set (Language Bool)} {C : ∀ n, Set (BooleanFunction n)}
    (hne : ∃ᶠ n in Filter.atTop, (C n).Nonempty)
    (huseful : IsUseful Λ C)
    {c : ℕ}
    (hcons : (truthTableLanguage C : Set (List Bool)) ∈
      Complexity.PWithAdvice (fun N => c * (Nat.log 2 N + 1))) :
    ∃ C' : ∀ n, Set (BooleanFunction n),
      (∃ᶠ n in Filter.atTop, (C' n).Nonempty) ∧
      IsUseful Λ C' ∧
      (truthTableLanguage C' : Set (List Bool)) ∈
        Complexity.PWithAdvice (fun N => c * (Nat.log 2 N + 1)) ∧
      ¬ IsLarge C' ∧
      ¬ IsNatural PPoly C' := by
  have hb_exists : ∃ b < 2, ∃ᶠ n in atTop, n % 2 = b ∧ (C n).Nonempty := by
    by_contra! hnone
    have h0 : ∀ᶠ n in atTop, n % 2 = 0 → C n = ∅ := hnone 0 (by omega)
    have h1 : ∀ᶠ n in atTop, n % 2 = 1 → C n = ∅ := hnone 1 (by omega)
    have hno : ∀ᶠ n in atTop, ¬ (C n).Nonempty :=
      (h0.and h1).mono fun n ⟨hn0, hn1⟩ hne_n => by
        rcases Nat.mod_two_eq_zero_or_one n with h | h
        · exact hne_n.ne_empty (hn0 h)
        · exact hne_n.ne_empty (hn1 h)
    exact hne hno
  obtain ⟨b, hb2, hb_freq⟩ := hb_exists
  let C' : ∀ n, Set (BooleanFunction n) := fun n => if n % 2 = b then C n else ∅
  have hne' : ∃ᶠ n in atTop, (C' n).Nonempty :=
    hb_freq.mono fun n ⟨hmod, hne_n⟩ => by simpa only [C', hmod, ↓reduceIte] using hne_n
  have hsub' (n : ℕ) : C' n ⊆ C n := by
    dsimp only [C']
    split_ifs
    · exact subset_rfl
    · exact Set.empty_subset _
  have huseful' : IsUseful Λ C' := huseful.anti le_rfl hsub'
  have hnotLarge' : ¬ IsLarge C' := by
    rintro ⟨k, hk⟩
    obtain ⟨N, hN⟩ := eventually_atTop.1 hk
    let n := 2 * N + (1 - b)
    have hmod : n % 2 ≠ b := by omega
    have hle := hN n (by omega)
    have hC'_empty : C' n = ∅ := ite_eq_right hmod
    rw [hC'_empty, Set.ncard_empty, Nat.mul_zero] at hle
    exact (Nat.two_pow_pos (2 ^ n)).not_ge hle
  have hnotNat' : ¬ IsNatural PPoly C' := fun ⟨D, hDC, hlarge, _⟩ =>
    hnotLarge' (hlarge.mono hDC)
  obtain ⟨adv, hadv_len, A, ⟨v, hv, hvA⟩, hmem⟩ := hcons
  let v' : List Bool × List Bool → Bool := fun p =>
    v p && decide (Nat.log 2 p.2.length % 2 = b)
  have hv'_pt : ComputableInPolyTime v' (encProd encBits encBits) encBool := by
    let encP := encProd encBits encBits
    have hTlen : ComputableInPolyTime (fun p : List Bool × List Bool => p.2.length)
        encP encUnary :=
      length_bits.comp (snd encBits encBits)
    have hm : ComputableInPolyTime (fun p : List Bool × List Bool => Nat.log 2 p.2.length)
        encP encUnary :=
      binary_log_two.comp (unary_to_binary.comp hTlen)
    have hmod : ComputableInPolyTime
        (fun p : List Bool × List Bool => Nat.log 2 p.2.length % 2) encP encUnary :=
      unary_mod' hm (const 2)
    have hpar : ComputableInPolyTime
        (fun p : List Bool × List Bool => decide (Nat.log 2 p.2.length % 2 = b))
        encP encBool :=
      decide_eq' hmod (const b)
    exact bool_and' hv hpar
  have hcons' : (truthTableLanguage C' : Set (List Bool)) ∈
      Complexity.PWithAdvice (fun N => c * (Nat.log 2 N + 1)) := by
    refine ⟨adv, hadv_len, {p | v' p = true}, ⟨v', hv'_pt, fun _ => Iff.rfl⟩, fun T => ?_⟩
    change T ∈ truthTableLanguage C' ↔ v' (adv T.length, T) = true
    simp only [v', Bool.and_eq_true, decide_eq_true_eq, ← hvA, ← hmem T]
    constructor
    · rintro ⟨n, hlen, hf⟩
      dsimp only [C'] at hf
      split_ifs at hf with hmod
      · exact ⟨⟨n, hlen, hf⟩, by rw [hlen, Nat.log_pow one_lt_two]; exact hmod⟩
      · exact False.elim hf
    · rintro ⟨⟨n, hlen, hf⟩, hlog_mod⟩
      have hmod : n % 2 = b := by
        rwa [hlen, Nat.log_pow one_lt_two] at hlog_mod
      refine ⟨n, hlen, ?_⟩
      dsimp only [C']
      rwa [ite_eq_left hmod]
  exact ⟨C', hne', huseful', hcons', hnotLarge', hnotNat'⟩

/-- **Parity-thinning non-largeness remark** (original observation on `∃ᶠ n` nonemptiness vs.
`∀ᶠ n` density in `IsLarge`, instantiated at `TC⁰`): `NEXP ⊄ TC⁰` holds if and only if there exists
an i.o.-nonempty `P/O(log N)`-constructive property useful against `TC⁰` that fails `IsLarge` and
`IsNatural PPoly`. This uses no cryptographic assumptions or `TC⁰`-specific facts: parity thinning
(`exists_parityThinned_nonLarge`, zeroing out one parity of `n`, tested in `P` via
`Nat.log 2 T.length % 2 = b`) applies uniformly to any circuit class `Λ`. -/
theorem not_NEXP_subset_TC0_iff_exists_useful_nonLarge :
    (∃ L : Language Bool, (L : Set (List Bool)) ∈ Complexity.NEXP encBits ∧ L ∉ TC0) ↔
      ∃ C : ∀ n, Set (BooleanFunction n),
        (∃ᶠ n in Filter.atTop, (C n).Nonempty) ∧
        IsUseful TC0 C ∧
        (∃ c : ℕ, (truthTableLanguage C : Set (List Bool)) ∈
          Complexity.PWithAdvice (fun N => c * (Nat.log 2 N + 1))) ∧
        ¬ IsLarge C ∧
        ¬ IsNatural PPoly C := by
  constructor
  · intro hNEXP
    obtain ⟨C, hne, huseful, c, hcons⟩ :=
      not_NEXP_subset_TC0_iff_exists_useful_PWithAdvice_log.1 hNEXP
    obtain ⟨C', hne', huseful', hcons', hnotLarge', hnotNat'⟩ :=
      exists_parityThinned_nonLarge hne huseful hcons
    exact ⟨C', hne', huseful', ⟨c, hcons'⟩, hnotLarge', hnotNat'⟩
  · rintro ⟨C, hne, huseful, hc, -, -⟩
    exact not_NEXP_subset_TC0_iff_exists_useful_PWithAdvice_log.2 ⟨C, hne, huseful, hc⟩

/-! ### Part 5: Quantitative Sharpness Witnesses & Barriers -/

/-- **Advice sharpness (`O(log N)` cannot be relaxed to `N`)** [Shannon1949]: unconditionally,
hardwiring one Shannon-hard truth table per `n ≥ 16` yields an eventually-nonempty, non-large,
`P/poly`-useful (hence `TC⁰`/`NC¹`/`ACC⁰`-useful) property in `PWithAdvice id` (`N` bits of
advice), showing why Williams's `O(log N)` advice ceiling is tight against `P/poly`. -/
theorem exists_useful_PPoly_PWithAdvice_linear_unconditional :
    ∃ C : ∀ n, Set (BooleanFunction n),
      (∀ᶠ n in Filter.atTop, (C n).Nonempty) ∧
      IsUseful PPoly C ∧
      (truthTableLanguage C : Set (List Bool)) ∈ Complexity.PWithAdvice id ∧
      ¬ IsLarge C := by
  classical
  have hex_hard (n : ℕ) (hn : 16 ≤ n) :
      ∃ f : BooleanFunction n, 2 ^ n / (5 * n) < complexity interpretation (single f) := by
    have hcard := two_pow_two_pow_le_two_mul_ncard_setOf_lt_complexity hn
    have hne : ({f : BooleanFunction n |
        2 ^ n / (5 * n) < complexity interpretation (single f)} :
          Set (BooleanFunction n)).ncard ≠ 0 := by
      have hpos : 0 < 2 ^ 2 ^ n := Nat.two_pow_pos _
      omega
    exact Set.nonempty_of_ncard_ne_zero hne
  let fHard (n : ℕ) : BooleanFunction n :=
    if hn : 16 ≤ n then Classical.choose (hex_hard n hn) else fun _ => false
  have hfHard (n : ℕ) (hn : 16 ≤ n) :
      2 ^ n / (5 * n) < complexity interpretation (single (fHard n)) := by
    dsimp only [fHard]
    rw [dite_eq_left hn]
    exact Classical.choose_spec (hex_hard n hn)
  let C : ∀ n, Set (BooleanFunction n) := fun n =>
    if 16 ≤ n then {fHard n} else ∅
  have hne : ∀ᶠ n in atTop, (C n).Nonempty :=
    (eventually_ge_atTop 16).mono fun n hn => by
      dsimp only [C]
      rw [ite_eq_left hn]
      exact Set.singleton_nonempty _
  have huseful : IsUseful PPoly C :=
    isUseful_PPoly_setOf_lt_complexity.anti le_rfl fun n f hf => by
      dsimp only [C] at hf
      split_ifs at hf with hn
      · rw [Set.mem_singleton_iff] at hf
        exact hf ▸ hfHard n hn
      · exact False.elim hf
  have hnotLarge : ¬ IsLarge C := not_isLarge_of_ncard_le_one fun n => by
    dsimp only [C]
    split_ifs with hn
    · rw [Set.ncard_singleton]
    · rw [Set.ncard_empty]
      exact Nat.zero_le 1
  let adv : ℕ → List Bool := fun N =>
    if h : ∃ n, 16 ≤ n ∧ N = 2 ^ n then
      List.ofFn (MCSP.truthTable h.choose (fHard h.choose))
    else List.replicate N false
  have hadv_len (N : ℕ) : (adv N).length = id N := by
    dsimp only [adv, id]
    split_ifs with h
    · rw [List.length_ofFn, ← h.choose_spec.2]
    · exact List.length_replicate
  let decider : List Bool × List Bool → Bool := fun p =>
    let m := Nat.log 2 p.2.length
    decide (16 ≤ m) && decide (p.2.length = 2 ^ m) && decide (p.1 = p.2)
  have hdec_pt : ComputableInPolyTime decider (encProd encBits encBits) encBool := by
    let encP := encProd encBits encBits
    have hfst : ComputableInPolyTime (fun p : List Bool × List Bool => p.1) encP encBits :=
      fst encBits encBits
    have hsnd : ComputableInPolyTime (fun p : List Bool × List Bool => p.2) encP encBits :=
      snd encBits encBits
    have hTlen : ComputableInPolyTime (fun p : List Bool × List Bool => p.2.length) encP encUnary :=
      length_bits.comp hsnd
    have hm : ComputableInPolyTime (fun p : List Bool × List Bool => Nat.log 2 p.2.length)
        encP encUnary :=
      binary_log_two.comp (unary_to_binary.comp hTlen)
    have hc1 : ComputableInPolyTime
        (fun p : List Bool × List Bool => decide (16 ≤ Nat.log 2 p.2.length))
        encP encBool :=
      binary_le' (const 16) (unary_to_binary.comp hm)
    have hc2 : ComputableInPolyTime
        (fun p : List Bool × List Bool => decide (p.2.length = 2 ^ Nat.log 2 p.2.length))
        encP encBool :=
      decide_eq' (unary_to_binary.comp hTlen) (binary_two_pow.comp hm)
    have hc3 : ComputableInPolyTime (fun p : List Bool × List Bool => decide (p.1 = p.2))
        encP encBool :=
      decide_eq' hfst hsnd
    unfold decider
    exact bool_and' (bool_and' hc1 hc2) hc3
  have hcons : (truthTableLanguage C : Set (List Bool)) ∈ Complexity.PWithAdvice id := by
    refine ⟨adv, hadv_len, {p | decider p = true}, ⟨decider, hdec_pt, fun _ => Iff.rfl⟩,
      fun T => ?_⟩
    change T ∈ truthTableLanguage C ↔ decider (adv T.length, T) = true
    simp only [decider, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨n, hlen, hf⟩
      dsimp only [C] at hf
      split_ifs at hf with hn
      · rw [Set.mem_singleton_iff] at hf
        have hlog : Nat.log 2 T.length = n := by rw [hlen, Nat.log_pow one_lt_two]
        have hex : ∃ n', 16 ≤ n' ∧ T.length = 2 ^ n' := ⟨n, hn, hlen⟩
        have hch : hex.choose = n :=
          Nat.pow_right_injective le_rfl (hex.choose_spec.2.symm.trans hlen)
        have hadv_eq : adv T.length = List.ofFn (MCSP.truthTable n (fHard n)) := by
          dsimp only [adv]
          rw [dite_eq_left hex, hch]
        have hofT : List.ofFn (MCSP.truthTable n (fHard n)) = T := by
          rw [← hf]
          refine List.ext_getElem (by simp only [List.length_ofFn, hlen]) fun i h₁ h₂ => ?_
          simp only [List.getElem_ofFn, Equiv.apply_symm_apply]
        exact ⟨⟨hlog ▸ hn, by rw [hlog, hlen]⟩, hadv_eq.trans hofT⟩
      · exact False.elim hf
    · rintro ⟨⟨hm16, hlen⟩, hadv_eq⟩
      set m := Nat.log 2 T.length
      have hex : ∃ n', 16 ≤ n' ∧ T.length = 2 ^ n' := ⟨m, hm16, hlen⟩
      have hch : hex.choose = m :=
        Nat.pow_right_injective le_rfl (hex.choose_spec.2.symm.trans hlen)
      have hT_eq : T = List.ofFn (MCSP.truthTable m (fHard m)) := by
        rw [← hadv_eq]
        dsimp only [adv]
        rw [dite_eq_left hex, hch]
      rw [hT_eq, ofFn_mem_truthTableLanguage, Equiv.symm_apply_apply]
      dsimp only [C]
      rw [ite_eq_left hm16]
      exact Set.mem_singleton _
  exact ⟨C, hne, huseful, hcons, hnotLarge⟩

/-- **Dynamic-demand thinning sharpness**: the unthinned singleton property `{L_eo.slice n}` of
an even-`false`/odd-`parity` language `L_eo` is nonempty for all `n`, yet `L_eo ∉ AC⁰`
[Hastad1986] while `{L_eo.slice n}` collides with `⊥ ∈ AC⁰` on all even lengths and therefore
fails `IsUseful AC0`, showing why thinning to a diagonalized schedule `nSeq` is necessary. -/
theorem not_isUseful_unthinned_evenOdd_singleton :
    ∃ L : Language Bool,
      L ∉ AC0 ∧
      (∀ n, ({L.slice n} : Set (BooleanFunction n)).Nonempty) ∧
      ¬ IsUseful AC0 (fun n => {L.slice n}) := by
  let L_eo : Language Bool :=
    Language.ofSlices fun n => if n % 2 = 0 then fun _ => false else parity n
  have hnot_AC0 : L_eo ∉ AC0 := by
    intro hmem
    let ρ : ∀ n, Fin (2 * n + 1) → Fin n ⊕ Bool := fun n j =>
      if hj : j.val < n then .inl ⟨j.val, hj⟩ else .inr false
    have hpar_mem : Language.ofSlices parity ∈ AC0 := by
      refine ConstDepth.of_substitute (Signature.Hom.id _)
        (N := fun n => 2 * n + 1) (by fun_prop) ρ (fun n x => ?_) hmem
      have hodd : (2 * n + 1) % 2 ≠ 0 := by omega
      simp only [L_eo, Language.slice_ofSlices, hodd, ↓reduceIte, parity, parityOn_eq_sum]
      let f : Fin n → Fin (2 * n + 1) := Fin.castLE (by omega)
      have hf_inj : Function.Injective f := Fin.castLE_injective (by omega)
      have hsub_univ : Finset.univ.image f ⊆ (Finset.univ : Finset (Fin (2 * n + 1))) :=
        Finset.subset_univ _
      rw [← Finset.sum_subset hsub_univ fun j _ hj => ?_,
        Finset.sum_image fun a _ b _ h => hf_inj h]
      · refine Finset.sum_congr rfl fun i _ => ?_
        simp only [f, substitute, ρ, Fin.val_castLE, i.isLt, ↓reduceDIte, Sum.elim_inl, Fin.eta]
      · have hjge : ¬ j.val < n := fun hlt =>
          hj (Finset.mem_image.2 ⟨⟨j.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        simp only [substitute, ρ, hjge, ↓reduceDIte, Sum.elim_inr, id_eq]
        rfl
    exact parity_notMem_AC0 hpar_mem
  have hnot_useful : ¬ IsUseful AC0 (fun n => {L_eo.slice n}) := by
    intro huseful
    have hbot : (⊥ : Language Bool) ∈ AC0 := ConstDepth.bot_mem (Signature.Hom.id _)
    obtain ⟨N, hN⟩ := eventually_atTop.1 (huseful ⊥ hbot)
    have heven : (2 * N) % 2 = 0 := by omega
    have hslice : (⊥ : Language Bool).slice (2 * N) = L_eo.slice (2 * N) := by
      funext x
      simp only [L_eo, Language.slice_ofSlices, heven, ↓reduceIte]
      exact Bool.eq_false_iff.2 fun h => (Language.slice_eq_true_iff.1 h)
    exact hN (2 * N) (by omega) (Set.mem_singleton_iff.2 hslice)
  exact ⟨L_eo, hnot_AC0, fun n => Set.singleton_nonempty _, hnot_useful⟩

end Cslib.Circuits.Boolean
