/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.ResourceAllocation.SSVCG
import CslibFrontier.Foundations.Data.Finset.ApplyUpdate
import CslibFrontier.Tactic.RealLog
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Compact

/-!
# Direct-revelation VCG mechanisms for divisible resource allocation and price discrimination

In Section 21.4.1 of [Johari2007] (pp. 559–560), users sharing an infinitely divisible resource of
capacity `C > 0` declare entire utility functions `Ũ_r : [0, ∞) → ℝ` (`Ũ_r ∈ U`, Assumption 1).
A direct-revelation **Groves mechanism** (`DivisibleGrovesMechanism`) selects an allocation
`d(Ũ) ∈ argmax_{d ∈ X} ∑_r Ũ_r(d_r)` over the feasible simplex `X = {d ≥ 0 : ∑_r d_r ≤ C}`
([Johari2007], Eq. (21.39), p. 560) and charges user `r` the payment
`t_r(Ũ) = h_r(Ũ_{-r}) - ∑_{s ≠ r} Ũ_s(d_s(Ũ))` ([Johari2007], Eq. (21.40), p. 560).
The canonical **Clarke-pivot divisible VCG mechanism** (`divisibleVCG`) sets
`h_r(Ũ_{-r}) = sup_{x ∈ X} ∑_{s ≠ r} Ũ_s(x_s)`.

This module operates directly on univariate utility reports `ι → ℝ → ℝ` over the continuous
feasible simplex of `KellyGame` (matching `SSVCGMechanism` and avoiding finite-outcome restrictions
of `Cslib.GameTheory.Mechanism.vcg`). It establishes:

* **DSIC, efficiency, nonnegativity, and individual rationality** ([Johari2007], §21.4.1,
  pp. 559–560): every welfare-maximizing `DivisibleGrovesMechanism` with report-independent pivots
  is dominant-strategy incentive compatible (`DivisibleGrovesMechanism.isDSICOn`); in particular,
  `divisibleVCG` is welfare-maximizing (`divisibleVCG_allocation_isSocialOptimum`), DSIC on
  continuous utilities (`divisibleVCG_isDSICOn_continuousOn`), charges nonnegative payments
  (`divisibleVCG_payment_nonneg`), and guarantees each truthful user payoff at least `U_i(0)`
  (`divisibleVCG_payoff_ge_zero_utility`).
* **Distinct per-unit prices in VCG and SSVCG** ([Johari2007], §21.4.1, p. 560 and Exercise 21.3,
  p. 568): on a concrete two-user strictly concave admissible instance (`C = 3`,
  `U_0(x) = 3 log (1 + x)`, `U_1(x) = 2 log (1 + x)`), the unique social optimum is `d = ![2, 1]`,
  yet Clarke-pivot VCG charges `t_0 = 2 log 2` and `t_1 = 3 log (4 / 3)`, giving strictly distinct
  per-unit prices `t_0 / d_0 = log 2 < 3 log (4 / 3) = t_1 / d_1`
  (`exists_divisibleVCG_ne_perUnitPrice`, with the matching SSVCG witness
  `exists_ssvcg_ne_perUnitPrice`).
* **Non-existence of dominant strategies in SSVCG** ([Johari2007], §21.4.2, p. 564): contrasting
  with direct-revelation VCG, scalar-strategy VCG mechanisms do not admit dominant strategy
  equilibria in general (`exists_ssvcg_no_dominant_strategy`, exhibited for linear utility
  `U_0(x) = x` under the logarithmic SSVCG family `U(x; θ) = θ log (1 + x)`).

## Main definitions

* `Cslib.GameTheory.DivisibleGrovesMechanism`: direct-revelation Groves mechanism over `KellyGame`'s
  feasible allocation simplex ([Johari2007], §21.4.1, Eqs. (21.39)–(21.40), p. 560), with `payment`,
  `payoff`, `perUnitPrice`, and `IsDSICOn`.
* `Cslib.GameTheory.divisibleVCG`: canonical Clarke-pivot VCG mechanism for a divisible resource.

## Main results

* `Cslib.GameTheory.DivisibleGrovesMechanism.isDSICOn`: dominant-strategy truthfulness of
  welfare-maximizing divisible Groves mechanisms ([Johari2007], §21.4.1, p. 560).
* `Cslib.GameTheory.divisibleVCG_allocation_isSocialOptimum`,
  `Cslib.GameTheory.divisibleVCG_isDSICOn_continuousOn`,
  `Cslib.GameTheory.divisibleVCG_payment_nonneg`,
  `Cslib.GameTheory.divisibleVCG_payoff_ge_zero_utility`: welfare optimality, DSIC, nonnegative
  payments, and individual rationality of `divisibleVCG`.
* `Cslib.GameTheory.exists_divisibleVCG_ne_perUnitPrice`,
  `Cslib.GameTheory.exists_ssvcg_ne_perUnitPrice`: VCG and SSVCG price discrimination witnessing
  distinct per-unit prices `t_r / d_r` ([Johari2007], Exercise 21.3, p. 568).
* `Cslib.GameTheory.exists_ssvcg_no_dominant_strategy`: absence of dominant strategies in SSVCG
  for general admissible utilities ([Johari2007], §21.4.2, p. 564).

## References

* [Johari2007]
-/

public section

open Set

namespace Cslib.GameTheory

/-! ### Direct-revelation divisible Groves and VCG mechanisms (§21.4.1) -/

/-- A direct-revelation **Groves mechanism** for allocating a single infinitely divisible resource
of capacity `capacity` among users `ι` reporting utility functions `U : ι → ℝ → ℝ`
([Johari2007], §21.4.1, Eqs. (21.39)–(21.40), p. 560). -/
structure DivisibleGrovesMechanism (ι : Type*) where
  /-- Total divisible capacity `C` of the resource. -/
  capacity : ℝ
  /-- Allocation rule `d(Ũ)` mapping reported utility functions to a resource allocation. -/
  allocation : (ι → ℝ → ℝ) → ι → ℝ
  /-- Pivot function `h_i(Ũ)` (intended to depend only on `Ũ_{-i}`). -/
  pivot : ι → (ι → ℝ → ℝ) → ℝ

namespace DivisibleGrovesMechanism

variable {ι : Type*} (M : DivisibleGrovesMechanism ι)

/-- The Groves payment `t_i(Ũ) = h_i(Ũ) - ∑_{j ≠ i} Ũ_j(d_j(Ũ))` ([Johari2007], Eq. (21.40),
p. 560). -/
@[expose] def payment [Fintype ι] [DecidableEq ι] (U : ι → ℝ → ℝ) (i : ι) : ℝ :=
  M.pivot i U - ∑ j ∈ Finset.univ.erase i, U j (M.allocation U j)

/-- Quasilinear payoff `u_i(d_i(Ũ)) - t_i(Ũ)` of user `i` with true utility `u_i` on reports `Ũ`. -/
@[expose] def payoff [Fintype ι] [DecidableEq ι] (u : ℝ → ℝ) (U : ι → ℝ → ℝ) (i : ι) : ℝ :=
  u (M.allocation U i) - M.payment U i

/-- Per-unit price `t_i(Ũ) / d_i(Ũ)` paid by user `i` ([Johari2007], §21.4.1, p. 560 and
Exercise 21.3, p. 568). -/
@[expose] noncomputable def perUnitPrice [Fintype ι] [DecidableEq ι]
    (U : ι → ℝ → ℝ) (i : ι) : ℝ :=
  M.payment U i / M.allocation U i

/-- Dominant-strategy incentive compatibility on a domain `V` of admissible utility functions: for
every user `i`, true utility `u ∈ V i`, and reported profile `U` with `∀ j, U j ∈ V j`, reporting
`u` truthfully maximizes user `i`'s payoff ([Johari2007], §21.4.1, p. 560). -/
@[expose] def IsDSICOn [Fintype ι] [DecidableEq ι] (V : ι → Set (ℝ → ℝ)) : Prop :=
  ∀ (i : ι) (U : ι → ℝ → ℝ) (u : ℝ → ℝ), (∀ j, U j ∈ V j) → u ∈ V i →
    M.payoff u U i ≤ M.payoff u (Function.update U i u) i

/-- **Groves mechanisms for divisible resources are DSIC** ([Johari2007], §21.4.1, p. 560):
whenever `M.allocation U` solves `SYSTEM` on every reported profile in `V` and each pivot
`M.pivot i` is independent of user `i`'s declaration on `V`, truthful reporting is a dominant
strategy. -/
theorem isDSICOn [Fintype ι] [DecidableEq ι] {M : DivisibleGrovesMechanism ι}
    {V : ι → Set (ℝ → ℝ)}
    (hopt : ∀ U, (∀ j, U j ∈ V j) →
      (⟨M.capacity, U⟩ : KellyGame ι).IsSocialOptimum (M.allocation U))
    (hpivot : ∀ i U u, (∀ j, U j ∈ V j) → u ∈ V i →
      M.pivot i (Function.update U i u) = M.pivot i U) :
    M.IsDSICOn V := by
  intro i U u hU hu
  set U' := Function.update U i u
  have hU' : ∀ j, U' j ∈ V j := fun j => by
    rcases eq_or_ne j i with rfl | hji
    · simpa only [U', Function.update_self] using hu
    · simpa only [U', Function.update_of_ne hji] using hU j
  have hfeas : (⟨M.capacity, U'⟩ : KellyGame ι).IsFeasibleAllocation (M.allocation U) :=
    (hopt U hU).1
  have hmax := (hopt U' hU').2 (M.allocation U) hfeas
  have hsum_upd : ∀ d : ι → ℝ,
      ∑ j ∈ Finset.univ.erase i, U' j (d j) = ∑ j ∈ Finset.univ.erase i, U j (d j) := fun d =>
    Finset.sum_apply_update_of_notMem (Finset.notMem_erase i Finset.univ)
      (fun j (f : ℝ → ℝ) => f (d j)) U u
  have hw_eq : ∀ d : ι → ℝ,
      (⟨M.capacity, U'⟩ : KellyGame ι).welfare d =
        u (d i) + ∑ j ∈ Finset.univ.erase i, U j (d j) := fun d => by
    rw [KellyGame.welfare, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    simp only [U', Function.update_self, hsum_upd d]
  rw [hw_eq, hw_eq] at hmax
  simp only [payoff, payment, U', hpivot i U u hU hu, hsum_upd]
  linarith

end DivisibleGrovesMechanism

/-- The canonical **Clarke-pivot VCG mechanism** for allocating a divisible resource of capacity `C`
([Johari2007], §21.4.1, Eqs. (21.39)–(21.40), p. 560): selects a `SYSTEM` maximizer for the declared
utilities and charges each user `i` its Clarke externality
`sup_{x ∈ X} ∑_{j ≠ i} Ũ_j(x_j) - ∑_{j ≠ i} Ũ_j(d_j(Ũ))`. -/
noncomputable def divisibleVCG {ι : Type*} [Fintype ι] [DecidableEq ι] (C : ℝ) :
    DivisibleGrovesMechanism ι where
  capacity := C
  allocation U :=
    open scoped Classical in
    if h : ∃ d, (⟨C, U⟩ : KellyGame ι).IsSocialOptimum d then Classical.choose h else 0
  pivot i U :=
    sSup ((fun x : ι → ℝ => ∑ j ∈ Finset.univ.erase i, U j (x j)) ''
      {x | (⟨C, U⟩ : KellyGame ι).IsFeasibleAllocation x})

section DivisibleVCGProperties

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- For nonnegative capacity and utilities continuous on `[0, C]`, `divisibleVCG C` selects a
socially optimal allocation for `SYSTEM` ([Johari2007], Eq. (21.39), p. 560). -/
theorem divisibleVCG_allocation_isSocialOptimum {C : ℝ} (hC : 0 ≤ C) {U : ι → ℝ → ℝ}
    (hcont : ∀ i, ContinuousOn (U i) (Icc 0 C)) :
    (⟨C, U⟩ : KellyGame ι).IsSocialOptimum ((divisibleVCG C).allocation U) := by
  have hex : ∃ d, (⟨C, U⟩ : KellyGame ι).IsSocialOptimum d :=
    KellyGame.exists_isSocialOptimum (G := ⟨C, U⟩) hC hcont
  simpa only [divisibleVCG, hex, ↓reduceDIte] using Classical.choose_spec hex

/-- When all reported utilities are strictly concave and continuous on `[0, C]`, any social optimum
`d` equals `(divisibleVCG C).allocation U`. -/
theorem divisibleVCG_allocation_eq_of_isSocialOptimum {C : ℝ} (hC : 0 ≤ C) {U : ι → ℝ → ℝ}
    (hcont : ∀ i, ContinuousOn (U i) (Icc 0 C))
    (hstrict : ∀ i, StrictConcaveOn ℝ (Icc 0 C) (U i))
    {d : ι → ℝ} (hd : (⟨C, U⟩ : KellyGame ι).IsSocialOptimum d) :
    (divisibleVCG C).allocation U = d := by
  obtain ⟨d₀, _, huniq⟩ := KellyGame.existsUnique_isSocialOptimum_of_strictConcaveOn
    (G := ⟨C, U⟩) hC hcont hstrict
  rw [huniq _ (divisibleVCG_allocation_isSocialOptimum hC hcont), huniq d hd]

/-- The Clarke pivot of `divisibleVCG C` evaluates to the supremum welfare of users other than `i`
over all feasible allocations. -/
theorem divisibleVCG_pivot_apply (C : ℝ) (U : ι → ℝ → ℝ) (i : ι) :
    (divisibleVCG C).pivot i U =
      sSup ((fun x : ι → ℝ => ∑ j ∈ Finset.univ.erase i, U j (x j)) ''
        {x | (⟨C, U⟩ : KellyGame ι).IsFeasibleAllocation x}) := by
  unfold divisibleVCG
  rfl

/-- The Clarke pivot of `divisibleVCG C` for user `i` is independent of user `i`'s declaration. -/
theorem divisibleVCG_pivot_update_self (C : ℝ) (U : ι → ℝ → ℝ) (i : ι) (u : ℝ → ℝ) :
    (divisibleVCG C).pivot i (Function.update U i u) = (divisibleVCG C).pivot i U :=
  congrArg sSup (image_congr fun x _ =>
    Finset.sum_apply_update_of_notMem (Finset.notMem_erase i Finset.univ)
      (fun j (f : ℝ → ℝ) => f (x j)) U u)

/-- **DSIC of `divisibleVCG`** ([Johari2007], §21.4.1, p. 560): on the domain of utilities
continuous on `[0, C]` (in particular, all admissible utilities `IsAdmissibleUtility`), truthful
revelation is a dominant strategy. -/
theorem divisibleVCG_isDSICOn_continuousOn {C : ℝ} (hC : 0 ≤ C) :
    (divisibleVCG (ι := ι) C).IsDSICOn (fun _ => {u : ℝ → ℝ | ContinuousOn u (Icc 0 C)}) :=
  DivisibleGrovesMechanism.isDSICOn
    (fun _ hU => divisibleVCG_allocation_isSocialOptimum hC hU)
    (fun i U u _ _ => divisibleVCG_pivot_update_self C U i u)

/-- Clarke-pivot payments of `divisibleVCG C` are nonnegative for continuous utilities. -/
theorem divisibleVCG_payment_nonneg {C : ℝ} (hC : 0 ≤ C) {U : ι → ℝ → ℝ}
    (hcont : ∀ i, ContinuousOn (U i) (Icc 0 C)) (i : ι) :
    0 ≤ (divisibleVCG C).payment U i := by
  rw [DivisibleGrovesMechanism.payment, sub_nonneg]
  exact le_csSup (KellyGame.bddAbove_erase_welfare (G := ⟨C, U⟩) hcont i)
    ⟨(divisibleVCG C).allocation U, (divisibleVCG_allocation_isSocialOptimum hC hcont).1, rfl⟩

/-- **Individual rationality of `divisibleVCG`**: under truthful reporting of continuous utilities
on `[0, C]`, every user receives payoff at least its zero-allocation utility `U i 0` (in particular
nonnegative payoff whenever `0 ≤ U i 0`). -/
theorem divisibleVCG_payoff_ge_zero_utility {C : ℝ} (hC : 0 ≤ C) {U : ι → ℝ → ℝ}
    (hcont : ∀ i, ContinuousOn (U i) (Icc 0 C)) (i : ι) :
    U i 0 ≤ (divisibleVCG C).payoff (U i) U i := by
  set d := (divisibleVCG C).allocation U
  have hd : (⟨C, U⟩ : KellyGame ι).IsSocialOptimum d :=
    divisibleVCG_allocation_isSocialOptimum hC hcont
  rw [DivisibleGrovesMechanism.payoff, DivisibleGrovesMechanism.payment]
  have hpivot_le : (divisibleVCG C).pivot i U ≤
      U i (d i) + ∑ j ∈ Finset.univ.erase i, U j (d j) - U i 0 := by
    refine csSup_le ⟨∑ j ∈ Finset.univ.erase i, U j 0, 0, ⟨fun _ => le_rfl, by simp [hC]⟩, rfl⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    set y := Function.update x i 0
    have hy_feas : (⟨C, U⟩ : KellyGame ι).IsFeasibleAllocation y := by
      refine ⟨fun j => ?_, ?_⟩
      · rcases eq_or_ne j i with rfl | hji
        · simp [y]
        · simp [y, hji, hx.1 j]
      · have hsum_y : ∑ j, y j = ∑ j ∈ Finset.univ.erase i, x j := by
          simpa [y] using Finset.sum_apply_update_of_mem (Finset.mem_univ i) (fun _ v => v) x 0
        have hsum_x := Finset.add_sum_erase Finset.univ x (Finset.mem_univ i)
        linarith [hx.1 i, hx.2]
    have hmax := hd.2 y hy_feas
    rw [KellyGame.welfare, KellyGame.welfare, Finset.sum_apply_update_of_mem (Finset.mem_univ i) U,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hmax
    linarith
  linarith

end DivisibleVCGProperties

/-! ### Exercise 21.3: Distinct per-unit prices in divisible VCG and SSVCG -/

section Exercise21_3

/-- Two-user strictly concave admissible utility profile on capacity `3`:
`U_0(x) = 3 log (1 + x)` and `U_1(x) = 2 log (1 + x)`. -/
@[expose] noncomputable def priceDiscrimUtilities : Fin 2 → ℝ → ℝ :=
  fun i x => if i = 0 then 3 * Real.log (1 + x) else 2 * Real.log (1 + x)

private theorem priceDiscrimUtilities_zero :
    priceDiscrimUtilities 0 = fun x => 3 * Real.log (1 + x) :=
  funext fun _ => by simp [priceDiscrimUtilities]

private theorem priceDiscrimUtilities_one :
    priceDiscrimUtilities 1 = fun x => 2 * Real.log (1 + x) :=
  funext fun _ => by simp [priceDiscrimUtilities]

private theorem priceDiscrim_admissible_and_strictConcave :
    (∀ i : Fin 2, IsAdmissibleUtility (priceDiscrimUtilities i)) ∧
    (∀ i : Fin 2, StrictConcaveOn ℝ (Ici 0) (priceDiscrimUtilities i)) := by
  have hfam := isSSVCGSurrogateFamily_mul_log_one_add
  refine ⟨fun i => ?_, fun i => ?_⟩
  · fin_cases i
    · rw [Fin.zero_eta, priceDiscrimUtilities_zero]
      exact hfam.admissible 3 (by norm_num)
    · rw [Fin.mk_one, priceDiscrimUtilities_one]
      exact hfam.admissible 2 (by norm_num)
  · fin_cases i
    · rw [Fin.zero_eta, priceDiscrimUtilities_zero]
      exact hfam.strictConcaveOn 3 (by norm_num)
    · rw [Fin.mk_one, priceDiscrimUtilities_one]
      exact hfam.strictConcaveOn 2 (by norm_num)

private theorem priceDiscrim_isSocialOptimum :
    (⟨3, priceDiscrimUtilities⟩ : KellyGame (Fin 2)).IsSocialOptimum ![2, 1] := by
  obtain ⟨hU, _⟩ := priceDiscrim_admissible_and_strictConcave
  rw [KellyGame.isSocialOptimum_iff_kkt (by norm_num : (0 : ℝ) < 3) hU]
  have hsum : ∑ i : Fin 2, (![2, 1] : Fin 2 → ℝ) i = 3 := by
    simp [Fin.sum_univ_two]
    norm_num
  have hder : ∀ i : Fin 2,
      derivWithin (priceDiscrimUtilities i) (Ici 0) ((![2, 1] : Fin 2 → ℝ) i) = 1 := fun i => by
    fin_cases i
    · rw [Fin.zero_eta, priceDiscrimUtilities_zero]
      change derivWithin (fun t => 3 * Real.log (1 + t)) (Ici 0) 2 = 1
      rw [derivWithin_mul_log_one_add 3 (by norm_num)]
      norm_num
    · rw [Fin.mk_one, priceDiscrimUtilities_one]
      change derivWithin (fun t => 2 * Real.log (1 + t)) (Ici 0) 1 = 1
      rw [derivWithin_mul_log_one_add 2 zero_le_one]
      norm_num
  exact ⟨⟨fun i => by fin_cases i <;> norm_num, hsum.le⟩, hsum, 1, zero_lt_one,
    fun i => (hder i).le, fun i _ => hder i⟩

private theorem sSup_twoUser_erase {C : ℝ} (hC : 0 ≤ C) {U : Fin 2 → ℝ → ℝ}
    (hmono : ∀ j, StrictMonoOn (U j) (Ici 0)) (i j : Fin 2) (hij : j ≠ i) :
    sSup ((fun x : Fin 2 → ℝ => ∑ k ∈ Finset.univ.erase i, U k (x k)) ''
      {x | (⟨C, U⟩ : KellyGame (Fin 2)).IsFeasibleAllocation x}) = U j C := by
  have her : Finset.univ.erase i = {j} := by
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide
  have hub : ∀ y ∈ (fun x : Fin 2 → ℝ => ∑ k ∈ Finset.univ.erase i, U k (x k)) ''
      {x | (⟨C, U⟩ : KellyGame (Fin 2)).IsFeasibleAllocation x}, y ≤ U j C := by
    rintro _ ⟨x, hx, rfl⟩
    dsimp only
    rw [her, Finset.sum_singleton]
    exact (hmono j).monotoneOn (hx.1 j) hC
      ((⟨C, U⟩ : KellyGame (Fin 2)).isFeasibleAllocation_le_capacity hx j)
  refine le_antisymm ?_ ?_
  · exact csSup_le ⟨U j 0, 0, ⟨fun _ => le_rfl, by simp [hC]⟩, by simp [her]⟩ hub
  · refine le_csSup ⟨U j C, hub⟩ ⟨Pi.single j C, ⟨fun k => ?_, ?_⟩, ?_⟩
    · by_cases hk : k = j <;> simp [hk, hC]
    · simp
    · dsimp only
      rw [her, Finset.sum_singleton, Pi.single_eq_same]

/-- **Distinct per-unit prices in divisible-resource VCG** ([Johari2007], §21.4.1, p. 560 and
Exercise 21.3, p. 568): on capacity `3` with strictly concave admissible utilities
`U_0(x) = 3 log (1 + x)` and `U_1(x) = 2 log (1 + x)`, `divisibleVCG 3` assigns the unique
socially optimal positive allocations `![2, 1]`, charges `2 log 2` and `3 log (4 / 3)`, and imposes
strictly distinct per-unit prices `log 2 < 3 log (4 / 3)`. -/
theorem exists_divisibleVCG_ne_perUnitPrice :
    let M := divisibleVCG (ι := Fin 2) 3
    let U := priceDiscrimUtilities
    (∀ i, IsAdmissibleUtility (U i)) ∧
    M.allocation U = ![2, 1] ∧
    M.payment U 0 = 2 * Real.log 2 ∧
    M.payment U 1 = 3 * Real.log (4 / 3) ∧
    M.perUnitPrice U 0 = Real.log 2 ∧
    M.perUnitPrice U 1 = 3 * Real.log (4 / 3) ∧
    M.perUnitPrice U 0 < M.perUnitPrice U 1 := by
  intro M U
  obtain ⟨hU, hstrict⟩ := priceDiscrim_admissible_and_strictConcave
  have hC : (0 : ℝ) ≤ 3 := by norm_num
  have halloc : M.allocation U = ![2, 1] :=
    divisibleVCG_allocation_eq_of_isSocialOptimum hC
      (fun i => (hU i).continuousOn.mono Icc_subset_Ici_self)
      (fun i => (hstrict i).subset Icc_subset_Ici_self (convex_Icc 0 3))
      priceDiscrim_isSocialOptimum
  have hpiv0 : M.pivot 0 U = 2 * Real.log 4 := by
    change sSup _ = 2 * Real.log 4
    rw [sSup_twoUser_erase hC (fun j => (hU j).strictMonoOn) 0 1 (by decide),
      priceDiscrimUtilities_one]
    norm_num
  have hpiv1 : M.pivot 1 U = 3 * Real.log 4 := by
    change sSup _ = 3 * Real.log 4
    rw [sSup_twoUser_erase hC (fun j => (hU j).strictMonoOn) 1 0 (by decide),
      priceDiscrimUtilities_zero]
    norm_num
  have her0 : Finset.univ.erase (0 : Fin 2) = {1} := by decide
  have her1 : Finset.univ.erase (1 : Fin 2) = {0} := by decide
  have hpay0 : M.payment U 0 = 2 * Real.log 2 := by
    rw [DivisibleGrovesMechanism.payment, hpiv0, halloc, her0, Finset.sum_singleton]
    have hval : (![2, 1] : Fin 2 → ℝ) 1 = 1 := rfl
    rw [hval, show U 1 1 = 2 * Real.log (1 + 1) by rw [show U = priceDiscrimUtilities from rfl,
      priceDiscrimUtilities_one], show (1 : ℝ) + 1 = 2 by norm_num]
    real_log
  have hpay1 : M.payment U 1 = 3 * Real.log (4 / 3) := by
    rw [DivisibleGrovesMechanism.payment, hpiv1, halloc, her1, Finset.sum_singleton]
    have hval : (![2, 1] : Fin 2 → ℝ) 0 = 2 := rfl
    rw [hval, show U 0 2 = 3 * Real.log (1 + 2) by rw [show U = priceDiscrimUtilities from rfl,
      priceDiscrimUtilities_zero]]
    rw [show (1 : ℝ) + 2 = 3 by norm_num, Real.log_div (by norm_num) (by norm_num)]
    ring
  have hpu0 : M.perUnitPrice U 0 = Real.log 2 := by
    rw [DivisibleGrovesMechanism.perUnitPrice, hpay0, halloc]
    have hval : (![2, 1] : Fin 2 → ℝ) 0 = 2 := rfl
    rw [hval]
    ring
  have hpu1 : M.perUnitPrice U 1 = 3 * Real.log (4 / 3) := by
    rw [DivisibleGrovesMechanism.perUnitPrice, hpay1, halloc]
    have hval : (![2, 1] : Fin 2 → ℝ) 1 = 1 := rfl
    rw [hval, div_one]
  have hlt : M.perUnitPrice U 0 < M.perUnitPrice U 1 := by
    rw [hpu0, hpu1]
    have h : (2 : ℝ) < (4 / 3 : ℝ) ^ (3 : ℕ) := by norm_num
    real_log [h]
  exact ⟨hU, halloc, hpay0, hpay1, hpu0, hpu1, hlt⟩

/-- Bridge between `SSVCGMechanism` on reported profile `θ` and `divisibleVCG M.capacity` on the
induced surrogate utility profile `fun j => M.surrogate (θ j)`. -/
private theorem ssvcg_eq_divisibleVCG {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : SSVCGMechanism ι) (θ : ι → ℝ) {U : ι → ℝ → ℝ}
    (hU : (fun j => M.surrogate (θ j)) = U) :
    M.allocation θ = (divisibleVCG M.capacity).allocation U ∧
      ∀ i, M.payment θ i = (divisibleVCG M.capacity).payment U i := by
  have hrep : M.reportedGame θ = ⟨M.capacity, U⟩ := by
    simp only [SSVCGMechanism.reportedGame, hU]
  have halloc : M.allocation θ = (divisibleVCG M.capacity).allocation U := by
    unfold SSVCGMechanism.allocation divisibleVCG
    dsimp only
    rw [hrep]
  refine ⟨halloc, fun i => ?_⟩
  have hpiv : M.clarkePivot θ i = (divisibleVCG M.capacity).pivot i U := by
    simp only [SSVCGMechanism.clarkePivot, divisibleVCG, hrep]
    congr 1
    exact image_congr fun x _ =>
      Finset.sum_congr rfl fun j _ => congrFun (congrFun hU j) (x j)
  simp only [SSVCGMechanism.payment, DivisibleGrovesMechanism.payment, hpiv, halloc]
  congr 1
  exact Finset.sum_congr rfl fun j _ => congrFun (congrFun hU j) _

/-- The logarithmic SSVCG mechanism likewise charges strictly distinct per-unit prices on the same
two-user profile `θ = ![3, 2]` with capacity `3` ([Johari2007], §21.4 and Exercise 21.3). -/
theorem exists_ssvcg_ne_perUnitPrice :
    let M : SSVCGMechanism (Fin 2) := ⟨3, fun θ x => θ * Real.log (1 + x)⟩
    let θ : Fin 2 → ℝ := ![3, 2]
    M.allocation θ = ![2, 1] ∧
    M.payment θ 0 / M.allocation θ 0 < M.payment θ 1 / M.allocation θ 1 := by
  intro M θ
  obtain ⟨_, halloc, _, _, _, _, hlt⟩ := exists_divisibleVCG_ne_perUnitPrice
  obtain ⟨halloc_eq, hpay_eq⟩ := ssvcg_eq_divisibleVCG M θ (U := priceDiscrimUtilities) <| by
    funext j x
    fin_cases j <;> simp [M, θ, priceDiscrimUtilities]
  refine ⟨halloc_eq.trans halloc, ?_⟩
  simpa only [hpay_eq, halloc_eq, DivisibleGrovesMechanism.perUnitPrice] using hlt

end Exercise21_3

/-! ### Non-existence of dominant strategies in SSVCG (§21.4.2, p. 564) -/

section SSVCGNoDominantStrategy

/-- Corner-allocation criterion for the unit-capacity two-user logarithmic SSVCG mechanism
`U(x; θ) = θ log (1 + x)`: user `k` receives the entire capacity (`Pi.single k 1`) iff
`2 * θ j ≤ θ k` for the other user `j ≠ k`. -/
private theorem logSSVCG_alloc_eq_single_iff {θ : Fin 2 → ℝ} (hθ : ∀ i, 0 < θ i) (k : Fin 2) :
    (⟨1, fun t x => t * Real.log (1 + x)⟩ : SSVCGMechanism (Fin 2)).allocation θ = Pi.single k 1 ↔
      ∀ j, j ≠ k → 2 * θ j ≤ θ k := by
  set M : SSVCGMechanism (Fin 2) := ⟨1, fun t x => t * Real.log (1 + x)⟩
  have hfam := isSSVCGSurrogateFamily_mul_log_one_add
  have hadm : ∀ i, IsAdmissibleUtility ((M.reportedGame θ).utility i) :=
    fun i => hfam.admissible (θ i) (hθ i)
  constructor
  · intro heq j hjk
    have hopt := M.allocation_isSocialOptimum zero_le_one hfam hθ
    rw [heq, KellyGame.isSocialOptimum_iff_kkt zero_lt_one hadm] at hopt
    obtain ⟨_, _, μ, _, hle_μ, heq_μ⟩ := hopt
    have hk := heq_μ k (by simp)
    have hj := hle_μ j
    simp only [SSVCGMechanism.reportedGame, M, Pi.single_eq_same, Pi.single_eq_of_ne hjk] at hk hj
    rw [derivWithin_mul_log_one_add (θ k) zero_le_one] at hk
    rw [derivWithin_mul_log_one_add (θ j) le_rfl] at hj
    linarith
  · intro hdom
    refine M.allocation_eq_of_isSocialOptimum zero_le_one hfam hθ <|
      isSocialOptimum_finTwo_single hadm k (half_pos (hθ k)) ?_ fun j hjk => ?_
    · simp only [SSVCGMechanism.reportedGame, M]
      rw [derivWithin_mul_log_one_add (θ k) zero_le_one]
      ring
    · simp only [SSVCGMechanism.reportedGame, M]
      rw [derivWithin_mul_log_one_add (θ j) le_rfl]
      linarith [hdom j hjk]

/-- **Absence of dominant strategies in SSVCG** ([Johari2007], §21.4.2, p. 564): unlike full
direct-revelation VCG (`divisibleVCG_isDSICOn_continuousOn`), the logarithmic SSVCG mechanism
`U(x; θ) = θ log (1 + x)` of capacity `1` admits no dominant strategy `θ_0 > 0` for a user with
linear admissible utility `U_0(x) = x` (against `θ_1 = 1`, optimality forces `2 ≤ θ_0`, whereas
against `θ_1 = 3`, optimality forces `θ_0 ≤ 3 / 2`). -/
theorem exists_ssvcg_no_dominant_strategy :
    let M : SSVCGMechanism (Fin 2) := ⟨1, fun θ x => θ * Real.log (1 + x)⟩
    let U : Fin 2 → ℝ → ℝ := fun _ x => x
    ¬ ∃ θ₀ : ℝ, 0 < θ₀ ∧ ∀ θ₁ : ℝ, 0 < θ₁ → ∀ t : ℝ, 0 < t →
      M.payoff U ![t, θ₁] 0 ≤ M.payoff U ![θ₀, θ₁] 0 := by
  intro M U
  rintro ⟨θ₀, hθ₀, hdom⟩
  have hfam := isSSVCGSurrogateFamily_mul_log_one_add
  obtain ⟨hlog_adm, _, hlog_deriv⟩ := isAdmissibleUtility_log_one_add
  have hpay_diff : ∀ {a b θ₁ : ℝ}, 0 < a → 0 < b → 0 < θ₁ →
      M.payoff U ![b, θ₁] 0 ≤ M.payoff U ![a, θ₁] 0 →
      M.allocation ![b, θ₁] 0 + θ₁ * Real.log (1 + M.allocation ![b, θ₁] 1) ≤
        M.allocation ![a, θ₁] 0 + θ₁ * Real.log (1 + M.allocation ![a, θ₁] 1) := by
    intro a b θ₁ _ _ _ hle
    have hupd : Function.update (![a, θ₁] : Fin 2 → ℝ) 0 b = ![b, θ₁] := by
      funext j
      fin_cases j <;> simp
    have hpiv : M.clarkePivot ![b, θ₁] 0 = M.clarkePivot ![a, θ₁] 0 := by
      rw [← hupd, M.clarkePivot_update_self]
    have her0 : Finset.univ.erase (0 : Fin 2) = {1} := by decide
    simp only [SSVCGMechanism.payoff, SSVCGMechanism.payment, hpiv, her0, Finset.sum_singleton, U,
      M] at hle
    change M.allocation ![b, θ₁] 0 - (M.clarkePivot ![a, θ₁] 0 -
        θ₁ * Real.log (1 + M.allocation ![b, θ₁] 1)) ≤
      M.allocation ![a, θ₁] 0 - (M.clarkePivot ![a, θ₁] 0 -
        θ₁ * Real.log (1 + M.allocation ![a, θ₁] 1)) at hle
    linarith
  have hvec_pos : ∀ {a b : ℝ}, 0 < a → 0 < b → ∀ i : Fin 2, 0 < (![a, b] : Fin 2 → ℝ) i :=
    fun ha hb i => by fin_cases i <;> simp [ha, hb]
  -- Against `θ₁ = 1`, `t = 2` attains `[1, 0]` (hybrid welfare `1`), forcing `2 ≤ θ₀`.
  have hge2 : 2 ≤ θ₀ := by
    by_contra hlt2
    push Not at hlt2
    have ha21 : M.allocation ![2, 1] = Pi.single (0 : Fin 2) 1 :=
      (logSSVCG_alloc_eq_single_iff (hvec_pos two_pos zero_lt_one) 0).2 fun j hj => by
        fin_cases j
        · exact absurd rfl hj
        · norm_num
    have ha01_ne : M.allocation ![θ₀, 1] ≠ Pi.single (0 : Fin 2) 1 := fun heq => by
      have h := (logSSVCG_alloc_eq_single_iff (hvec_pos hθ₀ zero_lt_one) 0).1 heq 1 (by decide)
      norm_num at h
      linarith
    have hfeas := (M.allocation_isSocialOptimum zero_le_one hfam
      (hvec_pos hθ₀ zero_lt_one)).1
    have hsum_le : M.allocation ![θ₀, 1] 0 + M.allocation ![θ₀, 1] 1 ≤ 1 := by
      simpa [Fin.sum_univ_two, SSVCGMechanism.reportedGame, M] using hfeas.2
    have hstrict : M.allocation ![θ₀, 1] 0 + 1 * Real.log (1 + M.allocation ![θ₀, 1] 1) < 1 := by
      rcases (hfeas.1 1).eq_or_lt with h10 | h1pos
      · have h0lt : M.allocation ![θ₀, 1] 0 < 1 :=
          lt_of_le_of_ne (by linarith) fun h01 => ha01_ne <| by
            funext j
            fin_cases j <;> simp [h01, ← h10]
        rw [← h10]
        simp [h0lt]
      · have hlog_lt := Real.log_lt_sub_one_of_pos
          (by linarith : (0 : ℝ) < 1 + M.allocation ![θ₀, 1] 1) (by linarith)
        linarith
    have hbr := hpay_diff hθ₀ two_pos zero_lt_one (hdom 1 zero_lt_one 2 two_pos)
    rw [ha21] at hbr
    simp only [Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
      add_zero, Real.log_one, mul_zero] at hbr
    linarith
  -- Against `θ₁ = 3`, `t = 1` attains `[0, 1]` (hybrid welfare `3 log 2`), contradicting `2 ≤ θ₀`.
  have ha13 : M.allocation ![1, 3] = Pi.single (1 : Fin 2) 1 :=
    (logSSVCG_alloc_eq_single_iff (hvec_pos zero_lt_one (by norm_num)) 1).2 fun j hj => by
      fin_cases j
      · norm_num
      · exact absurd rfl hj
  have ha03_ne : M.allocation ![θ₀, 3] ≠ Pi.single (1 : Fin 2) 1 := fun heq => by
    have h := (logSSVCG_alloc_eq_single_iff (hvec_pos hθ₀ (by norm_num)) 1).1 heq 0 (by decide)
    norm_num at h
    linarith
  have hfeas := (M.allocation_isSocialOptimum zero_le_one hfam
    (hvec_pos hθ₀ (by norm_num : (0 : ℝ) < 3))).1
  have hsum_le : M.allocation ![θ₀, 3] 0 + M.allocation ![θ₀, 3] 1 ≤ 1 := by
    simpa [Fin.sum_univ_two, SSVCGMechanism.reportedGame, M] using hfeas.2
  have htan := hlog_adm.le_add_derivWithin zero_le_one (hfeas.1 1)
  rw [hlog_deriv 1 zero_le_one] at htan
  have h1lt : M.allocation ![θ₀, 3] 1 < 1 :=
    lt_of_le_of_ne (by linarith [hfeas.1 0]) fun h11 => ha03_ne <| by
      have h00 : M.allocation ![θ₀, 3] 0 = 0 := by linarith [hfeas.1 0]
      funext j
      fin_cases j <;> simp [h00, h11]
  have hbr := hpay_diff hθ₀ zero_lt_one (by norm_num) (hdom 3 (by norm_num) 1 zero_lt_one)
  rw [ha13] at hbr
  simp only [Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1)] at hbr
  norm_num at htan hbr
  linarith

end SSVCGNoDominantStrategy

end Cslib.GameTheory
