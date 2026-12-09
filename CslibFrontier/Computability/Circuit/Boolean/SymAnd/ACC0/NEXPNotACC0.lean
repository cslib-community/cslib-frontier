/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.ACC0.Basic
public import CslibFrontier.Computability.Complexity.Classes.EXP
import CslibFrontier.Computability.Circuit.Boolean.ACC0.Padding
import CslibFrontier.Computability.Circuit.Boolean.ACC0.Simulation
import CslibFrontier.Computability.Circuit.Boolean.SymAnd.ACC0.ENPNotACC0
import CslibFrontier.Computability.Complexity.Classes.EasyWitness.EasyWitnessLemma
import CslibFrontier.Foundations.Data.Nat.NthRootGrowth

/-!
# `NTIME (2 ^ n) ⊄ ACC⁰` and `NEXP ⊄ ACC⁰`

Williams's theorem that `NTIME (2 ^ n)` has no polynomial-size `ACC⁰` circuits, hence that `NEXP`
is not contained in `ACC⁰` ([Williams2014], Theorem 1.1). It follows from the easy-witness lemma of
Impagliazzo, Kabanets and Wigderson [ImpagliazzoKabanetsWigderson2002] applied to the formulas of
quasilinear succinct reductions: if `NEXP ⊆ P/poly`, every satisfiable formula of such a reduction
of a problem in `NTIME (2 ^ n)` has a satisfying assignment computed by a De Morgan circuit of
polynomial size (`Cslib.Complexity.EasyWitness.succinctWitness_of_NEXP_subset_PPoly`, a consequence
of the easy-witness lemma `Cslib.Complexity.EasyWitness.easyWitness_of_NEXP_subset_PPoly`).

If `NTIME (2 ^ n) ⊆ ACC⁰`, then `NEXP ⊆ ACC⁰` by padding
(`NEXP_subset_ACC0_of_NTIME_two_pow_subset_ACC0`), so `P ⊆ ACC⁰` and `NEXP ⊆ P/poly`. The formulas
of the hard language of `exists_hard_formula_deMorgan` then have polynomial-size De Morgan
witnesses, which are eventually smaller than the hard bound `2 ^ Nat.nthRoot r |x|`, contradicting
`exists_hard_formula_deMorgan` at a large length. This is the route of Williams's proof of Theorem
1.1 (Section 5).

## Main results

* `Cslib.Circuits.Boolean.SymAnd.not_forall_NTIME_two_pow_mem_ACC0`: **`NTIME (2 ^ n) ⊄ ACC⁰`**
  ([Williams2014], Theorem 1.1).
* `Cslib.Circuits.Boolean.SymAnd.not_forall_NEXP_mem_ACC0`: **`NEXP ⊄ ACC⁰`**.

## References

* [R. Williams, *Non-Uniform ACC Circuit Lower Bounds*, July 31, 2012 version, Theorem 1.1]
  [Williams2014]
* [R. Impagliazzo, V. Kabanets, A. Wigderson, *In search of an easy witness: exponential time vs.
  probabilistic polynomial time*][ImpagliazzoKabanetsWigderson2002]
-/

public section

namespace Cslib.Circuits.Boolean.SymAnd

open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeTM.ComputableInPolyTime
  Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity Cslib.Logic.PL Filter

/-- **`NTIME (2 ^ n) ⊄ ACC⁰`** ([Williams2014], Theorem 1.1): some language in nondeterministic
time `2 ^ n` has no polynomial-size circuits of any constant depth over negation, unbounded fan-in
conjunction and disjunction, and `MOD_m` gates, for any modulus `m ≥ 2`. If
`NTIME (2 ^ n) ⊆ ACC⁰`, then `NEXP ⊆ ACC⁰` by padding, so `NEXP ⊆ P/poly` and the easy-witness
lemma of [ImpagliazzoKabanetsWigderson2002] gives polynomial-size De Morgan witnesses
(`EasyWitness.succinctWitness_of_NEXP_subset_PPoly`) for the formulas of the reduction of
`exists_hard_formula_deMorgan`, which that lemma rules out at a large length. -/
theorem not_forall_NTIME_two_pow_mem_ACC0 :
    ¬ ∀ L : Language Bool, (L : Set (List Bool)) ∈ NTIME encBits (fun n => 2 ^ n) → L ∈ ACC0 := by
  intro hall'
  have hall := NEXP_subset_ACC0_of_NTIME_two_pow_subset_ACC0 hall'
  obtain ⟨d, m, hm, huniform⟩ := exists_uniform_depth_ACC0_of_P_subset_ACC0 fun L hL =>
    hall L (EXP_subset_NEXP (P_subset_EXP hL))
  obtain ⟨sE, hsE, hU⟩ := huniform circuitEvalLanguage
    (ACC0_subset_PPoly (hall _ (EXP_subset_NEXP (P_subset_EXP circuitEvalLanguage_mem_P))))
  obtain ⟨r, H, R, hr, -, hhard⟩ :=
    exists_hard_formula_deMorgan (by omega) (.of_polynomiallyBounded hsE) hU
  obtain ⟨c, hc⟩ := EasyWitness.succinctWitness_of_NEXP_subset_PPoly
    (fun L hL => ACC0_subset_PPoly (hall L hL)) R
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (Nat.eventually_mul_pow_le_two_pow_nthRoot hr c c)
  obtain ⟨x, hxH, hx, hno⟩ := hhard 1 N₀
  obtain ⟨C, hCs, hCsat⟩ := hc x hxH
  have hfalse := hno C (by rw [one_mul]; exact hCs.trans (hN₀ _ hx))
  rw [hCsat] at hfalse
  exact Bool.noConfusion hfalse

/-- **`NEXP ⊄ ACC⁰`**: some language in `NEXP` has no polynomial-size circuits of any constant
depth over negation, unbounded fan-in conjunction and disjunction, and `MOD_m` gates, for any
modulus `m ≥ 2`. This follows from [Williams2014], Theorem 1.1
(`not_forall_NTIME_two_pow_mem_ACC0`), since `NTIME (2 ^ n) ⊆ NEXP`. -/
theorem not_forall_NEXP_mem_ACC0 :
    ¬ ∀ L : Language Bool, (L : Set (List Bool)) ∈ NEXP encBits → L ∈ ACC0 :=
  fun h => not_forall_NTIME_two_pow_mem_ACC0 fun _ hL =>
    h _ (NTIME_two_pow_subset_NEXP (h := fun n => n) (by fun_prop) hL)

end Cslib.Circuits.Boolean.SymAnd
