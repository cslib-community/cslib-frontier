/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Problems.CMMSA
import CslibFrontier.Computability.Complexity.Problems.CMMSA.Size
import CslibFrontier.Computability.MCSP.PartialHardness.Evaluator
import CslibFrontier.Computability.MCSP.PartialHardness.EvaluatorPolyTime
import CslibFrontier.Computability.MCSP.PartialHardness.Soundness
import Mathlib.Tactic.Linarith

/-!
# GapCMMSA non-vacuity and explicit table evaluator tests

Consolidated yes/no non-vacuity witnesses, kernel-checked table evaluations, and polynomial-
time composition checks for CMMSA.
-/

set_option linter.privateModule false
namespace CslibFrontierTests.Merged.CMMSA

namespace CslibFrontierTests.CMMSA

open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM

/-- Two variables of weight `1`; the formulas `x₀ ∨ x₁` and `x₀`, at threshold `1`. -/
def small : CMMSAInstance :=
  ⟨[1, 1], 1, [[[(0, true)], [(1, true)]], [[(0, true)]]]⟩

theorem wellFormed_small : small.WellFormed 2 where
  weight_pos := by decide
  threshold_pos := by decide
  formula_ne_nil := by decide
  term_ne_nil := by decide
  monotone := by decide
  var_lt := by decide
  length_flatten_le := by decide

/-- Setting `x₀` alone satisfies both formulas at weight `1`. -/
example : small ∈ (GapCMMSA 2 5 (1 / 2)).yes :=
  mem_yes_GapCMMSA.2 ⟨wellFormed_small, {0}, by decide, by decide, by decide⟩

/-- One variable of weight `2` and the formula `x₀`, at threshold `1`: the only satisfying
assignment is too heavy for the gap `3 / 2`. -/
def heavy : CMMSAInstance :=
  ⟨[2], 1, [[[(0, true)]]]⟩

theorem wellFormed_heavy : heavy.WellFormed 1 where
  weight_pos := by decide
  threshold_pos := by decide
  formula_ne_nil := by decide
  term_ne_nil := by decide
  monotone := by decide
  var_lt := by decide
  length_flatten_le := by decide

/-- Every assignment of weight at most `3 / 2` falsifies `x₀`. -/
example : heavy ∈ (GapCMMSA 1 (3 / 2) 1).no := by
  refine mem_no_GapCMMSA_one.2 ⟨wellFormed_heavy, by norm_num, fun S hS hw => ?_⟩
  refine ⟨[[(0, true)]], List.mem_singleton_self _, ?_⟩
  by_cases h0 : 0 ∈ S
  · have hle : heavy.weight {0} ≤ heavy.weight S :=
      Finset.sum_le_sum_of_subset (Finset.singleton_subset_iff.2 h0)
    have h2 : heavy.weight {0} = 2 := by decide
    have hth : heavy.threshold = 1 := rfl
    rw [h2] at hle
    rw [hth] at hw
    have : (2 : ℝ) ≤ heavy.weight S := by exact_mod_cast hle
    norm_num at hw
    linarith
  · simp [DNF.eval, Term.eval, Literal.eval, h0]

/-- The weights matter: with weight `1` the same formula is a yes-instance. -/
example : (⟨[1], 1, [[[(0, true)]]]⟩ : CMMSAInstance) ∈ (GapCMMSA 1 (3 / 2) 1).yes :=
  mem_yes_GapCMMSA.2 ⟨⟨by decide, by decide, by decide, by decide, by decide, by decide,
    by decide⟩, {0}, by decide, by decide, by decide⟩

/-- Two formulas `x₀` and `x₁` of weight `1` each, at threshold `1`: an assignment of weight at
most `3 / 2` sets at most one variable, so it satisfies fewer than `3 / 4` of the formulas. -/
def pair : CMMSAInstance :=
  ⟨[1, 1], 1, [[[(0, true)]], [[(1, true)]]]⟩

example : pair ∈ (GapCMMSA 1 (3 / 2) (3 / 4)).no := by
  refine mem_no_GapCMMSA.2 ⟨⟨by decide, by decide, by decide, by decide, by decide, by decide,
    by decide⟩, by norm_num, by norm_num, fun S hS hw => ?_⟩
  have hpair : pair.formulas.length = 2 := rfl
  rw [hpair]
  have hth : pair.threshold = 1 := rfl
  rw [hth] at hw
  -- `S` is a subset of `{0, 1}` of weight at most `1`, so it misses `0` or `1`.
  have hmiss : 0 ∉ S ∨ 1 ∉ S := by
    by_contra h
    simp only [not_or, not_not] at h
    have hle : pair.weight {0, 1} ≤ pair.weight S :=
      Finset.sum_le_sum_of_subset (Finset.insert_subset_iff.2 ⟨h.1,
        Finset.singleton_subset_iff.2 h.2⟩)
    have h2 : pair.weight {0, 1} = 2 := by decide
    have : (2 : ℝ) ≤ pair.weight S := by exact_mod_cast h2 ▸ hle
    norm_num at hw
    linarith
  have hcount : pair.satCount S ≤ 1 := by
    rcases hmiss with h | h <;>
      simp only [CMMSAInstance.satCount, DNF.eval, pair, List.any_cons, Term.eval, List.all_cons,
        Literal.eval, h, decide_false, beq_true, List.all_nil, Bool.and_true, List.any_nil,
        Bool.or_self, Bool.false_eq_true, not_false_eq_true, List.countP_cons_of_neg,
        List.countP_cons, List.countP_nil, Bool.or_false, decide_eq_true_eq, zero_add] <;>
        split <;> simp
  have : (pair.satCount S : ℝ) ≤ 1 := by exact_mod_cast hcount
  linarith

/-! ### Sizes and monotonicity in `Δ` -/

/-- The parts of `small` are bounded by its encoding, whose length the bounds do not need. -/
example : small.formulas.length ≤ (CMMSAInstance.encoding small).length ∧
    small.weights.length ≤ (CMMSAInstance.encoding small).length ∧
    (∀ w ∈ small.weights, w ≤ (CMMSAInstance.encoding small).length) ∧
    small.threshold ≤ (CMMSAInstance.encoding small).length :=
  ⟨small.length_formulas_le, small.length_weights_le, fun _ => small.le_of_mem_weights,
    small.threshold_le⟩

/-- A yes-instance for `Δ = 2` stays one for `Δ = 5`. -/
example : small ∈ (GapCMMSA 5 5 (1 / 2)).yes :=
  GapCMMSA.yes_mono (by decide) <|
    mem_yes_GapCMMSA.2 ⟨wellFormed_small, {0}, by decide, by decide, by decide⟩

/-- A no-instance for `Δ = 1` stays one for `Δ = 3`. -/
example (h : heavy ∈ (GapCMMSA 1 (3 / 2) 1).no) : heavy ∈ (GapCMMSA 3 (3 / 2) 1).no :=
  GapCMMSA.no_mono (by decide) h

end CslibFrontierTests.CMMSA

end CslibFrontierTests.Merged.CMMSA

namespace CslibFrontierTests.Merged.CMMSAEvaluator

namespace CslibFrontierTests.CMMSAEvaluator

open Cslib Cslib.Complexity Cslib.PartialMCSP.FromCMMSA

/-! Three formulas `x₀`, `¬x₀`, `x₀` over one variable of weight `2`, with `Δ = k = λ = 1`. The
formula index takes `⌈log₂ 3⌉ = 2` bits, and slot `(0, 0)` holds a seed of `W = ℓ 0 = 1` bit and
a mask, so inputs have `4` bits: the index in bits `0, 1`, the seed in bit `2` and the mask in
bit `3`. Index `3` is not a formula, so its entries are undefined. -/

/-- Three one-literal formulas over one variable of weight `2`. -/
def small : CMMSAInstance := ⟨[2], 1, [[[(0, true)]], [[(0, false)]], [[(0, true)]]]⟩

example : inputLength small 1 1 1 = 4 := by decide

/-- The function of variable `0` is the identity on its one input bit. -/
def f₀ : VarFunctions small 1 := fun v y => if h : 0 < varLength small 1 v then y ⟨0, h⟩ else false

example : tables f₀ = [[false, true]] := by decide

/-- The entry at `x` is the mask plus `f₀` at the seed: here bit `3` plus bit `2` of `x`. -/
example : tableN small 1 1 1 [[false, true]] =
    [some false, some false, some false, none, some true, some true, some true, none,
      some true, some true, some true, none, some false, some false, some false, none] := by
  decide

/-- A table for `f₀` produces the table of `toInstance`. -/
example : tableN small 1 1 1 [[false, true]] = List.ofFn (toInstance small 1 1 1 1 f₀).table := by
  rw [← show tables f₀ = [[false, true]] by decide]
  exact tableN_tables f₀ 1

/-- The table of `f₀` must be in `equivFin` order: the swapped table is not a table of `f₀`. -/
example : ¬ IsVarTable small 1 f₀ [[true, false]] 0 := fun h => by
  have h0 := h fun _ => false
  revert h0
  decide

/-! Strides: one formula with terms `x₀ x₁` and `¬x₁` over variables of weights `1` and `2`, with
`Δ = k = 2` and `λ = 1`. Then `ℓ 0 = 0`, `ℓ 1 = W = 1`, the index takes no bits and each slot has
`k W + 1 = 3` bits, the two seeds then the mask. Slot `(t, q)` starts at bit `3 (q + 2 t)`, so
inputs have `12` bits. With `f 0 = true` and `f 1` the identity, the slots of term `0` contribute
bit `2` (the two seeds of variable `0` cancel) and bits `3, 4, 5`, and term `1` has bits `6, 7, 8`;
slot `(1, 1)`, bits `9` to `11`, is not occupied. -/

/-- One formula with two terms over variables of weights `1` and `2`. -/
def strides : CMMSAInstance := ⟨[1, 2], 1, [[[(0, true), (1, true)], [(1, false)]]]⟩

example : inputLength strides 2 2 1 = 12 := by decide

/-- `f 0` is the constant `true` on no inputs and `f 1` is the identity on one input. -/
def f₁ : VarFunctions strides 1 := fun v y =>
  if h : 0 < varLength strides 1 v then y ⟨0, h⟩ else true

example : tables f₁ = [[true], [false, true]] := by decide

/-- At `0` both term parities are `0`. Bit `2` alone gives parities `1, 0`; bits `2, 6` give `1, 1`;
bits `3, 7` (the first seed of slot `(0, 1)` and the second seed of slot `(1, 0)`) give `1, 1`;
bits `4, 5` give `0, 0`; and bit `9`, in the unoccupied slot `(1, 1)`, is not read. -/
example : [0, 4, 68, 136, 48, 512].map (entryN strides 2 2 1 [[true], [false, true]]) =
    [some false, none, some true, some true, some false, some false] := by
  decide

/-- The strides agree with `toInstance`, read off the input bits directly. -/
example : (toInstance strides 2 2 1 1 f₁).table ⟨136, by decide⟩ = some true := by decide

/-- Term parities need only the tables of the term's own variables: here an arbitrary table list
`T` that has the table of `f v` at every variable `v` of term `t`. -/
example {I : CMMSAInstance} {Δ k lam : ℕ} (f : VarFunctions I lam) (T : List (List Bool))
    (x : Fin (2 ^ inputLength I Δ k lam)) (t : Fin Δ)
    (hT : ∀ q : Fin Δ, (q : ℕ) < (term I ((x : ℕ) % 2 ^ indexWidth I) t).length →
      T.getD (var I ((x : ℕ) % 2 ^ indexWidth I) t q) [] =
        varTable f (var I ((x : ℕ) % 2 ^ indexWidth I) t q)) :
    termParityN I Δ k lam T x t = termParity f ((BitString.equivFin _).symm x) t :=
  termParityN_eq x t fun q hq => .of_getD_eq (hT q hq)

end CslibFrontierTests.CMMSAEvaluator

end CslibFrontierTests.Merged.CMMSAEvaluator

namespace CslibFrontierTests.Merged.CMMSAEvaluatorPolyTime

namespace CslibFrontierTests.CMMSAEvaluatorPolyTime

open Cslib Cslib.Complexity Cslib.PartialMCSP.FromCMMSA Turing.MultiTapeTM

/-- With every variable function constantly `false`, the empty list has the table of every
variable, so the partial MCSP instance is polynomial-time in the CMMSA instance alone. -/
example (Δ k P : ℕ) :
    ComputableInPolyTime (fun I : CMMSAInstance => toInstance I Δ k 1 P fun _ _ => false)
      CMMSAInstance.encoding PartialMCSP.enc :=
  computableInPolyTime_toInstance (T := fun _ => []) Δ k P ComputableInPolyTime.id'
    (ComputableInPolyTime.const 1) (ComputableInPolyTime.const []) fun _ v y => by
      simp [evalVar]

/-- The per-entry parity composes with projections out of a larger context by `fun_prop`: here the
instance, `λ` and the tables form one component and the input `x` and the term `t` another. -/
example (Δ k : ℕ) :
    ComputableInPolyTime
      (fun p : ((CMMSAInstance × ℕ) × List (List Bool)) × (ℕ × ℕ) =>
        termParityN p.1.1.1 Δ k p.1.1.2 p.1.2 p.2.1 p.2.2)
      (encProd (encProd (encProd CMMSAInstance.encoding encUnary) (encList encBits))
        (encProd encNat encUnary)) encBool := by
  fun_prop

/-- The same context gives the entries. -/
example (Δ k : ℕ) :
    ComputableInPolyTime
      (fun p : ((CMMSAInstance × ℕ) × List (List Bool)) × ℕ =>
        entryN p.1.1.1 Δ k p.1.1.2 p.1.2 p.2)
      (encProd (encProd (encProd CMMSAInstance.encoding encUnary) (encList encBits)) encNat)
      (encSilentOption encBool) := by
  fun_prop

/-- The shape a client mapping over the entries meets: an abstract context with the instance,
`λ` and the tables given by certificates, and the input `x` arriving in unary from `mapWithInput`
over `List.range`. -/
example {γ : Type} {enc : γ ↪ List Bool} {I : γ → CMMSAInstance} {lam : γ → ℕ}
    {T : γ → List (List Bool)} (Δ k : ℕ)
    (hI : ComputableInPolyTime I enc CMMSAInstance.encoding)
    (hlam : ComputableInPolyTime lam enc encUnary)
    (hT : ComputableInPolyTime T enc (encList encBits)) :
    ComputableInPolyTime
      (fun p : γ × (ℕ × ℕ) => termParityN (I p.1) Δ k (lam p.1) (T p.1) p.2.1 p.2.2)
      (encProd enc (encProd encUnary encUnary)) encBool := by
  fun_prop

/-- The bound on the number of entries holds for every instance, here one with no formulas and a
weight of `0`. -/
example (Δ k lam : ℕ) : 2 ^ inputLength ⟨[0], 0, []⟩ Δ k lam ≤ 2 * (2 ^ k * 2) ^ (Δ * Δ) := by
  have h : maxWeight ⟨[0], 0, []⟩ = 0 := Nat.le_zero.1 (maxWeight_le (by simp))
  simpa [h] using two_pow_inputLength_le ⟨[0], 0, []⟩ Δ k lam

end CslibFrontierTests.CMMSAEvaluatorPolyTime

end CslibFrontierTests.Merged.CMMSAEvaluatorPolyTime

section SoundnessWitnesses

open Cslib Cslib.Complexity Cslib.Logic.PL Cslib.PartialMCSP.FromCMMSA Finset

-- Concrete `no`-instance of `GapCMMSA 1 (3 / 2) 1` and non-vacuous No-soundness parameter regime.
private abbrev noInstance : CMMSAInstance := ⟨[2], 1, [[[(0, true)]]]⟩

private theorem noInstance_mem_no : noInstance ∈ (GapCMMSA 1 (3 / 2) 1).no := by
  refine mem_no_GapCMMSA_one.2 ⟨⟨by simp, by simp, by simp, by simp, by simp, by simp, by simp⟩,
    by norm_num, fun S hS hw => ⟨_, List.mem_singleton_self _, ?_⟩⟩
  have h0 : 0 ∉ S := fun h0 => by
    have : S = {0} := Finset.eq_singleton_iff_unique_mem.2
      ⟨h0, fun v hv => by simpa using hS hv⟩
    simp [this, CMMSAInstance.weight] at hw
    norm_num at hw
  simp [DNF.eval, Term.eval, Literal.eval, h0]

open scoped Classical in
example : ∃ lam₀ : ℕ,
    ∀ I ∈ (GapCMMSA 1 (25 * Real.log 2 / (Real.log 2 - Real.binEntropy (1 / 4))) 1).no,
      ∀ N : ℕ, I.formulas.length ≤ N → I.weights.length ≤ N → (∀ w ∈ I.weights, w ≤ N) →
        ∀ lam, lam₀ * (N + 1) ^ 2 ≤ lam →
          3 * {f : VarFunctions I lam | toInstance I 1 1 lam 1 f ∈ PartialMCSP}.ncard ≤
            Fintype.card (VarFunctions I lam) := by
  have hγ : 0 < Real.log 2 - Real.binEntropy (1 / 4) :=
    sub_pos.2 (Real.binEntropy_lt_log_two.2 (by norm_num))
  refine three_mul_card_toInstance_mem_PartialMCSP_le 1 1 1 one_pos odd_one (δ₀ := 1 / 4)
    (by norm_num) (by norm_num) (by norm_num) ?_
  rw [div_mul_cancel₀ _ hγ.ne']
  have := Real.log_pos (one_lt_two (α := ℝ))
  norm_num
  linarith

end SoundnessWitnesses
