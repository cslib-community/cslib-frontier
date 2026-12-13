/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.Formula.Restriction
public import CslibFrontier.Computability.MCSP.PolynomialRestriction
public import CslibFrontier.Computability.MCSP.Restrictions
import CslibFrontier.Computability.Circuit.Boolean.Formula.PseudorandomShrinkage.Averaging
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Superlinear De Morgan formula lower bounds for exact MCSP

The number of true entries in an exact MCSP slice is bounded by the circuit description
count. Thus a restriction with an accepting completion must keep its formula dependent on
all but at most the description bit bound of its free inputs. This is the finite counting
argument underlying [HiraharaSanthanam2017, Section 4.2, Lemma 29, p. 7:13]. The Lean statement
assumes an accepted completion directly and uses the exact threshold slice and De Morgan
gate-count convention. The asymptotic bounds below use the `3/2` Subbotovskaya shrinkage estimate
with polynomial restriction rounds.

For truth tables of length `N = 2^m`, this gives an unconditional `Ω(N^(4/3))` leaf-size
lower bound at an explicit cubic circuit cutoff. Varying the cutoff coefficient gives
exponents approaching `3/2` for all sufficiently large arities.

## Main definitions

* `Cslib.MCSP.polynomialRestrictionCutoff` is the cubic circuit cutoff that admits the
  completions used by the asymptotic bounds.

## Main results

* `Cslib.MCSP.card_free_le_formulaSize_add_description`: a leaf-size lower bound after a
  partial assignment with an accepted completion, for an arbitrary circuit cutoff.
* `Cslib.MCSP.expect_card_free_le_formulaSize_add_description` averages the counting
  lower bound over independent polynomial restriction rounds.
* `Cslib.MCSP.formulaSize_slice_lower_bound` gives the finite bound at any threshold
  covering the explicit completion cost.
* `Cslib.MCSP.eventually_formulaSize_slice_ge_exponential` gives the parameterized
  lower bound for sufficiently large arities.
* `Cslib.MCSP.eventually_truthTableLength_pow_four_le_formulaSize_cube` gives
  the concrete exponent `4/3`.
-/

public section

namespace Cslib.MCSP

open Circuits Circuits.Boolean BitString Filter
open scoped BigOperators Finset

private theorem card_essentialPositions_le_formulaSize {n : ℕ} (f : BooleanFunction n)
    (free : Finset (Fin n)) :
    #(Restrictions.essentialPositions f free) ≤ formulaSize f := by
  classical
  obtain ⟨F, hF, hsize⟩ := exists_computes_leafSize_eq f
  rw [← hsize]
  let ess := Restrictions.essentialPositions f free
  have hpos (i : Fin n) (hi : i ∈ ess) : 1 ≤ F.leafSizeIn {i} := by
    obtain ⟨x, y, hxy, hne⟩ := (Restrictions.mem_essentialPositions.mp hi).2
    by_contra! h
    have hzero : F.leafSizeIn {i} = 0 := by omega
    apply hne
    rw [← hF x, ← hF y]
    exact (F.dependsOn_eval_of_leafSizeIn_eq_zero hzero interpretation)
      fun j hj => hxy j (by simpa using hj)
  calc #ess = ∑ _i ∈ ess, (1 : ℕ) := by simp
    _ ≤ ∑ i ∈ ess, F.leafSizeIn {i} := Finset.sum_le_sum hpos
    _ = F.leafSizeIn ess := Formula.sum_leafSizeIn_singleton ess F
    _ ≤ F.leafSize := Formula.leafSizeIn_le_leafSize _ _

/-- If an exact MCSP slice accepts a completion of a partial assignment, its restricted
De Morgan formula needs at least the number of free coordinates minus the circuit description
bit bound for the cutoff. The size measure is the number of input leaves. -/
theorem card_free_le_formulaSize_add_description (s : ℕ → ℕ) (m : ℕ)
    (ρ : BitString.PartialAssignment (Fin (2 ^ m))) {center : BitString (2 ^ m)}
    (hcenter : ρ.Agrees center) (haccept : (GapMCSP.yesSet s).slice (2 ^ m) center = true) :
    #ρ.free ≤ formulaSize ((GapMCSP.yesSet s).slice (2 ^ m) ∘ ρ.fill) +
      computableFunctionsLogBound m (s m) := by
  classical
  let f := (GapMCSP.yesSet s).slice (2 ^ m)
  have heq : (fun x => f (ρ.free.piecewise x center)) = f ∘ ρ.fill := by
    funext x
    congr 1
    funext i
    cases hi : ρ i with
    | none => simp [hi, BitString.PartialAssignment.mem_free]
    | some b =>
      have hc : center i = b := by
        have h := congrFun (BitString.PartialAssignment.agrees_iff_fill_eq.mp hcenter) i
        simpa [hi] using h.symm
      simp [hi, hc, BitString.PartialAssignment.mem_free]
  have h := Restrictions.mcsp_slice_restriction_loss s m center ρ.free haccept
  change #ρ.free ≤ #(Restrictions.essentialPositions (fun x => f (ρ.free.piecewise x center))
    ρ.free) + _ at h
  rw [heq] at h
  exact h.trans (add_le_add (card_essentialPositions_le_formulaSize (f ∘ ρ.fill) ρ.free) le_rfl)

/-- For a list of polynomial restriction rounds, a cutoff covering the explicit circuit budget
accepts the zero completion. Consequently the restricted formula has at least one leaf for each
free position except for the loss accounted for by the circuit description bound. -/
private theorem card_free_polynomialRestrictions_le_formulaSize_add_description
    (s : ℕ → ℕ) {m d : ℕ} (b : Fin m) (cs : List (Fin d → BinaryField m))
    (hcutoff : 1 + cs.length * (2 * (m + d * (13 * m ^ 2 + 8 * m)) + 4 * b.val + 6) ≤ s m) :
    #(polynomialRestrictions b.pos.ne' b cs).free ≤
      formulaSize ((GapMCSP.yesSet s).slice (2 ^ m) ∘
        (polynomialRestrictions b.pos.ne' b cs).fill) +
        computableFunctionsLogBound m (s m) := by
  apply card_free_le_formulaSize_add_description s m _ (PartialAssignment.agrees_fill _ _)
  exact GapMCSP.slice_yesSet_eq_true_iff.mpr
    ((complexity_polynomialRestrictions_fill_false_le b.pos.ne' b cs).trans hcutoff)

/-- For independent seed vectors, the expected formula size after restriction, plus the
description bound, is at least the expected number of surviving coordinates. -/
theorem expect_card_free_le_formulaSize_add_description
    (s : ℕ → ℕ) {m d : ℕ} (hd : 1 ≤ d) (b : Fin m) (r : ℕ)
    (hcutoff : 1 + r * (2 * (m + d * (13 * m ^ 2 + 8 * m)) + 4 * b.val + 6) ≤ s m) :
    (2 : ℚ≥0) ^ m * (((2 : ℚ≥0) ^ b.val)⁻¹) ^ r ≤
      (𝔼 cs : Fin r → Fin d → BinaryField m,
        (formulaSize ((GapMCSP.yesSet s).slice (2 ^ m) ∘
          (polynomialRestrictions b.pos.ne' b (List.ofFn cs)).fill) : ℚ≥0)) +
      computableFunctionsLogBound m (s m) := by
  classical
  rw [← expect_card_free_polynomialRestrictions_eq b.pos.ne' hd b r,
    ← Fintype.expect_const (ι := Fin r → Fin d → BinaryField m)
      (computableFunctionsLogBound m (s m) : ℚ≥0),
    ← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun cs _ => ?_
  exact_mod_cast card_free_polynomialRestrictions_le_formulaSize_add_description
    s b (List.ofFn cs) (by simpa using hcutoff)

/-- Iterate a uniform one-round formula-size estimate over independent polynomial seeds. -/
private theorem expect_formulaSize_polynomialRestrictions_le_of_round
    {m d : ℕ} (b : Fin m) (a c : ℚ≥0)
    (hround : ∀ g : BooleanFunction (2 ^ m),
      (𝔼 k : Fin d → BinaryField m,
        (formulaSize (g ∘ (polynomialRestriction b.pos.ne' k b).fill) : ℚ≥0)) ≤
        a * formulaSize g + c)
    (r : ℕ) (g : BooleanFunction (2 ^ m)) :
    (𝔼 ks : Fin r → Fin d → BinaryField m,
      (formulaSize (g ∘ (polynomialRestrictions b.pos.ne' b (List.ofFn ks)).fill) : ℚ≥0)) ≤
      a ^ r * formulaSize g + c * ∑ j ∈ Finset.range r, a ^ j := by
  induction r generalizing g with
  | zero =>
    simp [Function.comp_def]
  | succ r ih =>
    rw [Fin.expect_univ_cons]
    have hsplit (k : Fin d → BinaryField m) (ks : Fin r → Fin d → BinaryField m) :
        g ∘ (polynomialRestrictions b.pos.ne' b (List.ofFn (Fin.cons k ks))).fill =
          (g ∘ (polynomialRestriction b.pos.ne' k b).fill) ∘
            (polynomialRestrictions b.pos.ne' b (List.ofFn ks)).fill := by
      funext x
      simp only [Function.comp_apply, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ,
        fill_polynomialRestrictions, List.foldr_cons]
    simp_rw [hsplit]
    calc
      _ ≤ 𝔼 k : Fin d → BinaryField m,
          (a ^ r * formulaSize (g ∘ (polynomialRestriction b.pos.ne' k b).fill) +
            c * ∑ j ∈ Finset.range r, a ^ j) :=
        Finset.expect_le_expect fun k _ => ih (g ∘ (polynomialRestriction b.pos.ne' k b).fill)
      _ ≤ a ^ r * (a * formulaSize g + c) + c * ∑ j ∈ Finset.range r, a ^ j := by
        rw [Finset.expect_add_distrib, ← Finset.mul_expect, Fintype.expect_const]
        gcongr
        exact hround g
      _ = _ := by
        rw [pow_succ, Finset.sum_range_succ]
        ring

private theorem sum_range_pow_le_two (a : ℚ≥0) (ha : a ≤ 1 / 2) (r : ℕ) :
    (∑ j ∈ Finset.range r, a ^ j) ≤ 2 := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ', pow_zero]
    simp_rw [pow_succ']
    rw [← Finset.mul_sum]
    calc
      _ ≤ (1 / 2 : ℚ≥0) * 2 + 1 := by gcongr
      _ = _ := by norm_num

/-- Shrinkage-agnostic round-iteration lower bound for exact MCSP. -/
theorem formulaSize_slice_lower_bound_of_round
    (s : ℕ → ℕ) {m d : ℕ} (hd : 1 ≤ d) (b : Fin m)
    (a c : ℚ≥0) (ha : a ≤ 1 / 2)
    (hround : ∀ g : BooleanFunction (2 ^ m),
      (𝔼 k : Fin d → BinaryField m,
        (formulaSize (g ∘ (polynomialRestriction b.pos.ne' k b).fill) : ℚ≥0)) ≤
        a * formulaSize g + c)
    (r : ℕ)
    (hcutoff : 1 + r * (2 * (m + d * (13 * m ^ 2 + 8 * m)) + 4 * b.val + 6) ≤ s m) :
    (2 : ℚ≥0) ^ m * (((2 : ℚ≥0) ^ b.val)⁻¹) ^ r ≤
      a ^ r * formulaSize ((GapMCSP.yesSet s).slice (2 ^ m)) +
        (computableFunctionsLogBound m (s m) : ℚ≥0) + 2 * c := by
  have hlo := expect_card_free_le_formulaSize_add_description s hd b r hcutoff
  have hup := expect_formulaSize_polynomialRestrictions_le_of_round b a c hround r
    ((GapMCSP.yesSet s).slice (2 ^ m))
  have hsum : c * (∑ j ∈ Finset.range r, a ^ j) ≤ 2 * c :=
    (mul_le_mul_of_nonneg_left (sum_range_pow_le_two a ha r) (by positivity)).trans_eq
      (mul_comm c 2)
  refine (hlo.trans (add_le_add hup le_rfl)).trans ?_
  exact (add_le_add (add_le_add le_rfl hsum) le_rfl).trans_eq (by ring)

/-- Convenience wrapper around `formulaSize_slice_lower_bound_of_round` supplying the common
`decodeRestrictionWord` marginal probabilities, `d`-wise independence of polynomial restriction
words, and `num / den ≤ 1 / 2` from `2 * num ≤ den`. -/
theorem formulaSize_slice_lower_bound_of_hash_round
    (s : ℕ → ℕ) {m d : ℕ} (hd1 : 1 ≤ d) (b : Fin m)
    {num den : ℚ≥0} (hshrink : 2 * num ≤ den) (c : ℚ≥0)
    (hround : ∀ (q : ℚ≥0),
      (𝔼 w : Cslib.BitString m,
        if decodeRestrictionWord b w = none then (1 : ℚ≥0) else 0) = ((2 : ℚ≥0) ^ (b : ℕ))⁻¹ →
      (∀ v, (𝔼 w : Cslib.BitString m,
        if decodeRestrictionWord b w = some v then (1 : ℚ≥0) else 0) = q) →
      Probability.IsKWiseIndependentHash d
        (fun j : Fin d → BinaryField m => fun i : Fin (2 ^ m) =>
          polynomialHashWord b.pos.ne' j ((Cslib.BitString.equivFin m).symm i)) →
      ∀ f : BooleanFunction (2 ^ m),
        (𝔼 j : Fin d → BinaryField m,
          (formulaSize (f ∘ Cslib.BitString.PartialAssignment.fill
            (fun i => decodeRestrictionWord b
              (polynomialHashWord b.pos.ne' j ((Cslib.BitString.equivFin m).symm i)))) : ℚ≥0)) ≤
          (num / den) * formulaSize f + c)
    (r : ℕ) (hcutoff : 1 + r * (2 * (m + d * (13 * m ^ 2 + 8 * m)) + 4 * (b : ℕ) + 6) ≤ s m) :
    (2 : ℚ≥0) ^ m * (((2 : ℚ≥0) ^ (b : ℕ))⁻¹) ^ r ≤
      (num / den) ^ r * formulaSize ((GapMCSP.yesSet s).slice (2 ^ m)) +
        (computableFunctionsLogBound m (s m) : ℚ≥0) + 2 * c := by
  have ha : num / den ≤ 1 / 2 := by
    rcases eq_or_ne den 0 with rfl | hden
    · simp
    · rw [div_le_iff₀ (pos_iff_ne_zero.mpr hden)]
      calc num = (2 * num) * (1 / 2) := by ring
        _ ≤ den * (1 / 2) := by gcongr
        _ = (1 / 2 : ℚ≥0) * den := by ring
  exact formulaSize_slice_lower_bound_of_round s hd1 b (num / den) c ha
    (fun f => hround _ (expect_decodeRestrictionWord_none b)
      (expect_decodeRestrictionWord_some_eq b)
      (isKWiseIndependentHash_polynomialRestriction_words (d := d) b.pos.ne') f)
    r hcutoff

/-- Finite formula lower bound for the exact threshold slice. The budget permits each
polynomial restriction to have an accepted completion, and the factor multiplying the formula
size is the bound obtained by iterating the checked one-round shrinkage inequality. -/
theorem formulaSize_slice_lower_bound
    (s : ℕ → ℕ) {m k : ℕ} (hk : 2 ≤ k) (hm : 2 * k < m) (r : ℕ)
    (hcutoff :
      1 + r * (2 * (m + 2 ^ (3 * k) * (13 * m ^ 2 + 8 * m)) + 4 * (2 * k) + 6) ≤ s m) :
    (2 : ℚ≥0) ^ m * (((2 : ℚ≥0) ^ (2 * k))⁻¹) ^ r ≤
      (19 / (2 : ℚ≥0) ^ (3 * k)) ^ r *
        formulaSize ((GapMCSP.yesSet s).slice (2 ^ m)) +
      (computableFunctionsLogBound m (s m) : ℚ≥0) + 8 := by
  let P : ℚ≥0 := 2 ^ k
  have hP : 1 ≤ P := one_le_pow₀ (by decide : (1 : ℚ≥0) ≤ 2)
  have hPow2 : P ^ 2 = (2 : ℚ≥0) ^ (2 * k) := by dsimp only [P]; rw [← pow_mul, Nat.mul_comm]
  have hPow3 : P ^ 3 = (2 : ℚ≥0) ^ (3 * k) := by dsimp only [P]; rw [← pow_mul, Nat.mul_comm]
  have hn : P ^ 2 ≤ ((2 ^ m : ℕ) : ℚ≥0) := by
    rw [hPow2, Nat.cast_pow, Nat.cast_ofNat]
    exact pow_le_pow_right₀ (by decide : (1 : ℚ≥0) ≤ 2) hm.le
  have hshrink : (2 : ℚ≥0) * 19 ≤ (2 : ℚ≥0) ^ (3 * k) :=
    (by norm_num : (2 : ℚ≥0) * 19 ≤ 2 ^ 6).trans
      (pow_le_pow_right₀ (by decide : (1 : ℚ≥0) ≤ 2) (by omega))
  simpa only [show (2 : ℚ≥0) * 4 = 8 by norm_num] using
    formulaSize_slice_lower_bound_of_hash_round s (d := 2 ^ (3 * k))
      (Nat.one_le_pow _ 2 (by decide)) ⟨2 * k, hm⟩ hshrink 4
      (fun _ hfree hfixed hhash f => by
        simpa only [hPow3] using expect_formulaSize_comp_hashFill_le hhash
          (decodeRestrictionWord ⟨2 * k, hm⟩) (lt_of_lt_of_le (by decide) hP) hn
          (by rw [hPow3]; norm_cast) (by simpa only [hPow2] using hfree) hfixed f)
      r hcutoff

/-- A cubic cutoff that admits zero completions of up to `m` polynomial restriction rounds
with `2^(3*k)` coefficients and a `2*k`-bit prefix. -/
@[expose] def polynomialRestrictionCutoff (k m : ℕ) : ℕ :=
  1 + m * (2 * (m + 2 ^ (3 * k) * (13 * m ^ 2 + 8 * m)) + 8 * k + 6)

private theorem description_with_slack_eventually (k : ℕ) :
    ∀ᶠ m in atTop, 2 * (computableFunctionsLogBound m (polynomialRestrictionCutoff k m) + 8) ≤
      2 ^ (m / (2 * k + 1)) := by
  let A := 2 * k + 1
  let M (r : ℕ) : ℕ := A * (r + 1)
  let s := polynomialRestrictionCutoff k
  have hp : PolynomiallyBounded
      (fun r => 2 * ((s (M r) + 1) * (2 * (M r + s (M r) + 1) + 3) + 8)) := by
    dsimp [s, M, polynomialRestrictionCutoff]
    fun_prop
  have hdiv : Tendsto (fun m : ℕ => m / A) atTop atTop :=
    Nat.tendsto_div_const_atTop (by dsimp [A]; omega)
  filter_upwards [hdiv.eventually hp.eventually_lt_two_pow] with m hm
  let r := m / A
  have hM : m ≤ M r := by
    have hmod := Nat.mod_lt m (show 0 < A by dsimp [A]; omega)
    have h := Nat.mod_add_div m A
    change m ≤ A * (m / A + 1)
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have hs : s m ≤ s (M r) := by
    dsimp [s, polynomialRestrictionCutoff]
    gcongr
  calc
    _ ≤ 2 * ((s m + 1) * (2 * (m + s m + 1) + 3) + 8) := by
      gcongr
      exact computableFunctionsLogBound_le_poly _ _
    _ ≤ 2 * ((s (M r) + 1) * (2 * (M r + s (M r) + 1) + 3) + 8) := by gcongr
    _ ≤ _ := hm.le

private theorem survival_expectation_lower_bound {m b r : ℕ} (hm' : (b + 1) * r ≤ m) :
    (2 : ℚ≥0) ^ r ≤ (2 : ℚ≥0) ^ m * (((2 : ℚ≥0) ^ b)⁻¹) ^ r := by
  calc
    _ = (2 : ℚ≥0) ^ ((b + 1) * r) * (((2 : ℚ≥0) ^ b)⁻¹) ^ r := by
      simp only [Nat.add_mul, one_mul, pow_add, inv_pow, ← pow_mul]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by decide : (1 : ℚ≥0) ≤ 2) hm') (by positivity)

/-- Exponential formula-size lower bound from a round-shrinkage inequality once description
complexity is at most `(2 : ℚ≥0) ^ r / 2` and `a ≤ ((2 : ℚ≥0) ^ u)⁻¹`. -/
theorem formulaSize_ge_pow_of_round_bound {m b r u c : ℕ} {a : ℚ≥0} {s : ℕ → ℕ}
    (hr : 1 ≤ r) (hm' : (b + 1) * r ≤ m) (ha : a ≤ ((2 : ℚ≥0) ^ u)⁻¹)
    (hdesc : 2 * (computableFunctionsLogBound m (s m) + c) ≤ 2 ^ r)
    (hlo : (2 : ℚ≥0) ^ m * (((2 : ℚ≥0) ^ b)⁻¹) ^ r ≤
      a ^ r * formulaSize ((GapMCSP.yesSet s).slice (2 ^ m)) +
        (computableFunctionsLogBound m (s m) : ℚ≥0) + c) :
    2 ^ ((u + 1) * r - 1) ≤ formulaSize ((GapMCSP.yesSet s).slice (2 ^ m)) := by
  let L := formulaSize ((GapMCSP.yesSet s).slice (2 ^ m))
  let d : ℚ≥0 := (2 : ℚ≥0) ^ u
  have hd_pos : 0 < d := by dsimp [d]; positivity
  have hlo' : (2 : ℚ≥0) ^ r ≤
      a ^ r * L + ((computableFunctionsLogBound m (s m) : ℚ≥0) + c) := by
    simpa only [add_assoc] using (survival_expectation_lower_bound hm').trans hlo
  have hD : (computableFunctionsLogBound m (s m) : ℚ≥0) + c ≤ (2 : ℚ≥0) ^ r / 2 := by
    apply (le_div_iff₀ (by decide : (0 : ℚ≥0) < 2)).mpr
    rw [mul_comm]
    exact_mod_cast hdesc
  have hhalf : (2 : ℚ≥0) ^ r / 2 ≤ (d⁻¹) ^ r * L := by
    apply (add_le_add_iff_right ((2 : ℚ≥0) ^ r / 2)).mp
    calc (2 : ℚ≥0) ^ r / 2 + (2 : ℚ≥0) ^ r / 2 = (2 : ℚ≥0) ^ r := by ring
      _ ≤ a ^ r * L + ((computableFunctionsLogBound m (s m) : ℚ≥0) + c) := hlo'
      _ ≤ (d⁻¹) ^ r * L + (2 : ℚ≥0) ^ r / 2 := by gcongr
  have hfinal : (2 : ℚ≥0) ^ r / 2 * d ^ r ≤ L := by
    calc (2 : ℚ≥0) ^ r / 2 * d ^ r
      _ ≤ (d⁻¹) ^ r * L * d ^ r := by gcongr
      _ = L := by rw [inv_pow]; field_simp
  have hpow : (2 : ℚ≥0) ^ r / 2 = (2 : ℚ≥0) ^ (r - 1) := by
    nth_rw 1 [show r = (r - 1) + 1 by omega]
    rw [pow_succ]
    field_simp
  rw [hpow, show d ^ r = (2 : ℚ≥0) ^ (u * r) by simp only [d, pow_mul], ← pow_add,
    show r - 1 + u * r = (u + 1) * r - 1 by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_comm (u * r) r, Nat.sub_add_comm hr]] at hfinal
  exact_mod_cast hfinal

/-- Write `r = m / (2*k+1)` for the number of rounds at arity `m`. Exact MCSP at the
stated cubic cutoff needs at least `2^((3*k-4)*r-1)` De Morgan formula leaves for all
sufficiently large `m`. For fixed `k ≥ 6` the exponent in the truth-table length is
superlinear and tends to `3/2` as `k` increases. -/
theorem eventually_formulaSize_slice_ge_exponential (k : ℕ) (hk : 2 ≤ k) :
    ∀ᶠ m in atTop, 2 ^ ((3 * k - 4) * (m / (2 * k + 1)) - 1) ≤
      formulaSize ((GapMCSP.yesSet (polynomialRestrictionCutoff k)).slice (2 ^ m)) := by
  have hrdiv : Tendsto (fun m : ℕ => m / (2 * k + 1)) atTop atTop :=
    Nat.tendsto_div_const_atTop (by omega)
  filter_upwards [description_with_slack_eventually k,
    hrdiv.eventually (eventually_ge_atTop (1 : ℕ))] with m hdesc hr
  let r := m / (2 * k + 1)
  change 1 ≤ r at hr
  have hm' : (2 * k + 1) * r ≤ m := Nat.mul_div_le _ _
  let s := polynomialRestrictionCutoff k
  have hm : 2 * k < m := by
    have := Nat.mul_le_mul_left (2 * k + 1) hr
    simp only [Nat.mul_one] at this
    omega
  have hrm : r ≤ m := Nat.div_le_self _ _
  have hcut : 1 + r * (2 * (m + 2 ^ (3 * k) * (13 * m ^ 2 + 8 * m)) +
      4 * (2 * k) + 6) ≤ s m := by
    simp only [s, polynomialRestrictionCutoff, show 4 * (2 * k) = 8 * k by omega]
    gcongr
  have hlo := formulaSize_slice_lower_bound s (m := m) (k := k) hk hm r hcut
  have ha : (19 : ℚ≥0) / (2 : ℚ≥0) ^ (3 * k) ≤ ((2 : ℚ≥0) ^ (3 * k - 5))⁻¹ := by
    have he : (3 * k - 5) + 5 = 3 * k := by omega
    rw [← he, pow_add]
    apply (div_le_iff₀ (by positivity)).mpr
    field_simp
    calc (19 : ℚ≥0) * 2 ^ (3 * k - 5) ≤ (32 : ℚ≥0) * 2 ^ (3 * k - 5) := by gcongr; norm_num
      _ = 2 ^ (3 * k - 5) * 2 ^ 5 := by ring
  simpa only [show 3 * k - 5 + 1 = 3 * k - 4 by omega] using
    formulaSize_ge_pow_of_round_bound hr hm' ha hdesc hlo

/-- For truth-table length `N = 2^m` and the explicit cubic cutoff at `k = 16`, the De Morgan
leaf size `L` satisfies `N^4 ≤ 2^131 * L^3` for all sufficiently large `m`.
In particular this is an unconditional `Ω(N^(4/3))` formula lower bound. -/
theorem eventually_truthTableLength_pow_four_le_formulaSize_cube :
    ∀ᶠ m in atTop, (2 ^ m : ℕ) ^ 4 ≤
      2 ^ 131 * formulaSize
        ((GapMCSP.yesSet (polynomialRestrictionCutoff 16)).slice (2 ^ m)) ^ 3 := by
  filter_upwards [eventually_formulaSize_slice_ge_exponential 16 (by decide),
    eventually_ge_atTop (33 : ℕ)] with m h hm
  let r := m / 33
  let L := formulaSize ((GapMCSP.yesSet (polynomialRestrictionCutoff 16)).slice (2 ^ m))
  change 2 ^ (44 * r - 1) ≤ L at h
  have hr : 1 ≤ r := (Nat.le_div_iff_mul_le (by decide : 0 < 33)).mpr (by simpa using hm)
  have he : m * 4 ≤ 131 + (44 * r - 1) * 3 := by
    have hmod := Nat.mod_lt m (by decide : 0 < 33)
    have hsum : m % 33 + 33 * r = m := Nat.mod_add_div m 33
    omega
  calc
    (2 ^ m : ℕ) ^ 4 = 2 ^ (m * 4) := (pow_mul _ _ _).symm
    _ ≤ 2 ^ (131 + (44 * r - 1) * 3) := Nat.pow_le_pow_right (by decide) he
    _ = 2 ^ 131 * (2 ^ (44 * r - 1)) ^ 3 := by rw [pow_add, pow_mul]
    _ ≤ 2 ^ 131 * L ^ 3 := by gcongr

end Cslib.MCSP
