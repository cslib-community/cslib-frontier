/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.DecisionTree.Basic
public import CslibFrontier.Foundations.BooleanAnalysis.Fourier
public import CslibFrontier.Foundations.Data.BitString.PartialAssignment.RandomRestriction
public import CslibFrontier.Logics.Propositional.DNF
public import Mathlib.Data.Nat.Log
import CslibFrontier.Computability.Circuit.Boolean.Unbounded.BazziRazborovDNF
import CslibFrontier.Computability.DecisionTree.RestrictionSpectrum
import CslibFrontier.Computability.DecisionTree.Switching
import CslibFrontier.Foundations.BooleanAnalysis.LowDegreePart
import CslibFrontier.Foundations.BooleanAnalysis.SpectralConcentration
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Low-degree spectral norm and sparse concentration of a DNF

The last query of a canonical path needs only a position. Its answer is erased
when the decoder frees the queried coordinates, and no later stage needs its
end marker. Omitting these two bits saves a factor of four in the switching
bound at every positive depth. Summing the tails then controls the exponential
moment needed for [O'Donnell, Theorem 4.24][ODonnell2014].

## Main results

* `rpProb_complexity_ge_succ_le` bounds the positive tails under independent restrictions.
* `sum_abs_fourierCoeff_le_of_width` bounds the spectral norm through degree `k` by
  `2 (20 w)^k` for positive width bounds `w`. `empty_dnf_low_degree_sum_gt` tests width zero.
* `exists_card_le_sum_fourierCoeff_sq_le_of_width` gives sparse concentration.

## References

* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014], §4.4, pp. 100–102.
-/

public section

namespace Cslib.Logic.PL.DNF

open Cslib.BitString Cslib.DecisionTree Finset

variable {n w s : ℕ} {p : ℝ} {F : DNF (Fin n)}

private theorem decodeAux_last (F : DNF (Fin n)) (l : List (ℕ × Bool × Bool))
    (j : ℕ) (b e : Bool) (cur : Option (Term (Fin n))) (θ : PartialAssignment (Fin n))
    (Q : Finset (Fin n)) :
    F.decodeAux cur θ Q (l ++ [(j, false, false)]) =
      F.decodeAux cur θ Q (l ++ [(j, b, e)]) := by
  induction l generalizing cur θ Q with
  | nil =>
    simp only [List.nil_append, decodeAux]
    split
    · rfl
    · rename_i i _
      funext k
      by_cases hk : k ∈ insert i Q
      · simp [hk]
      · have hki : k ≠ i := fun h => hk (h ▸ mem_insert_self _ _)
        simp [hk, hki]
  | cons a l ih =>
    obtain ⟨i, x, y⟩ := a
    rw [List.cons_append, List.cons_append, decodeAux, decodeAux]
    split
    · rfl
    · exact ih _ _ _

private abbrev Code (w s : ℕ) := Fin w × (Fin s → Fin w × Bool × Bool)

private def expand (c : Code w s) : List (ℕ × Bool × Bool) :=
  (List.ofFn fun i => ((c.2 i).1.val, (c.2 i).2)) ++ [(c.1.val, false, false)]

private theorem exists_short_code (F : DNF (Fin n)) (θ : PartialAssignment (Fin n))
    (l : List (ℕ × Bool × Bool)) (hl : l.length = s + 1) (hw : ∀ a ∈ l, a.1 < w) :
    ∃ c : Code w s, F.decode θ (expand c) = F.decode θ l := by
  have hne : l ≠ [] := by rintro rfl; simp at hl
  obtain ⟨u, j, b, e, rfl⟩ : ∃ u j b e, l = u ++ [(j, b, e)] :=
    ⟨l.dropLast, (l.getLast hne).1, (l.getLast hne).2.1, (l.getLast hne).2.2,
      (List.dropLast_concat_getLast hne).symm⟩
  simp only [List.length_append, List.length_singleton, Nat.add_right_cancel_iff] at hl
  subst s
  refine ⟨(⟨j, hw (j, b, e) (by simp)⟩, fun i =>
    (⟨(u.get i).1, hw _ (List.mem_append_left _ (List.get_mem u i))⟩, (u.get i).2)), ?_⟩
  change F.decode θ (List.ofFn u.get ++ [(j, false, false)]) = _
  rw [List.ofFn_get]
  exact decodeAux_last F u j b e _ _ _

private theorem rpWeight_eq_pow (p : ℝ) (ρ : PartialAssignment (Fin n)) :
    rpWeight p ρ = p ^ #ρ.free * ((1 - p) / 2) ^ (n - #ρ.free) := by
  have h (i : Fin n) : rpCoordWeight p (ρ i) = if ρ i = none then p else (1 - p) / 2 := by
    cases ρ i <;> simp [rpCoordWeight]
  simp only [rpWeight, h, prod_ite, prod_const, PartialAssignment.free]
  have hc := card_filter_add_card_filter_not (s := univ) (fun i => ρ i = none)
  rw [card_univ, Fintype.card_fin] at hc
  rw [← Nat.sub_eq_of_eq_add' hc.symm]

private theorem rpWeight_ratio {ρ θ : PartialAssignment (Fin n)} (hp : p < 1)
    (h : #ρ.free = #θ.free + s) :
    rpWeight p ρ = (2 * p / (1 - p)) ^ s * rpWeight p θ := by
  have hn : #ρ.free ≤ n := (card_le_univ _).trans_eq (Fintype.card_fin _)
  rw [rpWeight_eq_pow, rpWeight_eq_pow, h, show n - #θ.free = n - (#θ.free + s) + s by omega,
    pow_add, pow_add]
  simp only [div_pow, mul_pow]
  have ht : 1 - p ≠ 0 := by linarith
  field_simp

private theorem exists_encoded (hw : ∀ t ∈ F, t.length ≤ w)
    (hF : ∀ t ∈ F, (t.map Prod.fst).Nodup) (ρ : PartialAssignment (Fin n))
    (hs : s + 1 ≤ complexity (fun x => F.eval (ρ.fill x))) :
    ∃ z : PartialAssignment (Fin n) × Code w s,
      F.decode z.1 (expand z.2) = ρ ∧ #ρ.free = #z.1.free + (s + 1) := by
  obtain ⟨x, hx⟩ : ∃ x, s + 1 ≤ F.pathLength ρ x := by
    by_contra! h
    exact hs.not_gt (complexity_lt_of_forall_pathLength_lt h)
  obtain ⟨c, hc⟩ := exists_short_code F (F.encode (s + 1) ρ x).1 _ (length_encode hx)
    (fun _ he => fst_lt_of_mem_encode hw _ _ _ he)
  refine ⟨((F.encode (s + 1) ρ x).1, c), hc.trans (decode_encode hF hx), ?_⟩
  exact (congrArg (· + (s + 1)) (card_free_encode hF hx) |>.trans
    (Nat.sub_add_cancel (hx.trans (pathLength_le_card_free hF ρ x)))).symm

/-- A length-`s + 1` path costs at most `w (4w)^s` codes. Each query multiplies the
weight ratio by `2p/(1−p)`. The saving on the final query applies at every positive depth. -/
theorem rpProb_complexity_ge_succ_le (hw : ∀ t ∈ F, t.length ≤ w)
    (hF : ∀ t ∈ F, (t.map Prod.fst).Nodup) (hp : 0 ≤ p) (hp' : p < 1) (s : ℕ) :
    rpProb p {ρ | s + 1 ≤ complexity (fun x => F.eval (ρ.fill x))} ≤
      (2 * p / (1 - p)) ^ (s + 1) * (w * (4 * (w : ℝ)) ^ s) := by
  let S : Finset (PartialAssignment (Fin n)) :=
    {ρ | s + 1 ≤ complexity (fun x => F.eval (ρ.fill x))}
  have h (ρ : S) := exists_encoded hw hF (s := s) ρ.val (mem_filter.mp ρ.property).2
  choose enc he hc using h
  let r := (2 * p / (1 - p)) ^ (s + 1)
  change ∑ ρ ∈ S, rpWeight p ρ ≤ _
  rw [← sum_attach S]
  calc
    _ ≤ ∑ z : PartialAssignment (Fin n) × Code w s, r * rpWeight p z.1 := by
      refine sum_le_sum_of_injOn enc ?_ (subset_univ _) ?_ ?_
      · intro a _ b _ hab
        exact Subtype.ext ((he a).symm.trans (by rw [hab, he]))
      · exact fun ρ _ => (rpWeight_ratio hp' (hc ρ)).le
      · intro z _ _
        exact mul_nonneg (pow_nonneg (div_nonneg (by positivity) (sub_nonneg.mpr hp'.le)) _)
          (rpWeight_nonneg hp hp'.le _)
    _ = _ := by
      rw [← mul_sum, Fintype.sum_prod_type_right]
      simp [sum_rpWeight, Code, r, mul_comm, mul_left_comm]

private theorem exp_tail_le (X : PartialAssignment (Fin n) → ℕ)
    (h : ∀ s : ℕ, rpProb p {ρ | s + 1 ≤ X ρ} ≤ 2 / 19 * (8 / 19) ^ s) (k : ℕ) :
    ∑ ρ, rpWeight p ρ * 2 ^ min (X ρ) k ≤ 1 + 2 / 3 * (1 - (16 / 19) ^ k) := by
  induction k with
  | zero => simp [sum_rpWeight]
  | succ k ih =>
    have step (ρ : PartialAssignment (Fin n)) :
        rpWeight p ρ * 2 ^ min (X ρ) (k + 1) =
          rpWeight p ρ * 2 ^ min (X ρ) k +
            2 ^ k * (if k + 1 ≤ X ρ then rpWeight p ρ else 0) := by
      split_ifs with hk
      · rw [min_eq_right hk, min_eq_right (by omega : k ≤ X ρ), pow_succ]
        ring
      · rw [min_eq_left (by omega : X ρ ≤ k + 1), min_eq_left (by omega : X ρ ≤ k)]
        ring
    simp_rw [step]
    rw [sum_add_distrib, ← mul_sum, ← sum_filter]
    refine (add_le_add ih (mul_le_mul_of_nonneg_left (h k) (by positivity))).trans ?_
    rw [mul_left_comm ((2 : ℝ) ^ k), ← mul_pow, show (2 : ℝ) * (8 / 19) = 16 / 19 by norm_num,
      pow_succ]
    exact le_of_eq (by ring)

private theorem tail_le (hw : ∀ t ∈ F, t.length ≤ w) (hF : ∀ t ∈ F, (t.map Prod.fst).Nodup)
    (hp : 0 ≤ p) (hp' : p < 1) (hr : 2 * p / (1 - p) * w ≤ 2 / 19) (s : ℕ) :
    rpProb p {ρ | s + 1 ≤ complexity (fun x => F.eval (ρ.fill x))} ≤
      2 / 19 * (8 / 19) ^ s := by
  refine (rpProb_complexity_ge_succ_le hw hF hp hp' s).trans ?_
  let r := 2 * p / (1 - p)
  have hr0 : 0 ≤ r := div_nonneg (by positivity) (sub_nonneg.mpr hp'.le)
  have he : r ^ (s + 1) * (w * (4 * (w : ℝ)) ^ s) =
      r * w * (4 * (r * w)) ^ s := by rw [pow_succ, mul_pow, mul_pow, mul_pow]; ring
  rw [he]
  have hb : 4 * (r * w) ≤ 8 / 19 := by unfold r; linarith
  exact mul_le_mul hr (pow_le_pow_left₀ (by positivity) hb s) (by positivity) (by norm_num)

/-- **Theorem 4.24** [O'Donnell][ODonnell2014]. For every positive upper bound `w`
on the lengths of the terms, the sum of absolute Fourier coefficients through
degree `k` is at most `2 (20 w)^k`. A zero bound cannot work at positive degrees
because the constant function has spectral norm one. -/
theorem sum_abs_fourierCoeff_le_of_width (hw : ∀ t ∈ F, t.length ≤ w) (hw' : 0 < w) (k : ℕ) :
    ∑ S : Finset (Fin n) with #S ≤ k, |fourierCoeff (fun x => signVal (F.eval x)) S| ≤
      2 * (20 * (w : ℝ)) ^ k := by
  let p := 1 / (20 * (w : ℝ))
  have hw1 : (1 : ℝ) ≤ w := by exact_mod_cast hw'
  have hp : 0 < p := by unfold p; positivity
  have hp' : p < 1 := (div_lt_iff₀ (by positivity : 0 < 20 * (w : ℝ))).mpr (by linarith)
  have hr : 2 * p / (1 - p) * w ≤ 2 / 19 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith : 0 < 1 - p)]
    unfold p
    field_simp
    linarith
  let X := fun ρ : PartialAssignment (Fin n) => complexity (fun x => F.eval (ρ.fill x))
  have hX (s : ℕ) : rpProb p {ρ | s + 1 ≤ X ρ} ≤ 2 / 19 * (8 / 19) ^ s := by
    simpa only [eval_clean] using tail_le (length_le_of_mem_clean hw)
      (fun _ ht => nodup_map_fst_of_mem_clean ht) hp.le hp' hr s
  have hm (ρ) : min (X ρ) n = X ρ :=
    min_eq_left ((complexity_le_card _).trans_eq (Fintype.card_fin n))
  have h := exp_tail_le X hX n
  simp_rw [hm] at h
  let g := fun x => signVal (F.eval x)
  have h2 : ∑ S, p ^ #S * |fourierCoeff g S| ≤ 2 := by
    refine (sum_pow_mul_abs_fourierCoeff_le hp.le hp'.le (fun x => F.eval x)).trans (h.trans ?_)
    linarith [show 0 ≤ ((16 : ℝ) / 19) ^ n by positivity]
  rw [show 2 * (20 * (w : ℝ)) ^ k = 2 / p ^ k by unfold p; rw [one_div, inv_pow, div_inv_eq_mul]]
  refine (le_div_iff₀' (pow_pos hp k)).mpr ?_
  rw [mul_sum]
  exact (sum_le_sum fun S hS => mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one hp.le hp'.le (mem_filter.mp hS).2) (abs_nonneg _)).trans
      ((sum_le_univ_sum_of_nonneg fun S =>
        mul_nonneg (pow_nonneg hp.le _) (abs_nonneg _)).trans h2)

/-- The empty DNF on a single bit witnesses the need for a positive width
bound in Theorem 4.24 if empty formulas are allowed. -/
theorem empty_dnf_low_degree_sum_gt :
    2 * (20 * (0 : ℝ)) ^ 1 <
      ∑ S : Finset (Fin 1) with #S ≤ 1,
        |fourierCoeff (fun x => signVal (eval x ([] : DNF (Fin 1)))) S| := by
  simp [fourierCoeff_const, abs_ite]

/-- **Theorem 4.25** [O'Donnell][ODonnell2014]. At width `w ≥ 2` and error
`0 < ε ≤ 1/2`, the explicit cardinality bound is `w ^ O(w log(1/ε))`.
We give half the error to the degree tail and half to the discarded small
coefficients of the low-degree part. -/
theorem exists_card_le_sum_fourierCoeff_sq_le_of_width (hw : ∀ t ∈ F, t.length ≤ w)
    (hw' : 0 < w) {ε : ℝ} (hε : 0 < ε) :
    let k := 68 * w * max 4 (Nat.clog 2 ⌈2 / (ε / 2)⌉₊) - 1
    ∃ T : Finset (Finset (Fin n)), (#T : ℝ) ≤ (2 * (20 * (w : ℝ)) ^ k) ^ 2 / (ε / 2) ∧
      ∑ S ∈ Tᶜ, fourierCoeff (fun x => signVal (F.eval x)) S ^ 2 ≤ ε := by
  intro k
  let f := fun x => signVal (F.eval x)
  have he := half_pos hε
  have ht : ∑ S with k < #S, fourierCoeff f S ^ 2 ≤ ε / 2 :=
    Circuits.Boolean.Unbounded.sum_fourierCoeff_sq_dnf_le_of_error F hw he
  obtain ⟨T, hcard, hsmall⟩ := exists_card_le_sum_fourierCoeff_sq_le (lowDegreePart k f) he
  refine ⟨T, hcard.trans (div_le_div_of_nonneg_right ?_ he.le), ?_⟩
  · apply pow_le_pow_left₀ (sum_nonneg fun _ _ => abs_nonneg _) _ 2
    simp only [fourierCoeff_lowDegreePart, apply_ite abs, abs_zero, ← sum_filter]
    exact sum_abs_fourierCoeff_le_of_width hw hw' k
  · rw [sum_filter] at ht
    calc
      _ ≤ ∑ S ∈ Tᶜ, (fourierCoeff (lowDegreePart k f) S ^ 2 +
          if k < #S then fourierCoeff f S ^ 2 else 0) := by
        apply sum_le_sum
        intro S _
        rw [fourierCoeff_lowDegreePart]
        by_cases hS : #S ≤ k <;> simp [hS, f, ← not_le]
      _ ≤ ε / 2 + ε / 2 := by
        rw [sum_add_distrib]
        exact add_le_add hsmall ((sum_le_univ_sum_of_nonneg fun S =>
          ite_nonneg (sq_nonneg _) le_rfl).trans ht)
      _ = ε := add_halves ε

end Cslib.Logic.PL.DNF
