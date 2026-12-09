/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.Lean.EditDistance.LCS
public import CslibFrontier.Computability.Complexity.FineGrained
import Mathlib.Tactic.Linarith

/-!
# Linear-size reduction from Orthogonal Vectors to LCS and indel edit distance

This module formalizes an unconditional, linear-size `O((N_A + N_B) · (d + 1))` combinatorial
reduction from Orthogonal Vectors (`Cslib.Complexity.OV`) to Longest Common Subsequence
(`Cslib.Algorithms.Lean.EditDistance.lcsLength`) and insertion–deletion edit distance
(`Cslib.Algorithms.Lean.EditDistance.editDist Costs.indel`) over the constant alphabet `Fin 6`.

This is the combinatorial core inspired by [AbboudBackursWilliams2015] and
[BringmannKunnemann2015] (not the cited conditional lower bounds), with three explicit deviations:
1. It reduces from standard Orthogonal Vectors (`OV`) rather than Most-Orthogonal Vectors.
2. It uses original guard/normalize/lock gadgets over the constant 6-symbol alphabet `Fin 6`,
   rather than a 7-letter alphabet ([AbboudBackursWilliams2015]) or binary alphabet
   ([BringmannKunnemann2015]).
3. It proves unconditional `O((|A| + |B|) · (OV.dim p + 1))` output-length bounds; a
   `MultiTapeTM` computation-time bound and conditional `OVH` lower bounds are not formalized in
   this module.

## Construction overview

1. **Internal coordinate and vector gadgets:** Over `{0, 1, 2} ⊂ Fin 6`, equal-length 3-symbol
   coordinate gadgets separated by `2^4` blocks encode coordinatewise NAND (`lcs = 0` on
   `(true, true)`, `2` otherwise), giving an internal vector-gadget threshold separation at
   `6 * d + 4` for orthogonal pairs versus `≤ 6 * d + 2` for non-orthogonal pairs.
2. **Normalized vector gadgets and outer alignment (`LCSInstance`, `ovToLCS`,
   `ovToLCS_lcsLength_iff`):**
   Padding with `3^(6 d + 3)` normalizes non-orthogonal vector pairs and dummy blocks to
   `lcsLength = 6 * d + 3` while keeping orthogonal pairs at `6 * d + 4`. Separating blocks with
   `4^M` and `5^K` locks (`M = K = 2 * (7 * d + 4) + 1 = 14 * d + 9`) and flanking `fst` with
   `4`-pads gives the unconditional equivalence
   `(ovToLCS p).target ≤ lcsLength (ovToLCS p).fst (ovToLCS p).snd ↔ p ∈ OV` for every instance `p`
   (including empty, rectangular, ragged-length, and `d = 0` instances).
3. **Linear length bounds and indel edit-distance corollary (`ovToLCS_fst_length_le`,
   `ovToLCS_snd_length_le`, `ovToLCS_editDist_indel_iff`):**
   Both output strings have length `O((|p.1| + |p.2|) · (OV.dim p + 1))` (`≤ 69` and `≤ 82` times
   `(|p.1| + |p.2|) * (OV.dim p + 1)`), and combining `ovToLCS_lcsLength_iff` with
   `editDist_indel_add_two_mul` yields the indel edit-distance equivalence.

## Scope

This module formalizes only the unconditional combinatorial reduction `ovToLCS`, its exact
completeness/soundness equivalence for `lcsLength` and `editDist Costs.indel`, and explicit linear
output-length bounds over `Fin 6`. It does not formalize a `MultiTapeTM` computation-time bound or
conditional `OVH` lower bounds.

## Main definitions

* `Cslib.Complexity.LCSInstance`: LCS decision instance structure `(fst, snd, target)` over `α`.
* `Cslib.Complexity.ovToLCS`: linear-size combinatorial reduction from `OV` instances to
  `LCSInstance (Fin 6)` instances.

## Main results

* `Cslib.Complexity.ovToLCS_lcsLength_iff`: exact LCS threshold equivalence
  `(ovToLCS p).target ≤ lcsLength (ovToLCS p).fst (ovToLCS p).snd ↔ p ∈ OV`.
* `Cslib.Complexity.ovToLCS_editDist_indel_iff`: indel edit-distance corollary via
  `editDist_indel_add_two_mul`.
* `Cslib.Complexity.ovToLCS_fst_length_le`, `Cslib.Complexity.ovToLCS_snd_length_le`: explicit
  linear output-length bounds in `(|p.1| + |p.2|) * (OV.dim p + 1)`.
* `Cslib.Complexity.ovToLCS_fst_of_nonempty`, `Cslib.Complexity.ovToLCS_snd_of_nonempty`,
  `Cslib.Complexity.ovToLCS_target_of_nonempty`: explicit closed-form unfoldings of the
  components of `ovToLCS p` on nonempty instances.

## References

* [A. Abboud, A. Backurs, and V. Vassilevska Williams, *Tight Hardness Results for LCS and Other
  Sequence Similarity Measures*][AbboudBackursWilliams2015]
* [K. Bringmann and M. Künnemann, *Quadratic Conditional Lower Bounds for String Problems and
  Dynamic Time Warping*][BringmannKunnemann2015]
-/

public section

namespace Cslib.Complexity

open Cslib.Algorithms.Lean.EditDistance
open scoped List

/-! ### 1. Basic `lcsLength` and `List.Sublist` building blocks -/

private theorem lcsLength_replicate_cons_of_ne {α : Type*} [DecidableEq α]
    {a b : α} (hab : a ≠ b) (n : ℕ) (x y : List α) :
    lcsLength (List.replicate n a ++ x) (b :: y) =
      max (lcsLength x (b :: y)) (lcsLength (List.replicate n a ++ x) y) := by
  induction n with
  | zero =>
    simp only [List.replicate_zero, List.nil_append]
    exact (max_eq_left (lcsLength_mono_right (List.sublist_cons_self b y))).symm
  | succ n ih =>
    simp only [List.replicate_succ, List.cons_append]
    rw [lcsLength_cons_cons, ite_eq_right hab, ih]
    have hmono : lcsLength (List.replicate n a ++ x) y ≤
        lcsLength (a :: (List.replicate n a ++ x)) y :=
      lcsLength_mono_left (List.sublist_cons_self a _)
    omega

private theorem lcsLength_cons_replicate_of_ne {α : Type*} [DecidableEq α]
    {a b : α} (hab : a ≠ b) (n : ℕ) (x y : List α) :
    lcsLength (a :: x) (List.replicate n b ++ y) =
      max (lcsLength x (List.replicate n b ++ y)) (lcsLength (a :: x) y) := by
  rw [lcsLength_comm, lcsLength_replicate_cons_of_ne hab.symm, lcsLength_comm y,
    lcsLength_comm _ x, max_comm]

private theorem length_le_count_of_sublist_replicate {α : Type*} [DecidableEq α]
    {w Z : List α} {m : ℕ} {a : α} (hw : w <+ List.replicate m a) (hZ : w <+ Z) :
    w.length ≤ Z.count a := by
  have hall : ∀ c ∈ w, a = c :=
    fun c hc => (List.eq_of_mem_replicate (hw.subset hc)).symm
  have hcnt_w : w.count a = w.length := List.count_eq_length.mpr hall
  rw [← hcnt_w]
  exact hZ.count_le a

private theorem filter_ne_eq_self_of_not_mem {α : Type*} [DecidableEq α]
    {a : α} {xs : List α} (h : a ∉ xs) : xs.filter (· ≠ a) = xs :=
  List.filter_eq_self.mpr fun c hc => by
    simp only [decide_eq_true_eq]
    intro hEq
    exact h (hEq ▸ hc)

private theorem filter_ne_replicate_self {α : Type*} [DecidableEq α] (n : ℕ) (a : α) :
    (List.replicate n a).filter (· ≠ a) = [] :=
  List.filter_eq_nil_iff.mpr fun c hc => by
    have := List.eq_of_mem_replicate hc
    subst this
    simp

/-! ### 2. Coordinate and vector gadgets over `Fin 6` -/

private def cgA : Bool → List (Fin 6)
  | false => [0, 1, 0]
  | true => [1, 1, 1]

private def cgB : Bool → List (Fin 6)
  | false => [1, 0, 1]
  | true => [0, 0, 0]

private theorem cgA_length (a : Bool) : (cgA a).length = 3 := by cases a <;> rfl

private theorem cgB_length (b : Bool) : (cgB b).length = 3 := by cases b <;> rfl

private theorem cgA_mem_lt_two (a : Bool) {c : Fin 6} (hc : c ∈ cgA a) : c.val < 2 := by
  cases a <;> simp only [cgA, List.mem_cons, List.not_mem_nil, or_false] at hc <;>
    rcases hc with rfl | rfl | rfl <;> decide

private theorem cgB_mem_lt_two (b : Bool) {c : Fin 6} (hc : c ∈ cgB b) : c.val < 2 := by
  cases b <;> simp only [cgB, List.mem_cons, List.not_mem_nil, or_false] at hc <;>
    rcases hc with rfl | rfl | rfl <;> decide

private theorem cgA_ne_two (a : Bool) {c : Fin 6} (hc : c ∈ cgA a) : c ≠ 2 := fun h2 => by
  have := cgA_mem_lt_two a hc
  subst h2
  omega

private theorem cgB_ne_two (b : Bool) {c : Fin 6} (hc : c ∈ cgB b) : c ≠ 2 := fun h2 => by
  have := cgB_mem_lt_two b hc
  subst h2
  omega

private theorem lcsLength_cg (a b : Bool) :
    lcsLength (cgA a) (cgB b) = if a = true ∧ b = true then 0 else 2 := by
  cases a <;> cases b <;> decide

private def vgCore (cg : Bool → List (Fin 6)) : List Bool → List (Fin 6)
  | [] => List.replicate 4 2
  | b :: bs => List.replicate 4 2 ++ cg b ++ vgCore cg bs

private theorem vgCore_length {cg : Bool → List (Fin 6)} (hlen : ∀ b, (cg b).length = 3)
    (bs : List Bool) : (vgCore cg bs).length = 7 * bs.length + 4 := by
  induction bs with
  | nil => simp [vgCore]
  | cons b bs ih =>
    simp only [vgCore, List.length_append, List.length_replicate, hlen, ih, List.length_cons]
    omega

private theorem vgCore_mem_lt_three {cg : Bool → List (Fin 6)}
    (hlt : ∀ b, ∀ c ∈ cg b, c.val < 2) (bs : List Bool) {c : Fin 6} (hc : c ∈ vgCore cg bs) :
    c.val < 3 := by
  induction bs with
  | nil =>
    have h2 := List.eq_of_mem_replicate hc
    subst h2
    decide
  | cons b bs ih =>
    simp only [vgCore, List.mem_append] at hc
    rcases hc with (h | h) | h
    · have h2 := List.eq_of_mem_replicate h
      subst h2
      decide
    · exact Nat.lt_trans (hlt b c h) (by decide)
    · exact ih h

private theorem lcsLength_vgCore_nil_cons_right (cg : Bool → List (Fin 6))
    {a : Fin 6} (ha2 : a ≠ 2) (xs : List (Fin 6)) :
    lcsLength (a :: xs) (vgCore cg []) = lcsLength xs (vgCore cg []) := by
  simp only [vgCore]
  rw [← List.append_nil (List.replicate 4 (2 : Fin 6)),
    lcsLength_cons_replicate_of_ne ha2 4 _ [], lcsLength_nil_right]
  exact max_eq_left (Nat.zero_le _)

/-- Single-sided prefix-peeling step for `lcsLength_vgCore_le` when the right prefix is empty. -/
private theorem lcsLength_vgCore_le_cons_nil {N : ℕ} {cg₁ cg₂ : Bool → List (Fin 6)}
    (h₂ : ∀ b, (cg₂ b).length = 3 ∧ ∀ c ∈ cg₂ b, c ≠ 2)
    (ih : ∀ pA pB us vs, pA.length + pB.length + 7 * (us.length + vs.length) ≤ N →
      (∀ c ∈ pA, c ≠ 2) → (∀ c ∈ pB, c ≠ 2) →
      lcsLength (pA ++ vgCore cg₁ us) (pB ++ vgCore cg₂ vs) ≤
        4 + 3 * (us.length + vs.length) + lcsLength pA pB)
    {a : Fin 6} {pA' : List (Fin 6)} {us vs : List Bool}
    (hN : (a :: pA').length + ([] : List (Fin 6)).length + 7 * (us.length + vs.length) ≤ N + 1)
    (hpA : ∀ c ∈ a :: pA', c ≠ 2) :
    lcsLength ((a :: pA') ++ vgCore cg₁ us) ([] ++ vgCore cg₂ vs) ≤
      4 + 3 * (us.length + vs.length) + lcsLength (a :: pA') [] := by
  simp only [List.cons_append, List.nil_append, lcsLength_nil_right, add_zero]
  have ha2 : a ≠ 2 := hpA a (List.mem_cons_self ..)
  have hpA' : ∀ c ∈ pA', c ≠ 2 := fun c hc => hpA c (List.mem_cons_of_mem a hc)
  cases vs with
  | nil =>
    rw [lcsLength_vgCore_nil_cons_right cg₂ ha2]
    have h1 := ih pA' [] us []
      (by simp only [List.length_cons, List.length_nil] at hN ⊢; omega) hpA' (by simp)
    simp only [List.nil_append, lcsLength_nil_right] at h1
    omega
  | cons v vs' =>
    simp only [vgCore, List.append_assoc]
    rw [lcsLength_cons_replicate_of_ne ha2 4 _ _]
    have h1 := ih pA' [] us (v :: vs')
      (by simp only [List.length_cons, List.length_nil] at hN ⊢; omega) hpA' (by simp)
    simp only [List.nil_append, lcsLength_nil_right, add_zero, vgCore, List.append_assoc] at h1
    have hlen2 : (cg₂ v).length = 3 := (h₂ v).1
    have h2 := ih (a :: pA') (cg₂ v) us vs'
      (by simp only [List.length_cons, List.length_nil, hlen2] at hN ⊢; omega) hpA (h₂ v).2
    have hle3 : lcsLength (a :: pA') (cg₂ v) ≤ 3 :=
      (lcsLength_le_right _ _).trans (by rw [hlen2])
    simp only [List.cons_append] at h2
    simp only [List.length_cons] at h1 h2 ⊢
    exact max_le h1 (by omega)

/-- Universal potential upper bound on `vgCore cg₁` vs `vgCore cg₂` with arbitrary non-`2`
prefixes: `lcsLength (pA ++ vgCore cg₁ us) (pB ++ vgCore cg₂ vs) ≤ 4 + 3 * (|us| + |vs|) +
lcsLength pA pB`. -/
private theorem lcsLength_vgCore_le :
    ∀ (N : ℕ) (cg₁ cg₂ : Bool → List (Fin 6)),
      (∀ a, (cg₁ a).length = 3 ∧ ∀ c ∈ cg₁ a, c ≠ 2) →
      (∀ b, (cg₂ b).length = 3 ∧ ∀ c ∈ cg₂ b, c ≠ 2) →
      (∀ a b, lcsLength (cg₁ a) (cg₂ b) ≤ 2) →
      ∀ (pA pB : List (Fin 6)) (us vs : List Bool),
        pA.length + pB.length + 7 * (us.length + vs.length) ≤ N →
        (∀ c ∈ pA, c ≠ 2) → (∀ c ∈ pB, c ≠ 2) →
        lcsLength (pA ++ vgCore cg₁ us) (pB ++ vgCore cg₂ vs) ≤
          4 + 3 * (us.length + vs.length) + lcsLength pA pB
  | 0, cg₁, cg₂, _, _, _, pA, pB, us, vs, hN, _, _ => by
    have hpA : pA = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hpB : pB = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hus : us = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hvs : vs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hpA hpB hus hvs
    have h4 : lcsLength (List.replicate 4 (2 : Fin 6)) (List.replicate 4 2) = 4 := by decide
    simp only [List.nil_append, vgCore, lcsLength_nil_left, List.length_nil, add_zero,
      mul_zero, h4]
    exact le_rfl
  | N + 1, cg₁, cg₂, h₁, h₂, hcg, a :: pA', b :: pB', us, vs, hN, hpA, hpB => by
    simp only [List.cons_append]
    rw [lcsLength_cons_cons, lcsLength_cons_cons a b pA' pB']
    have hpA' : ∀ c ∈ pA', c ≠ 2 := fun c hc => hpA c (List.mem_cons_of_mem a hc)
    have hpB' : ∀ c ∈ pB', c ≠ 2 := fun c hc => hpB c (List.mem_cons_of_mem b hc)
    split_ifs with hab
    · have ih := lcsLength_vgCore_le N cg₁ cg₂ h₁ h₂ hcg pA' pB' us vs
        (by simp only [List.length_cons] at hN; omega) hpA' hpB'
      omega
    · have ih1 := lcsLength_vgCore_le N cg₁ cg₂ h₁ h₂ hcg pA' (b :: pB') us vs
        (by simp only [List.length_cons] at hN ⊢; omega) hpA' hpB
      have ih2 := lcsLength_vgCore_le N cg₁ cg₂ h₁ h₂ hcg (a :: pA') pB' us vs
        (by simp only [List.length_cons] at hN ⊢; omega) hpA hpB'
      exact max_le (ih1.trans (Nat.add_le_add_left (le_max_left _ _) _))
        (ih2.trans (Nat.add_le_add_left (le_max_right _ _) _))
  | N + 1, cg₁, cg₂, h₁, h₂, hcg, a :: pA', [], us, vs, hN, hpA, _ =>
    lcsLength_vgCore_le_cons_nil h₂ (lcsLength_vgCore_le N cg₁ cg₂ h₁ h₂ hcg) hN hpA
  | N + 1, cg₁, cg₂, h₁, h₂, hcg, [], b :: pB', us, vs, hN, _, hpB => by
    rw [lcsLength_comm, lcsLength_comm [] (b :: pB')]
    have hcg' : ∀ b a, lcsLength (cg₂ b) (cg₁ a) ≤ 2 := fun b a =>
      (lcsLength_comm _ _).le.trans (hcg a b)
    have h := lcsLength_vgCore_le_cons_nil (us := vs) (vs := us) h₁
      (lcsLength_vgCore_le N cg₂ cg₁ h₂ h₁ hcg') (by omega) hpB
    omega
  | N + 1, cg₁, cg₂, h₁, h₂, hcg, [], [], us, vs, hN, _, _ => by
    simp only [List.nil_append, lcsLength_nil_left, add_zero]
    cases us with
    | nil =>
      exact (lcsLength_le_left _ _).trans (by simp [vgCore])
    | cons u us' =>
      cases vs with
      | nil =>
        exact (lcsLength_le_right _ _).trans (by simp [vgCore])
      | cons v vs' =>
        simp only [vgCore, List.append_assoc]
        rw [lcsLength_replicate_append]
        have ih := lcsLength_vgCore_le N cg₁ cg₂ h₁ h₂ hcg (cg₁ u) (cg₂ v) us' vs'
          (by simp only [List.length_cons, List.length_nil, (h₁ u).1, (h₂ v).1] at hN ⊢; omega)
          (h₁ u).2 (h₂ v).2
        have hcg_le := hcg u v
        simp only [List.length_cons]
        omega

/-- Single-sided prefix-peeling step for `lcsLength_vgCore_prefix_sub_two` when the right prefix
is empty. -/
private theorem lcsLength_vgCore_prefix_sub_two_cons_nil {cg₁ cg₂ : Bool → List (Fin 6)}
    (h₁ : ∀ a, (cg₁ a).length = 3 ∧ ∀ c ∈ cg₁ a, c ≠ 2)
    (h₂ : ∀ b, (cg₂ b).length = 3 ∧ ∀ c ∈ cg₂ b, c ≠ 2)
    (hcg : ∀ a b, lcsLength (cg₁ a) (cg₂ b) ≤ 2)
    {us vs : List Bool} (hlen : us.length = vs.length)
    {a : Fin 6} {pA' : List (Fin 6)}
    (hpA : ∀ c ∈ a :: pA', c ≠ 2)
    (h1 : lcsLength (pA' ++ vgCore cg₁ us) ([] ++ vgCore cg₂ vs) ≤
      max (6 * us.length + 2 + lcsLength pA' [])
        (6 * us.length + 1 + max pA'.length ([] : List (Fin 6)).length)) :
    lcsLength ((a :: pA') ++ vgCore cg₁ us) ([] ++ vgCore cg₂ vs) ≤
      max (6 * us.length + 2 + lcsLength (a :: pA') [])
        (6 * us.length + 1 + max (a :: pA').length ([] : List (Fin 6)).length) := by
  simp only [List.cons_append, List.nil_append, lcsLength_nil_right, add_zero] at h1 ⊢
  have ha2 : a ≠ 2 := hpA a (List.mem_cons_self ..)
  cases vs with
  | nil =>
    rw [lcsLength_vgCore_nil_cons_right cg₂ ha2]
    simp only [List.length_nil, List.length_cons] at hlen h1 ⊢
    omega
  | cons v vs' =>
    simp only [vgCore, List.append_assoc] at h1 ⊢
    rw [lcsLength_cons_replicate_of_ne ha2 4 _ _]
    have h2 := lcsLength_vgCore_le _ cg₁ cg₂ h₁ h₂ hcg (a :: pA') (cg₂ v) us vs' le_rfl
      hpA (h₂ v).2
    have hleA : lcsLength (a :: pA') (cg₂ v) ≤ (a :: pA').length := lcsLength_le_left _ _
    simp only [List.cons_append] at h2
    simp only [List.length_cons, List.length_nil] at hlen h1 h2 hleA ⊢
    exact max_le (h1.trans (by omega)) (by omega)

/-- Prefix-peeling helper for the strict (`- 2`) bound when the tail already loses `2`. -/
private theorem lcsLength_vgCore_prefix_sub_two {cg₁ cg₂ : Bool → List (Fin 6)}
    (h₁ : ∀ a, (cg₁ a).length = 3 ∧ ∀ c ∈ cg₁ a, c ≠ 2)
    (h₂ : ∀ b, (cg₂ b).length = 3 ∧ ∀ c ∈ cg₂ b, c ≠ 2)
    (hcg : ∀ a b, lcsLength (cg₁ a) (cg₂ b) ≤ 2)
    {us vs : List Bool} (hlen : us.length = vs.length)
    (htail : lcsLength (vgCore cg₁ us) (vgCore cg₂ vs) ≤ 6 * us.length + 2) :
    ∀ (pA pB : List (Fin 6)),
      (∀ c ∈ pA, c ≠ 2) → (∀ c ∈ pB, c ≠ 2) →
      lcsLength (pA ++ vgCore cg₁ us) (pB ++ vgCore cg₂ vs) ≤
        max (6 * us.length + 2 + lcsLength pA pB)
          (6 * us.length + 1 + max pA.length pB.length) := by
  intro pA pB hpA hpB
  induction hsum : pA.length + pB.length using Nat.strong_induction_on generalizing pA pB with
  | _ M ih =>
    cases pA with
    | nil =>
      cases pB with
      | nil =>
        simp only [List.nil_append, lcsLength_nil_left, add_zero]
        exact htail.trans (le_max_left _ _)
      | cons b pB' =>
        have hpB' : ∀ c ∈ pB', c ≠ 2 := fun c hc => hpB c (List.mem_cons_of_mem b hc)
        have h1 := ih pB'.length (by simp only [List.length_cons, List.length_nil] at hsum; omega)
          [] pB' (by simp) hpB' (by simp)
        have hcg' : ∀ b a, lcsLength (cg₂ b) (cg₁ a) ≤ 2 := fun b a =>
          (lcsLength_comm _ _).le.trans (hcg a b)
        rw [lcsLength_comm, lcsLength_comm [] (b :: pB'), max_comm ([] : List (Fin 6)).length, hlen]
        refine lcsLength_vgCore_prefix_sub_two_cons_nil h₂ h₁ hcg' hlen.symm hpB ?_
        rw [lcsLength_comm, lcsLength_comm pB' [], max_comm pB'.length, ← hlen]
        exact h1
    | cons a pA' =>
      cases pB with
      | nil =>
        have hpA' : ∀ c ∈ pA', c ≠ 2 := fun c hc => hpA c (List.mem_cons_of_mem a hc)
        have h1 := ih pA'.length (by simp only [List.length_cons, List.length_nil] at hsum; omega)
          pA' [] hpA' (by simp) (by simp)
        exact lcsLength_vgCore_prefix_sub_two_cons_nil h₁ h₂ hcg hlen hpA h1
      | cons b pB' =>
        simp only [List.cons_append]
        rw [lcsLength_cons_cons, lcsLength_cons_cons a b pA' pB']
        have hpA' : ∀ c ∈ pA', c ≠ 2 := fun c hc => hpA c (List.mem_cons_of_mem a hc)
        have hpB' : ∀ c ∈ pB', c ≠ 2 := fun c hc => hpB c (List.mem_cons_of_mem b hc)
        split_ifs with hab
        · have h1 := ih (pA'.length + pB'.length)
            (by simp only [List.length_cons] at hsum; omega) pA' pB' hpA' hpB' (by simp)
          simp only [List.length_cons]
          omega
        · have h1 := ih (pA'.length + (b :: pB').length)
            (by simp only [List.length_cons] at hsum ⊢; omega) pA' (b :: pB') hpA' hpB (by simp)
          have h2 := ih ((a :: pA').length + pB'.length)
            (by simp only [List.length_cons] at hsum ⊢; omega) (a :: pA') pB' hpA hpB' (by simp)
          simp only [List.cons_append, List.length_cons] at h1 h2 ⊢
          have hm1 : lcsLength pA' (b :: pB') ≤
              max (lcsLength pA' (b :: pB')) (lcsLength (a :: pA') pB') := le_max_left _ _
          have hm2 : lcsLength (a :: pA') pB' ≤
              max (lcsLength pA' (b :: pB')) (lcsLength (a :: pA') pB') := le_max_right _ _
          exact max_le (by omega) (by omega)

private theorem cgA_spec (a : Bool) : (cgA a).length = 3 ∧ ∀ c ∈ cgA a, c ≠ 2 :=
  ⟨cgA_length a, fun _ hc => cgA_ne_two a hc⟩

private theorem cgB_spec (b : Bool) : (cgB b).length = 3 ∧ ∀ c ∈ cgB b, c ≠ 2 :=
  ⟨cgB_length b, fun _ hc => cgB_ne_two b hc⟩

private theorem lcsLength_cg_le (a b : Bool) : lcsLength (cgA a) (cgB b) ≤ 2 := by
  rw [lcsLength_cg]
  split_ifs <;> omega

/-- Strict (`- 2`) upper bound on `vgCore cgA` vs `vgCore cgB` whenever a coordinate is
`(true, true)`. -/
private theorem lcsLength_vgCore_le_sub_two :
    ∀ {us vs : List Bool} (hlen : us.length = vs.length),
      (∃ i, ∃ hi : i < us.length, us[i] = true ∧ vs[i]'(hlen ▸ hi) = true) →
      lcsLength (vgCore cgA us) (vgCore cgB vs) ≤ 6 * us.length + 2
  | [], _, _, ⟨_, hi, _⟩ => absurd hi (Nat.not_lt_zero _)
  | _ :: _, [], hlen, _ => by simp at hlen
  | u :: us', v :: vs', hlen, ⟨i, hi, hu, hv⟩ => by
    simp only [vgCore, List.append_assoc]
    rw [lcsLength_replicate_append]
    have hlen' : us'.length = vs'.length := by
      simp only [List.length_cons] at hlen
      omega
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero] at hu hv
      have hbound := lcsLength_vgCore_le _ cgA cgB cgA_spec cgB_spec lcsLength_cg_le
        (cgA u) (cgB v) us' vs' le_rfl (cgA_spec u).2 (cgB_spec v).2
      have hcg0 : lcsLength (cgA u) (cgB v) = 0 := by
        rw [lcsLength_cg, hu, hv]
        simp
      simp only [List.length_cons]
      omega
    | succ i' =>
      have hi' : i' < us'.length := by
        simp only [List.length_cons] at hi
        omega
      have htail := lcsLength_vgCore_le_sub_two hlen' ⟨i', hi', hu, hv⟩
      have hpref := lcsLength_vgCore_prefix_sub_two cgA_spec cgB_spec lcsLength_cg_le
        hlen' htail (cgA u) (cgB v) (cgA_spec u).2 (cgB_spec v).2
      have hcg_le := lcsLength_cg_le u v
      rw [cgA_length, cgB_length] at hpref
      simp only [List.length_cons]
      omega

/-- Completeness lower bound on `vgCore cgA` vs `vgCore cgB` when no coordinate is
`(true, true)`. -/
private theorem lcsLength_vgCore_ge_of_orth :
    ∀ {us vs : List Bool} (hlen : us.length = vs.length),
      (∀ i (hi : i < us.length), us[i] = false ∨ vs[i]'(hlen ▸ hi) = false) →
      6 * us.length + 4 ≤ lcsLength (vgCore cgA us) (vgCore cgB vs)
  | [], [], _, _ => by
    have h4 : lcsLength (List.replicate 4 (2 : Fin 6)) (List.replicate 4 2) = 4 := by decide
    simp only [List.length_nil, mul_zero, zero_add, vgCore, h4, le_refl]
  | [], _ :: _, hlen, _ | _ :: _, [], hlen, _ => by simp at hlen
  | u :: us', v :: vs', hlen, horth => by
    simp only [vgCore, List.append_assoc]
    rw [lcsLength_replicate_append]
    have h0 := horth 0 (by simp)
    simp only [List.getElem_cons_zero] at h0
    have hcg2 : lcsLength (cgA u) (cgB v) = 2 := by
      rw [lcsLength_cg]
      rcases h0 with rfl | rfl <;> simp
    have hlen' : us'.length = vs'.length := by
      simp only [List.length_cons] at hlen
      omega
    have htail := lcsLength_vgCore_ge_of_orth hlen' fun i hi => by
      have h := horth (i + 1) (by simp only [List.length_cons]; omega)
      rw [List.getElem_cons_succ, List.getElem_cons_succ] at h
      exact h
    have hcat := lcsLength_append_ge (cgA u) (vgCore cgA us') (cgB v) (vgCore cgB vs')
    simp only [List.length_cons]
    omega

private def vecBits (d : ℕ) (u : List Bool) : List Bool :=
  List.ofFn fun i : Fin d => u.getD i.val false

/-- Internal vector gadget for Alice on a `d`-coordinate vector `u` over `{0, 1, 2} ⊂ Fin 6`. -/
private def ovVecGadgetA (d : ℕ) (u : List Bool) : List (Fin 6) :=
  vgCore cgA (vecBits d u)

/-- Internal vector gadget for Bob on a `d`-coordinate vector `v` over `{0, 1, 2} ⊂ Fin 6`. -/
private def ovVecGadgetB (d : ℕ) (v : List Bool) : List (Fin 6) :=
  vgCore cgB (vecBits d v)

/-- Internal vector-gadget threshold equivalence: `6 * d + 4 ≤ lcsLength` iff `u` and `v` have no
common `true` coordinate below `d`. -/
private theorem lcsLength_ovVecGadget_iff (d : ℕ) (u v : List Bool) :
    6 * d + 4 ≤ lcsLength (ovVecGadgetA d u) (ovVecGadgetB d v) ↔
      ∀ i < d, u.getD i false = false ∨ v.getD i false = false := by
  unfold ovVecGadgetA ovVecGadgetB
  have hlenA : (vecBits d u).length = d := List.length_ofFn
  have hlenB : (vecBits d v).length = d := List.length_ofFn
  constructor
  · intro hge i hi
    by_contra hnot
    push Not at hnot
    have hu : (vecBits d u)[i]'(by omega) = true := by
      simp only [vecBits, List.getElem_ofFn]
      exact Bool.eq_true_of_not_eq_false hnot.1
    have hv : (vecBits d v)[i]'(by omega) = true := by
      simp only [vecBits, List.getElem_ofFn]
      exact Bool.eq_true_of_not_eq_false hnot.2
    have hle := lcsLength_vgCore_le_sub_two (hlenA.trans hlenB.symm) ⟨i, by omega, hu, hv⟩
    omega
  · intro horth
    have hge := lcsLength_vgCore_ge_of_orth (hlenA.trans hlenB.symm) fun i hi => by
      have hid : i < d := by omega
      simpa [vecBits] using horth i hid
    omega

/-! ### 3. Normalized vector gadgets over `{0, 1, 2, 3}` -/

private def vecTarget (d : ℕ) : ℕ := 6 * d + 4

private def nvgA (d : ℕ) (u : List Bool) : List (Fin 6) :=
  List.replicate (vecTarget d - 1) 3 ++ ovVecGadgetA d u

private def nvgB (d : ℕ) (v : List Bool) : List (Fin 6) :=
  ovVecGadgetB d v ++ List.replicate (vecTarget d - 1) 3

private def dummyB (d : ℕ) : List (Fin 6) :=
  List.replicate (vecTarget d - 1) 3

private theorem nvgA_length (d : ℕ) (u : List Bool) : (nvgA d u).length = 13 * d + 7 := by
  simp only [nvgA, ovVecGadgetA, List.length_append, List.length_replicate,
    vgCore_length cgA_length, vecBits, List.length_ofFn, vecTarget]
  omega

private theorem nvgB_length (d : ℕ) (v : List Bool) : (nvgB d v).length = 13 * d + 7 := by
  simp only [nvgB, ovVecGadgetB, List.length_append, List.length_replicate,
    vgCore_length cgB_length, vecBits, List.length_ofFn, vecTarget]
  omega

private theorem dummyB_length (d : ℕ) : (dummyB d).length = 6 * d + 3 := by
  simp only [dummyB, List.length_replicate, vecTarget]
  omega

private theorem ovVecGadgetA_not_mem_three (d : ℕ) (u : List Bool) :
    (3 : Fin 6) ∉ ovVecGadgetA d u := fun h => by
  have := vgCore_mem_lt_three (fun a _ hc => cgA_mem_lt_two a hc) _ h
  omega

private theorem ovVecGadgetB_not_mem_three (d : ℕ) (v : List Bool) :
    (3 : Fin 6) ∉ ovVecGadgetB d v := fun h => by
  have := vgCore_mem_lt_three (fun b _ hc => cgB_mem_lt_two b hc) _ h
  omega

private theorem nvgA_mem_lt_four (d : ℕ) (u : List Bool) {c : Fin 6} (hc : c ∈ nvgA d u) :
    c.val < 4 := by
  simp only [nvgA, List.mem_append] at hc
  rcases hc with h | h
  · have h3 := List.eq_of_mem_replicate h
    subst h3
    decide
  · exact Nat.lt_trans (vgCore_mem_lt_three (fun a _ hc' => cgA_mem_lt_two a hc') _ h) (by decide)

private theorem nvgB_mem_lt_four (d : ℕ) (v : List Bool) {c : Fin 6} (hc : c ∈ nvgB d v) :
    c.val < 4 := by
  simp only [nvgB, List.mem_append] at hc
  rcases hc with h | h
  · exact Nat.lt_trans (vgCore_mem_lt_three (fun b _ hc' => cgB_mem_lt_two b hc') _ h) (by decide)
  · have h3 := List.eq_of_mem_replicate h
    subst h3
    decide

private theorem dummyB_mem_lt_four (d : ℕ) {c : Fin 6} (hc : c ∈ dummyB d) : c.val < 4 := by
  have h3 := List.eq_of_mem_replicate hc
  subst h3
  decide

private theorem all_eq_of_append_cons_sublist_replicate_append {α : Type*} {a : α} {n : ℕ}
    {X w₁ w₂ : List α} (hX : a ∉ X) (hw : w₁ ++ a :: w₂ <+ List.replicate n a ++ X) :
    ∀ c ∈ w₁, c = a := by
  obtain ⟨A₁, A₂, hAcat, hw1A, ha2A⟩ := List.append_sublist_iff.mp hw
  intro c hc
  have ha_A2 : a ∈ A₂ := ha2A.subset (List.mem_cons_self ..)
  have hlen_A1 : A₁.length ≤ n := by
    by_contra hgt
    have hsub : A₂ <+ X := by
      have h := congrArg (List.drop n) hAcat
      have hrepl : (List.replicate n a).length = n := List.length_replicate
      rw [List.drop_left' hrepl, List.drop_append_of_le_length (by omega)] at h
      rw [h]
      exact List.sublist_append_right _ _
    exact hX (hsub.subset ha_A2)
  have hA1_sub : A₁ <+ List.replicate n a := by
    have h := congrArg (List.take A₁.length) hAcat
    rw [List.take_left' rfl, List.take_append_of_le_length (by simpa using hlen_A1)] at h
    rw [← h]
    exact List.take_sublist _ _
  exact List.eq_of_mem_replicate (hA1_sub.subset (hw1A.subset hc))

private theorem all_eq_of_append_cons_sublist_append_replicate {α : Type*} {a : α} {n : ℕ}
    {X w₁ w₂ : List α} (hX : a ∉ X) (hw : w₁ ++ a :: w₂ <+ X ++ List.replicate n a) :
    ∀ c ∈ w₂, c = a := by
  have hwrev : w₂.reverse ++ a :: w₁.reverse <+ List.replicate n a ++ X.reverse := by
    have h := hw.reverse
    simpa only [List.reverse_append, List.reverse_cons, List.reverse_replicate,
      List.append_assoc, List.singleton_append] using h
  have hXrev : a ∉ X.reverse := by simpa only [List.mem_reverse] using hX
  intro c hc
  exact all_eq_of_append_cons_sublist_replicate_append hXrev hwrev c (List.mem_reverse.mpr hc)

private theorem sublist_nvg_length_le_of_mem_three {d : ℕ} {u v : List Bool} {w : List (Fin 6)}
    (hwA : w <+ nvgA d u) (hwB : w <+ nvgB d v) (h3 : (3 : Fin 6) ∈ w) :
    w.length ≤ vecTarget d - 1 := by
  obtain ⟨w₁, w₂, rfl⟩ := List.append_of_mem h3
  have hw1_all3 :=
    all_eq_of_append_cons_sublist_replicate_append (ovVecGadgetA_not_mem_three d u) hwA
  have hw2_all3 :=
    all_eq_of_append_cons_sublist_append_replicate (ovVecGadgetB_not_mem_three d v) hwB
  have hall3 : ∀ c ∈ w₁ ++ 3 :: w₂, (3 : Fin 6) = c := by
    intro c hc
    simp only [List.mem_append, List.mem_cons] at hc
    rcases hc with h | rfl | h
    · exact (hw1_all3 c h).symm
    · rfl
    · exact (hw2_all3 c h).symm
  have hcnt : (w₁ ++ 3 :: w₂).length ≤ (nvgA d u).count 3 := by
    rw [← List.count_eq_length.mpr hall3]
    exact hwA.count_le 3
  have hcntA : (nvgA d u).count 3 = vecTarget d - 1 := by
    simp only [nvgA, List.count_append, List.count_replicate_self]
    have h0 : (ovVecGadgetA d u).count 3 = 0 :=
      List.count_eq_zero.mpr (ovVecGadgetA_not_mem_three d u)
    omega
  omega

private theorem lcsLength_nvg_le_of_not_orth {d : ℕ} {u v : List Bool}
    (hnot : ¬∀ i < d, u.getD i false = false ∨ v.getD i false = false) :
    lcsLength (nvgA d u) (nvgB d v) ≤ vecTarget d - 1 := by
  refine lcsLength_le_of_forall_sublist fun w hwA hwB => ?_
  by_cases h3 : (3 : Fin 6) ∈ w
  · exact sublist_nvg_length_le_of_mem_three hwA hwB h3
  · have hwf := filter_ne_eq_self_of_not_mem h3
    have hrep := filter_ne_replicate_self (vecTarget d - 1) (3 : Fin 6)
    have hsubA : w <+ ovVecGadgetA d u := by
      have hf := hwA.filter (· ≠ 3)
      rw [hwf, nvgA, List.filter_append, hrep,
        filter_ne_eq_self_of_not_mem (ovVecGadgetA_not_mem_three d u), List.nil_append] at hf
      exact hf
    have hsubB : w <+ ovVecGadgetB d v := by
      have hf := hwB.filter (· ≠ 3)
      rw [hwf, nvgB, List.filter_append, hrep,
        filter_ne_eq_self_of_not_mem (ovVecGadgetB_not_mem_three d v), List.append_nil] at hf
      exact hf
    have hlt : ¬(vecTarget d ≤ lcsLength (ovVecGadgetA d u) (ovVecGadgetB d v)) :=
      fun h => hnot ((lcsLength_ovVecGadget_iff d u v).mp h)
    have hlen_w := length_le_lcsLength hsubA hsubB
    omega

private theorem lcsLength_nvg_ge_sub_one (d : ℕ) (u v : List Bool) :
    vecTarget d - 1 ≤ lcsLength (nvgA d u) (nvgB d v) := by
  have hsubA : List.replicate (vecTarget d - 1) 3 <+ nvgA d u := List.sublist_append_left _ _
  have hsubB : List.replicate (vecTarget d - 1) 3 <+ nvgB d v := List.sublist_append_right _ _
  simpa only [List.length_replicate] using length_le_lcsLength hsubA hsubB

private theorem lcsLength_nvg_ge_of_orth {d : ℕ} {u v : List Bool}
    (horth : ∀ i < d, u.getD i false = false ∨ v.getD i false = false) :
    vecTarget d ≤ lcsLength (nvgA d u) (nvgB d v) := by
  have h1 := (lcsLength_ovVecGadget_iff d u v).mpr horth
  exact h1.trans ((lcsLength_mono_left (List.sublist_append_right _ _)).trans
    (lcsLength_mono_right (List.sublist_append_left _ _)))

private theorem lcsLength_nvg_dummy (d : ℕ) (u : List Bool) :
    lcsLength (nvgA d u) (dummyB d) = vecTarget d - 1 := by
  apply le_antisymm
  · exact (lcsLength_le_right _ _).trans (by simp [dummyB])
  · have hsubA : dummyB d <+ nvgA d u := List.sublist_append_left _ _
    simpa only [dummyB, List.length_replicate] using
      length_le_lcsLength hsubA (List.Sublist.refl _)

/-! ### 4. Outer dual-lock reduction `ovToLCS` and completeness / soundness -/

private def lockLen (d : ℕ) : ℕ := 2 * (vecTarget d + d) + 1

private def xMid (M K : ℕ) : List (List (Fin 6)) → List (Fin 6)
  | [] => []
  | [A] => List.replicate K 5 ++ A
  | A :: A' :: As => List.replicate K 5 ++ A ++ List.replicate M 4 ++ xMid M K (A' :: As)

private def yBlocks (M K : ℕ) : List (List (Fin 6)) → List (Fin 6)
  | [] => List.replicate M 4
  | B :: Bs => List.replicate M 4 ++ List.replicate K 5 ++ B ++ yBlocks M K Bs

private theorem xMid_length_le (M K L : ℕ) :
    ∀ As : List (List (Fin 6)), (∀ A ∈ As, A.length ≤ L) →
      (xMid M K As).length ≤ As.length * (K + L + M)
  | [], _ => by simp [xMid]
  | [A], hL => by
    have := hL A (List.mem_singleton_self A)
    simp only [xMid, List.length_append, List.length_replicate, List.length_singleton, one_mul]
    omega
  | A :: A' :: As, hL => by
    have hA := hL A (List.mem_cons_self ..)
    have ih := xMid_length_le M K L (A' :: As) fun B hB => hL B (List.mem_cons_of_mem A hB)
    simp only [xMid, List.length_append, List.length_replicate, List.length_cons,
      Nat.succ_mul] at ih ⊢
    omega

private theorem yBlocks_length_le (M K L : ℕ) :
    ∀ Bs : List (List (Fin 6)), (∀ B ∈ Bs, B.length ≤ L) →
      (yBlocks M K Bs).length ≤ (Bs.length + 1) * M + Bs.length * (K + L)
  | [], _ => by simp [yBlocks]
  | B :: Bs, hL => by
    have hB := hL B (List.mem_cons_self ..)
    have ih := yBlocks_length_le M K L Bs fun C hC => hL C (List.mem_cons_of_mem B hC)
    simp only [yBlocks, List.length_append, List.length_replicate, List.length_cons,
      Nat.succ_mul] at ih ⊢
    omega

private theorem yBlocks_count_four (M K : ℕ) :
    ∀ Bs : List (List (Fin 6)), (∀ B ∈ Bs, ∀ c ∈ B, c ≠ 4) →
      (yBlocks M K Bs).count 4 = (Bs.length + 1) * M
  | [], _ => by simp [yBlocks]
  | B :: Bs, hne => by
    have hB : B.count 4 = 0 := List.count_eq_zero.mpr fun h => hne B (List.mem_cons_self ..) 4 h rfl
    have h5 : (List.replicate K (5 : Fin 6)).count 4 = 0 :=
      List.count_eq_zero.mpr fun h => by
        have := List.eq_of_mem_replicate h
        omega
    have ih := yBlocks_count_four M K Bs fun C hC => hne C (List.mem_cons_of_mem B hC)
    simp only [yBlocks, List.count_append, List.count_replicate_self, h5, hB, ih, List.length_cons,
      Nat.succ_mul]
    omega

private theorem yBlocks_leading_four (M K : ℕ) (Bs : List (List (Fin 6))) :
    ∃ rest, yBlocks M K Bs = List.replicate M 4 ++ rest := by
  cases Bs with
  | nil => exact ⟨[], by simp [yBlocks]⟩
  | cons B Bs => exact ⟨List.replicate K 5 ++ B ++ yBlocks M K Bs, by simp [yBlocks]⟩

private theorem filter_ne_four_sublist_of_le_window {M K : ℕ} {B pre Z suf rest : List (Fin 6)}
    (hBne : ∀ c ∈ B, c ≠ 4)
    (hcat : pre ++ Z ++ suf =
      (List.replicate M 4 ++ List.replicate K 5 ++ B ++ List.replicate M 4) ++ rest)
    (hwin : pre.length + Z.length ≤
      (List.replicate M 4 ++ List.replicate K 5 ++ B ++ List.replicate M 4).length) :
    Z.filter (· ≠ 4) <+ List.replicate K 5 ++ B := by
  set win := List.replicate M 4 ++ List.replicate K 5 ++ B ++ List.replicate M 4
  have hZ_sub : Z <+ win := by
    have htake := congrArg (List.take win.length) hcat
    rw [List.take_left' rfl] at htake
    have hlen_pz : (pre ++ Z).length ≤ win.length := by
      simpa only [List.length_append] using hwin
    have hsub_take : pre ++ Z <+ (pre ++ Z ++ suf).take win.length := by
      rw [List.take_append, List.take_of_length_le hlen_pz]
      exact List.sublist_append_left _ _
    rw [htake] at hsub_take
    exact (List.sublist_append_right pre Z).trans hsub_take
  have hf := hZ_sub.filter (· ≠ 4)
  have hrep4 := filter_ne_replicate_self M (4 : Fin 6)
  have hrep5 : (List.replicate K (5 : Fin 6)).filter (· ≠ 4) = List.replicate K 5 :=
    List.filter_eq_self.mpr fun c hc => by
      have := List.eq_of_mem_replicate hc
      subst this
      decide
  have hBf : B.filter (· ≠ 4) = B :=
    List.filter_eq_self.mpr fun c hc => by simp [hBne c hc]
  simpa only [win, List.filter_append, hrep4, hrep5, hBf, List.nil_append,
    List.append_nil] using hf

private theorem count_four_ge_of_gt_window {M : ℕ} {head pre Z suf rest : List (Fin 6)}
    (hcat : pre ++ Z ++ suf = head ++ List.replicate M 4 ++ rest)
    (hpre : ¬head.length ≤ pre.length)
    (hwin : ¬pre.length + Z.length ≤ (head ++ List.replicate M 4).length) :
    M ≤ Z.count 4 := by
  have h4_sub : List.replicate M 4 <+ Z := by
    have h1 := congrArg (List.drop head.length) hcat
    rw [List.append_assoc head (List.replicate M 4) rest, List.drop_left' rfl,
      List.append_assoc pre Z suf, List.drop_append,
      List.drop_eq_nil_of_le (by omega : pre.length ≤ head.length), List.nil_append] at h1
    have h2 := congrArg (List.take M) h1
    rw [List.take_left' (by simp : (List.replicate M (4 : Fin 6)).length = M)] at h2
    rw [List.drop_append_of_le_length (by
      simp only [List.length_append, List.length_replicate] at hwin
      omega)] at h2
    have hdrop_len : M ≤ (Z.drop (head.length - pre.length)).length := by
      simp only [List.length_drop, List.length_append, List.length_replicate] at hwin ⊢
      omega
    rw [List.take_append_of_le_length hdrop_len] at h2
    rw [← h2]
    exact (List.take_sublist _ _).trans (List.drop_sublist _ _)
  simpa only [List.count_replicate_self] using h4_sub.count_le 4

/-- Any contiguous subword `Z` of `yBlocks M K Bs` either contains at least `M` copies of `4`, or
its non-`4` filter is empty, or its non-`4` filter is a sublist of `5^K ++ B` for some `B ∈ Bs`. -/
private theorem subword_yBlocks_dichotomy (M K : ℕ) :
    ∀ (Bs : List (List (Fin 6))), (∀ B ∈ Bs, ∀ c ∈ B, c ≠ 4) →
      ∀ (pre Z suf : List (Fin 6)), pre ++ Z ++ suf = yBlocks M K Bs →
        M ≤ Z.count 4 ∨ Z.filter (· ≠ 4) = [] ∨
          ∃ B ∈ Bs, Z.filter (· ≠ 4) <+ List.replicate K 5 ++ B
  | [], _, pre, Z, suf, hcat => by
    right
    left
    have hZ_sub : Z <+ List.replicate M 4 := by
      rw [yBlocks] at hcat
      rw [← hcat]
      exact (List.sublist_append_right pre Z).trans (List.sublist_append_left _ suf)
    exact List.filter_eq_nil_iff.mpr fun c hc => by
      have := List.eq_of_mem_replicate (hZ_sub.subset hc)
      subst this
      simp
  | B :: Bs', hne, pre, Z, suf, hcat => by
    have hBne : ∀ c ∈ B, c ≠ 4 := hne B (List.mem_cons_self ..)
    have hBs'ne : ∀ C ∈ Bs', ∀ c ∈ C, c ≠ 4 := fun C hC => hne C (List.mem_cons_of_mem B hC)
    set head : List (Fin 6) := List.replicate M 4 ++ List.replicate K 5 ++ B
    have hy : yBlocks M K (B :: Bs') = head ++ yBlocks M K Bs' := by simp [yBlocks, head]
    rw [hy] at hcat
    by_cases hpre : head.length ≤ pre.length
    · have hdrop := congrArg (List.drop head.length) hcat
      rw [List.drop_left' rfl, List.append_assoc, List.drop_append_of_le_length hpre,
        ← List.append_assoc] at hdrop
      rcases subword_yBlocks_dichotomy M K Bs' hBs'ne (pre.drop head.length) Z suf hdrop with
        hM | hnil | ⟨C, hC, hsub⟩
      · exact Or.inl hM
      · exact Or.inr (Or.inl hnil)
      · exact Or.inr (Or.inr ⟨C, List.mem_cons_of_mem B hC, hsub⟩)
    · obtain ⟨rest, hrest⟩ := yBlocks_leading_four M K Bs'
      rw [hrest, ← List.append_assoc] at hcat
      by_cases hwin : pre.length + Z.length ≤ (head ++ List.replicate M 4).length
      · exact Or.inr (Or.inr ⟨B, List.mem_cons_self ..,
          filter_ne_four_sublist_of_le_window hBne hcat hwin⟩)
      · exact Or.inl (count_four_ge_of_gt_window hcat hpre hwin)

/-- Single-block soundness: for any contiguous subword `Z` of `yBlocks M K Bs` and any block `A`
with no `4`s, `|A| ≤ M + Cbase`, and `∀ B ∈ Bs, lcsLength A B ≤ Cbase`, any common subsequence
`w` of `5^K ++ A` and `Z` has length `≤ Z.count 4 + K + Cbase`. -/
private theorem single_block_sublist_le {M K Cbase : ℕ} {Bs : List (List (Fin 6))}
    (hBs4 : ∀ B ∈ Bs, ∀ c ∈ B, c ≠ 4)
    {A : List (Fin 6)} (hA4 : ∀ c ∈ A, c ≠ 4) (hAlen : A.length ≤ M + Cbase)
    (hlcs : ∀ B ∈ Bs, lcsLength A B ≤ Cbase)
    {pre Z suf w : List (Fin 6)} (hcat : pre ++ Z ++ suf = yBlocks M K Bs)
    (hwA : w <+ List.replicate K 5 ++ A) (hwZ : w <+ Z) :
    w.length ≤ Z.count 4 + K + Cbase := by
  have hwf : w.filter (· ≠ 4) = w := by
    refine List.filter_eq_self.mpr fun c hc => ?_
    have hmem := hwA.subset hc
    simp only [List.mem_append] at hmem
    rcases hmem with h5 | hA
    · have := List.eq_of_mem_replicate h5
      subst this
      decide
    · simp [hA4 c hA]
  rcases subword_yBlocks_dichotomy M K Bs hBs4 pre Z suf hcat with hM | hnil | ⟨B, hB, hsubB⟩
  · have hlen := hwA.length_le
    simp only [List.length_append, List.length_replicate] at hlen
    omega
  · have hsub : w <+ [] := by simpa only [hwf, hnil] using hwZ.filter (· ≠ 4)
    rw [List.sublist_nil.mp hsub]
    simp
  · have hwB : w <+ List.replicate K 5 ++ B := by
      have := (hwZ.filter (· ≠ 4)).trans hsubB
      rwa [hwf] at this
    have hle := length_le_lcsLength hwA hwB
    rw [lcsLength_replicate_append] at hle
    have hB_le := hlcs B hB
    omega

/-- Multi-block inductive soundness: any common subsequence `w` of `xMid M K As` and a contiguous
subword `Z` of `yBlocks M K Bs` has length `≤ Z.count 4 + As.length * (K + Cbase)`. -/
private theorem xMid_sublist_le {M K Cbase : ℕ} {Bs : List (List (Fin 6))}
    (hBs4 : ∀ B ∈ Bs, ∀ c ∈ B, c ≠ 4) :
    ∀ (As : List (List (Fin 6))),
      (∀ A ∈ As, ∀ c ∈ A, c ≠ 4) →
      (∀ A ∈ As, A.length ≤ M + Cbase) →
      (∀ A ∈ As, ∀ B ∈ Bs, lcsLength A B ≤ Cbase) →
      ∀ (pre Z suf w : List (Fin 6)), pre ++ Z ++ suf = yBlocks M K Bs →
        w <+ xMid M K As → w <+ Z →
        w.length ≤ Z.count 4 + As.length * (K + Cbase)
  | [], _, _, _, _, _, _, w, _, hwX, _ => by
    rw [xMid, List.sublist_nil] at hwX
    subst hwX
    simp
  | [A], hA4, hAlen, hlcs, pre, Z, suf, w, hcat, hwX, hwZ => by
    have h1 := single_block_sublist_le hBs4 (hA4 A (List.mem_singleton_self A))
      (hAlen A (List.mem_singleton_self A)) (hlcs A (List.mem_singleton_self A)) hcat hwX hwZ
    simp only [List.length_singleton, one_mul]
    omega
  | A :: A' :: As, hA4, hAlen, hlcs, pre, Z, suf, w, hcat, hwX, hwZ => by
    have hwX' : w <+ (List.replicate K 5 ++ A) ++ (List.replicate M 4 ++ xMid M K (A' :: As)) := by
      simpa only [xMid, List.append_assoc] using hwX
    obtain ⟨w₁, w₂, rfl, hw1A, hw2⟩ := List.sublist_append_iff.mp hwX'
    obtain ⟨w₄, w₃, rfl, hw4, hw3⟩ := List.sublist_append_iff.mp hw2
    obtain ⟨Z₁, Z₂, hZ12, hw1Z, hw2Z⟩ := List.append_sublist_iff.mp hwZ
    obtain ⟨Z₄, Z₃, hZ43, hw4Z, hw3Z⟩ := List.append_sublist_iff.mp hw2Z
    have hcat1 : pre ++ Z₁ ++ (Z₂ ++ suf) = yBlocks M K Bs := by
      have hcat' := hcat
      rw [hZ12] at hcat'
      simpa only [List.append_assoc] using hcat'
    have hcat3 : (pre ++ Z₁ ++ Z₄) ++ Z₃ ++ suf = yBlocks M K Bs := by
      have hcat1' := hcat1
      rw [hZ43] at hcat1'
      simpa only [List.append_assoc] using hcat1'
    have hb1 := single_block_sublist_le hBs4 (hA4 A (List.mem_cons_self ..))
      (hAlen A (List.mem_cons_self ..)) (hlcs A (List.mem_cons_self ..)) hcat1 hw1A hw1Z
    have hb4 := length_le_count_of_sublist_replicate hw4 hw4Z
    have hb3 := xMid_sublist_le hBs4 (A' :: As)
      (fun X hX => hA4 X (List.mem_cons_of_mem A hX))
      (fun X hX => hAlen X (List.mem_cons_of_mem A hX))
      (fun X hX => hlcs X (List.mem_cons_of_mem A hX))
      (pre ++ Z₁ ++ Z₄) Z₃ suf w₃ hcat3 hw3 hw3Z
    have hcntZ : Z.count 4 = Z₁.count 4 + Z₄.count 4 + Z₃.count 4 := by
      rw [hZ12, hZ43, List.count_append, List.count_append]
      omega
    simp only [List.length_append, List.length_cons, Nat.succ_mul] at hb3 ⊢
    omega

private def yBlocksBody (M K : ℕ) : List (List (Fin 6)) → List (Fin 6)
  | [] => []
  | B :: Bs => List.replicate M 4 ++ List.replicate K 5 ++ B ++ yBlocksBody M K Bs

private theorem yBlocks_eq_body_append (M K : ℕ) :
    ∀ Bs : List (List (Fin 6)), yBlocks M K Bs = yBlocksBody M K Bs ++ List.replicate M 4
  | [] => by simp [yBlocks, yBlocksBody]
  | B :: Bs => by
    simp only [yBlocks, yBlocksBody, yBlocks_eq_body_append M K Bs, List.append_assoc]

private theorem yBlocksBody_append (M K : ℕ) :
    ∀ Bs₁ Bs₂ : List (List (Fin 6)),
      yBlocksBody M K (Bs₁ ++ Bs₂) = yBlocksBody M K Bs₁ ++ yBlocksBody M K Bs₂
  | [], _ => by simp [yBlocksBody]
  | B :: Bs₁, Bs₂ => by
    simp only [List.cons_append, yBlocksBody, yBlocksBody_append M K Bs₁ Bs₂, List.append_assoc]

private theorem yBlocksBody_eq_replicate_append_xMid (M K : ℕ) :
    ∀ {Bs : List (List (Fin 6))}, Bs ≠ [] →
      yBlocksBody M K Bs = List.replicate M 4 ++ xMid M K Bs
  | [], h => absurd rfl h
  | [B], _ => by simp [yBlocksBody, xMid, List.append_assoc]
  | B :: B' :: Bs, _ => by
    have ih := yBlocksBody_eq_replicate_append_xMid M K (Bs := B' :: Bs) (by simp)
    rw [yBlocksBody, xMid, ih]
    simp only [List.append_assoc]

private theorem replicate_four_sublist_yBlocks (M K : ℕ) :
    ∀ Bs : List (List (Fin 6)), List.replicate ((Bs.length + 1) * M) 4 <+ yBlocks M K Bs
  | [] => by simp [yBlocks]
  | B :: Bs => by
    simp only [yBlocks, List.length_cons, List.append_assoc]
    have hsplit : (Bs.length + 1 + 1) * M = M + (Bs.length + 1) * M := by
      rw [Nat.add_mul, one_mul, Nat.add_comm]
    rw [hsplit, List.replicate_add]
    have htail : List.replicate ((Bs.length + 1) * M) 4 <+
        List.replicate K 5 ++ (B ++ yBlocks M K Bs) :=
      (replicate_four_sublist_yBlocks M K Bs).trans
        ((List.sublist_append_right B _).trans (List.sublist_append_right _ _))
    exact (List.Sublist.refl _).append htail

private theorem lcsLength_xMid_cons_cons_ge (M K : ℕ) (A A' B B' : List (Fin 6))
    (As Bs : List (List (Fin 6))) :
    K + lcsLength A B + M + lcsLength (xMid M K (A' :: As)) (xMid M K (B' :: Bs)) ≤
      lcsLength (xMid M K (A :: A' :: As)) (xMid M K (B :: B' :: Bs)) := by
  have hcat := lcsLength_append_ge
    (List.replicate K 5 ++ A ++ List.replicate M 4) (xMid M K (A' :: As))
    (List.replicate K 5 ++ B ++ List.replicate M 4) (xMid M K (B' :: Bs))
  have hhead := lcsLength_append_ge
    (List.replicate K 5 ++ A) (List.replicate M 4)
    (List.replicate K 5 ++ B) (List.replicate M 4)
  rw [lcsLength_replicate_append,
    show lcsLength (List.replicate M (4 : Fin 6)) (List.replicate M 4) = M by
      simpa using lcsLength_replicate_append M (4 : Fin 6) [] []] at hhead
  simp only [xMid]
  omega

/-- Completeness helper: matching `xMid M K As` against `xMid M K Bs` block-by-block gives at least
`As.length * K + (As.length - 1) * M + As.length * base`. -/
private theorem lcsLength_xMid_base (M K base : ℕ) :
    ∀ (As Bs : List (List (Fin 6))) (hlen : As.length = Bs.length),
      (∀ r (hr : r < As.length), base ≤ lcsLength As[r] (Bs[r]'(hlen ▸ hr))) →
      As.length * K + (As.length - 1) * M + As.length * base ≤
        lcsLength (xMid M K As) (xMid M K Bs)
  | [], [], _, _ => by simp [xMid]
  | [], _ :: _, hlen, _ | _ :: _, [], hlen, _ => by simp at hlen
  | [A], [B], _, hall => by
    have h0 := hall 0 (by simp)
    simp only [List.getElem_cons_zero] at h0
    simp only [xMid, lcsLength_replicate_append, List.length_singleton, one_mul, Nat.sub_self,
      zero_mul, add_zero]
    omega
  | A :: A' :: As, B :: B' :: Bs, hlen, hall => by
    have hlen' : (A' :: As).length = (B' :: Bs).length := by
      simp only [List.length_cons] at hlen ⊢
      omega
    have h0 := hall 0 (by simp)
    simp only [List.getElem_cons_zero] at h0
    have ih := lcsLength_xMid_base M K base (A' :: As) (B' :: Bs) hlen' fun i hi => by
      have h := hall (i + 1) (by simp only [List.length_cons] at hi ⊢; omega)
      rw [List.getElem_cons_succ, List.getElem_cons_succ] at h
      exact h
    have hstep := lcsLength_xMid_cons_cons_ge M K A A' B B' As Bs
    simp only [List.length_cons, Nat.succ_mul] at ih ⊢
    have hM : (As.length + 1 + 1 - 1) * M = (As.length + 1 - 1) * M + M := by
      have : As.length + 1 + 1 - 1 = (As.length + 1 - 1) + 1 := by omega
      rw [this, Nat.succ_mul]
    omega

private theorem lcsLength_xMid_good (M K base : ℕ) :
    ∀ (As Bs : List (List (Fin 6))) (hlen : As.length = Bs.length),
      (∀ r (hr : r < As.length), base ≤ lcsLength As[r] (Bs[r]'(hlen ▸ hr))) →
      (∃ r, ∃ hr : r < As.length, base + 1 ≤ lcsLength As[r] (Bs[r]'(hlen ▸ hr))) →
      As.length * K + (As.length - 1) * M + As.length * base + 1 ≤
        lcsLength (xMid M K As) (xMid M K Bs)
  | [], _, _, _, ⟨_, hr, _⟩ => absurd hr (Nat.not_lt_zero _)
  | _ :: _, [], hlen, _, _ => by simp at hlen
  | [A], [B], _, _, ⟨r, hr, hgood⟩ => by
    have hr0 : r = 0 := by
      simp only [List.length_singleton] at hr
      omega
    subst hr0
    simp only [List.getElem_cons_zero] at hgood
    simp only [xMid, lcsLength_replicate_append, List.length_singleton, one_mul, Nat.sub_self,
      zero_mul, add_zero]
    omega
  | A :: A' :: As, B :: B' :: Bs, hlen, hall, ⟨r, hr, hgood⟩ => by
    have hlen' : (A' :: As).length = (B' :: Bs).length := by
      simp only [List.length_cons] at hlen ⊢
      omega
    have hstep := lcsLength_xMid_cons_cons_ge M K A A' B B' As Bs
    have hM : (As.length + 1 + 1 - 1) * M = (As.length + 1 - 1) * M + M := by
      have : As.length + 1 + 1 - 1 = (As.length + 1 - 1) + 1 := by omega
      rw [this, Nat.succ_mul]
    cases r with
    | zero =>
      simp only [List.getElem_cons_zero] at hgood
      have ht := lcsLength_xMid_base M K base (A' :: As) (B' :: Bs) hlen' fun i hi => by
        have h := hall (i + 1) (by simp only [List.length_cons] at hi ⊢; omega)
        rw [List.getElem_cons_succ, List.getElem_cons_succ] at h
        exact h
      simp only [List.length_cons, Nat.succ_mul] at ht ⊢
      omega
    | succ r' =>
      have h0 := hall 0 (by simp)
      simp only [List.getElem_cons_zero] at h0
      have hr' : r' < (A' :: As).length := by
        simp only [List.length_cons] at hr ⊢
        omega
      have hgood' : base + 1 ≤ lcsLength (A' :: As)[r'] ((B' :: Bs)[r']'(hlen' ▸ hr')) := by
        rw [List.getElem_cons_succ, List.getElem_cons_succ] at hgood
        exact hgood
      have ht := lcsLength_xMid_good M K base (A' :: As) (B' :: Bs) hlen'
        (fun i hi => by
          have h := hall (i + 1) (by simp only [List.length_cons] at hi ⊢; omega)
          rw [List.getElem_cons_succ, List.getElem_cons_succ] at h
          exact h)
        ⟨r', hr', hgood'⟩
      simp only [List.length_cons, Nat.succ_mul] at ht ⊢
      omega

private theorem lcsLength_pad_yBlocks (M P : ℕ) (Bs : List (List (Fin 6)))
    (hP : Bs.length + 1 ≤ P) :
    (Bs.length + 1) * M ≤ lcsLength (List.replicate (P * M) 4) (yBlocks M M Bs) := by
  have hsubX : List.replicate ((Bs.length + 1) * M) (4 : Fin 6) <+ List.replicate (P * M) 4 :=
    List.sublist_replicate_iff.mpr ⟨_, Nat.mul_le_mul_right M hP, rfl⟩
  simpa only [List.length_replicate] using
    length_le_lcsLength hsubX (replicate_four_sublist_yBlocks M M Bs)

private theorem orthogonal_iff_forall_lt_dim {p : List (List Bool) × List (List Bool)}
    {a b : List Bool} (ha : a ∈ p.1) :
    OV.Orthogonal a b ↔ ∀ i < OV.dim p, a.getD i false = false ∨ b.getD i false = false := by
  have hle : a.length ≤ OV.dim p :=
    Turing.MultiTapeTM.le_listMax (List.mem_append_left p.2 ha)
  rw [OV.orthogonal_iff_forall_lt]
  refine ⟨fun h i _ => ?_, fun h i hi => h i (lt_of_lt_of_le hi hle)⟩
  by_cases hi : i < a.length
  · exact h i hi
  · left
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (not_lt.mp hi)]
    rfl

/-- An instance `(fst, snd, target)` of the Longest Common Subsequence decision problem over
alphabet `α`: asking whether `target ≤ lcsLength fst snd`. -/
@[ext]
structure LCSInstance (α : Type*) where
  /-- First input string. -/
  fst : List α
  /-- Second input string. -/
  snd : List α
  /-- Minimum required common subsequence length. -/
  target : ℕ

private def paddedBs (nA : ℕ) (dummyB : List (Fin 6)) (Bs : List (List (Fin 6))) :
    List (List (Fin 6)) :=
  List.replicate (nA - 1) dummyB ++ Bs ++ List.replicate (nA - 1) dummyB

private theorem paddedBs_length (nA : ℕ) (dummyB : List (Fin 6)) (Bs : List (List (Fin 6))) :
    (paddedBs nA dummyB Bs).length = 2 * (nA - 1) + Bs.length := by
  simp only [paddedBs, List.length_append, List.length_replicate]
  omega

private theorem mem_paddedBs {nA : ℕ} {dummyB : List (Fin 6)} {Bs : List (List (Fin 6))}
    {B : List (Fin 6)} (hB : B ∈ paddedBs nA dummyB Bs) : B = dummyB ∨ B ∈ Bs := by
  simp only [paddedBs, List.mem_append] at hB
  rcases hB with (h | h) | h
  · exact Or.inl (List.eq_of_mem_replicate h)
  · exact Or.inr h
  · exact Or.inl (List.eq_of_mem_replicate h)

private def pairSelectLCS (As Bs : List (List (Fin 6))) (dummyB : List (Fin 6)) (Cbase M : ℕ) :
    LCSInstance (Fin 6) :=
  let nA := As.length
  let nB := Bs.length
  let pad := List.replicate ((nA + nB - 1) * M) (4 : Fin 6)
  let X := pad ++ xMid M M As ++ pad
  let Y := yBlocks M M (paddedBs nA dummyB Bs)
  let T := (2 * nA + nB - 1) * M + nA * M + nA * Cbase + 1
  ⟨X, Y, T⟩

private theorem pairSelectLCS_fst_length_le {As Bs : List (List (Fin 6))} {dummyB : List (Fin 6)}
    {Cbase M L : ℕ} (hAs : ∀ A ∈ As, A.length ≤ L) :
    (pairSelectLCS As Bs dummyB Cbase M).fst.length ≤
      2 * ((As.length + Bs.length - 1) * M) + As.length * (M + L + M) := by
  unfold pairSelectLCS
  simp only [List.length_append, List.length_replicate]
  have hmid := xMid_length_le M M L As hAs
  omega

private theorem pairSelectLCS_snd_length_le {As Bs : List (List (Fin 6))} {dummyB : List (Fin 6)}
    {Cbase M L : ℕ} (hdum : dummyB.length ≤ L) (hBs : ∀ B ∈ Bs, B.length ≤ L) :
    let nB' := 2 * (As.length - 1) + Bs.length
    (pairSelectLCS As Bs dummyB Cbase M).snd.length ≤
      (nB' + 1) * M + nB' * (M + L) := by
  unfold pairSelectLCS
  have hB'_le : ∀ B ∈ paddedBs As.length dummyB Bs, B.length ≤ L := fun B hB =>
    (mem_paddedBs hB).elim (fun h => h ▸ hdum) (hBs B)
  simpa only [paddedBs_length] using yBlocks_length_le M M L (paddedBs As.length dummyB Bs) hB'_le

private theorem pairSelectLCS_sound {As Bs : List (List (Fin 6))} {dummyB : List (Fin 6)}
    {Cbase M : ℕ} (hAs_ne : As ≠ []) (hBs_ne : Bs ≠ [])
    (hAs4 : ∀ A ∈ As, ∀ c ∈ A, c ≠ 4) (hBs4 : ∀ B ∈ Bs, ∀ c ∈ B, c ≠ 4)
    (hdum4 : ∀ c ∈ dummyB, c ≠ 4)
    (hAs_len : ∀ A ∈ As, A.length ≤ M + Cbase)
    (hDum : ∀ A ∈ As, lcsLength A dummyB = Cbase)
    (hge : (pairSelectLCS As Bs dummyB Cbase M).target ≤
      lcsLength (pairSelectLCS As Bs dummyB Cbase M).fst
        (pairSelectLCS As Bs dummyB Cbase M).snd) :
    ∃ A ∈ As, ∃ B ∈ Bs, Cbase + 1 ≤ lcsLength A B := by
  unfold pairSelectLCS at hge
  dsimp only at hge
  have hnA : 1 ≤ As.length := List.length_pos_of_ne_nil hAs_ne
  have hnB : 1 ≤ Bs.length := List.length_pos_of_ne_nil hBs_ne
  set Bs' := paddedBs As.length dummyB Bs
  by_contra hno
  push Not at hno
  have hBs'4 : ∀ B ∈ Bs', ∀ c ∈ B, c ≠ 4 := fun B hB c hc =>
    (mem_paddedBs hB).elim (fun h => hdum4 c (h ▸ hc)) (fun h => hBs4 B h c hc)
  have hlcs_le : ∀ A ∈ As, ∀ B ∈ Bs', lcsLength A B ≤ Cbase := fun A hA B hB =>
    (mem_paddedBs hB).elim (fun h => h ▸ (hDum A hA).le) (fun h => Nat.le_of_lt_succ (hno A hA B h))
  have hbound : lcsLength (List.replicate ((As.length + Bs.length - 1) * M) 4 ++ xMid M M As ++
        List.replicate ((As.length + Bs.length - 1) * M) 4) (yBlocks M M Bs') ≤
      (2 * As.length + Bs.length - 1) * M + As.length * M + As.length * Cbase := by
    refine lcsLength_le_of_forall_sublist fun w hwX hwY => ?_
    obtain ⟨wLR, wR, rfl, hwLR, hwR⟩ := List.sublist_append_iff.mp hwX
    obtain ⟨wL, wM, rfl, hwL, hwM⟩ := List.sublist_append_iff.mp hwLR
    obtain ⟨YLR, YR, hYLR, hwLRY, hwRY⟩ := List.append_sublist_iff.mp hwY
    obtain ⟨YL, YM, hYL, hwLY, hwMY⟩ := List.append_sublist_iff.mp hwLRY
    have hcatM : YL ++ YM ++ YR = yBlocks M M Bs' := by simpa only [hYL] using hYLR.symm
    have hbL := length_le_count_of_sublist_replicate hwL hwLY
    have hbR := length_le_count_of_sublist_replicate hwR hwRY
    have hbM := xMid_sublist_le hBs'4 As hAs4 hAs_len hlcs_le YL YM YR wM hcatM hwM hwMY
    have hcnt_tot : YL.count 4 + YM.count 4 + YR.count 4 = (2 * As.length + Bs.length - 1) * M := by
      have h1 : (yBlocks M M Bs').count 4 = YL.count 4 + YM.count 4 + YR.count 4 := by
        rw [← hcatM, List.count_append, List.count_append]
      rw [← h1, yBlocks_count_four M M Bs' hBs'4, paddedBs_length]
      have : 2 * (As.length - 1) + Bs.length + 1 = 2 * As.length + Bs.length - 1 := by omega
      rw [this]
    simp only [List.length_append, Nat.mul_add] at hbM ⊢
    omega
  omega

private theorem paddedBs_align_split {Bs : List (List (Fin 6))} {dummyB : List (Fin 6)}
    {nA M i j : ℕ} (hi : i < nA) (hj : j < Bs.length) :
    let Bs' := paddedBs nA dummyB Bs
    let s := nA - 1 + j - i
    ∃ L Cmid R : List (List (Fin 6)),
      L.length = s ∧ Cmid.length = nA ∧ R.length = 2 * nA + Bs.length - 2 - (s + nA) ∧
        yBlocks M M Bs' = yBlocks M M L ++ xMid M M Cmid ++ yBlocks M M R ∧
        (∀ r (hr : r < Cmid.length), Cmid[r] ∈ Bs') ∧
        ∀ hi' : i < Cmid.length, Cmid[i] = Bs[j] := by
  intro Bs' s
  let L := Bs'.take s
  let Cmid := (Bs'.drop s).take nA
  let R := Bs'.drop (s + nA)
  have hBs'_len : Bs'.length = 2 * nA + Bs.length - 2 := by
    rw [paddedBs_length]
    omega
  have hL_len : L.length = s := List.length_take_of_le (by omega)
  have hC_len : Cmid.length = nA := by
    simp only [Cmid, List.length_take, List.length_drop]
    omega
  have hR_len : R.length = 2 * nA + Bs.length - 2 - (s + nA) := by
    simp only [R, List.length_drop, hBs'_len]
  have hBs'_eq : L ++ Cmid ++ R = Bs' := by
    simp only [L, Cmid, R]
    rw [List.append_assoc, ← List.drop_drop, List.take_append_drop, List.take_append_drop]
  have hC_ne : Cmid ≠ [] := fun h => by
    rw [h] at hC_len
    simp at hC_len
    omega
  have hY_split : yBlocks M M Bs' = yBlocks M M L ++ xMid M M Cmid ++ yBlocks M M R := by
    rw [← hBs'_eq, yBlocks_eq_body_append, yBlocksBody_append, yBlocksBody_append,
      yBlocksBody_eq_replicate_append_xMid M M hC_ne, yBlocks_eq_body_append M M L,
      yBlocks_eq_body_append M M R]
    simp only [List.append_assoc]
  refine ⟨L, Cmid, R, hL_len, hC_len, hR_len, hY_split, fun r hr => ?_, fun hi' => ?_⟩
  · rw [← hBs'_eq]
    exact List.mem_append_left R (List.mem_append_right L (List.getElem_mem hr))
  · have h1 : Cmid[i] = Bs'[s + i]'(by omega) := by
      simp only [Cmid, List.getElem_take, List.getElem_drop]
    rw [h1]
    have hsi : s + i = (nA - 1) + j := by omega
    simp only [Bs', paddedBs, List.append_assoc, hsi]
    rw [List.getElem_append_right (by simp), List.getElem_append_left (by simp; omega)]
    simp

private theorem pairSelectLCS_complete {As Bs : List (List (Fin 6))} {dummyB : List (Fin 6)}
    {Cbase M : ℕ} (hAs_ne : As ≠ []) (hBs_ne : Bs ≠ [])
    (hBase : ∀ A ∈ As, ∀ B ∈ Bs, Cbase ≤ lcsLength A B)
    (hDum : ∀ A ∈ As, lcsLength A dummyB = Cbase)
    (hex : ∃ A ∈ As, ∃ B ∈ Bs, Cbase + 1 ≤ lcsLength A B) :
    (pairSelectLCS As Bs dummyB Cbase M).target ≤
      lcsLength (pairSelectLCS As Bs dummyB Cbase M).fst
        (pairSelectLCS As Bs dummyB Cbase M).snd := by
  unfold pairSelectLCS
  dsimp only
  rcases hex with ⟨A, hA, B, hB, hhit⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hA
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hB
  set nA := As.length
  set nB := Bs.length
  have hnA : 1 ≤ nA := List.length_pos_of_ne_nil hAs_ne
  have hnB : 1 ≤ nB := List.length_pos_of_ne_nil hBs_ne
  set pad := List.replicate ((nA + nB - 1) * M) (4 : Fin 6)
  set s : ℕ := nA - 1 + j - i
  obtain ⟨L, Cmid, R, hL_len, hC_len, hR_len, hY_split, hC_mem, hCi⟩ :=
    paddedBs_align_split (dummyB := dummyB) (M := M) hi hj
  have hL_4 : (L.length + 1) * M ≤ lcsLength pad (yBlocks M M L) :=
    lcsLength_pad_yBlocks M (nA + nB - 1) L (by omega)
  have hR_4 : (R.length + 1) * M ≤ lcsLength pad (yBlocks M M R) :=
    lcsLength_pad_yBlocks M (nA + nB - 1) R (by omega)
  have hall_base : ∀ r (hr : r < As.length), Cbase ≤ lcsLength As[r] (Cmid[r]'(by omega)) := by
    intro r hr
    exact (mem_paddedBs (hC_mem r (by omega))).elim
      (fun h => by rw [h, hDum _ (List.getElem_mem hr)]) (hBase _ (List.getElem_mem hr) _)
  have hgood : Cbase + 1 ≤ lcsLength (As[i]'hi) (Cmid[i]'(by omega)) := by
    rw [hCi (by omega)]
    exact hhit
  have hmid := lcsLength_xMid_good M M Cbase As Cmid hC_len.symm hall_base ⟨i, hi, hgood⟩
  have hcat1 := lcsLength_append_ge (pad ++ xMid M M As) pad
    (yBlocks M M L ++ xMid M M Cmid) (yBlocks M M R)
  have hcat2 := lcsLength_append_ge pad (xMid M M As) (yBlocks M M L) (xMid M M Cmid)
  rw [hY_split]
  have h4tot : (L.length + 1) * M + (nA - 1) * M + (R.length + 1) * M =
      (2 * nA + nB - 1) * M := by
    have hsum : (L.length + 1) + (nA - 1) + (R.length + 1) = 2 * nA + nB - 1 := by omega
    rw [← Nat.add_mul, ← Nat.add_mul, hsum]
  have hAs_eq : As.length = nA := rfl
  rw [hAs_eq] at hmid
  omega

private theorem pairSelectLCS_lcsLength_iff {As Bs : List (List (Fin 6))} {dummyB : List (Fin 6)}
    {Cbase M : ℕ} (hAs_ne : As ≠ []) (hBs_ne : Bs ≠ [])
    (hAs4 : ∀ A ∈ As, ∀ c ∈ A, c ≠ 4) (hBs4 : ∀ B ∈ Bs, ∀ c ∈ B, c ≠ 4)
    (hdum4 : ∀ c ∈ dummyB, c ≠ 4)
    (hAs_len : ∀ A ∈ As, A.length ≤ M + Cbase)
    (hBase : ∀ A ∈ As, ∀ B ∈ Bs, Cbase ≤ lcsLength A B)
    (hDum : ∀ A ∈ As, lcsLength A dummyB = Cbase) :
    (pairSelectLCS As Bs dummyB Cbase M).target ≤
        lcsLength (pairSelectLCS As Bs dummyB Cbase M).fst
          (pairSelectLCS As Bs dummyB Cbase M).snd ↔
      ∃ A ∈ As, ∃ B ∈ Bs, Cbase + 1 ≤ lcsLength A B :=
  ⟨pairSelectLCS_sound hAs_ne hBs_ne hAs4 hBs4 hdum4 hAs_len hDum,
    pairSelectLCS_complete hAs_ne hBs_ne hBase hDum⟩

/-- **Linear-size combinatorial reduction from Orthogonal Vectors (`OV`) to LCS over `Fin 6`**
(combinatorial core inspired by [AbboudBackursWilliams2015] and [BringmannKunnemann2015], using
original 6-symbol guard/normalize/lock gadgets; no `MultiTapeTM` time bound or conditional `OVH`
lower bound is formalized here). Given `p = (A, B)`, if either list is empty returns
`⟨[], [], 1⟩`; otherwise outputs `⟨X, Y, T⟩` over `Fin 6` with
`|X|, |Y| = O((|A| + |B|) · (OV.dim p + 1))` and `T ≤ lcsLength X Y ↔ p ∈ OV`. -/
def ovToLCS (p : List (List Bool) × List (List Bool)) : LCSInstance (Fin 6) :=
  let nA := p.1.length
  let nB := p.2.length
  if nA = 0 ∨ nB = 0 then
    ⟨[], [], 1⟩
  else
    let d := OV.dim p
    pairSelectLCS (p.1.map (nvgA d)) (p.2.map (nvgB d)) (dummyB d) (vecTarget d - 1) (lockLen d)

theorem ovToLCS_of_empty {p : List (List Bool) × List (List Bool)}
    (hp : p.1 = [] ∨ p.2 = []) :
    ovToLCS p = ⟨[], [], 1⟩ := by
  rcases hp with h | h <;> simp [ovToLCS, h]

theorem ovToLCS_target_of_nonempty {p : List (List Bool) × List (List Bool)}
    (hp₁ : p.1 ≠ []) (hp₂ : p.2 ≠ []) :
    (ovToLCS p).target =
      (2 * p.1.length + p.2.length - 1) * (14 * OV.dim p + 9) +
        p.1.length * (14 * OV.dim p + 9) + p.1.length * (6 * OV.dim p + 3) + 1 := by
  have hemp : ¬(p.1.length = 0 ∨ p.2.length = 0) := by
    rintro (h | h)
    · exact hp₁ (List.eq_nil_of_length_eq_zero h)
    · exact hp₂ (List.eq_nil_of_length_eq_zero h)
  simp only [ovToLCS, hemp, ↓reduceIte, pairSelectLCS, List.length_map, lockLen, vecTarget]
  have h14 : 2 * (6 * OV.dim p + 4 + OV.dim p) + 1 = 14 * OV.dim p + 9 := by omega
  have h6 : 6 * OV.dim p + 4 - 1 = 6 * OV.dim p + 3 := by omega
  rw [h14, h6]

private theorem vecBits_eq_append_replicate {d : ℕ} {u : List Bool} (hu : u.length ≤ d) :
    vecBits d u = u ++ List.replicate (d - u.length) false := by
  refine List.ext_getElem (by simp [vecBits]; omega) fun i hi _ => ?_
  simp only [vecBits, List.getElem_ofFn, List.getD]
  by_cases hiu : i < u.length
  · rw [List.getElem?_eq_getElem hiu, Option.getD_some, List.getElem_append_left hiu]
  · rw [List.getElem?_eq_none (by omega), Option.getD_none, List.getElem_append_right (by omega),
      List.getElem_replicate]

private theorem vgCore_eq_flatMap (cg : Bool → List (Fin 6)) (bs : List Bool) :
    vgCore cg bs = bs.flatMap (fun b => List.replicate 4 2 ++ cg b) ++ List.replicate 4 2 := by
  induction bs with
  | nil => simp [vgCore]
  | cons b bs ih => simp [vgCore, ih, List.append_assoc]

private theorem xMid_cons_eq (M K : ℕ) (A : List (Fin 6)) (As : List (List (Fin 6))) :
    xMid M K (A :: As) =
      (List.replicate K 5 ++ A) ++
        As.flatMap (fun A' => List.replicate M 4 ++ (List.replicate K 5 ++ A')) := by
  induction As generalizing A with
  | nil => simp [xMid]
  | cons A' As ih =>
    rw [xMid, ih A', List.flatMap_cons]
    simp only [List.append_assoc]

private theorem yBlocks_eq_flatMap (M K : ℕ) (Bs : List (List (Fin 6))) :
    yBlocks M K Bs =
      Bs.flatMap (fun B => List.replicate M 4 ++ List.replicate K 5 ++ B) ++
        List.replicate M 4 := by
  induction Bs with
  | nil => simp [yBlocks]
  | cons B Bs ih => simp [yBlocks, ih, List.append_assoc]

private theorem flatMap_replicate_eq_flatten {α β : Type*} (k : ℕ) (a : α) (f : α → List β) :
    (List.replicate k a).flatMap f = (List.replicate k (f a)).flatten := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, ih]

/-- Explicit closed-form unfolding of `(ovToLCS p).fst` on nonempty instances. -/
theorem ovToLCS_fst_of_nonempty {p : List (List Bool) × List (List Bool)}
    (hp₁ : p.1 ≠ []) (hp₂ : p.2 ≠ []) :
    (ovToLCS p).fst =
      List.replicate ((p.1.length + p.2.length - 1) * (14 * OV.dim p + 9)) (4 : Fin 6) ++
        (match p.1 with
         | [] => ([] : List (Fin 6))
         | u :: us =>
           (List.replicate (14 * OV.dim p + 9) (5 : Fin 6) ++
             List.replicate (6 * OV.dim p + 3) 3 ++
             u.flatMap (fun a => List.replicate 4 2 ++ if a then [1, 1, 1] else [0, 1, 0]) ++
             (List.replicate (OV.dim p - u.length)
               (List.replicate 4 2 ++ [0, 1, 0])).flatten ++
             List.replicate 4 2) ++
           us.flatMap (fun u =>
             List.replicate (14 * OV.dim p + 9) (4 : Fin 6) ++
             (List.replicate (14 * OV.dim p + 9) 5 ++
               List.replicate (6 * OV.dim p + 3) 3 ++
               u.flatMap (fun a => List.replicate 4 2 ++ if a then [1, 1, 1] else [0, 1, 0]) ++
               (List.replicate (OV.dim p - u.length)
                 (List.replicate 4 2 ++ [0, 1, 0])).flatten ++
               List.replicate 4 2))) ++
      List.replicate ((p.1.length + p.2.length - 1) * (14 * OV.dim p + 9)) 4 := by
  have hemp : ¬(p.1.length = 0 ∨ p.2.length = 0) := by
    rintro (h | h)
    · exact hp₁ (List.eq_nil_of_length_eq_zero h)
    · exact hp₂ (List.eq_nil_of_length_eq_zero h)
  have h14 : lockLen (OV.dim p) = 14 * OV.dim p + 9 := by simp only [lockLen, vecTarget]; omega
  have h6 : vecTarget (OV.dim p) - 1 = 6 * OV.dim p + 3 := by simp only [vecTarget]; omega
  have hcgA (a : Bool) : cgA a = if a then [1, 1, 1] else [0, 1, 0] := by cases a <;> rfl
  have hnvgA (w : List Bool) (hw : w.length ≤ OV.dim p) :
      List.replicate (14 * OV.dim p + 9) (5 : Fin 6) ++ nvgA (OV.dim p) w =
        List.replicate (14 * OV.dim p + 9) 5 ++
          List.replicate (6 * OV.dim p + 3) 3 ++
          w.flatMap (fun a => List.replicate 4 2 ++ if a then [1, 1, 1] else [0, 1, 0]) ++
          (List.replicate (OV.dim p - w.length) (List.replicate 4 2 ++ [0, 1, 0])).flatten ++
          List.replicate 4 2 := by
    simp only [nvgA, h6, ovVecGadgetA, vecBits_eq_append_replicate hw, vgCore_eq_flatMap,
      List.flatMap_append, flatMap_replicate_eq_flatten, hcgA, Bool.false_eq_true, ↓reduceIte,
      List.append_assoc]
  simp only [ovToLCS, hemp, ↓reduceIte, pairSelectLCS, List.length_map, h14]
  congr 1; congr 1
  cases h1 : p.1 with
  | nil => exact absurd h1 hp₁
  | cons u us =>
    rw [List.map_cons, xMid_cons_eq, hnvgA u (Turing.MultiTapeTM.le_listMax
      (List.mem_append_left p.2 (h1 ▸ List.mem_cons_self ..))), List.flatMap_map]
    congr 1
    refine List.flatMap_congr fun w hw => ?_
    rw [hnvgA w (Turing.MultiTapeTM.le_listMax
      (List.mem_append_left p.2 (h1 ▸ List.mem_cons_of_mem u hw)))]

/-- Explicit closed-form unfolding of `(ovToLCS p).snd` on nonempty instances. -/
theorem ovToLCS_snd_of_nonempty {p : List (List Bool) × List (List Bool)}
    (hp₁ : p.1 ≠ []) (hp₂ : p.2 ≠ []) :
    (ovToLCS p).snd =
      (List.replicate (p.1.length - 1)
        (List.replicate (14 * OV.dim p + 9) (4 : Fin 6) ++ List.replicate (14 * OV.dim p + 9) 5 ++
          List.replicate (6 * OV.dim p + 3) 3)).flatten ++
      p.2.flatMap (fun v =>
        List.replicate (14 * OV.dim p + 9) (4 : Fin 6) ++
          List.replicate (14 * OV.dim p + 9) 5 ++
          v.flatMap (fun b => List.replicate 4 2 ++ if b then [0, 0, 0] else [1, 0, 1]) ++
          (List.replicate (OV.dim p - v.length) (List.replicate 4 2 ++ [1, 0, 1])).flatten ++
          List.replicate 4 2 ++ List.replicate (6 * OV.dim p + 3) 3) ++
      (List.replicate (p.1.length - 1)
        (List.replicate (14 * OV.dim p + 9) (4 : Fin 6) ++ List.replicate (14 * OV.dim p + 9) 5 ++
          List.replicate (6 * OV.dim p + 3) 3)).flatten ++
      List.replicate (14 * OV.dim p + 9) 4 := by
  have hemp : ¬(p.1.length = 0 ∨ p.2.length = 0) := by
    rintro (h | h)
    · exact hp₁ (List.eq_nil_of_length_eq_zero h)
    · exact hp₂ (List.eq_nil_of_length_eq_zero h)
  have h14 : lockLen (OV.dim p) = 14 * OV.dim p + 9 := by simp only [lockLen, vecTarget]; omega
  have h6 : vecTarget (OV.dim p) - 1 = 6 * OV.dim p + 3 := by simp only [vecTarget]; omega
  have hcgB (b : Bool) : cgB b = if b then [0, 0, 0] else [1, 0, 1] := by cases b <;> rfl
  simp only [ovToLCS, hemp, ↓reduceIte, pairSelectLCS, List.length_map, h14, yBlocks_eq_flatMap,
    paddedBs, List.flatMap_append, flatMap_replicate_eq_flatten, dummyB, h6, List.flatMap_map]
  congr 1; congr 1; congr 1
  refine List.flatMap_congr fun v hv => ?_
  have hvle : v.length ≤ OV.dim p :=
    Turing.MultiTapeTM.le_listMax (List.mem_append_right p.1 hv)
  simp only [nvgB, h6, ovVecGadgetB, vecBits_eq_append_replicate hvle, vgCore_eq_flatMap,
    List.flatMap_append, flatMap_replicate_eq_flatten, hcgB, Bool.false_eq_true, ↓reduceIte,
    List.append_assoc]

private theorem pairSelectLCS_ov_iff {A B : List (List Bool)} {d : ℕ}
    (hA_ne : A ≠ []) (hB_ne : B ≠ []) :
    (pairSelectLCS (A.map (nvgA d)) (B.map (nvgB d)) (dummyB d)
        (vecTarget d - 1) (lockLen d)).target ≤
      lcsLength
        (pairSelectLCS (A.map (nvgA d)) (B.map (nvgB d)) (dummyB d)
          (vecTarget d - 1) (lockLen d)).fst
        (pairSelectLCS (A.map (nvgA d)) (B.map (nvgB d)) (dummyB d)
          (vecTarget d - 1) (lockLen d)).snd ↔
      ∃ a ∈ A, ∃ b ∈ B, vecTarget d - 1 + 1 ≤ lcsLength (nvgA d a) (nvgB d b) := by
  have hAs_ne : A.map (nvgA d) ≠ [] := by simpa only [ne_eq, List.map_eq_nil_iff] using hA_ne
  have hBs_ne : B.map (nvgB d) ≠ [] := by simpa only [ne_eq, List.map_eq_nil_iff] using hB_ne
  have hpair := pairSelectLCS_lcsLength_iff (As := A.map (nvgA d)) (Bs := B.map (nvgB d))
    (dummyB := dummyB d) (Cbase := vecTarget d - 1) (M := lockLen d) hAs_ne hBs_ne
    (fun X hX c hc => by
      obtain ⟨u, _, rfl⟩ := List.mem_map.mp hX
      have := nvgA_mem_lt_four d u hc
      intro hEq
      subst hEq
      omega)
    (fun Y hY c hc => by
      obtain ⟨v, _, rfl⟩ := List.mem_map.mp hY
      have := nvgB_mem_lt_four d v hc
      intro hEq
      subst hEq
      omega)
    (fun c hc => by
      have := dummyB_mem_lt_four d hc
      intro hEq
      subst hEq
      omega)
    (fun X hX => by
      obtain ⟨u, _, rfl⟩ := List.mem_map.mp hX
      rw [nvgA_length]
      simp only [lockLen, vecTarget]
      omega)
    (fun X hX Y hY => by
      obtain ⟨u, _, rfl⟩ := List.mem_map.mp hX
      obtain ⟨v, _, rfl⟩ := List.mem_map.mp hY
      exact lcsLength_nvg_ge_sub_one d u v)
    (fun X hX => by
      obtain ⟨u, _, rfl⟩ := List.mem_map.mp hX
      exact lcsLength_nvg_dummy d u)
  simpa only [List.mem_map, exists_exists_and_eq_and] using hpair

/-- **Completeness and soundness of `ovToLCS`** (combinatorial core inspired by
[AbboudBackursWilliams2015] and [BringmannKunnemann2015]): for every `OV` instance `p`
(including empty, rectangular, ragged, and `d = 0` instances),
`(ovToLCS p).target ≤ lcsLength (ovToLCS p).fst (ovToLCS p).snd ↔ p ∈ OV`. -/
theorem ovToLCS_lcsLength_iff (p : List (List Bool) × List (List Bool)) :
    (ovToLCS p).target ≤ lcsLength (ovToLCS p).fst (ovToLCS p).snd ↔ p ∈ OV := by
  unfold ovToLCS
  by_cases hemp : p.1.length = 0 ∨ p.2.length = 0
  · simp only [hemp, ↓reduceIte, lcsLength_nil_left]
    constructor
    · intro h
      omega
    · rintro ⟨a, ha, b, hb, _⟩
      rcases hemp with h0 | h0
      · exact False.elim (List.not_mem_nil (List.eq_nil_of_length_eq_zero h0 ▸ ha))
      · exact False.elim (List.not_mem_nil (List.eq_nil_of_length_eq_zero h0 ▸ hb))
  · simp only [hemp, ↓reduceIte]
    have hA_ne : p.1 ≠ [] := fun h => hemp (Or.inl (by simp [h]))
    have hB_ne : p.2 ≠ [] := fun h => hemp (Or.inr (by simp [h]))
    rw [pairSelectLCS_ov_iff hA_ne hB_ne]
    set d := OV.dim p
    have hCpos : 1 ≤ vecTarget d := by simp [vecTarget]
    constructor
    · rintro ⟨a, ha, b, hb, hge⟩
      refine ⟨a, ha, b, hb, (orthogonal_iff_forall_lt_dim ha).mpr ?_⟩
      by_contra hnot
      have hle : lcsLength (nvgA d a) (nvgB d b) ≤ vecTarget d - 1 :=
        lcsLength_nvg_le_of_not_orth hnot
      omega
    · rintro ⟨a, ha, b, hb, horth⟩
      refine ⟨a, ha, b, hb, ?_⟩
      have hge : vecTarget d ≤ lcsLength (nvgA d a) (nvgB d b) :=
        lcsLength_nvg_ge_of_orth ((orthogonal_iff_forall_lt_dim ha).mp horth)
      omega

/-- **Indel edit-distance corollary of `ovToLCS_lcsLength_iff`:** combining `ovToLCS_lcsLength_iff`
with `Cslib.Algorithms.Lean.EditDistance.editDist_indel_add_two_mul`, `p ∈ OV` if and only if the
insertion–deletion edit distance of `(ovToLCS p).fst` and `(ovToLCS p).snd` satisfies
`editDist Costs.indel (ovToLCS p).fst (ovToLCS p).snd + 2 * (ovToLCS p).target ≤
|(ovToLCS p).fst| + |(ovToLCS p).snd|`. -/
theorem ovToLCS_editDist_indel_iff (p : List (List Bool) × List (List Bool)) :
    editDist Costs.indel (ovToLCS p).fst (ovToLCS p).snd + 2 * (ovToLCS p).target ≤
        (ovToLCS p).fst.length + (ovToLCS p).snd.length ↔
      p ∈ OV := by
  rw [← ovToLCS_lcsLength_iff]
  have hduality := editDist_indel_add_two_mul (ovToLCS p).fst (ovToLCS p).snd
  omega

/-- Linear length bound for the first output string of `ovToLCS`:
`|(ovToLCS p).fst| ≤ 69 * (|p.1| + |p.2|) * (OV.dim p + 1)`. -/
theorem ovToLCS_fst_length_le (p : List (List Bool) × List (List Bool)) :
    (ovToLCS p).fst.length ≤ 69 * (p.1.length + p.2.length) * (OV.dim p + 1) := by
  unfold ovToLCS
  set nA := p.1.length
  set nB := p.2.length
  by_cases hemp : nA = 0 ∨ nB = 0
  · simp [hemp]
  · simp only [hemp, ↓reduceIte]
    set d := OV.dim p
    set M := lockLen d
    have hfst := pairSelectLCS_fst_length_le (As := p.1.map (nvgA d)) (Bs := p.2.map (nvgB d))
      (dummyB := dummyB d) (Cbase := vecTarget d - 1) (M := M) (L := 13 * d + 7) fun A hA => by
        obtain ⟨u, _, rfl⟩ := List.mem_map.mp hA
        exact (nvgA_length d u).le
    simp only [List.length_map] at hfst
    have hM : M = 14 * d + 9 := by
      simp only [M, lockLen, vecTarget]
      omega
    have h1 : (nA + nB - 1) * M ≤ (nA + nB) * (14 * d + 9) := by
      rw [hM]
      exact Nat.mul_le_mul_right _ (by omega)
    have h2 : nA * (M + (13 * d + 7) + M) ≤ (nA + nB) * (41 * d + 25) := by
      rw [hM]
      have : 14 * d + 9 + (13 * d + 7) + (14 * d + 9) = 41 * d + 25 := by omega
      rw [this]
      exact Nat.mul_le_mul_right _ (by omega)
    nlinarith

/-- Linear length bound for the second output string of `ovToLCS`:
`|(ovToLCS p).snd| ≤ 82 * (|p.1| + |p.2|) * (OV.dim p + 1)`. -/
theorem ovToLCS_snd_length_le (p : List (List Bool) × List (List Bool)) :
    (ovToLCS p).snd.length ≤ 82 * (p.1.length + p.2.length) * (OV.dim p + 1) := by
  unfold ovToLCS
  set nA := p.1.length
  set nB := p.2.length
  by_cases hemp : nA = 0 ∨ nB = 0
  · simp [hemp]
  · simp only [hemp, ↓reduceIte]
    set d := OV.dim p
    set M := lockLen d
    have hsnd := pairSelectLCS_snd_length_le (As := p.1.map (nvgA d)) (Bs := p.2.map (nvgB d))
      (dummyB := dummyB d) (Cbase := vecTarget d - 1) (M := M) (L := 13 * d + 7)
      (by rw [dummyB_length]; omega)
      fun B hB => by
        obtain ⟨v, _, rfl⟩ := List.mem_map.mp hB
        exact (nvgB_length d v).le
    simp only [List.length_map] at hsnd
    have hM : M = 14 * d + 9 := by
      simp only [M, lockLen, vecTarget]
      omega
    set nB' := 2 * (nA - 1) + nB
    have hBs1 : nB' + 1 ≤ 2 * (nA + nB) := by omega
    have h1 : (nB' + 1) * M ≤ 2 * (nA + nB) * (14 * d + 9) := by
      rw [hM]
      exact Nat.mul_le_mul_right _ hBs1
    have h2 : nB' * (M + (13 * d + 7)) ≤ 2 * (nA + nB) * (27 * d + 16) := by
      rw [hM]
      have : 14 * d + 9 + (13 * d + 7) = 27 * d + 16 := by omega
      rw [this]
      exact Nat.mul_le_mul_right _ (by omega)
    nlinarith

end Cslib.Complexity
