/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.Measure.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv

/-!
# Supermartingales, Ville's Inequality, and Polynomial-Time Exactification

This module extends Lutz's resource-bounded measure framework
(`CslibFrontier.Computability.Complexity.Classes.Measure.Basic`, [Lutz1992][Lutz1997]) with
**supermartingales** (Lutz's density functions) `d : List Bool → ℝ` satisfying `0 ≤ d w` and
`(d (w ++ [false]) + d (w ++ [true])) / 2 ≤ d w`, and their polynomial-time approximable
counterparts (`IsPSupermartingale`).

## Main definitions

* `Cslib.Complexity.Measure.IsSupermartingale`: supermartingales on binary words.
* `Cslib.Complexity.Measure.exactify`: converts a supermartingale `d` into an exact martingale
  with initial capital `d []` by adding back the accumulated one-step capital shortfall along all
  proper prefixes of `w`.
* `Cslib.Complexity.Measure.IsPSupermartingale`: supermartingales admitting a polynomial-time
  dyadic rational approximation within `2 ^ (-r)`.
* `Cslib.Complexity.Measure.biasedMartingale`: concrete asymmetric p-martingale
  `w ↦ 3 ^ (w.count false) / 2 ^ w.length`.
* `Cslib.Complexity.Measure.twoThirdsSparse`: class of languages omitting `stdWord (3 * k)` and
  `stdWord (3 * k + 1)` for all `k` while leaving `stdWord (3 * k + 2)` unconstrained.

## Main results

* `Cslib.Complexity.Measure.IsSupermartingale.sum_extensions_le`,
  `Cslib.Complexity.Measure.IsMartingale.sum_extensions_eq`: level-sum inequality and exact
  conservation across all `2 ^ k` length-`k` extensions.
* `Cslib.Complexity.Measure.IsSupermartingale.sum_prefixFree_le`,
  `Cslib.Complexity.Measure.IsSupermartingale.cylinderMeasure_le_div`: prefix-free supermartingale
  inequality and Ville's maximal cylinder-measure inequality [Ville1939].
* `Cslib.Complexity.Measure.IsSupermartingale.exists_mem_cylinder_notMem_successSet`: every
  cylinder contains a language outside the success set of any supermartingale.
* `Cslib.Complexity.Measure.IsSupermartingale.isMartingale_exactify`,
  `Cslib.Complexity.Measure.IsPSupermartingale.isPMartingale_exactify`,
  `Cslib.Complexity.Measure.hasPMeasureZero_iff_exists_pSupermartingale`,
  `Cslib.Complexity.Measure.hasMeasureZeroInE_iff_exists_pSupermartingale`: polynomial-time
  exactification of p-supermartingales into p-martingales and equivalence of the resulting
  p-measure-zero and measure-zero-in-`E` predicates [Lutz1992][Lutz1997].
* `Cslib.Complexity.Measure.isPMartingale_biasedMartingale`,
  `Cslib.Complexity.Measure.hasPMeasureZero_twoThirdsSparse`,
  `Cslib.Complexity.Measure.not_countable_twoThirdsSparse`: `twoThirdsSparse` is an uncountable
  class of p-measure zero (showing that `HasPMeasureZero` is not restricted to countable classes).

## References

* [J. Ville, *Étude critique de la notion de collectif*][Ville1939]
* [J. H. Lutz, *Almost everywhere high nonuniform complexity*][Lutz1992]
* [J. H. Lutz, *The quantitative structure of exponential time*][Lutz1997]
-/

public section

namespace Cslib.Complexity.Measure

open Turing Turing.MultiTapeTM

/-! ### Supermartingales, level-sum bounds, and Ville's maximal inequality -/

/-- A **supermartingale** (density function) on binary words: a nonnegative function
`d : List Bool → ℝ` whose value at each word is at least the average of its values at the two
one-bit extensions [Ville1939][Lutz1992]. -/
structure IsSupermartingale (d : List Bool → ℝ) : Prop where
  /-- Capital is nonnegative on every binary word. -/
  nonneg : ∀ w, 0 ≤ d w
  /-- Average capital across one-bit extensions never exceeds current capital. -/
  super : ∀ w, (d (w ++ [false]) + d (w ++ [true])) / 2 ≤ d w

/-- Every exact martingale is a supermartingale. -/
theorem IsMartingale.isSupermartingale {d : List Bool → ℝ} (hd : IsMartingale d) :
    IsSupermartingale d :=
  ⟨hd.nonneg, fun w => (hd.average w).ge⟩

/-- Constant nonnegative functions are supermartingales. -/
theorem isSupermartingale_const {c : ℝ} (hc : 0 ≤ c) : IsSupermartingale fun _ => c :=
  (isMartingale_const hc).isSupermartingale

/-- Supermartingales are closed under pointwise addition. -/
theorem IsSupermartingale.add {d d' : List Bool → ℝ} (hd : IsSupermartingale d)
    (hd' : IsSupermartingale d') : IsSupermartingale (d + d') where
  nonneg w := add_nonneg (hd.nonneg w) (hd'.nonneg w)
  super w := by simp only [Pi.add_apply]; linarith [hd.super w, hd'.super w]

/-- Supermartingales are closed under nonnegative scalar multiplication. -/
theorem IsSupermartingale.smul {d : List Bool → ℝ} (hd : IsSupermartingale d) {c : ℝ}
    (hc : 0 ≤ c) : IsSupermartingale (fun w => c * d w) where
  nonneg w := mul_nonneg hc (hd.nonneg w)
  super w := by linarith [mul_le_mul_of_nonneg_left (hd.super w) hc]

private theorem sum_extensions_succ (d : List Bool → ℝ) (w : List Bool) (k : ℕ) :
    ∑ u : Fin (k + 1) → Bool, d (w ++ List.ofFn u) =
      (∑ v : Fin k → Bool, d ((w ++ [false]) ++ List.ofFn v)) +
      (∑ v : Fin k → Bool, d ((w ++ [true]) ++ List.ofFn v)) := by
  let e : Bool × (Fin k → Bool) ≃ (Fin (k + 1) → Bool) :=
    { toFun := fun p => Fin.cons p.1 p.2
      invFun := fun u => (u 0, Fin.tail u)
      left_inv := fun ⟨_, _⟩ => Prod.ext rfl (funext fun _ => rfl)
      right_inv := Fin.cons_self_tail }
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [e, Equiv.coe_fn_mk, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, List.append_assoc,
    List.singleton_append]
  exact add_comm _ _

/-- **Level-sum supermartingale inequality**: the sum of a supermartingale across all `2 ^ k`
length-`k` extensions of `w` is at most `2 ^ k * d w`. -/
theorem IsSupermartingale.sum_extensions_le {d : List Bool → ℝ} (hd : IsSupermartingale d)
    (w : List Bool) (k : ℕ) :
    ∑ u : Fin k → Bool, d (w ++ List.ofFn u) ≤ (2 : ℝ) ^ k * d w := by
  induction k generalizing w with
  | zero => simp
  | succ k ih =>
    rw [sum_extensions_succ, pow_succ]
    nlinarith [ih (w ++ [false]), ih (w ++ [true]), hd.super w,
      pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) k]

/-- **Level-sum martingale conservation**: the sum of an exact martingale across all `2 ^ k`
length-`k` extensions of `w` equals `2 ^ k * d w`. -/
theorem IsMartingale.sum_extensions_eq {d : List Bool → ℝ} (hd : IsMartingale d)
    (w : List Bool) (k : ℕ) :
    ∑ u : Fin k → Bool, d (w ++ List.ofFn u) = (2 : ℝ) ^ k * d w := by
  induction k generalizing w with
  | zero => simp
  | succ k ih =>
    rw [sum_extensions_succ, ih (w ++ [false]), ih (w ++ [true]), hd.average w, pow_succ]
    ring

private theorem split_proper_extensions (r : List Bool) (S : Finset (List Bool))
    (hr : r ∉ S) (hpref : ∀ w ∈ S, r <+: w) :
    Disjoint (S.filter fun w => (r ++ [false]) <+: w)
      (S.filter fun w => (r ++ [true]) <+: w) ∧
    S = (S.filter fun w => (r ++ [false]) <+: w) ∪
      (S.filter fun w => (r ++ [true]) <+: w) := by
  refine ⟨Finset.disjoint_left.mpr fun w hw₀ hw₁ => ?_, ?_⟩
  · obtain ⟨t₀, ht₀⟩ := (Finset.mem_filter.mp hw₀).2
    obtain ⟨t₁, ht₁⟩ := (Finset.mem_filter.mp hw₁).2
    have heq := ht₀.trans ht₁.symm
    simp only [List.append_assoc, List.append_cancel_left_eq, List.singleton_append,
      List.cons.injEq] at heq
    exact Bool.false_ne_true heq.1
  · ext w
    simp only [Finset.mem_union, Finset.mem_filter]
    refine ⟨fun hw => ?_, fun h => h.elim And.left And.left⟩
    obtain ⟨t, rfl⟩ := hpref w hw
    match t with
    | [] => exact absurd (by simpa using hw) hr
    | false :: rest => exact Or.inl ⟨hw, rest, by simp [List.append_assoc]⟩
    | true :: rest => exact Or.inr ⟨hw, rest, by simp [List.append_assoc]⟩

private theorem IsSupermartingale.sum_prefixFree_aux {d : List Bool → ℝ}
    (hd : IsSupermartingale d) :
    ∀ k (r : List Bool) (S : Finset (List Bool)),
      (∀ u ∈ S, ∀ v ∈ S, u <+: v → u = v) →
      (∀ w ∈ S, r <+: w ∧ w.length ≤ r.length + k) →
      ∑ w ∈ S, d w / (2 : ℝ) ^ w.length ≤ d r / (2 : ℝ) ^ r.length
  | 0, r, S, _, hbound => by
    have heq : ∀ w ∈ S, w = r := fun w hw => by
      obtain ⟨⟨t, rfl⟩, hlen⟩ := hbound w hw
      have ht : t = [] := List.eq_nil_of_length_eq_zero (by rw [List.length_append] at hlen; omega)
      simp [ht]
    by_cases hr : r ∈ S
    · have hS : S = {r} := by
        ext w; simp only [Finset.mem_singleton]; exact ⟨heq w, fun h => h ▸ hr⟩
      rw [hS, Finset.sum_singleton]
    · rw [Finset.eq_empty_of_forall_notMem fun w hw => hr (heq w hw ▸ hw), Finset.sum_empty]
      exact div_nonneg (hd.nonneg r) (by positivity)
  | k + 1, r, S, hpf, hbound => by
    by_cases hr : r ∈ S
    · have hS : S = {r} := by
        ext w; simp only [Finset.mem_singleton]
        exact ⟨fun hw => (hpf r hr w hw (hbound w hw).1).symm, fun h => h ▸ hr⟩
      rw [hS, Finset.sum_singleton]
    · obtain ⟨hdisj, hunion⟩ := split_proper_extensions r S hr fun w hw => (hbound w hw).1
      have hbranch (b : Bool) :
          ∑ w ∈ S.filter (fun w => (r ++ [b]) <+: w), d w / (2 : ℝ) ^ w.length ≤
            d (r ++ [b]) / (2 : ℝ) ^ (r.length + 1) := by
        simpa only [List.length_append, List.length_singleton] using
          hd.sum_prefixFree_aux k (r ++ [b]) _
            (fun u hu v hv => hpf u (Finset.mem_of_mem_filter u hu)
              v (Finset.mem_of_mem_filter v hv))
            (fun w hw => by
              obtain ⟨hwS, hpw⟩ := Finset.mem_filter.mp hw
              have := (hbound w hwS).2
              exact ⟨hpw, by simp only [List.length_append, List.length_singleton]; omega⟩)
      rw [hunion, Finset.sum_union hdisj]
      refine (add_le_add (hbranch false) (hbranch true)).trans ?_
      rw [pow_succ, show d (r ++ [false]) / ((2 : ℝ) ^ r.length * 2) +
        d (r ++ [true]) / ((2 : ℝ) ^ r.length * 2) =
        ((d (r ++ [false]) + d (r ++ [true])) / 2) / (2 : ℝ) ^ r.length by ring]
      exact div_le_div_of_nonneg_right (hd.super r) (by positivity)

/-- **Prefix-free supermartingale inequality**: for any prefix-free finite set `S` of binary words
and any supermartingale `d`, `∑ w ∈ S, d w / 2 ^ w.length ≤ d []` [Ville1939]. -/
theorem IsSupermartingale.sum_prefixFree_le {d : List Bool → ℝ} (hd : IsSupermartingale d)
    {S : Finset (List Bool)} (hpf : ∀ u ∈ S, ∀ v ∈ S, u <+: v → u = v) :
    ∑ w ∈ S, d w / (2 : ℝ) ^ w.length ≤ d [] := by
  simpa only [List.length_nil, pow_zero, div_one] using
    hd.sum_prefixFree_aux (S.sup List.length) [] S hpf fun w hw =>
      ⟨List.nil_prefix, by simpa using Finset.le_sup (f := List.length) hw⟩

/-- **Ville's maximal cylinder-measure inequality** [Ville1939]: if a supermartingale `d` attains
at least `C > 0` on every word of a prefix-free finite set `S`, then the total cylinder measure
`∑ w ∈ S, 1 / 2 ^ w.length` is at most `d [] / C`. -/
theorem IsSupermartingale.cylinderMeasure_le_div {d : List Bool → ℝ} (hd : IsSupermartingale d)
    {S : Finset (List Bool)} (hpf : ∀ u ∈ S, ∀ v ∈ S, u <+: v → u = v)
    {C : ℝ} (hC : 0 < C) (hS : ∀ w ∈ S, C ≤ d w) :
    ∑ w ∈ S, (1 : ℝ) / (2 : ℝ) ^ w.length ≤ d [] / C := by
  refine (le_div_iff₀' hC).mpr ((?_ : C * _ ≤ ∑ w ∈ S, d w / (2 : ℝ) ^ w.length).trans
    (hd.sum_prefixFree_le hpf))
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun w hw => by
    rw [mul_one_div]; exact div_le_div_of_nonneg_right (hS w hw) (by positivity)

/-! ### Non-computable cylinder survival for arbitrary supermartingales -/

private noncomputable def minStep (d : List Bool → ℝ) (w : List Bool) : List Bool :=
  open Classical in
  if d (w ++ [false]) ≤ d (w ++ [true]) then w ++ [false] else w ++ [true]

private theorem length_iterate_minStep (d : List Bool → ℝ) (z : List Bool) :
    ∀ n, ((minStep d)^[n] z).length = z.length + n
  | 0 => by simp
  | n + 1 => by
    rw [Function.iterate_succ_apply', minStep]
    split_ifs <;> simp [length_iterate_minStep d z n, Nat.add_assoc]

private theorem iterate_minStep_prefix (d : List Bool → ℝ) (z : List Bool) {m n : ℕ}
    (h : m ≤ n) : (minStep d)^[m] z <+: (minStep d)^[n] z := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  induction k with
  | zero => exact List.prefix_refl _
  | succ k ih =>
    refine (ih (Nat.le_add_right m k)).trans ?_
    rw [← Nat.add_assoc, Function.iterate_succ_apply', minStep]
    split_ifs <;> exact List.prefix_append _ _

private theorem le_of_iterate_minStep {d : List Bool → ℝ} (hd : IsSupermartingale d)
    (z : List Bool) : ∀ n, d ((minStep d)^[n] z) ≤ d z
  | 0 => le_rfl
  | n + 1 => by
    rw [Function.iterate_succ_apply', minStep]
    have havg := hd.super ((minStep d)^[n] z)
    have hprev := le_of_iterate_minStep hd z n
    split_ifs with h <;> linarith

/-- **Cylinder survival for supermartingales** [Ville1939]: for every supermartingale `d` and every
prefix `z`, the cylinder `cylinder z` contains a language outside `successSet d` (in fact one
whose capital never exceeds `d z` past prefix length `z.length`). -/
theorem IsSupermartingale.exists_mem_cylinder_notMem_successSet {d : List Bool → ℝ}
    (hd : IsSupermartingale d) (z : List Bool) :
    ∃ A ∈ cylinder z, A ∉ successSet d := by
  let bits (n : ℕ) : List Bool := (minStep d)^[n] z
  let A : Set (List Bool) := {x | (bits (stdIndex x + 1)).getD (stdIndex x) false = true}
  have hchar (m : ℕ) : charPrefix A (z.length + m) = bits m := by
    refine List.ext_getElem (by rw [length_charPrefix, length_iterate_minStep]) fun j hj1 hj2 => ?_
    have hlen : j < (bits (j + 1)).length := by rw [length_iterate_minStep]; omega
    have hget : (bits (j + 1)).getD j false = (bits m)[j] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen, Option.getD_some]
      rcases le_total m (j + 1) with hle | hle
      · exact ((iterate_minStep_prefix d z hle).getElem hj2).symm
      · exact (iterate_minStep_prefix d z hle).getElem hlen
    exact Bool.eq_iff_iff.mpr ((getElem_charPrefix_eq_true_iff hj1).trans
      (by simp only [A, Set.mem_ofPred_eq, stdIndex_stdWord, hget]))
  refine ⟨A, mem_cylinder_iff.mpr (by simpa [bits] using hchar 0), ?_⟩
  rw [notMem_successSet_iff]
  let B : ℝ := (Finset.range (z.length + 1)).sup' Finset.nonempty_range_add_one
    fun n => d (charPrefix A n)
  refine ⟨max B (d z), fun n => ?_⟩
  by_cases hn : n ≤ z.length
  · exact (Finset.le_sup' (fun k => d (charPrefix A k))
      (Finset.mem_range.mpr (by omega))).trans (le_max_left _ _)
  · rw [show n = z.length + (n - z.length) by omega, hchar]
    exact (le_of_iterate_minStep hd z _).trans (le_max_right _ _)

/-! ### Exactification of supermartingales and p-supermartingales -/

/-- **Exactification** of a supermartingale `d`: adds back the accumulated one-step capital
shortfall `d (w.take i) - (d (w.take i ++ [false]) + d (w.take i ++ [true])) / 2` across all
proper prefixes of `w`, yielding an exact martingale with the same initial capital `d []`. -/
@[expose] noncomputable def exactify (d : List Bool → ℝ) (w : List Bool) : ℝ :=
  d w + ∑ i ∈ Finset.range w.length,
    (d (w.take i) - (d (w.take i ++ [false]) + d (w.take i ++ [true])) / 2)

@[simp]
theorem exactify_nil (d : List Bool → ℝ) : exactify d [] = d [] := by
  simp [exactify]

/-- Every supermartingale is pointwise bounded above by its exactification. -/
theorem IsSupermartingale.le_exactify {d : List Bool → ℝ} (hd : IsSupermartingale d)
    (w : List Bool) : d w ≤ exactify d w :=
  le_add_of_nonneg_right <| Finset.sum_nonneg fun i _ => sub_nonneg.mpr (hd.super (w.take i))

/-- The exactification of any supermartingale is an exact martingale. -/
theorem IsSupermartingale.isMartingale_exactify {d : List Bool → ℝ} (hd : IsSupermartingale d) :
    IsMartingale (exactify d) where
  nonneg w := (hd.nonneg w).trans (hd.le_exactify w)
  average w := by
    have hexp (b : Bool) : exactify d (w ++ [b]) =
        d (w ++ [b]) + (exactify d w - d w) +
          (d w - (d (w ++ [false]) + d (w ++ [true])) / 2) := by
      unfold exactify
      rw [List.length_append, List.length_singleton, Finset.sum_range_succ, List.take_left]
      have hsum : ∑ i ∈ Finset.range w.length,
          (d ((w ++ [b]).take i) -
            (d ((w ++ [b]).take i ++ [false]) + d ((w ++ [b]).take i ++ [true])) / 2) =
          ∑ i ∈ Finset.range w.length,
            (d (w.take i) - (d (w.take i ++ [false]) + d (w.take i ++ [true])) / 2) :=
        Finset.sum_congr rfl fun i hi => by
          rw [List.take_append_of_le_length (Finset.mem_range.mp hi).le]
      rw [hsum]; ring
    rw [hexp false, hexp true]; ring

/-- Exactification only enlarges the success set of a supermartingale. -/
theorem IsSupermartingale.successSet_subset_exactify {d : List Bool → ℝ}
    (hd : IsSupermartingale d) : successSet d ⊆ successSet (exactify d) :=
  successSet_mono hd.le_exactify

/-- A **p-supermartingale** (polynomial-time density function [Lutz1992]): a supermartingale `d`
admitting a polynomial-time approximation `dhat : ℕ × List Bool → ℕ` (with precision in unary and
word in binary) within `2 ^ (-r)`. -/
structure IsPSupermartingale (d : List Bool → ℝ) : Prop where
  /-- The underlying supermartingale condition. -/
  isSupermartingale : IsSupermartingale d
  /-- Polynomial-time dyadic rational approximation `dhat (r, w) / 2 ^ r`. -/
  exists_approx : ∃ dhat : ℕ × List Bool → ℕ,
    ComputableInPolyTime dhat (encProd encUnary encBits) encNat ∧
      ∀ r w, |(dhat (r, w) : ℝ) / 2 ^ r - d w| ≤ 1 / 2 ^ r

/-- Every p-martingale is a p-supermartingale. -/
theorem IsPMartingale.isPSupermartingale {d : List Bool → ℝ} (hd : IsPMartingale d) :
    IsPSupermartingale d :=
  ⟨hd.isMartingale.isSupermartingale, hd.exists_approx⟩

private theorem two_mul_add_one_le_two_pow_add_two : ∀ n : ℕ, 2 * n + 1 ≤ 2 ^ (n + 2)
  | 0 => by decide
  | n + 1 => by
    have ih := two_mul_add_one_le_two_pow_add_two n
    have hpos : 2 ≤ 2 ^ (n + 2) :=
      (pow_one 2).symm.le.trans (Nat.pow_le_pow_right two_pos (by omega))
    rw [show n + 1 + 2 = (n + 2) + 1 by omega, Nat.pow_succ]; omega

private def exactifyApprox (dhat : ℕ × List Bool → ℕ) (p : ℕ × List Bool) : ℕ :=
  let s := p.1 + p.2.length + 3
  let posPart :=
    2 * (dhat (s, p.2) + ((List.range p.2.length).map fun i => dhat (s, p.2.take i)).sum)
  let negPart :=
    ((List.range p.2.length).map fun i =>
      dhat (s, p.2.take i ++ [false]) + dhat (s, p.2.take i ++ [true])).sum
  (posPart - negPart + 2 ^ (p.2.length + 3)) >>> (p.2.length + 4)

private theorem exactify_unclamped_error {d : List Bool → ℝ} {dhat : ℕ × List Bool → ℕ}
    (happ : ∀ s u, |(dhat (s, u) : ℝ) / 2 ^ s - d u| ≤ 1 / 2 ^ s)
    (r : ℕ) (w : List Bool) :
    let s := r + w.length + 3
    let posPart :=
      2 * (dhat (s, w) + ((List.range w.length).map fun i => dhat (s, w.take i)).sum)
    let negPart :=
      ((List.range w.length).map fun i =>
        dhat (s, w.take i ++ [false]) + dhat (s, w.take i ++ [true])).sum
    |((posPart : ℝ) / 2 ^ (s + 1) - (negPart : ℝ) / 2 ^ (s + 1)) - exactify d w| ≤
      1 / (2 * 2 ^ r) := by
  intro s posPart negPart
  have hcast (f : ℕ → ℕ) : (((List.range w.length).map f).sum : ℝ) =
      ∑ i ∈ Finset.range w.length, (f i : ℝ) := by
    rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range, Nat.cast_sum]
  have hpos : (posPart : ℝ) / 2 ^ (s + 1) = (dhat (s, w) : ℝ) / 2 ^ s +
      ∑ i ∈ Finset.range w.length, (dhat (s, w.take i) : ℝ) / 2 ^ s := by
    simp only [posPart, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, hcast, pow_succ,
      mul_comm ((2 : ℝ) ^ s) 2, mul_div_mul_left _ _ (two_ne_zero' ℝ), add_div, Finset.sum_div]
  have hneg : (negPart : ℝ) / 2 ^ (s + 1) = ∑ i ∈ Finset.range w.length,
      ((dhat (s, w.take i ++ [false]) : ℝ) / 2 ^ s +
        (dhat (s, w.take i ++ [true]) : ℝ) / 2 ^ s) / 2 := by
    simp only [negPart, hcast, Nat.cast_add, Finset.sum_div, pow_succ]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hdiff : ((posPart : ℝ) / 2 ^ (s + 1) - (negPart : ℝ) / 2 ^ (s + 1)) - exactify d w =
      ((dhat (s, w) : ℝ) / 2 ^ s - d w) + ∑ i ∈ Finset.range w.length,
        (((dhat (s, w.take i) : ℝ) / 2 ^ s - d (w.take i)) -
          (((dhat (s, w.take i ++ [false]) : ℝ) / 2 ^ s - d (w.take i ++ [false])) +
            ((dhat (s, w.take i ++ [true]) : ℝ) / 2 ^ s - d (w.take i ++ [true]))) / 2) := by
    rw [hpos, hneg, exactify]
    have hsub : (∑ i ∈ Finset.range w.length, (dhat (s, w.take i) : ℝ) / 2 ^ s) -
        (∑ i ∈ Finset.range w.length, ((dhat (s, w.take i ++ [false]) : ℝ) / 2 ^ s +
          (dhat (s, w.take i ++ [true]) : ℝ) / 2 ^ s) / 2) -
        (∑ i ∈ Finset.range w.length,
          (d (w.take i) - (d (w.take i ++ [false]) + d (w.take i ++ [true])) / 2)) =
        ∑ i ∈ Finset.range w.length,
          (((dhat (s, w.take i) : ℝ) / 2 ^ s - d (w.take i)) -
            (((dhat (s, w.take i ++ [false]) : ℝ) / 2 ^ s - d (w.take i ++ [false])) +
              ((dhat (s, w.take i ++ [true]) : ℝ) / 2 ^ s - d (w.take i ++ [true]))) / 2) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    linarith
  have hterm : ∀ i ∈ Finset.range w.length,
      |((dhat (s, w.take i) : ℝ) / 2 ^ s - d (w.take i)) -
        (((dhat (s, w.take i ++ [false]) : ℝ) / 2 ^ s - d (w.take i ++ [false])) +
          ((dhat (s, w.take i ++ [true]) : ℝ) / 2 ^ s - d (w.take i ++ [true]))) / 2| ≤
        2 / 2 ^ s := fun i _ => by
    have h1 := abs_le.mp (happ s (w.take i))
    have h2 := abs_le.mp (happ s (w.take i ++ [false]))
    have h3 := abs_le.mp (happ s (w.take i ++ [true]))
    have h2div : (2 : ℝ) / 2 ^ s = 1 / 2 ^ s + 1 / 2 ^ s := by ring
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hsum : |((posPart : ℝ) / 2 ^ (s + 1) - (negPart : ℝ) / 2 ^ (s + 1)) - exactify d w| ≤
      (2 * w.length + 1 : ℝ) / 2 ^ s := by
    rw [hdiff]
    refine ((abs_add_le _ _).trans (add_le_add (happ s w)
      ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm)))).trans_eq ?_
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  refine hsum.trans ?_
  have hnat : (2 * w.length + 1 : ℝ) ≤ (2 : ℝ) ^ (w.length + 2) := by
    exact_mod_cast two_mul_add_one_le_two_pow_add_two w.length
  have hs : (2 : ℝ) ^ s = (2 : ℝ) ^ (w.length + 2) * (2 * 2 ^ r) := by
    rw [show s = (w.length + 2) + (r + 1) by omega, pow_add, pow_succ]; ring
  rw [hs, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) r]

private theorem exactifyApprox_error {d : List Bool → ℝ} {dhat : ℕ × List Bool → ℕ}
    (hd : IsSupermartingale d)
    (happ : ∀ s u, |(dhat (s, u) : ℝ) / 2 ^ s - d u| ≤ 1 / 2 ^ s)
    (r : ℕ) (w : List Bool) :
    |(exactifyApprox dhat (r, w) : ℝ) / 2 ^ r - exactify d w| ≤ 1 / 2 ^ r := by
  have herr := exactify_unclamped_error happ r w
  set s := r + w.length + 3
  set posPart := 2 * (dhat (s, w) + ((List.range w.length).map fun i => dhat (s, w.take i)).sum)
  set negPart := ((List.range w.length).map fun i =>
    dhat (s, w.take i ++ [false]) + dhat (s, w.take i ++ [true])).sum
  set M : ℕ := posPart - negPart
  set q : ℕ := exactifyApprox dhat (r, w)
  have hclamp : |(M : ℝ) / 2 ^ (s + 1) - exactify d w| ≤ 1 / (2 * 2 ^ r) := by
    by_cases hpn : negPart ≤ posPart
    · rwa [Nat.cast_sub hpn, sub_div]
    · have hlt : (posPart : ℝ) < negPart := by exact_mod_cast Nat.lt_of_not_ge hpn
      have hneg : (posPart : ℝ) / 2 ^ (s + 1) - (negPart : ℝ) / 2 ^ (s + 1) ≤ 0 := by
        rw [← sub_div]; exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
      rw [show M = 0 from Nat.sub_eq_zero_of_le (Nat.le_of_not_ge hpn), Nat.cast_zero, zero_div,
        zero_sub, abs_neg, abs_of_nonneg ((hd.nonneg w).trans (hd.le_exactify w))]
      linarith [(abs_le.mp herr).1]
  have hq_div : q = (M + 2 ^ (w.length + 3)) / 2 ^ (w.length + 4) :=
    Nat.shiftRight_eq_div_pow _ _
  have hq1 : (2 : ℝ) ^ (w.length + 4) * q ≤ (M : ℝ) + 2 ^ (w.length + 3) := by
    exact_mod_cast hq_div ▸ Nat.mul_div_le (M + 2 ^ (w.length + 3)) (2 ^ (w.length + 4))
  have hq2 : (M : ℝ) + 2 ^ (w.length + 3) <
      (2 : ℝ) ^ (w.length + 4) * q + 2 ^ (w.length + 4) := by
    have h : M + 2 ^ (w.length + 3) < 2 ^ (w.length + 4) * q + 2 ^ (w.length + 4) := by
      rw [hq_div]
      have := Nat.div_add_mod (M + 2 ^ (w.length + 3)) (2 ^ (w.length + 4))
      have := Nat.mod_lt (M + 2 ^ (w.length + 3)) (Nat.pow_pos (n := w.length + 4) two_pos)
      omega
    exact_mod_cast h
  have hround : |(q : ℝ) / 2 ^ r - (M : ℝ) / 2 ^ (s + 1)| ≤ 1 / (2 * 2 ^ r) := by
    have hs1 : (2 : ℝ) ^ (s + 1) = (2 : ℝ) ^ (w.length + 4) * 2 ^ r := by
      rw [show s + 1 = (w.length + 4) + r by omega, pow_add]
    have hhalf : (2 : ℝ) ^ (w.length + 4) = 2 * (2 : ℝ) ^ (w.length + 3) := by
      rw [pow_succ]; ring
    have hden : (0 : ℝ) < 2 ^ (w.length + 4) * 2 ^ r := by positivity
    rw [hs1, show (q : ℝ) / 2 ^ r - (M : ℝ) / (2 ^ (w.length + 4) * 2 ^ r) =
      ((2 : ℝ) ^ (w.length + 4) * q - M) / (2 ^ (w.length + 4) * 2 ^ r) by field_simp,
      abs_div, abs_of_pos hden]
    have hnum : |(2 : ℝ) ^ (w.length + 4) * q - M| ≤ (2 : ℝ) ^ (w.length + 3) :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    refine (div_le_div_of_nonneg_right hnum hden.le).trans_eq ?_
    rw [hhalf]; field_simp
  have htri := abs_add_le ((q : ℝ) / 2 ^ r - (M : ℝ) / 2 ^ (s + 1))
    ((M : ℝ) / 2 ^ (s + 1) - exactify d w)
  rw [sub_add_sub_cancel] at htri
  linarith [show (1 : ℝ) / (2 * 2 ^ r) + 1 / (2 * 2 ^ r) = 1 / 2 ^ r by ring]

private theorem computableInPolyTime_exactifyApprox {dhat : ℕ × List Bool → ℕ}
    (hdhat : ComputableInPolyTime dhat (encProd encUnary encBits) encNat) :
    ComputableInPolyTime (exactifyApprox dhat) (encProd encUnary encBits) encNat := by
  open ComputableInPolyTime in
  have hfst := fst encUnary encBits
  have hsnd := snd encUnary encBits
  have hlen := length_bits.comp hsnd
  have hs := unary_add.comp ((unary_add.comp (hfst.prod hlen)).prod (const 3))
  have hrange := range.comp hlen
  have hpar_s := hs.comp (fst (encProd encUnary encBits) encUnary)
  have hpar_take := bitsTakeWithInput
    (hsnd.comp (fst (encProd encUnary encBits) encUnary))
    (snd (encProd encUnary encBits) encUnary)
  have hpos_list := mapWith (hdhat.comp (hpar_s.prod hpar_take)) id' hrange
  have hpos := binary_mul' (const 2)
    (binary_add' (hdhat.comp (hs.prod hsnd)) (binary_sum.comp hpos_list))
  have hneg_elem := binary_add'
    (hdhat.comp (hpar_s.prod (bitsAppend hpar_take (const [false]))))
    (hdhat.comp (hpar_s.prod (bitsAppend hpar_take (const [true]))))
  have hneg := binary_sum.comp (mapWith hneg_elem id' hrange)
  have hpow := binary_two_pow.comp (unary_add.comp (hlen.prod (const 3)))
  have hshift := unary_to_binary.comp (unary_add.comp (hlen.prod (const 4)))
  exact binary_shiftRight' (binary_add' (binary_sub' hpos hneg) hpow) hshift

/-- **Polynomial-time exactification of p-supermartingales** [Lutz1992][Lutz1997]: for every
p-supermartingale `d`, its exactification `exactify d` is an exact p-martingale dominating `d`
with `exactify d [] = d []`. -/
theorem IsPSupermartingale.isPMartingale_exactify {d : List Bool → ℝ}
    (hd : IsPSupermartingale d) : IsPMartingale (exactify d) where
  isMartingale := hd.isSupermartingale.isMartingale_exactify
  exists_approx := by
    obtain ⟨dhat, hdhat, happ⟩ := hd.exists_approx
    exact ⟨exactifyApprox dhat, computableInPolyTime_exactifyApprox hdhat,
      exactifyApprox_error hd.isSupermartingale happ⟩

/-- A class of languages has p-measure zero if and only if some p-supermartingale succeeds on
every member of the class [Lutz1992][Lutz1997]. -/
theorem hasPMeasureZero_iff_exists_pSupermartingale {X : Set (Set (List Bool))} :
    HasPMeasureZero X ↔ ∃ d, IsPSupermartingale d ∧ X ⊆ successSet d := by
  rw [hasPMeasureZero_iff]
  exact ⟨fun ⟨d, hd, hX⟩ => ⟨d, hd.isPSupermartingale, hX⟩,
    fun ⟨d, hd, hX⟩ => ⟨exactify d, hd.isPMartingale_exactify,
      hX.trans hd.isSupermartingale.successSet_subset_exactify⟩⟩

/-- A class of languages has measure zero in `E` if and only if some p-supermartingale succeeds on
every member of `X ∩ E encBits` [Lutz1992][Lutz1997]. -/
theorem hasMeasureZeroInE_iff_exists_pSupermartingale {X : Set (Set (List Bool))} :
    HasMeasureZeroInE X ↔ ∃ d, IsPSupermartingale d ∧ X ∩ E encBits ⊆ successSet d :=
  hasMeasureZeroInE_iff.trans hasPMeasureZero_iff_exists_pSupermartingale

/-- No cylinder `cylinder z` has p-measure zero. -/
theorem not_hasPMeasureZero_cylinder (z : List Bool) : ¬ HasPMeasureZero (cylinder z) := by
  rw [hasPMeasureZero_iff]
  rintro ⟨d, hd, hsub⟩
  obtain ⟨A, hA, hnot⟩ := hd.isMartingale.isSupermartingale.exists_mem_cylinder_notMem_successSet z
  exact hnot (hsub hA)

/-! ### Biased p-martingale and an uncountable class of p-measure zero -/

/-- Asymmetric exact martingale betting factor `3 / 2` on `false` (word absent) and `1 / 2` on
`true` (word present): `biasedMartingale w = 3 ^ (w.count false) / 2 ^ w.length`. -/
@[expose] noncomputable def biasedMartingale (w : List Bool) : ℝ :=
  (3 : ℝ) ^ w.count false / (2 : ℝ) ^ w.length

/-- `biasedMartingale` is an exact martingale with initial capital `1`. -/
theorem isMartingale_biasedMartingale : IsMartingale biasedMartingale where
  nonneg w := by unfold biasedMartingale; positivity
  average w := by
    simp [biasedMartingale, List.count_append, pow_succ]; ring

/-- `biasedMartingale` is a p-martingale. -/
theorem isPMartingale_biasedMartingale : IsPMartingale biasedMartingale where
  isMartingale := isMartingale_biasedMartingale
  exists_approx := by
    refine ⟨fun p => 3 ^ p.2.count false * 2 ^ p.1 / 2 ^ p.2.length, ?_, fun r w => ?_⟩
    · open ComputableInPolyTime in
      have hcnt := countWithInput (bitsToList.comp (snd encUnary encBits)) (const false)
      exact binary_div'
        (binary_mul' (binary_pow' (const 3) hcnt) (binary_two_pow.comp (fst encUnary encBits)))
        (binary_two_pow.comp (length_bits.comp (snd encUnary encBits)))
    · set q : ℕ := 3 ^ w.count false * 2 ^ r / 2 ^ w.length
      have hP : (0 : ℝ) < 2 ^ r := by positivity
      have hL : (0 : ℝ) < 2 ^ w.length := by positivity
      have hq1 : (q : ℝ) ≤ (3 ^ w.count false : ℝ) * 2 ^ r / 2 ^ w.length :=
        (le_div_iff₀ hL).mpr (by exact_mod_cast Nat.div_mul_le_self _ (2 ^ w.length))
      have hq2 : (3 ^ w.count false : ℝ) * 2 ^ r / 2 ^ w.length < q + 1 :=
        (div_lt_iff₀ hL).mpr <| by
          exact_mod_cast (Nat.add_one_mul q (2 ^ w.length)).symm ▸
            Nat.lt_div_mul_add (a := 3 ^ w.count false * 2 ^ r) (by positivity)
      rw [show biasedMartingale w = (3 ^ w.count false : ℝ) * 2 ^ r / 2 ^ w.length / 2 ^ r by
        unfold biasedMartingale; field_simp,
        ← sub_div, abs_div, abs_of_pos hP, div_le_div_iff_of_pos_right hP]
      exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- The class of languages excluding `stdWord (3 * k)` and `stdWord (3 * k + 1)` for every `k : ℕ`
while placing no restriction on `stdWord (3 * k + 2)`. -/
@[expose] def twoThirdsSparse : Set (Set (List Bool)) :=
  {A | ∀ k : ℕ, stdWord (3 * k) ∉ A ∧ stdWord (3 * k + 1) ∉ A}

/-- `twoThirdsSparse` has p-measure zero, witnessed by `biasedMartingale`. -/
theorem hasPMeasureZero_twoThirdsSparse : HasPMeasureZero twoThirdsSparse := by
  rw [hasPMeasureZero_iff]
  refine ⟨biasedMartingale, isPMartingale_biasedMartingale, fun A hA => ?_⟩
  classical
  rw [mem_successSet_iff]
  have hstep (n : ℕ) :
      charPrefix A (n + 1) = charPrefix A n ++ [if stdWord n ∈ A then true else false] := by
    refine List.ext_getElem (by simp [length_charPrefix]) fun j hj1 hj2 => ?_
    have hjlt : j < n + 1 := by simpa [length_charPrefix] using hj1
    rcases (Nat.lt_succ_iff_lt_or_eq.mp hjlt) with hlt | rfl
    · have hj1' : j < (charPrefix A n).length := by rwa [length_charPrefix]
      rw [List.getElem_append_left hj1']
      exact Bool.eq_iff_iff.mpr ((getElem_charPrefix_eq_true_iff hj1).trans
        (getElem_charPrefix_eq_true_iff hj1').symm)
    · have hle : (charPrefix A j).length ≤ j := by simp [length_charPrefix]
      simp only [List.getElem_append_right hle,
        length_charPrefix, Nat.sub_self, List.getElem_singleton]
      exact Bool.eq_iff_iff.mpr ((getElem_charPrefix_eq_true_iff hj1).trans (by simp))
  have hcnt : ∀ m : ℕ, 2 * m ≤ (charPrefix A (3 * m)).count false := by
    intro m
    induction m with
    | zero =>
      simp [show charPrefix A 0 = [] from List.eq_nil_of_length_eq_zero (length_charPrefix A 0)]
    | succ m ih =>
      rw [show 3 * (m + 1) = (3 * m + 1) + 1 + 1 by omega, hstep, hstep, hstep]
      simp only [List.count_append, List.count_singleton, (hA m).1, (hA m).2, ↓reduceIte,
        beq_self_eq_true]
      omega
  intro C
  obtain ⟨m, hm⟩ := exists_nat_gt (8 * C)
  refine ⟨3 * m, ?_⟩
  have hdiv : ((9 : ℝ) / 8) ^ m ≤ biasedMartingale (charPrefix A (3 * m)) := by
    rw [biasedMartingale, length_charPrefix,
      show ((9 : ℝ) / 8) ^ m = (3 : ℝ) ^ (2 * m) / (2 : ℝ) ^ (3 * m) by
        rw [pow_mul, pow_mul, ← div_pow]; norm_num]
    exact div_le_div_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (hcnt m)) (by positivity)
  have hbern : 1 + (m : ℝ) * (1 / 8) ≤ ((9 : ℝ) / 8) ^ m := by
    simpa only [show (1 : ℝ) + 1 / 8 = 9 / 8 by norm_num] using
      one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 1 / 8) m
  linarith

/-- `twoThirdsSparse` is uncountable: embedding `ω : ℕ → Bool` on the unconstrained indices
`3 * k + 2` injects Cantor space into `twoThirdsSparse`. -/
theorem not_countable_twoThirdsSparse : ¬ twoThirdsSparse.Countable := by
  let embed (ω : ℕ → Bool) : Set (List Bool) := {x | ∃ k, x = stdWord (3 * k + 2) ∧ ω k = true}
  have hmem (ω : ℕ → Bool) : embed ω ∈ twoThirdsSparse := fun k =>
    ⟨fun ⟨j, hj, _⟩ => by have := stdWord_injective hj; omega,
     fun ⟨j, hj, _⟩ => by have := stdWord_injective hj; omega⟩
  intro hcnt
  have hne : twoThirdsSparse.Nonempty := ⟨embed fun _ => false, hmem _⟩
  obtain ⟨f, hf⟩ := hcnt.exists_eq_range hne
  classical
  let diag : ℕ → Bool := fun k => !decide (stdWord (3 * k + 2) ∈ f k)
  have hin : embed diag ∈ Set.range f := hf ▸ hmem diag
  obtain ⟨k, hk⟩ := hin
  have hmem_k : stdWord (3 * k + 2) ∈ f k ↔ stdWord (3 * k + 2) ∈ embed diag := by rw [hk]
  have hd : stdWord (3 * k + 2) ∈ embed diag ↔ stdWord (3 * k + 2) ∉ f k :=
    ⟨fun ⟨j, hj, hω⟩ => by
      have : j = k := by have := stdWord_injective hj; omega
      subst this; simpa [diag] using hω,
     fun hn => ⟨k, rfl, by simpa [diag] using hn⟩⟩
  exact not_iff_self (hmem_k.trans hd).symm

end Cslib.Complexity.Measure
