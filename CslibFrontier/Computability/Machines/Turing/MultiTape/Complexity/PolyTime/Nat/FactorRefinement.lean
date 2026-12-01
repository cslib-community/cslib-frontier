/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.NthRoot
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Foundations.NumberTheory.AKS.Criterion
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Data.Nat.Multiplicity

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LinearSpaceArith
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Gcd
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Tactic.EncLen
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
import Mathlib.Data.Nat.NthRoot.Defs

/-!
# Polynomial-Time Coprime-Basis Refinement, Multiplicity, and Perfect-Power Extraction

This module implements and certifies three deterministic polynomial-time integer arithmetic
algorithms on binary-encoded natural numbers:

1. **Coprime-basis refinement** (`factorRefinement`): produces a pairwise coprime basis of
   integers `≥ 2` that multiplicatively generates all input integers `≥ 2` (the basis elements
   themselves may be composite). Following Bach, Driscoll, and Shallit [BachDriscollShallit1993],
   *Factor refinement* (Journal of Algorithms 15(2), 199–222, 1993), each non-coprime pair
   `(u, v)` is split via `g = gcd(u, v)` into `[u / g, g, v / g]`. In the published algorithm,
   refining an integer `m` takes $O((\log m)^2)$ bit operations in the naive arithmetic model.
   Separately, this Lean formalization certifies polynomial-time computability for a bounded loop
   that runs `refineStep` for at most `listBitSum xs = ∑ x, x.size` iterations, using the
   product-halving invariant.
2. **Repeated-division multiplicity** (`natValuation`, `multiplicity`): computes Mathlib's
   `multiplicity m a` via bounded repeated division (`natValuationStep`), proving unconditional
   agreement `natValuation_eq_multiplicity` (including `a = 0` and `m < 2`), certifying
   `computableInPolyTime_multiplicity`, and proving reconstruction of any element in the
   multiplicative span of a pairwise coprime basis (`eq_prod_pow_natValuation`).
3. **Maximal perfect-power extraction** (`extractPerfectPower`): finds `(n, g)` with `n ^ g = m`
   and `¬ Cslib.AKS.IsPerfectPower n`, using capped exponentiation (`cappedPow`) and integer
   `e`-th roots.

## Main definitions

* `Turing.MultiTapeTM.ComputableInPolyTime.factorRefinement`: pairwise coprime
  basis refinement.
* `Turing.MultiTapeTM.ComputableInPolyTime.InMulSpan`: multiplicative span of a
  basis list.
* `Turing.MultiTapeTM.ComputableInPolyTime.natValuationStep`, `natValuation`:
  shared division step and base-`m` valuation via iterated division.
* `Turing.MultiTapeTM.ComputableInPolyTime.cappedPow`, `extractPerfectPower`:
  bounded exponentiation and maximal perfect-power extraction.

## Main results

* `Turing.MultiTapeTM.ComputableInPolyTime.factorRefinement_spec`,
  `computableInPolyTime_factorRefinement`: correctness and polynomial-time computability of
  coprime-basis refinement.
* `Turing.MultiTapeTM.ComputableInPolyTime.natValuation_spec`,
  `natValuation_eq_multiplicity`, `eq_prod_pow_natValuation`,
  `computableInPolyTime_natValuation`, `computableInPolyTime_multiplicity`:
  correctness, agreement with `multiplicity`, and polynomial-time computability.
* `Turing.MultiTapeTM.ComputableInPolyTime.extractPerfectPower_spec`,
  `computableInPolyTime_extractPerfectPower`: correctness (using `Cslib.AKS.IsPerfectPower`)
  and polynomial-time computability of maximal perfect-power extraction.
-/

public section

open Cslib Turing.MultiTapeTM

namespace Turing.MultiTapeTM.ComputableInPolyTime

/-- Find the first pair of indices `(i, j)` with `i < j < L.length` such that
`1 < Nat.gcd L[i] L[j]`. -/
def findNonCoprimePair (L : List ℕ) : Option (ℕ × ℕ) :=
  ((List.range L.length).flatMap fun i =>
    ((List.range L.length).filter fun j =>
      decide (i < j) && decide (1 < Nat.gcd (L.getD i 1) (L.getD j 1))).map
      fun j => (i, j)).head?

/-- Remove the entries at indices `i` and `j` from `L`. -/
def eraseTwoIdx (L : List ℕ) (i j : ℕ) : List ℕ :=
  (L.zipIdx.filter fun p => decide (p.2 ≠ i ∧ p.2 ≠ j)).map Prod.fst

/-- One factor-refinement step: if two distinct positions `(i, j)` in `L` share a gcd `g > 1`,
replace `u = L[i]` and `v = L[j]` by the elements of `[u / g, g, v / g]` that are `≥ 2`. -/
def refineStep (L : List ℕ) : List ℕ :=
  (findNonCoprimePair L).elim L fun ij =>
    let u := L.getD ij.1 1
    let v := L.getD ij.2 1
    let g := Nat.gcd u v
    eraseTwoIdx L ij.1 ij.2 ++ ([u / g, g, v / g].filter fun x => decide (2 ≤ x))

/-- Upper bound `∑ x ∈ L, x.size` on `log₂ (L.prod)`. -/
def listBitSum (L : List ℕ) : ℕ :=
  L.foldl (fun acc x => acc + x.size) 0

/-- Given a list `xs : List ℕ`, produces a list of pairwise coprime integers `≥ 2` generating all
elements `a ∈ xs` with `a ≥ 2` multiplicatively. -/
def factorRefinement (xs : List ℕ) : List ℕ :=
  refineStep^[listBitSum xs] (xs.filter fun x => decide (2 ≤ x))

/-- Multiplicative span predicate: `a` is a product of powers of elements of `B`. -/
def InMulSpan (B : List ℕ) (a : ℕ) : Prop :=
  ∃ e : List ℕ, e.length = B.length ∧ a = (B.zipWith (· ^ ·) e).prod

private lemma inMulSpan_of_mem {B : List ℕ} {a : ℕ} (ha : a ∈ B) : InMulSpan B a := by
  induction B with
  | nil => exact absurd ha (by simp)
  | cons b tl ih =>
      rcases List.mem_cons.mp ha with rfl | htl
      · refine ⟨1 :: List.replicate tl.length 0, by simp, ?_⟩
        have hrep : (tl.zipWith (· ^ ·) (List.replicate tl.length 0)).prod = 1 := by
          clear ih
          induction tl with
          | nil => simp
          | cons c cs ihc => simp [List.replicate_succ, ihc]
        simp [hrep]
      · rcases ih htl with ⟨e, hlen, heq⟩
        exact ⟨0 :: e, by simp [hlen], by simp [heq]⟩

private lemma inMulSpan_one (B : List ℕ) : InMulSpan B 1 := by
  refine ⟨List.replicate B.length 0, by simp, ?_⟩
  induction B with
  | nil => simp
  | cons b tl ih => simp [List.replicate_succ, ← ih]

private lemma inMulSpan_mul {B : List ℕ} {a b : ℕ}
    (ha : InMulSpan B a) (hb : InMulSpan B b) : InMulSpan B (a * b) := by
  rcases ha with ⟨ea, hlena, haeq⟩
  rcases hb with ⟨eb, hlenb, hbeq⟩
  refine ⟨ea.zipWith (· + ·) eb, by simp [hlena, hlenb], ?_⟩
  rw [haeq, hbeq]
  clear haeq hbeq
  induction B generalizing ea eb with
  | nil =>
      cases ea <;> cases eb <;> simp at hlena hlenb ⊢
  | cons x tl ih =>
      cases ea with
      | nil => simp at hlena
      | cons a₁ ta =>
          cases eb with
          | nil => simp at hlenb
          | cons b₁ tb =>
              simp only [List.length_cons, Nat.add_right_cancel_iff] at hlena hlenb
              simp only [List.zipWith_cons_cons, List.prod_cons, pow_add]
              rw [← ih ta hlena tb hlenb]
              ring

private lemma inMulSpan_pow {B : List ℕ} {a : ℕ} (ha : InMulSpan B a) (n : ℕ) :
    InMulSpan B (a ^ n) := by
  induction n with
  | zero => simpa using inMulSpan_one B
  | succ n ih => rw [pow_succ]; exact inMulSpan_mul ih ha

private lemma inMulSpan_trans {B₁ B₂ : List ℕ}
    (hgen : ∀ x ∈ B₁, InMulSpan B₂ x) {a : ℕ} (ha : InMulSpan B₁ a) : InMulSpan B₂ a := by
  rcases ha with ⟨e, hlen, rfl⟩
  induction B₁ generalizing e with
  | nil =>
      cases e with
      | nil => simpa using inMulSpan_one B₂
      | cons _ _ => simp at hlen
  | cons x tl ih =>
      cases e with
      | nil => simp at hlen
      | cons e₀ etl =>
          simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
          simp only [List.zipWith_cons_cons, List.prod_cons]
          exact inMulSpan_mul (inMulSpan_pow (hgen x (List.mem_cons_self ..)) e₀)
            (ih (fun y hy => hgen y (List.mem_cons_of_mem _ hy)) etl hlen)

private lemma listBitSum_eq_sum (L : List ℕ) : listBitSum L = (L.map Nat.size).sum := by
  unfold listBitSum
  suffices h : ∀ acc, L.foldl (fun a x => a + x.size) acc = acc + (L.map Nat.size).sum by
    simpa using h 0
  induction L with
  | nil => intro acc; simp
  | cons a tl ih =>
      intro acc
      simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
      omega

private lemma prod_le_two_pow_listBitSum (L : List ℕ) : L.prod ≤ 2 ^ listBitSum L := by
  rw [listBitSum_eq_sum]
  induction L with
  | nil => simp
  | cons a tl ih =>
      simp only [List.prod_cons, List.map_cons, List.sum_cons, pow_add]
      exact Nat.mul_le_mul (Nat.lt_size_self a).le ih

private lemma prod_lt_two_pow_listBitSum {L : List ℕ} (hne : L ≠ []) :
    L.prod < 2 ^ listBitSum L := by
  cases L with
  | nil => exact absurd rfl hne
  | cons a tl =>
      rw [listBitSum_eq_sum]
      simp only [List.prod_cons, List.map_cons, List.sum_cons, pow_add]
      have htl : tl.prod ≤ 2 ^ (tl.map Nat.size).sum := by
        rw [← listBitSum_eq_sum]; exact prod_le_two_pow_listBitSum tl
      have ha : a < 2 ^ a.size := Nat.lt_size_self a
      have hpos : 0 < 2 ^ (tl.map Nat.size).sum := by positivity
      calc a * tl.prod ≤ a * 2 ^ (tl.map Nat.size).sum := Nat.mul_le_mul_left a htl
        _ < 2 ^ a.size * 2 ^ (tl.map Nat.size).sum := Nat.mul_lt_mul_of_pos_right ha hpos

private lemma mem_eraseTwoIdx_of_ne {L : List ℕ} {i j k : ℕ} (hk : k < L.length)
    (hki : k ≠ i) (hkj : k ≠ j) : L[k] ∈ eraseTwoIdx L i j := by
  unfold eraseTwoIdx
  rw [List.mem_map]
  refine ⟨(L[k], k), ?_, rfl⟩
  rw [List.mem_filter]
  refine ⟨?_, by simp [hki, hkj]⟩
  rw [List.mem_iff_getElem]
  exact ⟨k, by simp [hk], by simp⟩

private lemma map_fst_zipIdx_eq (l : List ℕ) (s : ℕ) : (l.zipIdx s).map Prod.fst = l := by
  induction l generalizing s with
  | nil => simp
  | cons a tl ih => simp [List.zipIdx_cons, ih]

private lemma prod_eraseTwoIdx_mul {L : List ℕ} {i j : ℕ} (hij : i < j) (hj : j < L.length) :
    (eraseTwoIdx L i j).prod * L[i] * L[j] = L.prod := by
  suffices h : ∀ (l : List ℕ) (start : ℕ),
      ∀ (a b : ℕ) (hab : a < b) (hb : b < l.length),
        ((((l.zipIdx start).filter fun p =>
          decide (p.2 ≠ start + a ∧ p.2 ≠ start + b)).map Prod.fst).prod *
          l[a]'(lt_trans hab hb) * l[b]'hb = l.prod) by
    simpa [eraseTwoIdx] using h L 0 i j hij hj
  intro l
  induction l with
  | nil => intro _ _ _ _ hb; simp at hb
  | cons x tl ih =>
      intro start a b hab hb
      simp only [List.zipIdx_cons, List.filter_cons]
      cases a with
      | zero =>
          cases b with
          | zero => omega
          | succ b' =>
              have hb' : b' < tl.length := by simpa using hb
              simp only [Nat.add_zero, ne_eq, not_true_eq_false, false_and, decide_false,
                Bool.false_eq_true, ↓reduceIte]
              have hfilter : ((tl.zipIdx (start + 1)).filter fun p =>
                  decide (p.2 ≠ start ∧ p.2 ≠ start + (b' + 1))) =
                  (tl.zipIdx (start + 1)).filter fun p =>
                    decide (p.2 ≠ (start + 1) + b') := by
                refine List.filter_congr fun p hp => ?_
                have hp_ge : start + 1 ≤ p.2 := by
                  rcases List.mem_iff_getElem.mp hp with ⟨idx, hidx, rfl⟩
                  simp
                have hne : p.2 ≠ start := by omega
                simp [hne, show start + (b' + 1) = (start + 1) + b' by omega]
              rw [hfilter]
              have hsingle : ∀ (m : List ℕ) (s k : ℕ) (hk : k < m.length),
                  (((m.zipIdx s).filter fun p => decide (p.2 ≠ s + k)).map Prod.fst).prod *
                    m[k] = m.prod := by
                intro m
                induction m with
                | nil => intro _ _ hk; simp at hk
                | cons y ys ihy =>
                    intro s k hk
                    simp only [List.zipIdx_cons, List.filter_cons]
                    cases k with
                    | zero =>
                        simp only [Nat.add_zero, ne_eq, not_true_eq_false, decide_false,
                          Bool.false_eq_true, ↓reduceIte, List.getElem_cons_zero, List.prod_cons]
                        have hf : (ys.zipIdx (s + 1)).filter (fun p => decide (p.2 ≠ s)) =
                            ys.zipIdx (s + 1) := by
                          rw [List.filter_eq_self]
                          intro p hp
                          rcases List.mem_iff_getElem.mp hp with ⟨idx, hidx, rfl⟩
                          simp; omega
                        rw [hf, map_fst_zipIdx_eq, mul_comm]
                    | succ k' =>
                        have hk' : k' < ys.length := by simpa using hk
                        have hd : decide (s ≠ s + (k' + 1)) = true :=
                          decide_eq_true (by omega)
                        simp only [hd, ↓reduceIte, List.map_cons, List.prod_cons,
                          List.getElem_cons_succ]
                        rw [mul_assoc, show s + (k' + 1) = (s + 1) + k' by omega,
                          ihy (s + 1) k' hk']
              have hs := hsingle tl (start + 1) b' hb'
              simp only [List.getElem_cons_zero, List.getElem_cons_succ, List.prod_cons]
              rw [mul_right_comm, hs, mul_comm]
      | succ a' =>
          cases b with
          | zero => omega
          | succ b' =>
              have hab' : a' < b' := by omega
              have hb' : b' < tl.length := by simpa using hb
              have hd : decide (start ≠ start + (a' + 1) ∧ start ≠ start + (b' + 1)) = true :=
                decide_eq_true ⟨by omega, by omega⟩
              simp only [hd, ↓reduceIte, List.map_cons, List.prod_cons, List.getElem_cons_succ]
              have h1 := ih (start + 1) a' b' hab' hb'
              simp only [show start + (a' + 1) = (start + 1) + a' by omega,
                show start + (b' + 1) = (start + 1) + b' by omega] at h1 ⊢
              rw [mul_assoc, mul_assoc, ← mul_assoc _ tl[a'], h1]

private lemma refineStep_spec (L : List ℕ) (hge2 : ∀ x ∈ L, 2 ≤ x) :
    (∀ x ∈ refineStep L, 2 ≤ x) ∧
    (∀ x ∈ L, InMulSpan (refineStep L) x) ∧
    (refineStep L).prod ≤ L.prod ∧
    ((findNonCoprimePair L).isSome → 2 * (refineStep L).prod ≤ L.prod) ∧
    (findNonCoprimePair L = none → L.Pairwise Nat.Coprime) := by
  cases hfind : findNonCoprimePair L with
  | none =>
      refine ⟨by simpa [refineStep, hfind] using hge2,
        fun x hx => by simpa [refineStep, hfind] using inMulSpan_of_mem hx,
        by simp [refineStep, hfind], by simp, fun _ => ?_⟩
      rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      by_contra hncop
      have hgt1 : 1 < Nat.gcd L[i] L[j] := by
        have hne1 : Nat.gcd L[i] L[j] ≠ 1 := hncop
        have hpos : 0 < Nat.gcd L[i] L[j] := Nat.gcd_pos_of_pos_left _
          (by have := hge2 L[i] (List.getElem_mem hi); omega)
        omega
      have hmem : (i, j) ∈ ((List.range L.length).flatMap fun a =>
          ((List.range L.length).filter fun b =>
            decide (a < b) && decide (1 < Nat.gcd (L.getD a 1) (L.getD b 1))).map
            fun b => (a, b)) := by
        rw [List.mem_flatMap]
        refine ⟨i, List.mem_range.mpr hi, ?_⟩
        rw [List.mem_map]
        refine ⟨j, List.mem_filter.mpr ⟨List.mem_range.mpr hj, ?_⟩, rfl⟩
        simp [hij, List.getD_eq_getElem?_getD, hi, hj, hgt1]
      have hne_nil := List.ne_nil_of_mem hmem
      unfold findNonCoprimePair at hfind
      exact hne_nil (List.head?_eq_none_iff.mp hfind)
  | some p =>
      rcases p with ⟨i, j⟩
      have hmem : (i, j) ∈ ((List.range L.length).flatMap fun a =>
          ((List.range L.length).filter fun b =>
            decide (a < b) && decide (1 < Nat.gcd (L.getD a 1) (L.getD b 1))).map
            fun b => (a, b)) :=
        List.mem_of_head? hfind
      rw [List.mem_flatMap] at hmem
      rcases hmem with ⟨i', hi', hmem'⟩
      rw [List.mem_map] at hmem'
      rcases hmem' with ⟨j', hj_filt, hpair_eq⟩
      rcases Prod.mk.inj hpair_eq.symm with ⟨rfl, rfl⟩
      rcases List.mem_filter.mp hj_filt with ⟨hj', hcond⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      have hi : i < L.length := List.mem_range.mp hi'
      have hj : j < L.length := List.mem_range.mp hj'
      have hij : i < j := hcond.1
      set u := L.getD i 1
      set v := L.getD j 1
      set g := Nat.gcd u v
      have hu_eq : u = L[i] := by simp [u, List.getD_eq_getElem?_getD, hi]
      have hv_eq : v = L[j] := by simp [v, List.getD_eq_getElem?_getD, hj]
      have hg2 : 2 ≤ g := hcond.2
      have hstep_eq : refineStep L =
          eraseTwoIdx L i j ++ ([u / g, g, v / g].filter fun x => decide (2 ≤ x)) := by
        simp [refineStep, hfind, u, v, g]
      have hprod_filt : ([u / g, g, v / g].filter fun x => decide (2 ≤ x)).prod =
          (u / g) * g * (v / g) := by
        have h1 : ∀ l : List ℕ, (∀ x ∈ l, 1 ≤ x) →
            (l.filter fun x => decide (2 ≤ x)).prod = l.prod := by
          intro l hl
          induction l with
          | nil => simp
          | cons y ys ihy =>
              have hy : 1 ≤ y := hl y (List.mem_cons_self ..)
              have hys := ihy fun z hz => hl z (List.mem_cons_of_mem _ hz)
              by_cases hy2 : 2 ≤ y
              · simp [hy2, hys]
              · have hy1 : y = 1 := by omega
                simp [hy1, hys]
        have hug : 1 ≤ u / g := Nat.div_pos (Nat.le_of_dvd (by
          have := hge2 L[i] (List.getElem_mem hi); omega) (Nat.gcd_dvd_left u v)) (by omega)
        have hvg : 1 ≤ v / g := Nat.div_pos (Nat.le_of_dvd (by
          have := hge2 L[j] (List.getElem_mem hj); omega) (Nat.gcd_dvd_right u v)) (by omega)
        have hres := h1 [u / g, g, v / g] (by
          intro x hx
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl <;> omega)
        simpa [mul_assoc] using hres
      have hprod_rel : g * (refineStep L).prod = L.prod := by
        rw [hstep_eq, List.prod_append, hprod_filt]
        have hbase := prod_eraseTwoIdx_mul hij hj
        rw [← hu_eq, ← hv_eq] at hbase
        have hdu : (u / g) * g = u := Nat.div_mul_cancel (Nat.gcd_dvd_left u v)
        have hdv : (v / g) * g = v := Nat.div_mul_cancel (Nat.gcd_dvd_right u v)
        calc g * ((eraseTwoIdx L i j).prod * ((u / g) * g * (v / g)))
            = (eraseTwoIdx L i j).prod * ((u / g) * g) * ((v / g) * g) := by ring
          _ = (eraseTwoIdx L i j).prod * u * v := by rw [hdu, hdv]
          _ = L.prod := hbase
      have h2prod : 2 * (refineStep L).prod ≤ L.prod := by
        rw [← hprod_rel]
        exact Nat.mul_le_mul_right _ hg2
      refine ⟨?_, ?_, by omega, fun _ => h2prod, by simp⟩
      · intro x hx
        rw [hstep_eq, List.mem_append] at hx
        rcases hx with h1 | h2
        · unfold eraseTwoIdx at h1
          rw [List.mem_map] at h1
          rcases h1 with ⟨⟨y, idx⟩, hy, rfl⟩
          have hy_mem : (y, idx) ∈ L.zipIdx := (List.mem_filter.mp hy).1
          rcases List.mem_iff_getElem.mp hy_mem with ⟨k, hk, hkeq⟩
          have hyL : y = L[k]'(by simpa using hk) := by
            have := congrArg Prod.fst hkeq; simpa using this.symm
          exact hge2 y (hyL ▸ List.getElem_mem _)
        · exact decide_eq_true_eq.mp (List.mem_filter.mp h2).2
      · intro x hx
        rcases List.mem_iff_getElem.mp hx with ⟨k, hk, rfl⟩
        by_cases hki : k = i
        · subst hki
          rw [← hu_eq, ← Nat.div_mul_cancel (Nat.gcd_dvd_left u v)]
          have hg_mem : g ∈ refineStep L := by
            rw [hstep_eq]
            exact List.mem_append_right _ (List.mem_filter.mpr ⟨by simp, by simp [hg2]⟩)
          have hug_span : InMulSpan (refineStep L) (u / g) := by
            by_cases h2 : 2 ≤ u / g
            · exact inMulSpan_of_mem (by
                rw [hstep_eq]
                exact List.mem_append_right _ (List.mem_filter.mpr ⟨by simp, by simp [h2]⟩))
            · have hug1 : u / g = 1 := by
                have hpos : 1 ≤ u / g := Nat.div_pos (Nat.le_of_dvd (by
                  have := hge2 L[k] (List.getElem_mem hk); rw [← hu_eq] at this; omega)
                  (Nat.gcd_dvd_left u v)) (by omega)
                omega
              rw [hug1]; exact inMulSpan_one _
          exact inMulSpan_mul hug_span (inMulSpan_of_mem hg_mem)
        · by_cases hkj : k = j
          · subst hkj
            rw [← hv_eq, ← Nat.div_mul_cancel (Nat.gcd_dvd_right u v)]
            have hg_mem : g ∈ refineStep L := by
              rw [hstep_eq]
              exact List.mem_append_right _ (List.mem_filter.mpr ⟨by simp, by simp [hg2]⟩)
            have hvg_span : InMulSpan (refineStep L) (v / g) := by
              by_cases h2 : 2 ≤ v / g
              · exact inMulSpan_of_mem (by
                  rw [hstep_eq]
                  exact List.mem_append_right _ (List.mem_filter.mpr ⟨by simp, by simp [h2]⟩))
              · have hvg1 : v / g = 1 := by
                  have hpos : 1 ≤ v / g := Nat.div_pos (Nat.le_of_dvd (by
                    have := hge2 L[k] (List.getElem_mem hk); rw [← hv_eq] at this; omega)
                    (Nat.gcd_dvd_right u v)) (by omega)
                  omega
                rw [hvg1]; exact inMulSpan_one _
            exact inMulSpan_mul hvg_span (inMulSpan_of_mem hg_mem)
          · exact inMulSpan_of_mem (by
              rw [hstep_eq]
              exact List.mem_append_left _ (mem_eraseTwoIdx_of_ne hk hki hkj))

/-- Correctness of `factorRefinement`: every element of `B := factorRefinement xs` is `≥ 2`, `B`
is pairwise coprime, `B.prod ≤ (xs.filter (2 ≤ ·)).prod`, and every `a ∈ xs` with `2 ≤ a` lies in
`InMulSpan B a`. -/
theorem factorRefinement_spec (xs : List ℕ) :
    let B := factorRefinement xs
    (∀ m ∈ B, 2 ≤ m) ∧ B.Pairwise Nat.Coprime ∧
    B.prod ≤ (xs.filter fun x => decide (2 ≤ x)).prod ∧
    (∀ a ∈ xs, 2 ≤ a → InMulSpan B a) := by
  let L₀ := xs.filter fun x => decide (2 ≤ x)
  have hL₀_ge2 : ∀ x ∈ L₀, 2 ≤ x := fun x hx => decide_eq_true_eq.mp (List.mem_filter.mp hx).2
  have hinv : ∀ t : ℕ,
      (∀ m ∈ refineStep^[t] L₀, 2 ≤ m) ∧
      (∀ x ∈ L₀, InMulSpan (refineStep^[t] L₀) x) ∧
      (refineStep^[t] L₀).prod ≤ L₀.prod ∧
      ((findNonCoprimePair (refineStep^[t] L₀)).isSome →
        2 ^ t * (refineStep^[t] L₀).prod ≤ L₀.prod) := by
    intro t
    induction t with
    | zero =>
        exact ⟨hL₀_ge2, fun x hx => inMulSpan_of_mem hx, le_rfl, fun _ => by simp⟩
    | succ t ih =>
        obtain ⟨hge2, hspan, hple, hpow⟩ := ih
        rw [Function.iterate_succ_apply']
        obtain ⟨hge2', hspan', hple', h2p, _⟩ := refineStep_spec _ hge2
        refine ⟨hge2', fun x hx => inMulSpan_trans hspan' (hspan x hx), hple'.trans hple, ?_⟩
        intro hsome'
        have hsome : (findNonCoprimePair (refineStep^[t] L₀)).isSome := by
          cases hf : findNonCoprimePair (refineStep^[t] L₀) with
          | none =>
              have hfix : refineStep (refineStep^[t] L₀) = refineStep^[t] L₀ := by
                simp [refineStep, hf]
              rw [hfix, hf] at hsome'
              simp at hsome'
          | some _ => simp
        calc 2 ^ (t + 1) * (refineStep (refineStep^[t] L₀)).prod
            = 2 ^ t * (2 * (refineStep (refineStep^[t] L₀)).prod) := by rw [pow_succ]; ring
          _ ≤ 2 ^ t * (refineStep^[t] L₀).prod := Nat.mul_le_mul_left _ (h2p hsome)
          _ ≤ L₀.prod := hpow hsome
  obtain ⟨hge2, hspan, hple, hpow⟩ := hinv (listBitSum xs)
  have hnone : findNonCoprimePair (factorRefinement xs) = none := by
    cases hf : findNonCoprimePair (factorRefinement xs) with
    | none => rfl
    | some p =>
        exfalso
        have hsome : (findNonCoprimePair (refineStep^[listBitSum xs] L₀)).isSome := by
          change (findNonCoprimePair (factorRefinement xs)).isSome
          simp [hf]
        have hL₀_ne : L₀ ≠ [] := by
          intro hnil
          have hiter_nil : ∀ t, refineStep^[t] ([] : List ℕ) = [] := by
            intro t
            induction t with
            | zero => rfl
            | succ t iht =>
                rw [Function.iterate_succ_apply', iht]
                simp [refineStep, findNonCoprimePair]
          have hfac_nil : factorRefinement xs = [] := by
            change refineStep^[listBitSum xs] L₀ = []
            rw [hnil, hiter_nil]
          rw [hfac_nil] at hf
          simp [findNonCoprimePair] at hf
        have h1 := hpow hsome
        have hpos : 1 ≤ (refineStep^[listBitSum xs] L₀).prod := by
          suffices ∀ l : List ℕ, (∀ m ∈ l, 2 ≤ m) → 1 ≤ l.prod from this _ hge2
          intro l hl
          induction l with
          | nil => simp
          | cons y ys ihy =>
              simp only [List.prod_cons]
              have hy : 2 ≤ y := hl y (List.mem_cons_self ..)
              have hys : 1 ≤ ys.prod := ihy fun m hm => hl m (List.mem_cons_of_mem _ hm)
              nlinarith
        have hL₀_prod_le : L₀.prod < 2 ^ listBitSum xs := by
          have hsub : listBitSum L₀ ≤ listBitSum xs := by
            rw [listBitSum_eq_sum, listBitSum_eq_sum]
            suffices ∀ l : List ℕ,
                ((l.filter fun x => decide (2 ≤ x)).map Nat.size).sum ≤ (l.map Nat.size).sum from
              this xs
            intro l
            induction l with
            | nil => simp
            | cons a tl ih =>
                by_cases ha : 2 ≤ a <;> simp [ha] <;> omega
          exact (prod_lt_two_pow_listBitSum hL₀_ne).trans_le
            (Nat.pow_le_pow_right (by omega) hsub)
        have h2 : 2 ^ listBitSum xs ≤ L₀.prod :=
          le_trans (by simpa using Nat.mul_le_mul_left (2 ^ listBitSum xs) hpos) h1
        omega
  have hpair := (refineStep_spec _ hge2).2.2.2.2 hnone
  refine ⟨hge2, hpair, hple, fun a ha ha2 => ?_⟩
  exact hspan a (List.mem_filter.mpr ⟨ha, decide_eq_true ha2⟩)

private lemma encList_length_le_of_prod_le {L : List ℕ} {S : ℕ}
    (hge2 : ∀ m ∈ L, 2 ≤ m) (hprod : L.prod ≤ 2 ^ S) :
    (encList encNat L).length ≤ 6 * S + 4 := by
  have hsum : (L.map fun m => m.size + 1).sum ≤ 3 * S := by
    have hpow : 2 ^ ((L.map fun m => m.size - 1).sum) ≤ L.prod := by
      clear hprod
      induction L with
      | nil => simp
      | cons a tl ih =>
          simp only [List.map_cons, List.sum_cons, pow_add, List.prod_cons]
          have ha2 : 2 ≤ a := hge2 a (List.mem_cons_self ..)
          have ha_pow : 2 ^ (a.size - 1) ≤ a := by
            have h1 : 1 ≤ a.size := Nat.size_pos.mpr (by omega)
            by_contra hlt
            push Not at hlt
            have hsz := Nat.size_le.mpr hlt
            omega
          exact Nat.mul_le_mul ha_pow (ih fun m hm => hge2 m (List.mem_cons_of_mem _ hm))
    have hle_exp : (L.map fun m => m.size - 1).sum ≤ S :=
      (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp (le_trans hpow hprod)
    have h3 : (L.map fun m => m.size + 1).sum ≤ 3 * (L.map fun m => m.size - 1).sum := by
      clear hpow hle_exp hprod
      induction L with
      | nil => simp
      | cons a tl ih =>
          have ha2 : 2 ≤ a := hge2 a (List.mem_cons_self ..)
          have hsz2 : 2 ≤ a.size := by
            by_contra h
            have h1 : a.size ≤ 1 := by omega
            have hlt : a < 2 ^ 1 :=
              (Nat.lt_size_self a).trans_le (Nat.pow_le_pow_right (by omega) h1)
            omega
          have htl := ih fun m hm => hge2 m (List.mem_cons_of_mem _ hm)
          simp only [List.map_cons, List.sum_cons]
          omega
    omega
  have hlen : (encList encNat L).length ≤ 2 * (L.map fun m => m.size + 1).sum := by
    clear hsum hge2 hprod
    induction L with
    | nil => simp [encList_nil]
    | cons a tl ih =>
        simp only [encList_cons, List.length_append, List.map_cons, List.sum_cons]
        have h1 : (encNat a).length = a.size := length_encNat_eq_size a
        have h2 : (Turing.MultiTapeTM.frame (encNat a)).length = 2 * (encNat a).length + 1 :=
          Turing.MultiTapeTM.length_frame _
        omega
  omega

/-- `factorRefinement` is computable in polynomial time on `encList encNat`. -/
theorem computableInPolyTime_factorRefinement :
    ComputableInPolyTime factorRefinement (encList encNat) (encList encNat) := by
  have hfind : ComputableInPolyTime findNonCoprimePair (encList encNat)
      (encOption (encPair encUnary encUnary)) := by
    have hlen : ComputableInPolyTime (fun L : List ℕ => L.length) (encList encNat) encUnary := by
      fun_prop
    have hrange := ComputableInPolyTime.unary_range' hlen
    have htest : ComputableInPolyTime
        (fun p : (List ℕ × ℕ) × ℕ =>
          decide (p.1.2 < p.2) && decide (1 < Nat.gcd (p.1.1.getD p.1.2 1) (p.1.1.getD p.2 1)))
        (encPair (encPair (encList encNat) encUnary) encUnary) encBool := by
      let enc := encPair (encPair (encList encNat) encUnary) encUnary
      have hL : ComputableInPolyTime (fun p : (List ℕ × ℕ) × ℕ => p.1.1) enc
          (encList encNat) := by fun_prop
      have hi : ComputableInPolyTime (fun p : (List ℕ × ℕ) × ℕ => p.1.2) enc encUnary := by
        fun_prop
      have hj : ComputableInPolyTime (fun p : (List ℕ × ℕ) × ℕ => p.2) enc encUnary := by
        fun_prop
      have hli := ComputableInPolyTime.listGetDWithInput hL hi 1
      have hlj := ComputableInPolyTime.listGetDWithInput hL hj 1
      have hgcd := ComputableInPolyTime.binary_gcd' hli hlj
      have hlt1 : ComputableInPolyTime (fun p : (List ℕ × ℕ) × ℕ => decide (p.1.2 < p.2))
          enc encBool := by fun_prop
      have hlt2 := ComputableInPolyTime.binary_lt.comp ((ComputableInPolyTime.const 1).prod hgcd)
      exact ComputableInPolyTime.bool_and' hlt1 hlt2
    have hinner : ComputableInPolyTime
        (fun q : List ℕ × ℕ =>
          ((List.range q.1.length).filter fun j =>
            decide (q.2 < j) && decide (1 < Nat.gcd (q.1.getD q.2 1) (q.1.getD j 1))).map
            fun j => (q.2, j))
        (encPair (encList encNat) encUnary) (encList (encPair encUnary encUnary)) := by
      have hfilt := ComputableInPolyTime.filterWith htest ComputableInPolyTime.id'
        (hrange.comp (ComputableInPolyTime.fst _ _))
      exact ComputableInPolyTime.mapWith
        ((ComputableInPolyTime.fst encUnary encUnary).prod
          (ComputableInPolyTime.snd encUnary encUnary))
        (ComputableInPolyTime.snd _ _) hfilt
    have hflat := ComputableInPolyTime.flatMapWith hinner ComputableInPolyTime.id' hrange
    unfold findNonCoprimePair
    exact ComputableInPolyTime.listHead?WithInput hflat
  have herase : ComputableInPolyTime (fun p : List ℕ × (ℕ × ℕ) => eraseTwoIdx p.1 p.2.1 p.2.2)
      (encPair (encList encNat) (encPair encUnary encUnary)) (encList encNat) := by
    let enc := encPair (encList encNat) (encPair encUnary encUnary)
    have hL : ComputableInPolyTime (fun p : List ℕ × (ℕ × ℕ) => p.1) enc
        (encList encNat) := by fun_prop
    have hzip := (ComputableInPolyTime.zipIdx encNat).comp hL
    have htest : ComputableInPolyTime
        (fun q : (ℕ × ℕ) × (ℕ × ℕ) => decide (q.2.2 ≠ q.1.1 ∧ q.2.2 ≠ q.1.2))
        (encPair (encPair encUnary encUnary) (encPair encNat encUnary)) encBool := by
      let e2 := encPair (encPair encUnary encUnary) (encPair encNat encUnary)
      have hi : ComputableInPolyTime (fun q : (ℕ × ℕ) × (ℕ × ℕ) => q.1.1) e2 encUnary := by
        fun_prop
      have hj : ComputableInPolyTime (fun q : (ℕ × ℕ) × (ℕ × ℕ) => q.1.2) e2 encUnary := by
        fun_prop
      have hk : ComputableInPolyTime (fun q : (ℕ × ℕ) × (ℕ × ℕ) => q.2.2) e2 encUnary := by
        fun_prop
      have h1 := ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.decide_eq' hk hi)
      have h2 := ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.decide_eq' hk hj)
      have hcomb := ComputableInPolyTime.bool_and' h1 h2
      convert hcomb using 1
      funext ⟨⟨i, j⟩, ⟨x, k⟩⟩
      by_cases h1 : k = i <;> by_cases h2 : k = j <;> simp [h1, h2]
    have hfilt := ComputableInPolyTime.filterWith htest (ComputableInPolyTime.snd _ _) hzip
    exact ComputableInPolyTime.mapWith
      ((ComputableInPolyTime.fst encNat encUnary).comp (ComputableInPolyTime.snd encNat _))
      (.const (0 : ℕ)) hfilt
  have hstep : ComputableInPolyTime refineStep (encList encNat) (encList encNat) := by
    have hsome_branch : ComputableInPolyTime
        (fun q : List ℕ × (ℕ × ℕ) =>
          let u := q.1.getD q.2.1 1
          let v := q.1.getD q.2.2 1
          let g := Nat.gcd u v
          eraseTwoIdx q.1 q.2.1 q.2.2 ++ ([u / g, g, v / g].filter fun x => decide (2 ≤ x)))
        (encPair (encList encNat) (encPair encUnary encUnary)) (encList encNat) := by
      let enc := encPair (encList encNat) (encPair encUnary encUnary)
      have hL : ComputableInPolyTime (fun q : List ℕ × (ℕ × ℕ) => q.1) enc
          (encList encNat) := by fun_prop
      have hi : ComputableInPolyTime (fun q : List ℕ × (ℕ × ℕ) => q.2.1) enc encUnary := by
        fun_prop
      have hj : ComputableInPolyTime (fun q : List ℕ × (ℕ × ℕ) => q.2.2) enc encUnary := by
        fun_prop
      have hu := ComputableInPolyTime.listGetDWithInput hL hi 1
      have hv := ComputableInPolyTime.listGetDWithInput hL hj 1
      have hg := ComputableInPolyTime.binary_gcd' hu hv
      have hug := ComputableInPolyTime.binary_div' hu hg
      have hvg := ComputableInPolyTime.binary_div' hv hg
      have htriple : ComputableInPolyTime
          (fun q : List ℕ × (ℕ × ℕ) =>
            [q.1.getD q.2.1 1 / Nat.gcd (q.1.getD q.2.1 1) (q.1.getD q.2.2 1),
             Nat.gcd (q.1.getD q.2.1 1) (q.1.getD q.2.2 1),
             q.1.getD q.2.2 1 / Nat.gcd (q.1.getD q.2.1 1) (q.1.getD q.2.2 1)])
          enc (encList encNat) :=
        (ComputableInPolyTime.cons encNat).comp (hug.prod
          ((ComputableInPolyTime.cons encNat).comp (hg.prod
            ((ComputableInPolyTime.cons encNat).comp (hvg.prod (.const []))))))
      have hge2 : ComputableInPolyTime (fun x : ℕ => decide (2 ≤ x)) encNat encBool :=
        ComputableInPolyTime.binary_le' (.const 2) ComputableInPolyTime.id'
      have hfilt := (ComputableInPolyTime.filter hge2).comp htriple
      exact ComputableInPolyTime.listAppend' herase hfilt
    unfold refineStep
    exact ComputableInPolyTime.optionElimWithInput hfind ComputableInPolyTime.id' hsome_branch
  have hcount : ComputableInPolyTime listBitSum (encList encNat) encUnary := by
    have hstep_sum : ComputableInPolyTime (fun p : ℕ × ℕ => p.1 + p.2.size)
        (encPair encUnary encNat) encUnary := by fun_prop
    unfold listBitSum
    refine (ComputableInPolyTime.foldl_spec
      (list := id) (init := fun _ => 0) (step := fun acc x => acc + x.size)
      ComputableInPolyTime.id' (.const 0) hstep_sum
      (invariant := fun _ consumed acc => acc = (consumed.map Nat.size).sum)
      (fun _ => by simp)
      (fun _ consumed acc x _ h => by simp [h])
      (size := fun xs => (encList encNat xs).length)
      PolyBounded.self
      (fun xs consumed acc hpref h => by
        rw [encUnary_apply, List.length_replicate, h]
        rcases hpref with ⟨rest, rfl⟩
        have hsub : (consumed.map Nat.size).sum ≤ (encList encNat consumed).length := by
          clear h
          induction consumed with
          | nil => simp
          | cons a tl ih =>
              simp only [List.map_cons, List.sum_cons, encList_cons, List.length_append]
              have h1 : (encNat a).length = a.size := length_encNat_eq_size a
              have h2 : (Turing.MultiTapeTM.frame (encNat a)).length = 2 * (encNat a).length + 1 :=
                Turing.MultiTapeTM.length_frame _
              omega
        rw [encList_append, List.length_append]
        omega)).1
  have hinit : ComputableInPolyTime (fun xs : List ℕ => xs.filter fun x => decide (2 ≤ x))
      (encList encNat) (encList encNat) :=
    ComputableInPolyTime.filter
      (ComputableInPolyTime.binary_le' (.const 2) ComputableInPolyTime.id')
  unfold factorRefinement
  refine (ComputableInPolyTime.iterate_spec
    (count := listBitSum) (init := fun xs => xs.filter fun x => decide (2 ≤ x)) (step := refineStep)
    hcount hinit hstep
    (invariant := fun xs _ L =>
      (∀ m ∈ L, 2 ≤ m) ∧ L.prod ≤ (xs.filter fun x => decide (2 ≤ x)).prod)
    (fun xs => ⟨fun m hm => decide_eq_true_eq.mp (List.mem_filter.mp hm).2, le_rfl⟩)
    (fun _ _ L _ ⟨hge2, hple⟩ => by
      have hs := refineStep_spec L hge2
      exact ⟨hs.1, hs.2.2.1.trans hple⟩)
    (size := fun xs => 6 * (encList encNat xs).length + 4)
    (PolyBounded.of_forall_le 10 1 fun xs => by simp only [pow_one]; omega)
    (fun xs _ L _ ⟨hge2, hple⟩ => by
      have hbits_le : listBitSum (xs.filter fun x => decide (2 ≤ x)) ≤
          (encList encNat xs).length := by
        rw [listBitSum_eq_sum]
        suffices ∀ l : List ℕ,
            ((l.filter fun x => decide (2 ≤ x)).map Nat.size).sum ≤ (encList encNat l).length from
          this xs
        intro l
        induction l with
        | nil => simp
        | cons a tl ih =>
            simp only [encList_cons, List.length_append]
            have h1 : (encNat a).length = a.size := length_encNat_eq_size a
            have h2 : (Turing.MultiTapeTM.frame (encNat a)).length = 2 * (encNat a).length + 1 :=
              Turing.MultiTapeTM.length_frame _
            by_cases ha : 2 ≤ a
            · simp only [List.filter_cons, decide_eq_true ha, ↓reduceIte, List.map_cons,
                List.sum_cons]
              omega
            · simp only [List.filter_cons, decide_eq_false ha, Bool.false_eq_true, ↓reduceIte]
              omega
      have hprod_le : L.prod ≤ 2 ^ (encList encNat xs).length :=
        le_trans hple
          ((prod_le_two_pow_listBitSum _).trans (Nat.pow_le_pow_right (by omega) hbits_le))
      exact encList_length_le_of_prod_le hge2 hprod_le)).1

/-- Single repeated-division step for `natValuation`: divides the current quotient by `m` and
increments the counter when `m ∣ st.1`, otherwise leaves `st` unchanged. -/
def natValuationStep (m : ℕ) (st : ℕ × ℕ) : ℕ × ℕ :=
  if st.1 % m = 0 then (st.1 / m, st.2 + 1) else st

/-- Compute the `m`-adic valuation `v_m(a)` (number of times `m ≥ 2` divides `a ≥ 1`) by iterating
`a.size` steps. -/
def natValuation (a m : ℕ) : ℕ :=
  if a = 0 ∨ m < 2 then 0
  else ((natValuationStep m)^[a.size] (a, 0)).2

/-- Specification of `natValuation a m`: for `a > 0` and `m ≥ 2`, `m ^ v ∣ a` and
`¬ m ∣ a / m ^ v`. -/
theorem natValuation_spec {a m : ℕ} (ha : 0 < a) (hm : 2 ≤ m) :
    let v := natValuation a m
    m ^ v ∣ a ∧ ¬ m ∣ (a / m ^ v) ∧ v ≤ a.size := by
  let step : ℕ × ℕ → ℕ × ℕ := natValuationStep m
  have hstep_app : ∀ st : ℕ × ℕ,
      step st = if st.1 % m = 0 then (st.1 / m, st.2 + 1) else st := fun _ => rfl
  have hinv : ∀ t : ℕ,
      let st := step^[t] (a, 0)
      st.1 * m ^ st.2 = a ∧ st.2 ≤ t ∧
      (st.1 % m = 0 → 2 ^ t ≤ a) := by
    intro t
    induction t with
    | zero => exact ⟨by simp, le_rfl, fun _ => ha⟩
    | succ t ih =>
        rw [Function.iterate_succ_apply']
        obtain ⟨hmul, hle, _⟩ := ih
        rw [hstep_app]
        split_ifs with hdiv
        · have hdvd : m ∣ (step^[t] (a, 0)).1 := Nat.dvd_of_mod_eq_zero hdiv
          have hmul' : ((step^[t] (a, 0)).1 / m) * m ^ ((step^[t] (a, 0)).2 + 1) = a := by
            rw [pow_succ', ← mul_assoc, Nat.div_mul_cancel hdvd, hmul]
          refine ⟨hmul', by omega, fun _ => ?_⟩
          have hpos' : 1 ≤ (step^[t] (a, 0)).1 / m := by
            by_cases hq0 : (step^[t] (a, 0)).1 / m = 0
            · rw [hq0, zero_mul] at hmul'
              omega
            · exact Nat.pos_of_ne_zero hq0
          have h2le : 2 ^ ((step^[t] (a, 0)).2 + 1) ≤ m ^ ((step^[t] (a, 0)).2 + 1) :=
            Nat.pow_le_pow_left hm _
          have hstep_eq : (step^[t] (a, 0)).2 = t := by
            clear hmul' hpos' h2le
            have hst : ∀ s ≤ t, ((step^[s] (a, 0)).1 % m = 0 → (step^[s] (a, 0)).2 = s) := by
              intro s
              induction s with
              | zero => intro _ _; rfl
              | succ s ihs =>
                  intro hs hmod
                  rw [Function.iterate_succ_apply', hstep_app] at hmod ⊢
                  split_ifs at hmod ⊢ with hprev
                  · have hprev_eq := ihs (Nat.le_of_succ_le hs) hprev
                    dsimp only
                    omega
                  · exact absurd hmod hprev
            exact hst t le_rfl hdiv
          rw [← hstep_eq]
          calc 2 ^ ((step^[t] (a, 0)).2 + 1)
              ≤ 1 * m ^ ((step^[t] (a, 0)).2 + 1) := by simpa using h2le
            _ ≤ ((step^[t] (a, 0)).1 / m) * m ^ ((step^[t] (a, 0)).2 + 1) :=
                Nat.mul_le_mul_right _ hpos'
            _ = a := hmul'
        · refine ⟨hmul, by omega, fun h => absurd h hdiv⟩
  obtain ⟨hmul, hle, hpow⟩ := hinv a.size
  set q := (step^[a.size] (a, 0)).1
  set v := (step^[a.size] (a, 0)).2
  have hv_eq : natValuation a m = v := by
    have ha0 : a ≠ 0 := by omega
    have hm2 : ¬ m < 2 := by omega
    simp [natValuation, ha0, hm2, v, step]
  rw [hv_eq]
  have hndvd : q % m ≠ 0 := by
    intro h0
    have := hpow h0
    have hlt := Nat.lt_size_self a
    omega
  have hq : a / m ^ v = q := by
    rw [← hmul, Nat.mul_div_cancel _ (pow_pos (by omega : 0 < m) _)]
  refine ⟨⟨q, by rw [← hmul, mul_comm]⟩, ?_, hle⟩
  rw [hq]
  exact fun hd => hndvd (Nat.mod_eq_zero_of_dvd hd)

/-- Unconditional agreement of the bounded repeated-division loop `natValuation a m` with
Mathlib's `multiplicity m a` (including `a = 0`, `m = 0`, and `m = 1`). -/
theorem natValuation_eq_multiplicity (a m : ℕ) : natValuation a m = multiplicity m a := by
  by_cases ha : a = 0
  · subst ha
    have hnot : ¬ FiniteMultiplicity m 0 := by
      rw [Nat.finiteMultiplicity_iff]
      omega
    simp only [natValuation, true_or, ↓reduceIte, multiplicity, emultiplicity_eq_top.mpr hnot,
      ENat.toNat_top]
  by_cases hm : m < 2
  · have hcases : m = 0 ∨ m = 1 := by omega
    rcases hcases with rfl | rfl
    · have hfin : FiniteMultiplicity 0 a := Nat.finiteMultiplicity_iff.mpr ⟨by omega, by omega⟩
      have hndvd : ¬ (0 : ℕ) ∣ a := fun hd => ha (zero_dvd_iff.mp hd)
      simp only [natValuation, hm, or_true, ↓reduceIte]
      exact ((multiplicity_eq_zero hfin).mpr hndvd).symm
    · have hnot : ¬ FiniteMultiplicity 1 a := by
        rw [Nat.finiteMultiplicity_iff]
        omega
      simp only [natValuation, hm, or_true, ↓reduceIte, multiplicity, emultiplicity_eq_top.mpr hnot,
        ENat.toNat_top]
  · have ha' : 0 < a := Nat.pos_of_ne_zero ha
    have hm' : 2 ≤ m := by omega
    have hfin : FiniteMultiplicity m a := Nat.finiteMultiplicity_iff.mpr ⟨by omega, ha'⟩
    obtain ⟨hdvd, hndvd, _⟩ := natValuation_spec ha' hm'
    set v := natValuation a m
    symm
    rw [hfin.multiplicity_eq_iff]
    refine ⟨hdvd, fun hpow => hndvd ?_⟩
    rcases hpow with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have hmpos : 0 < m ^ v := pow_pos (by omega) _
    rw [hk, pow_succ, mul_assoc, Nat.mul_div_cancel_left _ hmpos]

/-- For a pairwise coprime list `B` of integers `≥ 2`, any `a` in `InMulSpan B a` equals
`∏_{m ∈ B} m ^ natValuation a m`. -/
theorem eq_prod_pow_natValuation {B : List ℕ} {a : ℕ}
    (hge2 : ∀ m ∈ B, 2 ≤ m) (hcop : B.Pairwise Nat.Coprime)
    (hspan : InMulSpan B a) :
    a = (B.map fun m => m ^ natValuation a m).prod := by
  rcases hspan with ⟨e, hlen, rfl⟩
  have hpos_prod : ∀ (l₁ l₂ : List ℕ), (∀ m ∈ l₁, 2 ≤ m) → 0 < (l₁.zipWith (· ^ ·) l₂).prod := by
    intro l₁ l₂ h2
    induction l₁ generalizing l₂ with
    | nil => simp
    | cons x tl ih =>
        cases l₂ with
        | nil => simp
        | cons k kt =>
            simp only [List.zipWith_cons_cons, List.prod_cons]
            exact Nat.mul_pos (pow_pos (by have := h2 x (List.mem_cons_self ..); omega) k)
              (ih kt fun m hm => h2 m (List.mem_cons_of_mem _ hm))
  have hval_mul : ∀ {x y m : ℕ}, 0 < x → 0 < y → 2 ≤ m → Nat.Coprime y m →
      natValuation (x * y) m = natValuation x m := by
    intro x y m hx hy hm hcy
    have h1 := natValuation_spec (Nat.mul_pos hx hy) hm
    have h2 := natValuation_spec hx hm
    set v1 := natValuation (x * y) m
    set v2 := natValuation x m
    have hd1 : m ^ v1 ∣ x := (hcy.symm.pow_left v1).dvd_of_dvd_mul_right h1.1
    have hle1 : v1 ≤ v2 := by
      by_contra hlt
      have hgt : v2 + 1 ≤ v1 := by omega
      have hd : m ^ (v2 + 1) ∣ x := dvd_trans (Nat.pow_dvd_pow m hgt) hd1
      rcases hd with ⟨q, hq⟩
      have hdiv : m ∣ x / m ^ v2 := by
        refine ⟨q, ?_⟩
        rw [hq, pow_succ, mul_assoc, Nat.mul_div_cancel_left _ (pow_pos (by omega : 0 < m) v2)]
      exact h2.2.1 hdiv
    have hd2 : m ^ v2 ∣ x * y := dvd_mul_of_dvd_left h2.1 y
    have hle2 : v2 ≤ v1 := by
      by_contra hlt
      have hgt : v1 + 1 ≤ v2 := by omega
      have hd : m ^ (v1 + 1) ∣ x * y := dvd_trans (Nat.pow_dvd_pow m hgt) hd2
      rcases hd with ⟨q, hq⟩
      have hdiv : m ∣ (x * y) / m ^ v1 := by
        refine ⟨q, ?_⟩
        rw [hq, pow_succ, mul_assoc, Nat.mul_div_cancel_left _ (pow_pos (by omega : 0 < m) v1)]
      exact h1.2.1 hdiv
    exact le_antisymm hle1 hle2
  have hval_self : ∀ {m k : ℕ}, 2 ≤ m → natValuation (m ^ k) m = k := by
    intro m k hm
    have hs := natValuation_spec (pow_pos (by omega : 0 < m) k) hm
    set v := natValuation (m ^ k) m
    have hle1 : v ≤ k := by
      by_contra hlt
      have hgt : k + 1 ≤ v := by omega
      have hpow : m ^ (k + 1) ∣ m ^ k := dvd_trans (Nat.pow_dvd_pow m hgt) hs.1
      have hle := Nat.le_of_dvd (pow_pos (by omega : 0 < m) k) hpow
      have hlt2 : m ^ k < m ^ (k + 1) := Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self k)
      omega
    have hle2 : k ≤ v := by
      by_contra hlt
      have hgt : v + 1 ≤ k := by omega
      have hpow : m ^ (v + 1) ∣ m ^ k := Nat.pow_dvd_pow m hgt
      rcases hpow with ⟨q, hq⟩
      have hdiv : m ∣ m ^ k / m ^ v := by
        refine ⟨q, ?_⟩
        rw [hq, pow_succ, mul_assoc, Nat.mul_div_cancel_left _ (pow_pos (by omega : 0 < m) v)]
      exact hs.2.1 hdiv
    exact le_antisymm hle1 hle2
  suffices h : ∀ (l₁ l₂ : List ℕ) (pre : ℕ), 0 < pre →
      (∀ m ∈ l₁, 2 ≤ m) → l₁.Pairwise Nat.Coprime → l₁.length = l₂.length →
      (∀ m ∈ l₁, Nat.Coprime pre m) →
      (l₁.zipWith (· ^ ·) l₂).prod =
        (l₁.map fun m => m ^ natValuation (pre * (l₁.zipWith (· ^ ·) l₂).prod) m).prod by
    simpa using h B e 1 zero_lt_one hge2 hcop hlen.symm (fun _ _ => Nat.coprime_one_left _)
  intro l₁
  induction l₁ with
  | nil => intro l₂ _ _ _ _ hl _; cases l₂ <;> simp at hl ⊢
  | cons x tl ih =>
      intro l₂ pre hpre h2 hcp hl hcpre
      cases l₂ with
      | nil => simp at hl
      | cons k kt =>
          simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
          rcases List.pairwise_cons.mp hcp with ⟨hx_tl, htl_cp⟩
          have hx2 : 2 ≤ x := h2 x (List.mem_cons_self ..)
          have htl2 : ∀ m ∈ tl, 2 ≤ m := fun m hm => h2 m (List.mem_cons_of_mem _ hm)
          have hcop_tl_x : Nat.Coprime (tl.zipWith (· ^ ·) kt).prod x := by
            suffices ∀ l k : List ℕ, (∀ m ∈ l, x.Coprime m) →
                Nat.Coprime (l.zipWith (· ^ ·) k).prod x from this tl kt hx_tl
            intro l
            induction l with
            | nil => intro _ _; simp
            | cons y ys ihy =>
                intro k hk
                cases k with
                | nil => simp
                | cons j jt =>
                    simp only [List.zipWith_cons_cons, List.prod_cons]
                    exact ((hk y (List.mem_cons_self ..)).symm.pow_left j).mul_left
                      (ihy jt fun m hm => hk m (List.mem_cons_of_mem _ hm))
          have hvx : natValuation (pre * (x ^ k * (tl.zipWith (· ^ ·) kt).prod)) x = k := by
            rw [show pre * (x ^ k * (tl.zipWith (· ^ ·) kt).prod) =
                x ^ k * (pre * (tl.zipWith (· ^ ·) kt).prod) by ring]
            rw [hval_mul (pow_pos (by omega : 0 < x) k)
              (Nat.mul_pos hpre (hpos_prod tl kt htl2)) hx2
              ((hcpre x (List.mem_cons_self ..)).mul_left hcop_tl_x), hval_self hx2]
          have htail := ih kt (pre * x ^ k)
            (Nat.mul_pos hpre (pow_pos (by omega : 0 < x) k)) htl2 htl_cp hl
            (fun m hm => (hcpre m (List.mem_cons_of_mem _ hm)).mul_left
              ((hx_tl m hm).pow_left k))
          simp only [List.zipWith_cons_cons, List.prod_cons, List.map_cons, hvx]
          congr 1
          simpa [mul_assoc] using htail

/-- Bounded power `b ^ e` capped to return `cap + 1` if an intermediate value exceeds `cap`,
ensuring polynomial-time execution for binary `b, cap` and unary `e`. -/
def cappedPow (cap b e : ℕ) : ℕ :=
  (fun acc : ℕ => if acc ≤ cap then acc * b else cap + 1)^[e] 1

/-- If `1 ≤ b` and `b ^ e ≤ cap`, then `cappedPow cap b e = b ^ e`. -/
theorem cappedPow_eq_of_pow_le {cap b e : ℕ} (hb : 1 ≤ b) (hle : b ^ e ≤ cap) :
    cappedPow cap b e = b ^ e := by
  unfold cappedPow
  induction e with
  | zero => simp
  | succ e ih =>
      have hprev : b ^ e ≤ cap := le_trans (Nat.pow_le_pow_right hb (Nat.le_succ e)) hle
      rw [Function.iterate_succ_apply', ih hprev]
      simp only [hprev, ↓reduceIte, pow_succ]

/-- For `1 ≤ b` and `1 ≤ e`, `cappedPow cap b e = cap ↔ b ^ e = cap`. -/
theorem cappedPow_eq_iff {cap b e : ℕ} (hb : 1 ≤ b) (_he : 1 ≤ e) :
    cappedPow cap b e = cap ↔ b ^ e = cap := by
  constructor
  · intro heq
    by_cases hle : b ^ e ≤ cap
    · rwa [cappedPow_eq_of_pow_le hb hle] at heq
    · exfalso
      have hgt : cap < (fun acc : ℕ => if acc ≤ cap then acc * b else cap + 1)^[e] 1 := by
        suffices h : ∀ t : ℕ,
            let v := (fun acc : ℕ => if acc ≤ cap then acc * b else cap + 1)^[t] 1
            (b ^ t ≤ cap ∧ v = b ^ t) ∨ cap < v by
          rcases h e with ⟨hle', _⟩ | hlt
          · exact absurd hle' hle
          · exact hlt
        intro t
        induction t with
        | zero =>
            by_cases h1 : 1 ≤ cap
            · exact Or.inl ⟨by simpa using h1, rfl⟩
            · exact Or.inr (by simp; omega)
        | succ t iht =>
            rw [Function.iterate_succ_apply']
            rcases iht with ⟨ht, hveq⟩ | hgt'
            · rw [hveq]
              simp only [ht, ↓reduceIte, ← pow_succ]
              by_cases hle' : b ^ (t + 1) ≤ cap
              · exact Or.inl ⟨hle', trivial⟩
              · exact Or.inr (Nat.lt_of_not_ge hle')
            · have hngt : ¬ ((fun acc : ℕ => if acc ≤ cap then acc * b else cap + 1)^[t] 1 ≤ cap) :=
                not_le_of_gt hgt'
              simp only [hngt, ↓reduceIte]
              exact Or.inr (Nat.lt_succ_self cap)
      unfold cappedPow at heq
      omega
  · intro heq
    exact (cappedPow_eq_of_pow_le hb heq.le).trans heq

/-- Maximal perfect-power extraction: for `m ≥ 2`, finds `(n, g)` with `1 ≤ g ≤ m.size`,
`n ≥ 2`, `n ^ g = m`, and `n` not a nontrivial perfect power. -/
def extractPerfectPower (m : ℕ) : ℕ × ℕ :=
  if m < 2 then (m, 1)
  else
    let g := ((List.range (m.size + 1)).reverse.find? fun e =>
      decide (1 ≤ e) && decide (cappedPow m (Nat.nthRoot e m) e = m)).getD 1
    (Nat.nthRoot g m, g)

/-- Specification of `extractPerfectPower m`: for `2 ≤ m`, `(n, g) = extractPerfectPower m`
satisfies `2 ≤ n`, `1 ≤ g ≤ m.size`, `n ^ g = m`, and `¬ Cslib.AKS.IsPerfectPower n`. -/
theorem extractPerfectPower_spec {m : ℕ} (hm : 2 ≤ m) :
    let ng := extractPerfectPower m
    2 ≤ ng.1 ∧ 1 ≤ ng.2 ∧ ng.2 ≤ m.size ∧ ng.1 ^ ng.2 = m ∧
    ¬ Cslib.AKS.IsPerfectPower ng.1 := by
  have hm_not : ¬ m < 2 := by omega
  let pred : ℕ → Bool := fun e => decide (1 ≤ e) && decide (cappedPow m (Nat.nthRoot e m) e = m)
  have h1_mem : 1 ∈ (List.range (m.size + 1)).reverse := by
    rw [List.mem_reverse, List.mem_range]
    have hpos : 1 ≤ m.size := Nat.size_pos.mpr (by omega)
    omega
  have h1_pred : pred 1 = true := by
    have hr1 : Nat.nthRoot 1 m = m := congrFun Nat.nthRoot_one_left m
    have hcp1 : cappedPow m m 1 = m := by
      rw [cappedPow_eq_of_pow_le (by omega : 1 ≤ m) (by simp), pow_one]
    simp [pred, hr1, hcp1]
  have hsome : ((List.range (m.size + 1)).reverse.find? pred).isSome := by
    rw [List.find?_isSome]; exact ⟨1, h1_mem, h1_pred⟩
  rcases Option.isSome_iff_exists.mp hsome with ⟨g, hg⟩
  have hng : extractPerfectPower m = (Nat.nthRoot g m, g) := by
    unfold extractPerfectPower
    simp only [hm_not, ↓reduceIte]
    change (Nat.nthRoot (((List.range (m.size + 1)).reverse.find? pred).getD 1) m,
      ((List.range (m.size + 1)).reverse.find? pred).getD 1) = _
    rw [hg]; rfl
  rw [hng]
  have hg_mem := List.mem_of_find?_eq_some hg
  have hg_sat := List.find?_some hg
  simp only [pred, Bool.and_eq_true, decide_eq_true_eq] at hg_sat
  have hg1 : 1 ≤ g := hg_sat.1
  have hg_le : g ≤ m.size := by
    rw [List.mem_reverse, List.mem_range] at hg_mem; omega
  set n := Nat.nthRoot g m
  have hn1 : 1 ≤ n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    have hcp : cappedPow m 0 g = 0 := by
      unfold cappedPow
      cases g with
      | zero => omega
      | succ g' =>
          rw [Function.iterate_succ_apply']
          simp only [mul_zero]
          have hprev : ∀ t, (fun acc => if acc ≤ m then 0 else m + 1)^[t] 1 ≤ m := by
            intro t; induction t with
            | zero => simp; omega
            | succ t iht => rw [Function.iterate_succ_apply']; simp only [iht, ↓reduceIte]; omega
          simp only [hprev g', ↓reduceIte]
    rw [hn0, hcp] at hg_sat
    omega
  have hpow : n ^ g = m := (cappedPow_eq_iff hn1 hg1).mp hg_sat.2
  have hn2 : 2 ≤ n := by
    by_contra hlt
    have hn1' : n = 1 := by omega
    rw [hn1', one_pow] at hpow
    omega
  have hmax : ∀ e : ℕ, g < e → e ≤ m.size → pred e = false := by
    intro e hge hele
    have hget_rev : ∀ k : ℕ, k ≤ m.size →
        (List.range (m.size + 1)).reverse[m.size - k]'(by
          rw [List.length_reverse, List.length_range]; omega) = k := by
      intro k hk
      rw [List.getElem_reverse]
      simp [Nat.sub_sub_self hk]
    rcases List.find?_eq_some_iff_getElem.mp hg with ⟨_, idx, hidx, hget_g, hbefore⟩
    have hidx_eq : idx = m.size - g := by
      have h1 : (List.range (m.size + 1)).reverse[idx] = g := hget_g
      rw [List.getElem_reverse] at h1
      simp only [List.length_range, List.getElem_range] at h1
      omega
    have hlt_idx : m.size - e < idx := by omega
    have hfalse := hbefore (m.size - e) hlt_idx
    rw [hget_rev e hele] at hfalse
    exact Bool.eq_false_iff.mpr (by simpa using hfalse)
  have hnotpow : ∀ r : ℕ, 2 ≤ r → ∀ b : ℕ, b ^ r ≠ n := by
    intro r hr b hbn
    have hb2 : 2 ≤ b := by
      by_contra hlt
      interval_cases b
      · rw [zero_pow (by omega)] at hbn; omega
      · rw [one_pow] at hbn; omega
    have hbm : b ^ (r * g) = m := by rw [pow_mul, hbn, hpow]
    have hrg_lt_sz : r * g ≤ m.size := by
      have h1 : 2 ^ (r * g) ≤ m := by rw [← hbm]; exact Nat.pow_le_pow_left hb2 _
      have h2 : 2 ^ (r * g) < 2 ^ m.size := lt_of_le_of_lt h1 (Nat.lt_size_self m)
      exact ((Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp h2).le
    have hrg_gt : g < r * g := by nlinarith
    have hroot : Nat.nthRoot (r * g) m = b := by
      rw [← hbm]
      exact Nat.nthRoot_pow (by nlinarith) b
    have hpred_true : pred (r * g) = true := by
      simp only [pred, Bool.and_eq_true, decide_eq_true_eq, hroot]
      exact ⟨by nlinarith, (cappedPow_eq_iff (by omega : 1 ≤ b) (by nlinarith)).mpr hbm⟩
    have hpred_false := hmax (r * g) hrg_gt hrg_lt_sz
    rw [hpred_true] at hpred_false
    exact Bool.noConfusion hpred_false
  exact ⟨hn2, hg1, hg_le, hpow, fun ⟨b, r, hr, hbn⟩ => hnotpow r hr b hbn⟩

/-- `natValuation` is computable in polynomial time on binary naturals. -/
theorem computableInPolyTime_natValuation :
    ComputableInPolyTime (fun p : ℕ × ℕ => natValuation p.1 p.2)
      (encPair encNat encNat) encNat := by
  let enc := encPair encNat encNat
  have ha : ComputableInPolyTime (fun p : ℕ × ℕ => p.1) enc encNat := by fun_prop
  have hm : ComputableInPolyTime (fun p : ℕ × ℕ => p.2) enc encNat := by fun_prop
  have hcount : ComputableInPolyTime (fun p : ℕ × ℕ => p.1.size) enc encUnary := by fun_prop
  have hstep : ComputableInPolyTime
      (fun q : ℕ × (ℕ × ℕ) => natValuationStep q.1 q.2)
      (encPair encNat (encPair encNat encNat)) (encPair encNat encNat) := by
    let e2 := encPair encNat (encPair encNat encNat)
    have hm2 : ComputableInPolyTime (fun q : ℕ × (ℕ × ℕ) => q.1) e2 encNat := by fun_prop
    have hx : ComputableInPolyTime (fun q : ℕ × (ℕ × ℕ) => q.2.1) e2 encNat := by fun_prop
    have hv : ComputableInPolyTime (fun q : ℕ × (ℕ × ℕ) => q.2.2) e2 encNat := by fun_prop
    exact ComputableInPolyTime.ite_decide
      (ComputableInPolyTime.decide_eq' (ComputableInPolyTime.binary_mod' hx hm2) (.const 0))
      ((ComputableInPolyTime.binary_div' hx hm2).prod
        (ComputableInPolyTime.binary_add.comp (hv.prod (.const 1))))
      (ComputableInPolyTime.snd _ _)
  have hiter : ComputableInPolyTime
      (fun p : ℕ × ℕ => ((natValuationStep p.2)^[p.1.size] (p.1, 0)).2)
      enc encNat := by
    refine (ComputableInPolyTime.iterateWith_spec
      (par := fun p : ℕ × ℕ => p.2) (count := fun p => p.1.size)
      (init := fun p => (p.1, 0))
      (step := natValuationStep)
      hm hcount (ha.prod (.const 0)) hstep
      (invariant := fun p i st => st.1 ≤ p.1 ∧ st.2 ≤ i)
      (fun _ => ⟨le_rfl, le_rfl⟩)
      (fun p i st _ ⟨h1, h2⟩ => by
        dsimp only [natValuationStep]
        split_ifs
        · exact ⟨(Nat.div_le_self _ _).trans h1, by omega⟩
        · exact ⟨h1, by omega⟩)
      (size := fun p => 4 * (enc p).length + 8)
      (PolyBounded.of_forall_le 12 1 fun _ => by simp only [pow_one]; omega)
      (fun p i st hi ⟨h1, h2⟩ => by
        have hlen1 : (encNat st.1).length ≤ (encNat p.1).length := by
          rw [length_encNat_eq_size, length_encNat_eq_size]
          exact Nat.size_le_size h1
        have hlen2 : (encNat st.2).length ≤ (encNat p.1).length + 1 := by
          have hle : st.2 ≤ p.1.size := h2.trans hi
          have hsz : st.2.size ≤ p.1.size :=
            (Nat.size_le_size hle).trans (Nat.size_le_self p.1.size)
          rw [length_encNat_eq_size, length_encNat_eq_size]; omega
        enc_len [enc])).1.snd'
  have hcond := ComputableInPolyTime.bool_or'
    (ComputableInPolyTime.decide_eq' ha (.const 0))
    (ComputableInPolyTime.binary_lt.comp (hm.prod (.const 2)))
  have hres := ComputableInPolyTime.ite_decide
    (ComputableInPolyTime.decide_eq' hcond (.const true)) (.const 0) hiter
  convert hres using 1
  funext ⟨a, m⟩
  unfold natValuation
  by_cases h1 : a = 0 <;> by_cases h2 : m < 2 <;> simp [h1, h2]

/-- Mathlib's `multiplicity m a` (on `(a, m)`) is computable in polynomial time on binary
naturals. -/
theorem computableInPolyTime_multiplicity :
    ComputableInPolyTime (fun p : ℕ × ℕ => multiplicity p.2 p.1)
      (encPair encNat encNat) encNat := by
  have h := computableInPolyTime_natValuation
  convert h using 1
  funext p
  exact (natValuation_eq_multiplicity p.1 p.2).symm

/-- `cappedPow` is computable in polynomial time on `((cap, b), e)` with unary `e`. -/
theorem computableInPolyTime_cappedPow :
    ComputableInPolyTime
      (fun x : (ℕ × ℕ) × ℕ => cappedPow x.1.1 x.1.2 x.2)
      (encPair (encPair encNat encNat) encUnary) encNat := by
  have hstep : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × ℕ => if q.2 ≤ q.1.1 then q.2 * q.1.2 else q.1.1 + 1)
      (encPair (encPair encNat encNat) encNat) encNat := by
    let e2 := encPair (encPair encNat encNat) encNat
    have hcap : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => q.1.1) e2 encNat := by fun_prop
    have hb : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => q.1.2) e2 encNat := by fun_prop
    have hacc : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => q.2) e2 encNat := by fun_prop
    exact ComputableInPolyTime.ite_decide
      (ComputableInPolyTime.binary_le' hacc hcap)
      (ComputableInPolyTime.binary_mul' hacc hb)
      (ComputableInPolyTime.binary_add.comp (hcap.prod (.const 1)))
  unfold cappedPow
  refine (ComputableInPolyTime.iterateWith_spec
    (par := fun x : (ℕ × ℕ) × ℕ => x.1) (count := fun x => x.2)
    (init := fun _ => 1)
    (step := fun cb acc => if acc ≤ cb.1 then acc * cb.2 else cb.1 + 1)
    (ComputableInPolyTime.fst _ _) (ComputableInPolyTime.snd _ _) (.const 1) hstep
    (invariant := fun x _ acc => acc ≤ max (x.1.1 + 1) (x.1.1 * x.1.2))
    (fun x => by omega)
    (fun x _ acc _ _ => by
      split_ifs with h
      · exact (Nat.mul_le_mul_right x.1.2 h).trans (le_max_right _ _)
      · exact le_max_left _ _)
    (size := fun x => 4 * (encPair (encPair encNat encNat) encUnary x).length + 8)
    (PolyBounded.of_forall_le 12 1 fun _ => by simp only [pow_one]; omega)
    (fun x _ acc _ hinv => by
      have hsz : acc.size ≤ x.1.1.size + x.1.2.size + 2 := by
        have h1 : (x.1.1 + 1).size ≤ x.1.1.size + 1 := by
          rw [Nat.size_le]; have := Nat.lt_size_self x.1.1; rw [pow_succ]; omega
        have h2 : (x.1.1 * x.1.2).size ≤ x.1.1.size + x.1.2.size := by
          rw [Nat.size_le, pow_add]
          exact Nat.mul_lt_mul'' (Nat.lt_size_self _) (Nat.lt_size_self _)
        have hmax : (max (x.1.1 + 1) (x.1.1 * x.1.2)).size ≤ x.1.1.size + x.1.2.size + 2 := by
          rcases max_choice (x.1.1 + 1) (x.1.1 * x.1.2) with h | h <;> rw [h] <;> omega
        exact (Nat.size_le_size hinv).trans hmax
      have hlen : (encNat acc).length = acc.size := length_encNat_eq_size acc
      have hl1 : (encNat x.1.1).length = x.1.1.size := length_encNat_eq_size x.1.1
      have hl2 : (encNat x.1.2).length = x.1.2.size := length_encNat_eq_size x.1.2
      enc_len)).1

/-- `extractPerfectPower` is computable in polynomial time on `encNat`. -/
theorem computableInPolyTime_extractPerfectPower :
    ComputableInPolyTime extractPerfectPower encNat (encPair encNat encNat) := by
  have hrange : ComputableInPolyTime (fun m : ℕ => (List.range (m.size + 1)).reverse)
      encNat (encList encUnary) :=
    (ComputableInPolyTime.listReverse encUnary).comp
      (ComputableInPolyTime.unary_range'
        (ComputableInPolyTime.unary_add' (by fun_prop) (.const 1)))
  have htest : ComputableInPolyTime
      (fun p : ℕ × ℕ =>
        decide (1 ≤ p.2) && decide (cappedPow p.1 (Nat.nthRoot p.2 p.1) p.2 = p.1))
      (encPair encNat encUnary) encBool := by
    let enc := encPair encNat encUnary
    have hm : ComputableInPolyTime (fun p : ℕ × ℕ => p.1) enc encNat := by fun_prop
    have he : ComputableInPolyTime (fun p : ℕ × ℕ => p.2) enc encUnary := by fun_prop
    have hge1 : ComputableInPolyTime (fun p : ℕ × ℕ => decide (1 ≤ p.2)) enc encBool := by
      fun_prop
    have hroot := ComputableInPolyTime.binary_nthRoot' he hm
    have hcp := computableInPolyTime_cappedPow.comp ((hm.prod hroot).prod he)
    exact ComputableInPolyTime.bool_and' hge1 (ComputableInPolyTime.decide_eq' hcp hm)
  have hg_unary : ComputableInPolyTime
      (fun m : ℕ => ((List.range (m.size + 1)).reverse.find? fun e =>
        decide (1 ≤ e) && decide (cappedPow m (Nat.nthRoot e m) e = m)).getD 1)
      encNat encUnary :=
    ComputableInPolyTime.optionGetDWithInput
      (ComputableInPolyTime.findWith htest ComputableInPolyTime.id' hrange) (.const 1)
  have hn := ComputableInPolyTime.binary_nthRoot' hg_unary ComputableInPolyTime.id'
  have hg_bin := ComputableInPolyTime.unary_to_binary.comp hg_unary
  unfold extractPerfectPower
  exact ComputableInPolyTime.ite_decide
    (ComputableInPolyTime.binary_lt.comp (ComputableInPolyTime.id'.prod (.const 2)))
    (ComputableInPolyTime.id'.prod (.const 1))
    (hn.prod hg_bin)

/-- `cappedPow cap b e` is bounded above by `max (cap + 1) (cap * b)`. -/
theorem cappedPow_le (cap b e : ℕ) : cappedPow cap b e ≤ max (cap + 1) (cap * b) := by
  unfold cappedPow
  induction e with
  | zero => simp
  | succ e _ =>
      rw [Function.iterate_succ_apply']
      split_ifs with h
      · exact (Nat.mul_le_mul_right b h).trans (le_max_right _ _)
      · exact le_max_left _ _

end Turing.MultiTapeTM.ComputableInPolyTime

end
