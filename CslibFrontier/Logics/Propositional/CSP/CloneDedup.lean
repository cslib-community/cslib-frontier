/-
Copyright (c) 2027 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.CSP.Boolean
public import CslibFrontier.Logics.Propositional.CSP.Derandomize
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Variable cloning and duplicate-scope deletion for Max-CSP (O'Donnell Exercise 7.31)

Formalizes the variable-cloning and duplicate-scope deletion transformation of
[O'Donnell, *Analysis of Boolean Functions*, §7.5, Exercise 7.31, pp. 202–203][ODonnell2014], used
to repair repeated variables in scopes in the Unique Games reduction of Theorem 7.40 /
Exercise 7.30.

Given a fixed arity cap `r` (at least the maximum arity of constraints in `F`) and multiplicity
`M ≥ 1`:

1. `cloneCSP r M F` replaces each variable `v : V` by `M` copies `(v, j) : V × Fin M` and expands
   each constraint `c ∈ F` into all `M ^ r` tuples `js ∈ tupleList (List.finRange M) r`, pairing
   each scope position `i < c.scope.length` with copy `js[i]` so that relative constraint weights
   are preserved even across mixed arities `≤ r`.
2. **Part (a) and source correction:**
   - Every assignment `σ : V → Bool` lifts by `p ↦ σ p.1` with identical value
     (`satFraction_cloneCSP_comp_fst`), so `F.optVal sem ≤ (cloneCSP r M F).optVal sem`
     (`optVal_le_optVal_cloneCSP`).
   - For every assignment `σ : V × Fin M → Bool`, `(cloneCSP r M F).satFraction sem σ` equals the
     randomized-assignment value `F.expectedSatFraction sem (cloneAvgSign M σ)` where
     `cloneAvgSign M σ v = (∑ j : Fin M, signVal (σ (v, j))) / M`
     (`satFraction_cloneCSP_eq_expectedSatFraction`).
   - Consequently, `F.optVal sem = (cloneCSP r M F).optVal sem` whenever `F` already has distinct
     variables in every scope (`optVal_cloneCSP_eq_of_nodup`).
   - **Source correction:** On instances `F` whose scopes contain repeated variables—the very case
     Exercise 7.31 addresses—the literal equality `Opt(𝒫) = Opt(𝒫')` of Exercise 7.31(a) is false
     in general: `exists_optVal_lt_optVal_cloneCSP` exhibits a 1-constraint `≠` instance with
     `Opt(𝒫) = 0 < 1 / 2 = Opt(𝒫')`. The bug fix for Theorem 7.40 remains completely valid
     because `Opt(𝒫) ≤ Opt(𝒫')` preserves completeness while
     `satFraction_cloneCSP_eq_expectedSatFraction` routes soundness through the randomized
     assignment `cloneAvgSign M σ` directly.
3. **Part (b):** Deleting all constraints whose scope contains duplicates (`dedupScopes`) removes
   at most a `r * (r - 1) / (2 * M) ≤ r ^ 2 / M` fraction of constraints
   (`two_mul_countP_not_nodup_cloneConstraint_le`) and therefore changes both `satFraction` and
   `optVal` by at most `r * (r - 1) / (2 * M) ≤ r ^ 2 / M` whenever `r ≤ M` and `0 < M`
   (`abs_optVal_dedupScopes_cloneCSP_sub_le`).
4. **Part (c):** Every constraint in `dedupScopes (cloneCSP r M F)` has pairwise distinct variables
   (`nodup_of_mem_dedupScopes`) and retains its declared arity (`wellFormed_dedupScopes`).

## Main definitions

* `Cslib.Logic.PL.CSP.tupleList`: executable list of all length-`r` lists drawn from `xs`.
* `Cslib.Logic.PL.CSP.cloneConstraint`, `Cslib.Logic.PL.CSP.cloneCSP`: Exercise 7.31 variable
  cloning with uniform `M ^ r` expansion per constraint.
* `Cslib.Logic.PL.CSP.dedupScopes`: filter retaining only constraints with `c.scope.Nodup`.

## Main results

* `Cslib.Logic.PL.CSP.optVal_le_optVal_cloneCSP`: `Opt(𝒫) ≤ Opt(𝒫')`.
* `Cslib.Logic.PL.CSP.satFraction_cloneCSP_eq_expectedSatFraction`: exact randomized-assignment
  value identity for `cloneCSP`.
* `Cslib.Logic.PL.CSP.optVal_cloneCSP_eq_of_nodup`: `Opt(𝒫') = Opt(𝒫)` on distinct-scope
  instances.
* `Cslib.Logic.PL.CSP.exists_optVal_lt_optVal_cloneCSP`: counterexample refuting unrestricted
  `Opt(𝒫) = Opt(𝒫')` in Exercise 7.31(a).
* `Cslib.Logic.PL.CSP.abs_optVal_dedupScopes_cloneCSP_sub_le`: Exercise 7.31(b) `r² / M` bound.
* `Cslib.Logic.PL.CSP.wellFormed_dedupScopes`, `Cslib.Logic.PL.CSP.nodup_of_mem_dedupScopes`:
  Exercise 7.31(c).

## References

* [R. O'Donnell, *Analysis of Boolean Functions*, §7.5, Exercise 7.31, pp. 202–203][ODonnell2014]
-/

public section

namespace Cslib.Logic.PL.CSP

open Finset Cslib.BitString
open scoped BigOperators

/-! ### Length-`r` tuple enumeration -/

/-- Executable list of all length-`r` lists whose entries are drawn from `xs`. -/
@[expose] def tupleList {α : Type*} (xs : List α) : ℕ → List (List α)
  | 0 => [[]]
  | r + 1 => xs.flatMap fun x => (tupleList xs r).map (x :: ·)

/-- `tupleList xs r` has length `xs.length ^ r`. -/
@[simp] theorem length_tupleList {α : Type*} (xs : List α) (r : ℕ) :
    (tupleList xs r).length = xs.length ^ r := by
  induction r with
  | zero => simp [tupleList]
  | succ r ih =>
    simp [tupleList, List.length_flatMap, List.map_const', ih, pow_succ']

/-- Every tuple in `tupleList xs r` has length `r`. -/
theorem length_mem_tupleList {α : Type*} {xs : List α} {r : ℕ} {t : List α}
    (ht : t ∈ tupleList xs r) : t.length = r := by
  induction r generalizing t with
  | zero =>
    simp only [tupleList, List.mem_singleton] at ht
    simp [ht]
  | succ r ih =>
    simp only [tupleList, List.mem_flatMap, List.mem_map] at ht
    rcases ht with ⟨x, _, t', ht', rfl⟩
    simp [ih ht']

/-- Membership in `tupleList xs r`: exact length `r` with all entries in `xs`. -/
theorem mem_tupleList_iff {α : Type*} {xs : List α} {r : ℕ} {t : List α} :
    t ∈ tupleList xs r ↔ t.length = r ∧ ∀ x ∈ t, x ∈ xs := by
  induction r generalizing t with
  | zero =>
    cases t <;> simp [tupleList]
  | succ r ih =>
    cases t with
    | nil => simp [tupleList]
    | cons a l =>
      simp only [tupleList, List.mem_flatMap, List.mem_map, List.cons.injEq, List.length_cons,
        Nat.succ.injEq, List.mem_cons, forall_eq_or_imp]
      constructor
      · rintro ⟨x, hx, t', ht', rfl, rfl⟩
        exact ⟨(ih.1 ht').1, hx, (ih.1 ht').2⟩
      · rintro ⟨hl, ha, hall⟩
        exact ⟨a, ha, l, ih.2 ⟨hl, hall⟩, rfl, rfl⟩

/-- `tupleList xs r` is nonempty whenever `xs` is nonempty. -/
theorem tupleList_ne_nil {α : Type*} {xs : List α} (hxs : xs ≠ []) (r : ℕ) :
    tupleList xs r ≠ [] := by
  intro h
  have hlen := congrArg List.length h
  simp [length_tupleList, List.length_eq_zero_iff.not.2 hxs] at hlen

private theorem sum_map_flatMap {α β M : Type*} [AddCommMonoid M] (l : List α) (g : α → List β)
    (f : β → M) :
    ((l.flatMap g).map f).sum = (l.map fun a => ((g a).map f).sum).sum := by
  induction l with
  | nil => simp
  | cons a as ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]

private theorem sum_map_add {α : Type*} (l : List α) (f g : α → ℕ) :
    (l.map fun x => f x + g x).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a as ih => simp [ih]; omega

private theorem sum_map_div_const {α : Type*} (l : List α) (f : α → ℝ) (c : ℝ) :
    (l.map fun x => f x / c).sum = (l.map f).sum / c := by
  induction l with
  | nil => simp
  | cons a as ih => simp [ih, add_div]

/-- Sum over `tupleList (List.finRange M) r` of a function depending only on the first `k ≤ r`
entries factors out `M ^ (r - k)` times the `Fin k → Fin M` sum. -/
theorem sum_map_tupleList_finRange {r k M : ℕ} (hM : 0 < M) (hkr : k ≤ r)
    (f : (Fin k → Fin M) → ℝ) :
    ((tupleList (List.finRange M) r).map fun js =>
      f fun i => js.getD i.val ⟨0, hM⟩).sum =
      (M : ℝ) ^ (r - k) * ∑ g : Fin k → Fin M, f g := by
  induction r generalizing k with
  | zero =>
    obtain rfl : k = 0 := by omega
    simp only [tupleList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      Nat.sub_self, pow_zero, one_mul, Fintype.sum_unique]
    exact congrArg f (funext fun i => i.elim0)
  | succ r ih =>
    cases k with
    | zero =>
      have h0 : ∀ js : List (Fin M),
          (fun i : Fin 0 => js.getD i.val ⟨0, hM⟩) = default :=
        fun _ => funext fun i => i.elim0
      simp only [h0, List.map_const', List.sum_replicate, length_tupleList, List.length_finRange,
        nsmul_eq_mul, Nat.cast_pow, Nat.sub_zero, Fintype.sum_unique]
    | succ k =>
      have hkr' : k ≤ r := by omega
      rw [tupleList, sum_map_flatMap]
      have hinner : ∀ x : Fin M,
          (((tupleList (List.finRange M) r).map (x :: ·)).map fun js =>
            f fun i : Fin (k + 1) => js.getD i.val ⟨0, hM⟩).sum =
          (M : ℝ) ^ (r - k) * ∑ g : Fin k → Fin M, f (Fin.cons x g) := by
        intro x
        rw [List.map_map]
        have heq : ((fun js : List (Fin M) =>
              f fun i : Fin (k + 1) => js.getD i.val ⟨0, hM⟩) ∘ (x :: ·)) =
            (fun js : List (Fin M) =>
              f (Fin.cons x fun i : Fin k => js.getD i.val ⟨0, hM⟩)) := by
          funext js
          apply congrArg f
          funext i
          refine Fin.cases ?_ (fun j => ?_) i <;> simp
        rw [heq]
        exact ih hkr' (fun g => f (Fin.cons x g))
      simp_rw [hinner]
      rw [List.sum_map_mul_left, Nat.succ_sub_succ]
      congr 1
      rw [← List.ofFn_eq_map, List.sum_ofFn]
      have hsum := (Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (k + 1) => Fin M)) f).symm
      rw [Fintype.sum_prod_type] at hsum
      simpa using hsum.symm

private theorem countP_mem_swap_le (M r : ℕ) :
    ((List.finRange M).map fun x =>
      (tupleList (List.finRange M) r).countP (fun t => decide (x ∈ t))).sum ≤
      r * M ^ r := by
  have hcons : ∀ (a : Fin M) (as : List (Fin M)) (ts : List (List (Fin M))),
      ts.countP (fun t => decide (a ∈ t)) +
        (ts.map fun t => as.countP (fun x => decide (x ∈ t))).sum =
      (ts.map fun t => (a :: as).countP (fun x => decide (x ∈ t))).sum := by
    intro a as ts
    induction ts with
    | nil => simp
    | cons t ts' iht =>
      simp only [List.map_cons, List.sum_cons]
      rw [List.countP_cons, List.countP_cons]
      by_cases ha : a ∈ t <;>
        simp only [ha, decide_true, decide_false, ↓reduceIte, Bool.false_eq_true] <;> omega
  have hswap : ∀ (xs : List (Fin M)) (ts : List (List (Fin M))),
      (xs.map fun x => ts.countP (fun t => decide (x ∈ t))).sum =
      (ts.map fun t => xs.countP (fun x => decide (x ∈ t))).sum := by
    intro xs ts
    induction xs with
    | nil => simp
    | cons a as iha =>
      simp only [List.map_cons, List.sum_cons, iha]
      exact hcons a as ts
  rw [hswap]
  calc
    _ ≤ ((tupleList (List.finRange M) r).map fun _ => r).sum := by
      refine List.sum_le_sum fun t ht => ?_
      have hsub : ((List.finRange M).filter fun x => decide (x ∈ t)) ⊆ t :=
        fun x hx => by simpa using (List.mem_filter.1 hx).2
      rw [List.countP_eq_length_filter]
      exact ((List.nodup_finRange M).filter _).length_le_of_subset hsub |>.trans_eq
        (length_mem_tupleList ht)
    _ = r * M ^ r := by
      simp [List.map_const', length_tupleList, List.length_finRange, mul_comm]

/-- Birthday upper bound on the number of non-`Nodup` tuples in `tupleList (List.finRange M) r`:
`2 * bad ≤ r * (r - 1) * M ^ (r - 1)`. -/
theorem two_mul_countP_not_nodup_tupleList_le (M r : ℕ) :
    2 * (tupleList (List.finRange M) r).countP (fun js => !decide js.Nodup) ≤
      r * (r - 1) * M ^ (r - 1) := by
  induction r with
  | zero => simp [tupleList]
  | succ r ih =>
    cases r with
    | zero =>
      have h0 : (tupleList (List.finRange M) 1).countP (fun js => !decide js.Nodup) = 0 := by
        rw [List.countP_eq_zero]
        intro js hjs
        simp only [tupleList, List.mem_flatMap, List.mem_map, List.mem_singleton] at hjs
        rcases hjs with ⟨x, _, _, rfl, rfl⟩
        simp
      simp [h0]
    | succ r =>
      conv_lhs => rw [tupleList, List.countP_flatMap]
      simp only [Function.comp_def, List.countP_map]
      have hstep : ∀ (x : Fin M) (ts : List (List (Fin M))),
          ts.countP ((fun js => !decide js.Nodup) ∘ (x :: ·)) ≤
          ts.countP (fun t => !decide t.Nodup) +
          ts.countP (fun t => decide (x ∈ t)) := by
        intro x ts
        induction ts with
        | nil => simp
        | cons t ts' iht =>
          simp only [List.countP_cons]
          have hhead : (!decide (x :: t).Nodup) = (decide (x ∈ t) || !decide t.Nodup) := by
            by_cases hx : x ∈ t <;> by_cases ht : t.Nodup <;> simp [List.nodup_cons, hx, ht]
          change ts'.countP ((fun js => !decide js.Nodup) ∘ (x :: ·)) +
            (if !decide (x :: t).Nodup then 1 else 0) ≤ _
          rw [hhead]
          by_cases hx : x ∈ t <;> by_cases ht : t.Nodup <;>
            simp only [hx, ht, decide_true, decide_false, Bool.not_true, Bool.not_false,
              Bool.true_or, Bool.false_or, ↓reduceIte, Bool.false_eq_true] <;> omega
      have hsum1 : ((List.finRange M).map fun x =>
          (tupleList (List.finRange M) (r + 1)).countP
            ((fun js => !decide js.Nodup) ∘ (x :: ·))).sum ≤
          M * (tupleList (List.finRange M) (r + 1)).countP (fun t => !decide t.Nodup) +
          ((List.finRange M).map fun x =>
            (tupleList (List.finRange M) (r + 1)).countP (fun t => decide (x ∈ t))).sum := by
        calc
          _ ≤ ((List.finRange M).map fun x =>
                (tupleList (List.finRange M) (r + 1)).countP (fun t => !decide t.Nodup) +
                (tupleList (List.finRange M) (r + 1)).countP (fun t => decide (x ∈ t))).sum :=
            List.sum_le_sum fun x _ => hstep x _
          _ = _ := by
            rw [sum_map_add]
            simp [List.map_const', List.length_finRange]
      have hmem := countP_mem_swap_le M (r + 1)
      have hih : 2 * (tupleList (List.finRange M) (r + 1)).countP (fun t => !decide t.Nodup) ≤
          (r + 1) * r * M ^ r := by simpa using ih
      have hpow : M * M ^ r = M ^ (r + 1) := by rw [pow_succ']
      have h2 := Nat.mul_le_mul_left 2 hsum1
      have h3 : 2 * (M * (tupleList (List.finRange M) (r + 1)).countP (fun t => !decide t.Nodup) +
          ((List.finRange M).map fun x =>
            (tupleList (List.finRange M) (r + 1)).countP (fun t => decide (x ∈ t))).sum) =
          M * (2 * (tupleList (List.finRange M) (r + 1)).countP (fun t => !decide t.Nodup)) +
          2 * ((List.finRange M).map fun x =>
            (tupleList (List.finRange M) (r + 1)).countP (fun t => decide (x ∈ t))).sum := by
        ring
      have h4 : M * (2 * (tupleList (List.finRange M) (r + 1)).countP (fun t => !decide t.Nodup)) +
          2 * ((List.finRange M).map fun x =>
            (tupleList (List.finRange M) (r + 1)).countP (fun t => decide (x ∈ t))).sum ≤
          M * ((r + 1) * r * M ^ r) + 2 * ((r + 1) * M ^ (r + 1)) :=
        Nat.add_le_add (Nat.mul_le_mul_left M hih) (Nat.mul_le_mul_left 2 hmem)
      have h5 : M * ((r + 1) * r * M ^ r) + 2 * ((r + 1) * M ^ (r + 1)) =
          (r + 2) * (r + 1) * M ^ (r + 1) := by rw [← hpow]; ring
      simpa only [Nat.add_sub_cancel, Function.comp_def] using
        (h2.trans_eq h3).trans (h4.trans_eq h5)

/-! ### Variable cloning and scope deduplication (Exercise 7.31) -/

/-- Exercise 7.31 variable cloning for a single constraint `c`: expands `c` into `M ^ r` copies over
`V × Fin M`, pairing position `i < c.scope.length` with the `i`-th copy index. -/
@[expose] def cloneConstraint {Rel V : Type*} (r M : ℕ) (c : Constraint Rel V) :
    CSP Rel (V × Fin M) :=
  (tupleList (List.finRange M) r).map fun js =>
    ⟨c.rel, c.scope.zipWith Prod.mk js⟩

/-- Exercise 7.31 variable cloning for a CSP instance `F` with maximum arity at most `r`. -/
@[expose] def cloneCSP {Rel V : Type*} (r M : ℕ) (F : CSP Rel V) : CSP Rel (V × Fin M) :=
  F.flatMap (cloneConstraint r M)

/-- Delete all constraints whose scope contains duplicate variables (Exercise 7.31(b)–(c)). -/
@[expose] def dedupScopes {Rel V : Type*} [DecidableEq V] (F : CSP Rel V) : CSP Rel V :=
  F.filter fun c => decide c.scope.Nodup

/-- `cloneConstraint r M c` has exact length `M ^ r`. -/
@[simp] theorem length_cloneConstraint {Rel V : Type*} (r M : ℕ) (c : Constraint Rel V) :
    (cloneConstraint r M c).length = M ^ r := by
  simp [cloneConstraint]

/-- `cloneCSP r M F` has exact length `F.length * M ^ r`. -/
@[simp] theorem length_cloneCSP {Rel V : Type*} (r M : ℕ) (F : CSP Rel V) :
    (cloneCSP r M F).length = F.length * M ^ r := by
  simp [cloneCSP, List.length_flatMap, List.map_const']

/-- Every constraint in `dedupScopes F` has pairwise distinct variables (Exercise 7.31(c)). -/
theorem nodup_of_mem_dedupScopes {Rel V : Type*} [DecidableEq V] {F : CSP Rel V}
    {c : Constraint Rel V} (hc : c ∈ dedupScopes F) : c.scope.Nodup := by
  simpa [dedupScopes] using (List.mem_filter.1 hc).2

/-- `dedupScopes` preserves `WellFormed`. -/
theorem wellFormed_dedupScopes {Rel V : Type*} [DecidableEq V] {arity : Rel → ℕ}
    {F : CSP Rel V} (hF : F.WellFormed arity) : (dedupScopes F).WellFormed arity :=
  fun c hc => hF c (List.mem_filter.1 hc).1

/-- `cloneCSP` preserves `WellFormed` whenever `∀ c ∈ F, c.scope.length ≤ r`. -/
theorem wellFormed_cloneCSP {Rel V : Type*} {arity : Rel → ℕ} {r M : ℕ} {F : CSP Rel V}
    (hF : F.WellFormed arity) (hr : ∀ c ∈ F, c.scope.length ≤ r) :
    (cloneCSP r M F).WellFormed arity := by
  intro c' hc'
  simp only [cloneCSP, cloneConstraint, List.mem_flatMap, List.mem_map] at hc'
  rcases hc' with ⟨c, hcF, js, hjs, rfl⟩
  simp only [List.length_zipWith, length_mem_tupleList hjs, hF c hcF]
  exact Nat.min_eq_left ((hF c hcF) ▸ hr c hcF)

private theorem countP_cloneConstraint_comp_fst {Rel V D : Type*} (sem : Rel → List D → Bool)
    {r M : ℕ} {c : Constraint Rel V} (hr : c.scope.length ≤ r) (σ : V → D) :
    (cloneConstraint r M c).countP (Constraint.eval sem fun p => σ p.1) =
      (if c.eval sem σ then 1 else 0) * M ^ r := by
  rw [cloneConstraint, List.countP_map]
  have hcongr : (tupleList (List.finRange M) r).countP
      (Constraint.eval sem (fun p => σ p.1) ∘ fun js =>
        Constraint.mk c.rel (c.scope.zipWith Prod.mk js)) =
      (tupleList (List.finRange M) r).countP (fun _ => c.eval sem σ) := by
    refine List.countP_congr fun js hjs => ?_
    simp only [Function.comp_def, Constraint.eval]
    have hmap : (c.scope.zipWith Prod.mk js).map (fun p => σ p.1) = c.scope.map σ := by
      refine List.ext_getElem ?_ fun i hi _ => ?_
      · simp [List.length_zipWith, length_mem_tupleList hjs, Nat.min_eq_left hr]
      · simp
    rw [hmap]
  rw [hcongr]
  cases c.eval sem σ <;> simp

/-- Pulling back an assignment `σ : V → D` along `Prod.fst` gives identical satisfaction fraction
on `cloneCSP r M F` (for `0 < M` and `∀ c ∈ F, c.scope.length ≤ r`). -/
theorem satFraction_cloneCSP_comp_fst {Rel V D : Type*} (sem : Rel → List D → Bool)
    {r M : ℕ} (hM : 0 < M) {F : CSP Rel V} (hr : ∀ c ∈ F, c.scope.length ≤ r) (σ : V → D) :
    (cloneCSP r M F).satFraction sem (fun p => σ p.1) = F.satFraction sem σ := by
  by_cases hF : F = []
  · simp [hF, cloneCSP]
  · have hne : cloneCSP r M F ≠ [] := by
      intro h
      have := congrArg List.length h
      simp [length_cloneCSP, List.length_eq_zero_iff.not.2 hF, hM.ne'] at this
    rw [satFraction_of_ne_nil sem _ hne, satFraction_of_ne_nil sem _ hF]
    have hcount : (cloneCSP r M F).countP (Constraint.eval sem fun p => σ p.1) =
        F.countP (Constraint.eval sem σ) * M ^ r := by
      rw [cloneCSP, List.countP_flatMap]
      have hmap : (F.map fun c => (cloneConstraint r M c).countP
            (Constraint.eval sem fun p => σ p.1)) =
          F.map fun c => (if c.eval sem σ then 1 else 0) * M ^ r :=
        List.map_congr_left fun c hc => countP_cloneConstraint_comp_fst sem (hr c hc) σ
      simp only [Function.comp_def]
      rw [hmap, List.sum_map_mul_right]
      congr 1
      clear hmap hne hF hr
      induction F with
      | nil => simp
      | cons c cs ih =>
        simp only [List.map_cons, List.sum_cons, List.countP_cons]
        cases c.eval sem σ <;> simp [ih, add_comm]
    rw [hcount, length_cloneCSP]
    push_cast
    have hMrR : (M : ℝ) ^ r ≠ 0 := by positivity
    field_simp [hMrR]

/-- **Exercise 7.31(a), lower bound:** `Opt(𝒫) ≤ Opt(𝒫')`. -/
theorem optVal_le_optVal_cloneCSP {Rel V D : Type*} [Nonempty (V → D)]
    (sem : Rel → List D → Bool) {r M : ℕ} (hM : 0 < M) {F : CSP Rel V}
    (hr : ∀ c ∈ F, c.scope.length ≤ r) :
    F.optVal sem ≤ (cloneCSP r M F).optVal sem := by
  obtain ⟨σ, hσ⟩ := F.exists_satFraction_eq_optVal sem
  rw [← hσ, ← satFraction_cloneCSP_comp_fst sem hM hr σ]
  exact (cloneCSP r M F).satFraction_le_optVal sem (fun p => σ p.1)

/-- Average sign assigned to variable `v` across its `M` clones `(v, j)`. -/
noncomputable def cloneAvgSign {V : Type*} (M : ℕ) (σ : V × Fin M → Bool) (v : V) : ℝ :=
  (∑ j : Fin M, signVal (σ (v, j))) / M

/-- `cloneAvgSign M σ` takes values in `[-1, 1]`. -/
theorem abs_cloneAvgSign_le_one {V : Type*} (M : ℕ) (σ : V × Fin M → Bool) (v : V) :
    |cloneAvgSign M σ v| ≤ 1 := by
  by_cases hM : M = 0
  · simp [cloneAvgSign, hM]
  · have hMpos : (0 : ℝ) < M := by positivity
    rw [cloneAvgSign, abs_div, abs_of_pos hMpos, div_le_one hMpos]
    calc
      |∑ j : Fin M, signVal (σ (v, j))|
        ≤ ∑ j : Fin M, |signVal (σ (v, j))| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ _j : Fin M, (1 : ℝ) := Finset.sum_congr rfl fun _ _ => abs_signVal _
      _ = M := by simp

private theorem eval_cloneConstraint_eq_sum_fourier {Rel V : Type*}
    (sem : Rel → List Bool → Bool) {r M : ℕ} (hM : 0 < M) {c : Constraint Rel V}
    (hr : c.scope.length ≤ r) (σ : V × Fin M → Bool) {js : List (Fin M)}
    (hjs : js ∈ tupleList (List.finRange M) r) :
    (if Constraint.eval sem σ ⟨c.rel, c.scope.zipWith Prod.mk js⟩ then (1 : ℝ) else 0) =
      ∑ S : Finset (Fin c.scope.length),
        fourierCoeff
          (fun a : Fin c.scope.length → Bool =>
            if sem c.rel (List.ofFn a) then (1 : ℝ) else 0) S *
          ∏ i ∈ S, signVal (σ (c.scope[i], js.getD i.val ⟨0, hM⟩)) := by
  let a : Fin c.scope.length → Bool := fun i => σ (c.scope[i], js.getD i.val ⟨0, hM⟩)
  have heval : Constraint.eval sem σ ⟨c.rel, c.scope.zipWith Prod.mk js⟩ =
      Constraint.eval sem a ⟨c.rel, List.finRange c.scope.length⟩ := by
    simp only [Constraint.eval]
    congr 1
    refine List.ext_getElem ?_ fun i hi _ => ?_
    · simp [List.length_zipWith, length_mem_tupleList hjs, Nat.min_eq_left hr]
    · have hi_c : i < c.scope.length := by
        simpa [List.length_zipWith, length_mem_tupleList hjs, Nat.min_eq_left hr] using hi
      have hi_js : i < js.length := hi_c.trans_le (hr.trans_eq (length_mem_tupleList hjs).symm)
      simp [a, hi_js]
  rw [heval, ← Constraint.satProb_signVal, Constraint.satProb_eq_sum_fourierCoeff]
  have hlen : (List.finRange c.scope.length).length = c.scope.length := List.length_finRange
  refine Finset.sum_equiv (Equiv.finsetCongr (finCongr hlen)) (by simp) fun S _ => ?_
  congr 1
  · have hf : ∀ b : Fin (List.finRange c.scope.length).length → Bool,
        sem c.rel (List.ofFn b) = sem c.rel (List.ofFn (b ∘ (finCongr hlen).symm)) := fun b =>
      congrArg (sem c.rel) (List.ext_getElem (by simp [hlen]) fun i hi _ => by simp)
    rw [fourierCoeff, fourierCoeff, Fintype.expect_eq_sum_div_card,
      Fintype.expect_eq_sum_div_card]
    congr 1
    · refine Fintype.sum_equiv (Equiv.arrowCongr (finCongr hlen) (Equiv.refl Bool)) _ _ fun b => ?_
      rw [hf b]
      simp [chi, Equiv.finsetCongr, Finset.prod_map, Equiv.arrowCongr, Function.comp_def]
    · simp [hlen]
  · simp [Equiv.finsetCongr, Finset.prod_map, a]

private theorem sum_prod_signVal_clone {V : Type*} {k M : ℕ} (hM : 0 < M)
    (σ : V × Fin M → Bool) (scope : Fin k → V) (S : Finset (Fin k)) :
    (∑ g : Fin k → Fin M, ∏ i ∈ S, signVal (σ (scope i, g i))) / (M : ℝ) ^ k =
      ∏ i ∈ S, cloneAvgSign M σ (scope i) := by
  have hsplit : ∀ g : Fin k → Fin M,
      (∏ i ∈ S, signVal (σ (scope i, g i))) =
      ∏ i : Fin k, if i ∈ S then signVal (σ (scope i, g i)) else 1 := fun g => by
    rw [Finset.prod_ite_mem, Finset.univ_inter]
  have hprod : (∑ g : Fin k → Fin M, ∏ i ∈ S, signVal (σ (scope i, g i))) =
      (M : ℝ) ^ (k - #S) * ∏ i ∈ S, ∑ j : Fin M, signVal (σ (scope i, j)) := by
    have hps := (Fintype.prod_sum fun (i : Fin k) (j : Fin M) =>
      if i ∈ S then signVal (σ (scope i, j)) else (1 : ℝ)).symm
    simp_rw [hsplit]
    rw [hps, ← Finset.prod_mul_prod_compl S]
    have hcompl : (∏ i ∈ Sᶜ, ∑ _j : Fin M, if i ∈ S then signVal (σ (scope i, _j)) else (1 : ℝ)) =
        (M : ℝ) ^ (k - #S) := by
      have h1 : ∀ i ∈ Sᶜ, (∑ _j : Fin M,
          if i ∈ S then signVal (σ (scope i, _j)) else (1 : ℝ)) = M := fun i hi => by
        have hni : i ∉ S := Finset.mem_compl.1 hi
        simp [hni]
      rw [Finset.prod_congr rfl h1, Finset.prod_const, Finset.card_compl, Fintype.card_fin]
    have hin : (∏ i ∈ S, ∑ j : Fin M, if i ∈ S then signVal (σ (scope i, j)) else (1 : ℝ)) =
        ∏ i ∈ S, ∑ j : Fin M, signVal (σ (scope i, j)) :=
      Finset.prod_congr rfl fun i hi => by simp [hi]
    rw [hcompl, hin, mul_comm]
  have hcard : #S ≤ k := by simpa [Fintype.card_fin] using Finset.card_le_univ S
  have hMpow : (M : ℝ) ^ k = (M : ℝ) ^ (k - #S) * (M : ℝ) ^ #S := by
    rw [← pow_add, Nat.sub_add_cancel hcard]
  have hMpos : (0 : ℝ) < M := by positivity
  rw [hprod, hMpow, mul_div_mul_left _ _ (by positivity)]
  simp only [cloneAvgSign, Finset.prod_div_distrib, Finset.prod_const]

/-- Average satisfaction of `cloneConstraint r M c` under `σ` equals
`c.satProb sem (cloneAvgSign M σ)`. -/
theorem sum_eval_cloneConstraint_eq_satProb {Rel V : Type*} (sem : Rel → List Bool → Bool)
    {r M : ℕ} (hM : 0 < M) {c : Constraint Rel V} (hr : c.scope.length ≤ r)
    (σ : V × Fin M → Bool) :
    ((cloneConstraint r M c).countP (Constraint.eval sem σ) : ℝ) / (M : ℝ) ^ r =
      c.satProb sem (cloneAvgSign M σ) := by
  have hcount : ((cloneConstraint r M c).countP (Constraint.eval sem σ) : ℝ) =
      ((tupleList (List.finRange M) r).map fun js =>
        if Constraint.eval sem σ ⟨c.rel, c.scope.zipWith Prod.mk js⟩ then (1 : ℝ) else 0).sum := by
    rw [cloneConstraint, List.countP_map]
    simp only [Function.comp_def]
    induction (tupleList (List.finRange M) r) with
    | nil => simp
    | cons js t ih =>
      simp only [List.countP_cons, List.map_cons, List.sum_cons]
      cases Constraint.eval sem σ ⟨c.rel, c.scope.zipWith Prod.mk js⟩ <;> simp [ih, add_comm]
  rw [hcount, List.map_congr_left fun js hjs => eval_cloneConstraint_eq_sum_fourier sem hM hr σ hjs]
  rw [sum_map_tupleList_finRange hM hr (f := fun g : Fin c.scope.length → Fin M =>
      ∑ S : Finset (Fin c.scope.length),
        fourierCoeff
          (fun a : Fin c.scope.length → Bool =>
            if sem c.rel (List.ofFn a) then (1 : ℝ) else 0) S *
          ∏ i ∈ S, signVal (σ (c.scope[i], g i))),
    Constraint.satProb_eq_sum_fourierCoeff]
  have hMpos : (0 : ℝ) < M := by positivity
  have hMr_eq : (M : ℝ) ^ r = (M : ℝ) ^ (r - c.scope.length) * (M : ℝ) ^ c.scope.length := by
    rw [← pow_add, Nat.sub_add_cancel hr]
  rw [Finset.sum_comm, hMr_eq, mul_div_mul_left _ _ (by positivity), Finset.sum_div]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [← Finset.mul_sum, mul_div_assoc]
  exact congrArg _ (sum_prod_signVal_clone hM σ (fun i => c.scope[i]) S)

/-- **Exact randomized-assignment value identity for `cloneCSP`:**
`(cloneCSP r M F).satFraction sem σ = F.expectedSatFraction sem (cloneAvgSign M σ)`. -/
theorem satFraction_cloneCSP_eq_expectedSatFraction {Rel V : Type*}
    (sem : Rel → List Bool → Bool) {r M : ℕ} (hM : 0 < M) {F : CSP Rel V}
    (hr : ∀ c ∈ F, c.scope.length ≤ r) (σ : V × Fin M → Bool) :
    (cloneCSP r M F).satFraction sem σ = F.expectedSatFraction sem (cloneAvgSign M σ) := by
  by_cases hF : F = []
  · simp [hF, cloneCSP]
  · have hne : cloneCSP r M F ≠ [] := by
      intro h
      have := congrArg List.length h
      simp [length_cloneCSP, List.length_eq_zero_iff.not.2 hF, hM.ne'] at this
    rw [satFraction_of_ne_nil sem σ hne, expectedSatFraction_of_ne_nil sem _ hF]
    rw [length_cloneCSP, Nat.cast_mul, Nat.cast_pow, div_mul_eq_div_div_swap]
    congr 1
    rw [cloneCSP, List.countP_flatMap, Nat.cast_list_sum, List.map_map, ← sum_map_div_const]
    congr 1
    refine List.map_congr_left fun c hc => ?_
    exact sum_eval_cloneConstraint_eq_satProb sem hM (hr c hc) σ

/-- **Exercise 7.31(a) on distinct-scope instances:** whenever every constraint of `F` already has
distinct variables, cloning preserves the optimum exactly (`Opt(𝒫') = Opt(𝒫)`). -/
theorem optVal_cloneCSP_eq_of_nodup {Rel V : Type*} (sem : Rel → List Bool → Bool)
    {r M : ℕ} (hM : 0 < M) {F : CSP Rel V} (hr : ∀ c ∈ F, c.scope.length ≤ r)
    (hnd : ∀ c ∈ F, c.scope.Nodup) :
    (cloneCSP r M F).optVal sem = F.optVal sem := by
  refine le_antisymm ?_ (optVal_le_optVal_cloneCSP sem hM hr)
  rw [optVal_le_iff]
  intro σ
  rw [satFraction_cloneCSP_eq_expectedSatFraction sem hM hr σ]
  exact expectedSatFraction_le_optVal sem (abs_cloneAvgSign_le_one M σ) hnd

private theorem sum_fin_two_bool {β : Type*} [AddCommMonoid β] (f : (Fin 2 → Bool) → β) :
    ∑ a : Fin 2 → Bool, f a =
      f ![false, false] + f ![false, true] + f ![true, false] + f ![true, true] := by
  have h := Fintype.sum_equiv (finTwoArrowEquiv Bool) f (fun p => f ![p.1, p.2]) (fun a => by
    congr 1; funext i; fin_cases i <;> rfl)
  rw [h, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  ac_rfl

/-- **Source correction for Exercise 7.31(a):** when `F` has repeated variables in a scope,
`Opt(𝒫) = Opt(𝒫')` fails in general. On the single-constraint `≠` instance `[(0, 0)]`,
`Opt(𝒫) = 0` whereas `Opt(𝒫') = 1 / 2` at `M = 2`. -/
theorem exists_optVal_lt_optVal_cloneCSP :
    let neqSem : Unit → List Bool → Bool := fun _ bs =>
      match bs with | [a, b] => a != b | _ => false
    let F : CSP Unit ℕ := [⟨(), [0, 0]⟩]
    F.optVal neqSem = 0 ∧ (cloneCSP 2 2 F).optVal neqSem = 1 / 2 := by
  intro neqSem F
  let c0 : Constraint Unit ℕ := ⟨(), [0, 0]⟩
  have hsatProb : ∀ g : ℕ → ℝ, c0.satProb neqSem g = (1 - g 0 ^ 2) / 2 := fun g => by
    rw [Constraint.satProb_def]
    have hcongr : (∑ a : Fin c0.scope.length → Bool,
        meanWeight (fun i => g c0.scope[i]) a *
          if neqSem () (List.ofFn a) then 1 else 0) =
        ∑ a : Fin 2 → Bool, meanWeight (fun _ : Fin 2 => g 0) a *
          if neqSem () (List.ofFn a) then 1 else 0 :=
      Finset.sum_congr rfl fun a _ => by
        congr 2; funext i; fin_cases i <;> rfl
    rw [hcongr, sum_fin_two_bool]
    simp only [meanWeight_def, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, List.ofFn_succ, List.ofFn_zero, neqSem, signVal,
      Fin.succ_zero_eq_one, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, mul_zero, zero_add,
      add_zero, Bool.bne_true, Bool.not_false, mul_one, Bool.bne_false]
    ring
  constructor
  · refine le_antisymm ?_ (F.optVal_mem_Icc neqSem).1
    rw [optVal_le_iff]
    intro σ
    rw [satFraction_of_ne_nil neqSem σ (by simp [F])]
    simp [F, Constraint.eval, neqSem]
  · refine le_antisymm ?_ ?_
    · rw [optVal_le_iff]
      intro σ
      rw [satFraction_cloneCSP_eq_expectedSatFraction neqSem (by omega) (by simp [F]) σ,
        expectedSatFraction_of_ne_nil neqSem _ (by simp [F])]
      have h1 : ([c0].map (Constraint.satProb neqSem (cloneAvgSign 2 σ))).sum /
          ([c0].length : ℝ) = (1 - cloneAvgSign 2 σ 0 ^ 2) / 2 := by
        simp [hsatProb]
      change ([c0].map (Constraint.satProb neqSem (cloneAvgSign 2 σ))).sum /
        ([c0].length : ℝ) ≤ 1 / 2
      rw [h1]
      nlinarith [sq_nonneg (cloneAvgSign 2 σ 0)]
    · let σ₀ : ℕ × Fin 2 → Bool := fun p => decide (p.2.val = 1)
      have havg : cloneAvgSign 2 σ₀ 0 = 0 := by
        simp [cloneAvgSign, σ₀, Fin.sum_univ_two, signVal]
      calc
        (1 / 2 : ℝ) = (cloneCSP 2 2 F).satFraction neqSem σ₀ := by
          rw [satFraction_cloneCSP_eq_expectedSatFraction neqSem (by omega) (by simp [F]) σ₀,
            expectedSatFraction_of_ne_nil neqSem _ (by simp [F])]
          change 1 / 2 = ([c0].map (Constraint.satProb neqSem (cloneAvgSign 2 σ₀))).sum /
            ([c0].length : ℝ)
          simp [hsatProb, havg]
        _ ≤ (cloneCSP 2 2 F).optVal neqSem :=
          (cloneCSP 2 2 F).satFraction_le_optVal neqSem σ₀

/-! ### Deletion stability and Exercise 7.31(b) -/

/-- Deleting a fraction `D / N` of constraints from a CSP changes every assignment's satisfaction
fraction by at most `D / N` (whenever at least one constraint survives). -/
theorem abs_satFraction_filter_sub_le {Rel V D : Type*} (sem : Rel → List D → Bool)
    (F : CSP Rel V) (p : Constraint Rel V → Bool) (hfilt : F.filter p ≠ []) (σ : V → D) :
    |CSP.satFraction sem σ (F.filter p) - F.satFraction sem σ| ≤
      (F.countP (fun c => !p c) : ℝ) / F.length := by
  have hF : F ≠ [] := fun h => hfilt (by simp [h])
  rw [satFraction_of_ne_nil sem σ hfilt, satFraction_of_ne_nil sem σ hF]
  set N : ℝ := (F.length : ℝ)
  set N' : ℝ := ((F.filter p).length : ℝ)
  set S : ℝ := (F.countP (Constraint.eval sem σ) : ℝ)
  set S' : ℝ := ((F.filter p).countP (Constraint.eval sem σ) : ℝ)
  set B : ℝ := (F.countP (fun c => !p c) : ℝ)
  have hNpos : 0 < N := Nat.cast_pos.2 (List.length_pos_of_ne_nil hF)
  have hN'pos : 0 < N' := Nat.cast_pos.2 (List.length_pos_of_ne_nil hfilt)
  have hN_eq : N' + B = N := by
    have hnat : ∀ l : CSP Rel V,
        (l.filter p).length + l.countP (fun c => !p c) = l.length := fun l => by
      rw [← List.countP_eq_length_filter]
      induction l with
      | nil => simp
      | cons c cs ih =>
        simp only [List.countP_cons, List.length_cons]
        cases p c <;> simp <;> omega
    simpa [N', B, N] using congrArg (Nat.cast (R := ℝ)) (hnat F)
  have hS'_le_S : S' ≤ S :=
    Nat.cast_le.2 (List.Sublist.countP_le List.filter_sublist)
  have hS'_le_N' : S' ≤ N' :=
    Nat.cast_le.2 (List.countP_le_length (l := F.filter p))
  have hS_sub_le_B : S - S' ≤ B := by
    have hnat : ∀ l : CSP Rel V, l.countP (Constraint.eval sem σ) ≤
        (l.filter p).countP (Constraint.eval sem σ) + l.countP (fun c => !p c) := fun l => by
      induction l with
      | nil => simp
      | cons c cs ih =>
        simp only [List.filter_cons, List.countP_cons]
        cases hp : p c <;> cases he : Constraint.eval sem σ c <;>
          simp only [List.countP_cons, he, Bool.not_true, Bool.not_false, ↓reduceIte,
            Bool.false_eq_true] <;> omega
    have hR : S ≤ S' + B := by
      simpa [S, S', B] using Nat.cast_le (α := ℝ).2 (hnat F)
    linarith
  have hBnonneg : 0 ≤ B := Nat.cast_nonneg _
  have hS'nonneg : 0 ≤ S' := Nat.cast_nonneg _
  rw [abs_sub_le_iff]
  constructor
  · have h1 : S' / N' - S / N ≤ S' / N' - S' / N :=
      sub_le_sub_left (div_le_div_of_nonneg_right hS'_le_S hNpos.le) _
    have h2 : S' / N' - S' / N = (S' / N') * (B / N) := by
      have hB_eq : B = N - N' := by linarith
      rw [hB_eq]
      field_simp [hNpos.ne', hN'pos.ne']
    have h3 : (S' / N') * (B / N) ≤ 1 * (B / N) :=
      mul_le_mul_of_nonneg_right ((div_le_one hN'pos).2 hS'_le_N') (div_nonneg hBnonneg hNpos.le)
    linarith
  · have h1 : S' / N ≤ S' / N' := div_le_div_of_nonneg_left hS'nonneg hN'pos (by linarith)
    have h2 : S / N - S' / N = (S - S') / N := by ring
    have h3 : (S - S') / N ≤ B / N := div_le_div_of_nonneg_right hS_sub_le_B hNpos.le
    linarith

/-- Deleting a fraction `D / N` of constraints from a CSP changes `optVal` by at most `D / N`
(whenever at least one constraint survives). -/
theorem abs_optVal_filter_sub_le {Rel V D : Type*} [Nonempty (V → D)]
    (sem : Rel → List D → Bool) (F : CSP Rel V) (p : Constraint Rel V → Bool)
    (hfilt : F.filter p ≠ []) :
    |CSP.optVal sem (F.filter p) - F.optVal sem| ≤
      (F.countP (fun c => !p c) : ℝ) / F.length := by
  rw [abs_sub_le_iff]
  constructor
  · obtain ⟨σ, hσ⟩ := CSP.exists_satFraction_eq_optVal sem (F.filter p)
    have h := (abs_sub_le_iff.1 (abs_satFraction_filter_sub_le sem F p hfilt σ)).1
    linarith [F.satFraction_le_optVal sem σ]
  · obtain ⟨σ, hσ⟩ := F.exists_satFraction_eq_optVal sem
    have h := (abs_sub_le_iff.1 (abs_satFraction_filter_sub_le sem F p hfilt σ)).2
    linarith [CSP.satFraction_le_optVal sem σ (F.filter p)]

/-- Every `cloneConstraint r M c` has at least one `Nodup`-scope constraint whenever `r ≤ M`. -/
theorem dedupScopes_cloneConstraint_ne_nil {Rel V : Type*} [DecidableEq V] {r M : ℕ}
    (hrM : r ≤ M) (c : Constraint Rel V) :
    dedupScopes (cloneConstraint r M c) ≠ [] := by
  let js : List (Fin M) := List.ofFn fun i : Fin r => ⟨i.val, i.isLt.trans_le hrM⟩
  have hmem : js ∈ tupleList (List.finRange M) r := by
    rw [mem_tupleList_iff]
    exact ⟨by simp [js], fun _ _ => List.mem_finRange _⟩
  have hnodup : (c.scope.zipWith Prod.mk js).Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro i j hij
    have hi : i.val < js.length := (Nat.lt_min.1 (by simpa [List.length_zipWith] using i.isLt)).2
    have hj : j.val < js.length := (Nat.lt_min.1 (by simpa [List.length_zipWith] using j.isLt)).2
    have h2 : js[i.val]'hi = js[j.val]'hj := by
      have := congrArg Prod.snd hij
      simpa using this
    ext
    simpa [js] using congrArg Fin.val h2
  intro hnil
  have hc : (⟨c.rel, c.scope.zipWith Prod.mk js⟩ : Constraint Rel (V × Fin M)) ∈
      dedupScopes (cloneConstraint r M c) := by
    simp only [dedupScopes, cloneConstraint, List.mem_filter, List.mem_map, decide_eq_true_eq]
    exact ⟨⟨js, hmem, rfl⟩, hnodup⟩
  simp [hnil] at hc

/-- Count of duplicate-scope constraints inside `cloneConstraint r M c`. -/
theorem two_mul_countP_not_nodup_cloneConstraint_le {Rel V : Type*} [DecidableEq V]
    (r M : ℕ) (c : Constraint Rel V) :
    2 * (cloneConstraint r M c).countP (fun c' => !decide c'.scope.Nodup) ≤
      r * (r - 1) * M ^ (r - 1) := by
  have hle : (cloneConstraint r M c).countP (fun c' => !decide c'.scope.Nodup) ≤
      (tupleList (List.finRange M) r).countP (fun js => !decide js.Nodup) := by
    rw [cloneConstraint, List.countP_map]
    refine List.countP_mono_left fun js _ hnot => ?_
    simp only [Function.comp_def, Bool.not_eq_true', decide_eq_false_iff_not] at hnot ⊢
    intro hjs_nd
    apply hnot
    rw [List.nodup_iff_injective_getElem] at hjs_nd ⊢
    intro i j hij
    have hi : i.val < js.length := (Nat.lt_min.1 (by simpa [List.length_zipWith] using i.isLt)).2
    have hj : j.val < js.length := (Nat.lt_min.1 (by simpa [List.length_zipWith] using j.isLt)).2
    have h2 : js[i.val]'hi = js[j.val]'hj := by
      have := congrArg Prod.snd hij; simpa using this
    have heq : (⟨i.val, hi⟩ : Fin js.length) = ⟨j.val, hj⟩ := hjs_nd h2
    exact Fin.ext (congrArg (Fin.val (n := js.length)) heq)
  exact (Nat.mul_le_mul_left 2 hle).trans (two_mul_countP_not_nodup_tupleList_le M r)

/-- **Exercise 7.31(b), sharp birthday bound:** deleting duplicate-scope constraints from
`cloneCSP r M F` changes `optVal` by at most `r * (r - 1) / (2 * M)`. -/
theorem abs_optVal_dedupScopes_cloneCSP_sub_le_half {Rel V : Type*} [DecidableEq V]
    (sem : Rel → List Bool → Bool) {r M : ℕ} (hM : 0 < M) (hrM : r ≤ M) (F : CSP Rel V) :
    |(dedupScopes (cloneCSP r M F)).optVal sem - (cloneCSP r M F).optVal sem| ≤
      (r : ℝ) * ((r - 1 : ℕ) : ℝ) / (2 * M) := by
  by_cases hF : F = []
  · subst hF
    have h0 : |(dedupScopes (cloneCSP r M ([] : CSP Rel V))).optVal sem -
        (cloneCSP r M ([] : CSP Rel V)).optVal sem| = 0 := by
      simp [cloneCSP, dedupScopes]
    rw [h0]
    positivity
  · have hfilt : dedupScopes (cloneCSP r M F) ≠ [] := by
      obtain ⟨c, cs, rfl⟩ := List.exists_cons_of_ne_nil hF
      intro hnil
      apply dedupScopes_cloneConstraint_ne_nil hrM c
      have : dedupScopes (cloneConstraint r M c) ++ dedupScopes (cloneCSP r M cs) = [] := by
        simpa [cloneCSP, dedupScopes, List.filter_append] using hnil
      exact (List.append_eq_nil_iff.1 this).1
    refine (abs_optVal_filter_sub_le sem (cloneCSP r M F) _ hfilt).trans ?_
    have hcount : 2 * (cloneCSP r M F).countP (fun c' => !decide c'.scope.Nodup) ≤
        F.length * (r * (r - 1) * M ^ (r - 1)) := by
      rw [cloneCSP, List.countP_flatMap, ← List.sum_map_mul_left]
      calc
        _ ≤ (F.map fun _ => r * (r - 1) * M ^ (r - 1)).sum :=
          List.sum_le_sum fun c _ => two_mul_countP_not_nodup_cloneConstraint_le r M c
        _ = _ := by simp [List.map_const']
    have hcountR : (2 : ℝ) * ((cloneCSP r M F).countP (fun c' => !decide c'.scope.Nodup) : ℝ) ≤
        (F.length : ℝ) * ((r : ℝ) * ((r - 1 : ℕ) : ℝ) * (M : ℝ) ^ (r - 1)) := by
      exact_mod_cast hcount
    have hFpos : (0 : ℝ) < F.length := Nat.cast_pos.2 (List.length_pos_of_ne_nil hF)
    have hMpos : (0 : ℝ) < M := by positivity
    rw [length_cloneCSP, Nat.cast_mul, Nat.cast_pow,
      div_le_div_iff₀ (by positivity) (by positivity)]
    cases r with
    | zero =>
      simp only [Nat.cast_zero, zero_mul, mul_zero] at hcountR ⊢
      nlinarith
    | succ r =>
      have hpow : (M : ℝ) ^ (r + 1) = (M : ℝ) ^ r * M := by rw [pow_succ]
      simp only [Nat.add_sub_cancel] at hcountR ⊢
      rw [hpow]
      nlinarith

/-- **Exercise 7.31(b):** deleting duplicate-scope constraints from `cloneCSP r M F` changes
`optVal` by at most `r ^ 2 / M` [O'Donnell, Exercise 7.31(b), p. 203][ODonnell2014]. -/
theorem abs_optVal_dedupScopes_cloneCSP_sub_le {Rel V : Type*} [DecidableEq V]
    (sem : Rel → List Bool → Bool) {r M : ℕ} (hM : 0 < M) (hrM : r ≤ M) (F : CSP Rel V) :
    |(dedupScopes (cloneCSP r M F)).optVal sem - (cloneCSP r M F).optVal sem| ≤
      (r : ℝ) ^ 2 / M := by
  refine (abs_optVal_dedupScopes_cloneCSP_sub_le_half sem hM hrM F).trans ?_
  have hMpos : (0 : ℝ) < M := by positivity
  have hr1 : ((r - 1 : ℕ) : ℝ) ≤ r := by exact_mod_cast Nat.sub_le r 1
  have hr2 : (r : ℝ) * ((r - 1 : ℕ) : ℝ) ≤ (r : ℝ) ^ 2 := by
    nlinarith [Nat.cast_nonneg (α := ℝ) r]
  rw [div_le_div_iff₀ (by positivity) hMpos]
  nlinarith [sq_nonneg (r : ℝ)]

end Cslib.Logic.PL.CSP
