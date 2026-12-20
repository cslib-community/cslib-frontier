/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.ListOutput
public import CslibFrontier.Foundations.BooleanAnalysis.Fourier
public import CslibFrontier.Foundations.Data.BitString.Basic
public import Mathlib.GroupTheory.Perm.Basic
import CslibFrontier.Algorithms.WordRAM.CountingSort
import CslibFrontier.Algorithms.WordRAM.Yates
import CslibFrontier.Computability.WordRAM.Realization.ForRange
import CslibFrontier.Computability.WordRAM.Realization.ForRangeFold
import CslibFrontier.Computability.WordRAM.Realization.Program.Standard
import CslibFrontier.Tactic.Fits
import CslibFrontier.Tactic.Realize
import CslibFrontier.Tactic.UpdateSimp
import CslibFrontier.Tactic.ValidProg
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fast Fourier-Lexicographic Canonical Form on the Word RAM

Checked standard-basis word-RAM (`Cslib.WordRAM.Basis.standard`) implementation of O'Donnell's
`Õ(2^n)` canonical-form algorithm for Boolean functions with pairwise distinct degree-1 Fourier
coefficients [O'Donnell, Exercise 1.30(d)][ODonnell2014], running in `O((n + 1) · 2^n)`
instructions.

When `f : BitString n → Bool` has pairwise distinct degree-1 Fourier coefficients
`f̂({0}), …, f̂({n - 1})`, for positive arity `n > 0` step 1 of O'Donnell's iterative lexicographic
canonicalization already leaves a unique surviving coordinate permutation `π ∈ Equiv.Perm (Fin n)`
— the unique permutation maximizing `((f^π)^({0}), …, (f^π)^({n - 1}))` lexicographically,
equivalently placing the degree-1 Fourier coefficients of `f^π(x) = f(x ∘ π)` in strictly
decreasing order — so `P_1 = {π} = P_n` and `can(f) = f^π` (at `n = 0`, `Equiv.Perm (Fin 0)` is
already the singleton `{1}` and `can(f) = f`).

The algorithm operates on the flat truth-table input `I.encode = I.n :: truthTable I.f` (defined
on every Boolean-function instance `I`, with `I.DistinctDeg1` as a precondition of correctness)
in three unsigned passes without signed integers, floats, or bitwise primitives:

1. **Degree-1 agreement counts (`O(n · 2^n)`):** For each coordinate `i = 0, …, n - 1` with
   `step = 2^i`, scan all `k < 2^n`, test bit `i` via `(k / step) % 2`, and accumulate
   `agreeCount f i = #{x | f x = x i}`. Since
   `f̂({i}) = 1 - 2 · hammingDist f (parityOn {i}) / 2^n` and
   `2^n - agreeCount f i = hammingDist f (parityOn {i})`, sorting
   `(2^n - agreeCount f i, 2^i)` by ascending key orders coordinates by strictly decreasing
   `f̂({i})`.
2. **Stable linear counting sort (`O(2^n + n)`):** Call `CountingSort.countingSortProg` on the `n`
   stride-2 records with key range `2^n + 1`, placing `weight[j] = 2^(π⁻¹(j))` at word `2 * j + 1`
   of the sorted block (here `π⁻¹` maps sorted output coordinates back to original coordinates).
3. **Truth-table permutation (`O(n · 2^n)`):** For each `x < 2^n`, decompose `x` in binary via
   `t % 2` and `t / 2` to assemble `y = ∑_j (bit_j(x) · weight[j]) = equivFin n (x ∘ π)`, and write
   `out[1 + x] := in[y]`.

The word-size predicate `I.FitsWidth w` is `8 * (2^n + n + 16) < 2^w`: `O(n + 1)` bits suffice
(for example `w = n + 8` always fits), and all larger widths are admitted.

## Main definitions

* `Cslib.Algorithms.WordRAM.CanonicalForm.truthTable`: `0`/`1`-encoded truth table of a Boolean
  function in `BitString.equivFin` order.
* `Cslib.Algorithms.WordRAM.CanonicalForm.Instance`: general Boolean function instance `(n, f)`,
  with unconditional `encode`, `wordBound`, `FitsWidth`, precondition `DistinctDeg1`, and
  `canonicalPerm`, `canonicalFun`, `canonicalTable`.

## Main results

* `Cslib.Algorithms.WordRAM.CanonicalForm.existsUnique_max_deg1_perm`: uniqueness of the
  lexicographic maximizer of the degree-1 Fourier profile under distinct degree-1 coefficients.
* `Cslib.Algorithms.WordRAM.CanonicalForm.Instance.canonicalFun_eq_of_perm`: permutation-isomorphic
  functions with distinct degree-1 Fourier coefficients share the same canonical function.
* `Cslib.Algorithms.WordRAM.CanonicalForm.exists_canonicalForm_program`: uniform width-blind
  deterministic standard-basis Word-RAM program (`Program .standard r`, `¬prog.ReadsWidth`,
  `prog.IsRandFree`) computing `I.canonicalTable` on input `I.encode` in
  `C * ((I.n + 1) * 2 ^ I.n)` instructions (`Program.ComputesListInTime`) for every instance with
  `I.DistinctDeg1` at every width `w` satisfying `I.FitsWidth w`.

## References

* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014], Exercise 1.30(d)
-/

namespace Cslib.Algorithms.WordRAM.CanonicalForm

open Cslib.Algorithms.WordRAM
open Cslib.Algorithms.WordRAM.Yates
open Cslib.BitString
open Cslib.DataStructure
open Cslib.WordRAM
open Cslib.WordRAM.Realization
open Finset

/-! ## Truth tables, degree-1 counts, and canonical-form uniqueness -/

public section

/-- `0`/`1`-encoded truth table of `f : BitString n → Bool` in `BitString.equivFin` order:
entry `k < 2^n` is `1` if `f ((BitString.equivFin n).symm k) = true` and `0` otherwise. -/
def truthTable {n : ℕ} (f : BitString n → Bool) : List ℕ :=
  List.ofFn fun k : Fin (2 ^ n) => if f ((BitString.equivFin n).symm k) then 1 else 0

/-- Evaluation formula for `truthTable`. -/
theorem truthTable_eq_ofFn {n : ℕ} (f : BitString n → Bool) :
    truthTable f =
      List.ofFn fun k : Fin (2 ^ n) => if f ((BitString.equivFin n).symm k) then 1 else 0 := by
  rfl

@[simp] theorem length_truthTable {n : ℕ} (f : BitString n → Bool) :
    (truthTable f).length = 2 ^ n := by
  simp [truthTable]

end

private def agreeCount {n : ℕ} (f : BitString n → Bool) (i : Fin n) : ℕ :=
  #{x : BitString n | f x = x i}

private theorem agreeCount_le {n : ℕ} (f : BitString n → Bool) (i : Fin n) :
    agreeCount f i ≤ 2 ^ n := by
  have h := Finset.card_le_univ (univ.filter fun x : BitString n => f x = x i)
  simpa [agreeCount] using h

private theorem agreeCount_add_hammingDist {n : ℕ} (f : BitString n → Bool) (i : Fin n) :
    agreeCount f i + hammingDist f (parityOn {i}) = 2 ^ n := by
  have h := Finset.card_filter_add_card_filter_not
    (s := (univ : Finset (BitString n))) (p := fun x : BitString n => f x = x i)
  have hham : hammingDist f (parityOn {i}) = #{x : BitString n | ¬f x = x i} := by
    simp [hammingDist, parityOn_singleton]
  simp only [card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at h
  rw [agreeCount, hham]
  exact h

private theorem sub_agreeCount_eq_hammingDist {n : ℕ} (f : BitString n → Bool) (i : Fin n) :
    2 ^ n - agreeCount f i = hammingDist f (parityOn {i}) := by
  have := agreeCount_add_hammingDist f i
  omega

private theorem fourierCoeff_signVal_singleton_eq {n : ℕ} (f : BitString n → Bool) (i : Fin n) :
    fourierCoeff (fun x => signVal (f x)) {i} =
      1 - 2 * (hammingDist f (parityOn {i}) : ℝ) / (2 : ℝ) ^ n := by
  simpa [Fintype.card_fin] using fourierCoeff_signVal f {i}

private theorem fourierCoeff_signVal_singleton_lt_iff {n : ℕ} (f : BitString n → Bool)
    (i j : Fin n) :
    fourierCoeff (fun x => signVal (f x)) {i} < fourierCoeff (fun x => signVal (f x)) {j} ↔
      hammingDist f (parityOn {j}) < hammingDist f (parityOn {i}) := by
  rw [fourierCoeff_signVal_singleton_eq, fourierCoeff_signVal_singleton_eq]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  constructor <;> intro h
  · have hdiv : (2 : ℝ) * hammingDist f (parityOn {j}) / 2 ^ n <
        2 * hammingDist f (parityOn {i}) / 2 ^ n := by linarith
    rw [div_lt_div_iff_of_pos_right hpos] at hdiv
    exact_mod_cast (by linarith :
      (hammingDist f (parityOn {j}) : ℝ) < hammingDist f (parityOn {i}))
  · have hcast : (hammingDist f (parityOn {j}) : ℝ) < hammingDist f (parityOn {i}) := by
      exact_mod_cast h
    have hdiv : (2 : ℝ) * hammingDist f (parityOn {j}) / 2 ^ n <
        2 * hammingDist f (parityOn {i}) / 2 ^ n :=
      (div_lt_div_iff_of_pos_right hpos).mpr (by linarith)
    linarith

private theorem fourierCoeff_signVal_perm_singleton {n : ℕ} (f : BitString n → Bool)
    (π : Equiv.Perm (Fin n)) (j : Fin n) :
    fourierCoeff (fun x => signVal (f (x ∘ π))) {j} =
      fourierCoeff (fun x => signVal (f x)) {π.symm j} := by
  simpa [Function.comp_def] using
    fourierCoeff_comp_arrowCongr π.symm (fun x : BitString n => signVal (f x)) {j}

private theorem list_ofFn_lt_of_first_diff {n : ℕ} {a b : Fin n → ℝ}
    {j₀ : Fin n} (hpre : ∀ j : Fin n, j < j₀ → a j = b j) (hlt : a j₀ < b j₀) :
    List.ofFn a < List.ofFn b :=
  List.lt_iff_exists.mpr <| Or.inr
    ⟨j₀.val, by simp, by simp,
      fun j hj => by simpa using hpre ⟨j, by omega⟩ hj,
      by simpa using hlt⟩

private theorem strictAnti_lex_max {n : ℕ} (f : BitString n → Bool)
    {π : Equiv.Perm (Fin n)}
    (hanti : StrictAnti fun j : Fin n => fourierCoeff (fun x => signVal (f (x ∘ π))) {j})
    (σ : Equiv.Perm (Fin n)) (hne : σ ≠ π) :
    List.ofFn (fun j : Fin n => fourierCoeff (fun x => signVal (f (x ∘ σ))) {j}) <
      List.ofFn (fun j : Fin n => fourierCoeff (fun x => signVal (f (x ∘ π))) {j}) := by
  have hex : ∃ k : ℕ, ∃ hk : k < n, σ.symm ⟨k, hk⟩ ≠ π.symm ⟨k, hk⟩ := by
    by_contra h
    push Not at h
    exact hne (Equiv.symm_bijective.injective (Equiv.ext fun j => h j.val j.isLt))
  classical
  let k₀ := Nat.find hex
  obtain ⟨hk₀, hne₀⟩ := Nat.find_spec hex
  let j₀ : Fin n := ⟨k₀, hk₀⟩
  have hpre : ∀ j : Fin n, j < j₀ → σ.symm j = π.symm j := by
    intro j hj
    by_contra hne_j
    exact Nat.find_min hex (show j.val < k₀ from hj) ⟨j.isLt, hne_j⟩
  let m : Fin n := π (σ.symm j₀)
  have hm_ne : m ≠ j₀ := fun hm => hne₀ (by simpa [m] using congrArg π.symm hm)
  have hm_not_lt : ¬m < j₀ := fun hlt => by
    have h1 := hpre m hlt
    have h2 : π.symm m = σ.symm j₀ := π.symm_apply_apply _
    rw [h2] at h1
    exact hm_ne (σ.symm.injective h1)
  have hjm : j₀ < m := lt_of_le_of_ne (not_lt.mp hm_not_lt) hm_ne.symm
  have hlt_coeff : fourierCoeff (fun x => signVal (f (x ∘ σ))) {j₀} <
      fourierCoeff (fun x => signVal (f (x ∘ π))) {j₀} := by
    have hstep : fourierCoeff (fun x => signVal (f (x ∘ π))) {m} <
        fourierCoeff (fun x => signVal (f (x ∘ π))) {j₀} := hanti hjm
    rw [fourierCoeff_signVal_perm_singleton, fourierCoeff_signVal_perm_singleton] at hstep ⊢
    simpa [m] using hstep
  exact list_ofFn_lt_of_first_diff
    (fun j hj => by
      rw [fourierCoeff_signVal_perm_singleton, fourierCoeff_signVal_perm_singleton, hpre j hj])
    hlt_coeff

public section

/-- A Boolean function on `BitString n` [O'Donnell, Exercise 1.30(d)][ODonnell2014]. The flat
encoding `encode` and width envelope `FitsWidth` depend only on `(n, f)`; distinctness of degree-1
Fourier coefficients (`Instance.DistinctDeg1`) is a precondition of the canonical-form theorems. -/
structure Instance where
  /-- Number of coordinates `n`. -/
  n : ℕ
  /-- Boolean function `f : BitString n → Bool`. -/
  f : BitString n → Bool

namespace Instance

/-- Pairwise distinctness of the degree-1 Fourier coefficients `f̂({0}), …, f̂({n - 1})`. -/
@[expose] def DistinctDeg1 (I : Instance) : Prop :=
  Function.Injective fun i : Fin I.n => fourierCoeff (fun x => signVal (I.f x)) {i}

/-- Flat Word-RAM input `I.n :: truthTable I.f`. -/
@[expose] def encode (I : Instance) : List ℕ :=
  I.n :: truthTable I.f

/-- Word-size envelope covering indices, addresses, counts, powers of 2, and counting-sort buffers.
`Fits w I.wordBound` is `8 * (2^n + n + 16) < 2^w`: `O(n + 1)` bits suffice (for example
`w = n + 8` always fits), and every larger width is admitted. -/
@[expose] def wordBound (I : Instance) : ℕ :=
  8 * (2 ^ I.n + I.n + 16)

/-- Width admissibility predicate for `Instance`: `8 * (2^n + n + 16) < 2^w`, admitting all
widths `w` large enough for `I.wordBound` (`O(n + 1)` bits suffice). -/
abbrev FitsWidth (I : Instance) (w : ℕ) : Prop :=
  Fits w I.wordBound

@[simp] theorem length_encode (I : Instance) : I.encode.length = 2 ^ I.n + 1 := by
  simp [encode]

/-- Every width satisfying `I.FitsWidth w` admits the flat input `I.encode`. -/
theorem inputFits (I : Instance) {w : ℕ} (hfit : I.FitsWidth w) : InputFits w I.encode := by
  have hpow2 : 1 ≤ 2 ^ I.n := Nat.one_le_two_pow
  unfold FitsWidth wordBound at hfit
  refine ⟨by simp only [length_encode]; fits, ?_⟩
  intro x hx
  simp only [encode, List.mem_cons, truthTable, List.mem_ofFn] at hx
  rcases hx with rfl | ⟨k, rfl⟩
  · fits
  · split_ifs <;> fits

/-- Coordinate permutation sorting the degree-1 Fourier coefficients of `I.f` in descending order.
Under `I.DistinctDeg1`, this is the unique lexicographic maximizer (`P_1 = {π} = P_n` for `n > 0`,
and the identity at `n = 0`). -/
noncomputable def canonicalPerm (I : Instance) : Equiv.Perm (Fin I.n) :=
  (Tuple.sortDesc fun i : Fin I.n => fourierCoeff (fun x => signVal (I.f x)) {i}).symm

/-- Under `I.DistinctDeg1`, the degree-1 Fourier coefficients of `I.f (· ∘ I.canonicalPerm)` are
strictly decreasing. -/
theorem canonicalPerm_strictAnti (I : Instance) (hdist : I.DistinctDeg1) :
    StrictAnti fun j : Fin I.n =>
      fourierCoeff (fun x => signVal (I.f (x ∘ I.canonicalPerm))) {j} := by
  let v : Fin I.n → ℝ := fun i => fourierCoeff (fun x => signVal (I.f x)) {i}
  have hs : StrictAnti (v ∘ Tuple.sortDesc v) :=
    (Tuple.antitone_sortDesc v).strictAnti_of_injective (hdist.comp (Tuple.sortDesc v).injective)
  intro a b hab
  dsimp only
  rw [fourierCoeff_signVal_perm_singleton, fourierCoeff_signVal_perm_singleton]
  exact hs hab

/-- `I.canonicalPerm` maximizes the degree-1 Fourier profile lexicographically over all coordinate
permutations `σ` (even when degree-1 coefficients tie). -/
theorem canonicalPerm_max_lex (I : Instance) (σ : Equiv.Perm (Fin I.n)) :
    List.ofFn (fun j : Fin I.n => fourierCoeff (fun x => signVal (I.f (x ∘ σ))) {j}) ≤
      List.ofFn (fun j : Fin I.n =>
        fourierCoeff (fun x => signVal (I.f (x ∘ I.canonicalPerm))) {j}) := by
  by_contra hnot
  have hlt := lt_of_not_ge hnot
  rcases List.lt_iff_exists.mp hlt with ⟨_, hlen⟩ | ⟨k, hk, _, hpre, hlt_k⟩
  · simp at hlen
  · simp only [List.length_ofFn] at hk
    let j₀ : Fin I.n := ⟨k, hk⟩
    let v : Fin I.n → ℝ := fun i => fourierCoeff (fun x => signVal (I.f x)) {i}
    have hanti : Antitone (v ∘ I.canonicalPerm.symm) := Tuple.antitone_sortDesc v
    have hlt_v : v (I.canonicalPerm.symm j₀) < v (σ.symm j₀) := by
      simpa only [List.getElem_ofFn, fourierCoeff_signVal_perm_singleton, v, j₀] using hlt_k
    let x : ℝ := v (σ.symm j₀)
    have hsub : (univ.filter fun j : Fin I.n => x ≤ v (I.canonicalPerm.symm j)) ⊂
        (univ.filter fun j : Fin I.n => x ≤ v (σ.symm j)) := by
      rw [ssubset_iff_of_subset]
      · refine ⟨j₀, mem_filter.mpr ⟨mem_univ _, le_rfl⟩, ?_⟩
        simp only [mem_filter, mem_univ, true_and, not_le]
        exact hlt_v
      · intro j hj
        have hxj : x ≤ v (I.canonicalPerm.symm j) := (mem_filter.mp hj).2
        have hjlt : j < j₀ := by
          by_contra hge
          exact not_lt_of_ge (hxj.trans (hanti (not_lt.mp hge))) hlt_v
        have heq := hpre j.val hjlt
        simp only [List.getElem_ofFn, fourierCoeff_signVal_perm_singleton] at heq
        exact mem_filter.mpr ⟨mem_univ _, by simpa only [v, heq] using hxj⟩
    have hcard_lt := card_lt_card hsub
    have hcard_eq : #{j : Fin I.n | x ≤ v (I.canonicalPerm.symm j)} =
        #{j : Fin I.n | x ≤ v (σ.symm j)} := by
      refine card_bij (fun j _ => σ (I.canonicalPerm.symm j)) (fun j hj => ?_)
        (fun a _ b _ h => I.canonicalPerm.symm.injective (σ.injective h)) (fun j hj => ?_)
      · simpa using (mem_filter.mp hj).2
      · exact ⟨I.canonicalPerm (σ.symm j), by simpa using (mem_filter.mp hj).2, by simp⟩
    omega

/-- Under `I.DistinctDeg1`, any coordinate permutation maximizing the degree-1 Fourier profile
equals `I.canonicalPerm`. -/
theorem eq_canonicalPerm_of_max_lex (I : Instance) (hdist : I.DistinctDeg1)
    {π : Equiv.Perm (Fin I.n)}
    (hmax : ∀ σ : Equiv.Perm (Fin I.n),
      List.ofFn (fun j : Fin I.n => fourierCoeff (fun x => signVal (I.f (x ∘ σ))) {j}) ≤
        List.ofFn (fun j : Fin I.n => fourierCoeff (fun x => signVal (I.f (x ∘ π))) {j})) :
    π = I.canonicalPerm := by
  by_contra hne
  exact not_lt_of_ge (hmax I.canonicalPerm)
    (strictAnti_lex_max I.f (I.canonicalPerm_strictAnti hdist) π hne)

/-- Any coordinate permutation placing the degree-1 Fourier coefficients of `f^π` in strictly
decreasing order equals `I.canonicalPerm` (strict antitonicity implies `I.DistinctDeg1`). -/
theorem eq_canonicalPerm_of_strictAnti (I : Instance) {π : Equiv.Perm (Fin I.n)}
    (hanti : StrictAnti fun j : Fin I.n => fourierCoeff (fun x => signVal (I.f (x ∘ π))) {j}) :
    π = I.canonicalPerm := by
  have hdist : I.DistinctDeg1 := fun a b hab => by
    have h : fourierCoeff (fun x => signVal (I.f (x ∘ π))) {π a} =
        fourierCoeff (fun x => signVal (I.f (x ∘ π))) {π b} := by
      simpa [fourierCoeff_signVal_perm_singleton] using hab
    exact π.injective (hanti.injective h)
  exact I.eq_canonicalPerm_of_max_lex hdist fun σ => by
    by_cases h : σ = π
    · subst h
      exact le_rfl
    · exact le_of_lt (strictAnti_lex_max I.f hanti σ h)

/-- The canonical Boolean function `can(f)(x) = f(x ∘ π)` for `π = I.canonicalPerm`. -/
noncomputable def canonicalFun (I : Instance) : BitString I.n → Bool :=
  fun x => I.f (x ∘ I.canonicalPerm)

/-- Defining equation for `canonicalFun`. -/
theorem canonicalFun_apply (I : Instance) (x : BitString I.n) :
    I.canonicalFun x = I.f (x ∘ I.canonicalPerm) := by
  rfl

/-- **Isomorphism invariance of `canonicalFun`**: any permutation-isomorphic function
`g(x) = f(x ∘ τ)` of an instance with distinct degree-1 Fourier coefficients yields the exact same
canonical function. -/
theorem canonicalFun_eq_of_perm (I : Instance) (hdist : I.DistinctDeg1)
    (τ : Equiv.Perm (Fin I.n)) :
    (⟨I.n, fun x => I.f (x ∘ τ)⟩ : Instance).canonicalFun = I.canonicalFun := by
  let J : Instance := ⟨I.n, fun x => I.f (x ∘ τ)⟩
  have hcomp_pt : ∀ x : BitString I.n,
      J.f (x ∘ ⇑(I.canonicalPerm * τ.symm)) = I.f (x ∘ ⇑I.canonicalPerm) := by
    intro x
    change I.f ((x ∘ ⇑(I.canonicalPerm * τ.symm)) ∘ ⇑τ) = I.f (x ∘ ⇑I.canonicalPerm)
    congr 1
    funext i
    simp [Function.comp_def]
  have hperm : J.canonicalPerm = I.canonicalPerm * τ.symm := by
    symm
    refine J.eq_canonicalPerm_of_strictAnti ?_
    have hcomp : (fun x : BitString I.n => signVal (J.f (x ∘ ⇑(I.canonicalPerm * τ.symm)))) =
        fun x => signVal (I.f (x ∘ ⇑I.canonicalPerm)) :=
      funext fun x => congrArg signVal (hcomp_pt x)
    intro a b hab
    dsimp only
    rw [hcomp]
    exact I.canonicalPerm_strictAnti hdist hab
  funext x
  rw [canonicalFun_apply, canonicalFun_apply, hperm]
  exact hcomp_pt x

/-- Expected Word-RAM output list: `truthTable I.canonicalFun`. -/
noncomputable def canonicalTable (I : Instance) : List ℕ :=
  truthTable I.canonicalFun

/-- Defining equation for `canonicalTable`. -/
theorem canonicalTable_eq (I : Instance) : I.canonicalTable = truthTable I.canonicalFun := by
  rfl

end Instance

/-- **Unique degree-1 lexicographic maximizer** [O'Donnell, Exercise 1.30(d)][ODonnell2014]:
when `f : BitString n → Bool` has pairwise distinct degree-1 Fourier coefficients, there is a
unique coordinate permutation `π` maximizing the degree-1 Fourier vector
`((f^π)^({0}), …, (f^π)^({n - 1}))` lexicographically (for `n > 0`, step 1 of O'Donnell's
canonicalization already leaves a singleton `P_1 = {π} = P_n`; for `n = 0`, `π` is the unique
identity permutation). -/
theorem existsUnique_max_deg1_perm {n : ℕ} (f : BitString n → Bool)
    (hinj : Function.Injective fun i : Fin n => fourierCoeff (fun x => signVal (f x)) {i}) :
    ∃! π : Equiv.Perm (Fin n),
      ∀ σ : Equiv.Perm (Fin n),
        List.ofFn (fun j : Fin n => fourierCoeff (fun x => signVal (f (x ∘ σ))) {j}) ≤
          List.ofFn (fun j : Fin n => fourierCoeff (fun x => signVal (f (x ∘ π))) {j}) :=
  let I : Instance := ⟨n, f⟩
  ⟨I.canonicalPerm, I.canonicalPerm_max_lex, fun _ hmax => I.eq_canonicalPerm_of_max_lex hinj hmax⟩

end

/-! ## Pure counting-sort and bit-permutation bridge -/

private def recRow {n : ℕ} (f : BitString n → Bool) (i : Fin n) : Fin 2 → ℕ :=
  ![2 ^ n - agreeCount f i, 2 ^ i.val]

private theorem recRow_key_lt {n : ℕ} (f : BitString n → Bool) {r : Fin 2 → ℕ}
    (hr : r ∈ List.ofFn (recRow f)) : r 0 < 2 ^ n + 1 := by
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr
  exact Nat.lt_succ_of_le (Nat.sub_le (2 ^ n) (agreeCount f i))

private theorem sortedRows_length (I : Instance) :
    (countingSortPure (2 ^ I.n + 1) (fun r : Fin 2 → ℕ => r 0) (List.ofFn (recRow I.f))).length =
      I.n := by
  have hperm := countingSortPure_perm (2 ^ I.n + 1) (fun r : Fin 2 → ℕ => r 0)
    (List.ofFn (recRow I.f)) (fun _ => recRow_key_lt I.f)
  rw [hperm.length_eq, List.length_ofFn]

private theorem sortedRows_getElem_one (I : Instance) (hdist : I.DistinctDeg1) (j : Fin I.n) :
    ((countingSortPure (2 ^ I.n + 1) (fun r : Fin 2 → ℕ => r 0)
      (List.ofFn (recRow I.f)))[j.val]'(by rw [sortedRows_length]; exact j.isLt)) 1 =
      2 ^ (I.canonicalPerm.symm j).val := by
  let rows := List.ofFn (recRow I.f)
  let sorted := countingSortPure (2 ^ I.n + 1) (fun r : Fin 2 → ℕ => r 0) rows
  let target := List.ofFn (recRow I.f ∘ I.canonicalPerm.symm)
  have hperm_rows : sorted.Perm rows :=
    countingSortPure_perm (2 ^ I.n + 1) (fun r => r 0) rows (fun _ => recRow_key_lt I.f)
  have hperm : sorted.Perm target :=
    hperm_rows.trans (Equiv.Perm.ofFn_comp_perm I.canonicalPerm.symm (recRow I.f)).symm
  have hpair_s : sorted.Pairwise (fun a b => a 0 ≤ b 0) :=
    countingSortPure_pairwise_key (2 ^ I.n + 1) (fun r => r 0) rows
  have hpair_t : target.Pairwise (fun a b => a 0 ≤ b 0) := by
    rw [List.pairwise_iff_getElem]
    intro a b ha hb hab
    simp only [target, List.length_ofFn] at ha hb
    simp only [target, List.getElem_ofFn, Function.comp_apply, recRow, Matrix.cons_val_zero,
      sub_agreeCount_eq_hammingDist]
    have hlt := I.canonicalPerm_strictAnti hdist (show (⟨a, ha⟩ : Fin I.n) < ⟨b, hb⟩ from hab)
    dsimp only at hlt
    rw [fourierCoeff_signVal_perm_singleton, fourierCoeff_signVal_perm_singleton,
      fourierCoeff_signVal_singleton_lt_iff] at hlt
    exact le_of_lt hlt
  have hsorted_eq : sorted = target := by
    refine hperm.eq_of_pairwise (fun x y hx hy hxy hyx => ?_) hpair_s hpair_t
    obtain ⟨i₁, rfl⟩ := List.mem_ofFn.mp (hperm_rows.mem_iff.mp hx)
    obtain ⟨i₂, rfl⟩ := List.mem_ofFn.mp (hperm_rows.mem_iff.mp (hperm.mem_iff.mpr hy))
    have hkey : hammingDist I.f (parityOn {i₁}) = hammingDist I.f (parityOn {i₂}) := by
      simp only [recRow, Matrix.cons_val_zero, sub_agreeCount_eq_hammingDist] at hxy hyx
      omega
    have hfc : fourierCoeff (fun x => signVal (I.f x)) {i₁} =
        fourierCoeff (fun x => signVal (I.f x)) {i₂} := by
      rw [fourierCoeff_signVal_singleton_eq, fourierCoeff_signVal_singleton_eq, hkey]
    rw [hdist hfc]
  have hget : sorted[j.val]'(by rw [sortedRows_length]; exact j.isLt) =
      target[j.val]'(by simp [target]) := by
    congr 1
  change (sorted[j.val]'(by rw [sortedRows_length]; exact j.isLt)) 1 =
    2 ^ (I.canonicalPerm.symm j).val
  rw [hget]
  simp [target, recRow]

private theorem equivFin_comp_perm {n : ℕ} (x : Fin (2 ^ n)) (π : Equiv.Perm (Fin n)) :
    (BitString.equivFin n (fun i : Fin n => (BitString.equivFin n).symm x (π i))).val =
      ∑ j : Fin n, if x.val.testBit j.val then 2 ^ (π.symm j).val else 0 := by
  rw [BitString.val_equivFin_eq_sum]
  refine Fintype.sum_equiv π
    (fun i => ((BitString.equivFin n).symm x (π i)).toNat * 2 ^ i.val)
    (fun j => if x.val.testBit j.val then 2 ^ (π.symm j).val else 0) fun i => ?_
  simp only [BitString.equivFin_symm_apply, Equiv.symm_apply_apply]
  cases x.val.testBit (π i).val <;> simp

private theorem bit_agree_val (b v : Bool) :
    let bb : ℕ := if b then 1 else 0
    let vv : ℕ := if v then 1 else 0
    bb * vv + (1 - bb) * (1 - vv) = if v = b then 1 else 0 := by
  cases b <;> cases v <;> decide

private theorem sum_bit_agree_eq_agreeCount {n : ℕ} (f : BitString n → Bool) (i : Fin n) :
    (∑ k : Fin (2 ^ n),
      let bb := (k.val / 2 ^ i.val) % 2
      let vv := if f ((BitString.equivFin n).symm k) then 1 else 0
      bb * vv + (1 - bb) * (1 - vv)) =
      agreeCount f i := by
  have hstep : ∀ k : Fin (2 ^ n),
      (let bb := (k.val / 2 ^ i.val) % 2
       let vv := if f ((BitString.equivFin n).symm k) then 1 else 0
       bb * vv + (1 - bb) * (1 - vv)) =
        if f ((BitString.equivFin n).symm k) = (BitString.equivFin n).symm k i then 1 else 0 := by
    intro k
    have hbb : (k.val / 2 ^ i.val) % 2 = if k.val.testBit i.val then 1 else 0 := by
      rw [← Nat.toNat_testBit]
      cases k.val.testBit i.val <;> rfl
    dsimp only
    rw [BitString.equivFin_symm_apply, hbb]
    exact bit_agree_val (k.val.testBit i.val) (f ((BitString.equivFin n).symm k))
  simp only [hstep]
  rw [Fintype.sum_equiv (BitString.equivFin n).symm
    (fun k => if f ((BitString.equivFin n).symm k) = (BitString.equivFin n).symm k i then 1 else 0)
    (fun x => if f x = x i then 1 else 0) (fun _ => rfl)]
  simp [agreeCount]

/-! ## `Memory.Prog` implementation and `Realizes .exact` certificates -/

private def countAgreeBody (x : ((ℕ × ℕ) × ℕ) × ℕ) : Memory.Prog ℕ := do
  let (((inBase, step), k), acc) := x
  let v ← Memory.read (inBase + k)
  let bit := (k / step) % 2
  pure (acc + (bit * v + (1 - bit) * (1 - v)))

private abbrev CountAgreeBodySafe (w : ℕ) (x : ((ℕ × ℕ) × ℕ) × ℕ) (s : Memory.State) : Prop :=
  let (((inBase, step), k), acc) := x
  let v := s.mem (inBase + k)
  let bit := (k / step) % 2
  step ≠ 0 ∧ Fits w 2 ∧ Fits w (inBase + k) ∧ Fits w (acc + 1) ∧ v ≤ 1 ∧ bit ≤ 1

private theorem countAgreeBody_realizes :
    Realizes .exact countAgreeBody WordEncoding.encode WordEncoding.encode
      CountAgreeBodySafe (fun _ _ => 0) := by
  unfold countAgreeBody
  realize
  all_goals
    rcases d with ⟨⟨⟨inBase, step⟩, k⟩, acc⟩
    obtain ⟨hstep, h2, haddr, hacc, hv, hbit⟩ := h
    try dsimp only at *
    have hsum : (k / step) % 2 * s.mem (inBase + k) +
        (1 - (k / step) % 2) * (1 - s.mem (inBase + k)) ≤ 1 := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hbit with hb | hb <;>
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hv with hvv | hvv <;>
        simp [hb, hvv]
    first | exact hstep | exact h2 | exact haddr | exact hbit | exact hv | decide | fits

private structure BuildRecArgs where
  inBase : ℕ
  sz : ℕ
  recsBase : ℕ

private word_enc_structure encBuildRecArgs : BuildRecArgs where
  inBase : wordWords, sz : wordWords, recsBase : wordWords

private instance : WordEncoding BuildRecArgs := ⟨3, encBuildRecArgs⟩

private def buildRecStep (x : BuildRecArgs × (ℕ × ℕ)) : Memory.Prog (ℕ × ℕ) := do
  let (env, (i, step)) := x
  let acc ← forRangeFoldProg countAgreeBody (env.inBase, step) env.sz 0
  Memory.write (env.recsBase + 2 * i) (env.sz - acc)
  Memory.write (env.recsBase + 2 * i + 1) step
  pure (i + 1, step + step)

private abbrev BuildRecStepSafe (w : ℕ) (x : BuildRecArgs × (ℕ × ℕ)) (s : Memory.State) : Prop :=
  let (env, (i, step)) := x
  let acc := (Memory.spec 0).clientResult s
    (forRangeFoldProg countAgreeBody (env.inBase, step) env.sz 0)
  forRangeFoldSafe countAgreeBody CountAgreeBodySafe w (env.inBase, step) env.sz 0 s ∧
    Fits w 2 ∧ Fits w (env.recsBase + 2 * i + 1) ∧ Fits w (i + 1) ∧ Fits w (step + step) ∧
    acc ≤ env.sz

private theorem buildRecStep_realizes :
    Realizes .exact buildRecStep (appendWords encBuildRecArgs WordEncoding.encode)
      WordEncoding.encode BuildRecStepSafe (fun _ _ => 0) := by
  unfold buildRecStep
  realize [realizes_forRangeFoldProg countAgreeBody_realizes
    (fun _ _ => by prog_cost [countAgreeBody])]
  all_goals
    rcases d with ⟨env, ⟨i, step⟩⟩
    obtain ⟨hfold, _, hrec, hi, hstep, hacc⟩ := h
    dsimp only at *
    first | exact hfold | exact hrec | exact hi | exact hstep | exact hacc | fits

private def mapIdxBody (x : (ℕ × ℕ) × (ℕ × ℕ)) : Memory.Prog (ℕ × ℕ) := do
  let ((sortedBase, j), (t, y)) := x
  let wj ← Memory.read (sortedBase + 2 * j + 1)
  let bit := t % 2
  let t' := t / 2
  pure (t', y + bit * wj)

private abbrev MapIdxBodySafe (w : ℕ) (x : (ℕ × ℕ) × (ℕ × ℕ)) (s : Memory.State) : Prop :=
  let ((sortedBase, j), (t, y)) := x
  let wj := s.mem (sortedBase + 2 * j + 1)
  Fits w 2 ∧ Fits w (sortedBase + 2 * j + 1) ∧ Fits w (y + (t % 2) * wj)

private theorem mapIdxBody_realizes :
    Realizes .exact mapIdxBody WordEncoding.encode WordEncoding.encode
      MapIdxBodySafe (fun _ _ => 0) := by
  unfold mapIdxBody
  realize
  all_goals
    rcases d with ⟨⟨sortedBase, j⟩, ⟨t, y⟩⟩
    obtain ⟨h2, haddr, hy⟩ := h
    first | exact h2 | exact haddr | exact hy | decide

private structure PermuteArgs where
  inBase : ℕ
  n : ℕ
  sortedBase : ℕ
  outDataBase : ℕ

private word_enc_structure encPermuteArgs : PermuteArgs where
  inBase : wordWords, n : wordWords, sortedBase : wordWords, outDataBase : wordWords

private instance : WordEncoding PermuteArgs := ⟨4, encPermuteArgs⟩

private def permuteBody (x : PermuteArgs × ℕ) : Memory.Prog Unit := do
  let (env, k) := x
  let res ← forRangeFoldProg mapIdxBody env.sortedBase env.n (k, 0)
  let val ← Memory.read (env.inBase + res.2)
  Memory.write (env.outDataBase + k) val

private abbrev PermuteBodySafe (w : ℕ) (x : PermuteArgs × ℕ) (s : Memory.State) : Prop :=
  let (env, k) := x
  let res :=
    (Memory.spec 0).clientResult s (forRangeFoldProg mapIdxBody env.sortedBase env.n (k, 0))
  forRangeFoldSafe mapIdxBody MapIdxBodySafe w env.sortedBase env.n (k, 0) s ∧
    Fits w (env.inBase + res.2) ∧ Fits w (env.outDataBase + k)

private theorem permuteBody_realizes :
    Realizes .exact permuteBody WordEncoding.encode WordEncoding.encode
      PermuteBodySafe (fun _ _ => 0) := by
  unfold permuteBody
  realize [realizes_forRangeFoldProg mapIdxBody_realizes
    (fun _ _ => by prog_cost [mapIdxBody])]
  all_goals
    rcases d with ⟨env, k⟩
    obtain ⟨hfold, hin, hout⟩ := h
    first | exact hfold | exact hin | exact hout

private def canonicalFormProg (n : ℕ) : Memory.Prog ℕ := do
  let sz ← Yates.pow2Prog n
  let recs ← Memory.allocBlockDirty (2 * n)
  let _ ← iterate buildRecStep ⟨2, sz, recs.base⟩ n (0, 1)
  let sorted ← countingSortProg ⟨sz + 1, n, 2, 0, recs.base⟩
  let out ← Memory.allocBlockDirty (sz + 1)
  Memory.write out.base sz
  forRangeProg permuteBody ⟨2, n, sorted.base, out.base + 1⟩ sz
  pure out.base

private abbrev CanonicalFormSafe (w n : ℕ) (s : Memory.State) : Prop :=
  let sz := (Memory.spec 0).clientResult s (Yates.pow2Prog n)
  let s₁ := (Memory.spec 0).clientState s (Yates.pow2Prog n)
  let recs := (Memory.spec 0).clientResult s₁ (Memory.allocBlockDirty (2 * n))
  let s₂ := (Memory.spec 0).clientState s₁ (Memory.allocBlockDirty (2 * n))
  let s₃ := (Memory.spec 0).clientState s₂ (iterate buildRecStep ⟨2, sz, recs.base⟩ n (0, 1))
  let sorted := (Memory.spec 0).clientResult s₃ (countingSortProg ⟨sz + 1, n, 2, 0, recs.base⟩)
  let s₄ := (Memory.spec 0).clientState s₃ (countingSortProg ⟨sz + 1, n, 2, 0, recs.base⟩)
  let out := (Memory.spec 0).clientResult s₄ (Memory.allocBlockDirty (sz + 1))
  let s₅ := (Memory.spec 0).clientState s₄ (Memory.allocBlockDirty (sz + 1))
  let s₆ : Memory.State := ⟨Function.update s₅.mem out.base sz, s₅.frontier⟩
  Fits w 2 ∧ Fits w (2 * n) ∧ Fits w (sz + 1) ∧ Fits w (out.base + 1) ∧
    Yates.Pow2ProgSafe w n s ∧
    iterationSafe buildRecStep BuildRecStepSafe w ⟨2, sz, recs.base⟩ n (0, 1) s₂ ∧
    (0 < 2 ∧ recs.base + 2 * n ≤ s₃.frontier ∧
      Fits w (s₃.frontier + (sz + 1) + 2 * n) ∧
      ∀ i < n, s₃.mem (recs.base + 2 * i + 0) < sz + 1) ∧
    forRangeSafe permuteBody PermuteBodySafe w ⟨2, n, sorted.base, out.base + 1⟩ sz s₆

private theorem canonicalFormProg_realizes :
    Realizes .exact canonicalFormProg wordWords wordWords
      CanonicalFormSafe (fun n _ => 2 * n) := by
  unfold canonicalFormProg
  set_option realize.stageLoopEnv true in
  realize [Yates.pow2Prog_realizes, realizes_allocBlockDirty, buildRecStep_realizes,
    realizes_countingSortProg,
    realizes_forRangeProg permuteBody_realizes (fun _ _ => by prog_cost [permuteBody])]
  all_goals
    obtain ⟨h2, h2n, hsz1, hout1, hpow, hbuild, hcsort, hperm⟩ := h
    first
    | exact h2
    | exact h2n
    | exact hsz1
    | exact hout1
    | exact hpow
    | exact hbuild
    | exact hperm
    | fits
    | trivial
    | (obtain ⟨_, hfr_le, _, hlt⟩ := hcsort
       first
       | exact hfr_le
       | (intro i hi; simpa only [add_zero] using hlt i hi))
    | omega

/-! ## Framed triple specifications for all three passes -/

private theorem init_mem_spec (I : Instance) {w : ℕ} (hfit : I.FitsWidth w) :
    let s₀ := Memory.State.init I.encode
    Memory.WellFormed w s₀ ∧
      s₀.frontier = 2 ^ I.n + 2 ∧
      ∀ k : Fin (2 ^ I.n),
        s₀.mem (2 + k.val) = if I.f ((BitString.equivFin I.n).symm k) then 1 else 0 := by
  intro s₀
  have hpow : 1 ≤ 2 ^ I.n := Nat.one_le_two_pow
  have hfr : s₀.frontier = 2 ^ I.n + 2 := by
    simp [s₀, Memory.State.init, Instance.length_encode]
  unfold Instance.FitsWidth Instance.wordBound at hfit
  have hwf : Memory.WellFormed w s₀ :=
    Memory.wellFormed_init (I.inputFits hfit) (by simp only [Instance.length_encode]; fits)
  refine ⟨hwf, hfr, fun k => ?_⟩
  have hidx : 2 + k.val = (k.val + 1) + 1 := by omega
  rw [hidx]
  change I.encode.getD (k.val + 1) 0 = _
  simp [Instance.encode, truthTable]

private theorem countAgree_spec (I : Instance) {w : ℕ} (hfit : I.FitsWidth w)
    (i : Fin I.n) (s : Memory.State)
    (hfr : 2 + 2 ^ I.n ≤ s.frontier)
    (htab : ∀ k : Fin (2 ^ I.n),
      s.mem (2 + k.val) = if I.f ((BitString.equivFin I.n).symm k) then 1 else 0) :
    forRangeFoldSafe countAgreeBody CountAgreeBodySafe w (2, 2 ^ i.val) (2 ^ I.n) 0 s ∧
      Memory.FramedTriple w s
        (forRangeFoldProg countAgreeBody (2, 2 ^ i.val) (2 ^ I.n) 0) (2 ^ I.n) ∅
        fun r t => r = agreeCount I.f i ∧ t = s := by
  have hpow : 1 ≤ 2 ^ I.n := Nat.one_le_two_pow
  unfold Instance.FitsWidth Instance.wordBound at hfit
  let term : ℕ → ℕ := fun k =>
    if hk : k < 2 ^ I.n then
      let bit := (k / 2 ^ i.val) % 2
      let v := if I.f ((BitString.equivFin I.n).symm ⟨k, hk⟩) then 1 else 0
      bit * v + (1 - bit) * (1 - v)
    else 0
  have hterm_le : ∀ k, term k ≤ 1 := fun k => by
    by_cases hk : k < 2 ^ I.n
    · simp only [term, hk, ↓reduceDIte]
      rcases Nat.mod_two_eq_zero_or_one (k / 2 ^ i.val) with hb | hb <;>
        cases I.f ((BitString.equivFin I.n).symm ⟨k, hk⟩) <;>
        simp [hb]
    · simp only [term, hk, ↓reduceDIte]
      exact Nat.zero_le 1
  have hsum_le : ∀ m ≤ 2 ^ I.n, ∑ k ∈ Finset.range m, term k ≤ m := fun m _ =>
    (Finset.sum_le_sum fun k _ => hterm_le k).trans (by simp)
  obtain ⟨hsafe, hft⟩ := forRangeFoldProg_framed (body := countAgreeBody)
    (bodySafe := CountAgreeBodySafe) (w := w) (c := 1) (S := ∅)
    (env := (2, 2 ^ i.val)) (n := 2 ^ I.n) (init := 0) (s := s)
    (Q := fun r t => r = agreeCount I.f i ∧ t = s)
    (fun m acc t => acc = ∑ k ∈ Finset.range m, term k ∧ t = s)
    ⟨by simp, rfl⟩
    (fun k hk acc t ⟨hacc, ht⟩ _ => by
      subst hacc t
      have hread := htab ⟨k, hk⟩
      have hacc_le := hsum_le k hk.le
      refine ⟨⟨Nat.ne_of_gt (Nat.two_pow_pos i.val), by fits, by fits, by fits,
        by rw [hread]; split_ifs <;> omega,
        Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))⟩, ?_⟩
      unfold countAgreeBody
      framed_triple
      refine ⟨?_, rfl⟩
      rw [Finset.sum_range_succ, hread]
      simp [term, hk])
    (fun acc t ⟨hacc, ht⟩ _ => by
      refine ⟨?_, ht⟩
      rw [hacc, ← Fin.sum_univ_eq_sum_range]
      simpa [term] using sum_bit_agree_eq_agreeCount I.f i)
  exact ⟨hsafe, hft.mono (by simp) fun _ _ => id⟩

private theorem buildRecLoop_spec (I : Instance) {w : ℕ} (hfit : I.FitsWidth w)
    (recsBase : ℕ) (s₀ : Memory.State)
    (hwf₀ : Memory.WellFormed w s₀)
    (hfr_in : 2 + 2 ^ I.n ≤ recsBase)
    (hfr_recs : recsBase + 2 * I.n ≤ s₀.frontier)
    (hfit_recs : Fits w (recsBase + 2 * I.n))
    (htab : ∀ k : Fin (2 ^ I.n),
      s₀.mem (2 + k.val) = if I.f ((BitString.equivFin I.n).symm k) then 1 else 0) :
    iterationSafe buildRecStep BuildRecStepSafe w ⟨2, 2 ^ I.n, recsBase⟩ I.n (0, 1) s₀ ∧
      Memory.FramedTriple w s₀
        (iterate buildRecStep ⟨2, 2 ^ I.n, recsBase⟩ I.n (0, 1))
        (I.n * 2 ^ I.n + 2 * I.n) (Set.Ico recsBase (recsBase + 2 * I.n))
        fun _ t =>
          t.frontier = s₀.frontier ∧
          Memory.WellFormed w t ∧
          HoldsRecords 2 recsBase (List.ofFn (recRow I.f)) t.mem := by
  have hpow : 1 ≤ 2 ^ I.n := Nat.one_le_two_pow
  have hfitW : Fits w (8 * (2 ^ I.n + I.n + 16)) := hfit
  let inv : ℕ → ℕ × ℕ → Memory.State → Prop := fun m st t =>
    st = (m, 2 ^ m) ∧
    t.frontier = s₀.frontier ∧
    Memory.WellFormed w t ∧
    ∀ j < m, ∀ hj : j < I.n,
      t.mem (recsBase + 2 * j) = 2 ^ I.n - agreeCount I.f ⟨j, hj⟩ ∧
      t.mem (recsBase + 2 * j + 1) = 2 ^ j
  obtain ⟨hsafe, hft⟩ := Memory.FramedTriple.iterate (body := buildRecStep)
    (safe := BuildRecStepSafe) (w := w) (s := s₀) (c := 2 ^ I.n + 2)
    (S := Set.Ico recsBase (recsBase + 2 * I.n)) (d := ⟨2, 2 ^ I.n, recsBase⟩)
    (n := I.n) (a₀ := (0, 1))
    (Q := fun _ t =>
      t.frontier = s₀.frontier ∧ Memory.WellFormed w t ∧
        HoldsRecords 2 recsBase (List.ofFn (recRow I.f)) t.mem)
    inv ⟨rfl, rfl, hwf₀, fun _ hj => by omega⟩
    (fun m hm st t ⟨hst, hfr, hwf, hprev⟩ hmod => by
      subst hst
      have htab_t : ∀ k : Fin (2 ^ I.n),
          t.mem (2 + k.val) = if I.f ((BitString.equivFin I.n).symm k) then 1 else 0 := fun k =>
        (hmod.2 (2 + k.val) (by omega) (by simp only [Set.mem_Ico]; omega)).trans (htab k)
      obtain ⟨hca_safe, hca_ft⟩ := countAgree_spec I hfit ⟨m, hm⟩ t (by omega) htab_t
      obtain ⟨_, t', hr₀, _, hca_eq, _, ⟨rfl, ht'⟩⟩ := hca_ft.exists_eq
      rw [ht'] at hca_eq
      have hstep_le : 2 ^ m + 2 ^ m ≤ 2 ^ I.n := by
        rw [← two_mul, ← pow_succ']
        exact Nat.pow_le_pow_right (by norm_num) hm
      refine ⟨⟨hca_safe, by fits, by dsimp only; fits, by fits, by fits,
        hr₀.symm ▸ agreeCount_le I.f ⟨m, hm⟩⟩, ?_⟩
      unfold buildRecStep
      refine (Memory.FramedTriple.call (c₂ := 2) hca_eq (Set.empty_subset _) ?_).mono
        (by omega) fun _ _ => id
      rintro r₁ t₁ ⟨hr₁, ht₁⟩ _
      rw [hr₁, ht₁]
      have hwf₁ : Memory.WellFormed w
          ⟨Function.update t.mem (recsBase + 2 * m) (2 ^ I.n - agreeCount I.f ⟨m, hm⟩),
           t.frontier⟩ :=
        hwf.step (o := .write (recsBase + 2 * m) (2 ^ I.n - agreeCount I.f ⟨m, hm⟩))
          ⟨by rw [hfr]; omega, by fits⟩
      have hwf₂ : Memory.WellFormed w
          ⟨Function.update
            (Function.update t.mem (recsBase + 2 * m) (2 ^ I.n - agreeCount I.f ⟨m, hm⟩))
            (recsBase + 2 * m + 1) (2 ^ m), t.frontier⟩ :=
        hwf₁.step (o := .write (recsBase + 2 * m + 1) (2 ^ m))
          ⟨by rw [hfr]; omega, by fits⟩
      have hfr_m0 : recsBase + 2 * m < t.frontier := by rw [hfr]; omega
      have hfr_m1 : recsBase + 2 * m + 1 < t.frontier := by rw [hfr]; omega
      framed_triple
      refine ⟨by rw [pow_succ', two_mul], hfr, hwf₂, fun j hj hjn => ?_⟩
      by_cases hjm : j = m
      · subst hjm
        exact ⟨by update_simp, by update_simp⟩
      · exact ⟨by update_simp using (hprev j (by omega) hjn).1,
          by update_simp using (hprev j (by omega) hjn).2⟩)
    (fun _ t ⟨_, hfr, hwf, hprev⟩ _ => by
      refine ⟨hfr, hwf, fun j hj c => ?_⟩
      simp only [List.length_ofFn] at hj
      obtain ⟨h0, h1⟩ := hprev j hj hj
      fin_cases c
      · simpa [recRow] using h0
      · simpa [recRow] using h1)
  exact ⟨hsafe, hft.mono (by ring_nf; omega) fun _ _ => id⟩

private theorem mapIdx_spec (I : Instance) {w : ℕ} (hfit : I.FitsWidth w)
    (sortedBase : ℕ) (x : Fin (2 ^ I.n)) (s : Memory.State)
    (hfr : sortedBase + 2 * I.n ≤ s.frontier)
    (hfit_s : Fits w (sortedBase + 2 * I.n))
    (hweights : ∀ j : Fin I.n,
      s.mem (sortedBase + 2 * j.val + 1) = 2 ^ (I.canonicalPerm.symm j).val) :
    forRangeFoldSafe mapIdxBody MapIdxBodySafe w sortedBase I.n (x.val, 0) s ∧
      Memory.FramedTriple w s (forRangeFoldProg mapIdxBody sortedBase I.n (x.val, 0)) I.n ∅
        fun r t =>
          r.2 = (BitString.equivFin I.n
            (fun i : Fin I.n => (BitString.equivFin I.n).symm x (I.canonicalPerm i))).val ∧
          t = s := by
  have hpow : 1 ≤ 2 ^ I.n := Nat.one_le_two_pow
  unfold Instance.FitsWidth Instance.wordBound at hfit
  let partSum : ℕ → ℕ := fun m =>
    ∑ j ∈ Finset.univ.filter (fun j : Fin I.n => j.val < m),
      if x.val.testBit j.val then 2 ^ (I.canonicalPerm.symm j).val else 0
  have hpart_le : ∀ m, partSum m < 2 ^ I.n := fun m =>
    calc partSum m
        ≤ ∑ j : Fin I.n, if x.val.testBit j.val then 2 ^ (I.canonicalPerm.symm j).val else 0 :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
      _ = (BitString.equivFin I.n
            (fun i : Fin I.n => (BitString.equivFin I.n).symm x (I.canonicalPerm i))).val :=
          (equivFin_comp_perm x I.canonicalPerm).symm
      _ < 2 ^ I.n := (BitString.equivFin I.n _).isLt
  obtain ⟨hsafe, hft⟩ := forRangeFoldProg_framed (body := mapIdxBody) (bodySafe := MapIdxBodySafe)
    (w := w) (c := 1) (S := ∅) (env := sortedBase) (n := I.n) (init := (x.val, 0)) (s := s)
    (Q := fun r t =>
      r.2 = (BitString.equivFin I.n
        (fun i : Fin I.n => (BitString.equivFin I.n).symm x (I.canonicalPerm i))).val ∧ t = s)
    (fun m acc t => acc = (x.val / 2 ^ m, partSum m) ∧ t = s)
    ⟨by simp [partSum], rfl⟩
    (fun j hj acc t ⟨hacc, ht⟩ _ => by
      subst hacc t
      have hread := hweights ⟨j, hj⟩
      have hbit : (x.val / 2 ^ j) % 2 = if x.val.testBit j then 1 else 0 := by
        rw [← Nat.toNat_testBit]
        cases x.val.testBit j <;> rfl
      have hpart_succ : partSum (j + 1) =
          partSum j + (if x.val.testBit j then 1 else 0) *
            2 ^ (I.canonicalPerm.symm ⟨j, hj⟩).val := by
        dsimp only [partSum]
        have hfilt : (univ.filter fun u : Fin I.n => u.val < j + 1) =
            insert ⟨j, hj⟩ (univ.filter fun u : Fin I.n => u.val < j) := by
          ext u
          simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
          omega
        rw [hfilt, Finset.sum_insert (by simp)]
        split_ifs <;> simp [Nat.add_comm]
      have hlt_next := hpart_le (j + 1)
      refine ⟨⟨by fits, by fits, by rw [hread, hbit, ← hpart_succ]; fits⟩, ?_⟩
      unfold mapIdxBody
      framed_triple
      refine ⟨Prod.ext ?_ ?_, rfl⟩
      · rw [Nat.div_div_eq_div_mul, ← pow_succ]
      · rw [hread, hbit, ← hpart_succ])
    (fun acc t ⟨hacc, ht⟩ _ => by
      refine ⟨?_, ht⟩
      rw [hacc]
      have hall : partSum I.n =
          ∑ j : Fin I.n, if x.val.testBit j.val then 2 ^ (I.canonicalPerm.symm j).val else 0 := by
        dsimp only [partSum]
        have hfilt : (univ.filter fun j : Fin I.n => j.val < I.n) = univ := by
          ext j
          simp
        rw [hfilt]
      rw [hall, ← equivFin_comp_perm x I.canonicalPerm])
  exact ⟨hsafe, hft.mono (by simp) fun _ _ => id⟩

private theorem permuteLoop_spec (I : Instance) {w : ℕ} (hfit : I.FitsWidth w)
    (sortedBase outBase : ℕ) (s₀ : Memory.State)
    (hfr_in : 2 + 2 ^ I.n ≤ outBase)
    (hfr_sort : sortedBase + 2 * I.n ≤ outBase)
    (hfr_out : outBase + 1 + 2 ^ I.n ≤ s₀.frontier)
    (hfit_sort : Fits w (sortedBase + 2 * I.n))
    (hfit_out : Fits w (outBase + 1 + 2 ^ I.n))
    (htab : ∀ k : Fin (2 ^ I.n),
      s₀.mem (2 + k.val) = if I.f ((BitString.equivFin I.n).symm k) then 1 else 0)
    (hweights : ∀ j : Fin I.n,
      s₀.mem (sortedBase + 2 * j.val + 1) = 2 ^ (I.canonicalPerm.symm j).val)
    (hout_len : s₀.mem outBase = 2 ^ I.n) :
    forRangeSafe permuteBody PermuteBodySafe w ⟨2, I.n, sortedBase, outBase + 1⟩ (2 ^ I.n) s₀ ∧
      Memory.FramedTriple w s₀
        (forRangeProg permuteBody ⟨2, I.n, sortedBase, outBase + 1⟩ (2 ^ I.n))
        (I.n * 2 ^ I.n + 2 * 2 ^ I.n) (Set.Ico (outBase + 1) (outBase + 1 + 2 ^ I.n))
        fun () t =>
          outputList t.mem outBase = I.canonicalTable ∧
            Fits w (outBase + I.canonicalTable.length) := by
  have hpow : 1 ≤ 2 ^ I.n := Nat.one_le_two_pow
  have hfitW : Fits w (8 * (2 ^ I.n + I.n + 16)) := hfit
  let inv : ℕ → Memory.State → Prop := fun m t =>
    t.frontier = s₀.frontier ∧
    ∀ k < m, ∀ hk : k < 2 ^ I.n,
      t.mem (outBase + 1 + k) =
        if I.canonicalFun ((BitString.equivFin I.n).symm ⟨k, hk⟩) then 1 else 0
  obtain ⟨hsafe, hft⟩ := forRangeProg_framed (body := permuteBody) (bodySafe := PermuteBodySafe)
    (w := w) (c := I.n + 2) (S := Set.Ico (outBase + 1) (outBase + 1 + 2 ^ I.n))
    (env := ⟨2, I.n, sortedBase, outBase + 1⟩) (n := 2 ^ I.n) (s := s₀)
    (Q := fun t =>
      outputList t.mem outBase = I.canonicalTable ∧ Fits w (outBase + I.canonicalTable.length))
    inv ⟨rfl, fun _ hk => by omega⟩
    (fun k hk t ⟨hfr, hprev⟩ hmod => by
      have hwt_t : ∀ j : Fin I.n,
          t.mem (sortedBase + 2 * j.val + 1) = 2 ^ (I.canonicalPerm.symm j).val := fun j =>
        (hmod.2 (sortedBase + 2 * j.val + 1) (by omega)
          (by simp only [Set.mem_Ico]; omega)).trans (hweights j)
      have htab_t : ∀ u : Fin (2 ^ I.n),
          t.mem (2 + u.val) = if I.f ((BitString.equivFin I.n).symm u) then 1 else 0 := fun u =>
        (hmod.2 (2 + u.val) (by omega) (by simp only [Set.mem_Ico]; omega)).trans (htab u)
      obtain ⟨hmi_safe, hmi_ft⟩ :=
        mapIdx_spec I hfit sortedBase ⟨k, hk⟩ t (by omega) hfit_sort hwt_t
      let yFin : Fin (2 ^ I.n) := BitString.equivFin I.n
        (fun i : Fin I.n => (BitString.equivFin I.n).symm ⟨k, hk⟩ (I.canonicalPerm i))
      obtain ⟨r₀, t', hr₀, _, hmi_eq, _, ⟨hr₀_val, ht'⟩⟩ := hmi_ft.exists_eq
      rw [ht'] at hmi_eq
      refine ⟨⟨hmi_safe,
        by dsimp only; rw [hr₀, hr₀_val]; have := yFin.isLt; fits,
        by dsimp only; fits⟩, ?_⟩
      unfold permuteBody
      refine (Memory.FramedTriple.call (c₂ := 2) hmi_eq (Set.empty_subset _) ?_).mono
        (by omega) fun _ _ => id
      rintro r₁ t₁ ⟨hr₁, ht₁⟩ _
      rw [hr₁, ht₁]
      have hread : t.mem (2 + r₀.2) =
          if I.canonicalFun ((BitString.equivFin I.n).symm ⟨k, hk⟩) then 1 else 0 := by
        rw [hr₀_val, htab_t yFin]
        simp only [yFin, Equiv.symm_apply_apply, Instance.canonicalFun_apply, Function.comp_def]
      have hval_fit : Fits w (t.mem (2 + r₀.2)) := by
        rw [hread]
        split_ifs <;> fits
      have hread_lt : 2 + r₀.2 < t.frontier := by rw [hr₀_val, hfr]; have := yFin.isLt; omega
      have hwrite_lt : outBase + 1 + k < t.frontier := by rw [hfr]; omega
      framed_triple
      refine ⟨hfr, fun m hm hmn => ?_⟩
      dsimp only
      by_cases hmk : m = k
      · subst hmk
        simp [hread]
      · rw [Function.update_of_ne (by omega : outBase + 1 + m ≠ outBase + 1 + k)]
        exact hprev m (by omega) hmn)
    (fun t ⟨_, hprev⟩ hmod => by
      have hlen_t : t.mem outBase = 2 ^ I.n :=
        (hmod.2 outBase (by omega) (by simp only [Set.mem_Ico]; omega)).trans hout_len
      refine ⟨outputList_eq_iff.2 ⟨by simpa [Instance.canonicalTable] using hlen_t, fun k => ?_⟩,
        by simp only [Instance.canonicalTable, length_truthTable]; fits⟩
      have hk : k.val < 2 ^ I.n := by simpa [Instance.canonicalTable] using k.isLt
      change t.mem (outBase + 1 + k.val) = (List.ofFn fun u : Fin (2 ^ I.n) =>
        if I.canonicalFun ((BitString.equivFin I.n).symm u) then 1 else 0)[k.val]'(by simp [hk])
      rw [List.getElem_ofFn]
      exact hprev k.val hk hk)
  exact ⟨hsafe, hft.mono (by ring_nf; omega) fun _ _ => id⟩

private theorem canonicalFormProg_spec (I : Instance) (hdist : I.DistinctDeg1) {w : ℕ}
    (hfit : I.FitsWidth w) :
    let s₀ := Memory.State.init I.encode
    CanonicalFormSafe w I.n s₀ ∧
      Memory.FramedTriple w s₀ (canonicalFormProg I.n)
        (2 * (I.n * 2 ^ I.n) + 5 * 2 ^ I.n + 12 * I.n + 8) {x | 1 ≤ x}
        fun r t =>
          outputList t.mem r = I.canonicalTable ∧ Fits w (r + I.canonicalTable.length) := by
  intro s₀
  have hpow : 1 ≤ 2 ^ I.n := Nat.one_le_two_pow
  have hfitW : Fits w (8 * (2 ^ I.n + I.n + 16)) := hfit
  obtain ⟨hwf₀, hfr₀, htab₀⟩ := init_mem_spec I hfit
  have hfr₀ : s₀.frontier = 2 ^ I.n + 2 := hfr₀
  obtain ⟨hpow_safe, hpow_ft⟩ := Yates.pow2Prog_spec (w := w) I.n s₀ (by fits)
  obtain ⟨_, _, hpow_res, hpow_st, hpow_eq, _, ⟨rfl, rfl⟩⟩ := hpow_ft.exists_eq
  let s₂ : Memory.State := ⟨s₀.mem, s₀.frontier + 2 * I.n⟩
  have hfit_a1 : Fits w (s₀.frontier + 2 * I.n) := by fits
  have hwf₂ : Memory.WellFormed w s₂ := hwf₀.step (o := .allocDirty (2 * I.n)) hfit_a1
  have hs₂_fr : s₂.frontier = 2 ^ I.n + 2 + 2 * I.n := by
    change s₀.frontier + 2 * I.n = 2 ^ I.n + 2 + 2 * I.n
    omega
  obtain ⟨hbr_safe, hbr_ft⟩ := buildRecLoop_spec I hfit s₀.frontier s₂ hwf₂
    (by omega) (by omega) (by fits) htab₀
  obtain ⟨_, s₃, _, hs₃_st, hbr_eq, hbr_mod, ⟨hs₃_fr', hwf₃, hrows₃⟩⟩ := hbr_ft.exists_eq
  have hs₃_fr : s₃.frontier = 2 ^ I.n + 2 + 2 * I.n := hs₃_fr'.trans hs₂_fr
  have hkeys₃ : ∀ i < I.n, s₃.mem (s₀.frontier + 2 * i + 0) < 2 ^ I.n + 1 := fun i hi => by
    have h0 := hrows₃ i (by simpa using hi) 0
    simp only [Fin.val_zero, List.getElem_ofFn, recRow, Matrix.cons_val_zero] at h0
    rw [h0]
    exact Nat.lt_succ_of_le (Nat.sub_le (2 ^ I.n) (agreeCount I.f ⟨i, hi⟩))
  have hcs_ft := countingSortProg_spec (w := w) (numKeys := 2 ^ I.n + 1) (stride := 2)
    (keyOff := 0) (inBase := s₀.frontier) hwf₃ hrows₃
    (by rw [List.length_ofFn]; omega) (by decide) (fun _ => recRow_key_lt I.f)
    (by rw [List.length_ofFn]; fits)
  simp only [List.length_ofFn] at hcs_ft
  obtain ⟨sorted, s₄, hsorted_res, hs₄_st, hcs_eq, hcs_mod,
    ⟨hsorted_eq, _, hs₄_fr', _, hsorted_rows⟩⟩ := hcs_ft.exists_eq
  have hs₄_fr : s₄.frontier = 2 * 2 ^ I.n + 3 + 4 * I.n := by omega
  have hsb : sorted.base = s₃.frontier + (2 ^ I.n + 1) := congrArg Block.base hsorted_eq
  have hfit_a2 : Fits w (s₄.frontier + (2 ^ I.n + 1)) := by fits
  let s₆ : Memory.State :=
    ⟨Function.update s₄.mem s₄.frontier (2 ^ I.n), s₄.frontier + (2 ^ I.n + 1)⟩
  obtain ⟨hp_safe, hp_ft⟩ := permuteLoop_spec I hfit sorted.base s₄.frontier s₆
    (by omega) (by omega) (show s₄.frontier + 1 + 2 ^ I.n ≤ s₄.frontier + (2 ^ I.n + 1) by omega)
    (by fits) (by fits)
    (fun k => by
      have hk := k.isLt
      have ht3 := (hbr_mod.2 (2 + k.val) (by omega)
        (fun h => by have := h.1; omega)).trans (htab₀ k)
      have ht4 := (hcs_mod.2 (2 + k.val) (by omega) (by simp)).trans ht3
      change Function.update s₄.mem s₄.frontier (2 ^ I.n) (2 + k.val) = _
      rw [Function.update_of_ne (by omega)]
      exact ht4)
    (fun j => by
      have hj := j.isLt
      have hlen_s :
          (countingSortPure (2 ^ I.n + 1) (fun r : Fin 2 → ℕ => r ⟨0, by decide⟩)
            (List.ofFn (recRow I.f))).length = I.n := sortedRows_length I
      have hw4 := (hsorted_rows j.val (by omega) 1).trans (sortedRows_getElem_one I hdist j)
      change Function.update s₄.mem s₄.frontier (2 ^ I.n) (sorted.base + 2 * j.val + 1) = _
      rw [Function.update_of_ne (by omega)]
      simpa only [Fin.val_one] using hw4)
    (by simp [s₆])
  obtain ⟨_, s₇, _, _, hp_eq, _, hp_post⟩ := hp_ft.exists_eq
  have ha1_res : (Memory.spec 0).clientResult s₀ (Memory.allocBlockDirty (2 * I.n)) =
      ⟨s₀.frontier, 2 * I.n⟩ := rfl
  have ha1_st : (Memory.spec 0).clientState s₀ (Memory.allocBlockDirty (2 * I.n)) = s₂ := rfl
  have ha2_res : (Memory.spec 0).clientResult s₄ (Memory.allocBlockDirty (2 ^ I.n + 1)) =
      ⟨s₄.frontier, 2 ^ I.n + 1⟩ := rfl
  have ha2_st : (Memory.spec 0).clientState s₄ (Memory.allocBlockDirty (2 ^ I.n + 1)) =
      ⟨s₄.mem, s₄.frontier + (2 ^ I.n + 1)⟩ := rfl
  have hsafe : CanonicalFormSafe w I.n s₀ := by
    simp only [CanonicalFormSafe, hpow_res, hpow_st, ha1_res, ha1_st, hs₃_st, hsorted_res, hs₄_st,
      ha2_res, ha2_st]
    exact ⟨by fits, by fits, by fits, by fits, hpow_safe, hbr_safe,
      ⟨by decide, by omega, by fits, hkeys₃⟩, hp_safe⟩
  refine ⟨hsafe, ?_⟩
  have hfit_pow : Fits w (2 ^ I.n) := by fits
  unfold canonicalFormProg
  framed_walk
  · exact hp_post

/-! ## Public Word-RAM theorem -/

public section

/-- **O'Donnell Exercise 1.30(d) on the standard-basis Word RAM (`O((n + 1) · 2^n)`).**
There is a uniform width-blind deterministic standard-basis program (`Program .standard r`,
`¬prog.ReadsWidth`, `prog.IsRandFree`) that, given the flat truth-table encoding
`I.encode = I.n :: truthTable I.f` of any Boolean-function instance `I` with pairwise distinct
degree-1 Fourier coefficients (`I.DistinctDeg1`), computes the truth table `I.canonicalTable` of
its canonical form `can(f)(x) = f(x ∘ π)` in at most `C * ((I.n + 1) * 2 ^ I.n)` instructions
(`Program.ComputesListInTime`) at every word width `w` satisfying `I.FitsWidth w` (`O(n + 1)` bits
suffice, and every larger width is admitted). -/
theorem exists_canonicalForm_program :
    ∃ r C : ℕ, ∃ prog : Program .standard r, ¬prog.ReadsWidth ∧ prog.IsRandFree ∧
      prog.ComputesListInTime (fun _ I => I.encode) (fun I _ => C * ((I.n + 1) * 2 ^ I.n))
        (fun I w => I.DistinctDeg1 ∧ I.FitsWidth w) Instance.canonicalTable := by
  obtain ⟨r, C₁, pc, prog₀, hnw₀, frontier, _, he⟩ :=
    canonicalFormProg_realizes.exists_standard_basis_init_program_state_from_words (0 : Fin 1)
  refine ⟨r, 20 * C₁ + 1, stripRand prog₀, not_readsWidth_stripRand hnw₀,
    isRandFree_stripRand prog₀, fun I w ⟨hdist, hfw⟩ hin_fits => ?_⟩
  have hs := canonicalFormProg_spec I hdist hfw
  have hfit_len : Fits w (I.encode.length + 1) := by
    have := Nat.one_le_two_pow (n := I.n)
    unfold Instance.FitsWidth Instance.wordBound at hfw
    simp only [Instance.length_encode]
    fits
  obtain ⟨y, m, hruns, hhalt, hmem, _, hsteps⟩ :=
    he w I.n I.encode
      (by rintro ⟨_ | _, hj⟩; exacts [rfl, by omega])
      (by simp [Instance.encode]) hfit_len hin_fits hs.1 hs.2.validHistory
  dsimp only [wordWords] at hhalt
  have hymem : y.mem = ((Memory.spec w).clientState (Memory.State.init I.encode)
      (canonicalFormProg I.n)).mem := congrArg Memory.State.mem hmem
  refine ⟨m + 1, ⟨⟨pc, y⟩, m, _, runs_stripRand hruns, step_stripRand_of_halt hhalt,
    hymem ▸ hs.2.post.1, hs.2.post.2, rfl⟩, ?_⟩
  have hmc := (framedTriple_iff_realization.mp hs.2).2.1
  have hpow1 : 1 ≤ 2 ^ I.n := Nat.one_le_two_pow
  have hn_le : I.n ≤ I.n * 2 ^ I.n := Nat.le_mul_of_pos_right _ hpow1
  have hpos : 1 ≤ (I.n + 1) * 2 ^ I.n := by nlinarith
  have hbudget :
      memoryCost (canonicalFormProg I.n) (Memory.State.init I.encode) + 2 * I.n + 1 ≤
        20 * ((I.n + 1) * 2 ^ I.n) := by
    nlinarith [hmc, hpow1, hn_le]
  have hmul :
      C₁ * (memoryCost (canonicalFormProg I.n) (Memory.State.init I.encode) + 2 * I.n + 1) ≤
        C₁ * (20 * ((I.n + 1) * 2 ^ I.n)) :=
    Nat.mul_le_mul_left C₁ hbudget
  have hring : C₁ * (20 * ((I.n + 1) * 2 ^ I.n)) + (I.n + 1) * 2 ^ I.n =
      (20 * C₁ + 1) * ((I.n + 1) * 2 ^ I.n) := by ring
  linarith only [hsteps, hmul, hpos, hring]

end

/-! ## Non-vacuity witness -/

private example :
    let I : Instance := ⟨2, fun x => x 1⟩
    I.DistinctDeg1 ∧ I.canonicalFun = fun x => x 0 := by
  intro I
  have hdist : I.DistinctDeg1 := by
    intro a b hab
    have hf : (fun x : BitString 2 => signVal (I.f x)) = chi ℝ ({1} : Finset (Fin 2)) :=
      funext fun x => (chi_singleton (1 : Fin 2) x).symm
    dsimp only at hab
    rw [hf, fourierCoeff_chi, fourierCoeff_chi] at hab
    fin_cases a <;> fin_cases b <;> simp_all
  refine ⟨hdist, ?_⟩
  have hswap : Equiv.swap (0 : Fin 2) 1 = I.canonicalPerm := by
    refine I.eq_canonicalPerm_of_strictAnti ?_
    have hcomp : (fun x : BitString 2 => signVal (I.f (x ∘ Equiv.swap (0 : Fin 2) 1))) =
        chi ℝ ({0} : Finset (Fin 2)) :=
      funext fun x => by
        change signVal (x (Equiv.swap (0 : Fin 2) 1 1)) = chi ℝ ({0} : Finset (Fin 2)) x
        simp [chi_singleton]
    intro a b hab
    dsimp only
    rw [hcomp, fourierCoeff_chi, fourierCoeff_chi]
    fin_cases a <;> fin_cases b <;> simp_all
  funext x
  rw [Instance.canonicalFun_apply, ← hswap]
  change x (Equiv.swap (0 : Fin 2) 1 1) = x 0
  simp

end Cslib.Algorithms.WordRAM.CanonicalForm
