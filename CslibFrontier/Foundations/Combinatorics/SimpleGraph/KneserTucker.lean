/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.ZMod.Basic
import CslibFrontier.Tactic.FinIndex
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Finset.Max
import Mathlib.GroupTheory.Perm.Option
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Ky Fan's Parity Lemma, Octahedral Tucker's Lemma, and the Lovász–Kneser Theorem

A completely combinatorial, topology-free proof of **Lovász's theorem** [Lovasz1978] determining
the exact chromatic number of the Kneser graph `KG(n, k)` (`χ(KG(n, k)) = n - 2k + 2` for
`1 ≤ k` and `2k ≤ n`), following [Matousek2004, Lemma 1 and Section 2] and [FreundTodd1981].

Full flags of the sign-vector poset `{-1, 0, +1}ⁿ \ {0}` (represented as `Fin n → Option Bool`
with `none = 0`, `some true = +1`, `some false = -1`) are parameterized bijectively by pairs
`(π, s) : Equiv.Perm (Fin n) × (Fin n → Bool)`. Counting `(+)`-alternating ridges in the upper
hemisphere `s (Fin.last m) = true` in `ZMod 2` in two ways—once via an elementary inductive
sign-sequence parity lemma on each flag, and once via an explicit fixed-point-free involution
pairing all non-equatorial ridges while bijecting equatorial ridges onto `m`-dimensional flags—
yields **Ky Fan's parity theorem** (`Cslib.Combinatorics.kyFan_odd_alternating_flags`), immediately
implying the **octahedral Tucker lemma** (`Cslib.Combinatorics.octahedral_tucker`). Matoušek's
antipodal labeling of sign vectors then rules out `(n - 2k + 1)`-colorings of `KG(n, k)`
(`SimpleGraph.not_kneserGraph_colorable`), matching Kneser's explicit `(n - 2k + 2)`-coloring
(`SimpleGraph.kneserGraph_colorable`) to give `SimpleGraph.kneserGraph_chromaticNumber`.

## Main definitions

* `Cslib.Combinatorics.flagVec`: the `r`-th sign vector in the full cross-polytope flag indexed by
  `(π, s)` (`Cslib.Combinatorics.flagVec_apply`).
* `Cslib.Combinatorics.IsAltSeq`: strict sign-alternation predicate on integer sequences
  (`Cslib.Combinatorics.isAltSeq_iff`).
* `SimpleGraph.kneserGraph`: the Kneser graph `KG(n, k)` on `k`-element subsets of `Fin n`, with
  `S` and `T` adjacent iff `S ≠ T ∧ Disjoint S.1 T.1` (`SimpleGraph.kneserGraph_adj`).

## Main results

* `Cslib.Combinatorics.kyFan_odd_alternating_flags`: every antipodal labeling of
  `{-1, 0, +1}ⁿ \ {0}` with no complementary pair (`x ≼ y → lam x + lam y ≠ 0`, which implies
  zero-freeness) has an odd number of `(+)`-alternating full flags.
* `Cslib.Combinatorics.octahedral_tucker`: octahedral Tucker's lemma ([FreundTodd1981],
  [Matousek2004, Lemma 1]): if `s < n`, every antipodal labeling of `{-1, 0, +1}ⁿ \ {0}` with
  `|lam x| ≤ s` has nonzero `x ≼ y` with `lam x + lam y = 0`.
* `SimpleGraph.kneserGraph_colorable`: Kneser's explicit `(n - 2k + 2)`-coloring of `KG(n, k)`.
* `SimpleGraph.not_kneserGraph_colorable`: Matoušek's combinatorial lower bound ruling out
  `(n - 2k + 1)`-colorings of `KG(n, k)` [Matousek2004, Section 2].
* `SimpleGraph.kneserGraph_chromaticNumber`: the Lovász–Kneser theorem
  `(kneserGraph n k).chromaticNumber = ((n - 2 * k + 2 : ℕ) : ℕ∞)` [Lovasz1978].

## Scope

This module proves Ky Fan's parity theorem on the cross-polytope flag complex, octahedral Tucker's
lemma, and the exact chromatic number of Kneser graphs `KG(n, k)` over `1 ≤ k` and `2 * k ≤ n`.
Schrijver's stable Kneser subgraphs, Kneser hypergraphs (`ℤ_p`-Tucker), and topological
Borsuk–Ulam formulations are outside the scope of this file.

## References

* [R. M. Freund and M. J. Todd, *A constructive proof of Tucker's combinatorial
  lemma*][FreundTodd1981]
* [L. Lovász, *Kneser's conjecture, chromatic number, and homotopy*][Lovasz1978]
* [J. Matoušek, *A Combinatorial Proof of Kneser's Conjecture*][Matousek2004],
  Lemma 1 and Section 2
-/

public section

namespace Cslib.Combinatorics

section Helpers

/-- The `r`-th sign vector in the full flag determined by permutation `π` and signs `s`:
coordinates `i` with `(π.symm i).1 ≤ r.1` receive `some (s i)`, and all others receive `none`. -/
def flagVec {n : ℕ} (π : Equiv.Perm (Fin n)) (s : Fin n → Bool) (r : Fin n) :
    Fin n → Option Bool :=
  fun i => if (π.symm i).val ≤ r.val then some (s i) else none

/-- Entrywise characterization of `flagVec`. -/
@[simp]
theorem flagVec_apply {n : ℕ} (π : Equiv.Perm (Fin n)) (s : Fin n → Bool) (r i : Fin n) :
    flagVec π s r i = if (π.symm i).val ≤ r.val then some (s i) else none := by
  unfold flagVec
  rfl

private theorem flagVec_ne_zero {n : ℕ} (π : Equiv.Perm (Fin n)) (s : Fin n → Bool) (r : Fin n) :
    flagVec π s r ≠ fun _ => none := fun h => by
  simpa [flagVec] using congrFun h (π r)

private theorem flagVec_mono {n : ℕ} (π : Equiv.Perm (Fin n)) (s : Fin n → Bool)
    {r₁ r₂ : Fin n} (hr : r₁ ≤ r₂) :
    ∀ i, flagVec π s r₁ i ≠ none → flagVec π s r₁ i = flagVec π s r₂ i := by
  intro i hi
  by_cases h1 : (π.symm i).val ≤ r₁.val
  · simp [flagVec, h1, le_trans h1 hr]
  · simp [flagVec, h1] at hi

private theorem flagVec_neg {n : ℕ} (π : Equiv.Perm (Fin n)) (s : Fin n → Bool) (r : Fin n) :
    (fun i => (flagVec π s r i).map (!·)) = flagVec π (fun i => !(s i)) r := by
  funext i
  simp only [flagVec]
  split_ifs <;> rfl

/-- A Boolean sequence `s : Fin k → Bool` strictly alternates starting at `b`. -/
private def altBool {k : ℕ} (b : Bool) (s : Fin k → Bool) : Prop :=
  ∀ i : Fin k, s i = if i.val % 2 = 0 then b else !b

private instance {k : ℕ} (b : Bool) (s : Fin k → Bool) : Decidable (altBool b s) :=
  inferInstanceAs (Decidable (∀ i : Fin k, s i = if i.val % 2 = 0 then b else !b))

private theorem altBool_not {k : ℕ} (b : Bool) (s : Fin k → Bool) :
    altBool (!b) (fun i => !(s i)) ↔ altBool b s := by
  simp only [altBool]
  refine forall_congr' fun i => ?_
  by_cases h : i.val % 2 = 0 <;> cases b <;> cases s i <;> simp [h]

private theorem altBool_succ_iff {k : ℕ} (b : Bool) (s : Fin (k + 1) → Bool) :
    altBool b s ↔ s 0 = b ∧ altBool (!b) (s ∘ Fin.succ) := by
  simp only [altBool, Fin.forall_fin_succ, Fin.val_zero, Nat.zero_mod, ↓reduceIte,
    Function.comp_apply, Fin.val_succ]
  refine and_congr_right fun _ => forall_congr' fun i => ?_
  have hmod : (i.val + 1) % 2 = 0 ↔ i.val % 2 ≠ 0 := by omega
  by_cases h : i.val % 2 = 0 <;> simp [h, hmod]

private theorem sum_succAbove_altBool :
    ∀ {m : ℕ} (s : Fin (m + 1) → Bool),
      (∑ a : Fin (m + 1), if altBool true (s ∘ a.succAbove) then (1 : ZMod 2) else 0) =
        (if altBool true s then 1 else 0) + (if altBool false s then 1 else 0)
  | 0, s => by
    rw [Fin.sum_univ_one]
    have h0 : altBool true (s ∘ (0 : Fin 1).succAbove) := fun i => i.elim0
    have htail : ∀ b, altBool b (s ∘ Fin.succ) := fun _ i => i.elim0
    simp only [h0, ↓reduceIte, altBool_succ_iff, htail, and_true]
    cases s 0 <;> decide
  | m + 1, s => by
    rw [Fin.sum_univ_succ]
    have h0 : s ∘ (0 : Fin (m + 2)).succAbove = s ∘ Fin.succ :=
      funext fun i => by simp
    have hsucc : ∀ b : Fin (m + 1),
        altBool true (s ∘ b.succ.succAbove) ↔
          s 0 = true ∧ altBool true ((fun i => !(s i.succ)) ∘ b.succAbove) := by
      intro b
      have htail : (s ∘ b.succ.succAbove) ∘ Fin.succ = (s ∘ Fin.succ) ∘ b.succAbove :=
        funext fun j => by simp
      rw [altBool_succ_iff, htail, Bool.not_true,
        ← altBool_not false ((s ∘ Fin.succ) ∘ b.succAbove)]
      simp [Function.comp_def]
    rw [h0]
    cases hs0 : s 0 with
    | false =>
      simp [hsucc, hs0, altBool_succ_iff]
    | true =>
      have ih := sum_succAbove_altBool (fun i : Fin (m + 1) => !(s i.succ))
      have hnotT : altBool true (fun i => !(s i.succ)) ↔ altBool false (s ∘ Fin.succ) :=
        altBool_not false (s ∘ Fin.succ)
      have hnotF : altBool false (fun i => !(s i.succ)) ↔ altBool true (s ∘ Fin.succ) :=
        altBool_not true (s ∘ Fin.succ)
      simp only [hsucc, hs0, true_and]
      rw [ih]
      simp only [hnotT, hnotF, altBool_succ_iff, hs0, true_and, Bool.true_eq_false, false_and,
        ↓reduceIte, add_zero]
      exact (by decide : ∀ x y : ZMod 2, x + (y + x) = y) _ _

/-- A sequence `g : Fin k → ℤ` is `startPos`-alternating if its values are nonzero, have pairwise
distinct absolute values, and alternate signs starting with `startPos` when sorted by `natAbs`. -/
def IsAltSeq {k : ℕ} (startPos : Bool) (g : Fin k → ℤ) : Prop :=
  (∀ i, g i ≠ 0) ∧
  ∃ e : Fin k ≃ Fin k,
    (∀ a b : Fin k, a < b → (g (e a)).natAbs < (g (e b)).natAbs) ∧
    ∀ a : Fin k, decide (0 < g (e a)) = if a.val % 2 = 0 then startPos else !startPos

/-- Unfolding characterization of `IsAltSeq`. -/
theorem isAltSeq_iff {k : ℕ} (startPos : Bool) (g : Fin k → ℤ) :
    IsAltSeq startPos g ↔
      (∀ i, g i ≠ 0) ∧
      ∃ e : Fin k ≃ Fin k,
        (∀ a b : Fin k, a < b → (g (e a)).natAbs < (g (e b)).natAbs) ∧
        ∀ a : Fin k, decide (0 < g (e a)) = if a.val % 2 = 0 then startPos else !startPos := by
  unfold IsAltSeq
  rfl

private theorem IsAltSeq.injective_natAbs {k : ℕ} {b : Bool} {g : Fin k → ℤ}
    (h : IsAltSeq b g) : Function.Injective (fun i => (g i).natAbs) := by
  rcases h with ⟨_, e, hmono, _⟩
  have hstrict : StrictMono (fun a => (g (e a)).natAbs) := fun _ _ hab => hmono _ _ hab
  intro i j hij
  exact e.symm.injective (hstrict.injective (by simpa using hij))

/-- Negating every entry of a sequence flips the starting sign of `IsAltSeq`. -/
theorem IsAltSeq_neg {k : ℕ} (startPos : Bool) (g : Fin k → ℤ) :
    IsAltSeq (!startPos) (fun i => -g i) ↔ IsAltSeq startPos g := by
  have hmp : ∀ (b : Bool) (h : Fin k → ℤ), IsAltSeq b h → IsAltSeq (!b) (fun i => -h i) := by
    rintro b h ⟨hne, e, hmono, halt⟩
    refine ⟨fun i => neg_ne_zero.mpr (hne i), e, fun a c hac => by simpa using hmono a c hac,
      fun a => ?_⟩
    have ha := hne (e a)
    have hdec : decide (0 < -h (e a)) = !(decide (0 < h (e a))) := by
      by_cases hp : 0 < h (e a)
      · rw [decide_eq_true hp, decide_eq_false (by omega)]
        rfl
      · rw [decide_eq_false hp, decide_eq_true (by omega)]
        rfl
    rw [hdec, halt a]
    split_ifs <;> simp
  exact ⟨fun h => by simpa using hmp (!startPos) (fun i => -g i) h, hmp startPos g⟩

private theorem IsAltSeq_comp_equiv {k : ℕ} (b : Bool) (g : Fin k → ℤ) (σ : Fin k ≃ Fin k) :
    IsAltSeq b (g ∘ σ) ↔ IsAltSeq b g :=
  ⟨fun ⟨hne, e, hmono, halt⟩ => ⟨fun i => by simpa using hne (σ.symm i), e.trans σ, hmono, halt⟩,
   fun ⟨hne, e, hmono, halt⟩ => ⟨fun i => hne (σ i), e.trans σ.symm,
     fun a c hac => by simpa using hmono a c hac, fun a => by simpa using halt a⟩⟩

private theorem IsAltSeq_iff_altBool_of_sort {k : ℕ} (b : Bool) (g : Fin k → ℤ)
    (hne : ∀ i, g i ≠ 0) (e : Fin k ≃ Fin k)
    (hmono : StrictMono (fun a => (g (e a)).natAbs)) :
    IsAltSeq b g ↔ altBool b (fun a => decide (0 < g (e a))) := by
  refine ⟨fun ⟨_, e', hmono', halt'⟩ => ?_, fun halt => ⟨hne, e, fun _ _ h => hmono h, halt⟩⟩
  have hstrict' : StrictMono ((fun i => (g i).natAbs) ∘ e') := fun _ _ h => hmono' _ _ h
  have hcomp : (fun i => (g i).natAbs) ∘ e' = (fun i => (g i).natAbs) ∘ e :=
    Tuple.unique_monotone hstrict'.monotone
      (show StrictMono ((fun i => (g i).natAbs) ∘ e) from hmono).monotone
  have heq : e' = e := by
    ext a
    have ha : (g (e (e.symm (e' a)))).natAbs = (g (e a)).natAbs := by
      simpa [Equiv.apply_symm_apply] using congrFun hcomp a
    exact congrArg Fin.val (e.symm.injective (by simpa using hmono.injective ha))
  rwa [← heq]

/-- Given a bijection `σ₀ : Fin (m + 1) ≃ Fin (m + 1)` with `σ₀ a = r`, restricts `σ₀` to a
bijection `Fin m ≃ Fin m` intertwining `a.succAbove` and `r.succAbove`. -/
private def succAboveCompEquiv {m : ℕ} (σ₀ : Fin (m + 1) ≃ Fin (m + 1)) (a r : Fin (m + 1))
    (hσ₀ : σ₀ a = r) : Fin m ≃ Fin m :=
  (finSuccAboveEquiv a).trans
    ((Equiv.subtypeEquiv σ₀ fun _ => by simp [← hσ₀]).trans (finSuccAboveEquiv r).symm)

private theorem succAbove_succAboveCompEquiv {m : ℕ} (σ₀ : Fin (m + 1) ≃ Fin (m + 1))
    (a r : Fin (m + 1)) (hσ₀ : σ₀ a = r) (j : Fin m) :
    r.succAbove (succAboveCompEquiv σ₀ a r hσ₀ j) = σ₀ (a.succAbove j) := by
  have h := (finSuccAboveEquiv r).apply_symm_apply
    ⟨σ₀ (a.succAbove j), by simp [← hσ₀, Fin.succAbove_ne]⟩
  exact congrArg Subtype.val h

/-- **Flag alternating-ridge parity law.** For any `f : Fin (m + 1) → ℤ` with no complementary
pair (`f i + f j ≠ 0`, which implies `f i ≠ 0`), the number of `(+)`-alternating `m`-element
sub-sequences equals `1[f is (+)-alternating] + 1[f is (-)-alternating]` in `ZMod 2`. -/
theorem sum_succAbove_IsAltSeq {m : ℕ} (f : Fin (m + 1) → ℤ)
    (hnocomp : ∀ i j, f i + f j ≠ 0) :
    letI := Classical.decPred fun r : Fin (m + 1) => IsAltSeq true (f ∘ r.succAbove)
    letI := Classical.dec (IsAltSeq true f)
    letI := Classical.dec (IsAltSeq false f)
    (∑ r : Fin (m + 1), if IsAltSeq true (f ∘ r.succAbove) then (1 : ZMod 2) else 0) =
      (if IsAltSeq true f then 1 else 0) + (if IsAltSeq false f then 1 else 0) := by
  classical
  have hne : ∀ i, f i ≠ 0 := fun i h => hnocomp i i (by simp [h])
  by_cases hinj : Function.Injective (fun i => (f i).natAbs)
  · let e := Tuple.sort (fun i => (f i).natAbs)
    have hmono : StrictMono (fun a => (f (e a)).natAbs) :=
      (Tuple.monotone_sort (fun i => (f i).natAbs)).strictMono_of_injective (hinj.comp e.injective)
    rw [← Equiv.sum_comp e]
    have hiff : ∀ a : Fin (m + 1),
        IsAltSeq true (f ∘ (e a).succAbove) ↔
          altBool true ((fun x => decide (0 < f (e x))) ∘ a.succAbove) := by
      intro a
      let eσ := succAboveCompEquiv e a (e a) rfl
      have hcomp : (f ∘ (e a).succAbove) ∘ eσ = (f ∘ e) ∘ a.succAbove :=
        funext fun j => congrArg f (succAbove_succAboveCompEquiv e a (e a) rfl j)
      rw [← IsAltSeq_comp_equiv true _ eσ, hcomp]
      exact IsAltSeq_iff_altBool_of_sort true _ (fun _ => hne _) (Equiv.refl _)
        (hmono.comp (Fin.strictMono_succAbove a))
    simp only [hiff, IsAltSeq_iff_altBool_of_sort _ f hne e hmono]
    exact sum_succAbove_altBool (fun a => decide (0 < f (e a)))
  · -- Not injective on `natAbs`: pick `u ≠ v` with `f u = f v`.
    have hnot : ∀ b : Bool, ¬ IsAltSeq b f := fun _ h => hinj h.injective_natAbs
    simp only [hnot, ↓reduceIte, add_zero]
    obtain ⟨u, v, huv, habs⟩ : ∃ u v, u ≠ v ∧ (f u).natAbs = (f v).natAbs := by
      by_contra h
      push Not at h
      exact hinj fun u v h' => by_contra fun hne' => h u v hne' h'
    have hfeq : f u = f v := by
      have hnc := hnocomp u v
      have := Int.natAbs_eq_natAbs_iff.mp habs
      omega
    have hzero : ∀ r : Fin (m + 1), r ∉ ({u, v} : Finset _) →
        ¬ IsAltSeq true (f ∘ r.succAbove) := by
      intro r hr halt
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
      obtain ⟨iu, hiu⟩ := Fin.exists_succAbove_eq (Ne.symm hr.1)
      obtain ⟨iv, hiv⟩ := Fin.exists_succAbove_eq (Ne.symm hr.2)
      exact huv (by
        rw [← hiu, ← hiv, halt.injective_natAbs (a₁ := iu) (a₂ := iv) (by simp [hiu, hiv, habs])])
    have hsymm : IsAltSeq true (f ∘ u.succAbove) ↔ IsAltSeq true (f ∘ v.succAbove) := by
      let eσ := succAboveCompEquiv (Equiv.swap u v) v u (Equiv.swap_apply_right u v)
      have hcomp : (f ∘ u.succAbove) ∘ eσ = f ∘ v.succAbove := by
        funext j
        simp only [Function.comp_apply, eσ, succAbove_succAboveCompEquiv]
        by_cases h1 : v.succAbove j = u
        · rw [h1, Equiv.swap_apply_left]
          exact hfeq.symm
        · rw [Equiv.swap_apply_of_ne_of_ne h1 (Fin.succAbove_ne v j)]
      rw [← IsAltSeq_comp_equiv true _ eσ, hcomp]
    rw [← Finset.sum_subset (Finset.subset_univ ({u, v} : Finset _))
        (fun r _ hr => by simp [hzero r hr]),
      Finset.sum_pair huv]
    simp only [hsymm]
    exact (by decide : ∀ x : ZMod 2, x + x = 0) _

end Helpers

/-! ### Ky Fan's parity theorem and octahedral Tucker's lemma -/

open scoped Classical in
private theorem kyFan_odd_alternating_flags_aux :
    ∀ {n : ℕ} (lam : (Fin n → Option Bool) → ℤ)
      (_hanti : ∀ x, x ≠ (fun _ => none) → lam (fun i => (x i).map (!·)) = -lam x)
      (_hnocomp : ∀ x y, x ≠ (fun _ => none) → y ≠ (fun _ => none) →
        (∀ i, x i ≠ none → x i = y i) → lam x + lam y ≠ 0),
      (∑ fs : Equiv.Perm (Fin n) × (Fin n → Bool),
        if IsAltSeq true (fun r : Fin n => lam (flagVec fs.1 fs.2 r)) then (1 : ZMod 2) else 0) = 1
  | 0, lam, _, _ => by
    have hall : ∀ fs : Equiv.Perm (Fin 0) × (Fin 0 → Bool),
        IsAltSeq true (fun r : Fin 0 => lam (flagVec fs.1 fs.2 r)) := fun _ =>
      ⟨fun i => i.elim0, Equiv.refl _, fun a => a.elim0, fun a => a.elim0⟩
    simp [hall]
  | m + 1, lam, hanti, hnocomp => by
    classical
    let n := m + 1
    let isEq : (Equiv.Perm (Fin n) × (Fin n → Bool)) × Fin n → Prop :=
      fun ⟨⟨π, _⟩, r⟩ => r = Fin.last m ∧ π (Fin.last m) = Fin.last m
    let w : (Equiv.Perm (Fin n) × (Fin n → Bool)) × Fin n → ZMod 2 :=
      fun ⟨⟨π, s⟩, r⟩ =>
        if s (Fin.last m) = true ∧
            IsAltSeq true (fun j : Fin m => lam (flagVec π s (r.succAbove j)))
        then 1 else 0
    -- Way 1: Sum `w` by flag `(π, s)` using `sum_succAbove_IsAltSeq` and antipodal negation.
    have hway1 : (∑ p, w p) =
        ∑ fs : Equiv.Perm (Fin n) × (Fin n → Bool),
          if IsAltSeq true (fun r => lam (flagVec fs.1 fs.2 r)) then (1 : ZMod 2) else 0 := by
      rw [Fintype.sum_prod_type]
      have hflag : ∀ fs : Equiv.Perm (Fin n) × (Fin n → Bool),
          (∑ r : Fin n, w (fs, r)) =
            (if fs.2 (Fin.last m) = true ∧ IsAltSeq true (fun r => lam (flagVec fs.1 fs.2 r))
              then (1 : ZMod 2) else 0) +
            (if fs.2 (Fin.last m) = true ∧ IsAltSeq false (fun r => lam (flagVec fs.1 fs.2 r))
              then (1 : ZMod 2) else 0) := by
        rintro ⟨π, s⟩
        by_cases hs : s (Fin.last m) = true
        · simp only [w, hs, true_and]
          refine sum_succAbove_IsAltSeq (fun r => lam (flagVec π s r)) fun r₁ r₂ => ?_
          rcases le_total r₁ r₂ with hle | hle
          · exact hnocomp _ _ (flagVec_ne_zero _ _ _) (flagVec_ne_zero _ _ _)
              (flagVec_mono π s hle)
          · rw [add_comm]
            exact hnocomp _ _ (flagVec_ne_zero _ _ _) (flagVec_ne_zero _ _ _)
              (flagVec_mono π s hle)
        · simp [w, hs]
      simp_rw [hflag]
      rw [Finset.sum_add_distrib]
      let negFlag : Equiv.Perm (Fin n) × (Fin n → Bool) ≃ Equiv.Perm (Fin n) × (Fin n → Bool) :=
        { toFun := fun p => (p.1, fun i => !(p.2 i))
          invFun := fun p => (p.1, fun i => !(p.2 i))
          left_inv := fun ⟨_, _⟩ => Prod.ext rfl (funext fun _ => Bool.not_not _)
          right_inv := fun ⟨_, _⟩ => Prod.ext rfl (funext fun _ => Bool.not_not _) }
      have hneg :
          (∑ fs : Equiv.Perm (Fin n) × (Fin n → Bool),
            if fs.2 (Fin.last m) = true ∧ IsAltSeq false (fun r => lam (flagVec fs.1 fs.2 r))
            then (1 : ZMod 2) else 0) =
          ∑ fs : Equiv.Perm (Fin n) × (Fin n → Bool),
            if fs.2 (Fin.last m) ≠ true ∧ IsAltSeq true (fun r => lam (flagVec fs.1 fs.2 r))
            then (1 : ZMod 2) else 0 := by
        rw [← Equiv.sum_comp negFlag]
        refine Finset.sum_congr rfl fun ⟨π, s⟩ _ => ?_
        have hlam : (fun r => lam (flagVec π (fun i => !(s i)) r)) =
            fun r => -lam (flagVec π s r) := funext fun r => by
          rw [← flagVec_neg, hanti _ (flagVec_ne_zero _ _ _)]
        have halt_neg :
            IsAltSeq false (fun r => lam (flagVec π (fun i => !(s i)) r)) ↔
              IsAltSeq true (fun r => lam (flagVec π s r)) := by
          rw [hlam]
          exact IsAltSeq_neg true (fun r => lam (flagVec π s r))
        have hs_neg : (!(s (Fin.last m)) = true) ↔ s (Fin.last m) ≠ true := by
          cases s (Fin.last m) <;> decide
        exact if_congr (and_congr hs_neg halt_neg) rfl rfl
      rw [hneg, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun fs _ => ?_
      by_cases hs : fs.2 (Fin.last m) = true <;> simp [hs]
    -- Way 2a: Pair all non-equatorial ridges via an explicit fixed-point-free involution `τ`.
    let τ : (Equiv.Perm (Fin n) × (Fin n → Bool)) × Fin n →
        (Equiv.Perm (Fin n) × (Fin n → Bool)) × Fin n :=
      fun ⟨⟨π, s⟩, r⟩ =>
        if hlt : r.val < m then
          ((π * Equiv.swap r ⟨r.val + 1, by omega⟩, s), r)
        else
          ((π, Function.update s (π (Fin.last m)) (!(s (π (Fin.last m))))), r)
    have hτ_inv : ∀ p, τ (τ p) = p := by
      rintro ⟨⟨π, s⟩, r⟩
      dsimp only [τ]
      split_ifs with hlt
      · refine Prod.ext (Prod.ext ?_ rfl) rfl
        ext i
        simp [Equiv.Perm.mul_def]
      · refine Prod.ext (Prod.ext rfl (funext fun i => ?_)) rfl
        by_cases hi : i = π (Fin.last m) <;> simp [hi]
    have hτ_fpf : ∀ p, τ p ≠ p := by
      rintro ⟨⟨π, s⟩, r⟩ heq
      dsimp only [τ] at heq
      split_ifs at heq with hlt
      · have hval := congrFun (congrArg DFunLike.coe (Prod.mk.inj (Prod.mk.inj heq).1).1) r
        simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left] at hval
        have hfin : (⟨r.val + 1, by omega⟩ : Fin n) = r := π.injective hval
        fin_index
      · have hval := congrFun (Prod.mk.inj (Prod.mk.inj heq).1).2 (π (Fin.last m))
        simp only [Function.update_self] at hval
        cases h : s (π (Fin.last m)) <;> simp [h] at hval
    have hτ_ridge : ∀ p, ¬ isEq p → ¬ isEq (τ p) ∧ w (τ p) = w p := by
      rintro ⟨⟨π, s⟩, r⟩ hp
      dsimp only [τ]
      split_ifs with hlt
      · refine ⟨fun ⟨hr, _⟩ => by simp [hr] at hlt, ?_⟩
        have hfv : ∀ j : Fin m,
            flagVec (π * Equiv.swap r ⟨r.val + 1, by omega⟩) s (r.succAbove j) =
              flagVec π s (r.succAbove j) := fun j => funext fun i => by
          let r' : Fin n := ⟨r.val + 1, by omega⟩
          have hne : (r.succAbove j).val ≠ r.val := fun h => Fin.succAbove_ne r j (Fin.ext h)
          have hiff : ((Equiv.swap r r') (π.symm i)).val ≤ (r.succAbove j).val ↔
              (π.symm i).val ≤ (r.succAbove j).val := by
            rcases eq_or_ne (π.symm i) r with h1 | h1
            · rw [h1, Equiv.swap_apply_left]
              dsimp only [r']
              omega
            · rcases eq_or_ne (π.symm i) r' with h2 | h2
              · rw [h2, Equiv.swap_apply_right]
                dsimp only [r']
                omega
              · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
          simp only [flagVec, Equiv.Perm.mul_def, Equiv.symm_trans_apply, Equiv.symm_swap]
          exact ite_congr (propext hiff) (fun _ => rfl) (fun _ => rfl)
        simp only [w, hfv]
      · have hr_last : r = Fin.last m := by fin_index [n]
        have hπ_ne : π (Fin.last m) ≠ Fin.last m := fun h => hp ⟨hr_last, h⟩
        refine ⟨hp, ?_⟩
        have hfv : ∀ j : Fin m,
            flagVec π (Function.update s (π (Fin.last m)) (!(s (π (Fin.last m))))) (r.succAbove j) =
              flagVec π s (r.succAbove j) := fun j => funext fun i => by
          simp only [flagVec]
          split_ifs with hi
          · congr 1
            have hne_i : i ≠ π (Fin.last m) := fun heq => by
              rw [heq, Equiv.symm_apply_apply, hr_last, Fin.succAbove_last] at hi
              fin_index
            exact Function.update_of_ne hne_i _ _
          · rfl
        simp only [w, hfv, Function.update_of_ne hπ_ne.symm]
    have hnonEq : (∑ p, if ¬ isEq p then w p else 0) = 0 := by
      refine Finset.sum_involution (fun p _ => τ p) ?_ (fun p _ _ => hτ_fpf p)
        (fun _ _ => Finset.mem_univ _) (fun p _ => hτ_inv p)
      intro p _
      by_cases h : isEq p
      · have hτ : isEq (τ p) := by
          rcases p with ⟨⟨π, s⟩, r⟩
          rcases h with ⟨rfl, hπ⟩
          simp [τ, isEq, hπ]
        simp [h, hτ]
      · obtain ⟨hτ, hw⟩ := hτ_ridge p h
        simp only [h, hτ, not_false_eq_true, ↓reduceIte, hw]
        exact (by decide : ∀ x : ZMod 2, x + x = 0) _
    -- Way 2b: Biject equatorial ridges onto `m`-dimensional flags via `finSuccEquivLast`.
    let embedVec : (Fin m → Option Bool) → (Fin n → Option Bool) := fun x => Fin.snoc x none
    let lamE : (Fin m → Option Bool) → ℤ := fun x => lam (embedVec x)
    have hsnoc_ne : ∀ x : Fin m → Option Bool, x ≠ (fun _ => none) →
        embedVec x ≠ (fun _ => none) := fun x hx heq =>
      hx (funext fun i => by simpa [embedVec] using congrFun heq i.castSucc)
    have hlamE_anti : ∀ x, x ≠ (fun _ => none) → lamE (fun i => (x i).map (!·)) = -lamE x := by
      intro x hx
      have hsnoc : embedVec (fun i => (x i).map (!·)) = fun i => (embedVec x i).map (!·) :=
        funext fun i => Fin.lastCases (by simp [embedVec]) (fun j => by simp [embedVec]) i
      simpa only [lamE, hsnoc] using hanti _ (hsnoc_ne x hx)
    have hlamE_nocomp : ∀ x y, x ≠ (fun _ => none) → y ≠ (fun _ => none) →
        (∀ i, x i ≠ none → x i = y i) → lamE x + lamE y ≠ 0 := fun x y hx hy hle =>
      hnocomp _ _ (hsnoc_ne x hx) (hsnoc_ne y hy) fun i hi =>
        Fin.lastCases (by simp [embedVec])
          (fun j hj => by simpa [embedVec] using hle j (by simpa [embedVec] using hj)) i hi
    have hEq : (∑ p, if isEq p then w p else 0) =
        ∑ fs : Equiv.Perm (Fin m) × (Fin m → Bool),
          if IsAltSeq true (fun j => lamE (flagVec fs.1 fs.2 j)) then (1 : ZMod 2) else 0 := by
      let decomp : Equiv.Perm (Fin n) ≃ Option (Fin m) × Equiv.Perm (Fin m) :=
        (Equiv.permCongr finSuccEquivLast).trans Equiv.Perm.decomposeOption
      let snocEquiv : (Fin m → Bool) × Bool ≃ (Fin n → Bool) :=
        { toFun := fun p => Fin.snoc p.1 p.2
          invFun := fun s => (s ∘ Fin.castSucc, s (Fin.last m))
          left_inv := fun ⟨_, _⟩ => Prod.ext (funext fun _ => by simp) (by simp)
          right_inv := fun _ => funext fun i => Fin.lastCases (by simp) (fun _ => by simp) i }
      have hdecomp_last : ∀ o π₀, decomp.symm (o, π₀) (Fin.last m) = finSuccEquivLast.symm o :=
        fun _ _ => by simp [decomp, Equiv.permCongr_def]
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      have hr : ∀ (π : Equiv.Perm (Fin n)) (s : Fin n → Bool),
          (∑ r : Fin n, if isEq ((π, s), r) then w ((π, s), r) else 0) =
            if π (Fin.last m) = Fin.last m then w ((π, s), Fin.last m) else 0 := fun π s => by
        rw [Finset.sum_eq_single (Fin.last m) (fun r _ hr => by simp [isEq, hr]) (by simp)]
        simp [isEq]
      simp_rw [hr]
      rw [← Equiv.sum_comp decomp.symm, Fintype.sum_prod_type]
      simp_rw [hdecomp_last, Equiv.symm_apply_eq, finSuccEquivLast_last]
      rw [Finset.sum_eq_single (none : Option (Fin m))
          (fun o _ ho => by simp [ho]) (by simp)]
      simp only [↓reduceIte]
      refine Finset.sum_congr rfl fun π₀ _ => ?_
      rw [← Equiv.sum_comp snocEquiv, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun s₀ _ => ?_
      rw [Finset.sum_eq_single true (fun b _ hb => by simp [w, snocEquiv, hb]) (by simp)]
      have hfv : ∀ j : Fin m,
          flagVec (decomp.symm (none, π₀)) (Fin.snoc s₀ true) ((Fin.last m).succAbove j) =
            embedVec (flagVec π₀ s₀ j) := fun j => funext fun i => by
        refine Fin.lastCases ?_ (fun k => ?_) i <;>
          simp [flagVec, embedVec, decomp, Equiv.permCongr_def, Equiv.Perm.mul_def,
            ← Equiv.optionCongr_symm, Fin.succAbove_last]
      simp only [w, snocEquiv, Equiv.coe_fn_mk, Fin.snoc_last, true_and, hfv, lamE]
    have hsplit : (∑ p, w p) =
        (∑ p, if isEq p then w p else 0) + (∑ p, if ¬ isEq p then w p else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => by by_cases h : isEq p <;> simp [h]
    rw [← hway1, hsplit, hnonEq, add_zero, hEq]
    exact kyFan_odd_alternating_flags_aux (n := m) lamE hlamE_anti hlamE_nocomp

/-- **Sign-vector Ky Fan parity theorem.** Let `lam : (Fin n → Option Bool) → ℤ` be antipodal
(`lam (map (!·) x) = -lam x`) on nonzero sign vectors and without any complementary pair
(`x ≼ y → lam x + lam y ≠ 0`, which implies `lam x ≠ 0`). Then the number of `(+)`-alternating
full flags `(π, s) : Equiv.Perm (Fin n) × (Fin n → Bool)` is **odd**. -/
theorem kyFan_odd_alternating_flags {n : ℕ} (lam : (Fin n → Option Bool) → ℤ)
    (hanti : ∀ x, x ≠ (fun _ => none) → lam (fun i => (x i).map (!·)) = -lam x)
    (hnocomp : ∀ x y, x ≠ (fun _ => none) → y ≠ (fun _ => none) →
      (∀ i, x i ≠ none → x i = y i) → lam x + lam y ≠ 0)
    [DecidablePred fun fs : Equiv.Perm (Fin n) × (Fin n → Bool) =>
      IsAltSeq true (fun r : Fin n => lam (flagVec fs.1 fs.2 r))] :
    (Finset.univ.filter fun fs : Equiv.Perm (Fin n) × (Fin n → Bool) =>
      IsAltSeq true (fun r : Fin n => lam (flagVec fs.1 fs.2 r))).card % 2 = 1 := by
  rw [← Nat.odd_iff, ← ZMod.natCast_eq_one_iff_odd, Finset.card_filter, Nat.cast_sum]
  convert kyFan_odd_alternating_flags_aux lam hanti hnocomp using 2 with fs
  split_ifs <;> simp

/-- **Octahedral Tucker's lemma** ([FreundTodd1981], [Matousek2004, Lemma 1]). If `s < n` and
`lam : (Fin n → Option Bool) → ℤ` is antipodal on nonzero sign vectors with `(lam x).natAbs ≤ s`,
then there exist nonzero `x, y` with `x ≼ y` and `lam x + lam y = 0` (when `lam` is zero-free,
this yields a complementary pair `x ≺ y` of opposite nonzero signs). -/
theorem octahedral_tucker {n s : ℕ} (hs : s < n)
    (lam : (Fin n → Option Bool) → ℤ)
    (hanti : ∀ x, x ≠ (fun _ => none) → lam (fun i => (x i).map (!·)) = -lam x)
    (hbound : ∀ x, x ≠ (fun _ => none) → (lam x).natAbs ≤ s) :
    ∃ x y : Fin n → Option Bool,
      x ≠ (fun _ => none) ∧ y ≠ (fun _ => none) ∧
      (∀ i, x i ≠ none → x i = y i) ∧
      lam x + lam y = 0 := by
  classical
  by_contra hno
  push Not at hno
  have hodd := kyFan_odd_alternating_flags lam hanti hno
  have hpos : 0 < (Finset.univ.filter fun fs : Equiv.Perm (Fin n) × (Fin n → Bool) =>
      IsAltSeq true (fun r => lam (flagVec fs.1 fs.2 r))).card := by omega
  obtain ⟨⟨π, sg⟩, hmem⟩ := Finset.card_pos.mp hpos
  have halt : IsAltSeq true (fun r => lam (flagVec π sg r)) := (Finset.mem_filter.mp hmem).2
  have hinj : Function.Injective fun r : Fin n =>
      (⟨(lam (flagVec π sg r)).natAbs - 1, by
        have hpos_r : 0 < (lam (flagVec π sg r)).natAbs := Int.natAbs_pos.mpr (halt.1 r)
        have hle_r := hbound _ (flagVec_ne_zero π sg r)
        omega⟩ : Fin s) := by
    intro r₁ r₂ heq
    have h1 : 0 < (lam (flagVec π sg r₁)).natAbs := Int.natAbs_pos.mpr (halt.1 r₁)
    have h2 : 0 < (lam (flagVec π sg r₂)).natAbs := Int.natAbs_pos.mpr (halt.1 r₂)
    have hval : (lam (flagVec π sg r₁)).natAbs - 1 = (lam (flagVec π sg r₂)).natAbs - 1 :=
      congrArg Fin.val heq
    exact halt.injective_natAbs
      (show (lam (flagVec π sg r₁)).natAbs = (lam (flagVec π sg r₂)).natAbs by omega)
  have hle := Fintype.card_le_of_injective _ hinj
  simp only [Fintype.card_fin] at hle
  omega

end Cslib.Combinatorics

/-! ### The Kneser graph and Lovász–Kneser theorem -/

namespace SimpleGraph

/-- The **Kneser graph** `KG(n, k)` on `k`-element subsets of `Fin n`, where two distinct
`k`-subsets are adjacent iff they are disjoint (`S ≠ T ∧ Disjoint S.1 T.1`, irreflexive even at
`k = 0`). -/
def kneserGraph (n k : ℕ) : SimpleGraph {S : Finset (Fin n) // S.card = k} where
  Adj S T := S ≠ T ∧ Disjoint S.val T.val
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Two vertices of `kneserGraph n k` are adjacent iff they are distinct and disjoint. -/
@[simp]
theorem kneserGraph_adj {n k : ℕ} (S T : {S : Finset (Fin n) // S.card = k}) :
    (kneserGraph n k).Adj S T ↔ S ≠ T ∧ Disjoint S.val T.val := by
  unfold kneserGraph
  exact Iff.rfl

/-- **Kneser's upper bound (1955).** For `2 * k ≤ n`, the Kneser graph `KG(n, k)` is
`(n - 2 * k + 2)`-colorable. -/
theorem kneserGraph_colorable {n k : ℕ} (hn : 2 * k ≤ n) :
    (kneserGraph n k).Colorable (n - 2 * k + 2) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine ⟨SimpleGraph.Coloring.mk (fun _ => ⟨0, by omega⟩) fun {S T} hAdj _ => ?_⟩
    have hST : S = T := Subtype.ext
      ((Finset.card_eq_zero.mp S.property).trans (Finset.card_eq_zero.mp T.property).symm)
    exact (kneserGraph n 0).loopless.irrefl S (hST ▸ hAdj)
  have hne : ∀ U : {S : Finset (Fin n) // S.card = k}, U.val.Nonempty := fun U =>
    Finset.card_pos.mp (by rw [U.property]; omega)
  refine ⟨SimpleGraph.Coloring.mk (fun S =>
    ⟨min (S.val.min' (hne S)).val (n - 2 * k + 1), by omega⟩) ?_⟩
  intro S T hAdj heq
  have hdisj : Disjoint S.val T.val := (kneserGraph_adj S T).mp hAdj |>.2
  have hmin_eq :
      min (S.val.min' (hne S)).val (n - 2 * k + 1) =
      min (T.val.min' (hne T)).val (n - 2 * k + 1) :=
    congrArg Fin.val heq
  set a := S.val.min' (hne S)
  set b := T.val.min' (hne T)
  by_cases ha : a.val < n - 2 * k + 1
  · have hab : a = b := Fin.ext (by omega)
    have haS : a ∈ S.val := Finset.min'_mem S.val (hne S)
    have hbT : b ∈ T.val := Finset.min'_mem T.val (hne T)
    exact Finset.disjoint_left.mp hdisj haS (hab ▸ hbT)
  · -- Both `S` and `T` lie in `{i : Fin n | n - 2k + 1 ≤ i}`, injecting into `Fin (2k - 1)`.
    have hsub : ∀ i ∈ S.val ∪ T.val, n - 2 * k + 1 ≤ i.val := by
      intro i hi
      rcases Finset.mem_union.mp hi with hS | hT
      · have := Finset.min'_le S.val i hS
        omega
      · have := Finset.min'_le T.val i hT
        omega
    have hle : (S.val ∪ T.val).card ≤ (Finset.univ : Finset (Fin (2 * k - 1))).card := by
      refine Finset.card_le_card_of_injOn (fun i => ⟨i.val - (n - 2 * k + 1), by omega⟩)
        (fun _ _ => Finset.mem_univ _) ?_
      intro i hi j hj h
      have hi' := hsub i hi
      have hj' := hsub j hj
      have hval : i.val - (n - 2 * k + 1) = j.val - (n - 2 * k + 1) := congrArg Fin.val h
      exact Fin.ext (by omega)
    rw [Finset.card_union_of_disjoint hdisj, S.property, T.property, Finset.card_univ,
      Fintype.card_fin] at hle
    omega

/-- **Matoušek's combinatorial lower bound (2004)** [Matousek2004, Section 2]. For `1 ≤ k` and
`2 * k ≤ n`, the Kneser graph `KG(n, k)` is NOT `(n - 2 * k + 1)`-colorable. -/
theorem not_kneserGraph_colorable {n k : ℕ} (hk : 1 ≤ k) (hn : 2 * k ≤ n) :
    ¬ (kneserGraph n k).Colorable (n - 2 * k + 1) := by
  classical
  rintro ⟨c⟩
  -- Sign-fiber and support sets of a sign vector `x : Fin n → Option Bool`.
  let signSet (x : Fin n → Option Bool) (b : Bool) : Finset (Fin n) :=
    Finset.univ.filter fun i => x i = some b
  let suppSet (x : Fin n → Option Bool) : Finset (Fin n) :=
    Finset.univ.filter fun i => x i ≠ none
  have hdisj_sign : ∀ x b, Disjoint (signSet x b) (signSet x (!b)) := fun x b =>
    Finset.disjoint_filter.mpr fun _ _ h1 h2 => by
      rw [h1] at h2
      cases b <;> simp at h2
  have hsupp_eq : ∀ x, suppSet x = signSet x true ∪ signSet x false := fun x => by
    ext i
    simp only [suppSet, signSet, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    cases x i with
    | none => simp
    | some b => cases b <;> simp
  have hneg_sign : ∀ x b, signSet (fun i => (x i).map (!·)) b = signSet x (!b) := fun x b => by
    ext i
    simp only [signSet, Finset.mem_filter, Finset.mem_univ, true_and]
    cases x i with
    | none => simp
    | some b' => cases b <;> cases b' <;> simp
  have hneg_supp : ∀ x, suppSet (fun i => (x i).map (!·)) = suppSet x := fun x => by
    ext i
    simp only [suppSet, Finset.mem_filter, Finset.mem_univ, true_and]
    cases x i <;> simp
  have hsupp_ne : ∀ x, x ≠ (fun _ => none) → (suppSet x).Nonempty := fun x hx => by
    by_contra hemp
    apply hx
    funext i
    by_contra hi
    exact hemp ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  -- Maximum color (+1) on `k`-subsets of `A ⊆ Fin n`, or `0` if `|A| < k`.
  let maxCol (A : Finset (Fin n)) : ℕ :=
    (A.powersetCard k).sup fun S => if h : S.card = k then (c ⟨S, h⟩).val + 1 else 0
  have hmaxCol_pos_of_le : ∀ {A}, k ≤ A.card → 0 < maxCol A := fun hle => by
    obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hle
    have hle_sup := Finset.le_sup (f := fun T : Finset (Fin n) =>
      if h : T.card = k then (c ⟨T, h⟩).val + 1 else 0)
      (Finset.mem_powersetCard.mpr ⟨hSsub, hScard⟩)
    simp only [hScard, ↓reduceDIte] at hle_sup
    exact Nat.lt_of_lt_of_le (Nat.succ_pos _) hle_sup
  have hmaxCol_le : ∀ A, maxCol A ≤ n - 2 * k + 1 := fun A =>
    Finset.sup_le fun S _ => by split_ifs with h <;> [exact (c ⟨S, h⟩).isLt; omega]
  have hmaxCol_ne_of_disjoint : ∀ A B, Disjoint A B → 0 < maxCol A → maxCol A ≠ maxCol B := by
    intro A B hdisj hpos heq
    have hwit : ∀ X, 0 < maxCol X →
        ∃ S : {S : Finset (Fin n) // S.card = k}, S.val ⊆ X ∧ (c S).val + 1 = maxCol X := by
      intro X hX
      have hne : (X.powersetCard k).Nonempty := Finset.ne_empty_iff_nonempty.mp fun hemp => by
        simp [maxCol, hemp] at hX
      obtain ⟨S, hSmem, hSmax⟩ := Finset.exists_mem_eq_sup (X.powersetCard k) hne
        (fun T => if h : T.card = k then (c ⟨T, h⟩).val + 1 else 0)
      rcases Finset.mem_powersetCard.mp hSmem with ⟨hSsub, hScard⟩
      exact ⟨⟨S, hScard⟩, hSsub, by simp only [maxCol, hSmax, hScard, ↓reduceDIte]⟩
    obtain ⟨S, hSA, hSc⟩ := hwit A hpos
    obtain ⟨T, hTB, hTc⟩ := hwit B (heq ▸ hpos)
    have hST_disj : Disjoint S.val T.val := Disjoint.mono hSA hTB hdisj
    have hST_ne : S ≠ T := fun h => by
      subst h
      obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega : 0 < S.val.card)
      exact Finset.disjoint_left.mp hST_disj hi hi
    exact c.valid ((kneserGraph_adj S T).mpr ⟨hST_ne, hST_disj⟩) (Fin.ext (by omega))
  -- Large-support invariant: when `|supp x| ≥ 2k - 1`, one fiber has size `≥ k`, so the two
  -- fibers have strictly distinct `maxCol` with a positive maximum.
  have hlarge : ∀ x, ¬ (suppSet x).card ≤ 2 * k - 2 →
      0 < max (maxCol (signSet x true)) (maxCol (signSet x false)) ∧
      maxCol (signSet x true) ≠ maxCol (signSet x false) := by
    intro x hbig
    have hcard : (suppSet x).card = (signSet x true).card + (signSet x false).card := by
      rw [hsupp_eq x, Finset.card_union_of_disjoint
        (show Disjoint (signSet x true) (signSet x false) from hdisj_sign x true)]
    have hpos : 0 < max (maxCol (signSet x true)) (maxCol (signSet x false)) := by
      by_cases hp : k ≤ (signSet x true).card
      · exact lt_of_lt_of_le (hmaxCol_pos_of_le hp) (le_max_left _ _)
      · exact lt_of_lt_of_le (hmaxCol_pos_of_le (by omega)) (le_max_right _ _)
    refine ⟨hpos, fun heq => hmaxCol_ne_of_disjoint _ _ (hdisj_sign x true) ?_ heq⟩
    omega
  -- Matoušek's antipodal labeling factored into magnitude `mag` and sign `sgn`.
  let mag (x : Fin n → Option Bool) : ℕ :=
    if (suppSet x).card ≤ 2 * k - 2 then (suppSet x).card
    else 2 * k - 2 + max (maxCol (signSet x true)) (maxCol (signSet x false))
  let sgn (x : Fin n → Option Bool) : Bool :=
    if (suppSet x).card ≤ 2 * k - 2 then
      if hne : (suppSet x).Nonempty then decide ((suppSet x).min' hne ∈ signSet x true) else false
    else decide (maxCol (signSet x false) < maxCol (signSet x true))
  let lam (x : Fin n → Option Bool) : ℤ := if sgn x then (mag x : ℤ) else -(mag x : ℤ)
  have hanti : ∀ x, x ≠ (fun _ => none) → lam (fun i => (x i).map (!·)) = -lam x := by
    intro x hx
    have hne_x := hsupp_ne x hx
    have hmag_neg : mag (fun i => (x i).map (!·)) = mag x := by
      simp only [mag, hneg_supp, hneg_sign, Bool.not_true, Bool.not_false]
      rw [Nat.max_comm]
    have hsgn_neg : sgn (fun i => (x i).map (!·)) = !(sgn x) := by
      simp only [sgn, hneg_supp, hneg_sign, Bool.not_true, Bool.not_false]
      by_cases hle : (suppSet x).card ≤ 2 * k - 2
      · simp only [hle, hne_x, ↓reduceIte, ↓reduceDIte]
        set v := (suppSet x).min' hne_x
        have hmem : v ∈ signSet x true ∪ signSet x false :=
          hsupp_eq x ▸ Finset.min'_mem (suppSet x) hne_x
        rw [Finset.mem_union] at hmem
        have hdj := Finset.disjoint_left.mp
          (show Disjoint (signSet x true) (signSet x false) from hdisj_sign x true)
        by_cases h : v ∈ signSet x true
        · simp [h, hdj h]
        · simp [h, hmem.resolve_left h]
      · simp only [hle, ↓reduceIte]
        have hne_col := (hlarge x hle).2
        have hiff : maxCol (signSet x true) < maxCol (signSet x false) ↔
            ¬ maxCol (signSet x false) < maxCol (signSet x true) := by omega
        by_cases h : maxCol (signSet x false) < maxCol (signSet x true) <;> simp [h, hiff]
    simp only [lam, hmag_neg, hsgn_neg]
    cases sgn x <;> simp
  have hbound : ∀ x, x ≠ (fun _ => none) → (lam x).natAbs ≤ n - 1 := by
    intro x _
    have habs : (lam x).natAbs = mag x := by
      dsimp only [lam]
      split_ifs <;> simp
    rw [habs]
    dsimp only [mag]
    split_ifs
    · omega
    · have h1 := hmaxCol_le (signSet x true)
      have h2 := hmaxCol_le (signSet x false)
      omega
  -- Apply octahedral Tucker's lemma with `s = n - 1 < n`.
  obtain ⟨x, y, hx, hy, hxy, hcomp⟩ :=
    Cslib.Combinatorics.octahedral_tucker (n := n) (s := n - 1) (by omega) lam hanti hbound
  have hmag_pos : ∀ z, z ≠ (fun _ => none) → 0 < mag z := fun z hz => by
    dsimp only [mag]
    split_ifs with hle
    · exact Finset.card_pos.mpr (hsupp_ne z hz)
    · have hpos := (hlarge z hle).1
      omega
  have hmag_eq : mag x = mag y ∧ sgn x = !(sgn y) := by
    have hpx := hmag_pos x hx
    have hpy := hmag_pos y hy
    dsimp only [lam] at hcomp
    cases hsx : sgn x <;> cases hsy : sgn y <;> simp [hsx, hsy] at hcomp ⊢ <;> omega
  have hsupp_sub : suppSet x ⊆ suppSet y := fun i hi => by
    simp only [suppSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    rwa [← hxy i hi]
  by_cases hxle : (suppSet x).card ≤ 2 * k - 2
  · have hyle : (suppSet y).card ≤ 2 * k - 2 := by
      by_contra hbig
      have hmx : mag x ≤ 2 * k - 2 := by simp [mag, hxle]
      have hmy : 2 * k - 1 ≤ mag y := by
        have hpos := (hlarge y hbig).1
        simp only [mag, hbig, ↓reduceIte]
        omega
      omega
    have hcard_eq : (suppSet x).card = (suppSet y).card := by
      simpa [mag, hxle, hyle] using hmag_eq.1
    have hsupp_eq_xy := Finset.eq_of_subset_of_card_le hsupp_sub hcard_eq.ge
    have hxy_eq : x = y := funext fun i => by
      by_cases hi : x i = none
      · by_contra hne
        have hmem_y : i ∈ suppSet y :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => hne (hi.trans h.symm)⟩
        have hmem_x : i ∈ suppSet x := hsupp_eq_xy ▸ hmem_y
        exact (Finset.mem_filter.mp hmem_x).2 hi
      · exact hxy i hi
    subst hxy_eq
    cases hs : sgn x <;> simp [hs] at hmag_eq
  · have hyle : ¬ (suppSet y).card ≤ 2 * k - 2 := by
      have hcard_le := Finset.card_le_card hsupp_sub
      omega
    have hmag_col : ∀ z, ¬ (suppSet z).card ≤ 2 * k - 2 →
        mag z = 2 * k - 2 + maxCol (signSet z (sgn z)) ∧ 0 < maxCol (signSet z (sgn z)) := by
      intro z hbig
      have ⟨hpos, hne_c⟩ := hlarge z hbig
      simp only [mag, sgn, hbig, ↓reduceIte]
      by_cases hlt : maxCol (signSet z false) < maxCol (signSet z true) <;>
        simp [hlt, Nat.max_def] <;> omega
    have ⟨hmx, hpos_x⟩ := hmag_col x hxle
    have ⟨hmy, _⟩ := hmag_col y hyle
    have hsign_sub : signSet x (sgn x) ⊆ signSet y (sgn x) := fun i hi => by
      simp only [signSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      rw [← hxy i (by simp [hi]), hi]
    have hdisj_xy : Disjoint (signSet x (sgn x)) (signSet y (sgn y)) := by
      have hsy : sgn y = !(sgn x) := by rw [hmag_eq.2, Bool.not_not]
      rw [hsy]
      exact Disjoint.mono_left hsign_sub (hdisj_sign y (sgn x))
    exact hmaxCol_ne_of_disjoint _ _ hdisj_xy hpos_x (by omega)

/-- **Lovász–Kneser theorem** ([Lovasz1978], [Matousek2004, Section 2]). For `1 ≤ k` and
`2 * k ≤ n`, the chromatic number of the Kneser graph `KG(n, k)` is exactly `n - 2 * k + 2`. -/
theorem kneserGraph_chromaticNumber {n k : ℕ} (hk : 1 ≤ k) (hn : 2 * k ≤ n) :
    (kneserGraph n k).chromaticNumber = ((n - 2 * k + 2 : ℕ) : ℕ∞) := by
  have heq : ((n - 2 * k + 2 : ℕ) : ℕ∞) = ((n - 2 * k + 1 : ℕ) : ℕ∞) + 1 := by
    exact_mod_cast (show n - 2 * k + 2 = (n - 2 * k + 1) + 1 by omega)
  rw [heq, SimpleGraph.chromaticNumber_eq_iff_colorable_not_colorable]
  exact ⟨kneserGraph_colorable hn, not_kneserGraph_colorable hk hn⟩

end SimpleGraph
