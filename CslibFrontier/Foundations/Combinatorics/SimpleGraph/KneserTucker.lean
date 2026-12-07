/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Data.Fintype.Perm
import CslibFrontier.Foundations.Data.Finset.Involution
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Finset.Max
import Mathlib.GroupTheory.Perm.Fin

/-!
# Ky Fan's Parity Lemma, Octahedral Tucker's Lemma, and the Lovász–Kneser Theorem

A completely combinatorial, topology-free proof of **Lovász's theorem** [Lovasz1978] determining
the exact chromatic number of the Kneser graph `KG(n, k)` (`χ(KG(n, k)) = n - 2k + 2` for
`1 ≤ k` and `2k ≤ n`), following [Matousek2004, Lemma 1 and Section 2] and [FreundTodd1981].

Full flags of the sign-vector poset `{-1, 0, +1}ⁿ \ {0}` (represented as `Fin n → Option Bool`
with `none = 0`, `some true = +1`, `some false = -1`) are parameterized bijectively by pairs
`(π, s) : Equiv.Perm (Fin n) × (Fin n → Bool)`. Counting `(+)`-alternating ridges in the upper
hemisphere `s (Fin.last m) = true` in two ways—once via an elementary inductive sign-sequence
parity lemma on each flag, and once via an explicit fixed-point-free involution pairing all
non-equatorial ridges while bijecting equatorial ridges onto `m`-dimensional flags—yields
**Ky Fan's parity theorem** (`Cslib.Combinatorics.kyFan_odd_alternating_flags`), immediately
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
    flagVec π s r ≠ fun _ => none := by
  intro h
  have h0 := congrFun h (π r)
  simp [flagVec] at h0

private theorem flagVec_mono {n : ℕ} (π : Equiv.Perm (Fin n)) (s : Fin n → Bool)
    {r₁ r₂ : Fin n} (hr : r₁ ≤ r₂) :
    ∀ i, flagVec π s r₁ i ≠ none → flagVec π s r₁ i = flagVec π s r₂ i := by
  intro i hi
  by_cases h1 : (π.symm i).val ≤ r₁.val
  · have h2 : (π.symm i).val ≤ r₂.val := le_trans h1 hr
    simp [flagVec, h1, h2]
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
  constructor <;> intro h i
  · have hi := h i
    cases hmod : i.val % 2 == 0 <;> simp_all
  · have hi := h i
    cases hmod : i.val % 2 == 0 <;> simp_all

private theorem altBool_succ_ite {k : ℕ} (b : Bool) (i : Fin k) :
    (if (i.val + 1) % 2 = 0 then b else !b) = if i.val % 2 = 0 then !b else b := by
  by_cases hmod : i.val % 2 = 0
  · have hmod' : (i.val + 1) % 2 ≠ 0 := by omega
    simp [hmod, hmod']
  · have hmod' : (i.val + 1) % 2 = 0 := by omega
    simp [hmod, hmod']

private theorem altBool_succ_iff {k : ℕ} (b : Bool) (s : Fin (k + 1) → Bool) :
    altBool b s ↔ s 0 = b ∧ altBool (!b) (s ∘ Fin.succ) := by
  constructor
  · intro h
    refine ⟨by simpa using h 0, fun i => ?_⟩
    simpa [Function.comp_apply, Fin.val_succ, altBool_succ_ite, Bool.not_not] using h i.succ
  · rintro ⟨h0, htail⟩ i
    refine Fin.cases (by simpa using h0) (fun j => ?_) i
    simpa [Function.comp_apply, Fin.val_succ, altBool_succ_ite, Bool.not_not] using htail j

private theorem card_succAbove_altBool_mod_two :
    ∀ {m : ℕ} (s : Fin (m + 1) → Bool),
      (Finset.univ.filter fun a : Fin (m + 1) => altBool true (s ∘ a.succAbove)).card % 2 =
        ((if altBool true s then 1 else 0) + (if altBool false s then 1 else 0)) % 2
  | 0, s => by
    have h0 : Finset.univ.filter (fun a : Fin 1 => altBool true (s ∘ a.succAbove)) = {0} := by
      ext a
      fin_cases a
      simp [altBool]
    rw [h0, Finset.card_singleton]
    have ht : altBool true s ↔ s 0 = true := by
      rw [altBool_succ_iff]; simp [altBool]
    have hf : altBool false s ↔ s 0 = false := by
      rw [altBool_succ_iff]; simp [altBool]
    cases hs0 : s 0 <;> simp [ht, hf, hs0]
  | m + 1, s => by
    let t : Fin (m + 1) → Bool := s ∘ Fin.succ
    -- Split `Fin (m + 2)` into `0` and `Fin.succ b`.
    let S := Finset.univ.filter fun a : Fin (m + 2) => altBool true (s ∘ a.succAbove)
    let Ssucc := Finset.univ.filter fun b : Fin (m + 1) => altBool true (s ∘ b.succ.succAbove)
    have hsplit : S.card = (if altBool true t then 1 else 0) + Ssucc.card := by
      have h0eq : s ∘ (0 : Fin (m + 2)).succAbove = t := by
        funext i; simp [t]
      have hbij : (S.erase 0).card = Ssucc.card := by
        refine Finset.card_bij (fun a ha => a.pred (Finset.ne_of_mem_erase ha)) ?_ ?_ ?_
        · intro a ha
          have haS : a ∈ S := Finset.mem_of_mem_erase ha
          have hne : a ≠ 0 := Finset.ne_of_mem_erase ha
          simp only [S, Ssucc, Finset.mem_filter, Finset.mem_univ, true_and] at haS ⊢
          rwa [Fin.succ_pred a hne]
        · intro a₁ ha₁ a₂ ha₂ heq
          have h1 := Fin.succ_pred a₁ (Finset.ne_of_mem_erase ha₁)
          have h2 := Fin.succ_pred a₂ (Finset.ne_of_mem_erase ha₂)
          rw [← h1, ← h2, heq]
        · intro b hb
          refine ⟨b.succ, ?_, Fin.pred_succ b⟩
          simp only [S, Ssucc, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
            at hb ⊢
          exact ⟨Fin.succ_ne_zero b, hb⟩
      by_cases h0 : altBool true t
      · have hmem : (0 : Fin (m + 2)) ∈ S := by
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, h0eq]
          exact h0
        have hadd := Finset.card_erase_add_one hmem
        simp only [h0, ↓reduceIte]
        omega
      · have hnot : (0 : Fin (m + 2)) ∉ S := by
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, h0eq]
          exact h0
        rw [Finset.erase_eq_of_notMem hnot] at hbij
        simp only [h0, ↓reduceIte, zero_add]
        exact hbij
    have hsucc_char : ∀ b : Fin (m + 1),
        altBool true (s ∘ b.succ.succAbove) ↔ s 0 = true ∧ altBool false (t ∘ b.succAbove) := by
      intro b
      rw [altBool_succ_iff]
      have h0 : (s ∘ b.succ.succAbove) 0 = s 0 := by
        simp [Fin.succAbove]
      have htail : (s ∘ b.succ.succAbove) ∘ Fin.succ = t ∘ b.succAbove := by
        funext j
        simp only [Function.comp_apply, t, Fin.succAbove]
        by_cases h : j.castSucc < b
        · have _ : j.succ.castSucc < b.succ := by
            rw [Fin.castSucc_succ]; exact Fin.succ_lt_succ_iff.mpr h
          simp [h]
        · have _ : ¬ j.succ.castSucc < b.succ := by
            rw [Fin.castSucc_succ]; exact mt Fin.succ_lt_succ_iff.mp h
          simp [h]
      rw [h0, htail]
      simp
    cases hs0 : s 0 with
    | false =>
      have hSsucc0 : Ssucc.card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro b _
        rw [hsucc_char b, hs0]
        simp
      have hsT : ¬ altBool true s := by
        rw [altBool_succ_iff, hs0]; simp
      have hsF : altBool false s ↔ altBool true t := by
        rw [altBool_succ_iff, hs0]; simp [t]
      rw [hsplit, hSsucc0, add_zero]
      simp [hsT, hsF]
    | true =>
      have hSsucc_eq : Ssucc.card =
          (Finset.univ.filter fun b : Fin (m + 1) =>
            altBool true ((fun i => !(t i)) ∘ b.succAbove)).card := by
        congr 1
        ext b
        simp only [Ssucc, Finset.mem_filter, Finset.mem_univ, true_and, hsucc_char b, hs0,
          true_and]
        exact (altBool_not false (t ∘ b.succAbove)).symm
      have ih := card_succAbove_altBool_mod_two (fun i => !(t i))
      have hnotT : altBool true (fun i => !(t i)) ↔ altBool false t := by
        simpa using altBool_not false t
      have hnotF : altBool false (fun i => !(t i)) ↔ altBool true t := by
        simpa using altBool_not true t
      simp only [hnotT, hnotF] at ih
      have hsT : altBool true s ↔ altBool false t := by
        rw [altBool_succ_iff, hs0]; simp [t]
      have hsF : ¬ altBool false s := by
        rw [altBool_succ_iff, hs0]; simp
      rw [hsplit, hSsucc_eq]
      simp only [hsT, hsF, ↓reduceIte, add_zero]
      omega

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

/-- Negating every entry of a sequence flips the starting sign of `IsAltSeq`. -/
private theorem IsAltSeq_neg {k : ℕ} (startPos : Bool) (g : Fin k → ℤ) :
    IsAltSeq (!startPos) (fun i => -g i) ↔ IsAltSeq startPos g := by
  have haux : ∀ (b : Bool) (h : Fin k → ℤ),
      IsAltSeq b h → IsAltSeq (!b) (fun i => -h i) := by
    rintro b h ⟨hne, e, hmono, halt⟩
    refine ⟨fun i => neg_ne_zero.mpr (hne i), e, fun a b' hab => by simpa using hmono a b' hab, ?_⟩
    intro a
    have ha := hne (e a)
    have hneg_dec : decide (0 < -h (e a)) = !(decide (0 < h (e a))) := by
      by_cases hp : 0 < h (e a)
      · have hneg : ¬ 0 < -h (e a) := by omega
        rw [decide_eq_false hneg, decide_eq_true hp]
        rfl
      · have hneg : 0 < -h (e a) := by omega
        rw [decide_eq_true hneg, decide_eq_false hp]
        rfl
    rw [hneg_dec, halt a]
    by_cases hmod : a.val % 2 = 0 <;> simp [hmod]
  constructor
  · intro h
    have h' := haux (!startPos) (fun i => -g i) h
    simpa using h'
  · exact haux startPos g

private theorem IsAltSeq_comp_equiv {k : ℕ} (b : Bool) (g : Fin k → ℤ) (σ : Fin k ≃ Fin k) :
    IsAltSeq b (g ∘ σ) ↔ IsAltSeq b g := by
  constructor
  · rintro ⟨hne, e, hmono, halt⟩
    refine ⟨fun i => by simpa using hne (σ.symm i), e.trans σ, ?_, ?_⟩
    · intro a b' hab; exact hmono a b' hab
    · exact halt
  · rintro ⟨hne, e, hmono, halt⟩
    refine ⟨fun i => hne (σ i), e.trans σ.symm, ?_, ?_⟩
    · intro a b' hab; simpa using hmono a b' hab
    · simpa using halt

private theorem IsAltSeq_iff_altBool_of_sort {k : ℕ} (b : Bool) (g : Fin k → ℤ)
    (hne : ∀ i, g i ≠ 0) (e : Fin k ≃ Fin k)
    (hmono : ∀ a c : Fin k, a < c → (g (e a)).natAbs < (g (e c)).natAbs) :
    IsAltSeq b g ↔ altBool b (fun a => decide (0 < g (e a))) := by
  constructor
  · rintro ⟨_, e', hmono', halt'⟩
    have hstrict : StrictMono (fun a => (g (e a)).natAbs) := fun _ _ h => hmono _ _ h
    have hstrict' : StrictMono (fun a => (g (e' a)).natAbs) := fun _ _ h => hmono' _ _ h
    have hcomp_eq : (fun i => (g i).natAbs) ∘ e' = (fun i => (g i).natAbs) ∘ e :=
      Tuple.unique_monotone hstrict'.monotone hstrict.monotone
    have heq : e' = e := by
      ext a
      have ha : (g (e (e.symm (e' a)))).natAbs = (g (e a)).natAbs := by
        simpa [Equiv.apply_symm_apply] using congrFun hcomp_eq a
      exact congrArg Fin.val (e.symm.injective (by simpa using hstrict.injective ha))
    unfold altBool
    rwa [← heq]
  · intro halt
    exact ⟨hne, e, hmono, halt⟩

/-- Given a bijection `σ₀ : Fin (m + 1) ≃ Fin (m + 1)` with `σ₀ a = r`, restricts `σ₀` to a
bijection `eσ : Fin m ≃ Fin m` satisfying `r.succAbove (eσ j) = σ₀ (a.succAbove j)`. -/
private noncomputable def succAboveCompEquiv {m : ℕ}
    (σ₀ : Fin (m + 1) ≃ Fin (m + 1)) (a r : Fin (m + 1)) (hσ₀ : σ₀ a = r) :
    {eσ : Fin m ≃ Fin m // ∀ j : Fin m, r.succAbove (eσ j) = σ₀ (a.succAbove j)} :=
  let hmem : ∀ j : Fin m, ∃ k : Fin m, r.succAbove k = σ₀ (a.succAbove j) := fun j =>
    Fin.exists_succAbove_eq fun heq => Fin.succAbove_ne a j (σ₀.injective (heq.trans hσ₀.symm))
  let σ : Fin m → Fin m := fun j => Classical.choose (hmem j)
  let hσ : ∀ j, r.succAbove (σ j) = σ₀ (a.succAbove j) := fun j => Classical.choose_spec (hmem j)
  let hσinj : Function.Injective σ := fun j₁ j₂ heq =>
    Fin.succAbove_right_injective (σ₀.injective (by rw [← hσ j₁, ← hσ j₂, heq]))
  ⟨Equiv.ofBijective σ (Finite.injective_iff_bijective.mp hσinj), fun j => hσ j⟩

/-- **Flag alternating-ridge parity law.** For any `f : Fin (m + 1) → ℤ` with no complementary
pair (`f i + f j ≠ 0`, which implies `f i ≠ 0`), the number of `(+)`-alternating `m`-element
sub-sequences has the same parity as `1[f is (+)-alternating] + 1[f is (-)-alternating]`. -/
private theorem card_succAbove_IsAltSeq_mod_two {m : ℕ} (f : Fin (m + 1) → ℤ)
    (hnocomp : ∀ i j, f i + f j ≠ 0) :
    letI := Classical.decPred fun r : Fin (m + 1) => IsAltSeq true (f ∘ r.succAbove)
    letI := Classical.dec (IsAltSeq true f)
    letI := Classical.dec (IsAltSeq false f)
    (Finset.univ.filter fun r : Fin (m + 1) => IsAltSeq true (f ∘ r.succAbove)).card % 2 =
      ((if IsAltSeq true f then 1 else 0) + (if IsAltSeq false f then 1 else 0)) % 2 := by
  classical
  have hne : ∀ i, f i ≠ 0 := fun i h => hnocomp i i (by simp [h])
  by_cases hinj : Function.Injective (fun i => (f i).natAbs)
  · let e : Fin (m + 1) ≃ Fin (m + 1) := Tuple.sort (fun i => (f i).natAbs)
    have hmono : ∀ a c : Fin (m + 1), a < c → (f (e a)).natAbs < (f (e c)).natAbs :=
      (Tuple.monotone_sort (fun i => (f i).natAbs)).strictMono_of_injective (hinj.comp e.injective)
    have hT : IsAltSeq true f ↔ altBool true (fun a => decide (0 < f (e a))) :=
      IsAltSeq_iff_altBool_of_sort true f hne e hmono
    have hF : IsAltSeq false f ↔ altBool false (fun a => decide (0 < f (e a))) :=
      IsAltSeq_iff_altBool_of_sort false f hne e hmono
    have hiff_r : ∀ r : Fin (m + 1),
        IsAltSeq true (f ∘ r.succAbove) ↔
          altBool true ((fun x => decide (0 < f (e x))) ∘ (e.symm r).succAbove) := by
      intro r
      let a := e.symm r
      obtain ⟨eσ, heσ⟩ := succAboveCompEquiv e a r (e.apply_symm_apply r)
      have hcomp_eq : (f ∘ r.succAbove) ∘ eσ = (f ∘ e) ∘ a.succAbove := by
        funext j; exact congrArg f (heσ j)
      have hmono_a : ∀ u v : Fin m, u < v →
          ((f ∘ e) (a.succAbove u)).natAbs < ((f ∘ e) (a.succAbove v)).natAbs := fun u v huv =>
        hmono _ _ (Fin.strictMono_succAbove a huv)
      rw [← IsAltSeq_comp_equiv true (f ∘ r.succAbove) eσ, hcomp_eq]
      exact IsAltSeq_iff_altBool_of_sort true ((f ∘ e) ∘ a.succAbove)
        (fun j => hne _) (Equiv.refl _) hmono_a
    have hcard_eq :
        (Finset.univ.filter fun r : Fin (m + 1) => IsAltSeq true (f ∘ r.succAbove)).card =
        (Finset.univ.filter fun a : Fin (m + 1) =>
          altBool true ((fun x => decide (0 < f (e x))) ∘ a.succAbove)).card := by
      refine Finset.card_bij (fun r _ => e.symm r) ?_ ?_ ?_
      · intro r hr
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
        exact (hiff_r r).mp hr
      · intro r₁ _ r₂ _ h; exact e.symm.injective h
      · intro a ha
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
        refine ⟨e a, ?_, Equiv.symm_apply_apply e a⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact (hiff_r (e a)).mpr (by simpa [Equiv.symm_apply_apply] using ha)
    rw [hcard_eq]
    simp only [hT, hF]
    exact card_succAbove_altBool_mod_two (fun a => decide (0 < f (e a)))
  · -- Not injective on `natAbs`: find `u ≠ v` with `f u = f v`.
    have hnot : ∀ b : Bool, ¬ IsAltSeq b f := by
      rintro b ⟨_, e, hmono, _⟩
      apply hinj
      intro i j hij
      dsimp only at hij
      by_contra hne_ij
      have hne_e : e.symm i ≠ e.symm j := fun h => hne_ij (e.symm.injective h)
      rcases lt_or_gt_of_ne hne_e with hlt | hgt
      · have h1 := hmono _ _ hlt; simp only [Equiv.apply_symm_apply] at h1; omega
      · have h1 := hmono _ _ hgt; simp only [Equiv.apply_symm_apply] at h1; omega
    simp only [hnot true, hnot false, ↓reduceIte, add_zero, Nat.zero_mod]
    have hex : ∃ u v : Fin (m + 1), u ≠ v ∧ (f u).natAbs = (f v).natAbs := by
      by_contra h
      push Not at h
      exact hinj fun u v huv => by_contra fun hne_uv => h u v hne_uv huv
    obtain ⟨u, v, huv, habs⟩ := hex
    have hfeq : f u = f v := by
      have hnc := hnocomp u v
      have := Int.natAbs_eq_natAbs_iff.mp habs
      omega
    let S := Finset.univ.filter fun r : Fin (m + 1) => IsAltSeq true (f ∘ r.succAbove)
    have hsub : S ⊆ {u, v} := by
      intro r hr
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hr
      by_contra hnot
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      obtain ⟨iu, hiu⟩ := Fin.exists_succAbove_eq (Ne.symm hnot.1)
      obtain ⟨iv, hiv⟩ := Fin.exists_succAbove_eq (Ne.symm hnot.2)
      have hiuv : iu ≠ iv := fun h => huv (by rw [← hiu, ← hiv, h])
      rcases hr with ⟨_, e, hmono, _⟩
      have hne_e : e.symm iu ≠ e.symm iv := fun h => hiuv (e.symm.injective h)
      have habs' : (f (r.succAbove iu)).natAbs = (f (r.succAbove iv)).natAbs := by
        rw [hiu, hiv, habs]
      have hlt_abs : ∀ {x y : Fin m}, x < y →
          (f (r.succAbove (e x))).natAbs = (f (r.succAbove (e y))).natAbs → False := by
        intro x y hxy heq
        have h1 := hmono x y hxy
        dsimp only [Function.comp_apply] at h1
        omega
      rcases lt_or_gt_of_ne hne_e with hlt | hgt
      · exact hlt_abs hlt (by simpa [Equiv.apply_symm_apply] using habs')
      · exact hlt_abs hgt (by simpa [Equiv.apply_symm_apply] using habs'.symm)
    have hiff : u ∈ S ↔ v ∈ S := by
      have hsymm : ∀ a b : Fin (m + 1), a ≠ b → f a = f b → a ∈ S → b ∈ S := by
        intro a b hab hfab haS
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at haS ⊢
        let sw : Fin (m + 1) ≃ Fin (m + 1) := Equiv.swap a b
        obtain ⟨eσ, heσ⟩ := succAboveCompEquiv sw b a (Equiv.swap_apply_right a b)
        have hcomp : (f ∘ a.succAbove) ∘ eσ = f ∘ b.succAbove := by
          funext j
          simp only [Function.comp_apply, heσ j, sw]
          by_cases h1 : b.succAbove j = a
          · rw [h1, Equiv.swap_apply_left]; exact hfab.symm
          · have h2 : b.succAbove j ≠ b := Fin.succAbove_ne b j
            rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
        rw [← hcomp]
        exact (IsAltSeq_comp_equiv true _ eσ).mpr haS
      exact ⟨hsymm u v huv hfeq, hsymm v u huv.symm hfeq.symm⟩
    change S.card % 2 = 0
    by_cases hu : u ∈ S
    · have hv : v ∈ S := hiff.mp hu
      have hSeq : S = {u, v} := Finset.Subset.antisymm hsub (by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption)
      rw [hSeq, Finset.card_pair huv]
    · have hv : v ∉ S := fun hv => hu (hiff.mpr hv)
      have hSeq : S = ∅ := by
        ext x
        simp only [Finset.notMem_empty, iff_false]
        intro hx
        have := hsub hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with rfl | rfl <;> contradiction
      rw [hSeq, Finset.card_empty]

end Helpers

/-! ### Ky Fan's parity theorem and octahedral Tucker's lemma -/

open scoped Classical in
private theorem kyFan_odd_alternating_flags_aux :
    ∀ {n : ℕ} (lam : (Fin n → Option Bool) → ℤ)
      (_hanti : ∀ x, x ≠ (fun _ => none) → lam (fun i => (x i).map (!·)) = -lam x)
      (_hnocomp : ∀ x y, x ≠ (fun _ => none) → y ≠ (fun _ => none) →
        (∀ i, x i ≠ none → x i = y i) → lam x + lam y ≠ 0),
      (Finset.univ.filter fun fs : Equiv.Perm (Fin n) × (Fin n → Bool) =>
        IsAltSeq true (fun r : Fin n => lam (flagVec fs.1 fs.2 r))).card % 2 = 1
  | 0, lam, _, _ => by
    have hfilt : (Finset.univ.filter fun fs : Equiv.Perm (Fin 0) × (Fin 0 → Bool) =>
        IsAltSeq true (fun r : Fin 0 => lam (flagVec fs.1 fs.2 r))) = Finset.univ := by
      ext fs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact ⟨fun i => i.elim0, Equiv.refl _, fun a => a.elim0, fun a => a.elim0⟩
    rw [hfilt, Finset.card_univ, Fintype.card_prod, Fintype.card_perm, Fintype.card_fun,
      Fintype.card_fin]
    decide
  | m + 1, lam, hanti, hnocomp => by
    classical
    let n := m + 1
    -- Upper hemisphere flags `H^+`: `s (Fin.last m) = true`.
    let Hplus : Finset (Equiv.Perm (Fin n) × (Fin n → Bool)) :=
      Finset.univ.filter fun fs => fs.2 (Fin.last m) = true
    -- Alternating flag counts in `H^+` and in all of `S_n`.
    let P : Finset ((Equiv.Perm (Fin n) × (Fin n → Bool)) × Fin n) :=
      (Hplus ×ˢ Finset.univ).filter fun ⟨fs, r⟩ =>
        IsAltSeq true (fun j : Fin m => lam (flagVec fs.1 fs.2 (r.succAbove j)))
    -- Way 1: Sum `|P|` by flag `fs ∈ Hplus` using `card_succAbove_IsAltSeq_mod_two`.
    have hway1 : P.card % 2 =
        (Finset.univ.filter fun fs : Equiv.Perm (Fin n) × (Fin n → Bool) =>
          IsAltSeq true (fun r : Fin n => lam (flagVec fs.1 fs.2 r))).card % 2 := by
      have hP_sum : P.card = ∑ fs ∈ Hplus,
          (Finset.univ.filter fun r : Fin n =>
            IsAltSeq true ((fun r' : Fin n => lam (flagVec fs.1 fs.2 r')) ∘ r.succAbove)).card := by
        have hpart := Finset.card_eq_sum_card_fiberwise (s := P) (t := Hplus)
          (f := Prod.fst) (fun p hp => (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1)
        rw [hpart]
        refine Finset.sum_congr rfl fun fs hfs => ?_
        refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
        · intro p hp
          rcases Finset.mem_filter.mp hp with ⟨hpP, rfl⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hpP).2⟩
        · intro p₁ hp₁ p₂ hp₂ heq
          exact Prod.ext ((Finset.mem_filter.mp hp₁).2.trans (Finset.mem_filter.mp hp₂).2.symm) heq
        · intro r hr
          refine ⟨(fs, r), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨hfs, Finset.mem_univ r⟩, (Finset.mem_filter.mp hr).2⟩, rfl⟩,
            rfl⟩
      have hmod_sum : P.card % 2 =
          (∑ fs ∈ Hplus,
            ((if IsAltSeq true (fun r => lam (flagVec fs.1 fs.2 r)) then 1 else 0) +
             (if IsAltSeq false (fun r => lam (flagVec fs.1 fs.2 r)) then 1 else 0))) % 2 := by
        rw [hP_sum, Finset.sum_nat_mod]
        conv_rhs => rw [Finset.sum_nat_mod]
        congr 1
        refine Finset.sum_congr rfl fun fs _ => ?_
        refine card_succAbove_IsAltSeq_mod_two (fun r => lam (flagVec fs.1 fs.2 r))
          (fun r₁ r₂ => ?_)
        rcases le_total r₁ r₂ with hle | hle
        · exact hnocomp _ _ (flagVec_ne_zero _ _ _) (flagVec_ne_zero _ _ _)
            (flagVec_mono fs.1 fs.2 hle)
        · rw [add_comm]
          exact hnocomp _ _ (flagVec_ne_zero _ _ _) (flagVec_ne_zero _ _ _)
            (flagVec_mono fs.1 fs.2 hle)
      -- Split `∑_{fs ∈ Hplus} (1[+alt] + 1[-alt])` into `H^+` and `H^-` via negation!
      let Aplus : Finset (Equiv.Perm (Fin n) × (Fin n → Bool)) :=
        Finset.univ.filter fun fs => IsAltSeq true (fun r => lam (flagVec fs.1 fs.2 r))
      have hA_split :
          (∑ fs ∈ Hplus,
            ((if IsAltSeq true (fun r => lam (flagVec fs.1 fs.2 r)) then 1 else 0) +
             (if IsAltSeq false (fun r => lam (flagVec fs.1 fs.2 r)) then 1 else 0))) =
          Aplus.card := by
        rw [Finset.sum_add_distrib]
        have hneg_lam : ∀ (π : Equiv.Perm (Fin n)) (s' : Fin n → Bool),
            (fun r => lam (flagVec π (fun i => !(s' i)) r)) =
              fun r => -lam (flagVec π s' r) := fun π s' => by
          funext r
          rw [← flagVec_neg, hanti _ (flagVec_ne_zero _ _ _)]
        have h1 : (∑ fs ∈ Hplus,
            if IsAltSeq true (fun r => lam (flagVec fs.1 fs.2 r)) then 1 else 0) =
            (Aplus.filter fun fs => fs.2 (Fin.last m) = true).card := by
          rw [Finset.sum_boole, Nat.cast_id]
          congr 1; ext fs
          simp only [Hplus, Aplus, Finset.mem_filter, Finset.mem_univ, true_and]
          exact and_comm
        have h2 : (∑ fs ∈ Hplus,
            if IsAltSeq false (fun r => lam (flagVec fs.1 fs.2 r)) then 1 else 0) =
            (Aplus.filter fun fs => ¬ fs.2 (Fin.last m) = true).card := by
          rw [Finset.sum_boole, Nat.cast_id]
          refine Finset.card_bij (fun fs _ => (fs.1, fun i => !(fs.2 i))) ?_ ?_ ?_
          · intro fs hfs
            simp only [Aplus, Finset.mem_filter, Finset.mem_univ, true_and] at hfs ⊢
            refine ⟨?_, ?_⟩
            · rw [hneg_lam]
              exact (IsAltSeq_neg false _).mpr hfs.2
            · simp [(Finset.mem_filter.mp hfs.1).2]
          · intro fs₁ _ fs₂ _ heq
            have h1' := Prod.mk.inj heq
            refine Prod.ext h1'.1 (funext fun i => ?_)
            have hi := congrFun h1'.2 i
            exact Bool.not_inj hi
          · intro fs hfs
            simp only [Aplus, Finset.mem_filter, Finset.mem_univ, true_and] at hfs
            refine ⟨(fs.1, fun i => !(fs.2 i)), ?_, by
              refine Prod.ext rfl (funext fun i => Bool.not_not _)⟩
            simp only [Hplus, Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨by cases h : fs.2 (Fin.last m) <;> simp_all, ?_⟩
            rw [hneg_lam]
            exact (IsAltSeq_neg true _).mpr hfs.1
        rw [h1, h2, Finset.card_filter_add_card_filter_not]
      rw [hmod_sum, hA_split]
    -- Way 2: Partition `P` into equatorial (`r = last ∧ π last = last`) and non-equatorial pairs.
    let isEq : ((Equiv.Perm (Fin n) × (Fin n → Bool)) × Fin n) → Prop :=
      fun p => p.2 = Fin.last m ∧ p.1.1 (Fin.last m) = Fin.last m
    let Peq := P.filter isEq
    let Pint := P.filter fun p => ¬ isEq p
    have hP_part : Peq.card + Pint.card = P.card :=
      Finset.card_filter_add_card_filter_not (s := P) isEq
    -- Explicit fixed-point-free involution `τ` on `Pint`.
    let τ : ((Equiv.Perm (Fin n) × (Fin n → Bool)) × Fin n) →
        ((Equiv.Perm (Fin n) × (Fin n → Bool)) × Fin n) :=
      fun p =>
        if hlt : p.2.val < m then
          ((p.1.1 * Equiv.swap p.2 ⟨p.2.val + 1, by omega⟩, p.1.2), p.2)
        else
          ((p.1.1, Function.update p.1.2 (p.1.1 (Fin.last m))
            (!(p.1.2 (p.1.1 (Fin.last m))))), p.2)
    have hτ_ridge : ∀ p ∈ Pint, ∀ j : Fin m,
        flagVec (τ p).1.1 (τ p).1.2 ((τ p).2.succAbove j) =
          flagVec p.1.1 p.1.2 (p.2.succAbove j) := by
      rintro ⟨⟨π, s⟩, r⟩ hp j
      have hp_neq : ¬ isEq ((π, s), r) := (Finset.mem_filter.mp hp).2
      dsimp only [τ]
      split_ifs with hlt
      · -- Swapping `r` and `r + 1` leaves `flagVec` unchanged at every `r.succAbove j`.
        funext i
        dsimp only [flagVec]
        have hsymm_eq : (π * Equiv.swap r ⟨r.val + 1, by omega⟩).symm i =
            (Equiv.swap r ⟨r.val + 1, by omega⟩) (π.symm i) := by
          simp [Equiv.Perm.mul_def]
        rw [hsymm_eq]
        have hneq : r.succAbove j ≠ r := Fin.succAbove_ne r j
        let r' : Fin n := ⟨r.val + 1, by omega⟩
        have hiff : ((Equiv.swap r r') (π.symm i)).val ≤ (r.succAbove j).val ↔
            (π.symm i).val ≤ (r.succAbove j).val := by
          by_cases h1 : π.symm i = r
          · rw [h1, Equiv.swap_apply_left]
            have : r.val ≠ (r.succAbove j).val := fun h => hneq (Fin.ext h.symm)
            simp only [r']; omega
          · by_cases h2 : π.symm i = r'
            · rw [h2, Equiv.swap_apply_right]
              have : r.val ≠ (r.succAbove j).val := fun h => hneq (Fin.ext h.symm)
              simp only [r']; omega
            · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
        exact ite_congr (propext hiff) (fun _ => rfl) (fun _ => rfl)
      · -- `r = Fin.last m`, so `r.succAbove j = j.castSucc` has index `< m`.
        have hr_last : r = Fin.last m := Fin.ext (by simp only [Fin.val_last]; omega)
        funext i
        simp only [flagVec]
        split_ifs with hi
        · congr 1
          have hne_i : i ≠ π (Fin.last m) := by
            intro heq
            rw [heq, Equiv.symm_apply_apply] at hi
            have hlt_j : (r.succAbove j).val < m := by
              rw [hr_last, Fin.succAbove_last]; exact j.isLt
            simp only [Fin.val_last] at hi
            omega
          exact Function.update_of_ne hne_i _ _
        · rfl
    have hτ_mem : ∀ p ∈ Pint, τ p ∈ Pint := by
      rintro ⟨⟨π, s⟩, r⟩ hp
      have hpP : ((π, s), r) ∈ P := (Finset.mem_filter.mp hp).1
      have hp_neq : ¬ isEq ((π, s), r) := (Finset.mem_filter.mp hp).2
      have hs_top : s (Fin.last m) = true :=
        (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp hpP).1).1).2
      have halt_p := (Finset.mem_filter.mp hpP).2
      simp only [Pint, P, Hplus, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
        true_and]
      have halt_τ : IsAltSeq true
          (fun j : Fin m => lam (flagVec (τ ((π, s), r)).1.1 (τ ((π, s), r)).1.2
            ((τ ((π, s), r)).2.succAbove j))) := by
        simpa only [hτ_ridge ((π, s), r) hp] using halt_p
      refine ⟨⟨⟨?_, trivial⟩, halt_τ⟩, ?_⟩
      · dsimp only [τ]
        split_ifs with hlt
        · exact hs_top
        · have hr_last : r = Fin.last m := Fin.ext (by simp only [Fin.val_last]; omega)
          have hπ_ne : π (Fin.last m) ≠ Fin.last m := fun h => hp_neq ⟨hr_last, h⟩
          dsimp only
          rw [Function.update_of_ne hπ_ne.symm]
          exact hs_top
      · dsimp only [τ, isEq] at hp_neq ⊢
        split_ifs with hlt
        · rintro ⟨hr_eq, _⟩
          dsimp only at hr_eq hlt
          rw [hr_eq] at hlt
          simp at hlt
        · exact hp_neq
    have hτ_inv : ∀ p ∈ Pint, τ (τ p) = p := by
      rintro ⟨⟨π, s⟩, r⟩ _
      dsimp only [τ]
      split_ifs with hlt
      · refine Prod.ext (Prod.ext ?_ rfl) rfl
        ext i
        simp [Equiv.Perm.mul_def]
      · refine Prod.ext (Prod.ext rfl ?_) rfl
        funext i
        by_cases hi : i = π (Fin.last m)
        · subst hi; simp
        · simp [Function.update_of_ne hi]
    have hτ_fpf : ∀ p ∈ Pint, τ p ≠ p := by
      rintro ⟨⟨π, s⟩, r⟩ _ heq
      dsimp only [τ] at heq
      split_ifs at heq with hlt
      · have hπ := (Prod.mk.inj (Prod.mk.inj heq).1).1
        have hval := congrFun (congrArg DFunLike.coe hπ) r
        simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left] at hval
        have hfin := π.injective hval
        have : r.val + 1 = r.val := congrArg Fin.val hfin
        omega
      · have hs := (Prod.mk.inj (Prod.mk.inj heq).1).2
        have hval := congrFun hs (π (Fin.last m))
        simp only [Function.update_self] at hval
        cases h : s (π (Fin.last m)) <;> simp [h] at hval
    have hPint_even : Pint.card % 2 = 0 :=
      Nat.even_iff.mp (Finset.even_card_of_involution τ hτ_mem hτ_inv hτ_fpf)
    -- Biject `Peq` onto `(+)`-alternating full flags of the equator `Fin m → Option Bool`.
    let embedVec : (Fin m → Option Bool) → (Fin n → Option Bool) :=
      fun x => Fin.snoc x none
    let lamE : (Fin m → Option Bool) → ℤ := fun x => lam (embedVec x)
    have hembed_ne : ∀ x : Fin m → Option Bool,
        x ≠ (fun _ => none) → embedVec x ≠ (fun _ => none) := by
      intro x hx heq
      apply hx
      funext i
      have hi := congrFun heq i.castSucc
      simpa [embedVec] using hi
    have hlamE_anti : ∀ x, x ≠ (fun _ => none) →
        lamE (fun i => (x i).map (!·)) = -lamE x := by
      intro x hx
      have hsnoc : embedVec (fun i => (x i).map (!·)) = fun i => (embedVec x i).map (!·) := by
        funext i
        refine Fin.lastCases ?_ ?_ i <;> simp [embedVec]
      simp only [lamE, hsnoc]
      exact hanti _ (hembed_ne x hx)
    have hlamE_nocomp : ∀ x y, x ≠ (fun _ => none) → y ≠ (fun _ => none) →
        (∀ i, x i ≠ none → x i = y i) → lamE x + lamE y ≠ 0 := by
      intro x y hx hy hle
      refine hnocomp _ _ (hembed_ne x hx) (hembed_ne y hy) fun i hi => ?_
      refine Fin.lastCases ?_ ?_ i hi
      · simp [embedVec]
      · intro j hj; simpa [embedVec] using hle j (by simpa [embedVec] using hj)
    have hPeq_card : Peq.card =
        (Finset.univ.filter fun fs : Equiv.Perm (Fin m) × (Fin m → Bool) =>
          IsAltSeq true (fun r : Fin m => lamE (flagVec fs.1 fs.2 r))).card := by
      -- Map `((π, s), last)` with `π last = last` to `(π_rest, s ∘ castSucc)`.
      let restrictPerm : (π : Equiv.Perm (Fin n)) → π (Fin.last m) = Fin.last m →
          Equiv.Perm (Fin m) := fun π hπ =>
        Equiv.ofBijective
          (fun j : Fin m =>
            ⟨(π j.castSucc).val, by
              have hne_l : π j.castSucc ≠ Fin.last m := by
                intro h; exact Fin.castSucc_ne_last j (π.injective (h.trans hπ.symm))
              exact Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (π j.castSucc).isLt)
                (fun h => hne_l (Fin.ext h))⟩)
          (Finite.injective_iff_bijective.mp fun j₁ j₂ heq => by
            have : π j₁.castSucc = π j₂.castSucc := Fin.ext (by simpa using congrArg Fin.val heq)
            exact Fin.castSucc_injective _ (π.injective this))
      have hflag_eq : ∀ (π : Equiv.Perm (Fin n)) (hπ : π (Fin.last m) = Fin.last m)
          (s : Fin n → Bool) (j : Fin m),
          flagVec π s ((Fin.last m).succAbove j) =
            embedVec (flagVec (restrictPerm π hπ) (s ∘ Fin.castSucc) j) := by
        intro π hπ s j
        funext i
        refine Fin.lastCases ?_ ?_ i
        · have hsymm_last : π.symm (Fin.last m) = Fin.last m :=
            π.injective (by simp [hπ])
          have hnotle : ¬ (m ≤ j.val) := by omega
          simp [flagVec, embedVec, hsymm_last, Fin.succAbove_last, hnotle]
        · intro k
          simp only [flagVec, embedVec, Fin.snoc_castSucc, Fin.succAbove_last, Function.comp_apply,
            Fin.val_castSucc]
          have hsymm_eq : (π.symm k.castSucc).val = ((restrictPerm π hπ).symm k).val := by
            have hne_l : π.symm k.castSucc ≠ Fin.last m := by
              intro h
              have : k.castSucc = Fin.last m := by
                simpa [hπ] using congrArg π h
              exact Fin.castSucc_ne_last k this
            let u : Fin m := ⟨(π.symm k.castSucc).val,
              Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (π.symm k.castSucc).isLt)
                (fun h => hne_l (Fin.ext h))⟩
            have hu_cast : u.castSucc = π.symm k.castSucc := Fin.ext rfl
            have happly : restrictPerm π hπ u = k := by
              apply Fin.ext
              simp only [restrictPerm, Equiv.ofBijective_apply, hu_cast, Equiv.apply_symm_apply]
              rfl
            have : (restrictPerm π hπ).symm k = u := (restrictPerm π hπ).injective (by
              simp [happly])
            rw [this]
          rw [hsymm_eq]
      refine Finset.card_bij
        (fun p hp => (restrictPerm p.1.1 (Finset.mem_filter.mp hp).2.2, p.1.2 ∘ Fin.castSucc))
        ?_ ?_ ?_
      · intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hpP, hr_last, hπ_last⟩
        have halt := (Finset.mem_filter.mp hpP).2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, lamE]
        have hfun : (fun r : Fin m =>
            lam (embedVec (flagVec (restrictPerm p.1.1 hπ_last) (p.1.2 ∘ Fin.castSucc) r))) =
            (fun r : Fin m => lam (flagVec p.1.1 p.1.2 (p.2.succAbove r))) := by
          funext r
          rw [hr_last, hflag_eq p.1.1 hπ_last p.1.2 r]
        rwa [hfun]
      · intro p₁ hp₁ p₂ hp₂ heq
        rcases Finset.mem_filter.mp hp₁ with ⟨hp₁P, hr₁, hπ₁⟩
        rcases Finset.mem_filter.mp hp₂ with ⟨hp₂P, hr₂, hπ₂⟩
        have hs₁ := (Finset.mem_filter.mp (Finset.mem_product.mp
          (Finset.mem_filter.mp hp₁P).1).1).2
        have hs₂ := (Finset.mem_filter.mp (Finset.mem_product.mp
          (Finset.mem_filter.mp hp₂P).1).1).2
        have hpair := Prod.mk.inj heq
        refine Prod.ext (Prod.ext ?_ ?_) (hr₁.trans hr₂.symm)
        · ext i
          refine Fin.lastCases ?_ ?_ i
          · rw [hπ₁, hπ₂]
          · intro k
            have hk := congrArg (fun q : Equiv.Perm (Fin m) => (q k).val) hpair.1
            exact hk
        · funext i
          refine Fin.lastCases ?_ ?_ i
          · exact hs₁.trans hs₂.symm
          · intro k; exact congrFun hpair.2 k
      · rintro ⟨π₀, s₀⟩ hmem
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
        -- Extend `(π₀, s₀)` to `Fin (m + 1)` fixing `Fin.last m` with sign `true`.
        let π : Equiv.Perm (Fin n) :=
          Equiv.ofBijective
            (fun i : Fin n => Fin.lastCases (Fin.last m) (fun k => (π₀ k).castSucc) i)
            (Finite.injective_iff_bijective.mp fun i₁ =>
              Fin.lastCases
                (fun i₂ => Fin.lastCases (fun _ => rfl)
                  (fun k₂ heq => by
                    simp only [Fin.lastCases_last, Fin.lastCases_castSucc] at heq
                    exact absurd heq.symm (Fin.castSucc_ne_last _)) i₂)
                (fun k₁ i₂ => Fin.lastCases
                  (fun heq => by
                    simp only [Fin.lastCases_last, Fin.lastCases_castSucc] at heq
                    exact absurd heq (Fin.castSucc_ne_last _))
                  (fun k₂ heq => by
                    simp only [Fin.lastCases_castSucc] at heq
                    exact congrArg Fin.castSucc (π₀.injective (Fin.castSucc_injective _ heq))) i₂)
                i₁)
        let s : Fin n → Bool := Fin.snoc s₀ true
        have hπ_last : π (Fin.last m) = Fin.last m := by
          simp [π, Equiv.ofBijective_apply]
        have hrest_eq : restrictPerm π hπ_last = π₀ := by
          ext k
          simp [restrictPerm, π, Equiv.ofBijective_apply]
        have hs_eq : s ∘ Fin.castSucc = s₀ := by
          funext k; simp [s]
        refine ⟨((π, s), Fin.last m), ?_, Prod.ext hrest_eq hs_eq⟩
        simp only [Peq, P, Hplus, isEq, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
          true_and]
        refine ⟨⟨⟨by simp [s], trivial⟩, ?_⟩, hπ_last⟩
        have hfun : (fun j : Fin m =>
            lam (flagVec π s ((Fin.last m).succAbove j))) =
            (fun j : Fin m => lamE (flagVec π₀ s₀ j)) := by
          funext j
          rw [hflag_eq π hπ_last s j, hrest_eq, hs_eq]
        rwa [hfun]
    have hih := kyFan_odd_alternating_flags_aux (n := m) lamE hlamE_anti hlamE_nocomp
    rw [← hway1, ← hP_part]
    rw [hPeq_card] at *
    omega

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
  convert kyFan_odd_alternating_flags_aux lam hanti hnocomp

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
  have hnonempty : (Finset.univ.filter fun fs : Equiv.Perm (Fin n) × (Fin n → Bool) =>
      IsAltSeq true (fun r : Fin n => lam (flagVec fs.1 fs.2 r))).Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty]
    intro hemp
    rw [hemp, Finset.card_empty] at hodd
    omega
  obtain ⟨⟨π, sg⟩, hmem⟩ := hnonempty
  rcases (Finset.mem_filter.mp hmem).2 with ⟨hne_f, e, hmono, _⟩
  -- Strictly increasing `n` positive natural numbers `1 ≤ |lam(flagVec (e r))| ≤ s` forces `n ≤ s`.
  have hge : ∀ a : Fin n, a.val + 1 ≤ (lam (flagVec π sg (e a))).natAbs := by
    intro a
    induction ha : a.val using Nat.strong_induction_on generalizing a with
    | ind k ih =>
      rcases k with _ | k
      · have hpos : 0 < (lam (flagVec π sg (e a))).natAbs := Int.natAbs_pos.mpr (hne_f (e a))
        omega
      · let a' : Fin n := ⟨k, by omega⟩
        have hlt : a' < a := by simp only [Fin.lt_def, a']; omega
        have h1 : k + 1 ≤ (lam (flagVec π sg (e a'))).natAbs := ih k (by omega) a' rfl
        have h2 : (lam (flagVec π sg (e a'))).natAbs < (lam (flagVec π sg (e a))).natAbs :=
          hmono a' a hlt
        omega
  have hlast : n ≤ (lam (flagVec π sg (e ⟨n - 1, by omega⟩))).natAbs := by
    have h := hge ⟨n - 1, by omega⟩
    dsimp only at h
    omega
  have hle := hbound (flagVec π sg (e ⟨n - 1, by omega⟩)) (flagVec_ne_zero π sg _)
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

/-- **Kneser's upper bound (1955).** For `1 ≤ k` and `2 * k ≤ n`, the Kneser graph `KG(n, k)` is
`(n - 2 * k + 2)`-colorable. -/
theorem kneserGraph_colorable {n k : ℕ} (hk : 1 ≤ k) (hn : 2 * k ≤ n) :
    (kneserGraph n k).Colorable (n - 2 * k + 2) := by
  refine Nonempty.intro (SimpleGraph.Coloring.mk (fun S =>
    ⟨min (S.val.min' (Finset.card_pos.mp (by omega))).val (n - 2 * k + 1), by omega⟩) ?_)
  intro S T hAdj heq
  have hdisj : Disjoint S.val T.val := (kneserGraph_adj S T).mp hAdj |>.2
  have hmin_eq :
      min (S.val.min' (Finset.card_pos.mp (by omega))).val (n - 2 * k + 1) =
      min (T.val.min' (Finset.card_pos.mp (by omega))).val (n - 2 * k + 1) :=
    congrArg Fin.val heq
  set a := S.val.min' (Finset.card_pos.mp (by omega))
  set b := T.val.min' (Finset.card_pos.mp (by omega))
  by_cases ha : a.val < n - 2 * k + 1
  · have hmin_a : min a.val (n - 2 * k + 1) = a.val := min_eq_left ha.le
    rw [hmin_a] at hmin_eq
    have hb : b.val = a.val := by omega
    have hab : a = b := Fin.ext hb.symm
    have haS : a ∈ S.val := Finset.min'_mem S.val _
    have haT : a ∈ T.val := hab ▸ Finset.min'_mem T.val _
    exact Finset.disjoint_left.mp hdisj haS haT
  · have hmin_a : min a.val (n - 2 * k + 1) = n - 2 * k + 1 := min_eq_right (by omega)
    rw [hmin_a] at hmin_eq
    have hb : n - 2 * k + 1 ≤ b.val := by omega
    -- Both `S` and `T` lie inside `{i : Fin n | n - 2 * k + 1 ≤ i.1}`, of size `2 * k - 1 < 2 * k`.
    let tail : Finset (Fin n) := Finset.univ.filter fun i : Fin n => n - 2 * k + 1 ≤ i.val
    have hSsub : S.val ⊆ tail := by
      intro i hi
      have hle : a ≤ i := Finset.min'_le S.val i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, by omega⟩
    have hTsub : T.val ⊆ tail := by
      intro i hi
      have hle : b ≤ i := Finset.min'_le T.val i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, by omega⟩
    have hunion : (S.val ∪ T.val).card ≤ tail.card :=
      Finset.card_le_card (Finset.union_subset hSsub hTsub)
    have hcard_union : (S.val ∪ T.val).card = 2 * k := by
      rw [Finset.card_union_of_disjoint hdisj, S.property, T.property]; omega
    have htail_card : tail.card ≤ 2 * k - 1 := by
      let head : Finset (Fin n) := Finset.univ.filter fun i : Fin n => ¬ (n - 2 * k + 1 ≤ i.val)
      have hpart : tail.card + head.card = n := by
        simpa [tail, head] using
          Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
            (fun i : Fin n => n - 2 * k + 1 ≤ i.val)
      have hhead : n - 2 * k + 1 ≤ head.card := by
        let f : Fin (n - 2 * k + 1) → Fin n := fun j => ⟨j.val, by omega⟩
        have hsub : Finset.univ.image f ⊆ head := by
          intro i hi
          rcases Finset.mem_image.mp hi with ⟨j, _, rfl⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp only [f]; omega⟩
        have hinj : Function.Injective f := fun j₁ j₂ h =>
          Fin.ext (by simpa [f] using congrArg Fin.val h)
        calc n - 2 * k + 1 = (Finset.univ.image f).card := by
              rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
          _ ≤ head.card := Finset.card_le_card hsub
      omega
    omega

/-- **Matoušek's combinatorial lower bound (2004)** [Matousek2004, Section 2]. For `1 ≤ k` and
`2 * k ≤ n`, the Kneser graph `KG(n, k)` is NOT `(n - 2 * k + 1)`-colorable. -/
theorem not_kneserGraph_colorable {n k : ℕ} (hk : 1 ≤ k) (hn : 2 * k ≤ n) :
    ¬ (kneserGraph n k).Colorable (n - 2 * k + 1) := by
  classical
  rintro ⟨c⟩
  -- Helper sets `posSet x`, `negSet x`, and `supp x` of a sign vector `x : Fin n → Option Bool`.
  let posSet : (Fin n → Option Bool) → Finset (Fin n) :=
    fun x => Finset.univ.filter fun i => x i = some true
  let negSet : (Fin n → Option Bool) → Finset (Fin n) :=
    fun x => Finset.univ.filter fun i => x i = some false
  let suppSet : (Fin n → Option Bool) → Finset (Fin n) :=
    fun x => Finset.univ.filter fun i => x i ≠ none
  have hdisj_pn : ∀ x, Disjoint (posSet x) (negSet x) := by
    intro x
    rw [Finset.disjoint_left]
    intro i hp hne
    simp only [posSet, negSet, Finset.mem_filter, Finset.mem_univ, true_and] at hp hne
    rw [hp] at hne; cases hne
  have hsupp_eq : ∀ x, suppSet x = posSet x ∪ negSet x := by
    intro x; ext i
    simp only [suppSet, posSet, negSet, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and]
    cases hx : x i with
    | none => simp
    | some b => cases b <;> simp
  have hsupp_card : ∀ x, (suppSet x).card = (posSet x).card + (negSet x).card := fun x => by
    rw [hsupp_eq x, Finset.card_union_of_disjoint (hdisj_pn x)]
  have hneg_pos : ∀ x, posSet (fun i => (x i).map (!·)) = negSet x := by
    intro x; ext i
    simp only [posSet, negSet, Finset.mem_filter, Finset.mem_univ, true_and]
    cases x i with
    | none => simp
    | some b => cases b <;> simp
  have hneg_neg : ∀ x, negSet (fun i => (x i).map (!·)) = posSet x := by
    intro x; ext i
    simp only [posSet, negSet, Finset.mem_filter, Finset.mem_univ, true_and]
    cases x i with
    | none => simp
    | some b => cases b <;> simp
  have hneg_supp : ∀ x, suppSet (fun i => (x i).map (!·)) = suppSet x := by
    intro x; ext i
    simp only [suppSet, Finset.mem_filter, Finset.mem_univ, true_and]
    cases x i <;> simp
  -- Maximum color attained on `k`-subsets of `A ⊆ Fin n` (returns `0` if `|A| < k`, else `c + 1`).
  let maxCol : Finset (Fin n) → ℕ := fun A =>
    (A.powersetCard k).sup fun S =>
      if h : S.card = k then (c ⟨S, h⟩).val + 1 else 0
  have hmaxCol_pos_iff : ∀ A : Finset (Fin n), 0 < maxCol A ↔ k ≤ A.card := by
    intro A
    constructor
    · intro hpos
      by_contra hlt
      have hemp : A.powersetCard k = ∅ := Finset.powersetCard_eq_empty.mpr (by omega)
      simp [maxCol, hemp] at hpos
    · intro hle
      obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hle
      have hSmem : S ∈ A.powersetCard k := Finset.mem_powersetCard.mpr ⟨hSsub, hScard⟩
      have hle_sup := Finset.le_sup (f := fun T : Finset (Fin n) =>
        if h : T.card = k then (c ⟨T, h⟩).val + 1 else 0) hSmem
      simp only [hScard, ↓reduceDIte] at hle_sup
      change (c ⟨S, hScard⟩).val + 1 ≤ maxCol A at hle_sup
      omega
  have hmaxCol_le : ∀ A : Finset (Fin n), maxCol A ≤ n - 2 * k + 1 := by
    intro A
    refine Finset.sup_le fun S _ => ?_
    split_ifs with h
    · have := (c ⟨S, h⟩).isLt; omega
    · omega
  have hmaxCol_witness : ∀ A : Finset (Fin n), 0 < maxCol A →
      ∃ S : {S : Finset (Fin n) // S.card = k}, S.val ⊆ A ∧ (c S).val + 1 = maxCol A := by
    intro A hpos
    have hne : (A.powersetCard k).Nonempty := by
      obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq ((hmaxCol_pos_iff A).mp hpos)
      exact ⟨S, Finset.mem_powersetCard.mpr ⟨hSsub, hScard⟩⟩
    obtain ⟨S, hSmem, hSmax⟩ := Finset.exists_mem_eq_sup (A.powersetCard k) hne
      (fun T => if h : T.card = k then (c ⟨T, h⟩).val + 1 else 0)
    rcases Finset.mem_powersetCard.mp hSmem with ⟨hSsub, hScard⟩
    refine ⟨⟨S, hScard⟩, hSsub, ?_⟩
    simp only [maxCol, hSmax, hScard, ↓reduceDIte]
  -- Two disjoint sets cannot share the same positive `maxCol` (else `c` is not proper!).
  have hmaxCol_ne_of_disjoint : ∀ A B : Finset (Fin n), Disjoint A B → 0 < maxCol A →
      maxCol A ≠ maxCol B := by
    intro A B hdisj hpos heq
    obtain ⟨S, hSA, hSc⟩ := hmaxCol_witness A hpos
    obtain ⟨T, hTB, hTc⟩ := hmaxCol_witness B (heq ▸ hpos)
    have hST_disj : Disjoint S.val T.val := Disjoint.mono hSA hTB hdisj
    have hST_ne : S ≠ T := by
      intro h
      rw [h] at hST_disj
      have hne_T : T.val.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨i, hi⟩ := hne_T
      exact Finset.disjoint_left.mp hST_disj hi hi
    have hAdj : (kneserGraph n k).Adj S T := (kneserGraph_adj S T).mpr ⟨hST_ne, hST_disj⟩
    have hc_eq : c S = c T := Fin.ext (by omega)
    exact c.valid hAdj hc_eq
  -- Matoušek's antipodal labeling `lam : (Fin n → Option Bool) → ℤ`.
  let lam : (Fin n → Option Bool) → ℤ := fun x =>
    if h : (suppSet x).card ≤ 2 * k - 2 then
      if hne : (suppSet x).Nonempty then
        if (suppSet x).min' hne ∈ posSet x then ((suppSet x).card : ℤ)
        else -((suppSet x).card : ℤ)
      else 0
    else
      if maxCol (negSet x) < maxCol (posSet x) then
        ((2 * k - 2 + maxCol (posSet x) : ℕ) : ℤ)
      else
        -((2 * k - 2 + maxCol (negSet x) : ℕ) : ℤ)
  -- Verify `lam` satisfies all hypotheses of `octahedral_tucker` with `s = n - 1 < n`.
  have hsupp_ne : ∀ x, x ≠ (fun _ => none) → (suppSet x).Nonempty := by
    intro x hx
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply hx; funext i
    by_contra hi
    have : i ∈ suppSet x := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
    rw [hemp] at this; exact Finset.notMem_empty i this
  have hanti : ∀ x, x ≠ (fun _ => none) → lam (fun i => (x i).map (!·)) = -lam x := by
    intro x hx
    have hne_x := hsupp_ne x hx
    dsimp only [lam]
    rw [hneg_supp x, hneg_pos x, hneg_neg x]
    by_cases hle : (suppSet x).card ≤ 2 * k - 2
    · simp only [hle, hne_x, ↓reduceDIte]
      by_cases hmin_neg : (suppSet x).min' hne_x ∈ negSet x
      · have hmin_not_pos : (suppSet x).min' hne_x ∉ posSet x :=
          Finset.disjoint_right.mp (hdisj_pn x) hmin_neg
        simp [hmin_neg, hmin_not_pos]
      · have hmin_pos : (suppSet x).min' hne_x ∈ posSet x := by
          set v := (suppSet x).min' hne_x
          have hmem : v ∈ suppSet x := Finset.min'_mem (suppSet x) hne_x
          rw [hsupp_eq x, Finset.mem_union] at hmem
          exact hmem.resolve_right hmin_neg
        simp [hmin_neg, hmin_pos]
    · simp only [hle, ↓reduceDIte]
      by_cases h1 : maxCol (posSet x) < maxCol (negSet x)
      · have h2 : ¬ maxCol (negSet x) < maxCol (posSet x) := by omega
        simp [h1, h2]
      · by_cases h2 : maxCol (negSet x) < maxCol (posSet x)
        · simp [h1, h2]
        · have heq_m : maxCol (posSet x) = maxCol (negSet x) := by omega
          have hge : 2 * k - 1 ≤ (posSet x).card + (negSet x).card := by
            rw [← hsupp_card x]; omega
          have hpos_m : 0 < maxCol (posSet x) := by
            by_cases hp : k ≤ (posSet x).card
            · exact (hmaxCol_pos_iff _).mpr hp
            · rw [heq_m]; exact (hmaxCol_pos_iff _).mpr (by omega)
          exact absurd heq_m (hmaxCol_ne_of_disjoint (posSet x) (negSet x) (hdisj_pn x) hpos_m)
  have hne_lam : ∀ x, x ≠ (fun _ => none) → lam x ≠ 0 := by
    intro x hx
    have hne_x := hsupp_ne x hx
    dsimp only [lam]
    by_cases hle : (suppSet x).card ≤ 2 * k - 2
    · simp only [hle, hne_x, ↓reduceDIte]
      split_ifs
      · exact Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hne_x).ne'
      · exact neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hne_x).ne')
    · simp only [hle, ↓reduceDIte]
      split_ifs with hm
      · omega
      · have hge : 2 * k - 1 ≤ (posSet x).card + (negSet x).card := by
          rw [← hsupp_card x]; omega
        have hpos_neg : 0 < maxCol (negSet x) := by
          by_cases hp : k ≤ (posSet x).card
          · have := (hmaxCol_pos_iff _).mpr hp; omega
          · exact (hmaxCol_pos_iff _).mpr (by omega)
        omega
  have hbound : ∀ x, x ≠ (fun _ => none) → (lam x).natAbs ≤ n - 1 := by
    intro x hx
    have hne_x := hsupp_ne x hx
    dsimp only [lam]
    by_cases hle : (suppSet x).card ≤ 2 * k - 2
    · simp only [hle, hne_x, ↓reduceDIte]
      split_ifs
      · simp only [Int.natAbs_natCast]; omega
      · simp only [Int.natAbs_neg, Int.natAbs_natCast]; omega
    · simp only [hle, ↓reduceDIte]
      split_ifs
      · simp only [Int.natAbs_natCast]
        have := hmaxCol_le (posSet x); omega
      · simp only [Int.natAbs_neg, Int.natAbs_natCast]
        have := hmaxCol_le (negSet x); omega
  -- Apply octahedral Tucker's lemma with `s = n - 1 < n`!
  obtain ⟨x, y, hx, hy, hxy, hcomp⟩ :=
    Cslib.Combinatorics.octahedral_tucker (n := n) (s := n - 1) (by omega)
      lam hanti hbound
  have hne_x := hsupp_ne x hx
  have hne_y := hsupp_ne y hy
  have hpos_sub : posSet x ⊆ posSet y := by
    intro i hi
    simp only [posSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    rw [← hxy i (by simp [hi]), hi]
  have hneg_sub : negSet x ⊆ negSet y := by
    intro i hi
    simp only [negSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    rw [← hxy i (by simp [hi]), hi]
  have hsupp_sub : suppSet x ⊆ suppSet y := by
    intro i hi
    simp only [suppSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    rw [← hxy i hi]; exact hi
  -- Eliminate all cases using `hcomp : lam x + lam y = 0`.
  by_cases hxle : (suppSet x).card ≤ 2 * k - 2
  · by_cases hyle : (suppSet y).card ≤ 2 * k - 2
    · -- Both in small-support regime: `|lam x| = |lam y|` forces `|supp x| = |supp y|` ⇒ `x = y`!
      have hcard_eq : (suppSet x).card = (suppSet y).card := by
        have habs : (lam x).natAbs = (lam y).natAbs := by omega
        dsimp only [lam] at habs
        simp only [hxle, hyle, hne_x, hne_y, ↓reduceDIte] at habs
        split_ifs at habs <;> simpa using habs
      have hsupp_eq_xy : suppSet x = suppSet y :=
        Finset.eq_of_subset_of_card_le hsupp_sub hcard_eq.ge
      have hxy_eq : x = y := by
        funext i
        by_cases hi : x i = none
        · by_contra hne_yi
          have hmem_y : i ∈ suppSet y :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ i, by rw [hi] at hne_yi; exact Ne.symm hne_yi⟩
          rw [← hsupp_eq_xy] at hmem_y
          exact (Finset.mem_filter.mp hmem_y).2 hi
        · exact hxy i hi
      rw [hxy_eq] at hcomp
      exact hne_lam y hy (by omega)
    · -- `x` in small regime (`|lam x| ≤ 2k - 2`), `y` in large regime (`|lam y| ≥ 2k - 1`)!
      have hax : (lam x).natAbs ≤ 2 * k - 2 := by
        dsimp only [lam]; simp only [hxle, hne_x, ↓reduceDIte]
        split_ifs <;> simp <;> omega
      have hay : 2 * k - 1 ≤ (lam y).natAbs := by
        have hge : 2 * k - 1 ≤ (posSet y).card + (negSet y).card := by
          rw [← hsupp_card y]; omega
        dsimp only [lam]; simp only [hyle, ↓reduceDIte]
        split_ifs with hm
        · simp only [Int.natAbs_natCast]; omega
        · simp only [Int.natAbs_neg, Int.natAbs_natCast]
          have hpos_neg : 0 < maxCol (negSet y) := by
            by_cases hp : k ≤ (posSet y).card
            · have := (hmaxCol_pos_iff _).mpr hp; omega
            · exact (hmaxCol_pos_iff _).mpr (by omega)
          omega
      omega
  · have hyle : ¬ (suppSet y).card ≤ 2 * k - 2 := by
      have := Finset.card_le_card hsupp_sub; omega
    -- Both `x` and `y` lie in the large-support regime (`≥ 2k - 1`) with opposite signs!
    dsimp only [lam] at hcomp
    simp only [hxle, hyle, ↓reduceDIte] at hcomp
    split_ifs at hcomp with hmx hmy
    · -- Both positive: impossible!
      omega
    · -- `lam x > 0` (`posSet x`) and `lam y < 0` (`negSet y`), same positive color!
      have hcol_eq : maxCol (posSet x) = maxCol (negSet y) := by omega
      have hpos_m : 0 < maxCol (posSet x) := by omega
      exact absurd hcol_eq
        (hmaxCol_ne_of_disjoint _ _ (Disjoint.mono_left hpos_sub (hdisj_pn y)) hpos_m)
    · -- `lam x < 0` (`negSet x`) and `lam y > 0` (`posSet y`), same positive color!
      have hcol_eq : maxCol (negSet x) = maxCol (posSet y) := by omega
      have hpos_m : 0 < maxCol (negSet x) := by omega
      exact absurd hcol_eq
        (hmaxCol_ne_of_disjoint _ _ (Disjoint.mono_left hneg_sub (hdisj_pn y).symm) hpos_m)
    · -- Both negative: impossible!
      have hge_x : 2 * k - 1 ≤ (posSet x).card + (negSet x).card := by
        rw [← hsupp_card x]; omega
      have hpos_nx : 0 < maxCol (negSet x) := by
        by_cases hp : k ≤ (posSet x).card
        · have := (hmaxCol_pos_iff _).mpr hp; omega
        · exact (hmaxCol_pos_iff _).mpr (by omega)
      omega

/-- **Lovász–Kneser theorem** ([Lovasz1978], [Matousek2004, Section 2]). For `1 ≤ k` and
`2 * k ≤ n`, the chromatic number of the Kneser graph `KG(n, k)` is exactly `n - 2 * k + 2`. -/
theorem kneserGraph_chromaticNumber {n k : ℕ} (hk : 1 ≤ k) (hn : 2 * k ≤ n) :
    (kneserGraph n k).chromaticNumber = ((n - 2 * k + 2 : ℕ) : ℕ∞) := by
  have heq : ((n - 2 * k + 2 : ℕ) : ℕ∞) = ((n - 2 * k + 1 : ℕ) : ℕ∞) + 1 := by
    exact_mod_cast (show n - 2 * k + 2 = (n - 2 * k + 1) + 1 by omega)
  rw [heq, SimpleGraph.chromaticNumber_eq_iff_colorable_not_colorable]
  exact ⟨kneserGraph_colorable hk hn, not_kneserGraph_colorable hk hn⟩

end SimpleGraph
