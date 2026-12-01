/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.Lean.Submodular.Basic
public import CslibFrontier.Algorithms.Lean.Query.Submodular.ValueQuery
public import CslibFrontier.Algorithms.Lean.Query.SumQuery
public import CslibFrontier.Probability.PMF.Coin
public import Cslib.Algorithms.Lean.Query.Bounds
public import Cslib.Foundations.Control.Monad.IsMonadHom
import CslibFrontier.Foundations.Combinatorics.WeightedCut
import CslibFrontier.Foundations.Combinatorics.WeightedCut.MinCutBetween
import CslibFrontier.Foundations.Data.List.EraseDups
import CslibFrontier.Probability.PMF.Expect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Double Greedy for Unconstrained Non-Monotone Submodular Maximization

This module formalizes the deterministic (`1/3`-approximation) and randomized (`1/2`-approximation
in expectation) Double Greedy algorithms of Buchbinder, Feldman, Naor, and Schwartz
([BuchbinderFeldmanNaorSchwartz2015], Theorems 1.1–1.2 and 2.3, Algorithms 1–2) for maximizing a
**non-monotone**, nonnegative submodular set function `f : Finset α → β` over a finite ground list
`xs : List α`.

## Algorithm design, query model, and source mapping

Starting from `X₀ = ∅` and `Y₀ = U` (`U = xs.eraseDups.toFinset`), the algorithm sweeps once over
the `n = xs.toFinset.card` distinct ground elements `e₁, …, eₙ`:
1. At element `e`, let `a = f (insert e X) - f X` and `b = f (Y.erase e) - f Y` (`0 ≤ a + b` by
   submodularity; [BuchbinderFeldmanNaorSchwartz2015], Lemma 2.1, p. 1387).
2. **Deterministic Double Greedy (`doubleGreedyDet`; Algorithm 1, §2, p. 1387):** inserts `e` into
   `X` when `b ≤ a`, and erases `e` from `Y` otherwise. Works over any linearly ordered additive
   group (`ℤ`, `ℚ`, `ℝ`).
3. **Randomized Double Greedy (`doubleGreedyRand`; Algorithm 2, §3, p. 1390):** over `ℝ`, sets
   `a' = max a 0`, `b' = max b 0`, and inserts `e` into `X` with exact real probability
   `p = a' / (a' + b')` (`1` when `a' + b' = 0`, matching footnote `*` on p. 1390) via
   `Cslib.Probability.PMF.coin`, erasing `e` from `Y` otherwise.
4. **Exact `2n` value-oracle query count (§1.1, p. 1386):** the monadic loops cache `(f X, f Y)`
   and exploit the last-element identity `insert eₙ X = Y`, `Y.erase eₙ = X` so the final element
   needs no new oracle calls. Both `doubleGreedyDetQuery` and `doubleGreedyRandQuery` make
   **exactly** `2 * xs.toFinset.card` value-oracle queries on every oracle and every sample path
   (with `doubleGreedyRandQuery` charging `xs.toFinset.card` coin flips separately via `SumQuery`).
   *Scope note:* [BuchbinderFeldmanNaorSchwartz2015] Theorems 1.1–1.2 define linear time on p. 1386
   as `O(n)` value-oracle queries and `O(n)` other operations; this module formalizes the
   approximation guarantees (under the weaker boundary nonnegativity hypotheses `0 ≤ f ∅` and
   `0 ≤ f xs.toFinset` rather than global `f ≥ 0`) and exact `2n` value-oracle query bounds in
   `Cslib.FreeM`, without claiming a Word-RAM or Turing-machine bound for non-oracle operations.

## Main definitions

* `Cslib.Algorithms.Lean.Submodular.doubleGreedyDet`, `doubleGreedyDetM`: pure and monadic
  deterministic Double Greedy algorithms (Algorithm 1).
* `Cslib.Algorithms.Lean.Submodular.doubleGreedyRandM`, `doubleGreedyRand`: monadic randomized
  Double Greedy and its `PMF (Finset α)` law (Algorithm 2).
* `Cslib.Query.doubleGreedyDetQuery`, `Cslib.Query.CoinQuery`, `Cslib.Query.doubleGreedyRandQuery`,
  `Cslib.Query.doubleGreedyRandHandler`: `FreeM` oracle programs and `PMF` interpreter for exact
  value-query and coin-flip counting.

## Main results

* `doubleGreedyDet_subset_toFinset`, `add_add_le_three_nsmul_doubleGreedyDet`,
  `le_three_nsmul_doubleGreedyDet`, `div_three_le_doubleGreedyDet`: deterministic `1/3`
  approximation (`f OPT + f ∅ + f U ≤ 3 • f (doubleGreedyDet f xs)` without monotonicity;
  [BuchbinderFeldmanNaorSchwartz2015], §2 Lemma 2.2 and Proof of Theorem 1.1, pp. 1387–1388).
* `doubleGreedyRand_support_subset`, `two_mul_add_add_le_four_mul_expected_doubleGreedyRand`,
  `div_two_le_expected_doubleGreedyRand`: randomized `1/2` approximation in expectation
  (`2 * f OPT + f ∅ + f U ≤ 4 * E[f(S)]` without monotonicity;
  [BuchbinderFeldmanNaorSchwartz2015], §3 Lemma 3.1 and Proof of Theorem 1.2, pp. 1389–1392).
* `eval_doubleGreedyDetQuery`, `countQueries_doubleGreedyDetQuery_eq`,
  `doubleGreedyDetQuery_upperBound`: exact `2 * xs.toFinset.card` deterministic value-query count.
* `liftM_doubleGreedyRandQuery`, `countInl_doubleGreedyRandQuery_eq`,
  `countInr_doubleGreedyRandQuery_eq`: distributional soundness and exact `2 * xs.toFinset.card`
  per-sample-path value-query count (and `xs.toFinset.card` coin flips) for randomized Double
  Greedy.
* `exists_tight_doubleGreedyDet`, `exists_doubleGreedyRand_beats_det_and_third`: asymptotic
  `1/3` tightness of deterministic Double Greedy ([BuchbinderFeldmanNaorSchwartz2015], §2.1
  Theorem 2.3, pp. 1388–1389, realized by a 3-vertex weighted digraph) and a concrete non-monotone
  directed-cut witness where randomized Double Greedy strictly beats both `1/3` and deterministic
  Double Greedy (achieving exact expected value `11 / 3` vs optimum `5` and deterministic `2`).

## References

* [BuchbinderFeldmanNaorSchwartz2015] Niv Buchbinder, Moran Feldman, Joseph (Seffi) Naor, and
  Roy Schwartz, *A Tight Linear Time (1/2)-Approximation for Unconstrained Submodular
  Maximization*, SIAM J. Comput. 44(5), 1384–1402, 2015 (Theorems 1.1–1.2, p. 1385; oracle-query
  model, §1.1, p. 1386; Algorithm 1 and Lemmas 2.1–2.2, §2, pp. 1387–1388; Theorem 2.3, §2.1,
  pp. 1388–1389; Algorithm 2 and Lemma 3.1, §3, pp. 1389–1392).
-/

public section

open Cslib (IsMonadHom)
open Cslib.Probability.PMF (coin coin_apply_toReal)
open Cslib.WeightedCut (cutWeight cutWeight_union_add_cutWeight_inter_le_of_nonneg)
open scoped unitInterval

namespace Cslib.Algorithms.Lean.Submodular

/-! ## Shared `Finset` and submodularity step invariants -/

section Invariants

variable {α : Type*} [DecidableEq α]

private theorem mem_of_sdiff_eq_cons {X Y : Finset α} {e : α} {es : List α}
    (hdiff : Y \ X = (e :: es).toFinset) : e ∉ X ∧ e ∈ Y := by
  have he : e ∈ Y \ X := by rw [hdiff]; simp
  exact ⟨(Finset.mem_sdiff.mp he).2, (Finset.mem_sdiff.mp he).1⟩

private theorem insert_and_erase_of_sdiff_singleton {X Y : Finset α} {e : α}
    (hXY : X ⊆ Y) (hdiff : Y \ X = ({e} : Finset α)) :
    insert e X = Y ∧ Y.erase e = X := by
  obtain ⟨heY, heX⟩ := Finset.mem_sdiff.mp (hdiff ▸ Finset.mem_singleton_self e)
  constructor
  · ext x
    simp only [Finset.mem_insert]
    refine ⟨fun h => h.elim (· ▸ heY) (hXY ·), fun hxY => ?_⟩
    by_cases hxX : x ∈ X
    · exact Or.inr hxX
    · exact Or.inl (Finset.mem_singleton.mp (hdiff ▸ Finset.mem_sdiff.mpr ⟨hxY, hxX⟩))
  · ext x
    simp only [Finset.mem_erase]
    refine ⟨fun ⟨hne, hxY⟩ => ?_, fun hxX => ⟨fun h => heX (h ▸ hxX), hXY hxX⟩⟩
    by_contra hxX
    exact hne (Finset.mem_singleton.mp (hdiff ▸ Finset.mem_sdiff.mpr ⟨hxY, hxX⟩))

private theorem sdiff_insert_eq_of_cons {X Y : Finset α} {e : α} {es : List α}
    (hXY : X ⊆ Y) (hdiff : Y \ X = (e :: es).toFinset) (hnodup : (e :: es).Nodup) :
    insert e X ⊆ Y ∧ Y \ insert e X = es.toFinset := by
  obtain ⟨_, heY⟩ := mem_of_sdiff_eq_cons hdiff
  have he_es : e ∉ es := (List.nodup_cons.mp hnodup).1
  refine ⟨Finset.insert_subset heY hXY, ?_⟩
  ext x
  simp only [Finset.mem_sdiff, Finset.mem_insert, List.mem_toFinset, not_or]
  have hx : x ∈ Y ∧ x ∉ X ↔ x = e ∨ x ∈ es := by
    simpa only [Finset.mem_sdiff, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset] using
      Finset.ext_iff.mp hdiff x
  exact ⟨fun ⟨hxY, hne, hxX⟩ => (hx.mp ⟨hxY, hxX⟩).resolve_left hne,
    fun hxes => let ⟨hxY, hxX⟩ := hx.mpr (Or.inr hxes); ⟨hxY, fun h => he_es (h ▸ hxes), hxX⟩⟩

private theorem sdiff_erase_eq_of_cons {X Y : Finset α} {e : α} {es : List α}
    (hXY : X ⊆ Y) (hdiff : Y \ X = (e :: es).toFinset) (hnodup : (e :: es).Nodup) :
    X ⊆ Y.erase e ∧ Y.erase e \ X = es.toFinset := by
  obtain ⟨heX, _⟩ := mem_of_sdiff_eq_cons hdiff
  have he_es : e ∉ es := (List.nodup_cons.mp hnodup).1
  refine ⟨Finset.subset_erase.mpr ⟨hXY, heX⟩, ?_⟩
  ext x
  simp only [Finset.mem_sdiff, Finset.mem_erase, List.mem_toFinset]
  have hx : x ∈ Y ∧ x ∉ X ↔ x = e ∨ x ∈ es := by
    simpa only [Finset.mem_sdiff, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset] using
      Finset.ext_iff.mp hdiff x
  exact ⟨fun ⟨⟨hne, hxY⟩, hxX⟩ => (hx.mp ⟨hxY, hxX⟩).resolve_left hne,
    fun hxes => let ⟨hxY, hxX⟩ := hx.mpr (Or.inr hxes); ⟨⟨fun h => he_es (h ▸ hxes), hxY⟩, hxX⟩⟩

private theorem opt_step_insert {OPT X Y : Finset α} {e : α} (heY : e ∈ Y) :
    (OPT ∪ insert e X) ∩ Y =
      if e ∈ OPT then (OPT ∪ X) ∩ Y else insert e ((OPT ∪ X) ∩ Y) := by
  split_ifs with heOPT
  · congr 1
    ext x
    simp only [Finset.mem_union, Finset.mem_insert]
    exact ⟨fun h => h.elim Or.inl (fun h' => h'.elim (fun h'' => Or.inl (h'' ▸ heOPT)) Or.inr),
      fun h => h.elim Or.inl (fun hx => Or.inr (Or.inr hx))⟩
  · ext x
    simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_insert]
    constructor
    · rintro ⟨h1, hxY⟩
      rcases h1 with hxO | rfl | hxX
      · exact Or.inr ⟨Or.inl hxO, hxY⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨Or.inr hxX, hxY⟩
    · rintro (rfl | ⟨h1, hxY⟩)
      · exact ⟨Or.inr (Or.inl rfl), heY⟩
      · exact ⟨h1.elim Or.inl (fun hxX => Or.inr (Or.inr hxX)), hxY⟩

private theorem opt_step_erase {OPT X Y : Finset α} {e : α} (heX : e ∉ X) :
    (OPT ∪ X) ∩ Y.erase e =
      if e ∈ OPT then ((OPT ∪ X) ∩ Y).erase e else (OPT ∪ X) ∩ Y := by
  split_ifs with heOPT
  · ext x
    simp only [Finset.mem_inter, Finset.mem_erase]
    tauto
  · ext x
    simp only [Finset.mem_inter, Finset.mem_erase, Finset.mem_union]
    refine ⟨fun ⟨h1, _, hxY⟩ => ⟨h1, hxY⟩, fun ⟨h1, hxY⟩ => ⟨h1, fun h => ?_, hxY⟩⟩
    subst h
    exact h1.elim heOPT heX

variable {β : Type*} [AddCommGroup β] [LinearOrder β] [IsOrderedAddMonoid β]

/-- Submodularity implies `0 ≤ a + b` at every Double Greedy step, where
`a = f (insert e X) - f X` and `b = f (Y.erase e) - f Y`. -/
private theorem add_gains_nonneg {f : Finset α → β} (hf : IsSubmodular f)
    {X Y : Finset α} {e : α} (hXY : X ⊆ Y) (heX : e ∉ X) (heY : e ∈ Y) :
    0 ≤ (f (insert e X) - f X) + (f (Y.erase e) - f Y) := by
  have hsub : X ⊆ Y.erase e := Finset.subset_erase.mpr ⟨hXY, heX⟩
  have hmg := hf.marginalGain_le e hsub (Finset.notMem_erase e Y)
  simp only [marginalGain, Finset.insert_erase heY] at hmg
  have h0 : (0 : β) ≤ (f (insert e X) - f X) - (f Y - f (Y.erase e)) := sub_nonneg.mpr hmg
  simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using h0

/-- When `e ∉ OPT`, adding `e` to `OPT_cur = (OPT ∪ X) ∩ Y` drops `f` by at most
`b = f (Y.erase e) - f Y`. -/
private theorem sub_opt_insert_le_b {f : Finset α → β} (hf : IsSubmodular f)
    {OPT X Y : Finset α} {e : α} (heX : e ∉ X) (heY : e ∈ Y) (heOPT : e ∉ OPT) :
    f ((OPT ∪ X) ∩ Y) - f ((OPT ∪ insert e X) ∩ Y) ≤ f (Y.erase e) - f Y := by
  rw [opt_step_insert heY]
  simp only [heOPT, ↓reduceIte]
  have hnotmem : e ∉ (OPT ∪ X) ∩ Y := by simp [heOPT, heX]
  have hsub : (OPT ∪ X) ∩ Y ⊆ Y.erase e :=
    Finset.subset_erase.mpr ⟨Finset.inter_subset_right, hnotmem⟩
  have hmg := hf.marginalGain_le e hsub (Finset.notMem_erase e Y)
  simp only [marginalGain, Finset.insert_erase heY] at hmg
  have h3 : f ((OPT ∪ X) ∩ Y) - f (insert e ((OPT ∪ X) ∩ Y)) ≤ -(f Y - f (Y.erase e)) := by
    rw [le_neg, neg_sub]
    exact hmg
  simpa only [neg_sub] using h3

/-- When `e ∈ OPT`, removing `e` from `OPT_cur = (OPT ∪ X) ∩ Y` drops `f` by at most
`a = f (insert e X) - f X`. -/
private theorem sub_opt_erase_le_a {f : Finset α → β} (hf : IsSubmodular f)
    {OPT X Y : Finset α} {e : α} (hXY : X ⊆ Y) (heX : e ∉ X) (heY : e ∈ Y) (heOPT : e ∈ OPT) :
    f ((OPT ∪ X) ∩ Y) - f ((OPT ∪ X) ∩ Y.erase e) ≤ f (insert e X) - f X := by
  rw [opt_step_erase heX]
  simp only [heOPT, ↓reduceIte]
  have hmem : e ∈ (OPT ∪ X) ∩ Y := Finset.mem_inter.mpr ⟨Finset.mem_union_left _ heOPT, heY⟩
  have hsub : X ⊆ ((OPT ∪ X) ∩ Y).erase e :=
    Finset.subset_erase.mpr ⟨Finset.subset_inter Finset.subset_union_right hXY, heX⟩
  have hmg := hf.marginalGain_le e hsub (Finset.notMem_erase e _)
  simpa only [marginalGain, Finset.insert_erase hmem] using hmg

end Invariants

/-! ## Deterministic Double Greedy (`1/3`-approximation) -/

section Deterministic

/-- Pure cached loop of deterministic Double Greedy over remaining distinct elements `es`.
Maintains `valX = f X`, `valY = f Y`, and uses the last-element identity `insert e X = Y`,
`Y.erase e = X` to save the final two oracle evaluations. -/
private def doubleGreedyDetLoop {α β : Type*} [DecidableEq α] [Sub β] [LE β]
    [DecidableLE β] (f : Finset α → β) (X Y : Finset α) (valX valY : β) : List α → Finset α
  | [] => X
  | [e] =>
    let a := valY - valX
    let b := valX - valY
    if b ≤ a then insert e X else X
  | e :: e' :: es =>
    let vX' := f (insert e X)
    let vY' := f (Y.erase e)
    let a := vX' - valX
    let b := vY' - valY
    if b ≤ a then
      doubleGreedyDetLoop f (insert e X) Y vX' valY (e' :: es)
    else
      doubleGreedyDetLoop f X (Y.erase e) valX vY' (e' :: es)

/-- Pure deterministic Double Greedy algorithm ([BuchbinderFeldmanNaorSchwartz2015]) on ground
list `xs`. -/
def doubleGreedyDet {α β : Type*} [DecidableEq α] [Sub β] [LE β] [DecidableLE β]
    (f : Finset α → β) (xs : List α) : Finset α :=
  match xs.eraseDups with
  | [] => ∅
  | e :: es =>
    let U := (e :: es).toFinset
    doubleGreedyDetLoop f ∅ U (f ∅) (f U) (e :: es)

@[simp] theorem doubleGreedyDet_nil {α β : Type*} [DecidableEq α] [Sub β] [LE β] [DecidableLE β]
    (f : Finset α → β) : doubleGreedyDet f [] = ∅ := by
  unfold doubleGreedyDet
  rfl

/-- Monadic cached loop of deterministic Double Greedy, issuing `2` oracle calls per non-final
element and `0` calls on the final element. -/
private def doubleGreedyDetLoopM {α β : Type} {m : Type → Type*} [Monad m] [DecidableEq α]
    [Sub β] [LE β] [DecidableLE β]
    (evalSet : Finset α → m β) (X Y : Finset α) (valX valY : β) : List α → m (Finset α)
  | [] => return X
  | [e] =>
    let a := valY - valX
    let b := valX - valY
    return if b ≤ a then insert e X else X
  | e :: e' :: es => do
    let vX' ← evalSet (insert e X)
    let vY' ← evalSet (Y.erase e)
    let a := vX' - valX
    let b := vY' - valY
    if b ≤ a then
      doubleGreedyDetLoopM evalSet (insert e X) Y vX' valY (e' :: es)
    else
      doubleGreedyDetLoopM evalSet X (Y.erase e) valX vY' (e' :: es)

/-- Monadic deterministic Double Greedy algorithm with value-oracle callback `evalSet`. -/
def doubleGreedyDetM {α β : Type} {m : Type → Type*} [Monad m] [DecidableEq α]
    [Sub β] [LE β] [DecidableLE β]
    (evalSet : Finset α → m β) (xs : List α) : m (Finset α) :=
  match xs.eraseDups with
  | [] => return ∅
  | e :: es => do
    let U := (e :: es).toFinset
    let vX ← evalSet ∅
    let vY ← evalSet U
    doubleGreedyDetLoopM evalSet ∅ U vX vY (e :: es)

/-! ### Monad homomorphism and `pure`/`Id.run` bridges -/

section DetBridges

variable {α β : Type} [DecidableEq α] [Sub β] [LE β] [DecidableLE β]
  {m n : Type → Type*} [Monad m] [Monad n]

private theorem doubleGreedyDetLoopM_pure [LawfulMonad m]
    (f : Finset α → β) (X Y : Finset α) (valX valY : β) (es : List α) :
    doubleGreedyDetLoopM (fun T => (pure (f T) : m β)) X Y valX valY es =
      pure (doubleGreedyDetLoop f X Y valX valY es) := by
  match es with
  | [] => rfl
  | [e] => rfl
  | e :: e' :: es =>
    simp only [doubleGreedyDetLoopM, doubleGreedyDetLoop, pure_bind]
    split_ifs <;> exact doubleGreedyDetLoopM_pure f _ _ _ _ (e' :: es)

@[simp] theorem doubleGreedyDetM_pure [LawfulMonad m] (f : Finset α → β) (xs : List α) :
    doubleGreedyDetM (fun T => (pure (f T) : m β)) xs = pure (doubleGreedyDet f xs) := by
  unfold doubleGreedyDetM doubleGreedyDet
  cases xs.eraseDups with
  | nil => rfl
  | cons e es => simp [doubleGreedyDetLoopM_pure]

@[simp] theorem idRun_doubleGreedyDetM (evalSet : Finset α → Id β) (xs : List α) :
    Id.run (doubleGreedyDetM evalSet xs) =
      doubleGreedyDet (fun T => Id.run (evalSet T)) xs :=
  doubleGreedyDetM_pure (m := Id) (fun T => Id.run (evalSet T)) xs

private theorem map_doubleGreedyDetLoopM {φ : {γ : Type} → m γ → n γ} (hφ : IsMonadHom m n φ)
    (evalSet : Finset α → m β) (X Y : Finset α) (valX valY : β) (es : List α) :
    φ (doubleGreedyDetLoopM evalSet X Y valX valY es) =
      doubleGreedyDetLoopM (fun T => φ (evalSet T)) X Y valX valY es := by
  match es with
  | [] => exact hφ.map_pure _
  | [e] => exact hφ.map_pure _
  | e :: e' :: es =>
    simp only [doubleGreedyDetLoopM, hφ.map_bind]
    congr 1 with vX' : 1
    congr 1 with vY' : 1
    split_ifs <;> exact map_doubleGreedyDetLoopM hφ evalSet _ _ _ _ (e' :: es)

@[grind .]
theorem _root_.Cslib.IsMonadHom.map_doubleGreedyDetM
    {φ : {γ : Type} → m γ → n γ} (hφ : IsMonadHom m n φ)
    (evalSet : Finset α → m β) (xs : List α) :
    φ (doubleGreedyDetM evalSet xs) =
      doubleGreedyDetM (fun T => φ (evalSet T)) xs := by
  unfold doubleGreedyDetM
  cases xs.eraseDups with
  | nil => exact hφ.map_pure _
  | cons e es =>
    simp only [hφ.map_bind]
    congr 1 with vX : 1
    congr 1 with vY : 1
    exact map_doubleGreedyDetLoopM hφ evalSet _ _ _ _ (e :: es)

end DetBridges

/-! ### Uncached specification, feasibility, and `1/3` approximation -/

section DetAnalysis

private def doubleGreedyDetRaw {α β : Type*} [DecidableEq α] [Sub β] [LE β] [DecidableLE β]
    (f : Finset α → β) : Finset α → Finset α → List α → Finset α
  | X, _, [] => X
  | X, Y, e :: es =>
    let a := f (insert e X) - f X
    let b := f (Y.erase e) - f Y
    if b ≤ a then
      doubleGreedyDetRaw f (insert e X) Y es
    else
      doubleGreedyDetRaw f X (Y.erase e) es

private theorem doubleGreedyDetLoop_eq_raw {α β : Type*} [DecidableEq α] [Sub β] [LE β]
    [DecidableLE β] (f : Finset α → β) (X Y : Finset α) (es : List α)
    (hXY : X ⊆ Y) (hdiff : Y \ X = es.toFinset) (hnodup : es.Nodup) :
    doubleGreedyDetLoop f X Y (f X) (f Y) es = doubleGreedyDetRaw f X Y es := by
  match es with
  | [] => rfl
  | [e] =>
    have hsing : Y \ X = {e} := by simpa using hdiff
    obtain ⟨hins, her⟩ := insert_and_erase_of_sdiff_singleton hXY hsing
    simp only [doubleGreedyDetLoop, doubleGreedyDetRaw, hins, her]
  | e :: e' :: rest =>
    have hnodup' : (e' :: rest).Nodup := (List.nodup_cons.mp hnodup).2
    obtain ⟨hXY1, hdiff1⟩ := sdiff_insert_eq_of_cons hXY hdiff hnodup
    obtain ⟨hXY2, hdiff2⟩ := sdiff_erase_eq_of_cons hXY hdiff hnodup
    rw [doubleGreedyDetLoop, doubleGreedyDetRaw]
    dsimp only
    split_ifs
    · exact doubleGreedyDetLoop_eq_raw f (insert e X) Y (e' :: rest) hXY1 hdiff1 hnodup'
    · exact doubleGreedyDetLoop_eq_raw f X (Y.erase e) (e' :: rest) hXY2 hdiff2 hnodup'

private theorem doubleGreedyDet_eq_raw {α β : Type*} [DecidableEq α] [Sub β] [LE β] [DecidableLE β]
    (f : Finset α → β) (xs : List α) :
    doubleGreedyDet f xs = doubleGreedyDetRaw f ∅ xs.toFinset xs.eraseDups := by
  unfold doubleGreedyDet
  cases h : xs.eraseDups with
  | nil => rfl
  | cons e es =>
    have hU : (e :: es).toFinset = xs.toFinset := by
      rw [← h, List.toFinset_eraseDups]
    have hnodup : (e :: es).Nodup := h ▸ List.nodup_eraseDups xs
    dsimp only
    rw [hU]
    exact doubleGreedyDetLoop_eq_raw f ∅ xs.toFinset (e :: es) (Finset.empty_subset _)
      (by simp [hU]) hnodup

private theorem doubleGreedyDetRaw_comp {α β γ : Type*} [DecidableEq α]
    [Sub β] [LE β] [DecidableLE β] [Sub γ] [LE γ] [DecidableLE γ]
    (g : β → γ) (hsub : ∀ x y, g x - g y = g (x - y)) (hle : ∀ x y, g x ≤ g y ↔ x ≤ y)
    (f : Finset α → β) (X Y : Finset α) (es : List α) :
    doubleGreedyDetRaw (fun S => g (f S)) X Y es = doubleGreedyDetRaw f X Y es := by
  induction es generalizing X Y with
  | nil => rfl
  | cons e es ih =>
    simp only [doubleGreedyDetRaw, hsub, hle]
    split_ifs <;> exact ih _ _

private theorem doubleGreedyDet_comp {α β γ : Type*} [DecidableEq α]
    [Sub β] [LE β] [DecidableLE β] [Sub γ] [LE γ] [DecidableLE γ]
    (g : β → γ) (hsub : ∀ x y, g x - g y = g (x - y)) (hle : ∀ x y, g x ≤ g y ↔ x ≤ y)
    (f : Finset α → β) (xs : List α) :
    doubleGreedyDet (fun S => g (f S)) xs = doubleGreedyDet f xs := by
  rw [doubleGreedyDet_eq_raw, doubleGreedyDet_eq_raw]
  exact doubleGreedyDetRaw_comp g hsub hle f ∅ xs.toFinset xs.eraseDups

private theorem doubleGreedyDetRaw_subset {α β : Type*} [DecidableEq α] [Sub β] [LE β]
    [DecidableLE β] (f : Finset α → β) (X Y : Finset α) (es : List α)
    (hXY : X ⊆ Y) (hdiff : Y \ X = es.toFinset) (hnodup : es.Nodup) :
    doubleGreedyDetRaw f X Y es ⊆ Y := by
  induction es generalizing X Y with
  | nil => exact hXY
  | cons e es ih =>
    have hnodup' : es.Nodup := (List.nodup_cons.mp hnodup).2
    obtain ⟨hXY1, hdiff1⟩ := sdiff_insert_eq_of_cons hXY hdiff hnodup
    obtain ⟨hXY2, hdiff2⟩ := sdiff_erase_eq_of_cons hXY hdiff hnodup
    simp only [doubleGreedyDetRaw]
    split_ifs
    · exact ih (insert e X) Y hXY1 hdiff1 hnodup'
    · exact (ih X (Y.erase e) hXY2 hdiff2 hnodup').trans (Finset.erase_subset e Y)

/-- The output of `doubleGreedyDet` is a subset of the ground list `xs`. -/
theorem doubleGreedyDet_subset_toFinset {α β : Type*} [DecidableEq α] [Sub β] [LE β] [DecidableLE β]
    (f : Finset α → β) (xs : List α) :
    doubleGreedyDet f xs ⊆ xs.toFinset := by
  rw [doubleGreedyDet_eq_raw]
  exact doubleGreedyDetRaw_subset f ∅ xs.toFinset xs.eraseDups (Finset.empty_subset _)
    (by simp [List.toFinset_eraseDups]) (List.nodup_eraseDups xs)

private theorem nonneg_of_le_self_of_add_nonneg {β : Type*} [AddCommGroup β] [LinearOrder β]
    [IsOrderedAddMonoid β] {a b : β} (hab : 0 ≤ a + b) (hba : b ≤ a) : 0 ≤ a := by
  by_contra hlt
  push Not at hlt
  have h1 : a + b < 0 := (add_le_add_right hba a).trans_lt (by simpa using add_lt_add hlt hlt)
  exact not_lt_of_ge hab h1

private theorem doubleGreedyDetRaw_potential {α β : Type*} [DecidableEq α]
    [AddCommGroup β] [LinearOrder β] [IsOrderedAddMonoid β]
    {f : Finset α → β} (hf : IsSubmodular f) (OPT : Finset α)
    (X Y : Finset α) (es : List α)
    (hXY : X ⊆ Y) (hdiff : Y \ X = es.toFinset) (hnodup : es.Nodup) :
    f ((OPT ∪ X) ∩ Y) + f X + f Y ≤ 3 • f (doubleGreedyDetRaw f X Y es) := by
  induction es generalizing X Y with
  | nil =>
    have hYX : Y = X := Finset.Subset.antisymm
      (Finset.sdiff_eq_empty_iff_subset.mp (by simpa using hdiff)) hXY
    have hopt : (OPT ∪ X) ∩ X = X := Finset.inter_eq_right.mpr Finset.subset_union_right
    rw [hYX, hopt, doubleGreedyDetRaw]
    rw [show (3 : ℕ) • f X = f X + f X + f X by simp [three_nsmul, add_assoc]]
  | cons e es ih =>
    have hnodup' : es.Nodup := (List.nodup_cons.mp hnodup).2
    obtain ⟨heX, heY⟩ := mem_of_sdiff_eq_cons hdiff
    obtain ⟨hXY1, hdiff1⟩ := sdiff_insert_eq_of_cons hXY hdiff hnodup
    obtain ⟨hXY2, hdiff2⟩ := sdiff_erase_eq_of_cons hXY hdiff hnodup
    have hab := add_gains_nonneg hf hXY heX heY
    set a := f (insert e X) - f X
    set b := f (Y.erase e) - f Y
    simp only [doubleGreedyDetRaw]
    split_ifs with hba
    · have hstep : f ((OPT ∪ X) ∩ Y) - f ((OPT ∪ insert e X) ∩ Y) ≤ a := by
        by_cases heOPT : e ∈ OPT
        · rw [opt_step_insert heY]
          simp only [heOPT, ↓reduceIte, sub_self]
          exact nonneg_of_le_self_of_add_nonneg hab hba
        · exact (sub_opt_insert_le_b hf heX heY heOPT).trans hba
      have hle : f ((OPT ∪ X) ∩ Y) + f X + f Y ≤
          f ((OPT ∪ insert e X) ∩ Y) + f (insert e X) + f Y :=
        add_le_add_left ((sub_le_sub_iff.mp hstep).trans_eq (add_comm _ _)) (f Y)
      exact hle.trans (ih (insert e X) Y hXY1 hdiff1 hnodup')
    · have hab_lt : a < b := lt_of_not_ge hba
      have hstep : f ((OPT ∪ X) ∩ Y) - f ((OPT ∪ X) ∩ Y.erase e) ≤ b := by
        by_cases heOPT : e ∈ OPT
        · exact (sub_opt_erase_le_a hf hXY heX heY heOPT).trans hab_lt.le
        · rw [opt_step_erase heX]
          simp only [heOPT, ↓reduceIte, sub_self]
          exact nonneg_of_le_self_of_add_nonneg (by rwa [add_comm]) hab_lt.le
      have hle : f ((OPT ∪ X) ∩ Y) + f X + f Y ≤
          f ((OPT ∪ X) ∩ Y.erase e) + f X + f (Y.erase e) := by
        simpa only [add_assoc, add_comm, add_left_comm] using
          add_le_add_left (sub_le_sub_iff.mp hstep) (f X)
      exact hle.trans (ih X (Y.erase e) hXY2 hdiff2 hnodup')

/-- **Deterministic Double Greedy Exact Potential Bound**
([BuchbinderFeldmanNaorSchwartz2015], §2, Proof of Theorem 1.1 via Lemma 2.2, p. 1388):
for any submodular function `f : Finset α → β` (not necessarily monotone or nonnegative) over a
linearly ordered additive group and any subset `OPT ⊆ xs.toFinset`,
`f OPT + f ∅ + f xs.toFinset ≤ 3 • f (doubleGreedyDet f xs)`. -/
theorem add_add_le_three_nsmul_doubleGreedyDet {α β : Type*} [DecidableEq α]
    [AddCommGroup β] [LinearOrder β] [IsOrderedAddMonoid β]
    {f : Finset α → β} (hf : IsSubmodular f) (xs : List α)
    {OPT : Finset α} (hOPT : OPT ⊆ xs.toFinset) :
    f OPT + f ∅ + f xs.toFinset ≤ 3 • f (doubleGreedyDet f xs) := by
  rw [doubleGreedyDet_eq_raw]
  have hopt : (OPT ∪ ∅) ∩ xs.toFinset = OPT := by
    rw [Finset.union_empty, Finset.inter_eq_left.mpr hOPT]
  simpa only [hopt] using doubleGreedyDetRaw_potential hf OPT ∅ xs.toFinset xs.eraseDups
    (Finset.empty_subset _) (by simp [List.toFinset_eraseDups]) (List.nodup_eraseDups xs)

/-- **Deterministic Double Greedy `1/3`-Approximation**
([BuchbinderFeldmanNaorSchwartz2015], Theorem 1.1, p. 1385; §2, Algorithm 1, pp. 1387–1388):
for any submodular `f` with `0 ≤ f ∅` and `0 ≤ f xs.toFinset` (weaker than global nonnegativity,
and no monotonicity assumed) and any `OPT ⊆ xs.toFinset`,
`f OPT ≤ 3 • f (doubleGreedyDet f xs)`. The `O(n)` value-oracle query complexity is proved
separately in `Cslib.Query.countQueries_doubleGreedyDetQuery_eq` (no Word-RAM/TM bound is claimed
for non-oracle operations). -/
theorem le_three_nsmul_doubleGreedyDet {α β : Type*} [DecidableEq α]
    [AddCommGroup β] [LinearOrder β] [IsOrderedAddMonoid β]
    {f : Finset α → β} (hf : IsSubmodular f)
    {xs : List α} (hf0 : 0 ≤ f ∅) (hfU : 0 ≤ f xs.toFinset)
    {OPT : Finset α} (hOPT : OPT ⊆ xs.toFinset) :
    f OPT ≤ 3 • f (doubleGreedyDet f xs) := by
  have h := add_add_le_three_nsmul_doubleGreedyDet hf xs hOPT
  have h1 : f OPT ≤ f OPT + (f ∅ + f xs.toFinset) := le_add_of_nonneg_right (add_nonneg hf0 hfU)
  exact h1.trans (by simpa only [add_assoc] using h)

/-- Ordered-field `1/3`-approximation form of [BuchbinderFeldmanNaorSchwartz2015], Theorem 1.1
(pp. 1385, 1387–1388): `f OPT / 3 ≤ f (doubleGreedyDet f xs)`. -/
theorem div_three_le_doubleGreedyDet {α β : Type*} [DecidableEq α]
    [Field β] [LinearOrder β] [IsStrictOrderedRing β]
    {f : Finset α → β} (hf : IsSubmodular f)
    {xs : List α} (hf0 : 0 ≤ f ∅) (hfU : 0 ≤ f xs.toFinset)
    {OPT : Finset α} (hOPT : OPT ⊆ xs.toFinset) :
    f OPT / 3 ≤ f (doubleGreedyDet f xs) := by
  have h := le_three_nsmul_doubleGreedyDet hf hf0 hfU hOPT
  rw [nsmul_eq_mul, Nat.cast_ofNat] at h
  rw [div_le_iff₀ (by positivity)]
  linarith

end DetAnalysis

end Deterministic

/-! ## Randomized Double Greedy (`1/2`-approximation in expectation) -/

section Randomized

/-- Branch probability `a' / (a' + b')` (`1` when `a' + b' = 0`, matching footnote `*` of
Algorithm 2 in [BuchbinderFeldmanNaorSchwartz2015], p. 1390) where `a' = max a 0`, `b' = max b 0`.
-/
private noncomputable def doubleGreedyProb (a b : ℝ) : unitInterval :=
  let a' := max a 0
  let b' := max b 0
  if a' + b' = 0 then 1
  else
    ⟨a' / (a' + b'),
      div_nonneg (le_max_right a 0) (add_nonneg (le_max_right a 0) (le_max_right b 0)),
      div_le_one_of_le₀ (le_add_of_nonneg_right (le_max_right b 0))
        (add_nonneg (le_max_right a 0) (le_max_right b 0))⟩

private theorem doubleGreedyProb_one_step {a b : ℝ} (hab : 0 ≤ a + b) :
    let p : ℝ := doubleGreedyProb a b
    2 * (1 - p) * a ≤ p * a + (1 - p) * b ∧ 2 * p * b ≤ p * a + (1 - p) * b := by
  dsimp only [doubleGreedyProb]
  set a' := max a 0
  set b' := max b 0
  have ha' : 0 ≤ a' := le_max_right a 0
  have hb' : 0 ≤ b' := le_max_right b 0
  split_ifs with h0
  · have ha_le : a ≤ 0 := (show a' = 0 by linarith) ▸ le_max_left a 0
    have hb_le : b ≤ 0 := (show b' = 0 by linarith) ▸ le_max_left b 0
    simp only [Set.Icc.coe_one, sub_self, mul_zero, zero_mul, one_mul, add_zero]
    exact ⟨by linarith, by linarith⟩
  · have hpos : 0 < a' + b' := lt_of_le_of_ne (add_nonneg ha' hb') (Ne.symm h0)
    have h1sub : 1 - a' / (a' + b') = b' / (a' + b') := by field_simp [hpos.ne']; ring
    change 2 * (1 - a' / (a' + b')) * a ≤ a' / (a' + b') * a + (1 - a' / (a' + b')) * b ∧
      2 * (a' / (a' + b')) * b ≤ a' / (a' + b') * a + (1 - a' / (a' + b')) * b
    rw [h1sub]
    have hnum : 2 * b' * a ≤ a' * a + b' * b ∧ 2 * a' * b ≤ a' * a + b' * b := by
      rcases le_total a 0 with ha | ha <;> rcases le_total b 0 with hb | hb
      · simp only [a', b', max_eq_right ha, max_eq_right hb]; constructor <;> nlinarith
      · simp only [a', b', max_eq_right ha, max_eq_left hb]; constructor <;> nlinarith
      · simp only [a', b', max_eq_left ha, max_eq_right hb]; constructor <;> nlinarith
      · simp only [a', b', max_eq_left ha, max_eq_left hb]
        exact ⟨by nlinarith [sq_nonneg (a - b)], by nlinarith [sq_nonneg (a - b)]⟩
    constructor
    · calc
        2 * (b' / (a' + b')) * a = (2 * b' * a) / (a' + b') := by ring
        _ ≤ (a' * a + b' * b) / (a' + b') := div_le_div_of_nonneg_right hnum.1 hpos.le
        _ = a' / (a' + b') * a + b' / (a' + b') * b := by ring
    · calc
        2 * (a' / (a' + b')) * b = (2 * a' * b) / (a' + b') := by ring
        _ ≤ (a' * a + b' * b) / (a' + b') := div_le_div_of_nonneg_right hnum.2 hpos.le
        _ = a' / (a' + b') * a + b' / (a' + b') * b := by ring

/-- Monadic cached loop of randomized Double Greedy, parameterized by a value-oracle callback
`evalSet` and a biased coin-flip callback `flip`. -/
private noncomputable def doubleGreedyRandLoopM {α : Type} {m : Type → Type*} [Monad m]
    [DecidableEq α] (evalSet : Finset α → m ℝ) (flip : unitInterval → m Bool)
    (X Y : Finset α) (valX valY : ℝ) : List α → m (Finset α)
  | [] => return X
  | [e] => do
    let b ← flip (doubleGreedyProb (valY - valX) (valX - valY))
    return if b then insert e X else X
  | e :: e' :: es => do
    let vX' ← evalSet (insert e X)
    let vY' ← evalSet (Y.erase e)
    let b ← flip (doubleGreedyProb (vX' - valX) (vY' - valY))
    if b then
      doubleGreedyRandLoopM evalSet flip (insert e X) Y vX' valY (e' :: es)
    else
      doubleGreedyRandLoopM evalSet flip X (Y.erase e) valX vY' (e' :: es)

/-- Monadic randomized Double Greedy algorithm with value-oracle callback `evalSet` and coin-flip
callback `flip`. -/
noncomputable def doubleGreedyRandM {α : Type} {m : Type → Type*} [Monad m]
    [DecidableEq α] (evalSet : Finset α → m ℝ) (flip : unitInterval → m Bool)
    (xs : List α) : m (Finset α) :=
  match xs.eraseDups with
  | [] => return ∅
  | e :: es => do
    let U := (e :: es).toFinset
    let vX ← evalSet ∅
    let vY ← evalSet U
    doubleGreedyRandLoopM evalSet flip ∅ U vX vY (e :: es)

/-- Randomized Double Greedy algorithm ([BuchbinderFeldmanNaorSchwartz2015]) as a `PMF (Finset α)`
distribution over subsets of `xs.toFinset`. -/
@[expose] noncomputable def doubleGreedyRand {α : Type} [DecidableEq α]
    (f : Finset α → ℝ) (xs : List α) : PMF (Finset α) :=
  doubleGreedyRandM (fun S => PMF.pure (f S)) coin xs

@[simp] theorem doubleGreedyRand_nil {α : Type} [DecidableEq α] (f : Finset α → ℝ) :
    doubleGreedyRand f [] = PMF.pure ∅ := by
  unfold doubleGreedyRand doubleGreedyRandM
  rfl

private theorem map_doubleGreedyRandLoopM {α : Type} {m n : Type → Type*} [Monad m] [Monad n]
    [DecidableEq α] {φ : {γ : Type} → m γ → n γ} (hφ : IsMonadHom m n φ)
    (evalSet : Finset α → m ℝ) (flip : unitInterval → m Bool)
    (X Y : Finset α) (valX valY : ℝ) (es : List α) :
    φ (doubleGreedyRandLoopM evalSet flip X Y valX valY es) =
      doubleGreedyRandLoopM (fun T => φ (evalSet T)) (fun p => φ (flip p)) X Y valX valY es := by
  match es with
  | [] => exact hφ.map_pure _
  | [e] =>
    simp only [doubleGreedyRandLoopM, hφ.map_bind]
    congr 1 with b : 1
    exact hφ.map_pure _
  | e :: e' :: es =>
    simp only [doubleGreedyRandLoopM, hφ.map_bind]
    congr 1 with vX' : 1
    congr 1 with vY' : 1
    congr 1 with b : 1
    split_ifs <;> exact map_doubleGreedyRandLoopM hφ evalSet flip _ _ _ _ (e' :: es)

@[grind .]
theorem _root_.Cslib.IsMonadHom.map_doubleGreedyRandM {α : Type} {m n : Type → Type*}
    [Monad m] [Monad n] [DecidableEq α] {φ : {γ : Type} → m γ → n γ} (hφ : IsMonadHom m n φ)
    (evalSet : Finset α → m ℝ) (flip : unitInterval → m Bool) (xs : List α) :
    φ (doubleGreedyRandM evalSet flip xs) =
      doubleGreedyRandM (fun T => φ (evalSet T)) (fun p => φ (flip p)) xs := by
  unfold doubleGreedyRandM
  cases xs.eraseDups with
  | nil => exact hφ.map_pure _
  | cons e es =>
    simp only [hφ.map_bind]
    congr 1 with vX : 1
    congr 1 with vY : 1
    exact map_doubleGreedyRandLoopM hφ evalSet flip _ _ _ _ (e :: es)

/-! ### Uncached `PMF` specification, support finiteness, and `1/2` approximation -/

private noncomputable def doubleGreedyRandRaw {α : Type*} [DecidableEq α]
    (f : Finset α → ℝ) : Finset α → Finset α → List α → PMF (Finset α)
  | X, _, [] => PMF.pure X
  | X, Y, e :: es =>
    let a := f (insert e X) - f X
    let b := f (Y.erase e) - f Y
    (coin (doubleGreedyProb a b)).bind fun take =>
      if take then
        doubleGreedyRandRaw f (insert e X) Y es
      else
        doubleGreedyRandRaw f X (Y.erase e) es

private theorem doubleGreedyRandLoopM_eq_raw {α : Type} [DecidableEq α]
    (f : Finset α → ℝ) (X Y : Finset α) (es : List α)
    (hXY : X ⊆ Y) (hdiff : Y \ X = es.toFinset) (hnodup : es.Nodup) :
    doubleGreedyRandLoopM (fun S => PMF.pure (f S)) coin X Y (f X) (f Y) es =
      doubleGreedyRandRaw f X Y es := by
  match es with
  | [] => rfl
  | [e] =>
    have hsing : Y \ X = {e} := by simpa using hdiff
    obtain ⟨hins, her⟩ := insert_and_erase_of_sdiff_singleton hXY hsing
    simp only [doubleGreedyRandLoopM, doubleGreedyRandRaw, hins, her,
      Cslib.Probability.PMF.monad_bind_eq_bind, Cslib.Probability.PMF.monad_pure_eq_pure]
    congr 1
    funext b
    cases b <;> rfl
  | e :: e' :: rest =>
    have hnodup' : (e' :: rest).Nodup := (List.nodup_cons.mp hnodup).2
    obtain ⟨hXY1, hdiff1⟩ := sdiff_insert_eq_of_cons hXY hdiff hnodup
    obtain ⟨hXY2, hdiff2⟩ := sdiff_erase_eq_of_cons hXY hdiff hnodup
    rw [doubleGreedyRandLoopM, doubleGreedyRandRaw]
    simp only [Cslib.Probability.PMF.monad_bind_eq_bind, PMF.pure_bind]
    congr 1
    funext b
    cases b
    · exact doubleGreedyRandLoopM_eq_raw f X (Y.erase e) (e' :: rest) hXY2 hdiff2 hnodup'
    · exact doubleGreedyRandLoopM_eq_raw f (insert e X) Y (e' :: rest) hXY1 hdiff1 hnodup'

private theorem doubleGreedyRand_eq_raw {α : Type} [DecidableEq α]
    (f : Finset α → ℝ) (xs : List α) :
    doubleGreedyRand f xs = doubleGreedyRandRaw f ∅ xs.toFinset xs.eraseDups := by
  unfold doubleGreedyRand doubleGreedyRandM
  cases h : xs.eraseDups with
  | nil => rfl
  | cons e es =>
    have hU : (e :: es).toFinset = xs.toFinset := by
      rw [← h, List.toFinset_eraseDups]
    have hnodup : (e :: es).Nodup := h ▸ List.nodup_eraseDups xs
    dsimp only
    simp only [Cslib.Probability.PMF.monad_bind_eq_bind, PMF.pure_bind, hU]
    exact doubleGreedyRandLoopM_eq_raw f ∅ xs.toFinset (e :: es) (Finset.empty_subset _)
      (by simp [hU]) hnodup

private theorem doubleGreedyRandRaw_support_subset {α : Type*} [DecidableEq α]
    (f : Finset α → ℝ) (X Y : Finset α) (es : List α)
    (hXY : X ⊆ Y) (hdiff : Y \ X = es.toFinset) (hnodup : es.Nodup) :
    ∀ S ∈ (doubleGreedyRandRaw f X Y es).support, S ⊆ Y := by
  induction es generalizing X Y with
  | nil =>
    intro S hS
    rw [doubleGreedyRandRaw, PMF.mem_support_pure_iff] at hS
    exact hS ▸ hXY
  | cons e es ih =>
    have hnodup' : es.Nodup := (List.nodup_cons.mp hnodup).2
    obtain ⟨hXY1, hdiff1⟩ := sdiff_insert_eq_of_cons hXY hdiff hnodup
    obtain ⟨hXY2, hdiff2⟩ := sdiff_erase_eq_of_cons hXY hdiff hnodup
    intro S hS
    rw [doubleGreedyRandRaw, PMF.mem_support_bind_iff] at hS
    obtain ⟨b, _, hSb⟩ := hS
    cases b
    · exact (ih X (Y.erase e) hXY2 hdiff2 hnodup' S hSb).trans (Finset.erase_subset e Y)
    · exact ih (insert e X) Y hXY1 hdiff1 hnodup' S hSb

/-- Every subset in the support of `doubleGreedyRand f xs` is a subset of `xs.toFinset`. -/
theorem doubleGreedyRand_support_subset {α : Type} [DecidableEq α]
    (f : Finset α → ℝ) (xs : List α) {S : Finset α}
    (hS : S ∈ (doubleGreedyRand f xs).support) :
    S ⊆ xs.toFinset := by
  rw [doubleGreedyRand_eq_raw] at hS
  exact doubleGreedyRandRaw_support_subset f ∅ xs.toFinset xs.eraseDups (Finset.empty_subset _)
    (by simp [List.toFinset_eraseDups]) (List.nodup_eraseDups xs) S hS

private theorem doubleGreedyRandRaw_support_finite {α : Type*} [DecidableEq α]
    (f : Finset α → ℝ) (X Y : Finset α) (es : List α)
    (hXY : X ⊆ Y) (hdiff : Y \ X = es.toFinset) (hnodup : es.Nodup) :
    (doubleGreedyRandRaw f X Y es).support.Finite :=
  (Y.powerset.finite_toSet).subset fun S hS =>
    Finset.mem_powerset.mpr (doubleGreedyRandRaw_support_subset f X Y es hXY hdiff hnodup S hS)

private theorem tsum_coin_bind_toReal_mul {γ : Type*} (p : unitInterval) {μ₁ μ₂ : PMF γ}
    (h₁ : μ₁.support.Finite) (h₂ : μ₂.support.Finite) (g : γ → ℝ) :
    ∑' x, (((coin p).bind fun b => if b then μ₁ else μ₂) x).toReal * g x =
      (p : ℝ) * (∑' x, (μ₁ x).toReal * g x) +
        (1 - (p : ℝ)) * (∑' x, (μ₂ x).toReal * g x) := by
  classical
  let s : Finset γ := h₁.toFinset ∪ h₂.toFinset
  have h1_zero : ∀ x ∉ s, μ₁ x = 0 := fun x hx =>
    (μ₁.apply_eq_zero_iff x).mpr fun hm => hx (Finset.mem_union_left _ (h₁.mem_toFinset.mpr hm))
  have h2_zero : ∀ x ∉ s, μ₂ x = 0 := fun x hx =>
    (μ₂.apply_eq_zero_iff x).mpr fun hm => hx (Finset.mem_union_right _ (h₂.mem_toFinset.mpr hm))
  have hpt : ∀ x, (((coin p).bind fun b => if b then μ₁ else μ₂) x).toReal =
      (p : ℝ) * (μ₁ x).toReal + (1 - (p : ℝ)) * (μ₂ x).toReal := fun x => by
    rw [Cslib.Probability.PMF.bind_apply_toReal, Fintype.sum_bool]
    simp only [↓reduceIte, Bool.false_eq_true, coin_apply_toReal]
  rw [tsum_eq_sum (s := s) fun x hx => by rw [hpt]; simp [h1_zero x hx, h2_zero x hx],
    tsum_eq_sum (s := s) fun x hx => by simp [h1_zero x hx],
    tsum_eq_sum (s := s) fun x hx => by simp [h2_zero x hx]]
  simp only [hpt, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]

private theorem doubleGreedyRandRaw_potential {α : Type*} [DecidableEq α]
    {f : Finset α → ℝ} (hf : IsSubmodular f) (OPT : Finset α)
    (X Y : Finset α) (es : List α)
    (hXY : X ⊆ Y) (hdiff : Y \ X = es.toFinset) (hnodup : es.Nodup) :
    2 * f ((OPT ∪ X) ∩ Y) + f X + f Y ≤
      4 * ∑' S, (doubleGreedyRandRaw f X Y es S).toReal * f S := by
  induction es generalizing X Y with
  | nil =>
    have hYX : Y = X := Finset.Subset.antisymm
      (Finset.sdiff_eq_empty_iff_subset.mp (by simpa using hdiff)) hXY
    have hopt : (OPT ∪ X) ∩ X = X := Finset.inter_eq_right.mpr Finset.subset_union_right
    rw [hYX, hopt, doubleGreedyRandRaw, Cslib.Probability.PMF.tsum_pure_toReal_mul]
    linarith
  | cons e es ih =>
    have hnodup' : es.Nodup := (List.nodup_cons.mp hnodup).2
    obtain ⟨heX, heY⟩ := mem_of_sdiff_eq_cons hdiff
    obtain ⟨hXY1, hdiff1⟩ := sdiff_insert_eq_of_cons hXY hdiff hnodup
    obtain ⟨hXY2, hdiff2⟩ := sdiff_erase_eq_of_cons hXY hdiff hnodup
    have hab := add_gains_nonneg hf hXY heX heY
    set a := f (insert e X) - f X
    set b := f (Y.erase e) - f Y
    set pI : unitInterval := doubleGreedyProb a b
    set p : ℝ := (pI : ℝ)
    have hp0 : 0 ≤ p := pI.property.1
    have hp1 : 0 ≤ 1 - p := sub_nonneg.mpr pI.property.2
    have hfin1 := doubleGreedyRandRaw_support_finite f (insert e X) Y es hXY1 hdiff1 hnodup'
    have hfin2 := doubleGreedyRandRaw_support_finite f X (Y.erase e) es hXY2 hdiff2 hnodup'
    have hexp : ∑' S, (doubleGreedyRandRaw f X Y (e :: es) S).toReal * f S =
        p * (∑' S, (doubleGreedyRandRaw f (insert e X) Y es S).toReal * f S) +
          (1 - p) * (∑' S, (doubleGreedyRandRaw f X (Y.erase e) es S).toReal * f S) := by
      simpa only [doubleGreedyRandRaw, pI, p, a, b] using
        tsum_coin_bind_toReal_mul pI hfin1 hfin2 f
    rw [hexp]
    have hcomb := add_le_add
      (mul_le_mul_of_nonneg_left (ih (insert e X) Y hXY1 hdiff1 hnodup') hp0)
      (mul_le_mul_of_nonneg_left (ih X (Y.erase e) hXY2 hdiff2 hnodup') hp1)
    have hstep : 2 * (p * (f ((OPT ∪ X) ∩ Y) - f ((OPT ∪ insert e X) ∩ Y)) +
        (1 - p) * (f ((OPT ∪ X) ∩ Y) - f ((OPT ∪ X) ∩ Y.erase e))) ≤
        p * a + (1 - p) * b := by
      by_cases heOPT : e ∈ OPT
      · rw [opt_step_insert heY]
        simp only [heOPT, ↓reduceIte, sub_self, mul_zero, zero_add]
        have hdrop := sub_opt_erase_le_a hf hXY heX heY heOPT
        have h1 : 2 * ((1 - p) * (f ((OPT ∪ X) ∩ Y) - f ((OPT ∪ X) ∩ Y.erase e))) ≤
            2 * (1 - p) * a := by
          have := mul_le_mul_of_nonneg_left hdrop (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hp1)
          linarith
        exact h1.trans (doubleGreedyProb_one_step hab).1
      · rw [opt_step_erase heX]
        simp only [heOPT, ↓reduceIte, sub_self, mul_zero, add_zero]
        have hdrop := sub_opt_insert_le_b hf heX heY heOPT
        have h1 : 2 * (p * (f ((OPT ∪ X) ∩ Y) - f ((OPT ∪ insert e X) ∩ Y))) ≤
            2 * p * b := by
          have := mul_le_mul_of_nonneg_left hdrop (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hp0)
          linarith
        exact h1.trans (doubleGreedyProb_one_step hab).2
    have hX : f (insert e X) = f X + a := by dsimp only [a]; ring
    have hY : f (Y.erase e) = f Y + b := by dsimp only [b]; ring
    rw [hX, hY] at hcomb
    linarith

/-- **Randomized Double Greedy Exact Potential Bound**
([BuchbinderFeldmanNaorSchwartz2015], §3, Proof of Theorem 1.2 via Lemma 3.1, p. 1390):
for any submodular `f : Finset α → ℝ` (not necessarily monotone or nonnegative) and any
`OPT ⊆ xs.toFinset`,
`2 * f OPT + f ∅ + f xs.toFinset ≤ 4 * E[f (doubleGreedyRand f xs)]`. -/
theorem two_mul_add_add_le_four_mul_expected_doubleGreedyRand {α : Type} [DecidableEq α]
    {f : Finset α → ℝ} (hf : IsSubmodular f) (xs : List α)
    {OPT : Finset α} (hOPT : OPT ⊆ xs.toFinset) :
    2 * f OPT + f ∅ + f xs.toFinset ≤
      4 * ∑' S, (doubleGreedyRand f xs S).toReal * f S := by
  rw [doubleGreedyRand_eq_raw]
  have hopt : (OPT ∪ ∅) ∩ xs.toFinset = OPT := by
    rw [Finset.union_empty, Finset.inter_eq_left.mpr hOPT]
  simpa only [hopt] using doubleGreedyRandRaw_potential hf OPT ∅ xs.toFinset xs.eraseDups
    (Finset.empty_subset _) (by simp [List.toFinset_eraseDups]) (List.nodup_eraseDups xs)

/-- **Randomized Double Greedy `1/2`-Approximation in Expectation**
([BuchbinderFeldmanNaorSchwartz2015], Theorem 1.2, p. 1385; §3, Algorithm 2 and Lemma 3.1,
pp. 1389–1392): for any submodular `f : Finset α → ℝ` with `0 ≤ f ∅` and `0 ≤ f xs.toFinset`
(weaker than global nonnegativity, and no monotonicity assumed) and any `OPT ⊆ xs.toFinset`,
`f OPT / 2 ≤ ∑' S, (doubleGreedyRand f xs S).toReal * f S`. Randomness is exact real-valued
`Cslib.Probability.PMF.coin` over `PMF (Finset α)`; the `O(n)` per-sample-path value-oracle query
count is proved separately in `Cslib.Query.countInl_doubleGreedyRandQuery_eq` (no Word-RAM/TM
bound is claimed for non-oracle operations). -/
theorem div_two_le_expected_doubleGreedyRand {α : Type} [DecidableEq α]
    {f : Finset α → ℝ} (hf : IsSubmodular f)
    {xs : List α} (hf0 : 0 ≤ f ∅) (hfU : 0 ≤ f xs.toFinset)
    {OPT : Finset α} (hOPT : OPT ⊆ xs.toFinset) :
    f OPT / 2 ≤ ∑' S, (doubleGreedyRand f xs S).toReal * f S := by
  linarith [two_mul_add_add_le_four_mul_expected_doubleGreedyRand hf xs hOPT]

end Randomized

/-! ## Tightness (`1/3` deterministic) and non-monotone separation (`1/2` randomized) -/

section Tightness

/-- Directed edge weights on `Fin 3` parameterized by `k : ℕ`: `0 → 1` and `1 → 0` have weight `k`,
and `1 → 2` has weight `2k - 1` (all other edges have weight `0`). -/
private def doubleGreedyTightWeight (k : ℕ) (u v : Fin 3) : ℤ :=
  match u.val, v.val with
  | 0, 1 => (k : ℤ)
  | 1, 0 => (k : ℤ)
  | 1, 2 => 2 * (k : ℤ) - 1
  | _, _ => 0

/-- Non-monotone directed-cut witness objective on `Fin 3` parameterized by `k : ℕ`
(edges `0 ↔ 1` of weight `k` and `1 → 2` of weight `2k - 1`). -/
private def doubleGreedyTightObjective (k : ℕ) : Finset (Fin 3) → ℤ :=
  cutWeight (doubleGreedyTightWeight k)

private theorem doubleGreedyTightWeight_nonneg {k : ℕ} (hk : 1 ≤ k) (u v : Fin 3) :
    0 ≤ doubleGreedyTightWeight k u v := by
  fin_cases u <;> fin_cases v <;> simp [doubleGreedyTightWeight]
  omega

private theorem isSubmodular_doubleGreedyTightObjective {k : ℕ} (hk : 1 ≤ k) :
    IsSubmodular (doubleGreedyTightObjective k) :=
  cutWeight_union_add_cutWeight_inter_le_of_nonneg _ (doubleGreedyTightWeight_nonneg hk)

private theorem doubleGreedyTightObjective_nonneg {k : ℕ} (hk : 1 ≤ k) (S : Finset (Fin 3)) :
    0 ≤ doubleGreedyTightObjective k S := by
  unfold doubleGreedyTightObjective cutWeight
  exact Finset.sum_nonneg fun u _ =>
    Finset.sum_nonneg fun v _ => doubleGreedyTightWeight_nonneg hk u v

private theorem doubleGreedyTightObjective_eval (k : ℕ) :
    doubleGreedyTightObjective k ∅ = 0 ∧
    doubleGreedyTightObjective k {0} = (k : ℤ) ∧
    doubleGreedyTightObjective k {1} = 3 * (k : ℤ) - 1 ∧
    doubleGreedyTightObjective k {2} = 0 ∧
    doubleGreedyTightObjective k {0, 1} = 2 * (k : ℤ) - 1 ∧
    doubleGreedyTightObjective k {0, 2} = (k : ℤ) ∧
    doubleGreedyTightObjective k {1, 2} = (k : ℤ) ∧
    doubleGreedyTightObjective k {0, 1, 2} = 0 := by
  have hc0 : (Finset.univ : Finset (Fin 3)) \ {0} = {1, 2} := by decide
  have hc1 : (Finset.univ : Finset (Fin 3)) \ {1} = {0, 2} := by decide
  have hc2 : (Finset.univ : Finset (Fin 3)) \ {2} = {0, 1} := by decide
  have hc01 : (Finset.univ : Finset (Fin 3)) \ {0, 1} = {2} := by decide
  have hc02 : (Finset.univ : Finset (Fin 3)) \ {0, 2} = {1} := by decide
  have hc12 : (Finset.univ : Finset (Fin 3)) \ {1, 2} = {0} := by decide
  have hc012 : (Finset.univ : Finset (Fin 3)) \ {0, 1, 2} = ∅ := by decide
  unfold doubleGreedyTightObjective cutWeight
  refine ⟨by simp, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hc0]; simp [doubleGreedyTightWeight]
  · rw [hc1]; simp [doubleGreedyTightWeight]; ring
  · rw [hc2]; simp [doubleGreedyTightWeight]
  · rw [hc01]; simp [doubleGreedyTightWeight]
  · rw [hc02]; simp [doubleGreedyTightWeight]
  · rw [hc12]; simp [doubleGreedyTightWeight]
  · rw [hc012]; simp

/-- For every `k ≥ 1`, `doubleGreedyTightObjective k` is not monotone (`f {1} = 3k - 1 > 0 = f U`).
-/
private theorem not_monotone_doubleGreedyTightObjective {k : ℕ} (hk : 1 ≤ k) :
    ¬ Monotone (doubleGreedyTightObjective k) := by
  intro hm
  obtain ⟨_, _, h_1, _, _, _, _, h012⟩ := doubleGreedyTightObjective_eval k
  have hle := hm (by decide : ({1} : Finset (Fin 3)) ⊆ {0, 1, 2})
  omega

/-- On `[0, 1, 2]`, deterministic Double Greedy selects `{0, 2}` of value `k`, while `{1}` has
value `3k - 1`. -/
private theorem doubleGreedyDet_doubleGreedyTightObjective (k : ℕ) :
    doubleGreedyDet (doubleGreedyTightObjective k) [0, 1, 2] = {0, 2} := by
  obtain ⟨h0, h_0, _, _, h_01, h_02, h_12, h012⟩ := doubleGreedyTightObjective_eval k
  have hU : ([0, 1, 2] : List (Fin 3)).toFinset = {0, 1, 2} := by decide
  have hnodup : ([0, 1, 2] : List (Fin 3)).eraseDups = [0, 1, 2] := by decide
  have hins0 : insert (0 : Fin 3) (∅ : Finset (Fin 3)) = {0} := by decide
  have her0 : ({0, 1, 2} : Finset (Fin 3)).erase 0 = {1, 2} := by decide
  have hins1 : insert (1 : Fin 3) ({0} : Finset (Fin 3)) = {0, 1} := by decide
  have her1 : ({0, 1, 2} : Finset (Fin 3)).erase 1 = {0, 2} := by decide
  unfold doubleGreedyDet
  rw [hnodup]
  dsimp only
  rw [hU, h0, h012]
  simp only [doubleGreedyDetLoop, hins0, her0, h_0, h_12, sub_zero, le_refl, ↓reduceIte,
    hins1, her1, h_01, h_02]
  have hnotle : ¬ ((k : ℤ) ≤ 2 * (k : ℤ) - 1 - (k : ℤ)) := by omega
  simp only [hnotle, ↓reduceIte]
  decide

/-- **Asymptotic `1/3` tightness of deterministic Double Greedy**
([BuchbinderFeldmanNaorSchwartz2015], §2.1, Theorem 2.3, pp. 1388–1389): for every `ε > 0`, there
exist a nonnegative submodular function `f : Finset (Fin 3) → ℝ` (realized here by a 3-vertex
weighted digraph rather than the 5-vertex digraph of Fig. 1, p. 1389) and `OPT ⊆ [0, 1, 2].toFinset`
with `0 < f OPT` and `f (doubleGreedyDet f [0, 1, 2]) < (1 / 3 + ε) * f OPT`. -/
theorem exists_tight_doubleGreedyDet {ε : ℝ} (hε : 0 < ε) :
    ∃ (f : Finset (Fin 3) → ℝ) (OPT : Finset (Fin 3)),
      IsSubmodular f ∧ (∀ S, 0 ≤ f S) ∧ OPT ⊆ ([0, 1, 2] : List (Fin 3)).toFinset ∧
      0 < f OPT ∧ f (doubleGreedyDet f [0, 1, 2]) < (1 / 3 + ε) * f OPT := by
  obtain ⟨k, hk_gt⟩ := exists_nat_gt (1 / (9 * ε) + 1 / 3)
  let m : ℕ := k + 1
  have hm1 : 1 ≤ m := Nat.succ_le_succ (Nat.zero_le k)
  let f : Finset (Fin 3) → ℝ := fun S => (doubleGreedyTightObjective m S : ℝ)
  have hf_sub : IsSubmodular f := fun A B => by
    dsimp only [f]
    exact_mod_cast isSubmodular_doubleGreedyTightObjective hm1 A B
  have hf_nn : ∀ S, 0 ≤ f S := fun S => by
    dsimp only [f]
    exact_mod_cast doubleGreedyTightObjective_nonneg hm1 S
  have hdet : doubleGreedyDet f [0, 1, 2] = {0, 2} := by
    rw [doubleGreedyDet_comp (Int.cast : ℤ → ℝ) (fun _ _ => by push_cast; rfl)
      (fun _ _ => Int.cast_le), doubleGreedyDet_doubleGreedyTightObjective m]
  obtain ⟨_, _, h_1, _, _, h_02, _, _⟩ := doubleGreedyTightObjective_eval m
  refine ⟨f, {1}, hf_sub, hf_nn, by decide, ?_, ?_⟩
  · simp only [f, h_1]
    push_cast
    have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
    linarith
  · rw [hdet]
    simp only [f, h_02, h_1]
    push_cast
    have hm_gt : 1 / (9 * ε) + 1 / 3 < (m : ℝ) :=
      lt_trans hk_gt (by exact_mod_cast Nat.lt_succ_self k)
    have hmul : (1 / (9 * ε) + 1 / 3) * (3 * ε) < (m : ℝ) * (3 * ε) :=
      mul_lt_mul_of_pos_right hm_gt (by positivity)
    have hsimp : (1 / (9 * ε) + 1 / 3) * (3 * ε) = 1 / 3 + ε := by field_simp; ring
    linarith

/-- **Concrete non-monotone separation witness (`doubleGreedyRand` beats `1/3` and
`doubleGreedyDet`)**: on a 3-vertex directed cut (`0 ↔ 1` of weight `2`, `1 → 2` of weight `3`),
`f` is submodular, nonnegative, and **not monotone**, with `f {1} = 5`, deterministic Double Greedy
outputting `{0, 2}` of value `2 < (1 / 2) * 5`, and randomized Double Greedy achieving exact
expected value `11 / 3`, strictly exceeding both `(1 / 2) * f {1}` and `f (doubleGreedyDet)`. -/
theorem exists_doubleGreedyRand_beats_det_and_third :
    ∃ (f : Finset (Fin 3) → ℝ) (OPT : Finset (Fin 3)),
      IsSubmodular f ∧ (∀ S, 0 ≤ f S) ∧ ¬ Monotone f ∧
      OPT ⊆ ([0, 1, 2] : List (Fin 3)).toFinset ∧
      f OPT = 5 ∧ f (doubleGreedyDet f [0, 1, 2]) = 2 ∧
      ∑' S, (doubleGreedyRand f [0, 1, 2] S).toReal * f S = 11 / 3 := by
  let f : Finset (Fin 3) → ℝ := fun S => (doubleGreedyTightObjective 2 S : ℝ)
  have hm1 : 1 ≤ (2 : ℕ) := by decide
  have hf_sub : IsSubmodular f := fun A B => by
    dsimp only [f]
    exact_mod_cast isSubmodular_doubleGreedyTightObjective hm1 A B
  have hf_nn : ∀ S, 0 ≤ f S := fun S => by
    dsimp only [f]
    exact_mod_cast doubleGreedyTightObjective_nonneg hm1 S
  obtain ⟨h0, h_0, h_1, h_2, h_01, h_02, h_12, h012⟩ := doubleGreedyTightObjective_eval 2
  have hf0 : f ∅ = 0 := by simp [f, h0]
  have hf_0 : f {0} = 2 := by simp [f, h_0]
  have hf_1 : f {1} = 5 := by norm_num [f, h_1]
  have hf_2 : f {2} = 0 := by simp [f, h_2]
  have hf_01 : f {0, 1} = 3 := by norm_num [f, h_01]
  have hf_02 : f {0, 2} = 2 := by simp [f, h_02]
  have hf_12 : f {1, 2} = 2 := by simp [f, h_12]
  have hf012 : f {0, 1, 2} = 0 := by simp [f, h012]
  have hnotmono : ¬ Monotone f := fun hm =>
    not_monotone_doubleGreedyTightObjective hm1 fun _ _ hAB => Int.cast_le.mp (hm hAB)
  have hdet : f (doubleGreedyDet f [0, 1, 2]) = 2 := by
    rw [doubleGreedyDet_comp (Int.cast : ℤ → ℝ) (fun _ _ => by push_cast; rfl)
      (fun _ _ => Int.cast_le), doubleGreedyDet_doubleGreedyTightObjective 2, hf_02]
  have hrand : ∑' S, (doubleGreedyRand f [0, 1, 2] S).toReal * f S = 11 / 3 := by
    have hU : ([0, 1, 2] : List (Fin 3)).toFinset = {0, 1, 2} := by decide
    have hnodup : ([0, 1, 2] : List (Fin 3)).eraseDups = [0, 1, 2] := by decide
    rw [doubleGreedyRand_eq_raw, hnodup, hU]
    have h0a : insert (0 : Fin 3) (∅ : Finset (Fin 3)) = {0} := by decide
    have h0b : ({0, 1, 2} : Finset (Fin 3)).erase 0 = {1, 2} := by decide
    have h1a : insert (1 : Fin 3) ({0} : Finset (Fin 3)) = {0, 1} := by decide
    have h1b : ({0, 1, 2} : Finset (Fin 3)).erase 1 = {0, 2} := by decide
    have h1c : insert (1 : Fin 3) (∅ : Finset (Fin 3)) = {1} := by decide
    have h1d : ({1, 2} : Finset (Fin 3)).erase 1 = {2} := by decide
    have h2a : insert (2 : Fin 3) ({0, 1} : Finset (Fin 3)) = {0, 1, 2} := by decide
    have h2b : ({0, 1, 2} : Finset (Fin 3)).erase 2 = {0, 1} := by decide
    have h2c : insert (2 : Fin 3) ({0} : Finset (Fin 3)) = {0, 2} := by decide
    have h2d : ({0, 2} : Finset (Fin 3)).erase 2 = {0} := by decide
    have h2e : insert (2 : Fin 3) ({1} : Finset (Fin 3)) = {1, 2} := by decide
    have h2f : ({1, 2} : Finset (Fin 3)).erase 2 = {1} := by decide
    have h2g : insert (2 : Fin 3) (∅ : Finset (Fin 3)) = {2} := by decide
    have h2h : ({2} : Finset (Fin 3)).erase 2 = ∅ := by decide
    simp only [doubleGreedyRandRaw]
    repeat rw [tsum_coin_bind_toReal_mul _ (Set.toFinite _) (Set.toFinite _)]
    simp only [Cslib.Probability.PMF.tsum_pure_toReal_mul, h0a, h0b, h1a, h1b, h1c, h1d,
      h2a, h2b, h2c, h2d, h2e, h2f, h2g, h2h, hf0, hf_0, hf_1, hf_2, hf_01, hf_02, hf_12, hf012,
      doubleGreedyProb]
    norm_num
  exact ⟨f, {1}, hf_sub, hf_nn, hnotmono, by decide, hf_1, hdet, hrand⟩

end Tightness

end Cslib.Algorithms.Lean.Submodular

/-! ## Value-oracle and coin-flip query complexity -/

namespace Cslib.Query

open Cslib.Algorithms.Lean.Submodular

/-- Query signature for a biased coin flip returning `Bool` for probability `p ∈ [0, 1]`. -/
inductive CoinQuery : Type → Type where
  | flip (p : unitInterval) : CoinQuery Bool

/-- Deterministic Double Greedy as a `FreeM (ValueQuery α β)` query program. -/
@[expose] def doubleGreedyDetQuery {α β : Type} [DecidableEq α] [Sub β] [LE β] [DecidableLE β]
    (xs : List α) : FreeM (ValueQuery α β) (Finset α) :=
  doubleGreedyDetM ValueQuery.ask xs

/-- Randomized Double Greedy as a `FreeM (SumQuery (ValueQuery α ℝ) CoinQuery)` query program
charging value-oracle queries (`.inl`) and biased coin flips (`.inr`) separately. -/
@[expose] noncomputable def doubleGreedyRandQuery {α : Type} [DecidableEq α]
    (xs : List α) : FreeM (SumQuery (ValueQuery α ℝ) CoinQuery) (Finset α) :=
  doubleGreedyRandM (fun S => SumQuery.liftInl (.value S)) (fun p => SumQuery.liftInr (.flip p)) xs

section DetQuery

variable {α β : Type} [DecidableEq α] [Sub β] [LE β] [DecidableLE β]

/-- Evaluating `doubleGreedyDetQuery` against any oracle agrees with `doubleGreedyDet`. -/
@[simp] theorem eval_doubleGreedyDetQuery
    (oracle : {ι : Type} → ValueQuery α β ι → ι) (xs : List α) :
    (doubleGreedyDetQuery xs).eval oracle =
      doubleGreedyDet (fun S => oracle (.value S)) xs :=
  Id.pure_injective <| by
    simp [doubleGreedyDetQuery,
      FreeM.isMonadHom_pure_eval oracle |>.map_doubleGreedyDetM _ xs]

private theorem countQueries_doubleGreedyDetLoopM
    (oracle : {ι : Type} → ValueQuery α β ι → ι)
    (X Y : Finset α) (valX valY : β) (es : List α) :
    (doubleGreedyDetLoopM ValueQuery.ask X Y valX valY es).countQueries oracle =
      2 * (es.length - 1) := by
  match es with
  | [] => simp [doubleGreedyDetLoopM]
  | [e] => simp [doubleGreedyDetLoopM]
  | e :: e' :: rest =>
    simp only [doubleGreedyDetLoopM, FreeM.countQueries_bind, ValueQuery.countQueries_ask]
    split_ifs <;>
    · rw [countQueries_doubleGreedyDetLoopM]
      simp only [List.length_cons]
      omega

/-- **Exact `2n` value-oracle query count** ([BuchbinderFeldmanNaorSchwartz2015], §1.1, p. 1386;
Algorithm 1, p. 1387): `doubleGreedyDetQuery xs` makes **exact** query count `2 * xs.toFinset.card`
against every oracle (no Word-RAM/TM bound is claimed for non-oracle operations). -/
theorem countQueries_doubleGreedyDetQuery_eq
    (oracle : {ι : Type} → ValueQuery α β ι → ι) (xs : List α) :
    (doubleGreedyDetQuery xs).countQueries oracle = 2 * xs.toFinset.card := by
  unfold doubleGreedyDetQuery doubleGreedyDetM
  rw [← List.length_eraseDups xs]
  cases xs.eraseDups with
  | nil => simp
  | cons e es =>
    simp only [FreeM.countQueries_bind, ValueQuery.countQueries_ask,
      countQueries_doubleGreedyDetLoopM, List.length_cons]
    omega

/-- Uniform `Cslib.Query.UpperBound`: `doubleGreedyDetQuery` uses at most `2 * n` value queries
on inputs of length at most `n`. -/
theorem doubleGreedyDetQuery_upperBound :
    UpperBound (fun xs : List α => doubleGreedyDetQuery (β := β) xs) List.length (2 * ·) :=
  UpperBound.of_pointwise (fun _ _ h => Nat.mul_le_mul_left 2 h) fun oracle xs => by
    rw [countQueries_doubleGreedyDetQuery_eq]
    exact Nat.mul_le_mul_left 2 (List.toFinset_card_le xs)

end DetQuery

section RandQuery

variable {α : Type} [DecidableEq α]

/-- Distributional interpreter of `SumQuery (ValueQuery α ℝ) CoinQuery` into `PMF`: answers
value queries deterministically with `f` and coin queries with `Cslib.Probability.PMF.coin`. -/
@[expose] noncomputable def doubleGreedyRandHandler (f : Finset α → ℝ) :
    {ι : Type} → SumQuery (ValueQuery α ℝ) CoinQuery ι → PMF ι
  | _, .inl (.value S) => PMF.pure (f S)
  | _, .inr (.flip p) => coin p

/-- Interpreting `doubleGreedyRandQuery xs` into `PMF` recovers `doubleGreedyRand f xs`. -/
theorem liftM_doubleGreedyRandQuery (f : Finset α → ℝ) (xs : List α) :
    (doubleGreedyRandQuery xs).liftM (doubleGreedyRandHandler f) = doubleGreedyRand f xs := by
  simpa [doubleGreedyRandQuery, doubleGreedyRand, doubleGreedyRandHandler] using
    (FreeM.isMonadHom_liftM (m := PMF) (doubleGreedyRandHandler f)).map_doubleGreedyRandM
      (fun S => SumQuery.liftInl (.value S)) (fun p => SumQuery.liftInr (.flip p)) xs

private theorem countInl_doubleGreedyRandLoopM
    (oracle : {ι : Type} → SumQuery (ValueQuery α ℝ) CoinQuery ι → ι)
    (X Y : Finset α) (valX valY : ℝ) (es : List α) :
    SumQuery.countInl oracle
      (doubleGreedyRandLoopM (fun S => SumQuery.liftInl (.value S))
        (fun p => SumQuery.liftInr (.flip p)) X Y valX valY es) =
      2 * (es.length - 1) := by
  match es with
  | [] => simp [doubleGreedyRandLoopM]
  | [e] => simp [doubleGreedyRandLoopM]
  | e :: e' :: rest =>
    simp only [doubleGreedyRandLoopM, SumQuery.countInl_bind, SumQuery.countInl_liftInl,
      SumQuery.countInl_liftInr]
    split_ifs <;>
    · rw [countInl_doubleGreedyRandLoopM]
      simp only [List.length_cons]
      omega

private theorem countInr_doubleGreedyRandLoopM
    (oracle : {ι : Type} → SumQuery (ValueQuery α ℝ) CoinQuery ι → ι)
    (X Y : Finset α) (valX valY : ℝ) (es : List α) :
    SumQuery.countInr oracle
      (doubleGreedyRandLoopM (fun S => SumQuery.liftInl (.value S))
        (fun p => SumQuery.liftInr (.flip p)) X Y valX valY es) =
      es.length := by
  match es with
  | [] => simp [doubleGreedyRandLoopM]
  | [e] => simp [doubleGreedyRandLoopM]
  | e :: e' :: rest =>
    simp only [doubleGreedyRandLoopM, SumQuery.countInr_bind, SumQuery.countInr_liftInl,
      SumQuery.countInr_liftInr]
    split_ifs <;>
    · rw [countInr_doubleGreedyRandLoopM]
      simp only [List.length_cons]
      omega

/-- **Exact `2n` per-sample-path value-oracle query count** ([BuchbinderFeldmanNaorSchwartz2015],
§1.1, p. 1386; Algorithm 2, p. 1390): along every sample path (for every value oracle and every
sequence of coin outcomes), `doubleGreedyRandQuery xs` makes **exact** value-query count
`2 * xs.toFinset.card` (no Word-RAM/TM bound is claimed for non-oracle operations). -/
theorem countInl_doubleGreedyRandQuery_eq
    (oracle : {ι : Type} → SumQuery (ValueQuery α ℝ) CoinQuery ι → ι) (xs : List α) :
    SumQuery.countInl oracle (doubleGreedyRandQuery xs) = 2 * xs.toFinset.card := by
  unfold doubleGreedyRandQuery doubleGreedyRandM
  rw [← List.length_eraseDups xs]
  cases xs.eraseDups with
  | nil => simp
  | cons e es =>
    simp only [SumQuery.countInl_bind, SumQuery.countInl_liftInl,
      countInl_doubleGreedyRandLoopM, List.length_cons]
    omega

/-- Along every sample path, `doubleGreedyRandQuery xs` performs **exact** coin-flip count
`xs.toFinset.card`. -/
theorem countInr_doubleGreedyRandQuery_eq
    (oracle : {ι : Type} → SumQuery (ValueQuery α ℝ) CoinQuery ι → ι) (xs : List α) :
    SumQuery.countInr oracle (doubleGreedyRandQuery xs) = xs.toFinset.card := by
  unfold doubleGreedyRandQuery doubleGreedyRandM
  rw [← List.length_eraseDups xs]
  cases xs.eraseDups with
  | nil => simp
  | cons e es =>
    simp only [SumQuery.countInr_bind, SumQuery.countInr_liftInl,
      countInr_doubleGreedyRandLoopM, List.length_cons]
    omega

end RandQuery

end Cslib.Query
