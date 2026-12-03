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

/-- Loop invariant shared by all Double Greedy passes: `X ⊆ Y`, `Y \ X = es.toFinset`, and
`es.Nodup`. -/
private structure LoopInv (X Y : Finset α) (es : List α) : Prop where
  sub : X ⊆ Y
  sdiff : Y \ X = es.toFinset
  nodup : es.Nodup

private theorem LoopInv.init (xs : List α) : LoopInv ∅ xs.toFinset xs.eraseDups :=
  ⟨Finset.empty_subset _, by simp [List.toFinset_eraseDups], List.nodup_eraseDups xs⟩

private theorem LoopInv.eq_of_nil {X Y : Finset α} (h : LoopInv X Y []) : Y = X :=
  Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp (by simpa using h.sdiff)) h.sub

private theorem LoopInv.mem_sdiff_cons {X Y : Finset α} {e : α} {es : List α}
    (h : LoopInv X Y (e :: es)) (x : α) : x ∈ Y ∧ x ∉ X ↔ x = e ∨ x ∈ es := by
  simpa only [Finset.mem_sdiff, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset] using
    Finset.ext_iff.mp h.sdiff x

private theorem LoopInv.mem_sdiff {X Y : Finset α} {e : α} {es : List α}
    (h : LoopInv X Y (e :: es)) : e ∉ X ∧ e ∈ Y :=
  let ⟨heY, heX⟩ := (h.mem_sdiff_cons e).mpr (Or.inl rfl); ⟨heX, heY⟩

private theorem LoopInv.insert_and_erase_singleton {X Y : Finset α} {e : α}
    (h : LoopInv X Y [e]) : insert e X = Y ∧ Y.erase e = X := by
  have hx := h.mem_sdiff_cons
  have hsub := h.sub
  constructor <;> (ext x; simp only [Finset.mem_insert, Finset.mem_erase, List.not_mem_nil,
    or_false] at hx ⊢; grind)

private theorem LoopInv.step_insert {X Y : Finset α} {e : α} {es : List α}
    (h : LoopInv X Y (e :: es)) : LoopInv (insert e X) Y es := by
  obtain ⟨he_es, hnodup'⟩ := List.nodup_cons.mp h.nodup
  have hx := h.mem_sdiff_cons
  refine ⟨Finset.insert_subset h.mem_sdiff.2 h.sub, ?_, hnodup'⟩
  ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, List.mem_toFinset, not_or]; grind

private theorem LoopInv.step_erase {X Y : Finset α} {e : α} {es : List α}
    (h : LoopInv X Y (e :: es)) : LoopInv X (Y.erase e) es := by
  obtain ⟨he_es, hnodup'⟩ := List.nodup_cons.mp h.nodup
  have hx := h.mem_sdiff_cons
  refine ⟨Finset.subset_erase.mpr ⟨h.sub, h.mem_sdiff.1⟩, ?_, hnodup'⟩
  ext x; simp only [Finset.mem_sdiff, Finset.mem_erase, List.mem_toFinset]; grind

private theorem opt_step_insert {OPT X Y : Finset α} {e : α} (heY : e ∈ Y) :
    (OPT ∪ insert e X) ∩ Y =
      if e ∈ OPT then (OPT ∪ X) ∩ Y else insert e ((OPT ∪ X) ∩ Y) := by
  split_ifs <;> (ext x; simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_insert]; grind)

private theorem opt_step_erase {OPT X Y : Finset α} {e : α} (heX : e ∉ X) :
    (OPT ∪ X) ∩ Y.erase e =
      if e ∈ OPT then ((OPT ∪ X) ∩ Y).erase e else (OPT ∪ X) ∩ Y := by
  split_ifs <;> (ext x; simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_erase]; grind)

variable {β : Type*} [AddCommGroup β] [LinearOrder β] [IsOrderedAddMonoid β]

/-- Submodularity implies `0 ≤ a + b` at every Double Greedy step, where
`a = f (insert e X) - f X` and `b = f (Y.erase e) - f Y`. -/
private theorem add_gains_nonneg {f : Finset α → β} (hf : IsSubmodular f)
    {X Y : Finset α} {e : α} (hXY : X ⊆ Y) (heX : e ∉ X) (heY : e ∈ Y) :
    0 ≤ (f (insert e X) - f X) + (f (Y.erase e) - f Y) := by
  have hmg := hf.marginalGain_le e (Finset.subset_erase.mpr ⟨hXY, heX⟩) (Finset.notMem_erase e Y)
  simp only [marginalGain, Finset.insert_erase heY] at hmg
  simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using sub_nonneg.mpr hmg

/-- When `e ∉ OPT`, adding `e` to `OPT_cur = (OPT ∪ X) ∩ Y` drops `f` by at most
`b = f (Y.erase e) - f Y`. -/
private theorem sub_opt_insert_le_b {f : Finset α → β} (hf : IsSubmodular f)
    {OPT X Y : Finset α} {e : α} (heX : e ∉ X) (heY : e ∈ Y) (heOPT : e ∉ OPT) :
    f ((OPT ∪ X) ∩ Y) - f ((OPT ∪ insert e X) ∩ Y) ≤ f (Y.erase e) - f Y := by
  rw [opt_step_insert heY]
  simp only [heOPT, ↓reduceIte]
  have hsub : (OPT ∪ X) ∩ Y ⊆ Y.erase e :=
    Finset.subset_erase.mpr ⟨Finset.inter_subset_right, by simp [heOPT, heX]⟩
  have hmg := hf.marginalGain_le e hsub (Finset.notMem_erase e Y)
  simp only [marginalGain, Finset.insert_erase heY] at hmg
  simpa only [neg_sub] using (le_neg.mpr (by rwa [neg_sub]) :
    f ((OPT ∪ X) ∩ Y) - f (insert e ((OPT ∪ X) ∩ Y)) ≤ -(f Y - f (Y.erase e)))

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
  simpa only [marginalGain, Finset.insert_erase hmem] using
    hf.marginalGain_le e hsub (Finset.notMem_erase e _)

end Invariants

/-! ## Generic cached monadic Double Greedy loop -/

section GenericLoop

/-- Monadic cached Double Greedy loop parameterized by value-oracle callback `evalSet` and
step-decision callback `choose a b`, issuing `2` oracle calls per non-final element and `0` on the
final element via `insert e X = Y`, `Y.erase e = X`. -/
private def doubleGreedyLoopM {α β : Type} {m : Type → Type*} [Monad m] [DecidableEq α] [Sub β]
    (evalSet : Finset α → m β) (choose : β → β → m Bool)
    (X Y : Finset α) (valX valY : β) : List α → m (Finset α)
  | [] => return X
  | [e] => do
    let take ← choose (valY - valX) (valX - valY)
    return if take then insert e X else X
  | e :: e' :: es => do
    let vX' ← evalSet (insert e X)
    let vY' ← evalSet (Y.erase e)
    let take ← choose (vX' - valX) (vY' - valY)
    if take then
      doubleGreedyLoopM evalSet choose (insert e X) Y vX' valY (e' :: es)
    else
      doubleGreedyLoopM evalSet choose X (Y.erase e) valX vY' (e' :: es)

/-- Generic cached monadic Double Greedy entry point on `xs.eraseDups`. -/
private def doubleGreedyRunM {α β : Type} {m : Type → Type*} [Monad m] [DecidableEq α] [Sub β]
    (evalSet : Finset α → m β) (choose : β → β → m Bool) (xs : List α) : m (Finset α) :=
  match xs.eraseDups with
  | [] => return ∅
  | e :: es => do
    let U := (e :: es).toFinset
    let vX ← evalSet ∅
    let vY ← evalSet U
    doubleGreedyLoopM evalSet choose ∅ U vX vY (e :: es)

/-- Uncached monadic Double Greedy loop used as the analysis specification. -/
private def doubleGreedyRawM {α β : Type} {m : Type → Type*} [Monad m] [DecidableEq α] [Sub β]
    (f : Finset α → β) (choose : β → β → m Bool) :
    Finset α → Finset α → List α → m (Finset α)
  | X, _, [] => return X
  | X, Y, e :: es => do
    let take ← choose (f (insert e X) - f X) (f (Y.erase e) - f Y)
    if take then
      doubleGreedyRawM f choose (insert e X) Y es
    else
      doubleGreedyRawM f choose X (Y.erase e) es

variable {α β : Type} [DecidableEq α] [Sub β] {m n : Type → Type*} [Monad m] [Monad n]

private theorem map_doubleGreedyLoopM {φ : {γ : Type} → m γ → n γ} (hφ : IsMonadHom m n φ)
    (evalSet : Finset α → m β) (choose : β → β → m Bool)
    (X Y : Finset α) (valX valY : β) (es : List α) :
    φ (doubleGreedyLoopM evalSet choose X Y valX valY es) =
      doubleGreedyLoopM (fun T => φ (evalSet T)) (fun a b => φ (choose a b)) X Y valX valY es := by
  match es with
  | [] => exact hφ.map_pure _
  | [e] =>
    simp only [doubleGreedyLoopM, hφ.map_bind]
    congr 1 with take : 1
    exact hφ.map_pure _
  | e :: e' :: es =>
    simp only [doubleGreedyLoopM, hφ.map_bind]
    congr 1 with vX' : 1
    congr 1 with vY' : 1
    congr 1 with take : 1
    split_ifs <;> exact map_doubleGreedyLoopM hφ evalSet choose _ _ _ _ (e' :: es)

private theorem map_doubleGreedyRunM {φ : {γ : Type} → m γ → n γ} (hφ : IsMonadHom m n φ)
    (evalSet : Finset α → m β) (choose : β → β → m Bool) (xs : List α) :
    φ (doubleGreedyRunM evalSet choose xs) =
      doubleGreedyRunM (fun T => φ (evalSet T)) (fun a b => φ (choose a b)) xs := by
  unfold doubleGreedyRunM
  cases xs.eraseDups with
  | nil => exact hφ.map_pure _
  | cons e es =>
    simp only [hφ.map_bind]
    congr 1 with vX : 1
    congr 1 with vY : 1
    exact map_doubleGreedyLoopM hφ evalSet choose _ _ _ _ (e :: es)

private theorem doubleGreedyLoopM_eq_raw [LawfulMonad m] (f : Finset α → β)
    (choose : β → β → m Bool) (X Y : Finset α) (es : List α) (h : LoopInv X Y es) :
    doubleGreedyLoopM (fun S => pure (f S)) choose X Y (f X) (f Y) es =
      doubleGreedyRawM f choose X Y es := by
  match es with
  | [] => rfl
  | [e] =>
    obtain ⟨hins, her⟩ := h.insert_and_erase_singleton
    simp only [doubleGreedyLoopM, doubleGreedyRawM, hins, her]
    congr 1; funext take; cases take <;> rfl
  | e :: e' :: rest =>
    simp only [doubleGreedyLoopM, doubleGreedyRawM, pure_bind]
    congr 1; funext take; cases take
    · exact doubleGreedyLoopM_eq_raw f choose X (Y.erase e) (e' :: rest) h.step_erase
    · exact doubleGreedyLoopM_eq_raw f choose (insert e X) Y (e' :: rest) h.step_insert

private theorem doubleGreedyRunM_eq_raw [LawfulMonad m] (f : Finset α → β)
    (choose : β → β → m Bool) (xs : List α) :
    doubleGreedyRunM (fun S => pure (f S)) choose xs =
      doubleGreedyRawM f choose ∅ xs.toFinset xs.eraseDups := by
  unfold doubleGreedyRunM
  cases h : xs.eraseDups with
  | nil => rfl
  | cons e es =>
    have hU : (e :: es).toFinset = xs.toFinset := by rw [← h, List.toFinset_eraseDups]
    simp only [pure_bind, hU]
    exact doubleGreedyLoopM_eq_raw f choose ∅ xs.toFinset (e :: es) (h ▸ LoopInv.init xs)

end GenericLoop

/-! ## Deterministic Double Greedy (`1/3`-approximation) -/

section Deterministic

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

/-- Pure deterministic Double Greedy algorithm ([BuchbinderFeldmanNaorSchwartz2015]) on ground
list `xs`. -/
def doubleGreedyDet {α β : Type*} [DecidableEq α] [Sub β] [LE β] [DecidableLE β]
    (f : Finset α → β) (xs : List α) : Finset α :=
  doubleGreedyDetRaw f ∅ xs.toFinset xs.eraseDups

@[simp] theorem doubleGreedyDet_nil {α β : Type*} [DecidableEq α] [Sub β] [LE β] [DecidableLE β]
    (f : Finset α → β) : doubleGreedyDet f [] = ∅ := by
  unfold doubleGreedyDet
  rfl

/-- Monadic deterministic Double Greedy algorithm with value-oracle callback `evalSet`. -/
def doubleGreedyDetM {α β : Type} {m : Type → Type*} [Monad m] [DecidableEq α]
    [Sub β] [LE β] [DecidableLE β]
    (evalSet : Finset α → m β) (xs : List α) : m (Finset α) :=
  doubleGreedyRunM evalSet (fun a b => return decide (b ≤ a)) xs

/-! ### Monad homomorphism and `pure`/`Id.run` bridges -/

section DetBridges

variable {α β : Type} [DecidableEq α] [Sub β] [LE β] [DecidableLE β]
  {m n : Type → Type*} [Monad m] [Monad n]

private theorem doubleGreedyRawM_det [LawfulMonad m] (f : Finset α → β)
    (X Y : Finset α) (es : List α) :
    doubleGreedyRawM f (fun a b => (pure (decide (b ≤ a)) : m Bool)) X Y es =
      pure (doubleGreedyDetRaw f X Y es) := by
  induction es generalizing X Y with
  | nil => rfl
  | cons e es ih =>
    simp only [doubleGreedyRawM, doubleGreedyDetRaw, pure_bind, decide_eq_true_eq]
    split_ifs <;> exact ih _ _

@[simp] theorem doubleGreedyDetM_pure [LawfulMonad m] (f : Finset α → β) (xs : List α) :
    doubleGreedyDetM (fun T => (pure (f T) : m β)) xs = pure (doubleGreedyDet f xs) := by
  rw [doubleGreedyDetM, doubleGreedyRunM_eq_raw, doubleGreedyRawM_det, doubleGreedyDet]

@[simp] theorem idRun_doubleGreedyDetM (evalSet : Finset α → Id β) (xs : List α) :
    Id.run (doubleGreedyDetM evalSet xs) =
      doubleGreedyDet (fun T => Id.run (evalSet T)) xs :=
  doubleGreedyDetM_pure (m := Id) (fun T => Id.run (evalSet T)) xs

@[grind .]
theorem _root_.Cslib.IsMonadHom.map_doubleGreedyDetM
    {φ : {γ : Type} → m γ → n γ} (hφ : IsMonadHom m n φ)
    (evalSet : Finset α → m β) (xs : List α) :
    φ (doubleGreedyDetM evalSet xs) =
      doubleGreedyDetM (fun T => φ (evalSet T)) xs := by
  simpa only [doubleGreedyDetM, hφ.map_pure] using
    map_doubleGreedyRunM hφ evalSet (fun a b => return decide (b ≤ a)) xs

end DetBridges

/-! ### Feasibility and `1/3` approximation -/

section DetAnalysis

private theorem doubleGreedyDetRaw_subset {α β : Type*} [DecidableEq α] [Sub β] [LE β]
    [DecidableLE β] (f : Finset α → β) (X Y : Finset α) (es : List α) (h : LoopInv X Y es) :
    doubleGreedyDetRaw f X Y es ⊆ Y := by
  induction es generalizing X Y with
  | nil => exact h.sub
  | cons e es ih =>
    simp only [doubleGreedyDetRaw]
    split_ifs
    · exact ih (insert e X) Y h.step_insert
    · exact (ih X (Y.erase e) h.step_erase).trans (Finset.erase_subset e Y)

/-- The output of `doubleGreedyDet` is a subset of the ground list `xs`. -/
theorem doubleGreedyDet_subset_toFinset {α β : Type*} [DecidableEq α] [Sub β] [LE β] [DecidableLE β]
    (f : Finset α → β) (xs : List α) :
    doubleGreedyDet f xs ⊆ xs.toFinset :=
  doubleGreedyDetRaw_subset f ∅ xs.toFinset xs.eraseDups (LoopInv.init xs)

private theorem nonneg_of_le_self_of_add_nonneg {β : Type*} [AddCommGroup β] [LinearOrder β]
    [IsOrderedAddMonoid β] {a b : β} (hab : 0 ≤ a + b) (hba : b ≤ a) : 0 ≤ a := by
  by_contra hlt
  push Not at hlt
  exact not_lt_of_ge hab ((add_le_add_right hba a).trans_lt (by simpa using add_lt_add hlt hlt))

private theorem doubleGreedyDetRaw_potential {α β : Type*} [DecidableEq α]
    [AddCommGroup β] [LinearOrder β] [IsOrderedAddMonoid β]
    {f : Finset α → β} (hf : IsSubmodular f) (OPT : Finset α)
    (X Y : Finset α) (es : List α) (h : LoopInv X Y es) :
    f ((OPT ∪ X) ∩ Y) + f X + f Y ≤ 3 • f (doubleGreedyDetRaw f X Y es) := by
  induction es generalizing X Y with
  | nil =>
    rw [h.eq_of_nil, Finset.inter_eq_right.mpr Finset.subset_union_right, doubleGreedyDetRaw,
      show (3 : ℕ) • f X = f X + f X + f X by simp [three_nsmul, add_assoc]]
  | cons e es ih =>
    obtain ⟨heX, heY⟩ := h.mem_sdiff
    have hab := add_gains_nonneg hf h.sub heX heY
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
      exact (add_le_add_left ((sub_le_sub_iff.mp hstep).trans_eq (add_comm _ _)) (f Y)).trans
        (ih (insert e X) Y h.step_insert)
    · have hab_le : a ≤ b := le_of_not_ge hba
      have hstep : f ((OPT ∪ X) ∩ Y) - f ((OPT ∪ X) ∩ Y.erase e) ≤ b := by
        by_cases heOPT : e ∈ OPT
        · exact (sub_opt_erase_le_a hf h.sub heX heY heOPT).trans hab_le
        · rw [opt_step_erase heX]
          simp only [heOPT, ↓reduceIte, sub_self]
          exact nonneg_of_le_self_of_add_nonneg (by rwa [add_comm]) hab_le
      have hle : f ((OPT ∪ X) ∩ Y) + f X + f Y ≤
          f ((OPT ∪ X) ∩ Y.erase e) + f X + f (Y.erase e) := by
        simpa only [add_assoc, add_comm, add_left_comm] using
          add_le_add_left (sub_le_sub_iff.mp hstep) (f X)
      exact hle.trans (ih X (Y.erase e) h.step_erase)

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
  rw [doubleGreedyDet]
  have hopt : (OPT ∪ ∅) ∩ xs.toFinset = OPT := by
    rw [Finset.union_empty, Finset.inter_eq_left.mpr hOPT]
  simpa only [hopt] using doubleGreedyDetRaw_potential hf OPT ∅ xs.toFinset xs.eraseDups
    (LoopInv.init xs)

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
    f OPT ≤ 3 • f (doubleGreedyDet f xs) :=
  (le_add_of_nonneg_right (add_nonneg hf0 hfU)).trans <| by
    simpa only [add_assoc] using add_add_le_three_nsmul_doubleGreedyDet hf xs hOPT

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
  set a' := max a 0; set b' := max b 0
  have ha' : 0 ≤ a' := le_max_right a 0
  have hb' : 0 ≤ b' := le_max_right b 0
  split_ifs with h0
  · have ha_le : a ≤ 0 := (show a' = 0 by linarith) ▸ le_max_left a 0
    have hb_le : b ≤ 0 := (show b' = 0 by linarith) ▸ le_max_left b 0
    simp only [Set.Icc.coe_one, sub_self, mul_zero, zero_mul, one_mul, add_zero]
    exact ⟨by linarith, by linarith⟩
  · have hpos : 0 < a' + b' := lt_of_le_of_ne (add_nonneg ha' hb') (Ne.symm h0)
    have h1sub : 1 - a' / (a' + b') = b' / (a' + b') := by field_simp [hpos.ne']; ring
    have hnum : 2 * b' * a ≤ a' * a + b' * b ∧ 2 * a' * b ≤ a' * a + b' * b := by
      rcases le_total a 0 with ha | ha <;> rcases le_total b 0 with hb | hb <;>
        simp only [a', b', max_eq_right, max_eq_left, ha, hb] <;>
        exact ⟨by nlinarith [sq_nonneg (a - b)], by nlinarith [sq_nonneg (a - b)]⟩
    change 2 * (1 - a' / (a' + b')) * a ≤ a' / (a' + b') * a + (1 - a' / (a' + b')) * b ∧
      2 * (a' / (a' + b')) * b ≤ a' / (a' + b') * a + (1 - a' / (a' + b')) * b
    rw [h1sub]
    have hdiv1 := div_le_div_of_nonneg_right hnum.1 hpos.le
    have hdiv2 := div_le_div_of_nonneg_right hnum.2 hpos.le
    exact ⟨by ring_nf at hdiv1 ⊢; linarith, by ring_nf at hdiv2 ⊢; linarith⟩

/-- Monadic randomized Double Greedy algorithm with value-oracle callback `evalSet` and coin-flip
callback `flip`. -/
noncomputable def doubleGreedyRandM {α : Type} {m : Type → Type*} [Monad m]
    [DecidableEq α] (evalSet : Finset α → m ℝ) (flip : unitInterval → m Bool)
    (xs : List α) : m (Finset α) :=
  doubleGreedyRunM evalSet (fun a b => flip (doubleGreedyProb a b)) xs

/-- Randomized Double Greedy algorithm ([BuchbinderFeldmanNaorSchwartz2015]) as a `PMF (Finset α)`
distribution over subsets of `xs.toFinset`. -/
@[expose] noncomputable def doubleGreedyRand {α : Type} [DecidableEq α]
    (f : Finset α → ℝ) (xs : List α) : PMF (Finset α) :=
  doubleGreedyRandM (fun S => PMF.pure (f S)) coin xs

@[simp] theorem doubleGreedyRand_nil {α : Type} [DecidableEq α] (f : Finset α → ℝ) :
    doubleGreedyRand f [] = PMF.pure ∅ := by
  unfold doubleGreedyRand doubleGreedyRandM doubleGreedyRunM
  rfl

@[grind .]
theorem _root_.Cslib.IsMonadHom.map_doubleGreedyRandM {α : Type} {m n : Type → Type*}
    [Monad m] [Monad n] [DecidableEq α] {φ : {γ : Type} → m γ → n γ} (hφ : IsMonadHom m n φ)
    (evalSet : Finset α → m ℝ) (flip : unitInterval → m Bool) (xs : List α) :
    φ (doubleGreedyRandM evalSet flip xs) =
      doubleGreedyRandM (fun T => φ (evalSet T)) (fun p => φ (flip p)) xs :=
  map_doubleGreedyRunM hφ evalSet (fun a b => flip (doubleGreedyProb a b)) xs

/-! ### Uncached `PMF` specification, support finiteness, and `1/2` approximation -/

private noncomputable abbrev doubleGreedyRandRaw {α : Type} [DecidableEq α]
    (f : Finset α → ℝ) : Finset α → Finset α → List α → PMF (Finset α) :=
  doubleGreedyRawM f (fun a b => coin (doubleGreedyProb a b))

private theorem doubleGreedyRand_eq_raw {α : Type} [DecidableEq α]
    (f : Finset α → ℝ) (xs : List α) :
    doubleGreedyRand f xs = doubleGreedyRandRaw f ∅ xs.toFinset xs.eraseDups :=
  doubleGreedyRunM_eq_raw (m := PMF) f (fun a b => coin (doubleGreedyProb a b)) xs

private theorem doubleGreedyRandRaw_support_subset {α : Type} [DecidableEq α]
    (f : Finset α → ℝ) (X Y : Finset α) (es : List α) (h : LoopInv X Y es) :
    ∀ S ∈ (doubleGreedyRandRaw f X Y es).support, S ⊆ Y := by
  induction es generalizing X Y with
  | nil =>
    intro S hS
    rw [doubleGreedyRandRaw, doubleGreedyRawM, Cslib.Probability.PMF.monad_pure_eq_pure,
      PMF.mem_support_pure_iff] at hS
    exact hS ▸ h.sub
  | cons e es ih =>
    intro S hS
    rw [doubleGreedyRandRaw, doubleGreedyRawM, Cslib.Probability.PMF.monad_bind_eq_bind,
      PMF.mem_support_bind_iff] at hS
    obtain ⟨b, _, hSb⟩ := hS
    cases b
    · exact (ih X (Y.erase e) h.step_erase S hSb).trans (Finset.erase_subset e Y)
    · exact ih (insert e X) Y h.step_insert S hSb

/-- Every subset in the support of `doubleGreedyRand f xs` is a subset of `xs.toFinset`. -/
theorem doubleGreedyRand_support_subset {α : Type} [DecidableEq α]
    (f : Finset α → ℝ) (xs : List α) {S : Finset α}
    (hS : S ∈ (doubleGreedyRand f xs).support) :
    S ⊆ xs.toFinset :=
  doubleGreedyRandRaw_support_subset f ∅ xs.toFinset xs.eraseDups (LoopInv.init xs) S
    (doubleGreedyRand_eq_raw f xs ▸ hS)

private theorem doubleGreedyRandRaw_support_finite {α : Type} [DecidableEq α]
    (f : Finset α → ℝ) (X Y : Finset α) (es : List α) (h : LoopInv X Y es) :
    (doubleGreedyRandRaw f X Y es).support.Finite :=
  (Y.powerset.finite_toSet).subset fun S hS =>
    Finset.mem_powerset.mpr (doubleGreedyRandRaw_support_subset f X Y es h S hS)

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

private theorem doubleGreedyRandRaw_potential {α : Type} [DecidableEq α]
    {f : Finset α → ℝ} (hf : IsSubmodular f) (OPT : Finset α)
    (X Y : Finset α) (es : List α) (h : LoopInv X Y es) :
    2 * f ((OPT ∪ X) ∩ Y) + f X + f Y ≤
      4 * ∑' S, (doubleGreedyRandRaw f X Y es S).toReal * f S := by
  induction es generalizing X Y with
  | nil =>
    rw [h.eq_of_nil, Finset.inter_eq_right.mpr Finset.subset_union_right,
      doubleGreedyRandRaw, doubleGreedyRawM, Cslib.Probability.PMF.monad_pure_eq_pure,
      Cslib.Probability.PMF.tsum_pure_toReal_mul]
    linarith
  | cons e es ih =>
    obtain ⟨heX, heY⟩ := h.mem_sdiff
    have hab := add_gains_nonneg hf h.sub heX heY
    set a := f (insert e X) - f X
    set b := f (Y.erase e) - f Y
    set pI : unitInterval := doubleGreedyProb a b
    set p : ℝ := (pI : ℝ)
    have hp0 : 0 ≤ p := pI.property.1
    have hp1 : 0 ≤ 1 - p := sub_nonneg.mpr pI.property.2
    have hexp : ∑' S, (doubleGreedyRandRaw f X Y (e :: es) S).toReal * f S =
        p * (∑' S, (doubleGreedyRandRaw f (insert e X) Y es S).toReal * f S) +
          (1 - p) * (∑' S, (doubleGreedyRandRaw f X (Y.erase e) es S).toReal * f S) := by
      simpa only [doubleGreedyRandRaw, doubleGreedyRawM, Cslib.Probability.PMF.monad_bind_eq_bind,
        pI, p, a, b] using tsum_coin_bind_toReal_mul pI
          (doubleGreedyRandRaw_support_finite f (insert e X) Y es h.step_insert)
          (doubleGreedyRandRaw_support_finite f X (Y.erase e) es h.step_erase) f
    rw [hexp]
    have hcomb := add_le_add
      (mul_le_mul_of_nonneg_left (ih (insert e X) Y h.step_insert) hp0)
      (mul_le_mul_of_nonneg_left (ih X (Y.erase e) h.step_erase) hp1)
    have hstep : 2 * (p * (f ((OPT ∪ X) ∩ Y) - f ((OPT ∪ insert e X) ∩ Y)) +
        (1 - p) * (f ((OPT ∪ X) ∩ Y) - f ((OPT ∪ X) ∩ Y.erase e))) ≤
        p * a + (1 - p) * b := by
      by_cases heOPT : e ∈ OPT
      · rw [opt_step_insert heY]
        simp only [heOPT, ↓reduceIte, sub_self, mul_zero, zero_add]
        have hdrop := sub_opt_erase_le_a hf h.sub heX heY heOPT
        nlinarith [(doubleGreedyProb_one_step hab).1]
      · rw [opt_step_erase heX]
        simp only [heOPT, ↓reduceIte, sub_self, mul_zero, add_zero]
        have hdrop := sub_opt_insert_le_b hf heX heY heOPT
        nlinarith [(doubleGreedyProb_one_step hab).2]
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
    (LoopInv.init xs)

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
private def doubleGreedyTightWeight (k : ℕ) (u v : Fin 3) : ℝ :=
  match u.val, v.val with
  | 0, 1 => (k : ℝ)
  | 1, 0 => (k : ℝ)
  | 1, 2 => 2 * (k : ℝ) - 1
  | _, _ => 0

/-- Real-valued non-monotone directed-cut witness objective on `Fin 3` parameterized by `k : ℕ`
(edges `0 ↔ 1` of weight `k` and `1 → 2` of weight `2k - 1`). -/
private def doubleGreedyTightReal (k : ℕ) : Finset (Fin 3) → ℝ :=
  cutWeight (doubleGreedyTightWeight k)

private theorem doubleGreedyTightWeight_nonneg {k : ℕ} (hk : 1 ≤ k) (u v : Fin 3) :
    0 ≤ doubleGreedyTightWeight k u v := by
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  fin_cases u <;> fin_cases v <;> simp [doubleGreedyTightWeight]
  linarith

private theorem doubleGreedyTightReal_eq (k : ℕ) (S : Finset (Fin 3)) :
    doubleGreedyTightReal k S =
      (if (0 : Fin 3) ∈ S ∧ (1 : Fin 3) ∉ S then (k : ℝ) else 0) +
      (if (1 : Fin 3) ∈ S ∧ (0 : Fin 3) ∉ S then (k : ℝ) else 0) +
      (if (1 : Fin 3) ∈ S ∧ (2 : Fin 3) ∉ S then 2 * (k : ℝ) - 1 else 0) := by
  have hcut : cutWeight (doubleGreedyTightWeight k) S =
      ∑ u : Fin 3, ∑ v : Fin 3,
        if u ∈ S ∧ v ∉ S then doubleGreedyTightWeight k u v else 0 := by
    rw [cutWeight, ← Finset.univ_inter S, ← Finset.sum_ite_mem]
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases hu : u ∈ S <;> simp [hu, Finset.sdiff_eq_filter, Finset.sum_filter]
  simp only [doubleGreedyTightReal, hcut, Fin.sum_univ_three, doubleGreedyTightWeight,
    Fin.val_zero, Fin.val_one, Fin.val_two, ite_self, add_zero, zero_add]
  ring

/-- Shared properties of the 3-vertex directed-cut witness `doubleGreedyTightReal k` for `k ≥ 1`:
submodularity, nonnegativity, non-monotonicity, and `doubleGreedyDet` selecting `{0, 2}`. -/
private theorem doubleGreedyTightReal_spec {k : ℕ} (hk : 1 ≤ k) :
    IsSubmodular (doubleGreedyTightReal k) ∧
    (∀ S, 0 ≤ doubleGreedyTightReal k S) ∧
    ¬ Monotone (doubleGreedyTightReal k) ∧
    doubleGreedyDet (doubleGreedyTightReal k) [0, 1, 2] = {0, 2} := by
  have hsub : IsSubmodular (doubleGreedyTightReal k) :=
    cutWeight_union_add_cutWeight_inter_le_of_nonneg _ (doubleGreedyTightWeight_nonneg hk)
  have hnn : ∀ S, 0 ≤ doubleGreedyTightReal k S := fun S =>
    Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => doubleGreedyTightWeight_nonneg hk u v
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hnotmono : ¬ Monotone (doubleGreedyTightReal k) := fun hm => by
    have hle := hm (by decide : ({1} : Finset (Fin 3)) ⊆ {0, 1, 2})
    simp only [doubleGreedyTightReal_eq] at hle
    norm_num at hle
    linarith
  have hdet : doubleGreedyDet (doubleGreedyTightReal k) [0, 1, 2] = {0, 2} := by
    have hU : ([0, 1, 2] : List (Fin 3)).toFinset = {0, 1, 2} := by decide
    have hnd : ([0, 1, 2] : List (Fin 3)).eraseDups = [0, 1, 2] := by decide
    rw [doubleGreedyDet, hU, hnd]
    simp only [doubleGreedyDetRaw, doubleGreedyTightReal_eq]
    norm_num
    have hnot : ¬ ((k : ℝ) ≤ (2 * (k : ℝ) - 1) - (k : ℝ)) := by linarith
    simp only [hnot, ↓reduceIte]
    decide
  exact ⟨hsub, hnn, hnotmono, hdet⟩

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
  obtain ⟨hf_sub, hf_nn, _, hdet⟩ :=
    doubleGreedyTightReal_spec (k := m) (Nat.succ_le_succ (Nat.zero_le k))
  refine ⟨doubleGreedyTightReal m, {1}, hf_sub, hf_nn, by decide, ?_, ?_⟩
  · simp only [doubleGreedyTightReal_eq]; norm_num
    have : (1 : ℝ) ≤ m := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)
    linarith
  · rw [hdet]
    simp only [doubleGreedyTightReal_eq]; norm_num
    have hm_gt : 1 / (9 * ε) + 1 / 3 < (m : ℝ) :=
      lt_trans hk_gt (by exact_mod_cast Nat.lt_succ_self k)
    have hmul := mul_lt_mul_of_pos_right hm_gt (by positivity : 0 < 3 * ε)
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
  obtain ⟨hf_sub, hf_nn, hnotmono, hdet⟩ := doubleGreedyTightReal_spec (k := 2) (by decide)
  refine ⟨doubleGreedyTightReal 2, {1}, hf_sub, hf_nn, hnotmono, by decide, ?_, ?_, ?_⟩
  · simp only [doubleGreedyTightReal_eq]; norm_num
  · rw [hdet]; simp only [doubleGreedyTightReal_eq]; norm_num
  · have hU : ([0, 1, 2] : List (Fin 3)).toFinset = {0, 1, 2} := by decide
    have hnd : ([0, 1, 2] : List (Fin 3)).eraseDups = [0, 1, 2] := by decide
    rw [doubleGreedyRand_eq_raw, hnd, hU]
    simp only [doubleGreedyRandRaw, doubleGreedyRawM, Cslib.Probability.PMF.monad_bind_eq_bind,
      Cslib.Probability.PMF.monad_pure_eq_pure]
    repeat rw [tsum_coin_bind_toReal_mul _ (Set.toFinite _) (Set.toFinite _)]
    simp only [Cslib.Probability.PMF.tsum_pure_toReal_mul, doubleGreedyTightReal_eq,
      doubleGreedyProb]
    norm_num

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

private theorem cost_doubleGreedyLoopM {α β : Type} {F : Type → Type} [DecidableEq α] [Sub β]
    (oracle : {ι : Type} → F ι → ι) (weight : {ι : Type} → F ι → ℕ)
    (evalSet : Finset α → FreeM F β) (choose : β → β → FreeM F Bool)
    {cEval cChoose : ℕ}
    (hEval : ∀ S, (evalSet S).cost oracle weight = cEval)
    (hChoose : ∀ a b, (choose a b).cost oracle weight = cChoose)
    (X Y : Finset α) (valX valY : β) (es : List α) :
    (doubleGreedyLoopM evalSet choose X Y valX valY es).cost oracle weight =
      2 * cEval * (es.length - 1) + cChoose * es.length := by
  match es with
  | [] => simp [doubleGreedyLoopM]
  | [e] => simp [doubleGreedyLoopM, hChoose]
  | e :: e' :: rest =>
    simp only [doubleGreedyLoopM, FreeM.cost_bind, hEval, hChoose]
    split_ifs <;>
    · rw [cost_doubleGreedyLoopM oracle weight evalSet choose hEval hChoose]
      simp only [List.length_cons, Nat.add_sub_cancel]
      ring

private theorem cost_doubleGreedyRunM {α β : Type} {F : Type → Type} [DecidableEq α] [Sub β]
    (oracle : {ι : Type} → F ι → ι) (weight : {ι : Type} → F ι → ℕ)
    (evalSet : Finset α → FreeM F β) (choose : β → β → FreeM F Bool)
    {cEval cChoose : ℕ}
    (hEval : ∀ S, (evalSet S).cost oracle weight = cEval)
    (hChoose : ∀ a b, (choose a b).cost oracle weight = cChoose)
    (xs : List α) :
    (doubleGreedyRunM evalSet choose xs).cost oracle weight =
      (2 * cEval + cChoose) * xs.toFinset.card := by
  unfold doubleGreedyRunM
  rw [← List.length_eraseDups xs]
  cases xs.eraseDups with
  | nil => simp
  | cons e es =>
    simp only [FreeM.cost_bind, hEval,
      cost_doubleGreedyLoopM oracle weight evalSet choose hEval hChoose,
      List.length_cons, Nat.add_sub_cancel]
    ring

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

/-- **Exact `2n` value-oracle query count** ([BuchbinderFeldmanNaorSchwartz2015], §1.1, p. 1386;
Algorithm 1, p. 1387): `doubleGreedyDetQuery xs` makes **exact** query count `2 * xs.toFinset.card`
against every oracle (no Word-RAM/TM bound is claimed for non-oracle operations). -/
theorem countQueries_doubleGreedyDetQuery_eq
    (oracle : {ι : Type} → ValueQuery α β ι → ι) (xs : List α) :
    (doubleGreedyDetQuery xs).countQueries oracle = 2 * xs.toFinset.card := by
  unfold doubleGreedyDetQuery doubleGreedyDetM
  exact cost_doubleGreedyRunM oracle (fun _ => 1) ValueQuery.ask (fun a b => return decide (b ≤ a))
    (fun S => ValueQuery.countQueries_ask oracle S) (fun _ _ => rfl) xs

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

/-- **Exact `2n` per-sample-path value-oracle query count** ([BuchbinderFeldmanNaorSchwartz2015],
§1.1, p. 1386; Algorithm 2, p. 1390): along every sample path (for every value oracle and every
sequence of coin outcomes), `doubleGreedyRandQuery xs` makes **exact** value-query count
`2 * xs.toFinset.card` (no Word-RAM/TM bound is claimed for non-oracle operations). -/
theorem countInl_doubleGreedyRandQuery_eq
    (oracle : {ι : Type} → SumQuery (ValueQuery α ℝ) CoinQuery ι → ι) (xs : List α) :
    SumQuery.countInl oracle (doubleGreedyRandQuery xs) = 2 * xs.toFinset.card := by
  unfold doubleGreedyRandQuery doubleGreedyRandM
  exact cost_doubleGreedyRunM oracle SumQuery.weightInl
    (fun S => SumQuery.liftInl (.value S))
    (fun a b => SumQuery.liftInr (.flip (doubleGreedyProb a b)))
    (fun S => SumQuery.countInl_liftInl oracle (.value S))
    (fun a b => SumQuery.countInl_liftInr oracle (.flip (doubleGreedyProb a b))) xs

/-- Along every sample path, `doubleGreedyRandQuery xs` performs **exact** coin-flip count
`xs.toFinset.card`. -/
theorem countInr_doubleGreedyRandQuery_eq
    (oracle : {ι : Type} → SumQuery (ValueQuery α ℝ) CoinQuery ι → ι) (xs : List α) :
    SumQuery.countInr oracle (doubleGreedyRandQuery xs) = xs.toFinset.card := by
  unfold doubleGreedyRandQuery doubleGreedyRandM SumQuery.countInr
  simpa using cost_doubleGreedyRunM oracle SumQuery.weightInr
    (fun S => SumQuery.liftInl (.value S))
    (fun a b => SumQuery.liftInr (.flip (doubleGreedyProb a b)))
    (fun S => SumQuery.countInr_liftInl oracle (.value S))
    (fun a b => SumQuery.countInr_liftInr oracle (.flip (doubleGreedyProb a b))) xs

end RandQuery

end Cslib.Query
