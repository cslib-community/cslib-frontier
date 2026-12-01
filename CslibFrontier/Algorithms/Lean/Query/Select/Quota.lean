/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.Query.Select.Defs
public import CslibFrontier.Algorithms.Lean.Query.SumQuery
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Log
import CslibFrontier.Algorithms.Lean.Query.Select.Correctness
import CslibFrontier.Algorithms.Lean.Query.Select.Cost
import CslibFrontier.Algorithms.Lean.Query.FreeM.LiftM
import CslibFrontier.Algorithms.Lean.Query.FreeM.CostHom
import CslibFrontier.Algorithms.Lean.Query.FreeM.Tabulate
import CslibFrontier.Foundations.Data.List.Perm
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.List

/-!
# Quota selection with admissibility tests

Items `xs : List α` are partitioned into groups by `g : α → γ`. Each item has a hidden weight
`w : α → W`, injective into a linear order, and is either admissible or not, for a hidden
predicate `adm`. The representative of a group with an admissible item is its lightest admissible
item (`Cslib.Query.IsGroupRepresentative`). Quota selection finds the `k` lightest representatives,
or all of them if there are fewer than `k`, learning weights only by comparisons and admissibility
only by tests. This is the selection step of the batch procedure in the deterministic
linear-comparison minimum spanning forest algorithm of [KhannaPuttermanSong2026], stated there as
Lemma 3.3 (§3.2, p. 16), and a step in the proof of their Theorem 4.1, tracked in #8325.

Programs are `FreeM (CmpTestQuery α)` values, where `CmpTestQuery α` is the sum
(`Cslib.Query.SumQuery`) of comparison queries `LEQuery α` and test queries `TestQuery α`. The
oracle `CmpTestQuery.oracleOf w adm` answers both. The three counts are separate:
comparisons are `SumQuery.countInl`, and tests answered `true` and `false` are
`FreeM.cost oracle (CmpTestQuery.passWeight oracle)` and `FreeM.cost oracle
(CmpTestQuery.failWeight oracle)`. When a failed test of `a` costs `c a`, the failed tests cost
`FreeM.cost oracle (CmpTestQuery.failCost oracle c)`.

The algorithm (`Cslib.Query.quotaSelect`) follows the proof of Lemma 3.3. It splits the items at
the median with the deterministic selection `Cslib.Query.select`. It scans the lower half,
testing items until `k` groups have passed. If they have, it recurses on the lower half.
Otherwise it runs a quota-one search for each passing group on that group's items in the lower
half, and recurses with the remaining quota on the upper half, without the passing groups.

## Source mapping

[KhannaPuttermanSong2026], §3.2, Lemma 3.3, p. 16: "Given an integer `k ≥ 0`, we can select the
`k` lightest representatives, or all representatives if there are fewer than `k`, using
`O(k log(m + 1))` successful admissibility tests and `O(m)` additional weight comparisons."

* Selection: `Cslib.Query.mem_selected_quotaSelect` (an item is selected iff it is a
  representative with fewer than `k` lighter representatives), with
  `Cslib.Query.length_selected_quotaSelect` (`min k` the number of groups with an admissible item)
  and `Cslib.Query.nodup_selected_quotaSelect`. These assume an injective `w` and a
  duplicate-free input.
* Comparisons: `Cslib.Query.countInl_quotaSelect_le`, at most `204 m` for every oracle.
* Successful tests: `Cslib.Query.cost_passWeight_quotaSelect_le`, at most `k (⌈log₂ m⌉ + 1)` for
  every oracle.
* Failed tests, which the source charges separately (p. 15: a failure is stored and reused):
  `Cslib.Query.cost_failCost_quotaSelect` (exactly one failed test per reported failed item, and
  no other, for every oracle, with any cost `c a` per failed test of `a`),
  `Cslib.Query.cost_failWeight_quotaSelect` (its unit-cost case),
  `Cslib.Query.failed_quotaSelect` (the reported items are distinct and inadmissible) and
  `Cslib.Query.cost_failWeight_quotaSelect_le` (at most the number of inadmissible items).
* The property the proof of Lemma 3.2 (p. 15) uses: `Cslib.Query.quotaSelect_guarantee`. The
  source argues its second half by saying that an untested edge could be made admissible without
  changing the run. Here it is proved directly by induction along the recursion: in the branch
  where fewer than `k` groups pass the scan, every untested item of the lower half is in a passing
  group.

Deviations from the proof of Lemma 3.3, none affecting the statement:

* The base case is a list of at most one item, rather than `m ≤ k`.
* The scan runs over the lower half from its end to its front.
* A failed item is not stored and looked up: it is dropped from every list passed to a recursive
  call, so it is never tested again.
* Groups are given by an arbitrary map `g`, and the input is a list; the batch procedure groups
  the edges at a vertex by their other endpoint.
-/

public section

namespace Cslib.Query

/-! ## Test queries -/

/-- Test query: asks whether the item `a` passes a hidden test, returning a `Bool`.

It has the same shape as `Cslib.Query.ProbeQuery` (a Boolean probe at an index `m : ℕ`, so that
`TestQuery ℕ` is `ProbeQuery`) and `Cslib.Query.IndepQuery` (a Boolean test of a finite set).
Neither fits directly: the tested objects here are items of an arbitrary type `α`. -/
inductive TestQuery (α : Type) : Type → Type where
  /-- Ask whether `a` passes the test. -/
  | test (a : α) : TestQuery α Bool

/-- Build a `TestQuery α` oracle from a Boolean predicate. -/
@[expose] def TestQuery.oracleOf {α : Type} (t : α → Bool) :
    {ι : Type} → TestQuery α ι → ι
  | _, .test a => t a

@[simp] theorem TestQuery.oracleOf_test {α : Type} (t : α → Bool) (a : α) :
    TestQuery.oracleOf t (.test a) = t a := rfl

/-- Comparison queries and test queries on the same items. -/
abbrev CmpTestQuery (α : Type) : Type → Type := SumQuery (LEQuery α) (TestQuery α)

namespace CmpTestQuery

variable {α W : Type}

/-- The oracle answering a comparison `a ≤ b` by `w a ≤ w b` and a test of `a` by `adm a`. -/
@[expose] def oracleOf [LinearOrder W] (w : α → W) (adm : α → Prop) [DecidablePred adm] :
    {ι : Type} → CmpTestQuery α ι → ι :=
  SumQuery.combine (LEQuery.oracleOf fun a b => decide (w a ≤ w b))
    (TestQuery.oracleOf fun a => decide (adm a))

/-- Unit weight on the tests that `oracle` answers `true`. -/
@[expose] def passWeight (oracle : {ι : Type} → CmpTestQuery α ι → ι) :
    {ι : Type} → CmpTestQuery α ι → ℕ
  | _, .inl _ => 0
  | _, .inr (.test a) => if oracle (.inr (.test a)) then 1 else 0

/-- Unit weight on the tests that `oracle` answers `false`. -/
@[expose] def failWeight (oracle : {ι : Type} → CmpTestQuery α ι → ι) :
    {ι : Type} → CmpTestQuery α ι → ℕ
  | _, .inl _ => 0
  | _, .inr (.test a) => if oracle (.inr (.test a)) then 0 else 1

/-- Weight `c a` on a test of `a` that `oracle` answers `false`: the cost of a failed test may
depend on the item. -/
@[expose] def failCost (oracle : {ι : Type} → CmpTestQuery α ι → ι) (c : α → ℕ) :
    {ι : Type} → CmpTestQuery α ι → ℕ
  | _, .inl _ => 0
  | _, .inr (.test a) => if oracle (.inr (.test a)) then 0 else c a

end CmpTestQuery

/-! ## The program -/

/-- The result of quota selection: the selected representatives and the items whose test
failed. -/
structure QuotaSelection (α : Type) where
  /-- The selected representatives. -/
  selected : List α
  /-- The items whose admissibility test failed. -/
  failed : List α

variable {α γ : Type} [DecidableEq α] [DecidableEq γ]

/-- Split `xs` around its element `p` of rank `⌊m / 2⌋`, for `m = xs.length`, found by
`Cslib.Query.select`: the elements below `p`, and the others (`p` and the elements above it). -/
private def medianSplit (xs : List α) : FreeM (LEQuery α) (Option (List α × List α)) := do
  match ← select (xs.length / 2) xs with
  | none => return none
  | some p =>
    let (L, E, G) ← partition3 p xs
    return some (L, E ++ G)

/-- Scan `xs` from its last element to its first, testing items until `k` groups have passed a
test. Items of a group that has already passed are skipped. Returns the groups that passed and
the items that failed. -/
private def scanTests (g : α → γ) (k : ℕ) :
    List α → FreeM (CmpTestQuery α) (List γ × List α)
  | [] => return ([], [])
  | x :: xs => do
    let (P, F) ← scanTests g k xs
    if k ≤ P.length ∨ g x ∈ P then return (P, F)
    else if ← SumQuery.liftInr (.test x) then return (g x :: P, F)
    else return (P, x :: F)

/-- **Quota selection with admissibility tests** ([KhannaPuttermanSong2026], §3.2, proof of
Lemma 3.3, p. 16). Among the groups `g x` of the items `xs`, each group with an admissible item
has a representative, its lightest admissible item; `quotaSelect g k xs` selects the `k`
lightest representatives (all of them if there are fewer than `k`).

With `k ≥ 1` and at least two items, it splits `xs` at the median into a lower half `L` and an
upper half `H`, and scans `L`, testing items until `k` groups have passed. If `k` groups pass, all
`k` desired representatives lie in `L`, and it recurses on `L`. Otherwise the groups that passed
are exactly the groups with an admissible item in `L`; it finds the representative of each with a
quota-one search on its items in `L`, and recurses with the remaining quota on the items of `H`
in the other groups. Items whose test failed are dropped before recursing, so no item fails
twice.

The run returns nothing if the median split does not have the sizes `⌊m / 2⌋` and `⌈m / 2⌉`.
This never happens for comparisons by an injective weight on a list without duplicates; the
check makes the recursion well founded and the query bounds hold for every oracle. -/
def quotaSelect (g : α → γ) (k : ℕ) (xs : List α) :
    FreeM (CmpTestQuery α) (QuotaSelection α) :=
  if k = 0 then return ⟨[], []⟩ else
  match _hxs : xs with
  | [] => return ⟨[], []⟩
  | [x] => do
    if ← SumQuery.liftInr (.test x) then return ⟨[x], []⟩ else return ⟨[], [x]⟩
  | _ :: _ :: _ => do
    let some (L, H) ← (medianSplit xs).liftM SumQuery.liftInl | return ⟨[], []⟩
    if L.length ≤ xs.length / 2 ∧ H.length ≤ xs.length - xs.length / 2 then
      let (P, F) ← scanTests g k L
      let L' := L.filter (· ∉ F)
      if k ≤ P.length then
        let r ← quotaSelect g k L'
        return ⟨r.selected, F ++ r.failed⟩
      else
        let rs ← P.mapM fun c => quotaSelect g 1 (L'.filter (g · = c))
        let r ← quotaSelect g (k - P.length) (H.filter (g · ∉ P))
        return ⟨rs.flatMap (·.selected) ++ r.selected, F ++ rs.flatMap (·.failed) ++ r.failed⟩
    else return ⟨[], []⟩
termination_by xs.length
decreasing_by
  all_goals
    rw [← _hxs]
    have : 2 ≤ xs.length := by simp [_hxs]
    first
    | (apply Nat.lt_of_le_of_lt (List.length_filter_le _ _); omega)
    | (apply Nat.lt_of_le_of_lt ((List.length_filter_le _ _).trans (List.length_filter_le _ _))
       omega)

/-! ## The scan -/

omit [DecidableEq α] in
private theorem scanTests_spec (oracle : {ι : Type} → CmpTestQuery α ι → ι) (g : α → γ)
    (c : α → ℕ) (k : ℕ) (xs : List α) :
    SumQuery.countInl oracle (scanTests g k xs) = 0 ∧
    (scanTests g k xs).cost oracle (CmpTestQuery.passWeight oracle) =
      ((scanTests g k xs).eval oracle).1.length ∧
    (scanTests g k xs).cost oracle (CmpTestQuery.failCost oracle c) =
      (((scanTests g k xs).eval oracle).2.map c).sum ∧
    ((scanTests g k xs).eval oracle).1.length ≤ k ∧ ((scanTests g k xs).eval oracle).1.Nodup ∧
    ((scanTests g k xs).eval oracle).2.Sublist xs ∧
    (∀ c ∈ ((scanTests g k xs).eval oracle).1,
      ∃ x ∈ xs, oracle (.inr (.test x)) = true ∧ g x = c) ∧
    (∀ x ∈ ((scanTests g k xs).eval oracle).2, oracle (.inr (.test x)) = false) ∧
    (((scanTests g k xs).eval oracle).1.length < k → ∀ x ∈ xs,
      g x ∈ ((scanTests g k xs).eval oracle).1 ∨ x ∈ ((scanTests g k xs).eval oracle).2) := by
  induction xs with
  | nil => simp [scanTests, SumQuery.countInl]
  | cons x xs ih =>
    rcases h : (scanTests g k xs).eval oracle with ⟨P, F⟩
    rw [h] at ih
    obtain ⟨ih1, ih2, ih3, ih4, ih5, ih6, ih7, ih8, ih9⟩ := ih
    dsimp only at ih2 ih3 ih4 ih5 ih6 ih7 ih8 ih9
    have mem7 : ∀ c ∈ P, ∃ z ∈ x :: xs, oracle (.inr (.test z)) = true ∧ g z = c :=
      fun c hc => by
        obtain ⟨z, hz, h1, h2⟩ := ih7 c hc
        exact ⟨z, List.mem_cons_of_mem _ hz, h1, h2⟩
    by_cases hstop : k ≤ P.length ∨ g x ∈ P
    · simp only [scanTests, SumQuery.countInl_bind, FreeM.cost_bind, FreeM.eval_bind, h, hstop,
        ite_true, SumQuery.countInl_pure, FreeM.cost_pure, FreeM.eval_pure, add_zero, ih1, ih2,
        ih3]
      refine ⟨trivial, trivial, trivial, ih4, ih5, ih6.cons x, mem7, ih8, fun hlt y hy => ?_⟩
      rcases List.mem_cons.mp hy with rfl | hy
      · rcases hstop with h' | h'
        · omega
        · exact Or.inl h'
      · exact ih9 hlt y hy
    · have hk : P.length < k := by omega
      have hxP : g x ∉ P := by tauto
      rcases hb : oracle (.inr (.test x)) with _ | _
      · simp only [scanTests, SumQuery.countInl_bind, FreeM.cost_bind, FreeM.eval_bind, h, hstop,
          ite_false, SumQuery.countInl_liftInr, FreeM.cost_lift, FreeM.eval_lift, hb,
          Bool.false_eq_true, SumQuery.countInl_pure, FreeM.cost_pure, FreeM.eval_pure, add_zero,
          ih1, ih2, ih3, CmpTestQuery.passWeight, CmpTestQuery.failCost,
          List.map_cons, List.sum_cons]
        refine ⟨trivial, trivial, Nat.add_comm _ _, ih4, ih5, ih6.cons_cons x, mem7, ?_,
          fun _ y hy => ?_⟩
        · intro y hy
          rcases List.mem_cons.mp hy with rfl | hy
          · exact hb
          · exact ih8 y hy
        · rcases List.mem_cons.mp hy with rfl | hy
          · exact Or.inr List.mem_cons_self
          · exact (ih9 hk y hy).imp id (List.mem_cons_of_mem _)
      · simp only [scanTests, SumQuery.countInl_bind, FreeM.cost_bind, FreeM.eval_bind, h, hstop,
          ite_false, SumQuery.countInl_liftInr, FreeM.cost_lift, FreeM.eval_lift, hb,
          SumQuery.countInl_pure, FreeM.cost_pure, FreeM.eval_pure, add_zero, ite_true,
          ih1, ih2, ih3, CmpTestQuery.passWeight, CmpTestQuery.failCost, List.length_cons]
        refine ⟨trivial, trivial, trivial, by omega, List.nodup_cons.mpr ⟨hxP, ih5⟩, ih6.cons x,
          ?_, ih8,
          fun _ y hy => ?_⟩
        · intro c hc
          rcases List.mem_cons.mp hc with rfl | hc
          · exact ⟨x, List.mem_cons_self, hb, rfl⟩
          · exact mem7 c hc
        · rcases List.mem_cons.mp hy with rfl | hy
          · exact Or.inl List.mem_cons_self
          · rcases ih9 hk y hy with h' | h'
            · exact Or.inl (List.mem_cons_of_mem _ h')
            · exact Or.inr h'

/-! ## The median split -/

omit [DecidableEq α] in
private theorem medianSplit_countQueries_le (oracle : {ι : Type} → LEQuery α ι → ι)
    (xs : List α) : (medianSplit xs).countQueries oracle ≤ 34 * xs.length := by
  have h1 := select_countQueries_le oracle (xs.length / 2) xs
  simp only [medianSplit, FreeM.countQueries_bind]
  split
  · simp only [FreeM.countQueries_pure]
    omega
  · rename_i p _
    have h2 := partition3_countQueries_le oracle p xs
    simp only [FreeM.countQueries_bind, FreeM.countQueries_pure]
    omega

omit [DecidableEq α] in
/-- Against an oracle comparing by an injective weight, the median split of a nonempty list
without duplicates returns the `⌊m / 2⌋` elements below an element `p` of the list, and the
`m - ⌊m / 2⌋` elements at or above it. -/
private theorem eval_medianSplit {W : Type} [LinearOrder W] (w : α → W)
    (hw : Function.Injective w) (oracle : {ι : Type} → LEQuery α ι → ι)
    (horacle : ∀ a b, oracle (.le a b) = decide (w a ≤ w b)) {xs : List α} (hxs : xs.Nodup)
    (hne : xs ≠ []) :
    ∃ p L H, (medianSplit xs).eval oracle = some (L, H) ∧ L.length = xs.length / 2 ∧
      H.length = xs.length - xs.length / 2 ∧ (∀ x, x ∈ L ↔ x ∈ xs ∧ w x < w p) ∧
      (∀ x, x ∈ H ↔ x ∈ xs ∧ w p ≤ w x) ∧ L.Nodup ∧ H.Nodup := by
  let r : α → α → Prop := fun a b => w a ≤ w b
  have : Std.Total r := ⟨fun a b => le_total (w a) (w b)⟩
  have : IsTrans α r := ⟨fun _ _ _ => le_trans⟩
  have hlen : xs.length / 2 < xs.length := by
    have := List.length_pos_iff.mpr hne
    omega
  obtain ⟨p, hp, hpos⟩ := select_isOrderStatistic r oracle horacle hlen
  have hpart := eval_partition3_of_total r oracle horacle p xs
  set L := xs.filter (fun x => ¬ r p x) with hL
  set H := xs.filter (fun x => r x p ∧ r p x) ++ xs.filter (fun x => ¬ r x p) with hH
  have memL : ∀ x, x ∈ L ↔ x ∈ xs ∧ w x < w p := fun x => by
    simp [hL, r]
  have memH : ∀ x, x ∈ H ↔ x ∈ xs ∧ w p ≤ w x := fun x => by
    simp only [hH, List.mem_append, List.mem_filter, decide_eq_true_eq, r]
    constructor
    · rintro (⟨h, _, h'⟩ | ⟨h, h'⟩)
      · exact ⟨h, h'⟩
      · exact ⟨h, (lt_of_not_ge h').le⟩
    · rintro ⟨h, h'⟩
      by_cases h'' : w x ≤ w p
      · exact Or.inl ⟨h, h'', h'⟩
      · exact Or.inr ⟨h, h''⟩
  have nodupL : L.Nodup := hxs.filter _
  have nodupH : H.Nodup := (hxs.filter _).append (hxs.filter _) fun a ha hb => by
    simp only [List.mem_filter, decide_eq_true_eq, r] at ha hb
    exact hb.2 ha.2.1
  have hperm : (L ++ H).Perm xs := by
    refine (List.perm_ext_iff_of_nodup (nodupL.append nodupH fun a ha hb =>
      ((memH a).mp hb).2.not_gt ((memL a).mp ha).2) hxs).mpr fun x => ?_
    rw [List.mem_append, memL, memH, ← and_or_left]
    exact and_iff_left (lt_or_ge _ _)
  have hsum : L.length + H.length = xs.length := by
    rw [← List.length_append, hperm.length_eq]
  have hle : L.length ≤ xs.length / 2 := by
    have := hpos.countP_lt_le
    rwa [List.countP_eq_length_filter] at this
  have hge : xs.length / 2 ≤ L.length := by
    have h1 := hpos.lt_countP_le
    rw [List.countP_eq_length_filter] at h1
    have hsub : xs.filter (fun x => r x p) ⊆ p :: L := by
      intro x hx
      simp only [List.mem_filter, decide_eq_true_eq, r] at hx
      rcases eq_or_lt_of_le hx.2 with h | h
      · exact List.mem_cons.mpr (Or.inl (hw h))
      · exact List.mem_cons_of_mem _ ((memL x).mpr ⟨hx.1, h⟩)
    have := ((hxs.filter _).subperm hsub).length_le
    simp only [List.length_cons] at this
    omega
  refine ⟨p, L, H, ?_, by omega, by omega, memL, memH, nodupL, nodupH⟩
  simp only [medianSplit, FreeM.eval_bind, hp, hpart, FreeM.eval_pure, hH]

/-! ## Query bounds -/

omit [DecidableEq α] in
private theorem eval_liftInl {β : Type} (oracle : {ι : Type} → CmpTestQuery α ι → ι)
    (p : FreeM (LEQuery α) β) :
    (p.liftM (SumQuery.liftInl (G := TestQuery α))).eval oracle =
      p.eval fun q => oracle (.inl q) := by
  rw [FreeM.eval_liftM]
  rfl

omit [DecidableEq α] in
private theorem cost_liftInl {β : Type} (oracle : {ι : Type} → CmpTestQuery α ι → ι)
    (wt : {ι : Type} → CmpTestQuery α ι → ℕ) (p : FreeM (LEQuery α) β) :
    (p.liftM (SumQuery.liftInl (G := TestQuery α))).cost oracle wt =
      p.cost (fun q => oracle (.inl q)) (fun q => wt (.inl q)) := by
  rw [FreeM.cost_liftM]
  simp only [SumQuery.liftInl, FreeM.eval_lift, FreeM.cost_lift]

private theorem clog_add_one_le {l m : ℕ} (hm : 2 ≤ m) (hl : l ≤ m - m / 2) :
    Nat.clog 2 l + 1 ≤ Nat.clog 2 m := by
  conv_rhs => rw [Nat.clog_of_two_le one_lt_two hm]
  exact Nat.add_le_add_right (Nat.clog_mono_right 2 (by omega)) 1

omit [DecidableEq α] in
private theorem sum_length_filter_le (g : α → γ) {P : List γ} (hP : P.Nodup) (l : List α) :
    (P.map fun c => (l.filter (g · = c)).length).sum ≤ l.length := by
  let kept := l.filter fun x => g x ∈ P
  have hcover : ∀ x ∈ kept, g x ∈ P :=
    fun _ hx => of_decide_eq_true (List.mem_filter.mp hx).2
  have hbucket (c) (hc : c ∈ P) : l.filter (g · = c) = kept.filter (g · = c) := by
    simp only [kept, List.filter_filter]
    refine List.filter_congr fun x _ => Bool.eq_iff_iff.mpr ?_
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨fun h => ⟨h, h.symm ▸ hc⟩, And.left⟩
  rw [← List.length_flatMap, List.flatMap_congr hbucket]
  exact (List.flatMap_filter_key_perm g hP hcover).length_eq.le.trans (List.length_filter_le _ _)

private theorem quotaSelect_cost (oracle : {ι : Type} → CmpTestQuery α ι → ι) (g : α → γ)
    (c : α → ℕ) (n : ℕ) : ∀ (k : ℕ) (xs : List α), xs.length = n →
      SumQuery.countInl oracle (quotaSelect g k xs) ≤
        (if k ≤ 1 then 102 else 204) * xs.length ∧
      (quotaSelect g k xs).cost oracle (CmpTestQuery.passWeight oracle) ≤
        k * (Nat.clog 2 xs.length + 1) ∧
      (quotaSelect g k xs).cost oracle (CmpTestQuery.failCost oracle c) =
        (((quotaSelect g k xs).eval oracle).failed.map c).sum := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro k xs hn
  subst hn
  by_cases hk : k = 0
  · rw [quotaSelect.eq_def]
    simp [hk, SumQuery.countInl]
  simp only [SumQuery.countInl]
  rcases xs with _ | ⟨x, _ | ⟨y, zs⟩⟩
  · rw [quotaSelect]
    simp [hk]
  · rw [quotaSelect]
    rcases hb : oracle (.inr (.test x)) with _ | _
    · simp [hk, hb, SumQuery.weightInl, CmpTestQuery.passWeight, CmpTestQuery.failCost]
    · simp [hk, hb, SumQuery.weightInl, CmpTestQuery.passWeight, CmpTestQuery.failCost]
      omega
  · rw [quotaSelect]
    simp only [hk, ite_false]
    have hlen : 2 ≤ (x :: y :: zs).length := by simp
    generalize x :: y :: zs = xs at *
    simp only [FreeM.cost_bind, FreeM.eval_bind, cost_liftInl, eval_liftInl]
    have hmsC : (medianSplit xs).cost (fun q => oracle (.inl q))
        (fun q => (SumQuery.inl q : CmpTestQuery α _).weightInl) ≤ 34 * xs.length :=
      medianSplit_countQueries_le _ xs
    have hmsP : (medianSplit xs).cost (fun q => oracle (.inl q))
        (fun q => CmpTestQuery.passWeight oracle (.inl q)) = 0 := FreeM.cost_zero _ _
    have hmsF : (medianSplit xs).cost (fun q => oracle (.inl q))
        (fun q => CmpTestQuery.failCost oracle c (.inl q)) = 0 := FreeM.cost_zero _ _
    rw [hmsP, hmsF, zero_add, zero_add]
    rcases hms : (medianSplit xs).eval (fun q => oracle (.inl q)) with _ | ⟨L, H⟩
    · simp only [FreeM.cost_pure, FreeM.eval_pure, add_zero]
      refine ⟨by split_ifs <;> omega, Nat.zero_le _, by simp⟩
    · simp only
      by_cases hguard : L.length ≤ xs.length / 2 ∧ H.length ≤ xs.length - xs.length / 2
      swap
      · simp only [hguard, ite_false, FreeM.cost_pure, FreeM.eval_pure, add_zero]
        refine ⟨by split_ifs <;> omega, Nat.zero_le _, by simp⟩
      simp only [hguard, ite_true, and_self, FreeM.cost_bind, FreeM.eval_bind]
      obtain ⟨sc1, sc2, sc3, sc4, sc5, sc6, -, -, -⟩ := scanTests_spec oracle g c k L
      rcases hsc : (scanTests g k L).eval oracle with ⟨P, F⟩
      rw [hsc] at sc2 sc3 sc4 sc5 sc6
      simp only [SumQuery.countInl] at sc1
      simp only [sc1, sc2, sc3]
      dsimp only at sc4 sc5 sc6
      set L' := L.filter (· ∉ F) with hL'
      have hL'len : L'.length ≤ xs.length / 2 := (List.length_filter_le _ _).trans hguard.1
      by_cases hkP : k ≤ P.length
      · simp only [hkP, ite_true, FreeM.cost_bind, FreeM.eval_bind, FreeM.cost_pure,
          FreeM.eval_pure, add_zero, zero_add, List.map_append, List.sum_append]
        obtain ⟨c1, c2, c3⟩ := ih L'.length (by omega) k L' rfl
        simp only [SumQuery.countInl] at c1
        have hc : Nat.clog 2 L'.length + 1 ≤ Nat.clog 2 xs.length :=
          clog_add_one_le hlen (by omega)
        have := Nat.mul_le_mul_left k hc
        refine ⟨?_, ?_, by omega⟩
        · split_ifs at c1 ⊢ <;> omega
        · rw [Nat.mul_add, Nat.mul_one]
          omega
      · simp only [hkP, ite_false, FreeM.cost_bind, FreeM.eval_bind, FreeM.cost_pure,
          FreeM.eval_pure, add_zero, zero_add, List.map_append, List.sum_append, FreeM.cost_mapM,
          FreeM.eval_mapM]
        set H' := H.filter (g · ∉ P) with hH'
        have hH'len : H'.length ≤ xs.length - xs.length / 2 :=
          (List.length_filter_le _ _).trans hguard.2
        obtain ⟨d1, d2, d3⟩ := ih H'.length (by omega) (k - P.length) H' rfl
        simp only [SumQuery.countInl] at d1
        have hrec : ∀ c ∈ P, _ := fun c _ =>
          ih (L'.filter (g · = c)).length
            (by have := List.length_filter_le (fun x => decide (g x = c)) L'; omega) 1
            (L'.filter (g · = c)) rfl
        refine ⟨?_, ?_, ?_⟩
        · have hsum : (P.map fun b => (quotaSelect g 1 (L'.filter (g · = b))).cost oracle
              SumQuery.weightInl).sum ≤ 102 * L'.length :=
            calc _ ≤ (P.map fun b => 102 * (L'.filter (g · = b)).length).sum :=
                  List.sum_le_sum fun c hc => (hrec c hc).1
              _ = 102 * (P.map fun b => (L'.filter (g · = b)).length).sum :=
                  List.sum_map_mul_left _ _ _
              _ ≤ 102 * L'.length := Nat.mul_le_mul_left _ (sum_length_filter_le g sc5 L')
          by_cases hk1 : k ≤ 1
          · obtain rfl : P = [] := List.length_eq_zero_iff.mp (by omega)
            simp only [List.map_nil, List.sum_nil, zero_add, List.length_nil,
              Nat.sub_zero] at d1 ⊢
            simp only [hk1, ite_true] at d1 ⊢
            omega
          · split_ifs at d1 ⊢ <;> omega
        · have hc : ∀ l, l ≤ xs.length - xs.length / 2 →
              Nat.clog 2 l + 1 ≤ Nat.clog 2 xs.length :=
            fun l hl => clog_add_one_le hlen hl
          have hsum : (P.map fun b => (quotaSelect g 1 (L'.filter (g · = b))).cost oracle
              (CmpTestQuery.passWeight oracle)).sum ≤ P.length * Nat.clog 2 xs.length := by
            have := List.sum_le_length_nsmul (P.map fun b => (quotaSelect g 1
              (L'.filter (g · = b))).cost oracle (CmpTestQuery.passWeight oracle))
              (Nat.clog 2 xs.length) (by
                simp only [List.mem_map]
                rintro _ ⟨c, hcP, rfl⟩
                have h1 := (hrec c hcP).2.1
                have h2 := hc (L'.filter (g · = c)).length (by
                  have := List.length_filter_le (fun x => decide (g x = c)) L'
                  omega)
                omega)
            simpa using this
          have hH := Nat.mul_le_mul_left (k - P.length) (hc H'.length hH'len)
          have hsplit : P.length * Nat.clog 2 xs.length + (k - P.length) * Nat.clog 2 xs.length =
              k * Nat.clog 2 xs.length := by
            rw [← Nat.add_mul, Nat.add_sub_cancel' sc4]
          rw [Nat.mul_add, Nat.mul_one]
          omega
        · have hsum : (P.map fun b => (quotaSelect g 1 (L'.filter (g · = b))).cost oracle
              (CmpTestQuery.failCost oracle c)).sum = (P.map fun b => (((quotaSelect g 1
                (L'.filter (g · = b))).eval oracle).failed.map c).sum).sum :=
            congrArg List.sum (List.map_congr_left fun c hc => (hrec c hc).2.2)
          simp only [List.flatMap_def, List.map_flatten, List.sum_flatten, List.map_map,
            Function.comp_def]
          omega

/-! ## Correctness -/

private theorem eval_quotaSelect_of_two_le (oracle : {ι : Type} → CmpTestQuery α ι → ι)
    (g : α → γ) {k : ℕ} (hk : k ≠ 0) {xs : List α} (hlen : 2 ≤ xs.length) {L H : List α}
    (hms : (medianSplit xs).eval (fun q => oracle (.inl q)) = some (L, H))
    (hguard : L.length ≤ xs.length / 2 ∧ H.length ≤ xs.length - xs.length / 2) {P : List γ}
    {F : List α} (hsc : (scanTests g k L).eval oracle = (P, F)) :
    (quotaSelect g k xs).eval oracle =
      if k ≤ P.length then
        ⟨((quotaSelect g k (L.filter (· ∉ F))).eval oracle).selected,
          F ++ ((quotaSelect g k (L.filter (· ∉ F))).eval oracle).failed⟩
      else
        ⟨(P.map fun c => (quotaSelect g 1 ((L.filter (· ∉ F)).filter (g · = c))).eval
            oracle).flatMap (·.selected) ++
          ((quotaSelect g (k - P.length) (H.filter (g · ∉ P))).eval oracle).selected,
         F ++ (P.map fun c => (quotaSelect g 1 ((L.filter (· ∉ F)).filter (g · = c))).eval
            oracle).flatMap (·.failed) ++
          ((quotaSelect g (k - P.length) (H.filter (g · ∉ P))).eval oracle).failed⟩ := by
  obtain ⟨a, b, t, rfl⟩ : ∃ a b t, xs = a :: b :: t := by
    rcases xs with _ | ⟨a, _ | ⟨b, t⟩⟩
    · simp at hlen
    · simp at hlen
    · exact ⟨a, b, t, rfl⟩
  rw [quotaSelect]
  simp only [hk, ite_false, FreeM.eval_bind, eval_liftInl, hms, hguard, and_self, ite_true, hsc]
  split_ifs <;> simp [FreeM.eval_mapM]

section Representatives

variable {W : Type} [LinearOrder W] (g : α → γ) (w : α → W) (adm : α → Prop)
  [DecidablePred adm]

omit [DecidableEq α] [DecidableEq γ] in
/-- `r` is the representative of its group among `xs`: an admissible item of `xs` whose weight is
at most that of every admissible item of `xs` in the same group ([KhannaPuttermanSong2026], §3.2,
p. 14). -/
@[expose] def IsGroupRepresentative (xs : List α) (r : α) : Prop :=
  r ∈ xs ∧ adm r ∧ ∀ y ∈ xs, adm y → g y = g r → w r ≤ w y

omit [DecidableEq α] in
instance (xs : List α) : DecidablePred (IsGroupRepresentative g w adm xs) := fun _ => by
  unfold IsGroupRepresentative
  infer_instance

omit [DecidableEq α] in
/-- The groups of the items of `xs` that contain an admissible item. -/
def admissibleGroups (xs : List α) : Finset γ := ((xs.filter adm).map g).toFinset

omit [DecidableEq α] in
@[simp] theorem mem_admissibleGroups {xs : List α} {c : γ} :
    c ∈ admissibleGroups g adm xs ↔ ∃ x ∈ xs, adm x ∧ g x = c := by
  simp [admissibleGroups, and_assoc]

variable {g w adm}

omit [DecidableEq α] [DecidableEq γ] [DecidablePred adm] in
/-- With distinct weights, each group has at most one representative. -/
theorem IsGroupRepresentative.eq (hw : Function.Injective w) {xs : List α} {x y : α}
    (hx : IsGroupRepresentative g w adm xs x) (hy : IsGroupRepresentative g w adm xs y)
    (hg : g x = g y) : x = y :=
  hw (le_antisymm (hx.2.2 y hy.1 hy.2.1 hg.symm) (hy.2.2 x hx.1 hx.2.1 hg))

omit [DecidableEq α] [DecidableEq γ] [DecidablePred adm] in
/-- Every admissible item's group has a representative, and it is no heavier than the item. -/
theorem exists_isGroupRepresentative {xs : List α} {x : α} (hx : x ∈ xs) (ha : adm x) :
    ∃ r, IsGroupRepresentative g w adm xs r ∧ g r = g x ∧ w r ≤ w x := by
  classical
  obtain ⟨r, hr, hmin⟩ :=
    Finset.exists_min_image (xs.toFinset.filter fun y => adm y ∧ g y = g x) w
      ⟨x, by simp [hx, ha]⟩
  simp only [Finset.mem_filter, List.mem_toFinset] at hr hmin
  refine ⟨r, ⟨hr.1, hr.2.1, fun y hy hay hgy => hmin y ⟨hy, hay, hgy.trans hr.2.2⟩⟩,
    hr.2.2,
    hmin x ⟨hx, ha, rfl⟩⟩

omit [DecidableEq α] [DecidableEq γ] [DecidablePred adm] in
/-- For a list `t` of items of `s` that keeps every admissible item of `s` lighter than one of its
items in the same group, an item of `t` represents its group in `s` exactly when it does in `t`. -/
private theorem IsGroupRepresentative.iff_of_closed {s t : List α} (hts : ∀ y ∈ t, y ∈ s)
    (hcl : ∀ x ∈ t, ∀ y ∈ s, adm y → g y = g x → w y < w x → y ∈ t) {x : α} (hx : x ∈ t) :
    IsGroupRepresentative g w adm s x ↔ IsGroupRepresentative g w adm t x :=
  ⟨fun h => ⟨hx, h.2.1, fun y hy => h.2.2 y (hts y hy)⟩, fun h => ⟨hts x hx, h.2.1,
    fun y hy hay hgy => le_of_not_gt fun hlt =>
      (h.2.2 y (hcl x hx y hy hay hgy hlt) hay hgy).not_gt hlt⟩⟩

variable (g w adm) in
/-- The representatives of the groups of `s`. -/
private def reps (s : List α) : Finset α := s.toFinset.filter (IsGroupRepresentative g w adm s)

variable (g w adm) in
/-- The number of representatives of `s` lighter than `r`. -/
private def rank (s : List α) (r : α) : ℕ := ((reps g w adm s).filter (w · < w r)).card

private theorem mem_reps {s : List α} {r : α} :
    r ∈ reps g w adm s ↔ IsGroupRepresentative g w adm s r := by
  simp only [reps, Finset.mem_filter, List.mem_toFinset, and_iff_right_iff_imp]
  exact fun h => h.1

private theorem rank_eq (s : List α) (r : α) :
    (s.toFinset.filter fun y => IsGroupRepresentative g w adm s y ∧ w y < w r).card =
      rank g w adm s r := by
  rw [rank, reps, Finset.filter_filter]

/-- Each group with an admissible item has exactly one representative. -/
private theorem card_reps (hw : Function.Injective w) (s : List α) :
    (reps g w adm s).card = (admissibleGroups g adm s).card := by
  have himg : (reps g w adm s).image g = admissibleGroups g adm s := by
    ext c
    simp only [Finset.mem_image, mem_reps, mem_admissibleGroups]
    constructor
    · rintro ⟨r, hr, rfl⟩
      exact ⟨r, hr.1, hr.2.1, rfl⟩
    · rintro ⟨x, hx, ha, rfl⟩
      obtain ⟨r, hr, hgr, -⟩ := exists_isGroupRepresentative (g := g) (w := w) hx ha
      exact ⟨r, hr, hgr⟩
  rw [← himg, Finset.card_image_of_injOn]
  exact fun a ha b hb hab => (mem_reps.mp ha).eq hw (mem_reps.mp hb) hab

/-- In a list of a single group, no representative is lighter than another. -/
private theorem rank_eq_zero (hw : Function.Injective w) {s : List α} {r : α}
    (hr : IsGroupRepresentative g w adm s r) (hs : ∀ y ∈ s, g y = g r) :
    rank g w adm s r = 0 :=
  Finset.card_eq_zero.mpr <| Finset.filter_eq_empty_iff.mpr fun y hy hlt =>
    hlt.ne (congrArg w ((mem_reps.mp hy).eq hw hr (hs y (mem_reps.mp hy).1)))

/-- The quota selection invariant: the output of `quotaSelect g k xs` for comparisons by `w` and
tests by `adm`. -/
private structure Spec (k : ℕ) (xs : List α) (res : QuotaSelection α) : Prop where
  mem_selected : ∀ r, r ∈ res.selected ↔ IsGroupRepresentative g w adm xs r ∧
    rank g w adm xs r < k
  nodup_selected : res.selected.Nodup
  length_selected : res.selected.length = min k (admissibleGroups g adm xs).card
  nodup_failed : res.failed.Nodup
  failed : ∀ x ∈ res.failed, x ∈ xs ∧ ¬ adm x
  guarantee : ∀ e ∈ xs, e ∉ res.failed →
    (∀ r ∈ res.selected, g r = g e → w r ≤ w e) ∧
    ((∀ r ∈ res.selected, g r ≠ g e) →
      res.selected.length = k ∧ ∀ r ∈ res.selected, w r < w e)

/-- The invariant for an empty selection, when the quota is `0` or every item failed. -/
private theorem spec_nil {k : ℕ} {xs fl : List α} (h : k = 0 ∨ ∀ x ∈ xs, x ∈ fl)
    (hfl : fl.Nodup) (hfail : ∀ x ∈ fl, x ∈ xs ∧ ¬ adm x) :
    Spec (g := g) (w := w) (adm := adm) k xs ⟨[], fl⟩ := by
  have hk : k = 0 ∨ ∀ x ∈ xs, ¬ adm x := h.imp_right fun h x hx => (hfail x (h x hx)).2
  refine ⟨fun r => ?_, List.nodup_nil, ?_, hfl, hfail, fun e he hef =>
    ⟨by simp, fun _ => ⟨h.elim (·.symm) fun h => absurd (h e he) hef, by simp⟩⟩⟩
  · rcases hk with rfl | hk
    · simp
    · exact ⟨fun h => by simp at h, fun hr => absurd hr.1.2.1 (hk r hr.1.1)⟩
  · rcases hk with rfl | hk
    · simp
    · have : admissibleGroups g adm xs = ∅ := Finset.eq_empty_of_forall_notMem fun c hc => by
        obtain ⟨x, hx, ha, -⟩ := (mem_admissibleGroups g adm).mp hc
        exact hk x hx ha
      simp [this]

private theorem quotaSelect_spec (hw : Function.Injective w)
    (oracle : {ι : Type} → CmpTestQuery α ι → ι)
    (hcmp : ∀ a b, oracle (.inl (.le a b)) = decide (w a ≤ w b))
    (htest : ∀ a, oracle (.inr (.test a)) = decide (adm a)) (n : ℕ) :
    ∀ (k : ℕ) (xs : List α), xs.length = n → xs.Nodup →
      Spec (g := g) (w := w) (adm := adm) k xs ((quotaSelect g k xs).eval oracle) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro k xs hn hxs
  subst hn
  by_cases hk : k = 0
  · rw [quotaSelect.eq_def]
    simp only [hk, ite_true, FreeM.eval_pure]
    exact spec_nil (Or.inl rfl) List.nodup_nil (by simp)
  rcases xs with _ | ⟨x, _ | ⟨y, zs⟩⟩
  · rw [quotaSelect]
    simp only [hk, ite_false, FreeM.eval_pure]
    exact spec_nil (Or.inr (by simp)) List.nodup_nil (by simp)
  · rw [quotaSelect]
    by_cases hx : adm x
    · simp only [hk, ite_false, FreeM.eval_bind, SumQuery.liftInr, FreeM.eval_lift, htest, hx,
        decide_true, ite_true, FreeM.eval_pure]
      have hrep : IsGroupRepresentative g w adm [x] x :=
        ⟨List.mem_singleton_self x, hx, fun y hy _ _ => by rw [List.mem_singleton.mp hy]⟩
      refine ⟨fun r => ?_, List.nodup_singleton x, ?_, List.nodup_nil, by simp, ?_⟩
      · rw [List.mem_singleton]
        refine ⟨?_, fun h => List.mem_singleton.mp h.1.1⟩
        rintro rfl
        exact ⟨hrep, by rw [rank_eq_zero hw hrep (by simp)]; omega⟩
      · have : admissibleGroups g adm [x] = {g x} := by
          ext c
          simp [hx, eq_comm]
        simp only [this, Finset.card_singleton, List.length_singleton]
        omega
      · simp
    · simp only [hk, ite_false, FreeM.eval_bind, SumQuery.liftInr, FreeM.eval_lift, htest, hx,
        decide_false, Bool.false_eq_true, ite_false, FreeM.eval_pure]
      exact spec_nil (Or.inr (by simp)) (List.nodup_singleton x) (by simp [hx])
  · have hlen : 2 ≤ (x :: y :: zs).length := by simp
    generalize x :: y :: zs = xs at *
    obtain ⟨p, L, H, hms, hLlen, hHlen, memL, memH, nodupL, nodupH⟩ :=
      eval_medianSplit w hw (fun q => oracle (.inl q)) hcmp hxs
        (List.ne_nil_of_length_pos (by omega))
    obtain ⟨-, -, -, sc4, sc5, sc6, sc7, sc8, sc9⟩ := scanTests_spec oracle g (fun _ => 0) k L
    rcases hsc : (scanTests g k L).eval oracle with ⟨P, F⟩
    rw [hsc] at sc4 sc5 sc6 sc7 sc8 sc9
    dsimp only at sc4 sc5 sc6 sc7 sc8 sc9
    rw [eval_quotaSelect_of_two_le oracle g hk hlen hms ⟨hLlen.le, hHlen.le⟩ hsc]
    have hP : ∀ c ∈ P, ∃ x ∈ L, adm x ∧ g x = c := by simpa [htest] using sc7
    have hF : ∀ x ∈ F, ¬ adm x := by simpa [htest] using sc8
    have hFL : ∀ x ∈ F, x ∈ L := fun x hx => sc6.subset hx
    have Lxs : ∀ x ∈ L, x ∈ xs := fun x hx => ((memL x).mp hx).1
    have Hxs : ∀ x ∈ H, x ∈ xs := fun x hx => ((memH x).mp hx).1
    have hLH : ∀ x ∈ L, ∀ y ∈ H, w x < w y := fun x hx y hy =>
      ((memL x).mp hx).2.trans_le ((memH y).mp hy).2
    have hxsLH : ∀ x ∈ xs, x ∈ L ∨ x ∈ H := fun x hx =>
      (lt_or_ge (w x) (w p)).imp (fun h => (memL x).mpr ⟨hx, h⟩) fun h => (memH x).mpr ⟨hx, h⟩
    have hLnH : ∀ x ∈ L, x ∉ H := fun x hx hH => lt_irrefl _ (hLH x hx x hH)
    set L' := L.filter (· ∉ F) with hL'
    have memL' : ∀ x, x ∈ L' ↔ x ∈ L ∧ x ∉ F := fun x => by simp [hL']
    have L'L : ∀ x ∈ L', x ∈ L := fun x hx => ((memL' x).mp hx).1
    have hL'len : L'.length ≤ L.length := List.length_filter_le _ _
    have L'xs : ∀ x ∈ L', x ∈ xs := fun x hx => Lxs x (L'L x hx)
    have admL' : ∀ x ∈ L, adm x → x ∈ L' := fun x hx ha =>
      (memL' x).mpr ⟨hx, fun hf => hF x hf ha⟩
    -- `L'` keeps every admissible item at most as heavy as an item of `L`
    have downL : ∀ y ∈ xs, adm y → ∀ x ∈ L, w y ≤ w x → y ∈ L' := fun y hy ha x hx hle =>
      admL' y ((hxsLH y hy).resolve_right fun hyH => (hLH x hx y hyH).not_ge hle) ha
    have repL : ∀ x ∈ L', (IsGroupRepresentative g w adm xs x ↔
        IsGroupRepresentative g w adm L' x) := fun _ =>
      IsGroupRepresentative.iff_of_closed L'xs fun x hx y hy ha _ hlt =>
        downL y hy ha x (L'L x hx) hlt.le
    have repsL' : reps g w adm L' ⊆ reps g w adm xs := fun y hy =>
      mem_reps.mpr ((repL y (mem_reps.mp hy).1).mpr (mem_reps.mp hy))
    have rankL : ∀ r ∈ L', rank g w adm xs r = rank g w adm L' r := fun r hr => by
      unfold rank
      congr 1
      ext y
      simp only [Finset.mem_filter, mem_reps]
      exact ⟨fun h => ⟨(repL y (downL y h.1.1 h.1.2.1 r (L'L r hr) h.2.le)).mp h.1, h.2⟩,
        fun h => ⟨(repL y h.1.1).mpr h.1, h.2⟩⟩
    by_cases hkP : k ≤ P.length
    · simp only [hkP, ite_true]
      have IH := ih L'.length (by omega) k L' rfl (nodupL.filter _)
      set S := ((quotaSelect g k L').eval oracle).selected
      have hkG : k ≤ (reps g w adm L').card := by
        rw [card_reps hw]
        refine hkP.trans ((List.toFinset_card_of_nodup sc5).ge.trans
          (Finset.card_le_card fun c hc => ?_))
        obtain ⟨x, hx, ha, rfl⟩ := hP c (List.mem_toFinset.mp hc)
        exact (mem_admissibleGroups g adm).mpr ⟨x, admL' x hx ha, ha, rfl⟩
      have hlenS : S.length = k := by
        rw [IH.length_selected, ← card_reps hw]
        omega
      have hSL : ∀ r ∈ S, r ∈ L := fun r hr => L'L r ((IH.mem_selected r).mp hr).1.1
      refine ⟨fun r => ?_, IH.nodup_selected, ?_, ?_, ?_, fun e he hef => ?_⟩
      · rw [IH.mem_selected r]
        constructor
        · rintro ⟨hr, hrk⟩
          exact ⟨(repL r hr.1).mpr hr, by rwa [rankL r hr.1]⟩
        · rintro ⟨hr, hrk⟩
          rcases hxsLH r hr.1 with hrL | hrH
          · have := admL' r hrL hr.2.1
            exact ⟨(repL r this).mp hr, by rwa [← rankL r this]⟩
          · refine absurd hrk (not_lt.mpr (hkG.trans (Finset.card_le_card fun y hy => ?_)))
            exact Finset.mem_filter.mpr ⟨repsL' hy, hLH y (L'L y (mem_reps.mp hy).1) r hrH⟩
      · rw [hlenS, ← card_reps hw]
        exact (min_eq_left (hkG.trans (Finset.card_le_card repsL'))).symm
      · exact (sc6.nodup nodupL).append IH.nodup_failed fun a ha hb =>
          ((memL' a).mp (IH.failed a hb).1).2 ha
      · exact List.forall_mem_append.mpr ⟨fun z hz => ⟨Lxs z (hFL z hz), hF z hz⟩,
          fun z hz => ⟨L'xs z (IH.failed z hz).1, (IH.failed z hz).2⟩⟩
      · simp only [List.mem_append, not_or] at hef
        rcases hxsLH e he with heL | heH
        · exact IH.guarantee e ((memL' e).mpr ⟨heL, hef.1⟩) hef.2
        · exact ⟨fun r hr _ => (hLH r (hSL r hr) e heH).le,
            fun _ => ⟨hlenS, fun r hr => hLH r (hSL r hr) e heH⟩⟩
    · simp only [hkP, ite_false]
      have hPk : P.length < k := by omega
      have hexh : ∀ x ∈ L, adm x → g x ∈ P := fun x hx ha =>
        (sc9 hPk x hx).resolve_right fun hf => hF x hf ha
      set H' := H.filter (g · ∉ P) with hH'
      have memH' : ∀ x, x ∈ H' ↔ x ∈ H ∧ g x ∉ P := fun x => by simp [hH']
      have H'H : ∀ x ∈ H', x ∈ H := fun x hx => ((memH' x).mp hx).1
      have hH'len : H'.length ≤ H.length := List.length_filter_le _ _
      set f := fun c => (quotaSelect g 1 (L'.filter (g · = c))).eval oracle with hf
      set rH := (quotaSelect g (k - P.length) H').eval oracle with hrH
      have memLc : ∀ c x, x ∈ L'.filter (g · = c) ↔ x ∈ L' ∧ g x = c := fun c x => by
        simp
      have IHc : ∀ c ∈ P, Spec (g := g) (w := w) (adm := adm) 1 (L'.filter (g · = c)) (f c) :=
        fun c _ => ih _ (by
          have := List.length_filter_le (fun x => decide (g x = c)) L'
          omega) 1 _ rfl ((nodupL.filter _).filter _)
      have IHH : Spec (g := g) (w := w) (adm := adm) (k - P.length) H' rH :=
        ih H'.length (by omega) _ H' rfl (nodupH.filter _)
      have repH : ∀ x ∈ H', (IsGroupRepresentative g w adm xs x ↔
          IsGroupRepresentative g w adm H' x) := fun _ =>
        IsGroupRepresentative.iff_of_closed (fun x hx => Hxs x (H'H x hx))
          fun x hx y hy ha (hg : g y = g x) _ => (memH' y).mpr ⟨(hxsLH y hy).resolve_left fun hyL =>
            ((memH' x).mp hx).2 (hg ▸ hexh y hyL ha), hg ▸ ((memH' x).mp hx).2⟩
      -- a representative in `H` lies in a group with no admissible item in `L`
      have toH' : ∀ x ∈ H, IsGroupRepresentative g w adm xs x → x ∈ H' := fun x hx h =>
        (memH' x).mpr ⟨hx, fun hgP => by
          obtain ⟨z, hz, haz, hgz⟩ := hP _ hgP
          exact (h.2.2 z (Lxs z hz) haz hgz).not_gt (hLH z hz x hx)⟩
      have hsplit : reps g w adm xs = reps g w adm L' ∪ reps g w adm H' := by
        ext y
        simp only [Finset.mem_union, mem_reps]
        constructor
        · intro h
          rcases hxsLH y h.1 with hyL | hyH
          · exact Or.inl ((repL y (admL' y hyL h.2.1)).mp h)
          · exact Or.inr ((repH y (toH' y hyH h)).mp h)
        · rintro (h | h)
          · exact (repL y h.1).mpr h
          · exact (repH y h.1).mpr h
      have hdisj : Disjoint (reps g w adm L') (reps g w adm H') :=
        Finset.disjoint_left.mpr fun y h1 h2 =>
          hLnH y (L'L y (mem_reps.mp h1).1) (H'H y (mem_reps.mp h2).1)
      have hGL' : admissibleGroups g adm L' = P.toFinset := by
        ext c
        rw [mem_admissibleGroups, List.mem_toFinset]
        constructor
        · rintro ⟨x, hx, ha, rfl⟩
          exact hexh x (L'L x hx) ha
        · intro hc
          obtain ⟨x, hx, ha, rfl⟩ := hP c hc
          exact ⟨x, admL' x hx ha, ha, rfl⟩
      have hrepsL' : (reps g w adm L').card = P.length := by
        rw [card_reps hw, hGL', List.toFinset_card_of_nodup sc5]
      have rankH : ∀ r ∈ H, rank g w adm xs r = P.length + rank g w adm H' r := fun r hr => by
        rw [rank, hsplit, Finset.filter_union, Finset.card_union_of_disjoint
          (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
          Finset.filter_true_of_mem fun y hy => hLH y (L'L y (mem_reps.mp hy).1) r hr,
          hrepsL', rank]
      have hGxs : (admissibleGroups g adm xs).card =
          P.length + (admissibleGroups g adm H').card := by
        rw [← card_reps hw, hsplit, Finset.card_union_of_disjoint hdisj, hrepsL', card_reps hw]
      -- the quota-one searches select the representatives in `L`
      have selc : ∀ c ∈ P, ∀ r, r ∈ (f c).selected ↔
          r ∈ L' ∧ g r = c ∧ IsGroupRepresentative g w adm xs r := by
        intro c hc r
        have rep : ∀ x ∈ L'.filter (g · = c), (IsGroupRepresentative g w adm xs x ↔
            IsGroupRepresentative g w adm (L'.filter (g · = c)) x) := fun _ =>
          IsGroupRepresentative.iff_of_closed (fun y hy => L'xs y ((memLc c y).mp hy).1)
            fun x hx y hy ha hg hlt => (memLc c y).mpr ⟨downL y hy ha x
              (L'L x ((memLc c x).mp hx).1) hlt.le, hg.trans ((memLc c x).mp hx).2⟩
        rw [(IHc c hc).mem_selected r]
        constructor
        · rintro ⟨h, -⟩
          exact ⟨((memLc c r).mp h.1).1, ((memLc c r).mp h.1).2, (rep r h.1).mpr h⟩
        · rintro ⟨h1, h2, h⟩
          have hr := (rep r ((memLc c r).mpr ⟨h1, h2⟩)).mp h
          rw [rank_eq_zero hw hr fun y hy => ((memLc c y).mp hy).2.trans h2.symm]
          exact ⟨hr, Nat.one_pos⟩
      have failc : ∀ c ∈ P, ∀ x ∈ (f c).failed, x ∈ L' ∧ g x = c ∧ ¬ adm x := fun c hc x hx =>
        ⟨((memLc c x).mp ((IHc c hc).failed x hx).1).1,
          ((memLc c x).mp ((IHc c hc).failed x hx).1).2, ((IHc c hc).failed x hx).2⟩
      have memPf : ∀ (sel : QuotaSelection α → List α) r,
          r ∈ (P.map f).flatMap sel ↔ ∃ c ∈ P, r ∈ sel (f c) := fun sel r => by
        simp [List.mem_flatMap]
      have nodupPf : ∀ (sel : QuotaSelection α → List α),
          (∀ c ∈ P, (sel (f c)).Nodup ∧ ∀ x ∈ sel (f c), g x = c) →
          ((P.map f).flatMap sel).Nodup := by
        intro sel h
        rw [List.flatMap_map]
        refine List.nodup_flatMap.mpr ⟨fun c hc => (h c hc).1,
          sc5.pairwise_of_forall_ne fun a ha b hb hab x hxa hxb => hab ?_⟩
        exact ((h a ha).2 x hxa).symm.trans ((h b hb).2 x hxb)
      set SL := (P.map f).flatMap (·.selected)
      set X := (P.map f).flatMap (·.failed)
      have memSL : ∀ r, r ∈ SL ↔ r ∈ L' ∧ IsGroupRepresentative g w adm xs r := fun r => by
        rw [memPf]
        constructor
        · rintro ⟨c, hc, h⟩
          obtain ⟨h1, -, h3⟩ := (selc c hc r).mp h
          exact ⟨h1, h3⟩
        · rintro ⟨h1, h2⟩
          have hgP := hexh r (L'L r h1) h2.2.1
          exact ⟨g r, hgP, (selc _ hgP r).mpr ⟨h1, rfl, h2⟩⟩
      have SLL : ∀ r ∈ SL, r ∈ L := fun r hr => L'L r ((memSL r).mp hr).1
      have nodupSL : SL.Nodup := nodupPf (·.selected) fun c hc =>
        ⟨(IHc c hc).nodup_selected, fun x hx => ((selc c hc x).mp hx).2.1⟩
      have hlenSL : SL.length = P.length := by
        rw [← List.toFinset_card_of_nodup nodupSL, ← hrepsL']
        congr 1
        ext r
        rw [List.mem_toFinset, memSL, mem_reps]
        exact ⟨fun h => (repL r h.1).mp h.2, fun h => ⟨h.1, (repL r h.1).mpr h⟩⟩
      have Xsub : ∀ x ∈ X, x ∈ L' ∧ ¬ adm x := fun x hx => by
        obtain ⟨c, hc, h⟩ := (memPf _ x).mp hx
        exact ⟨(failc c hc x h).1, (failc c hc x h).2.2⟩
      have selH : ∀ r ∈ rH.selected, r ∈ H' := fun r hr => ((IHH.mem_selected r).mp hr).1.1
      refine ⟨fun r => ?_, ?_, ?_, ?_, ?_, fun e he hef => ?_⟩
      · rw [List.mem_append, memSL, IHH.mem_selected r]
        constructor
        · rintro (⟨hr, hrep⟩ | ⟨hrep, hrk⟩)
          · refine ⟨hrep, ?_⟩
            rw [rankL r hr]
            exact (Finset.card_le_card (Finset.filter_subset _ _)).trans_lt (hrepsL' ▸ hPk)
          · refine ⟨(repH r hrep.1).mpr hrep, ?_⟩
            rw [rankH r (H'H r hrep.1)]
            omega
        · rintro ⟨hrep, hrk⟩
          rcases hxsLH r hrep.1 with hrL | hrH
          · exact Or.inl ⟨admL' r hrL hrep.2.1, hrep⟩
          · rw [rankH r hrH] at hrk
            exact Or.inr ⟨(repH r (toH' r hrH hrep)).mp hrep, by omega⟩
      · exact nodupSL.append IHH.nodup_selected fun a ha hb =>
          hLnH a (SLL a ha) (H'H a (selH a hb))
      · rw [List.length_append, hlenSL, IHH.length_selected, hGxs]
        omega
      · refine ((sc6.nodup nodupL).append (nodupPf (·.failed) fun c hc =>
          ⟨(IHc c hc).nodup_failed, fun x hx => (failc c hc x hx).2.1⟩) fun a ha hb =>
            ((memL' a).mp (Xsub a hb).1).2 ha).append IHH.nodup_failed fun a ha hb => ?_
        exact hLnH a ((List.mem_append.mp ha).elim (hFL a) fun h => L'L a (Xsub a h).1)
          (H'H a (IHH.failed a hb).1)
      · exact List.forall_mem_append.mpr ⟨List.forall_mem_append.mpr
          ⟨fun z hz => ⟨Lxs z (hFL z hz), hF z hz⟩, fun z hz => ⟨L'xs z (Xsub z hz).1,
            (Xsub z hz).2⟩⟩, fun z hz => ⟨Hxs z (H'H z (IHH.failed z hz).1), (IHH.failed z hz).2⟩⟩
      · simp only [List.mem_append, not_or] at hef
        obtain ⟨⟨heF, heX⟩, heY⟩ := hef
        simp only [List.forall_mem_append]
        by_cases hgP : g e ∈ P
        · -- the group of `e` has a selected item in `L`
          obtain ⟨x, hx, ha, hgx⟩ := hP _ hgP
          obtain ⟨r₀, hr₀, hgr₀, hle⟩ :=
            exists_isGroupRepresentative (g := g) (w := w) (Lxs x hx) ha
          refine ⟨⟨fun r hr hgr => ?_, fun r hr hgr =>
            (((memH' r).mp (selH r hr)).2 (hgr ▸ hgP)).elim⟩, fun h => absurd (hgr₀.trans hgx)
              (h.1 r₀ ((memSL r₀).mpr ⟨downL r₀ hr₀.1 hr₀.2.1 x hx hle, hr₀⟩))⟩
          rcases hxsLH e he with heL | heH
          · obtain ⟨hrL', hrep⟩ := (memSL r).mp hr
            exact ((IHc _ hgP).guarantee e ((memLc _ e).mpr ⟨(memL' e).mpr ⟨heL, heF⟩, rfl⟩)
              fun h => heX ((memPf _ e).mpr ⟨_, hgP, h⟩)).1 r
                ((selc _ hgP r).mpr ⟨hrL', hgr, hrep⟩) hgr
          · exact (hLH r (SLL r hr) e heH).le
        · have heH : e ∈ H := (hxsLH e he).resolve_left fun heL =>
            (sc9 hPk e heL).elim hgP heF
          obtain ⟨IHa, IHb⟩ := IHH.guarantee e ((memH' e).mpr ⟨heH, hgP⟩) heY
          refine ⟨⟨fun r hr hgr => (hgP (hgr ▸ hexh r (SLL r hr) ((memSL r).mp hr).2.2.1)).elim,
            IHa⟩, fun h => ?_⟩
          obtain ⟨hlenH, hltH⟩ := IHb h.2
          exact ⟨by rw [List.length_append, hlenSL, hlenH]; omega,
            fun r hr => hLH r (SLL r hr) e heH, hltH⟩

/-! ## Main results -/

variable (g) {k : ℕ} {xs : List α}

/-- **Quota selection is correct**, a step in the proof of Theorem 4.1 of [KhannaPuttermanSong2026]
(the paper's Lemma 3.3, §3.2, p. 16). Against comparisons by an injective weight `w` and tests by
`adm`, `quotaSelect g k xs` selects exactly the representatives with fewer than `k` lighter
representatives: the `k` lightest representatives, or all of them if there are fewer than `k`. -/
theorem mem_selected_quotaSelect (hw : Function.Injective w) (hxs : xs.Nodup) (r : α) :
    r ∈ ((quotaSelect g k xs).eval (CmpTestQuery.oracleOf w adm)).selected ↔
      IsGroupRepresentative g w adm xs r ∧
        (xs.toFinset.filter fun y => IsGroupRepresentative g w adm xs y ∧ w y < w r).card < k := by
  rw [rank_eq]
  exact (quotaSelect_spec hw _ (fun _ _ => rfl) (fun _ => rfl) _ k xs rfl hxs).mem_selected r

/-- Quota selection selects no item twice. -/
theorem nodup_selected_quotaSelect (hw : Function.Injective w) (hxs : xs.Nodup) :
    ((quotaSelect g k xs).eval (CmpTestQuery.oracleOf w adm)).selected.Nodup :=
  (quotaSelect_spec hw _ (fun _ _ => rfl) (fun _ => rfl) _ k xs rfl hxs).nodup_selected

/-- Quota selection selects `min k c` items, where `c` is the number of groups with an admissible
item. -/
theorem length_selected_quotaSelect (hw : Function.Injective w) (hxs : xs.Nodup) :
    ((quotaSelect g k xs).eval (CmpTestQuery.oracleOf w adm)).selected.length =
      min k (admissibleGroups g adm xs).card :=
  (quotaSelect_spec hw _ (fun _ _ => rfl) (fun _ => rfl) _ k xs rfl hxs).length_selected

/-- The items reported as failed are distinct inadmissible items of the input. -/
theorem failed_quotaSelect (hw : Function.Injective w) (hxs : xs.Nodup) :
    ((quotaSelect g k xs).eval (CmpTestQuery.oracleOf w adm)).failed.Nodup ∧
      ∀ x ∈ ((quotaSelect g k xs).eval (CmpTestQuery.oracleOf w adm)).failed, x ∈ xs ∧ ¬ adm x :=
  let h := quotaSelect_spec hw _ (fun _ _ => rfl) (fun _ => rfl) _ k xs rfl hxs
  ⟨h.nodup_failed, h.failed⟩

/-- **The guarantee of quota selection used by the batch procedure** ([KhannaPuttermanSong2026],
§3.2, proof of Lemma 3.2, p. 15). Let `R'` be the items whose test failed. For every input item
`e ∉ R'`, admissible or not: a selected item in the group of `e` weighs at most `w e`; and if no
item of its group is selected, then exactly `k` items are selected, all lighter than `e`.

The source argues the second part by noting that an untested item could be made admissible
without changing the run; here it is proved directly, by induction along the recursion. -/
theorem quotaSelect_guarantee (hw : Function.Injective w) (hxs : xs.Nodup) {e : α} (he : e ∈ xs)
    (hef : e ∉ ((quotaSelect g k xs).eval (CmpTestQuery.oracleOf w adm)).failed) :
    (∀ r ∈ ((quotaSelect g k xs).eval (CmpTestQuery.oracleOf w adm)).selected,
        g r = g e → w r ≤ w e) ∧
      ((∀ r ∈ ((quotaSelect g k xs).eval (CmpTestQuery.oracleOf w adm)).selected, g r ≠ g e) →
        ((quotaSelect g k xs).eval (CmpTestQuery.oracleOf w adm)).selected.length = k ∧
          ∀ r ∈ ((quotaSelect g k xs).eval (CmpTestQuery.oracleOf w adm)).selected, w r < w e) :=
  (quotaSelect_spec hw _ (fun _ _ => rfl) (fun _ => rfl) _ k xs rfl hxs).guarantee e he hef

end Representatives

variable (g : α → γ) (k : ℕ) (xs : List α)

/-- **Comparison bound for quota selection**, a step in the proof of Theorem 4.1 of
[KhannaPuttermanSong2026] (the paper's Lemma 3.3, §3.2, p. 16). For every oracle,
`quotaSelect g k xs` makes at most `204 * xs.length` comparisons. -/
theorem countInl_quotaSelect_le (oracle : {ι : Type} → CmpTestQuery α ι → ι) :
    SumQuery.countInl oracle (quotaSelect g k xs) ≤ 204 * xs.length := by
  have h := (quotaSelect_cost oracle g (fun _ => 0) _ k xs rfl).1
  split_ifs at h <;> omega

/-- **Successful-test bound for quota selection**, a step in the proof of Theorem 4.1 of
[KhannaPuttermanSong2026] (the paper's Lemma 3.3, §3.2, p. 16). For every oracle,
`quotaSelect g k xs` makes at most `k * (⌈log₂ m⌉ + 1)` tests answered `true`, where
`m = xs.length`. -/
theorem cost_passWeight_quotaSelect_le (oracle : {ι : Type} → CmpTestQuery α ι → ι) :
    (quotaSelect g k xs).cost oracle (CmpTestQuery.passWeight oracle) ≤
      k * (Nat.clog 2 xs.length + 1) :=
  (quotaSelect_cost oracle g (fun _ => 0) _ k xs rfl).2.1

/-- For every oracle and every cost `c` of a failed test, the failed tests of `quotaSelect g k xs`
cost `∑ c x` over the items `x` it reports as failed: each reported item failed exactly one test,
and no other test failed. -/
theorem cost_failCost_quotaSelect (oracle : {ι : Type} → CmpTestQuery α ι → ι) (c : α → ℕ) :
    (quotaSelect g k xs).cost oracle (CmpTestQuery.failCost oracle c) =
      (((quotaSelect g k xs).eval oracle).failed.map c).sum :=
  (quotaSelect_cost oracle g c _ k xs rfl).2.2

/-- For every oracle, the tests of `quotaSelect g k xs` answered `false` are as many as the items
it reports as failed. -/
theorem cost_failWeight_quotaSelect (oracle : {ι : Type} → CmpTestQuery α ι → ι) :
    (quotaSelect g k xs).cost oracle (CmpTestQuery.failWeight oracle) =
      ((quotaSelect g k xs).eval oracle).failed.length := by
  have h : (fun {ι} (q : CmpTestQuery α ι) => CmpTestQuery.failWeight oracle q) =
      fun {ι} q => CmpTestQuery.failCost oracle (fun _ => 1) q := by
    funext ι q
    rcases q with q | ⟨a⟩ <;> rfl
  rw [h, cost_failCost_quotaSelect]
  simp

/-- **Failed tests of quota selection**: no item fails twice. Against comparisons by an injective
weight and tests by `adm`, the tests answered `false` are at most the inadmissible items of the
input. -/
theorem cost_failWeight_quotaSelect_le {W : Type} [LinearOrder W] {w : α → W}
    (hw : Function.Injective w) {adm : α → Prop} [DecidablePred adm] {xs : List α}
    (hxs : xs.Nodup) :
    (quotaSelect g k xs).cost (CmpTestQuery.oracleOf w adm)
        (CmpTestQuery.failWeight (CmpTestQuery.oracleOf w adm)) ≤
      (xs.toFinset.filter fun x => ¬ adm x).card := by
  obtain ⟨hnd, hmem⟩ := failed_quotaSelect (k := k) (adm := adm) g hw hxs
  rw [cost_failWeight_quotaSelect, ← List.toFinset_card_of_nodup hnd]
  refine Finset.card_le_card fun x hx => ?_
  have := hmem x (List.mem_toFinset.mp hx)
  simpa using this

end Cslib.Query
