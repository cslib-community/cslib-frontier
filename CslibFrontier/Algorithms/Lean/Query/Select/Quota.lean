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
import CslibFrontier.Foundations.Data.Finset.Lowest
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

/-- Specification of `scanTests g k xs` against `oracle` and failure cost `c`. -/
private structure ScanSpec (oracle : {ι : Type} → CmpTestQuery α ι → ι) (g : α → γ)
    (c : α → ℕ) (k : ℕ) (xs : List α) (P : List γ) (F : List α) : Prop where
  countInl : SumQuery.countInl oracle (scanTests g k xs) = 0
  passCost : (scanTests g k xs).cost oracle (CmpTestQuery.passWeight oracle) = P.length
  failCost : (scanTests g k xs).cost oracle (CmpTestQuery.failCost oracle c) = (F.map c).sum
  len_le : P.length ≤ k
  nodup : P.Nodup
  sublist : F.Sublist xs
  passed : ∀ b ∈ P, ∃ x ∈ xs, oracle (.inr (.test x)) = true ∧ g x = b
  failed : ∀ x ∈ F, oracle (.inr (.test x)) = false
  exhaust : P.length < k → ∀ x ∈ xs, g x ∈ P ∨ x ∈ F

omit [DecidableEq α] in
private theorem scanTests_spec (oracle : {ι : Type} → CmpTestQuery α ι → ι) (g : α → γ)
    (c : α → ℕ) (k : ℕ) (xs : List α) {P : List γ} {F : List α}
    (h : (scanTests g k xs).eval oracle = (P, F)) :
    ScanSpec oracle g c k xs P F := by
  induction xs generalizing P F with
  | nil =>
    simp only [scanTests, FreeM.eval_pure, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨by simp [scanTests, SumQuery.countInl], by simp [scanTests], by simp [scanTests],
      Nat.zero_le _, List.nodup_nil, .slnil, by simp, by simp, by simp⟩
  | cons x xs ih =>
    rcases hxs : (scanTests g k xs).eval oracle with ⟨P₀, F₀⟩
    have ih := ih hxs
    have mem7 : ∀ b ∈ P₀, ∃ z ∈ x :: xs, oracle (.inr (.test z)) = true ∧ g z = b :=
      fun b hb => let ⟨z, hz, h1, h2⟩ := ih.passed b hb; ⟨z, List.mem_cons_of_mem _ hz, h1, h2⟩
    simp only [scanTests, FreeM.eval_bind, hxs] at h
    by_cases hstop : k ≤ P₀.length ∨ g x ∈ P₀
    · simp only [hstop, ite_true, FreeM.eval_pure, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      refine ⟨?_, ?_, ?_, ih.len_le, ih.nodup, ih.sublist.cons x, mem7, ih.failed,
        fun hlt y hy => ?_⟩
      · simp [scanTests, SumQuery.countInl_bind, hxs, hstop, ih.countInl]
      · simp [scanTests, FreeM.cost_bind, hxs, hstop, ih.passCost]
      · simp [scanTests, FreeM.cost_bind, hxs, hstop, ih.failCost]
      · rcases List.mem_cons.mp hy with rfl | hy
        · exact hstop.elim (fun h' => by omega) Or.inl
        · exact ih.exhaust hlt y hy
    · have hk : P₀.length < k := by omega
      have hxP : g x ∉ P₀ := fun h' => hstop (Or.inr h')
      rcases hb : oracle (.inr (.test x)) with _ | _
      · simp only [hstop, ite_false, FreeM.eval_bind, SumQuery.liftInr, FreeM.eval_lift, hb,
          Bool.false_eq_true, FreeM.eval_pure, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        refine ⟨?_, ?_, ?_, ih.len_le, ih.nodup, ih.sublist.cons_cons x, mem7,
          fun y hy => (List.mem_cons.mp hy).elim (fun h' => h' ▸ hb) (ih.failed y),
          fun _ y hy => (List.mem_cons.mp hy).elim (fun h' => Or.inr (h' ▸ List.mem_cons_self))
            fun hy => (ih.exhaust hk y hy).imp id (List.mem_cons_of_mem _)⟩
        · simp [scanTests, SumQuery.countInl_bind, hxs, hstop, hb, ih.countInl]
        · simp [scanTests, FreeM.cost_bind, hxs, hstop, hb, CmpTestQuery.passWeight, ih.passCost]
        · simp [scanTests, FreeM.cost_bind, hxs, hstop, hb, CmpTestQuery.failCost, ih.failCost,
            Nat.add_comm]
      · simp only [hstop, ite_false, FreeM.eval_bind, SumQuery.liftInr, FreeM.eval_lift, hb,
          ite_true, FreeM.eval_pure, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        refine ⟨?_, ?_, ?_, by simp; omega, List.nodup_cons.mpr ⟨hxP, ih.nodup⟩,
          ih.sublist.cons x,
          fun b hb' => (List.mem_cons.mp hb').elim (fun h' => ⟨x, List.mem_cons_self, hb, h'.symm⟩)
            (mem7 b),
          ih.failed,
          fun _ y hy => (List.mem_cons.mp hy).elim (fun h' => Or.inl (h' ▸ List.mem_cons_self))
            fun hy => (ih.exhaust hk y hy).imp (List.mem_cons_of_mem _) id⟩
        · simp [scanTests, SumQuery.countInl_bind, hxs, hstop, hb, ih.countInl]
        · simp [scanTests, FreeM.cost_bind, hxs, hstop, hb, CmpTestQuery.passWeight, ih.passCost]
        · simp [scanTests, FreeM.cost_bind, hxs, hstop, hb, CmpTestQuery.failCost, ih.failCost]

/-! ## The median split -/

omit [DecidableEq α] in
private theorem medianSplit_countQueries_le (oracle : {ι : Type} → LEQuery α ι → ι)
    (xs : List α) : (medianSplit xs).countQueries oracle ≤ 34 * xs.length := by
  have h1 := select_countQueries_le oracle (xs.length / 2) xs
  simp only [medianSplit, FreeM.countQueries_bind]
  split
  · simp only [FreeM.countQueries_pure]; omega
  · rename_i p _
    have h2 := partition3_countQueries_le oracle p xs
    simp only [FreeM.countQueries_bind, FreeM.countQueries_pure]; omega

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
    have := List.length_pos_iff.mpr hne; omega
  obtain ⟨p, hp, hpos⟩ := select_isOrderStatistic r oracle horacle hlen
  have hpart := eval_partition3_of_total r oracle horacle p xs
  set L := xs.filter (fun x => ¬ r p x) with hL
  set H := xs.filter (fun x => r x p ∧ r p x) ++ xs.filter (fun x => ¬ r x p) with hH
  have memL : ∀ x, x ∈ L ↔ x ∈ xs ∧ w x < w p := fun x => by simp [hL, r]
  have memH : ∀ x, x ∈ H ↔ x ∈ xs ∧ w p ≤ w x := fun x => by
    simp only [hH, List.mem_append, List.mem_filter, decide_eq_true_eq, r, not_le]
    exact ⟨fun h => h.elim (fun ⟨h, _, h'⟩ => ⟨h, h'⟩) fun ⟨h, h'⟩ => ⟨h, h'.le⟩,
      fun ⟨h, h'⟩ => (le_or_gt (w x) (w p)).imp (fun h'' => ⟨h, h'', h'⟩) fun h'' => ⟨h, h''⟩⟩
  have nodupL : L.Nodup := hxs.filter _
  have nodupH : H.Nodup := (hxs.filter _).append (hxs.filter _) fun a ha hb => by
    simp only [List.mem_filter, decide_eq_true_eq, r] at ha hb
    exact hb.2 ha.2.1
  have hperm : (L ++ H).Perm xs :=
    (List.perm_ext_iff_of_nodup (nodupL.append nodupH fun a ha hb =>
      ((memH a).mp hb).2.not_gt ((memL a).mp ha).2) hxs).mpr fun x => by
      rw [List.mem_append, memL, memH, ← and_or_left]
      exact and_iff_left (lt_or_ge _ _)
  have hsum : L.length + H.length = xs.length := by rw [← List.length_append, hperm.length_eq]
  have hle : L.length ≤ xs.length / 2 := by
    simpa only [List.countP_eq_length_filter] using hpos.countP_lt_le
  have hge : xs.length / 2 ≤ L.length := by
    have h1 : xs.length / 2 < (xs.filter (fun x => r x p)).length := by
      simpa only [List.countP_eq_length_filter] using hpos.lt_countP_le
    have hsub : xs.filter (fun x => r x p) ⊆ p :: L := fun x hx => by
      simp only [List.mem_filter, decide_eq_true_eq, r] at hx
      exact (eq_or_lt_of_le hx.2).elim (fun h => List.mem_cons.mpr (Or.inl (hw h)))
        fun h => List.mem_cons_of_mem _ ((memL x).mpr ⟨hx.1, h⟩)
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
  · rw [quotaSelect.eq_def]; simp [hk, SumQuery.countInl]
  simp only [SumQuery.countInl]
  rcases xs with _ | ⟨x, _ | ⟨y, zs⟩⟩
  · rw [quotaSelect]; simp [hk]
  · rw [quotaSelect]
    cases hb : oracle (.inr (.test x)) <;>
      simp [hk, hb, SumQuery.weightInl, CmpTestQuery.passWeight, CmpTestQuery.failCost]
    omega
  · rw [quotaSelect]
    simp only [hk, ite_false]
    have hlen : 2 ≤ (x :: y :: zs).length := by simp
    generalize x :: y :: zs = xs at *
    simp only [FreeM.cost_bind, FreeM.eval_bind, cost_liftInl, eval_liftInl]
    have hmsC : (medianSplit xs).cost (fun q => oracle (.inl q))
        (fun q => (SumQuery.inl q : CmpTestQuery α _).weightInl) ≤ 34 * xs.length :=
      medianSplit_countQueries_le _ xs
    simp only [CmpTestQuery.passWeight, CmpTestQuery.failCost, FreeM.cost_zero, zero_add]
    rcases hms : (medianSplit xs).eval (fun q => oracle (.inl q)) with _ | ⟨L, H⟩
    · simp only [FreeM.cost_pure, FreeM.eval_pure, add_zero]
      exact ⟨by split_ifs <;> omega, Nat.zero_le _, by simp⟩
    · simp only
      by_cases hguard : L.length ≤ xs.length / 2 ∧ H.length ≤ xs.length - xs.length / 2
      swap
      · simp only [hguard, ite_false, FreeM.cost_pure, FreeM.eval_pure, add_zero]
        exact ⟨by split_ifs <;> omega, Nat.zero_le _, by simp⟩
      simp only [hguard, ite_true, and_self, FreeM.cost_bind, FreeM.eval_bind]
      rcases hsc : (scanTests g k L).eval oracle with ⟨P, F⟩
      have sc := scanTests_spec oracle g c k L hsc
      have sc1 := sc.countInl
      simp only [SumQuery.countInl] at sc1
      simp only [sc1, sc.passCost, sc.failCost]
      set L' := L.filter (· ∉ F)
      have hL'len : L'.length ≤ xs.length / 2 := (List.length_filter_le _ _).trans hguard.1
      by_cases hkP : k ≤ P.length
      · simp only [hkP, ite_true, FreeM.cost_bind, FreeM.eval_bind, FreeM.cost_pure,
          FreeM.eval_pure, add_zero, zero_add, List.map_append, List.sum_append]
        obtain ⟨c1, c2, c3⟩ := ih L'.length (by omega) k L' rfl
        simp only [SumQuery.countInl] at c1
        have := Nat.mul_le_mul_left k (clog_add_one_le hlen (by omega) :
          Nat.clog 2 L'.length + 1 ≤ Nat.clog 2 xs.length)
        have := sc.len_le
        refine ⟨by split_ifs at c1 ⊢ <;> omega, by rw [Nat.mul_add, Nat.mul_one]; omega, by omega⟩
      · simp only [hkP, ite_false, FreeM.cost_bind, FreeM.eval_bind, FreeM.cost_pure,
          FreeM.eval_pure, add_zero, zero_add, List.map_append, List.sum_append, FreeM.cost_mapM,
          FreeM.eval_mapM]
        set H' := H.filter (g · ∉ P)
        have hH'len : H'.length ≤ xs.length - xs.length / 2 :=
          (List.length_filter_le _ _).trans hguard.2
        obtain ⟨d1, d2, d3⟩ := ih H'.length (by omega) (k - P.length) H' rfl
        simp only [SumQuery.countInl] at d1
        have hrec : ∀ b ∈ P, _ := fun b _ =>
          ih (L'.filter (g · = b)).length
            (by have := List.length_filter_le (fun x => decide (g x = b)) L'; omega) 1
            (L'.filter (g · = b)) rfl
        refine ⟨?_, ?_, ?_⟩
        · have hsum : (P.map fun b => (quotaSelect g 1 (L'.filter (g · = b))).cost oracle
              SumQuery.weightInl).sum ≤ 102 * L'.length :=
            calc _ ≤ (P.map fun b => 102 * (L'.filter (g · = b)).length).sum :=
                  List.sum_le_sum fun b hb => (hrec b hb).1
              _ = 102 * (P.map fun b => (L'.filter (g · = b)).length).sum :=
                  List.sum_map_mul_left _ _ _
              _ ≤ 102 * L'.length := Nat.mul_le_mul_left _ (sum_length_filter_le g sc.nodup L')
          by_cases hk1 : k ≤ 1
          · obtain rfl : P = [] := List.length_eq_zero_iff.mp (by omega)
            simp only [List.map_nil, List.sum_nil, zero_add, List.length_nil,
              Nat.sub_zero, hk1, ite_true] at d1 ⊢
            omega
          · split_ifs at d1 ⊢ <;> omega
        · have hsum : (P.map fun b => (quotaSelect g 1 (L'.filter (g · = b))).cost oracle
              (CmpTestQuery.passWeight oracle)).sum ≤ P.length * Nat.clog 2 xs.length :=
            calc _ ≤ (P.map fun _ => Nat.clog 2 xs.length).sum := List.sum_le_sum fun b hbP => by
                  have := (hrec b hbP).2.1
                  have := List.length_filter_le (fun x => decide (g x = b)) L'
                  have := clog_add_one_le hlen (l := (L'.filter (g · = b)).length) (by omega)
                  omega
              _ = P.length * Nat.clog 2 xs.length := by simp
          have hH := Nat.mul_le_mul_left (k - P.length) (clog_add_one_le hlen hH'len)
          have hsplit : P.length * Nat.clog 2 xs.length + (k - P.length) * Nat.clog 2 xs.length =
              k * Nat.clog 2 xs.length := by rw [← Nat.add_mul, Nat.add_sub_cancel' sc.len_le]
          rw [Nat.mul_add, Nat.mul_one]; omega
        · have hsum := congrArg List.sum (List.map_congr_left fun b hb => (hrec b hb).2.2)
          simp only [List.flatMap_def, List.map_flatten, List.sum_flatten, List.map_map,
            Function.comp_def]
          omega

/-! ## Correctness -/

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
/-- Filtering a list by a predicate depending only on the group preserves group representatives in
kept groups. -/
private theorem IsGroupRepresentative.iff_filter_group {s : List α} {q : γ → Prop}
    [DecidablePred q] {r : α} :
    IsGroupRepresentative g w adm (s.filter fun x => decide (q (g x))) r ↔
      q (g r) ∧ IsGroupRepresentative g w adm s r := by
  simp only [IsGroupRepresentative, List.mem_filter, decide_eq_true_eq]
  exact ⟨fun ⟨⟨hr, hq⟩, ha, hm⟩ => ⟨hq, hr, ha, fun y hy hay hgy => hm y ⟨hy, hgy ▸ hq⟩ hay hgy⟩,
    fun ⟨hq, hr, ha, hm⟩ => ⟨⟨hr, hq⟩, ha, fun y hy => hm y hy.1⟩⟩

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
  nodup_failed : res.failed.Nodup
  failed : ∀ x ∈ res.failed, x ∈ xs ∧ ¬ adm x
  guarantee : ∀ e ∈ xs, e ∉ res.failed →
    (∀ r ∈ res.selected, g r = g e → w r ≤ w e) ∧
    ((∀ r ∈ res.selected, g r ≠ g e) →
      res.selected.length = k ∧ ∀ r ∈ res.selected, w r < w e)

/-- The selected weights form the initial subset of the representative weights. -/
private theorem Spec.length_selected {k : ℕ} {xs : List α} {res : QuotaSelection α}
    (h : Spec (g := g) (w := w) (adm := adm) k xs res) (hw : Function.Injective w) :
    res.selected.length = min k (admissibleGroups g adm xs).card := by
  have hweights : res.selected.toFinset.image w = ((reps g w adm xs).image w).lowest k := by
    ext a
    simp only [Finset.mem_lowest, Finset.filter_image, Finset.card_image_of_injective _ hw,
      Finset.mem_image, List.mem_toFinset, h.mem_selected, mem_reps, rank]
    exact ⟨fun ⟨r, ⟨hr, hk⟩, hwa⟩ => ⟨⟨r, hr, hwa⟩, hwa ▸ hk⟩,
      fun ⟨⟨r, hr, hwa⟩, hk⟩ => ⟨r, ⟨hr, hwa.symm ▸ hk⟩, hwa⟩⟩
  rw [← List.toFinset_card_of_nodup h.nodup_selected, ← Finset.card_image_of_injective _ hw,
    hweights, Finset.card_lowest, Finset.card_image_of_injective _ hw, card_reps hw]

/-- The invariant for an empty selection, when the quota is `0` or every item failed. -/
private theorem spec_nil {k : ℕ} {xs fl : List α} (h : k = 0 ∨ ∀ x ∈ xs, x ∈ fl)
    (hfl : fl.Nodup) (hfail : ∀ x ∈ fl, x ∈ xs ∧ ¬ adm x) :
    Spec (g := g) (w := w) (adm := adm) k xs ⟨[], fl⟩ := by
  have hk : k = 0 ∨ ∀ x ∈ xs, ¬ adm x := h.imp_right fun h x hx => (hfail x (h x hx)).2
  refine ⟨fun r => ?_, List.nodup_nil, hfl, hfail, fun e he hef =>
    ⟨by simp, fun _ => ⟨h.elim (·.symm) fun h => absurd (h e he) hef, by simp⟩⟩⟩
  rcases hk with rfl | hk
  · simp
  · exact ⟨fun h => by simp at h, fun hr => absurd hr.1.2.1 (hk r hr.1.1)⟩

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
      refine ⟨fun r => ?_, List.nodup_singleton x, List.nodup_nil, by simp, ?_⟩
      · rw [List.mem_singleton]
        refine ⟨?_, fun h => List.mem_singleton.mp h.1.1⟩
        rintro rfl
        exact ⟨hrep, by rw [rank_eq_zero hw hrep (by simp)]; omega⟩
      · simp
    · simp only [hk, ite_false, FreeM.eval_bind, SumQuery.liftInr, FreeM.eval_lift, htest, hx,
        decide_false, Bool.false_eq_true, ite_false, FreeM.eval_pure]
      exact spec_nil (Or.inr (by simp)) (List.nodup_singleton x) (by simp [hx])
  · rw [quotaSelect]
    simp only [hk, ite_false]
    have hlen : 2 ≤ (x :: y :: zs).length := by simp
    generalize x :: y :: zs = xs at *
    obtain ⟨p, L, H, hms, hLlen, hHlen, memL, memH, nodupL, nodupH⟩ :=
      eval_medianSplit w hw (fun q => oracle (.inl q)) hcmp hxs
        (List.ne_nil_of_length_pos (by omega))
    rcases hsc : (scanTests g k L).eval oracle with ⟨P, F⟩
    have sc := scanTests_spec oracle g (fun _ => 0) k L hsc
    simp only [FreeM.eval_bind, eval_liftInl, hms, hLlen.le, hHlen.le, and_self, ite_true, hsc]
    have hP : ∀ c ∈ P, ∃ x ∈ L, adm x ∧ g x = c := by simpa [htest] using sc.passed
    have hF : ∀ x ∈ F, ¬ adm x := by simpa [htest] using sc.failed
    have hFL : ∀ x ∈ F, x ∈ L := fun x hx => sc.sublist.subset hx
    have Lxs : ∀ x ∈ L, x ∈ xs := fun x hx => ((memL x).mp hx).1
    have Hxs : ∀ x ∈ H, x ∈ xs := fun x hx => ((memH x).mp hx).1
    have hLH : ∀ x ∈ L, ∀ y ∈ H, w x < w y := fun x hx y hy =>
      ((memL x).mp hx).2.trans_le ((memH y).mp hy).2
    have hxsLH : ∀ x ∈ xs, x ∈ L ∨ x ∈ H := fun x hx =>
      (lt_or_ge (w x) (w p)).imp (fun h => (memL x).mpr ⟨hx, h⟩) fun h => (memH x).mpr ⟨hx, h⟩
    have hLnH : ∀ x ∈ L, x ∉ H := fun x hx hH => lt_irrefl _ (hLH x hx x hH)
    set L' := L.filter (· ∉ F)
    have memL' : ∀ x, x ∈ L' ↔ x ∈ L ∧ x ∉ F := fun x => by simp [L']
    have L'L : ∀ x ∈ L', x ∈ L := fun x hx => ((memL' x).mp hx).1
    have hL'len : L'.length ≤ L.length := List.length_filter_le _ _
    have L'xs : ∀ x ∈ L', x ∈ xs := fun x hx => Lxs x (L'L x hx)
    have admL' : ∀ x ∈ L, adm x → x ∈ L' := fun x hx ha =>
      (memL' x).mpr ⟨hx, fun hf => hF x hf ha⟩
    have downL : ∀ y ∈ xs, adm y → ∀ x ∈ L, w y ≤ w x → y ∈ L' := fun y hy ha x hx hle =>
      admL' y ((hxsLH y hy).resolve_right fun hyH => (hLH x hx y hyH).not_ge hle) ha
    have repL : ∀ x ∈ L', (IsGroupRepresentative g w adm xs x ↔
        IsGroupRepresentative g w adm L' x) := fun _ =>
      IsGroupRepresentative.iff_of_closed L'xs fun x hx y hy ha _ hlt =>
        downL y hy ha x (L'L x hx) hlt.le
    have repsL' : reps g w adm L' ⊆ reps g w adm xs := fun y hy =>
      mem_reps.mpr ((repL y (mem_reps.mp hy).1).mpr (mem_reps.mp hy))
    have rankL : ∀ r ∈ L', rank g w adm xs r = rank g w adm L' r := fun r hr => by
      refine congrArg Finset.card ?_
      ext y
      simp only [Finset.mem_filter, mem_reps]
      exact ⟨fun h => ⟨(repL y (downL y h.1.1 h.1.2.1 r (L'L r hr) h.2.le)).mp h.1, h.2⟩,
        fun h => ⟨(repL y h.1.1).mpr h.1, h.2⟩⟩
    by_cases hkP : k ≤ P.length
    · simp only [hkP, ite_true, FreeM.eval_bind, FreeM.eval_pure]
      have IH := ih L'.length (by omega) k L' rfl (nodupL.filter _)
      set S := ((quotaSelect g k L').eval oracle).selected
      have hkG : k ≤ (reps g w adm L').card := by
        rw [card_reps hw]
        refine hkP.trans ((List.toFinset_card_of_nodup sc.nodup).ge.trans
          (Finset.card_le_card fun c hc => ?_))
        obtain ⟨x, hx, ha, rfl⟩ := hP c (List.mem_toFinset.mp hc)
        exact (mem_admissibleGroups g adm).mpr ⟨x, admL' x hx ha, ha, rfl⟩
      have hlenS : S.length = k := by rw [IH.length_selected hw, ← card_reps hw]; omega
      have hSL : ∀ r ∈ S, r ∈ L := fun r hr => L'L r ((IH.mem_selected r).mp hr).1.1
      refine ⟨fun r => ?_, IH.nodup_selected, ?_, ?_, fun e he hef => ?_⟩
      · rw [IH.mem_selected r]
        refine ⟨fun ⟨hr, hrk⟩ => ⟨(repL r hr.1).mpr hr, by rwa [rankL r hr.1]⟩,
          fun ⟨hr, hrk⟩ => (hxsLH r hr.1).elim (fun hrL =>
            let h := admL' r hrL hr.2.1; ⟨(repL r h).mp hr, by rwa [← rankL r h]⟩)
            fun hrH => absurd hrk (not_lt.mpr (hkG.trans (Finset.card_le_card fun y hy =>
              Finset.mem_filter.mpr ⟨repsL' hy, hLH y (L'L y (mem_reps.mp hy).1) r hrH⟩)))⟩
      · exact (sc.sublist.nodup nodupL).append IH.nodup_failed fun a ha hb =>
          ((memL' a).mp (IH.failed a hb).1).2 ha
      · exact List.forall_mem_append.mpr ⟨fun z hz => ⟨Lxs z (hFL z hz), hF z hz⟩,
          fun z hz => ⟨L'xs z (IH.failed z hz).1, (IH.failed z hz).2⟩⟩
      · simp only [List.mem_append, not_or] at hef
        exact (hxsLH e he).elim (fun heL => IH.guarantee e ((memL' e).mpr ⟨heL, hef.1⟩) hef.2)
          fun heH => ⟨fun r hr _ => (hLH r (hSL r hr) e heH).le,
            fun _ => ⟨hlenS, fun r hr => hLH r (hSL r hr) e heH⟩⟩
    · simp only [hkP, ite_false, FreeM.eval_bind, FreeM.eval_mapM, FreeM.eval_pure]
      have hPk : P.length < k := by omega
      have hexh : ∀ x ∈ L, adm x → g x ∈ P := fun x hx ha =>
        (sc.exhaust hPk x hx).resolve_right fun hf => hF x hf ha
      set H' := H.filter (g · ∉ P)
      have memH' : ∀ x, x ∈ H' ↔ x ∈ H ∧ g x ∉ P := fun x => by simp [H']
      have H'H : ∀ x ∈ H', x ∈ H := fun x hx => ((memH' x).mp hx).1
      have hH'len : H'.length ≤ H.length := List.length_filter_le _ _
      set f := fun c => (quotaSelect g 1 (L'.filter (g · = c))).eval oracle
      set rH := (quotaSelect g (k - P.length) H').eval oracle
      have IHc : ∀ c ∈ P, Spec (g := g) (w := w) (adm := adm) 1 (L'.filter (g · = c)) (f c) :=
        fun c _ => ih _ (by have := List.length_filter_le (fun x => decide (g x = c)) L'; omega)
          1 _ rfl ((nodupL.filter _).filter _)
      have IHH : Spec (g := g) (w := w) (adm := adm) (k - P.length) H' rH :=
        ih H'.length (by omega) _ H' rfl (nodupH.filter _)
      have repH : ∀ x ∈ H', (IsGroupRepresentative g w adm xs x ↔
          IsGroupRepresentative g w adm H' x) := fun _ =>
        IsGroupRepresentative.iff_of_closed (fun x hx => Hxs x (H'H x hx))
          fun x hx y hy ha (hg : g y = g x) _ => (memH' y).mpr ⟨(hxsLH y hy).resolve_left fun hyL =>
            ((memH' x).mp hx).2 (hg ▸ hexh y hyL ha), hg ▸ ((memH' x).mp hx).2⟩
      have toH' : ∀ x ∈ H, IsGroupRepresentative g w adm xs x → x ∈ H' := fun x hx h =>
        (memH' x).mpr ⟨hx, fun hgP => by
          obtain ⟨z, hz, haz, hgz⟩ := hP _ hgP
          exact (h.2.2 z (Lxs z hz) haz hgz).not_gt (hLH z hz x hx)⟩
      have hsplit : reps g w adm xs = reps g w adm L' ∪ reps g w adm H' := by
        ext y; simp only [Finset.mem_union, mem_reps]
        exact ⟨fun h => (hxsLH y h.1).imp (fun hyL => (repL y (admL' y hyL h.2.1)).mp h)
          fun hyH => (repH y (toH' y hyH h)).mp h,
          fun h => h.elim (fun h => (repL y h.1).mpr h) fun h => (repH y h.1).mpr h⟩
      have hdisj : Disjoint (reps g w adm L') (reps g w adm H') :=
        Finset.disjoint_left.mpr fun y h1 h2 =>
          hLnH y (L'L y (mem_reps.mp h1).1) (H'H y (mem_reps.mp h2).1)
      have hGL' : admissibleGroups g adm L' = P.toFinset := by
        ext c; rw [mem_admissibleGroups, List.mem_toFinset]
        exact ⟨fun ⟨x, hx, ha, hgx⟩ => hgx ▸ hexh x (L'L x hx) ha,
          fun hc => let ⟨x, hx, ha, hgx⟩ := hP c hc; ⟨x, admL' x hx ha, ha, hgx⟩⟩
      have hrepsL' : (reps g w adm L').card = P.length := by
        rw [card_reps hw, hGL', List.toFinset_card_of_nodup sc.nodup]
      have rankH : ∀ r ∈ H, rank g w adm xs r = P.length + rank g w adm H' r := fun r hr => by
        rw [rank, hsplit, Finset.filter_union, Finset.card_union_of_disjoint
          (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
          Finset.filter_true_of_mem fun y hy => hLH y (L'L y (mem_reps.mp hy).1) r hr,
          hrepsL', rank]
      have selc : ∀ c ∈ P, ∀ r, r ∈ (f c).selected ↔
          r ∈ L' ∧ g r = c ∧ IsGroupRepresentative g w adm xs r := fun c hc r => by
        rw [(IHc c hc).mem_selected r]
        have hiff := IsGroupRepresentative.iff_filter_group (g := g) (w := w) (adm := adm)
          (s := L') (q := (· = c)) (r := r)
        refine ⟨fun ⟨h, _⟩ => let ⟨hgr, hr⟩ := hiff.mp h; ⟨hr.1, hgr, (repL r hr.1).mpr hr⟩,
          fun ⟨hrL', hgr, hr⟩ => ?_⟩
        have hr' := hiff.mpr ⟨hgr, (repL r hrL').mp hr⟩
        exact ⟨hr', by rw [rank_eq_zero hw hr' (by simp [hgr])]; omega⟩
      have failc : ∀ c ∈ P, ∀ x ∈ (f c).failed, x ∈ L' ∧ g x = c ∧ ¬ adm x := fun c hc x hx => by
        have h := (IHc c hc).failed x hx
        have h' : x ∈ L' ∧ g x = c := by simpa only [List.mem_filter, decide_eq_true_eq] using h.1
        exact ⟨h'.1, h'.2, h.2⟩
      have memPf : ∀ (sel : QuotaSelection α → List α) r,
          r ∈ (P.map f).flatMap sel ↔ ∃ c ∈ P, r ∈ sel (f c) := fun sel r => by
        simp [List.mem_flatMap]
      have nodupPf : ∀ (sel : QuotaSelection α → List α),
          (∀ c ∈ P, (sel (f c)).Nodup ∧ ∀ x ∈ sel (f c), g x = c) →
          ((P.map f).flatMap sel).Nodup := fun sel h => by
        rw [List.flatMap_map]
        exact List.nodup_flatMap.mpr ⟨fun c hc => (h c hc).1,
          sc.nodup.pairwise_of_forall_ne fun a ha b hb hab x hxa hxb =>
            hab (((h a ha).2 x hxa).symm.trans ((h b hb).2 x hxb))⟩
      set SL := (P.map f).flatMap (·.selected)
      set X := (P.map f).flatMap (·.failed)
      have memSL : ∀ r, r ∈ SL ↔ r ∈ L' ∧ IsGroupRepresentative g w adm xs r := fun r => by
        rw [memPf]
        exact ⟨fun ⟨c, hc, h⟩ => let ⟨h1, _, h3⟩ := (selc c hc r).mp h; ⟨h1, h3⟩,
          fun ⟨h1, h2⟩ => let hgP := hexh r (L'L r h1) h2.2.1;
            ⟨g r, hgP, (selc _ hgP r).mpr ⟨h1, rfl, h2⟩⟩⟩
      have SLL : ∀ r ∈ SL, r ∈ L := fun r hr => L'L r ((memSL r).mp hr).1
      have nodupSL : SL.Nodup := nodupPf (·.selected) fun c hc =>
        ⟨(IHc c hc).nodup_selected, fun x hx => ((selc c hc x).mp hx).2.1⟩
      have hlenSL : SL.length = P.length := by
        rw [← List.toFinset_card_of_nodup nodupSL, ← hrepsL']
        refine congrArg Finset.card ?_
        ext r; rw [List.mem_toFinset, memSL, mem_reps]
        exact ⟨fun h => (repL r h.1).mp h.2, fun h => ⟨h.1, (repL r h.1).mpr h⟩⟩
      have Xsub : ∀ x ∈ X, x ∈ L' ∧ ¬ adm x := fun x hx =>
        let ⟨c, hc, h⟩ := (memPf _ x).mp hx; ⟨(failc c hc x h).1, (failc c hc x h).2.2⟩
      have selH : ∀ r ∈ rH.selected, r ∈ H' := fun r hr => ((IHH.mem_selected r).mp hr).1.1
      refine ⟨fun r => ?_, ?_, ?_, ?_, fun e he hef => ?_⟩
      · rw [List.mem_append, memSL, IHH.mem_selected r]
        refine ⟨fun h => h.elim
          (fun ⟨hr, hrep⟩ => ⟨hrep, by
            rw [rankL r hr]
            exact (Finset.card_le_card (Finset.filter_subset _ _)).trans_lt (hrepsL' ▸ hPk)⟩)
          (fun ⟨hrep, hrk⟩ => ⟨(repH r hrep.1).mpr hrep, by rw [rankH r (H'H r hrep.1)]; omega⟩),
          fun ⟨hrep, hrk⟩ => (hxsLH r hrep.1).imp (fun hrL => ⟨admL' r hrL hrep.2.1, hrep⟩)
            fun hrH => by
              rw [rankH r hrH] at hrk; exact ⟨(repH r (toH' r hrH hrep)).mp hrep, by omega⟩⟩
      · exact nodupSL.append IHH.nodup_selected fun a ha hb =>
          hLnH a (SLL a ha) (H'H a (selH a hb))
      · refine ((sc.sublist.nodup nodupL).append (nodupPf (·.failed) fun c hc =>
          ⟨(IHc c hc).nodup_failed, fun x hx => (failc c hc x hx).2.1⟩) fun a ha hb =>
            ((memL' a).mp (Xsub a hb).1).2 ha).append IHH.nodup_failed fun a ha hb =>
          hLnH a ((List.mem_append.mp ha).elim (hFL a) fun h => L'L a (Xsub a h).1)
            (H'H a (IHH.failed a hb).1)
      · exact List.forall_mem_append.mpr ⟨List.forall_mem_append.mpr
          ⟨fun z hz => ⟨Lxs z (hFL z hz), hF z hz⟩, fun z hz => ⟨L'xs z (Xsub z hz).1,
            (Xsub z hz).2⟩⟩, fun z hz => ⟨Hxs z (H'H z (IHH.failed z hz).1), (IHH.failed z hz).2⟩⟩
      · simp only [List.mem_append, not_or] at hef
        obtain ⟨⟨heF, heX⟩, heY⟩ := hef
        simp only [List.forall_mem_append]
        by_cases hgP : g e ∈ P
        · obtain ⟨x, hx, ha, hgx⟩ := hP _ hgP
          obtain ⟨r₀, hr₀, hgr₀, hle⟩ :=
            exists_isGroupRepresentative (g := g) (w := w) (Lxs x hx) ha
          refine ⟨⟨fun r hr hgr => ?_, fun r hr hgr =>
            (((memH' r).mp (selH r hr)).2 (hgr ▸ hgP)).elim⟩, fun h => absurd (hgr₀.trans hgx)
              (h.1 r₀ ((memSL r₀).mpr ⟨downL r₀ hr₀.1 hr₀.2.1 x hx hle, hr₀⟩))⟩
          exact (hxsLH e he).elim (fun heL =>
            let ⟨hrL', hrep⟩ := (memSL r).mp hr
            ((IHc _ hgP).guarantee e (List.mem_filter.mpr ⟨(memL' e).mpr ⟨heL, heF⟩, by simp⟩)
              fun h => heX ((memPf _ e).mpr ⟨_, hgP, h⟩)).1 r
                ((selc _ hgP r).mpr ⟨hrL', hgr, hrep⟩) hgr)
            fun heH => (hLH r (SLL r hr) e heH).le
        · have heH : e ∈ H := (hxsLH e he).resolve_left fun heL =>
            (sc.exhaust hPk e heL).elim hgP heF
          obtain ⟨IHa, IHb⟩ := IHH.guarantee e ((memH' e).mpr ⟨heH, hgP⟩) heY
          refine ⟨⟨fun r hr hgr => (hgP (hgr ▸ hexh r (SLL r hr) ((memSL r).mp hr).2.2.1)).elim,
            IHa⟩, fun h => let ⟨hlenH, hltH⟩ := IHb h.2;
              ⟨by rw [List.length_append, hlenSL, hlenH]; omega,
                fun r hr => hLH r (SLL r hr) e heH, hltH⟩⟩

/-! ## Main results -/

variable (g) {k : ℕ} {xs : List α}

private theorem quotaSelect_spec_oracleOf (hw : Function.Injective w) (hxs : xs.Nodup) :
    Spec (g := g) (w := w) (adm := adm) k xs
      ((quotaSelect g k xs).eval (CmpTestQuery.oracleOf w adm)) :=
  quotaSelect_spec hw _ (fun _ _ => rfl) (fun _ => rfl) _ k xs rfl hxs

/-- **Quota selection is correct**, a step in the proof of Theorem 4.1 of [KhannaPuttermanSong2026]
(the paper's Lemma 3.3, §3.2, p. 16). Against comparisons by an injective weight `w` and tests by
`adm`, `quotaSelect g k xs` selects exactly the representatives with fewer than `k` lighter
representatives: the `k` lightest representatives, or all of them if there are fewer than `k`. -/
theorem mem_selected_quotaSelect (hw : Function.Injective w) (hxs : xs.Nodup) (r : α) :
    r ∈ ((quotaSelect g k xs).eval (CmpTestQuery.oracleOf w adm)).selected ↔
      IsGroupRepresentative g w adm xs r ∧
        (xs.toFinset.filter fun y => IsGroupRepresentative g w adm xs y ∧ w y < w r).card < k := by
  rw [rank_eq]
  exact (quotaSelect_spec_oracleOf g hw hxs).mem_selected r

/-- Quota selection selects no item twice. -/
theorem nodup_selected_quotaSelect (hw : Function.Injective w) (hxs : xs.Nodup) :
    ((quotaSelect g k xs).eval (CmpTestQuery.oracleOf w adm)).selected.Nodup :=
  (quotaSelect_spec_oracleOf g hw hxs).nodup_selected

/-- Quota selection selects `min k c` items, where `c` is the number of groups with an admissible
item. -/
theorem length_selected_quotaSelect (hw : Function.Injective w) (hxs : xs.Nodup) :
    ((quotaSelect g k xs).eval (CmpTestQuery.oracleOf w adm)).selected.length =
      min k (admissibleGroups g adm xs).card :=
  (quotaSelect_spec_oracleOf g hw hxs).length_selected hw

/-- The items reported as failed are distinct inadmissible items of the input. -/
theorem failed_quotaSelect (hw : Function.Injective w) (hxs : xs.Nodup) :
    ((quotaSelect g k xs).eval (CmpTestQuery.oracleOf w adm)).failed.Nodup ∧
      ∀ x ∈ ((quotaSelect g k xs).eval (CmpTestQuery.oracleOf w adm)).failed, x ∈ xs ∧ ¬ adm x :=
  let h := quotaSelect_spec_oracleOf g hw hxs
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
  (quotaSelect_spec_oracleOf g hw hxs).guarantee e he hef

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
