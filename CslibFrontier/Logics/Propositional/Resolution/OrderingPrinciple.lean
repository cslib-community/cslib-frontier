/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.OrderingPrinciple
public import CslibFrontier.Logics.Propositional.Resolution.Proof
import CslibFrontier.Logics.Propositional.Resolution.SizeWidth
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Short DAG resolution refutations of the ordering principle (`GT_n` and `EGT_n`)

**Stålmarck's `O(n³)` resolution refutation** [Stålmarck][Stalmarck1996]: both the wide ordering
principle `GT_n` (`Cslib.Logic.PL.CNF.ordering`) and its `3`-CNF extension `EGT_n`
(`Cslib.Logic.PL.CNF.orderingExt`) admit cubic-size general (DAG-like) resolution refutations for
every `n ≥ 1`:

* `Cslib.Logic.PL.CNF.refutableInSize_ordering`: `(ordering n).RefutableInSize (n ^ 3)`;
* `Cslib.Logic.PL.CNF.refutableInSize_orderingExt_exact`:
  `(orderingExt n).RefutableInSize (n ^ 3 + 2 * n ^ 2 + 2 * n)`;
* `Cslib.Logic.PL.CNF.refutableInSize_orderingExt`:
  `(orderingExt n).RefutableInSize (5 * n ^ 3)`.

The refutation eliminates element `e = m` at level `m = n - 1, …, 1`. Suppose we have already
derived, for every `j ≤ m`, a clause `C(m + 1, j)` whose literals are all positive variables
`x_{i, j}` with `i ≤ m` and `i ≠ j` (asserting that `j` has a predecessor among `{0, …, m}`).
To derive `C(m, j)` for `j < m` when `x_{m, j} ∈ C(m + 1, j)`, we start from `C(m + 1, m)` and
resolve each literal `x_{i, m}` (`i < m`) with either asymmetry `¬x_{j, m} ∨ ¬x_{m, j}` (when
`i = j`) or transitivity `¬x_{i, m} ∨ ¬x_{m, j} ∨ x_{i, j}` (when `i ≠ j`), obtaining a clause
whose literals are `¬x_{m, j}` and positive literals `x_{i, j}` (`i < m, i ≠ j`). One final
resolution with `C(m + 1, j)` on `x_{m, j}` produces `C(m, j)` in at most `2 * m + 1` new lines.
At `m = 1`, the clause `C(1, 0)` has no allowed literals and is therefore the empty clause `[]`.

For `EGT_n`, unfolding each start/step/stop chain first derives `C(n, j)` in at most `2 * n + 3`
lines per element `j`, after which the exact same elimination runs unchanged.

## Main results

* `Cslib.Logic.PL.CNF.width_le_three_of_mem_orderingExt`: every clause of `EGT_n` has width at
  most `3`.
* `Cslib.Logic.PL.CNF.refutableInSizeAndWidth_ordering`: `GT_n` has a DAG resolution refutation of
  at most `n ^ 3` lines whose every clause has width at most
  `if n = 1 then 0 else if n = 2 then 2 else max 3 (n - 1)` for `n ≥ 1`.
* `Cslib.Logic.PL.CNF.refutableInSize_ordering`: `GT_n` has a DAG resolution refutation of at most
  `n ^ 3` lines for `n ≥ 1`.
* `Cslib.Logic.PL.CNF.refutableInSize_orderingExt_exact`,
  `Cslib.Logic.PL.CNF.refutableInSize_orderingExt`: `EGT_n` has a DAG resolution refutation of at
  most `n ^ 3 + 2 * n ^ 2 + 2 * n ≤ 5 * n ^ 3` lines for `n ≥ 1`.

## References

* [B. Krishnamurthy, *Short proofs for tricky formulas*][Krishnamurthy1985]
* [G. Stålmarck, *Short resolution proofs for a sequence of tricky formulas*][Stalmarck1996]
* [M. L. Bonet, N. Galesi, *Optimality of size-width tradeoffs for resolution*][BonetGalesi2001]
-/

public section

namespace Cslib.Logic.PL

namespace CNF

variable {n : ℕ}

/-- Every clause of `EGT_n` has width at most `3`. -/
theorem width_le_three_of_mem_orderingExt {c : Clause (OrdExtVar n)} (hc : c ∈ orderingExt n) :
    c.width ≤ 3 :=
  (List.toFinset_card_le c).trans (length_le_three_of_mem_orderingExt hc)

/-! ### Generic Stålmarck elimination -/

section Stalmarck

variable {V : Type*} [DecidableEq V] {φ : CNF V}

/-- A clause asserting that `j` has a predecessor among `{0, …, m - 1}`: every literal is positive
of the form `(rel i j, true)` with `i < m` and `i ≠ j`. -/
private def IsPredClause (rel : Fin n → Fin n → V) (m : ℕ) (j : Fin n) (c : Clause V) : Prop :=
  ∀ l ∈ c, ∃ i : Fin n, i.val < m ∧ i ≠ j ∧ l = (rel i j, true)

/-- Intermediate invariant during the inner elimination loop for fixed `e = ⟨m, hm⟩` and `j < m`
after eliminating `(rel j e, true)` by asymmetry: every literal of `d` is `(rel e j, false)`,
a positive predecessor `(rel i j, true)` with `i < r ∧ i ≠ j`, or a remaining literal
`(rel i e, true)` with `r ≤ i < m ∧ i ≠ j`. -/
private def IsElimClause (rel : Fin n → Fin n → V) (m r : ℕ) (e j : Fin n)
    (d : Clause V) : Prop :=
  ∀ l ∈ d,
    l = (rel e j, false) ∨
    (∃ i : Fin n, i.val < r ∧ i ≠ j ∧ l = (rel i j, true)) ∨
    (∃ i : Fin n, r ≤ i.val ∧ i.val < m ∧ i ≠ j ∧ l = (rel i e, true))

private theorem card_filter_lt_erase_le {m : ℕ} (j : Fin n) (hjm : j.val < m) :
    (Finset.univ.filter (fun i : Fin n => i.val < m ∧ i ≠ j)).card + 1 ≤ m := by
  let S : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => i.val < m)
  have hjS : j ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ j, hjm⟩
  have heq : Finset.univ.filter (fun i : Fin n => i.val < m ∧ i ≠ j) = S.erase j := by
    ext i
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_comm]
  rw [heq, Finset.card_erase_add_one hjS]
  let toFinM : {i : Fin n // i ∈ S} → Fin m :=
    fun x => ⟨x.val.val, (Finset.mem_filter.1 x.property).2⟩
  have hinj : Function.Injective toFinM := fun x y h =>
    Subtype.ext (Fin.ext (by simpa only [toFinM] using congrArg Fin.val h))
  simpa only [Fintype.card_coe, Fintype.card_fin] using Fintype.card_le_of_injective toFinM hinj

/-- Every clause satisfying `IsElimClause rel m r ⟨m, hm⟩ j` has width at most `max 3 (n - 1)`. -/
private theorem width_le_of_isElimClause {rel : Fin n → Fin n → V} {m r : ℕ}
    (hm : m < n) {j : Fin n} (hjm : j.val < m) (hr : r ≤ m) {d : Clause V}
    (hd : IsElimClause rel m r ⟨m, hm⟩ j d) : d.width ≤ max 3 (n - 1) := by
  let e : Fin n := ⟨m, hm⟩
  let U := Finset.univ.filter (fun i : Fin n => i.val < m ∧ i ≠ j)
  let f : Fin n → Literal V := fun i => if i.val < r then (rel i j, true) else (rel i e, true)
  let S : Finset (Literal V) := insert (rel e j, false) (U.image f)
  have hsub : d.toFinset ⊆ S := fun l hl => by
    rcases hd l (List.mem_toFinset.1 hl) with rfl | ⟨i, hir, hij, rfl⟩ | ⟨i, hri, him, hij, rfl⟩
    · exact Finset.mem_insert_self _ _
    · have hiU : i ∈ U := Finset.mem_filter.2 ⟨Finset.mem_univ i, by omega, hij⟩
      exact Finset.mem_insert_of_mem
        (by simpa only [f, hir, ↓reduceIte] using Finset.mem_image_of_mem f hiU)
    · have hiU : i ∈ U := Finset.mem_filter.2 ⟨Finset.mem_univ i, him, hij⟩
      have hnot : ¬ i.val < r := by omega
      exact Finset.mem_insert_of_mem
        (by simpa only [f, hnot, ↓reduceIte] using Finset.mem_image_of_mem f hiU)
  exact ((Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)).trans
    ((Nat.add_le_add_right Finset.card_image_le 1).trans
      ((card_filter_lt_erase_le j hjm).trans ((by omega : m ≤ n - 1).trans (le_max_right 3 _))))

/-- First step of eliminating `e = ⟨m, hm⟩` for `j < m`: resolves away `(rel j e, true)` with the
asymmetry axiom `[(rel j e, false), (rel e j, false)]` first, keeping width `≤ max 3 (n - 1)`. -/
private theorem elim_asym {rel : Fin n → Fin n → V}
    (hasym : ∀ i j : Fin n, i < j → [(rel i j, false), (rel j i, false)] ∈ φ)
    {ls : List (Clause V)} (hls : φ.IsProof ls)
    {m : ℕ} (hm : m < n) {j : Fin n} (hjm : j.val < m)
    {ce : Clause V} (hce_mem : ce ∈ ls) (hce : IsPredClause rel (m + 1) ⟨m, hm⟩ ce) :
    ∃ ext₀ : List (Clause V),
      φ.IsProof (ext₀ ++ ls) ∧ ext₀.length ≤ 2 ∧
      (∀ c ∈ ext₀, c.width ≤ max 3 (n - 1)) ∧
      ∃ d₀ ∈ ext₀ ++ ls, IsElimClause rel m 0 ⟨m, hm⟩ j d₀ := by
  let e : Fin n := ⟨m, hm⟩
  by_cases hje : (rel j e, true) ∈ ce
  · let ax := [(rel j e, false), (rel e j, false)]
    have hax : ax ∈ φ := hasym j e hjm
    let d₀ := ce.resolvent ax (rel j e)
    have hd₀ : IsElimClause rel m 0 e j d₀ := fun l hl => by
      rcases Clause.mem_resolvent.1 hl with ⟨hlce, hne⟩ | ⟨hlax, hne⟩
      · obtain ⟨i, him1, hie, rfl⟩ := hce l hlce
        have him : i.val < m := by have : i.val ≠ m := fun h => hie (Fin.ext h); omega
        exact Or.inr (Or.inr ⟨i, Nat.zero_le _, him, fun h => hne (by rw [h]), rfl⟩)
      · simp only [ax, List.mem_cons, List.not_mem_nil, or_false] at hlax
        rcases hlax with rfl | rfl
        · exact absurd rfl hne
        · exact Or.inl rfl
    have hd₀_w : d₀.width ≤ max 3 (n - 1) := width_le_of_isElimClause hm hjm (Nat.zero_le m) hd₀
    refine ⟨[d₀, ax],
      (hls.mem hax).resolvent (rel j e) (List.mem_cons_of_mem _ hce_mem) List.mem_cons_self
        hje List.mem_cons_self,
      le_rfl, fun c hc => ?_, d₀, List.mem_cons_self, hd₀⟩
    rcases List.mem_cons.1 hc with rfl | hc
    · exact hd₀_w
    · rw [List.mem_singleton.1 hc]
      exact ((List.toFinset_card_le _).trans (by simp [ax])).trans
        ((show 2 ≤ 3 by decide).trans (le_max_left 3 (n - 1)))
  · refine ⟨[], hls, Nat.zero_le _, by simp, ce, hce_mem, fun l hl => ?_⟩
    obtain ⟨i, him1, hie, rfl⟩ := hce l hl
    have him : i.val < m := by have : i.val ≠ m := fun h => hie (Fin.ext h); omega
    exact Or.inr (Or.inr ⟨i, Nat.zero_le _, him, fun h => hje (h ▸ hl), rfl⟩)

/-- Single transitivity resolution step of `elim_trans_loop`: resolves `(rel i e, true)` out of `d`
against `[(rel i e, false), (rel e j, false), (rel i j, true)]`, advancing `r → r + 1` in `2` lines
within width `max 3 (n - 1)`. -/
private theorem elim_trans_step {rel : Fin n → Fin n → V}
    {ls ext : List (Clause V)} (hproof : φ.IsProof (ext ++ ls))
    (hw_ext : ∀ c ∈ ext, c.width ≤ max 3 (n - 1))
    {m r : ℕ} (hm : m < n) (hr : r < m) {j : Fin n} (hjm : j.val < m)
    {i : Fin n} (hi : i.val = r) (hij : i ≠ j)
    {d : Clause V} (hd_mem : d ∈ ext ++ ls) (hd : IsElimClause rel m r ⟨m, hm⟩ j d)
    (hmem : (rel i ⟨m, hm⟩, true) ∈ d)
    (hax : [(rel i ⟨m, hm⟩, false), (rel ⟨m, hm⟩ j, false), (rel i j, true)] ∈ φ) :
    ∃ ext' : List (Clause V),
      φ.IsProof (ext' ++ ls) ∧ ext'.length = ext.length + 2 ∧
      (∀ c ∈ ext', c.width ≤ max 3 (n - 1)) ∧
      ∃ d' ∈ ext' ++ ls, IsElimClause rel m (r + 1) ⟨m, hm⟩ j d' := by
  let e : Fin n := ⟨m, hm⟩
  let ax := [(rel i e, false), (rel e j, false), (rel i j, true)]
  let d' := d.resolvent ax (rel i e)
  have hd' : IsElimClause rel m (r + 1) e j d' := fun l hl => by
    rcases Clause.mem_resolvent.1 hl with ⟨hld, hne⟩ | ⟨hlax, hne⟩
    · rcases hd l hld with rfl | ⟨i', hir', hi'j, rfl⟩ | ⟨i', hri', him', hi'j, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl ⟨i', by omega, hi'j, rfl⟩)
      · have hi'ne : i'.val ≠ r := fun heq =>
          hne (by rw [show i' = i from Fin.ext (heq.trans hi.symm)])
        exact Or.inr (Or.inr ⟨i', by omega, him', hi'j, rfl⟩)
    · simp only [ax, List.mem_cons, List.not_mem_nil, or_false] at hlax
      rcases hlax with rfl | rfl | rfl
      · exact absurd rfl hne
      · exact Or.inl rfl
      · exact Or.inr (Or.inl ⟨i, by omega, hij, rfl⟩)
  have hd'_w : d'.width ≤ max 3 (n - 1) := width_le_of_isElimClause hm hjm hr hd'
  refine ⟨d' :: ax :: ext,
    (hproof.mem hax).resolvent (rel i e) (List.mem_cons_of_mem _ hd_mem) List.mem_cons_self
      hmem List.mem_cons_self,
    by simp only [List.length_cons], fun c hc => ?_, d', List.mem_cons_self, hd'⟩
  rcases List.mem_cons.1 hc with rfl | hc
  · exact hd'_w
  · rcases List.mem_cons.1 hc with rfl | hc
    · exact ((List.toFinset_card_le _).trans (by simp [ax])).trans (le_max_left 3 (n - 1))
    · exact hw_ext c hc

/-- Inner transitivity loop over `r ≤ m`: starting from `d₀` (`IsElimClause rel m 0 ⟨m, hm⟩ j d₀`),
resolves away every remaining `(rel i e, true)` (`i < r, i ≠ j`) in at most
`2 * (r - if j.val < r then 1 else 0)` lines, keeping every added clause within width
`max 3 (n - 1)`. -/
private theorem elim_trans_loop {rel : Fin n → Fin n → V}
    (htrans : ∀ i j k : Fin n, i ≠ j → j ≠ k → i ≠ k →
      [(rel i j, false), (rel j k, false), (rel i k, true)] ∈ φ)
    {ls : List (Clause V)} (hls : φ.IsProof ls)
    {m : ℕ} (hm : m < n) {j : Fin n} (hjm : j.val < m)
    {d₀ : Clause V} (hd₀_mem : d₀ ∈ ls) (hd₀ : IsElimClause rel m 0 ⟨m, hm⟩ j d₀) :
    ∀ r ≤ m, ∃ ext : List (Clause V),
      φ.IsProof (ext ++ ls) ∧
      ext.length ≤ 2 * (r - if j.val < r then 1 else 0) ∧
      (∀ c ∈ ext, c.width ≤ max 3 (n - 1)) ∧
      ∃ d ∈ ext ++ ls, IsElimClause rel m r ⟨m, hm⟩ j d := by
  let e : Fin n := ⟨m, hm⟩
  intro r hr
  induction r with
  | zero => exact ⟨[], hls, Nat.zero_le _, by simp, d₀, hd₀_mem, hd₀⟩
  | succ r ih =>
    obtain ⟨ext, hproof, hlen, hw, d, hd_mem, hd⟩ := ih (by omega)
    let i₀ : Fin n := ⟨r, by omega⟩
    by_cases hij₀ : i₀ = j
    · have hj_eq_r : j.val = r := by simpa only [i₀] using (congrArg Fin.val hij₀).symm
      refine ⟨ext, hproof, ?_, hw, d, hd_mem, fun l hl => ?_⟩
      · simp only [show ¬ j.val < r by omega, show j.val < r + 1 by omega, ↓reduceIte] at hlen ⊢
        omega
      · rcases hd l hl with rfl | ⟨i, hir, hij, rfl⟩ | ⟨i, hri, him, hij, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl ⟨i, by omega, hij, rfl⟩)
        · have hir_ne : i.val ≠ r := fun heq => hij (Fin.ext (heq.trans hj_eq_r.symm))
          exact Or.inr (Or.inr ⟨i, by omega, him, hij, rfl⟩)
    · have hj_ne_r : j.val ≠ r := fun heq => hij₀ (Fin.ext heq.symm)
      have hif_eq : (if j.val < r + 1 then 1 else 0) = (if j.val < r then 1 else 0) := by
        by_cases hjr : j.val < r
        · simp only [hjr, show j.val < r + 1 by omega, ↓reduceIte]
        · simp only [hjr, show ¬ j.val < r + 1 by omega, ↓reduceIte]
      by_cases hmem : (rel i₀ e, true) ∈ d
      · have hie : i₀ ≠ e := fun h => by
          have := congrArg Fin.val h; dsimp only [i₀, e] at this; omega
        have hej : e ≠ j := fun h => by
          have := congrArg Fin.val h; dsimp only [e] at this; omega
        obtain ⟨ext', hproof', hlen', hw', d', hd'_mem, hd'⟩ :=
          elim_trans_step hproof hw hm (Nat.lt_of_succ_le hr) hjm rfl hij₀ hd_mem hd hmem
            (htrans i₀ e j hie hej hij₀)
        refine ⟨ext', hproof', ?_, hw', d', hd'_mem, hd'⟩
        rw [hlen', hif_eq]
        by_cases hjr : j.val < r <;> simp only [hjr, ↓reduceIte] at hlen ⊢ <;> omega
      · refine ⟨ext, hproof, ?_, hw, d, hd_mem, fun l hl => ?_⟩
        · rw [hif_eq]
          by_cases hjr : j.val < r <;> simp only [hjr, ↓reduceIte] at hlen ⊢ <;> omega
        rcases hd l hl with rfl | ⟨i, hir, hij, rfl⟩ | ⟨i, hri, him, hij, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl ⟨i, by omega, hij, rfl⟩)
        · have hir_ne : i.val ≠ r := fun heq => hmem (by rwa [← show i = i₀ from Fin.ext heq])
          exact Or.inr (Or.inr ⟨i, by omega, him, hij, rfl⟩)

/-- Eliminates element `e = ⟨m, hm⟩` from `C(m + 1, j)` for a single `j < m` in at most
`2 * m + 1` lines, with every added clause of width at most `max 3 (n - 1)`. -/
private theorem elim_one_elem {rel : Fin n → Fin n → V}
    (hasym : ∀ i j : Fin n, i < j → [(rel i j, false), (rel j i, false)] ∈ φ)
    (htrans : ∀ i j k : Fin n, i ≠ j → j ≠ k → i ≠ k →
      [(rel i j, false), (rel j k, false), (rel i k, true)] ∈ φ)
    {ls : List (Clause V)} (hls : φ.IsProof ls)
    {m : ℕ} (hm : m < n) {j : Fin n} (hjm : j.val < m)
    {ce cj : Clause V} (hce_mem : ce ∈ ls) (hce : IsPredClause rel (m + 1) ⟨m, hm⟩ ce)
    (hcj_mem : cj ∈ ls) (hcj : IsPredClause rel (m + 1) j cj) :
    ∃ ext : List (Clause V),
      φ.IsProof (ext ++ ls) ∧ ext.length ≤ 2 * m + 1 ∧
      (∀ c ∈ ext, c.width ≤ max 3 (n - 1)) ∧
      ∃ c ∈ ext ++ ls, IsPredClause rel m j c := by
  set e : Fin n := ⟨m, hm⟩
  by_cases hej : (rel e j, true) ∈ cj
  · obtain ⟨ext₀, hp₀, hlen₀, hw₀, d₀, hd₀_mem, hd₀⟩ :=
      elim_asym hasym hls hm hjm hce_mem hce
    obtain ⟨ext₁, hp₁, hlen₁, hw₁, d, hd_mem, hd⟩ :=
      elim_trans_loop htrans hp₀ hm hjm hd₀_mem hd₀ m le_rfl
    simp only [hjm, ↓reduceIte] at hlen₁
    by_cases hdneg : (rel e j, false) ∈ d
    · let c' := cj.resolvent d (rel e j)
      have hcj_mem' : cj ∈ ext₁ ++ (ext₀ ++ ls) :=
        List.mem_append_right _ (List.mem_append_right _ hcj_mem)
      have hc' : IsPredClause rel m j c' := fun l hl => by
        rcases Clause.mem_resolvent.1 hl with ⟨hlj, hne⟩ | ⟨hld, hne⟩
        · obtain ⟨i, him, hij, rfl⟩ := hcj l hlj
          have him' : i.val < m := by
            have : i.val ≠ m := fun heq => hne (by simp [show i = e from Fin.ext heq])
            omega
          exact ⟨i, him', hij, rfl⟩
        · rcases hd l hld with rfl | hpred | ⟨i, hir, him', -⟩
          · exact absurd rfl hne
          · exact hpred
          · omega
      have hc'_w : c'.width ≤ max 3 (n - 1) :=
        width_le_of_isElimClause hm hjm le_rfl fun l hl => Or.inr (Or.inl (hc' l hl))
      refine ⟨c' :: (ext₁ ++ ext₀),
        by simpa only [List.append_assoc, List.cons_append] using
          hp₁.resolvent (rel e j) hcj_mem' hd_mem hej hdneg,
        ?_,
        fun c hc => (List.mem_cons.1 hc).elim (· ▸ hc'_w) fun hc' =>
          (List.mem_append.1 hc').elim (hw₁ c) (hw₀ c),
        c', List.mem_cons_self, hc'⟩
      simp only [List.length_cons, List.length_append]
      omega
    · refine ⟨ext₁ ++ ext₀, by simpa only [List.append_assoc] using hp₁,
        ?_,
        fun c hc => (List.mem_append.1 hc).elim (hw₁ c) (hw₀ c),
        d, by simpa only [List.append_assoc] using hd_mem, fun l hl => ?_⟩
      · rw [List.length_append]
        omega
      rcases hd l hl with rfl | hpred | ⟨i, hir, him', -⟩
      · exact absurd hl hdneg
      · exact hpred
      · omega
  · refine ⟨[], hls, by simp, by simp, cj, hcj_mem, fun l hl => ?_⟩
    obtain ⟨i, him, hij, rfl⟩ := hcj l hl
    have him' : i.val < m := by
      have : i.val ≠ m := fun heq => hej (by simpa [show i = e from Fin.ext heq] using hl)
      omega
    exact ⟨i, him', hij, rfl⟩

/-- Eliminates element `e = ⟨m, hm⟩` across all `j < m` in at most `m * (2 * m + 1)` lines,
keeping every added clause within width `max 3 (n - 1)`. -/
private theorem elim_level {rel : Fin n → Fin n → V}
    (hasym : ∀ i j : Fin n, i < j → [(rel i j, false), (rel j i, false)] ∈ φ)
    (htrans : ∀ i j k : Fin n, i ≠ j → j ≠ k → i ≠ k →
      [(rel i j, false), (rel j k, false), (rel i k, true)] ∈ φ)
    {ls : List (Clause V)} (hls : φ.IsProof ls)
    {m : ℕ} (hm : m < n)
    (hprev : ∀ j : Fin n, j.val ≤ m → ∃ c ∈ ls, IsPredClause rel (m + 1) j c) :
    ∃ ext : List (Clause V),
      φ.IsProof (ext ++ ls) ∧ ext.length ≤ m * (2 * m + 1) ∧
      (∀ c ∈ ext, c.width ≤ max 3 (n - 1)) ∧
      ∀ j : Fin n, j.val < m → ∃ c ∈ ext ++ ls, IsPredClause rel m j c := by
  obtain ⟨ce, hce_mem, hce⟩ := hprev ⟨m, hm⟩ le_rfl
  suffices ∀ r ≤ m, ∃ ext : List (Clause V),
      φ.IsProof (ext ++ ls) ∧ ext.length ≤ r * (2 * m + 1) ∧
      (∀ c ∈ ext, c.width ≤ max 3 (n - 1)) ∧
      ∀ j : Fin n, j.val < r → ∃ c ∈ ext ++ ls, IsPredClause rel m j c from
    this m le_rfl
  intro r hr
  induction r with
  | zero => exact ⟨[], hls, by simp, by simp, fun j hj => by omega⟩
  | succ r ih =>
    obtain ⟨ext₁, hproof₁, hlen₁, hw₁, hcov₁⟩ := ih (by omega)
    let j₀ : Fin n := ⟨r, by omega⟩
    obtain ⟨cj, hcj_mem, hcj⟩ := hprev j₀ (by dsimp [j₀]; omega)
    obtain ⟨ext₂, hproof₂, hlen₂, hw₂, c', hc'_mem, hc'⟩ :=
      elim_one_elem hasym htrans hproof₁ hm (by dsimp [j₀]; omega)
        (List.mem_append_right _ hce_mem) hce (List.mem_append_right _ hcj_mem) hcj
    refine ⟨ext₂ ++ ext₁, by simpa [List.append_assoc] using hproof₂,
      ?_,
      fun c hc => (List.mem_append.1 hc).elim (hw₂ c) (hw₁ c), fun j hj => ?_⟩
    · rw [List.length_append, Nat.succ_mul]
      omega
    by_cases hjr : j.val < r
    · obtain ⟨c, hc_mem, hc⟩ := hcov₁ j hjr
      exact ⟨c, by simpa [List.append_assoc] using List.mem_append_right ext₂ hc_mem, hc⟩
    · have hjeq : j = j₀ := Fin.ext (by dsimp [j₀]; omega)
      exact ⟨c', by simpa [List.append_assoc] using hc'_mem, hjeq ▸ hc'⟩

/-- Cumulative line-count budget `∑_{m=1}^{k} m * (2 * m + 1)` of Stålmarck's elimination. -/
private def elimCost : ℕ → ℕ
  | 0 => 0
  | k + 1 => (k + 1) * (2 * (k + 1) + 1) + elimCost k

/-- Exact cubic bound `elimCost k + (k + 1) ≤ (k + 1) ^ 3`. -/
private theorem elimCost_add_le_cube (k : ℕ) : elimCost k + (k + 1) ≤ (k + 1) ^ 3 := by
  induction k with
  | zero => simp [elimCost]
  | succ k ih =>
    simp only [elimCost]
    nlinarith

/-- Eliminating from level `k + 1` down to level `1` derives the empty clause in at most
`elimCost k` lines, with every added clause of width at most `max 3 (n - 1)`. -/
private theorem elim_down {rel : Fin n → Fin n → V}
    (hasym : ∀ i j : Fin n, i < j → [(rel i j, false), (rel j i, false)] ∈ φ)
    (htrans : ∀ i j k : Fin n, i ≠ j → j ≠ k → i ≠ k →
      [(rel i j, false), (rel j k, false), (rel i k, true)] ∈ φ) :
    ∀ k : ℕ, k + 1 ≤ n → ∀ {ls : List (Clause V)}, φ.IsProof ls →
      (∀ j : Fin n, j.val < k + 1 → ∃ c ∈ ls, IsPredClause rel (k + 1) j c) →
      ∃ ext : List (Clause V),
        φ.IsProof (ext ++ ls) ∧ [] ∈ ext ++ ls ∧ ext.length ≤ elimCost k ∧
        ∀ c ∈ ext, c.width ≤ max 3 (n - 1) := by
  intro k
  induction k with
  | zero =>
    intro hkn ls hls hprev
    obtain ⟨c, hc_mem, hc⟩ := hprev ⟨0, hkn⟩ (by simp)
    have hnil : c = [] := List.eq_nil_iff_forall_not_mem.2 fun l hl => by
      obtain ⟨i, hi1, hi0, -⟩ := hc l hl
      exact hi0 (Fin.ext (by dsimp only; omega))
    exact ⟨[], hls, hnil ▸ hc_mem, by simp [elimCost], by simp⟩
  | succ k ih =>
    intro hkn ls hls hprev
    have hm : k + 1 < n := by omega
    obtain ⟨ext₁, hproof₁, hlen₁, hw₁, hcov₁⟩ :=
      elim_level hasym htrans hls hm (fun j hj => hprev j (by omega))
    obtain ⟨ext₂, hproof₂, hnil₂, hlen₂, hw₂⟩ := ih (by omega) hproof₁ hcov₁
    refine ⟨ext₂ ++ ext₁, by simpa [List.append_assoc] using hproof₂,
      by simpa [List.append_assoc] using hnil₂, ?_,
      fun c hc => (List.mem_append.1 hc).elim (hw₂ c) (hw₁ c)⟩
    rw [List.length_append, elimCost]
    omega

end Stalmarck

/-! ### Stålmarck's `O(n³)` DAG resolution refutation of `GT_n` -/

private theorem ordering_refute_two :
    ∃ ls : List (Clause (Fin 2 × Fin 2)),
      (ordering 2).IsProof ls ∧ [] ∈ ls ∧ ls.length ≤ 2 ^ 3 ∧ ∀ c ∈ ls, c.width ≤ 2 := by
  let c0 := orderingNoMinClause 2 0
  let c1 := orderingNoMinClause 2 1
  let ax := orderingAsymClause (0 : Fin 2) 1
  have hc0 : c0 ∈ ordering 2 := mem_ordering.2 (Or.inl ⟨0, rfl⟩)
  have hc1 : c1 ∈ ordering 2 := mem_ordering.2 (Or.inl ⟨1, rfl⟩)
  have hax : ax ∈ ordering 2 := mem_ordering.2 (Or.inr (Or.inl ⟨0, 1, by decide, rfl⟩))
  let r1 := c1.resolvent ax (0, 1)
  let r2 := c0.resolvent r1 (1, 0)
  have hr1_eq : r1 = [((1, 0), false)] := rfl
  have hr2_eq : r2 = [] := rfl
  have hp2 : (ordering 2).IsProof [r1, ax, c1, c0] :=
    (((IsProof.nil.mem hc0).mem hc1).mem hax).resolvent (0, 1)
      (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
      List.mem_cons_self List.mem_cons_self
  have hp3 : (ordering 2).IsProof [r2, r1, ax, c1, c0] :=
    hp2.resolvent (1, 0)
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
      List.mem_cons_self List.mem_cons_self (by rw [hr1_eq]; exact List.mem_cons_self)
  refine ⟨[r2, r1, ax, c1, c0], hp3, hr2_eq ▸ List.mem_cons_self, by decide, fun c hc => ?_⟩
  rcases List.mem_cons.1 hc with rfl | hc
  · rw [hr2_eq, Clause.width_nil]; exact Nat.zero_le 2
  · rcases List.mem_cons.1 hc with rfl | hc
    · exact (List.toFinset_card_le _).trans (by rw [hr1_eq]; decide)
    · rcases List.mem_cons.1 hc with rfl | hc
      · exact (List.toFinset_card_le _).trans (by decide)
      · rcases List.mem_cons.1 hc with rfl | hc
        · exact (List.toFinset_card_le _).trans (by decide)
        · rw [List.mem_singleton.1 hc]
          exact (List.toFinset_card_le _).trans (by decide)

/-- **Stålmarck's theorem for `GT_n` with exact width tracking** [Stålmarck][Stalmarck1996]: for
every `n ≥ 1`, the wide ordering principle `ordering n` has a general (DAG-like) resolution
refutation of at most `n ^ 3` lines whose every clause has width at most
`if n = 1 then 0 else if n = 2 then 2 else max 3 (n - 1)`. -/
theorem refutableInSizeAndWidth_ordering (hn : 1 ≤ n) :
    ∃ ls : List (Clause (Fin n × Fin n)),
      (ordering n).IsProof ls ∧ [] ∈ ls ∧ ls.length ≤ n ^ 3 ∧
      ∀ c ∈ ls, c.width ≤ (if n = 1 then 0 else if n = 2 then 2 else max 3 (n - 1)) := by
  rcases eq_or_ne n 1 with rfl | hn1
  · have hnil : ([] : Clause (Fin 1 × Fin 1)) ∈ ordering 1 := mem_ordering.2 (Or.inl ⟨0, rfl⟩)
    exact ⟨[[]], IsProof.nil.mem hnil, List.mem_cons_self, by decide, fun c hc => by
      rw [List.mem_singleton.1 hc]; simp⟩
  · rcases eq_or_ne n 2 with rfl | hn2
    · simpa only [show (2 : ℕ) ≠ 1 by decide, ↓reduceIte] using ordering_refute_two
    · simp only [hn1, hn2, ↓reduceIte]
      let init : List (Clause (Fin n × Fin n)) := (List.finRange n).map (orderingNoMinClause n)
      have hinit_proof : (ordering n).IsProof init :=
        IsProof.of_forall_mem fun c hc => by
          obtain ⟨j, -, rfl⟩ := List.mem_map.1 hc
          exact mem_ordering.2 (.inl ⟨j, rfl⟩)
      have hinit_w : ∀ c ∈ init, c.width ≤ max 3 (n - 1) := fun c hc => by
        obtain ⟨j, -, rfl⟩ := List.mem_map.1 hc
        let S : Finset (Literal (Fin n × Fin n)) :=
          (Finset.univ.erase j).image (fun i => ((i, j), true))
        have hsub : (orderingNoMinClause n j).toFinset ⊆ S := fun l hl => by
          simp only [List.mem_toFinset, orderingNoMinClause, List.mem_map, List.mem_filter,
            List.mem_finRange, true_and, decide_eq_true_eq] at hl
          obtain ⟨i, hij, rfl⟩ := hl
          exact Finset.mem_image_of_mem _ (Finset.mem_erase.2 ⟨hij, Finset.mem_univ i⟩)
        refine ((Finset.card_le_card hsub).trans ?_).trans (le_max_right 3 (n - 1))
        exact Finset.card_image_le.trans_eq (by
          rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin])
      have hcov : ∀ j : Fin n, j.val < (n - 1) + 1 →
          ∃ c ∈ init, IsPredClause (fun i j => (i, j)) ((n - 1) + 1) j c := fun j _ =>
        ⟨orderingNoMinClause n j, List.mem_map.2 ⟨j, List.mem_finRange j, rfl⟩, fun l hl => by
          simp only [orderingNoMinClause, List.mem_map, List.mem_filter, List.mem_finRange,
            true_and, decide_eq_true_eq] at hl
          obtain ⟨i, hij, rfl⟩ := hl
          exact ⟨i, by omega, hij, rfl⟩⟩
      have hkn : (n - 1) + 1 = n := by omega
      obtain ⟨ext, hproof, hnil, hlen, hw_ext⟩ := elim_down (rel := fun i j => (i, j))
        (fun i j hij => mem_ordering.2 (.inr (.inl ⟨i, j, hij, rfl⟩)))
        (fun i j k hij hjk hik => mem_ordering.2 (.inr (.inr ⟨i, j, k, hij, hjk, hik, rfl⟩)))
        (n - 1) (by omega) hinit_proof hcov
      refine ⟨ext ++ init, hproof, hnil, ?_,
        fun c hc => (List.mem_append.1 hc).elim (hw_ext c) (hinit_w c)⟩
      have hcube := elimCost_add_le_cube (n - 1)
      have hinit_len : init.length = n := by simp [init]
      rw [List.length_append, hinit_len]
      rw [hkn] at hcube
      omega

/-- **Stålmarck's theorem for `GT_n`** [Stålmarck][Stalmarck1996]: for every `n ≥ 1`, the wide
ordering principle `ordering n` has a general (DAG-like) resolution refutation of at most `n ^ 3`
lines. -/
theorem refutableInSize_ordering (hn : 1 ≤ n) : (ordering n).RefutableInSize (n ^ 3) := by
  obtain ⟨ls, hp, hnil, hlen, -⟩ := refutableInSizeAndWidth_ordering hn
  exact ⟨ls, hp, hnil, hlen⟩

/-! ### Stålmarck's `O(n³)` DAG resolution refutation of `EGT_n` -/

/-- Unfolding the start/step/stop chain for a single element `j : Fin n` derives a predecessor
clause `IsPredClause (fun i j => .inl (i, j)) n j c` from `EGT_n` in at most `2 * n + 3` lines. -/
private theorem unfold_chain_one (n : ℕ) (j : Fin n) :
    ∃ ls : List (Clause (OrdExtVar n)),
      (orderingExt n).IsProof ls ∧ ls.length ≤ 2 * n + 3 ∧
      ∃ c ∈ ls, IsPredClause (fun i j => .inl (i, j)) n j c := by
  have hloop : ∀ r (hr : r ≤ n), ∃ ls : List (Clause (OrdExtVar n)),
      (orderingExt n).IsProof ls ∧ ls.length ≤ 2 * r + 1 ∧
      ∃ c ∈ ls, ∀ l ∈ c,
        l = (.inr (j, ⟨r, Nat.lt_succ_of_le hr⟩), true) ∨
        (∃ i : Fin n, i.val < r ∧ i ≠ j ∧ l = (.inl (i, j), true)) := by
    intro r hr
    induction r with
    | zero =>
      refine ⟨[ordExtStartClause n j],
        IsProof.nil.mem (mem_orderingExt.2 (.inl ⟨j, rfl⟩)), by simp,
        ordExtStartClause n j, List.mem_cons_self, fun l hl => ?_⟩
      simp only [ordExtStartClause, List.mem_singleton] at hl
      exact Or.inl hl
    | succ r ih =>
      obtain ⟨ls, hproof, hlen, c, hc_mem, hc⟩ := ih (by omega)
      let k : Fin n := ⟨r, by omega⟩
      have hcast : k.castSucc = ⟨r, by omega⟩ := Fin.ext rfl
      have hsucc : k.succ = ⟨r + 1, by omega⟩ := Fin.ext rfl
      by_cases hmem : (.inr (j, k.castSucc), true) ∈ c
      · let ax := ordExtStepClause j k
        have hax : ax ∈ orderingExt n := mem_orderingExt.2 (.inr (.inr (.inl ⟨j, k, rfl⟩)))
        have hproof1 : (orderingExt n).IsProof (ax :: ls) := hproof.mem hax
        have hv2 : (.inr (j, k.castSucc), false) ∈ ax := by
          unfold ax ordExtStepClause
          split_ifs <;> simp
        let c' := c.resolvent ax (.inr (j, k.castSucc))
        refine ⟨c' :: ax :: ls,
          hproof1.resolvent (.inr (j, k.castSucc)) (List.mem_cons_of_mem _ hc_mem)
            List.mem_cons_self hmem hv2,
          by simp only [List.length_cons]; omega, c', List.mem_cons_self, fun l hl => ?_⟩
        rcases Clause.mem_resolvent.1 hl with ⟨hlc, hne⟩ | ⟨hlax, hne⟩
        · rcases hc l hlc with rfl | ⟨i, hir, hij, rfl⟩
          · exact absurd (by simp [hcast]) hne
          · exact Or.inr ⟨i, by omega, hij, rfl⟩
        · unfold ax ordExtStepClause at hlax
          split_ifs at hlax with hkj
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hlax
            rcases hlax with rfl | rfl
            · exact absurd rfl hne
            · exact Or.inl (by simp [hsucc])
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hlax
            rcases hlax with rfl | rfl | rfl
            · exact absurd rfl hne
            · exact Or.inr ⟨k, by dsimp [k]; omega, hkj, rfl⟩
            · exact Or.inl (by simp [hsucc])
      · refine ⟨ls, hproof, by omega, c, hc_mem, fun l hl => ?_⟩
        rcases hc l hl with rfl | ⟨i, hir, hij, rfl⟩
        · exact absurd (by simpa [hcast] using hl) hmem
        · exact Or.inr ⟨i, by omega, hij, rfl⟩
  obtain ⟨ls, hproof, hlen, c, hc_mem, hc⟩ := hloop n le_rfl
  by_cases hlast : (.inr (j, Fin.last n), true) ∈ c
  · let ax := ordExtStopClause n j
    have hax : ax ∈ orderingExt n := mem_orderingExt.2 (.inr (.inl ⟨j, rfl⟩))
    have hproof1 : (orderingExt n).IsProof (ax :: ls) := hproof.mem hax
    have hv2 : (.inr (j, Fin.last n), false) ∈ ax := by simp [ax, ordExtStopClause]
    let c' := c.resolvent ax (.inr (j, Fin.last n))
    refine ⟨c' :: ax :: ls,
      hproof1.resolvent (.inr (j, Fin.last n)) (List.mem_cons_of_mem _ hc_mem)
        List.mem_cons_self hlast hv2,
      by simp only [List.length_cons]; omega, c', List.mem_cons_self, fun l hl => ?_⟩
    rcases Clause.mem_resolvent.1 hl with ⟨hlc, hne⟩ | ⟨hlax, hne⟩
    · rcases hc l hlc with rfl | hpred
      · exact absurd rfl hne
      · exact hpred
    · simp only [ax, ordExtStopClause, List.mem_singleton] at hlax
      exact absurd hlax hne
  · refine ⟨ls, hproof, by omega, c, hc_mem, fun l hl => ?_⟩
    rcases hc l hl with rfl | hpred
    · exact absurd hl hlast
    · exact hpred

/-- Unfolding all `n` chains derives predecessor clauses for every `j : Fin n` from `EGT_n` in at
most `n * (2 * n + 3)` lines. -/
private theorem unfold_all_chains (n : ℕ) :
    ∃ ls : List (Clause (OrdExtVar n)),
      (orderingExt n).IsProof ls ∧ ls.length ≤ n * (2 * n + 3) ∧
      ∀ j : Fin n, ∃ c ∈ ls, IsPredClause (fun i j => .inl (i, j)) n j c := by
  suffices ∀ r ≤ n, ∃ ls : List (Clause (OrdExtVar n)),
      (orderingExt n).IsProof ls ∧ ls.length ≤ r * (2 * n + 3) ∧
      ∀ j : Fin n, j.val < r → ∃ c ∈ ls, IsPredClause (fun i j => .inl (i, j)) n j c from
    let ⟨ls, hp, hl, hc⟩ := this n le_rfl
    ⟨ls, hp, hl, fun j => hc j j.isLt⟩
  intro r hr
  induction r with
  | zero =>
    exact ⟨[], .nil, by simp, fun j hj => by omega⟩
  | succ r ih =>
    obtain ⟨ls₁, hproof₁, hlen₁, hcov₁⟩ := ih (by omega)
    let j₀ : Fin n := ⟨r, by omega⟩
    obtain ⟨ls₂, hproof₂, hlen₂, c₀, hc₀_mem, hc₀⟩ := unfold_chain_one n j₀
    refine ⟨ls₂ ++ ls₁, hproof₂.append hproof₁, ?_, fun j hj => ?_⟩
    · rw [List.length_append, Nat.succ_mul]
      omega
    · by_cases hjr : j.val < r
      · obtain ⟨c, hc_mem, hc⟩ := hcov₁ j hjr
        exact ⟨c, List.mem_append_right _ hc_mem, hc⟩
      · have hjeq : j = j₀ := Fin.ext (by dsimp [j₀]; omega)
        exact ⟨c₀, List.mem_append_left _ hc₀_mem, hjeq ▸ hc₀⟩

/-- **Stålmarck's theorem for the `3`-CNF `EGT_n` (exact cubic bound)**
[Stålmarck][Stalmarck1996] [Bonet and Galesi][BonetGalesi2001]: for every `n ≥ 1`, `orderingExt n`
has a general (DAG-like) resolution refutation of at most `n ^ 3 + 2 * n ^ 2 + 2 * n` lines. -/
theorem refutableInSize_orderingExt_exact (hn : 1 ≤ n) :
    (orderingExt n).RefutableInSize (n ^ 3 + 2 * n ^ 2 + 2 * n) := by
  obtain ⟨init, hinit_proof, hinit_len, hcov⟩ := unfold_all_chains n
  have hkn : (n - 1) + 1 = n := by omega
  have hcov' : ∀ j : Fin n, j.val < (n - 1) + 1 →
      ∃ c ∈ init, IsPredClause (fun i j => .inl (i, j)) ((n - 1) + 1) j c := by
    intro j _
    rw [hkn]
    exact hcov j
  obtain ⟨ext, hproof, hnil, hlen, -⟩ := elim_down (rel := fun i j => .inl (i, j))
    (fun i j hij => mem_orderingExt.2 (.inr (.inr (.inr (.inl ⟨i, j, hij, rfl⟩)))))
    (fun i j k hij hjk hik =>
      mem_orderingExt.2 (.inr (.inr (.inr (.inr ⟨i, j, k, hij, hjk, hik, rfl⟩)))))
    (n - 1) (by omega) hinit_proof hcov'
  refine ⟨ext ++ init, hproof, hnil, ?_⟩
  have hcube := elimCost_add_le_cube (n - 1)
  rw [hkn] at hcube
  rw [List.length_append]
  have hmul : n * (2 * n + 3) = 2 * n ^ 2 + 3 * n := by ring
  omega

/-- **Stålmarck's theorem for `EGT_n` (`O(n³)` form)** [Stålmarck][Stalmarck1996]
[Bonet and Galesi][BonetGalesi2001]: for every `n ≥ 1`, `orderingExt n` has a general (DAG-like)
resolution refutation of at most `5 * n ^ 3` lines. -/
theorem refutableInSize_orderingExt (hn : 1 ≤ n) :
    (orderingExt n).RefutableInSize (5 * n ^ 3) := by
  obtain ⟨ls, hp, hnil, hlen⟩ := refutableInSize_orderingExt_exact hn
  refine ⟨ls, hp, hnil, hlen.trans ?_⟩
  have h1 : n ≤ n ^ 3 := by nlinarith
  have h2 : n ^ 2 ≤ n ^ 3 := by nlinarith
  omega

end CNF

end Cslib.Logic.PL
