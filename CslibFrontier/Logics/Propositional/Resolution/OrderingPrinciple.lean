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

/-- Intermediate invariant during the inner elimination loop for fixed `e = ⟨m, hm⟩` and `j < m`:
every literal of `d` is `(rel e j, false)`, a positive predecessor `(rel i j, true)` with
`i < m ∧ i ≠ j`, or a remaining literal `(rel i e, true)` with `r ≤ i < m`. -/
private def IsElimClause (rel : Fin n → Fin n → V) (m r : ℕ) (e j : Fin n) (d : Clause V) : Prop :=
  ∀ l ∈ d,
    l = (rel e j, false) ∨
    (∃ i : Fin n, i.val < m ∧ i ≠ j ∧ l = (rel i j, true)) ∨
    (∃ i : Fin n, r ≤ i.val ∧ i.val < m ∧ l = (rel i e, true))

/-- Single resolution step of `elim_inner`: resolves `d` with an axiom `ax ∈ φ` containing
`(rel i e, false)` (for `i = ⟨r, _⟩`) whose remaining literals are `(rel e j, false)` or valid
predecessors of `j`, advancing the inner index from `r` to `r + 1` in `2` lines. -/
private theorem elim_inner_step {rel : Fin n → Fin n → V}
    {ls ext : List (Clause V)} (hproof : φ.IsProof (ext ++ ls))
    {m r : ℕ} {e j i : Fin n} (hi : i.val = r)
    {d ax : Clause V} (hd_mem : d ∈ ext ++ ls) (hd : IsElimClause rel m r e j d)
    (hmem : (rel i e, true) ∈ d) (hax : ax ∈ φ) (hv2 : (rel i e, false) ∈ ax)
    (hax_rest : ∀ l ∈ ax, l ≠ (rel i e, false) →
      l = (rel e j, false) ∨ (∃ i' : Fin n, i'.val < m ∧ i' ≠ j ∧ l = (rel i' j, true))) :
    ∃ ext' : List (Clause V),
      φ.IsProof (ext' ++ ls) ∧ ext'.length = ext.length + 2 ∧
      ∃ d' ∈ ext' ++ ls, IsElimClause rel m (r + 1) e j d' := by
  have hproof1 : φ.IsProof (ax :: (ext ++ ls)) := hproof.mem hax
  let d' := d.resolvent ax (rel i e)
  refine ⟨d' :: ax :: ext,
    hproof1.resolvent (rel i e) (List.mem_cons_of_mem _ hd_mem) List.mem_cons_self hmem hv2,
    by simp only [List.length_cons], d', List.mem_cons_self, fun l hl => ?_⟩
  rcases Clause.mem_resolvent.1 hl with ⟨hld, hne⟩ | ⟨hlax, hne⟩
  · rcases hd l hld with rfl | hpred | ⟨i', hir, him', rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl hpred)
    · have hi'ne : i'.val ≠ r := fun heq => hne (by
        have hfin : i' = i := Fin.ext (heq.trans hi.symm)
        simp [hfin])
      exact Or.inr (Or.inr ⟨i', by omega, him', rfl⟩)
  · rcases hax_rest l hlax hne with h1 | h2
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)

/-- Inner elimination loop over `r ≤ m`: starting from `c_e` (`IsPredClause rel (m + 1) e c_e`),
resolves away every positive literal `(rel i e, true)` with `i < r` in at most `2 * r` lines. -/
private theorem elim_inner {rel : Fin n → Fin n → V}
    (hasym : ∀ i j : Fin n, i < j → [(rel i j, false), (rel j i, false)] ∈ φ)
    (htrans : ∀ i j k : Fin n, i ≠ j → j ≠ k → i ≠ k →
      [(rel i j, false), (rel j k, false), (rel i k, true)] ∈ φ)
    {ls : List (Clause V)} (hls : φ.IsProof ls)
    {m : ℕ} (hm : m < n) {j : Fin n} (hjm : j.val < m)
    {ce : Clause V} (hce_mem : ce ∈ ls) (hce : IsPredClause rel (m + 1) ⟨m, hm⟩ ce) :
    ∀ r ≤ m, ∃ ext : List (Clause V),
      φ.IsProof (ext ++ ls) ∧ ext.length ≤ 2 * r ∧
      ∃ d ∈ ext ++ ls, IsElimClause rel m r ⟨m, hm⟩ j d := by
  set e : Fin n := ⟨m, hm⟩
  intro r hr
  induction r with
  | zero =>
    refine ⟨[], hls, by simp, ce, hce_mem, fun l hl => ?_⟩
    obtain ⟨i, him, hie, rfl⟩ := hce l hl
    have him' : i.val < m := by
      have : i.val ≠ m := fun h => hie (Fin.ext h)
      omega
    exact Or.inr (Or.inr ⟨i, Nat.zero_le _, him', rfl⟩)
  | succ r ih =>
    obtain ⟨ext, hproof, hlen, d, hd_mem, hd⟩ := ih (by omega)
    let i : Fin n := ⟨r, by omega⟩
    by_cases hmem : (rel i e, true) ∈ d
    · by_cases hij : i = j
      · -- Resolve `d` with asymmetry `[(rel j e, false), (rel e j, false)]` on `rel j e`.
        obtain ⟨ext', hproof', hlen', d', hd'_mem, hd'⟩ :=
          elim_inner_step hproof (i := j) (hij ▸ rfl) hd_mem hd (hij ▸ hmem)
            (hasym j e hjm) (by simp) fun l hl hne => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
              rcases hl with rfl | rfl
              · exact absurd rfl hne
              · exact Or.inl rfl
        exact ⟨ext', hproof', by omega, d', hd'_mem, hd'⟩
      · -- Resolve `d` with transitivity `[(rel i e, false), (rel e j, false), (rel i j, true)]`.
        have hie : i ≠ e := fun h => by have := congrArg Fin.val h; dsimp [i, e] at this; omega
        have hej : e ≠ j := fun h => by have := congrArg Fin.val h; dsimp [e] at this; omega
        obtain ⟨ext', hproof', hlen', d', hd'_mem, hd'⟩ :=
          elim_inner_step hproof (i := i) rfl hd_mem hd hmem
            (htrans i e j hie hej hij) (by simp) fun l hl hne => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
              rcases hl with rfl | rfl | rfl
              · exact absurd rfl hne
              · exact Or.inl rfl
              · exact Or.inr ⟨i, by dsimp [i]; omega, hij, rfl⟩
        exact ⟨ext', hproof', by omega, d', hd'_mem, hd'⟩
    · -- `(rel i e, true)` is already absent from `d`.
      refine ⟨ext, hproof, by omega, d, hd_mem, fun l hl => ?_⟩
      rcases hd l hl with rfl | hpred | ⟨i', hir, him', rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl hpred)
      · have hi'ne : i'.val ≠ r := fun heq => hmem (by
          have hfin : i' = i := Fin.ext heq
          simpa [hfin] using hl)
        exact Or.inr (Or.inr ⟨i', by omega, him', rfl⟩)

/-- Eliminates element `e = ⟨m, hm⟩` from `C(m + 1, j)` for a single `j < m` in at most
`2 * m + 1` lines. -/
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
      ∃ c ∈ ext ++ ls, IsPredClause rel m j c := by
  set e : Fin n := ⟨m, hm⟩
  by_cases hej : (rel e j, true) ∈ cj
  · obtain ⟨ext, hproof, hlen, d, hd_mem, hd⟩ :=
      elim_inner hasym htrans hls hm hjm hce_mem hce m le_rfl
    by_cases hdneg : (rel e j, false) ∈ d
    · let c' := cj.resolvent d (rel e j)
      have hcj_mem' : cj ∈ ext ++ ls := List.mem_append_right _ hcj_mem
      refine ⟨c' :: ext, hproof.resolvent (rel e j) hcj_mem' hd_mem hej hdneg,
        by simp only [List.length_cons]; omega, c', List.mem_cons_self, fun l hl => ?_⟩
      rcases Clause.mem_resolvent.1 hl with ⟨hlj, hne⟩ | ⟨hld, hne⟩
      · obtain ⟨i, him, hij, rfl⟩ := hcj l hlj
        have him' : i.val < m := by
          have : i.val ≠ m := fun heq => hne (by
            have hfin : i = e := Fin.ext heq
            simp [hfin])
          omega
        exact ⟨i, him', hij, rfl⟩
      · rcases hd l hld with rfl | hpred | ⟨i, hir, him', -⟩
        · exact absurd rfl hne
        · exact hpred
        · omega
    · refine ⟨ext, hproof, by omega, d, hd_mem, fun l hl => ?_⟩
      rcases hd l hl with rfl | hpred | ⟨i, hir, him', -⟩
      · exact absurd hl hdneg
      · exact hpred
      · omega
  · refine ⟨[], hls, by simp, cj, hcj_mem, fun l hl => ?_⟩
    obtain ⟨i, him, hij, rfl⟩ := hcj l hl
    have him' : i.val < m := by
      have : i.val ≠ m := fun heq => hej (by
        have hfin : i = e := Fin.ext heq
        simpa [hfin] using hl)
      omega
    exact ⟨i, him', hij, rfl⟩

/-- Eliminates element `e = ⟨m, hm⟩` across all `j < m` in at most `m * (2 * m + 1)` lines. -/
private theorem elim_level {rel : Fin n → Fin n → V}
    (hasym : ∀ i j : Fin n, i < j → [(rel i j, false), (rel j i, false)] ∈ φ)
    (htrans : ∀ i j k : Fin n, i ≠ j → j ≠ k → i ≠ k →
      [(rel i j, false), (rel j k, false), (rel i k, true)] ∈ φ)
    {ls : List (Clause V)} (hls : φ.IsProof ls)
    {m : ℕ} (hm : m < n)
    (hprev : ∀ j : Fin n, j.val ≤ m → ∃ c ∈ ls, IsPredClause rel (m + 1) j c) :
    ∃ ext : List (Clause V),
      φ.IsProof (ext ++ ls) ∧ ext.length ≤ m * (2 * m + 1) ∧
      ∀ j : Fin n, j.val < m → ∃ c ∈ ext ++ ls, IsPredClause rel m j c := by
  obtain ⟨ce, hce_mem, hce⟩ := hprev ⟨m, hm⟩ le_rfl
  suffices ∀ r ≤ m, ∃ ext : List (Clause V),
      φ.IsProof (ext ++ ls) ∧ ext.length ≤ r * (2 * m + 1) ∧
      ∀ j : Fin n, j.val < r → ∃ c ∈ ext ++ ls, IsPredClause rel m j c from
    this m le_rfl
  intro r hr
  induction r with
  | zero =>
    exact ⟨[], hls, by simp, fun j hj => by omega⟩
  | succ r ih =>
    obtain ⟨ext₁, hproof₁, hlen₁, hcov₁⟩ := ih (by omega)
    let j₀ : Fin n := ⟨r, by omega⟩
    obtain ⟨cj, hcj_mem, hcj⟩ := hprev j₀ (by dsimp [j₀]; omega)
    have hce_mem₁ : ce ∈ ext₁ ++ ls := List.mem_append_right _ hce_mem
    have hcj_mem₁ : cj ∈ ext₁ ++ ls := List.mem_append_right _ hcj_mem
    obtain ⟨ext₂, hproof₂, hlen₂, c', hc'_mem, hc'⟩ :=
      elim_one_elem hasym htrans hproof₁ hm (by dsimp [j₀]; omega) hce_mem₁ hce hcj_mem₁ hcj
    refine ⟨ext₂ ++ ext₁, by simpa [List.append_assoc] using hproof₂, ?_, fun j hj => ?_⟩
    · rw [List.length_append, Nat.succ_mul]
      omega
    · by_cases hjr : j.val < r
      · obtain ⟨c, hc_mem, hc⟩ := hcov₁ j hjr
        exact ⟨c, by rw [List.append_assoc]; exact List.mem_append_right _ hc_mem, hc⟩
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
`elimCost k` lines. -/
private theorem elim_down {rel : Fin n → Fin n → V}
    (hasym : ∀ i j : Fin n, i < j → [(rel i j, false), (rel j i, false)] ∈ φ)
    (htrans : ∀ i j k : Fin n, i ≠ j → j ≠ k → i ≠ k →
      [(rel i j, false), (rel j k, false), (rel i k, true)] ∈ φ) :
    ∀ k : ℕ, k + 1 ≤ n → ∀ {ls : List (Clause V)}, φ.IsProof ls →
      (∀ j : Fin n, j.val < k + 1 → ∃ c ∈ ls, IsPredClause rel (k + 1) j c) →
      ∃ ext : List (Clause V),
        φ.IsProof (ext ++ ls) ∧ [] ∈ ext ++ ls ∧ ext.length ≤ elimCost k := by
  intro k
  induction k with
  | zero =>
    intro hkn ls hls hprev
    obtain ⟨c, hc_mem, hc⟩ := hprev ⟨0, hkn⟩ (by simp)
    have hnil : c = [] := List.eq_nil_iff_forall_not_mem.2 fun l hl => by
      obtain ⟨i, hi1, hi0, -⟩ := hc l hl
      exact hi0 (Fin.ext (by dsimp only; omega))
    exact ⟨[], hls, hnil ▸ hc_mem, by simp [elimCost]⟩
  | succ k ih =>
    intro hkn ls hls hprev
    have hm : k + 1 < n := by omega
    obtain ⟨ext₁, hproof₁, hlen₁, hcov₁⟩ :=
      elim_level hasym htrans hls hm (fun j hj => hprev j (by omega))
    obtain ⟨ext₂, hproof₂, hnil₂, hlen₂⟩ := ih (by omega) hproof₁ hcov₁
    refine ⟨ext₂ ++ ext₁, by simpa [List.append_assoc] using hproof₂,
      by simpa [List.append_assoc] using hnil₂, ?_⟩
    rw [List.length_append, elimCost]
    omega

end Stalmarck

/-! ### Stålmarck's `O(n³)` DAG resolution refutation of `GT_n` -/

/-- **Stålmarck's theorem for `GT_n`** [Stålmarck][Stalmarck1996]: for every `n ≥ 1`, the wide
ordering principle `ordering n` has a general (DAG-like) resolution refutation of at most `n ^ 3`
lines. -/
theorem refutableInSize_ordering (hn : 1 ≤ n) : (ordering n).RefutableInSize (n ^ 3) := by
  let init : List (Clause (Fin n × Fin n)) := (List.finRange n).map (orderingNoMinClause n)
  have hinit_proof : (ordering n).IsProof init :=
    IsProof.of_forall_mem fun c hc => by
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 hc
      exact mem_ordering.2 (.inl ⟨j, rfl⟩)
  have hcov : ∀ j : Fin n, j.val < (n - 1) + 1 →
      ∃ c ∈ init, IsPredClause (fun i j => (i, j)) ((n - 1) + 1) j c := by
    intro j _
    refine ⟨orderingNoMinClause n j, List.mem_map.2 ⟨j, List.mem_finRange j, rfl⟩, fun l hl => ?_⟩
    simp only [orderingNoMinClause, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
      decide_eq_true_eq] at hl
    obtain ⟨i, hij, rfl⟩ := hl
    exact ⟨i, by omega, hij, rfl⟩
  have hkn : (n - 1) + 1 = n := by omega
  obtain ⟨ext, hproof, hnil, hlen⟩ := elim_down (rel := fun i j => (i, j))
    (fun i j hij => mem_ordering.2 (.inr (.inl ⟨i, j, hij, rfl⟩)))
    (fun i j k hij hjk hik => mem_ordering.2 (.inr (.inr ⟨i, j, k, hij, hjk, hik, rfl⟩)))
    (n - 1) (by omega) hinit_proof hcov
  refine ⟨ext ++ init, hproof, hnil, ?_⟩
  have hcube := elimCost_add_le_cube (n - 1)
  have hinit_len : init.length = n := by simp [init]
  rw [List.length_append, hinit_len]
  rw [hkn] at hcube
  omega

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
  obtain ⟨ext, hproof, hnil, hlen⟩ := elim_down (rel := fun i j => .inl (i, j))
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
