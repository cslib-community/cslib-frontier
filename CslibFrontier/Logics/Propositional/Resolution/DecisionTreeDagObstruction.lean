/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.DecisionTree.Basic
public import CslibFrontier.Logics.Propositional.Resolution.ExistentialPebble
public import CslibFrontier.Logics.Propositional.SemanticDerivation
public import CslibFrontier.Logics.Propositional.Tseitin
public import Mathlib.Basic.Real.Basic
import CslibFrontier.Foundations.Combinatorics.Multigraph.BridgeCycleRank
import CslibFrontier.Foundations.Combinatorics.Multigraph.CutSpace
import CslibFrontier.Logics.Propositional.Resolution.TseitinExpander
import CslibFrontier.Tactic.LinarithCast

/-!
# Semantic decision-tree refutation width obstruction from Atserias–Dalmau consistency

This module proves two original proof-complexity results building directly on `Cslib.DecisionTree`,
`Cslib.Logic.PL.IsSemanticRefutation` [Krajicek1997], `Cslib.Logic.PL.CNF.DuplicatorStrategy`
[AtseriasDalmau2008], `Cslib.Multigraph.graphWithout` / `compOf` / `exists_giant_compOf`, and
`Cslib.Logic.PL.CNF.tseitinFormula` [Tseitin1983, BenSassonWigderson2001]:

1. **Semantic decision-tree refutation width obstruction
   (`CNF.DuplicatorStrategy.not_isSemanticRefutation_of_depth_le`):**
   Upgrades `DuplicatorStrategy.not_refutableInWidth` from syntactic Resolution proofs to arbitrary
   finite 2-premise semantic refutations (`Cslib.Logic.PL.IsSemanticRefutation`) whose initial sets
   are implied by clauses of `φ` and whose lines are each decided by a deterministic
   `Cslib.DecisionTree` of depth at most `w`. Whenever `φ` admits a `3 * w`-pebble Atserias–Dalmau
   `DuplicatorStrategy`, no such semantic refutation of `φ` exists (regardless of size).
2. **Direct connected-component-parity Atserias–Dalmau strategy for expander Tseitin formulas
   (`Tseitin.duplicatorStrategyOfLtMinBalancedCut`):**
   For every connected finite multigraph `ends : E → Sym2 V` with `2 ≤ |V|`, every charge function
   `χ : V → Bool`, and every `k < Multigraph.minBalancedCut ends`, deleting at most `k` edge labels
   from `ends` leaves a unique giant connected component of size `> 2 |V| / 3`
   (`Multigraph.exists_giant_compOf`). Consequently, the partial assignments of size `≤ k`
   satisfying the Tseitin parity constraint on every small connected component (`2 * |C| ≤ |V|`)
   form an explicit `k`-pebble `CNF.DuplicatorStrategy` for `CNF.tseitinFormula ends χ`—without
   any clause-width exclusion. Combining both parts yields unconditional nonexistence of depth-`w`
   semantic decision-tree refutations for every connected multigraph with
   `3 * w < Multigraph.minBalancedCut ends`, for every finite multigraph of edge expansion
   `h(G) ≥ h₀` with `3 * w < h₀ * |V| / 3`, and for the canonical expander Tseitin family
   `Tseitin.exists_expander_tseitinFormula`.

## Main definitions

* `Cslib.Logic.PL.Tseitin.duplicatorStrategyOfLtMinBalancedCut`: explicit connected-component
  parity `CNF.DuplicatorStrategy` for `CNF.tseitinFormula ends χ` with `k < minBalancedCut ends`.

## Main results

* `Cslib.Logic.PL.CNF.DuplicatorStrategy.walk_decisionTree`: simulating any depth-`≤ d` decision
  tree along an Atserias–Dalmau Duplicator strategy so all queried variables lie in the extended
  domain (`t.queries σ' ⊆ d'`).
* `Cslib.Logic.PL.CNF.DuplicatorStrategy.not_isSemanticRefutation_of_depth_le`: `3 * w`-pebble
  Duplicator strategies rule out all semantic refutations (`IsSemanticRefutation`) whose lines are
  decided by depth-`≤ w` decision trees.
* `Cslib.Logic.PL.Tseitin.not_isSemanticRefutation_of_three_mul_lt_minBalancedCut`,
  `Cslib.Logic.PL.Tseitin.not_isSemanticRefutation_of_edgeExpansion`,
  `Cslib.Logic.PL.Tseitin.exists_expander_duplicatorStrategy_and_not_isSemanticRefutation`:
  semantic decision-tree refutation width lower bounds for expander Tseitin formulas.

## References

* [A. Atserias and V. Dalmau, *A combinatorial characterization of resolution
  width*][AtseriasDalmau2008]
* [E. Ben-Sasson and A. Wigderson, *Short proofs are narrow—resolution made
  simple*][BenSassonWigderson2001]
* [J. Krajíček, *Interpolation theorems, lower bounds for proof systems, and independence results
  for bounded arithmetic*][Krajicek1997]
* [G. S. Tseitin, *On the complexity of derivation in propositional calculus*][Tseitin1983]
-/

public section

open Finset Function

namespace Cslib.Logic.PL

/-! ### Part 1: Semantic decision-tree refutation width obstruction from `3w`-consistency -/

namespace CNF.DuplicatorStrategy

variable {V : Type*} [DecidableEq V] {φ : CNF V}

/-- Walking a deterministic decision tree `t` starting from any Duplicator position `(σ, d)` with
`#d + t.depth ≤ k` extends `(σ, d)` to a position `(σ', d')` (`#d' ≤ #d + t.depth`) containing all
variables queried along the path of `σ'` (`t.queries σ' ⊆ d'`). Callers obtain
`#(t.queries σ') ≤ t.depth`, `S.Mem σ' (t.queries σ')`, and constant evaluation via
`DecisionTree.card_queries_le_depth`, `S.restrict`, and
`DecisionTree.eval_eq_of_forall_mem_queries`. -/
theorem walk_decisionTree {β : Type*} {k : ℕ} (S : DuplicatorStrategy φ k) :
    ∀ (t : DecisionTree V β) {σ : V → Bool} {d : Finset V},
      S.Mem σ d → #d + t.depth ≤ k →
      ∃ (σ' : V → Bool) (d' : Finset V),
        d ⊆ d' ∧ (∀ x ∈ d, σ' x = σ x) ∧ S.Mem σ' d' ∧ #d' ≤ #d + t.depth ∧
        t.queries σ' ⊆ d'
  | .leaf _, σ, d, hσ, _ =>
    ⟨σ, d, Subset.rfl, fun _ _ => rfl, hσ, by simp, empty_subset d⟩
  | .node i t₀ t₁, σ, d, hσ, hcard => by
    have hstep : ∃ (σ₁ : V → Bool) (d₁ : Finset V), d ⊆ d₁ ∧ (∀ x ∈ d, σ₁ x = σ x) ∧
        i ∈ d₁ ∧ S.Mem σ₁ d₁ ∧ #d₁ ≤ #d + 1 := by
      by_cases hi : i ∈ d
      · exact ⟨σ, d, Subset.rfl, fun _ _ => rfl, hi, hσ, Nat.le_succ _⟩
      · have hlt : #d < k := by
          simp only [DecisionTree.depth_node] at hcard
          omega
        obtain ⟨σ₁, hag, hmem⟩ := S.extend hσ hlt i
        exact ⟨σ₁, insert i d, subset_insert i d, hag, mem_insert_self i d, hmem,
          card_insert_le i d⟩
    obtain ⟨σ₁, d₁, hd₁sub, hd₁ag, hi₁, hσ₁, hd₁c⟩ := hstep
    simp only [DecisionTree.depth_node] at hcard
    let t' := cond (σ₁ i) t₁ t₀
    have ht'd : t'.depth ≤ max t₀.depth t₁.depth := by cases hbit : σ₁ i <;> simp [t', hbit]
    obtain ⟨σ', d', hd'sub, hd'ag, hσ', hd'c, hq'⟩ := S.walk_decisionTree t' hσ₁ (by omega)
    refine ⟨σ', d', hd₁sub.trans hd'sub,
      fun x hx => (hd'ag x (hd₁sub hx)).trans (hd₁ag x hx), hσ',
      by simp only [DecisionTree.depth_node]; omega, ?_⟩
    have hi_eq : σ' i = σ₁ i := hd'ag i hi₁
    simp only [DecisionTree.queries_node, hi_eq]
    exact insert_subset (hd'sub hi₁) (by cases hbit : σ₁ i <;> simpa [t', hbit] using hq')
termination_by t => t.depth
decreasing_by
  simp only [DecisionTree.depth_node]
  exact Nat.lt_succ_of_le ht'd

private theorem not_cube_falsifies_clause {k : ℕ} (S : DuplicatorStrategy φ k)
    {σ : V → Bool} {d : Finset V} (hσ : S.Mem σ d) {c : Clause V} (hc : c ∈ φ)
    (hfal : ∀ z : V → Bool, (∀ x ∈ d, z x = σ x) → c.eval z = false) : False := by
  have hnf : ¬ Falsifies σ d c := S.not_falsifies hσ c hc
  unfold Falsifies at hnf
  push Not at hnf
  obtain ⟨l, hl, hnl⟩ := hnf
  let z : V → Bool := fun x => if x ∈ d then σ x else l.2
  have hz : ∀ x ∈ d, z x = σ x := fun x hx => by simp [z, hx]
  have hlit : z l.1 = l.2 := by
    by_cases hmem : l.1 ∈ d
    · simpa [z, hmem] using hnl hmem
    · simp [z, hmem]
  have htrue : c.eval z = true := (Clause.eval_eq_true_iff z c).2 ⟨l, hl, hlit⟩
  exact absurd (htrue.symm.trans (hfal z hz)) (by decide)

/-- Original nonuniform obstruction. It suffices to cover the sum of any three distinct
line budgets, or two for a repeated premise. A premise used twice needs only one walk. -/
theorem not_isSemanticRefutation_of_depth_profile {k s : ℕ} (S : DuplicatorStrategy φ k)
    (w : Fin s → ℕ)
    (hpair : ∀ i j, i < j → w j + w i ≤ k)
    (htriple : ∀ i l j, i < j → l < j → i ≠ l → w j + w i + w l ≤ k)
    {init : Set (Set (V → Bool))} {D : Fin s → Set (V → Bool)}
    (hinit : ∀ A ∈ init, ∃ c ∈ φ, ∀ z : V → Bool, c.eval z = true → z ∈ A)
    (hD : IsSemanticRefutation init D)
    (hcomp : ∀ v : Fin s, ∃ t : DecisionTree V Bool, t.depth ≤ w v ∧
      ∀ z : V → Bool, z ∈ D v ↔ t.eval z = true) : False := by
  have hno : ∀ n (hn : n < s),
      ¬ ∃ (σ : V → Bool) (d : Finset V), S.Mem σ d ∧ #d ≤ w ⟨n, hn⟩ ∧
        ∀ z : V → Bool, (∀ x ∈ d, z x = σ x) → z ∉ D ⟨n, hn⟩ := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      rintro hn ⟨σ, d, hσ, hdc, hfalse⟩
      rcases hD.1 ⟨n, hn⟩ with hmem | huniv | ⟨i₁, i₂, hi₁, hi₂, hsub⟩
      · obtain ⟨c, hc, hcs⟩ := hinit _ hmem
        exact S.not_cube_falsifies_clause hσ hc fun z hz =>
          Bool.eq_false_iff.2 fun hct => hfalse z hz (hcs z hct)
      · exact hfalse σ (fun _ _ => rfl) (huniv.symm ▸ Set.mem_univ σ)
      · obtain ⟨t₁, ht₁d, ht₁c⟩ := hcomp i₁
        have hp := hpair i₁ ⟨n, hn⟩ hi₁
        obtain ⟨σ₁, d₁, hd₁sub, hd₁ag, hσ₁, hd₁c, hq₁sub⟩ := S.walk_decisionTree t₁ hσ
          ((Nat.add_le_add hdc ht₁d).trans hp)
        cases hval₁ : t₁.eval σ₁ with
        | false =>
          exact ih i₁.val hi₁ i₁.isLt
            ⟨σ₁, t₁.queries σ₁, S.restrict hσ₁ hq₁sub, (t₁.card_queries_le_depth σ₁).trans ht₁d,
              fun z hz hzm => Bool.false_ne_true
                (hval₁.symm.trans ((t₁.eval_eq_of_forall_mem_queries hz).symm.trans
                  ((ht₁c z).1 hzm)))⟩
        | true =>
          by_cases heq : i₁ = i₂
          · have hm := (ht₁c σ₁).2 hval₁
            exact hfalse σ₁ hd₁ag (hsub ⟨hm, heq ▸ hm⟩)
          have ht := htriple i₁ i₂ ⟨n, hn⟩ hi₁ hi₂ heq
          obtain ⟨t₂, ht₂d, ht₂c⟩ := hcomp i₂
          obtain ⟨σ₂, _, _, hd₂ag, hσ₂, _, hq₂sub⟩ := S.walk_decisionTree t₂ hσ₁
            ((Nat.add_le_add (hd₁c.trans (Nat.add_le_add hdc ht₁d)) ht₂d).trans ht)
          have hval₂ : t₂.eval σ₂ = false := by
            have hn2 : σ₂ ∉ D ⟨n, hn⟩ :=
              hfalse σ₂ fun x hx => (hd₂ag x (hd₁sub hx)).trans (hd₁ag x hx)
            have ht1 : σ₂ ∈ D i₁ := (ht₁c σ₂).2 <|
              (t₁.eval_eq_of_forall_mem_queries fun x hx => hd₂ag x (hq₁sub hx)).trans hval₁
            exact Bool.eq_false_iff.2 fun ht2 => hn2 (hsub ⟨ht1, (ht₂c σ₂).2 ht2⟩)
          exact ih i₂.val hi₂ i₂.isLt
            ⟨σ₂, t₂.queries σ₂, S.restrict hσ₂ hq₂sub, (t₂.card_queries_le_depth σ₂).trans ht₂d,
              fun z hz hzm => Bool.false_ne_true
                (hval₂.symm.trans ((t₂.eval_eq_of_forall_mem_queries hz).symm.trans
                  ((ht₂c z).1 hzm)))⟩
  obtain ⟨r, hr⟩ := hD.2
  obtain ⟨σ₀, d₀, hσ₀⟩ := S.nonempty
  exact hno r.val r.isLt
    ⟨σ₀, ∅, S.restrict hσ₀ (empty_subset d₀), by simp, fun z _ => by simp [hr]⟩

/-- One line may use depth `b ≥ w` at a total pebble cost of `b + 2w`. In particular, a
single exceptional line need not be charged three times. -/
theorem not_isSemanticRefutation_of_one_deep_line {w b s : ℕ}
    (S : DuplicatorStrategy φ (b + 2 * w)) (hw : w ≤ b) (r : Fin s)
    {init : Set (Set (V → Bool))} {D : Fin s → Set (V → Bool)}
    (hinit : ∀ A ∈ init, ∃ c ∈ φ, ∀ z : V → Bool, c.eval z = true → z ∈ A)
    (hD : IsSemanticRefutation init D)
    (hcomp : ∀ v : Fin s, ∃ t : DecisionTree V Bool, t.depth ≤ (if v = r then b else w) ∧
      ∀ z : V → Bool, z ∈ D v ↔ t.eval z = true) : False := by
  refine S.not_isSemanticRefutation_of_depth_profile (fun v => if v = r then b else w)
    ?_ ?_ hinit hD hcomp
  · intro i j hij
    split_ifs <;> omega
  · intro i l j hij hlj hil
    split_ifs <;> omega

/-- **Semantic decision-tree refutation width obstruction from Atserias–Dalmau `3w`-consistency:**
if `φ` admits a `3 * w`-pebble `DuplicatorStrategy`, then no finite 2-premise semantic refutation
(`Cslib.Logic.PL.IsSemanticRefutation`) from initial sets implied by clauses of `φ` can have every
line decided by a deterministic `Cslib.DecisionTree` of depth at most `w`. -/
theorem not_isSemanticRefutation_of_depth_le {w s : ℕ} (S : DuplicatorStrategy φ (3 * w))
    {init : Set (Set (V → Bool))} {D : Fin s → Set (V → Bool)}
    (hinit : ∀ A ∈ init, ∃ c ∈ φ, ∀ z : V → Bool, c.eval z = true → z ∈ A)
    (hD : IsSemanticRefutation init D)
    (hcomp : ∀ v : Fin s, ∃ t : DecisionTree V Bool, t.depth ≤ w ∧
      ∀ z : V → Bool, z ∈ D v ↔ t.eval z = true) : False := by
  exact S.not_isSemanticRefutation_of_depth_profile (fun _ => w)
    (by intros; omega) (by intros; omega) hinit hD hcomp

end CNF.DuplicatorStrategy

/-! ### Part 2: Connected-component-parity expander Tseitin `DuplicatorStrategy` -/

namespace Tseitin

section MultigraphComponents

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] (ends : E → Sym2 V)

omit [Fintype E] in
private theorem exists_update_parityOn_eq [DecidableEq E] {S : Finset E} {e : E} (he : e ∈ S)
    (σ : E → Bool) (target : Bool) :
    ∃ b : Bool, parityOn S (update σ e b) = target := by
  by_cases h : parityOn S σ = target
  · exact ⟨σ e, by simpa [Function.update_eq_self] using h⟩
  · refine ⟨!σ e, ?_⟩
    rw [parityOn_update_not he]
    cases hp : parityOn S σ <;> cases target <;> simp_all

/-- Small-component Tseitin parity invariant for partial assignments `(σ, D)` of size `#D ≤ k`:
every connected component `C` of `Multigraph.graphWithout ends D` with `2 * #C ≤ |V|` satisfies
`parityOn C χ = parityOn (Multigraph.edgeCut ends C) σ`. -/
private def smallCompParity (χ : V → Bool) (k : ℕ) (σ : E → Bool) (D : Finset E) : Prop :=
  #D ≤ k ∧ ∀ v : V, 2 * #(Multigraph.compOf ends D v) ≤ Fintype.card V →
    parityOn (Multigraph.compOf ends D v) χ =
      parityOn (Multigraph.edgeCut ends (Multigraph.compOf ends D v)) σ

private theorem smallCompParity_restrict {χ : V → Bool} {k : ℕ} {σ : E → Bool}
    {D D' : Finset E} (h : smallCompParity ends χ k σ D) (hsub : D' ⊆ D) :
    smallCompParity ends χ k σ D' := by
  classical
  refine ⟨(card_le_card hsub).trans h.1, fun v hv => ?_⟩
  set C' := Multigraph.compOf ends D' v
  let T : Finset (Finset V) := C'.image (Multigraph.compOf ends D)
  have hTdisj : (T : Set (Finset V)).PairwiseDisjoint id := fun C₁ h₁ C₂ h₂ hne => by
    obtain ⟨u, _, rfl⟩ := mem_image.1 h₁
    obtain ⟨w, _, rfl⟩ := mem_image.1 h₂
    exact (Multigraph.compOf_eq_or_disjoint ends D u w).resolve_left hne
  have hclosed : ∀ w ∈ C', Multigraph.compOf ends D w ⊆ C' := fun w hwC' =>
    (Multigraph.compOf_subset_of_subset hsub w).trans (Multigraph.compOf_eq_of_mem hwC').subset
  have hTunion : T.biUnion id = C' := by
    ext u
    simp only [T, mem_biUnion, id, mem_image]
    exact ⟨fun ⟨_, ⟨w, hwC', rfl⟩, huw⟩ => hclosed w hwC' huw,
      fun huC' => ⟨Multigraph.compOf ends D u, ⟨u, huC', rfl⟩, Multigraph.self_mem_compOf ends D u⟩⟩
  rw [← hTunion, Multigraph.parityOn_edgeCut_eq_parityOn_incidence, parityOn_biUnion hTdisj,
    parityOn_biUnion hTdisj]
  refine parityOn_congr fun C hCT => ?_
  obtain ⟨u, huC', rfl⟩ := mem_image.1 hCT
  rw [← Multigraph.parityOn_edgeCut_eq_parityOn_incidence]
  exact h.2 u (by have := card_le_card (hclosed u huC'); omega)

variable [DecidableEq E]

private theorem smallCompParity_extend {χ : V → Bool} {k : ℕ} {σ : E → Bool} {D : Finset E}
    (hk : (k : ℕ∞) < Multigraph.minBalancedCut ends)
    (h : smallCompParity ends χ k σ D) (hlt : #D < k) (e : E) :
    ∃ τ : E → Bool, (∀ e' ∈ D, τ e' = σ e') ∧ smallCompParity ends χ k τ (insert e D) := by
  by_cases heD : e ∈ D
  · exact ⟨σ, fun _ _ => rfl, by rwa [insert_eq_of_mem heD]⟩
  obtain ⟨x, y, he⟩ : ∃ x y, ends e = s(x, y) := Sym2.ind (fun x y => ⟨x, y, rfl⟩) (ends e)
  by_cases hreach : (Multigraph.graphWithout ends (insert e D)).Reachable x y
  · refine ⟨σ, fun _ _ => rfl, (card_insert_le e D).trans (by omega), fun v hv => ?_⟩
    rw [Multigraph.compOf_insert_of_reachable he hreach v] at hv ⊢
    exact h.2 v hv
  obtain ⟨hunion_xy, _⟩ := Multigraph.compOf_insert_union_of_not_reachable he heD hreach
  have hpick : ∃ a b : V, ends e = s(a, b) ∧
      ¬ (Multigraph.graphWithout ends (insert e D)).Reachable a b ∧
      (2 * #(Multigraph.compOf ends D a) ≤ Fintype.card V ∨
        Fintype.card V < 2 * #(Multigraph.compOf ends (insert e D) b)) := by
    by_cases hK : 2 * #(Multigraph.compOf ends D x) ≤ Fintype.card V
    · exact ⟨x, y, he, hreach, Or.inl hK⟩
    · have : Nonempty V := ⟨x⟩
      obtain ⟨v₀, hv₀⟩ := Multigraph.exists_giant_compOf ends
        (lt_of_le_of_lt (ENat.natCast_le_natCast.mpr ((card_insert_le e D).trans (by omega))) hk)
      have hv₀K : v₀ ∈ Multigraph.compOf ends D x := by_contra fun hnot => by
        have hdisjK := (Multigraph.compOf_eq_or_disjoint ends D v₀ x).resolve_left fun heq =>
          hnot (heq ▸ Multigraph.self_mem_compOf ends D v₀)
        have hsub := card_le_card (Multigraph.compOf_subset_of_subset (ends := ends)
          (subset_insert e D) v₀)
        have hsum : #(Multigraph.compOf ends D v₀) + #(Multigraph.compOf ends D x) ≤
            Fintype.card V := (card_union_of_disjoint hdisjK).symm.trans_le (card_le_univ _)
        omega
      rcases mem_union.1 (hunion_xy.symm ▸ hv₀K) with hv₀₁ | hv₀₂
      · rw [Multigraph.compOf_eq_of_mem hv₀₁] at hv₀
        exact ⟨y, x, he.trans Sym2.eq_swap, fun hr => hreach hr.symm, Or.inr (by omega)⟩
      · rw [Multigraph.compOf_eq_of_mem hv₀₂] at hv₀
        exact ⟨x, y, he, hreach, Or.inr (by omega)⟩
  obtain ⟨a, b, hab, hnr, hside⟩ := hpick
  obtain ⟨hunion, hdisj⟩ := Multigraph.compOf_insert_union_of_not_reachable hab heD hnr
  set Ka := Multigraph.compOf ends (insert e D) a
  set Kb := Multigraph.compOf ends (insert e D) b
  have heKa : e ∈ Multigraph.edgeCut ends Ka := (Multigraph.mem_edgeCut_of_ends_eq hab).2
    ⟨fun _ hb => hnr (Multigraph.mem_compOf.1 hb),
      fun _ => Multigraph.self_mem_compOf ends (insert e D) a⟩
  obtain ⟨bval, hbval⟩ := exists_update_parityOn_eq heKa σ (parityOn Ka χ)
  let τ := update σ e bval
  have hτD : ∀ e' ∈ D, τ e' = σ e' := fun e' he' =>
    update_of_ne (fun (h' : e' = e) => heD (h' ▸ he')) bval σ
  have hτ_cut (u : V) : parityOn (Multigraph.edgeCut ends (Multigraph.compOf ends D u)) τ =
      parityOn (Multigraph.edgeCut ends (Multigraph.compOf ends D u)) σ :=
    parityOn_congr fun e' he' => hτD e' (Multigraph.edgeCut_compOf_subset ends D u he')
  refine ⟨τ, hτD, (card_insert_le e D).trans (by omega), fun v hv => ?_⟩
  by_cases hvK : v ∈ Multigraph.compOf ends D a
  · rcases mem_union.1 (hunion.symm ▸ hvK) with hva | hvb
    · rw [Multigraph.compOf_eq_of_mem hva]
      exact hbval.symm
    · rw [Multigraph.compOf_eq_of_mem hvb] at hv ⊢
      rcases hside with hKsmall | hKbbig
      · have hKpar := (h.2 a hKsmall).trans (hτ_cut a).symm
        rw [← hunion, ← hdisj.symmDiff_eq_sup, parityOn_symmDiff,
          Multigraph.edgeCut_symmDiff, parityOn_symmDiff, hbval] at hKpar
        cases h1 : parityOn Ka χ <;> cases h2 : parityOn Kb χ <;>
          cases h3 : parityOn (Multigraph.edgeCut ends Kb) τ <;> simp_all
      · change 2 * #Kb ≤ Fintype.card V at hv
        omega
  · rw [Multigraph.compOf_insert_eq_of_not_mem_compOf hab hvK] at hv ⊢
    exact (h.2 v hv).trans (hτ_cut v).symm

private theorem smallCompParity_not_falsifies {χ : V → Bool} {k : ℕ} {σ : E → Bool}
    {D : Finset E} (hV : 2 ≤ Fintype.card V) (h : smallCompParity ends χ k σ D)
    {c : Clause E} (hc : c ∈ CNF.tseitinFormula ends χ) :
    ¬ CNF.Falsifies σ D c := by
  intro hfal
  simp only [CNF.tseitinFormula, List.mem_flatMap, mem_toList, mem_univ, true_and] at hc
  obtain ⟨v, hcv⟩ := hc
  simp only [CNF.parityOnEq, List.mem_map, mem_toList, mem_filter, mem_powerset] at hcv
  obtain ⟨A, ⟨_, hApar⟩, rfl⟩ := hcv
  let y : E → Bool := fun e => decide (e ∈ A)
  have hincSub : Multigraph.incidence ends v ⊆ D := fun e he =>
    (hfal (e, !y e) (Clause.mem_exclude.2 ⟨he, rfl⟩)).1
  have hagree : ∀ e ∈ Multigraph.incidence ends v, σ e = y e := fun e he => by
    have hne := (hfal (e, !y e) (Clause.mem_exclude.2 ⟨he, rfl⟩)).2
    cases hσe : σ e <;> cases hye : y e <;> simp_all
  have hcomp : Multigraph.compOf ends D v = {v} := by
    ext u
    rw [Multigraph.mem_compOf, mem_singleton]
    refine ⟨fun ⟨p⟩ => ?_, fun h => h ▸ .rfl⟩
    cases p with
    | nil => rfl
    | @cons _ w _ hadj _ =>
      obtain ⟨hne, e, heD, heq⟩ := hadj
      exact absurd (hincSub ((Multigraph.mem_incidence_of_ends_eq heq).2 ⟨.inl rfl, hne⟩)) heD
  have hpar := h.2 v (by rw [hcomp, card_singleton]; omega)
  rw [hcomp, parityOn_singleton, Multigraph.edgeCut_singleton, parityOn_congr hagree] at hpar
  exact hApar hpar.symm

/-- **Explicit connected-component-parity Atserias–Dalmau strategy for Tseitin formulas:**
for every connected finite multigraph `ends : E → Sym2 V` with `2 ≤ |V|`, every charge function
`χ : V → Bool`, and every `k < Multigraph.minBalancedCut ends`, the small-component parity
invariant forms a winning `k`-pebble `CNF.DuplicatorStrategy` on `CNF.tseitinFormula ends χ`. -/
def duplicatorStrategyOfLtMinBalancedCut {χ : V → Bool} {k : ℕ}
    (hconn : (Multigraph.toSimpleGraph ends).Connected) (hV : 2 ≤ Fintype.card V)
    (hk : (k : ℕ∞) < Multigraph.minBalancedCut ends) :
    CNF.DuplicatorStrategy (CNF.tseitinFormula ends χ) k where
  Mem := smallCompParity ends χ k
  nonempty := ⟨fun _ => false, ∅, Nat.zero_le k, fun v hv => by
    have hall : Multigraph.compOf ends ∅ v = univ := by
      ext u
      rw [Multigraph.mem_compOf, Multigraph.graphWithout_empty]
      exact ⟨fun _ => mem_univ u, fun _ => hconn v u⟩
    rw [hall, card_univ] at hv
    omega⟩
  card_le h := h.1
  restrict h hsub := smallCompParity_restrict ends h hsub
  extend h hlt e := smallCompParity_extend ends hk h hlt e
  not_falsifies h _ hc := smallCompParity_not_falsifies ends hV h hc

/-- **Semantic decision-tree refutation width obstruction for multigraph Tseitin formulas:**
if `3 * w < Multigraph.minBalancedCut ends` on a connected multigraph with `2 ≤ |V|`, then no
finite semantic refutation (`IsSemanticRefutation`) of `CNF.tseitinFormula ends χ` can have every
line decided by a depth-`≤ w` decision tree. -/
theorem not_isSemanticRefutation_of_three_mul_lt_minBalancedCut {χ : V → Bool} {w s : ℕ}
    (hconn : (Multigraph.toSimpleGraph ends).Connected) (hV : 2 ≤ Fintype.card V)
    (hw : (3 * w : ℕ∞) < Multigraph.minBalancedCut ends)
    {init : Set (Set (E → Bool))} {D : Fin s → Set (E → Bool)}
    (hinit : ∀ A ∈ init, ∃ c ∈ CNF.tseitinFormula ends χ, ∀ z : E → Bool, c.eval z = true → z ∈ A)
    (hD : IsSemanticRefutation init D)
    (hcomp : ∀ v : Fin s, ∃ t : DecisionTree E Bool, t.depth ≤ w ∧
      ∀ z : E → Bool, z ∈ D v ↔ t.eval z = true) : False :=
  (duplicatorStrategyOfLtMinBalancedCut ends hconn hV hw).not_isSemanticRefutation_of_depth_le
    hinit hD hcomp

/-- **Edge-expansion to semantic decision-tree refutation width lower bound:**
if a finite multigraph `ends : E → Sym2 V` with `2 ≤ |V|` has edge expansion at least `h₀`
(i.e. `h₀ * #S ≤ #(Multigraph.edgeCut ends S)` for every `S` with `1 ≤ #S` and `2 * #S ≤ |V|`),
then for every `w` satisfying `3 * w < h₀ * |V| / 3`, `CNF.tseitinFormula ends χ` admits a
`3 * w`-pebble Atserias–Dalmau `DuplicatorStrategy` and has no depth-`w` semantic decision-tree
refutation of any size. -/
theorem not_isSemanticRefutation_of_edgeExpansion {χ : V → Bool} {h₀ : ℝ} {w : ℕ}
    (hV : 2 ≤ Fintype.card V)
    (hexp : ∀ S : Finset V, 1 ≤ #S → 2 * #S ≤ Fintype.card V →
      h₀ * (#S : ℝ) ≤ #(Multigraph.edgeCut ends S))
    (hw : (3 * w : ℝ) < h₀ * (Fintype.card V : ℝ) / 3) :
    Nonempty (CNF.DuplicatorStrategy (CNF.tseitinFormula ends χ) (3 * w)) ∧
      ∀ (s : ℕ) (init : Set (Set (E → Bool))) (D : Fin s → Set (E → Bool)),
        (∀ A ∈ init, ∃ c ∈ CNF.tseitinFormula ends χ, ∀ z : E → Bool, c.eval z = true → z ∈ A) →
        IsSemanticRefutation init D →
        (∀ v : Fin s, ∃ t : DecisionTree E Bool, t.depth ≤ w ∧
          ∀ z : E → Bool, z ∈ D v ↔ t.eval z = true) → False := by
  have hh₀ : 0 < h₀ := by
    have hVpos : (0 : ℝ) < Fintype.card V := by cast_linarith
    have hmul : 0 < h₀ * (Fintype.card V : ℝ) := by
      have hw0 : (0 : ℝ) ≤ (3 * w : ℝ) := by positivity
      linarith
    exact pos_of_mul_pos_left hmul hVpos.le
  have hconn : (Multigraph.toSimpleGraph ends).Connected := by
    rw [Multigraph.connected_toSimpleGraph_iff]
    refine ⟨Fintype.card_pos_iff.1 (by omega), fun S hSne hSuniv => ?_⟩
    have hpos : ∀ T : Finset V, 1 ≤ #T → 2 * #T ≤ Fintype.card V →
        (Multigraph.edgeCut ends T).Nonempty := fun T hT1 hT2 => by
      have hTpos : (0 : ℝ) < #T := by cast_linarith
      have h1 : (0 : ℝ) < #(Multigraph.edgeCut ends T) := by
        linarith [hexp T hT1 hT2, mul_pos hh₀ hTpos]
      exact card_pos.1 (by cast_linarith)
    by_cases hle : 2 * #S ≤ Fintype.card V
    · exact hpos S hSne.card_pos hle
    · rw [← Multigraph.edgeCut_compl]
      have hcompl : #Sᶜ + #S = Fintype.card V := card_compl_add_card S
      have hlt : #S < Fintype.card V := by
        by_contra hge
        exact hSuniv (eq_univ_of_card S (le_antisymm (card_le_univ S) (not_lt.1 hge)))
      exact hpos Sᶜ (by omega) (by omega)
  have hbd : ∀ T : Finset V, Fintype.card V ≤ 3 * #T → 2 * #T ≤ Fintype.card V →
      h₀ * (Fintype.card V : ℝ) / 3 ≤ #(Multigraph.edgeCut ends T) := fun T h1 h2 => by
    have hTge : (Fintype.card V : ℝ) / 3 ≤ #T := by cast_linarith
    calc h₀ * (Fintype.card V : ℝ) / 3 = h₀ * ((Fintype.card V : ℝ) / 3) := by ring
      _ ≤ h₀ * (#T : ℝ) := mul_le_mul_of_nonneg_left hTge hh₀.le
      _ ≤ #(Multigraph.edgeCut ends T) := hexp T (by omega) h2
  obtain ⟨S, h1, h2, hcut⟩ := Multigraph.exists_card_edgeCut_eq_minBalancedCut ends hV
  have hmb : h₀ * (Fintype.card V : ℝ) / 3 ≤ #(Multigraph.edgeCut ends S) := by
    by_cases hhalf : 2 * #S ≤ Fintype.card V
    · exact hbd S h1 hhalf
    · rw [← Multigraph.edgeCut_compl]
      have hcompl : #Sᶜ + #S = Fintype.card V := card_compl_add_card S
      exact hbd Sᶜ (by omega) (by omega)
  have hw_nat : ((3 * w : ℕ) : ℕ∞) < Multigraph.minBalancedCut ends := by
    rw [← hcut, ENat.natCast_lt_natCast]
    cast_linarith
  have hw_lt : (3 * w : ℕ∞) < Multigraph.minBalancedCut ends := by simpa using hw_nat
  exact ⟨⟨duplicatorStrategyOfLtMinBalancedCut ends hconn hV hw_nat⟩,
    fun _ _ _ hinit hD hcomp =>
      not_isSemanticRefutation_of_three_mul_lt_minBalancedCut ends hconn hV hw_lt hinit hD hcomp⟩

/-- **Unconditional expander Tseitin semantic decision-tree refutation lower bound family:**
for every `n ≥ 2` and `w : ℕ` with `54000 * w < n`, there exist a connected multigraph
`ends : Fin m → Sym2 (Fin n)` (`m ≤ 120 * n`) and charge `χ : Fin n → Bool` whose Tseitin formula
`φ = CNF.tseitinFormula ends χ` is unsatisfiable, has at most `2 ^ 120 * n` clauses of length at
most `120`, admits a `3 * w`-pebble Atserias–Dalmau `DuplicatorStrategy`, and has no depth-`w`
`IsSemanticRefutation` of any size. -/
theorem exists_expander_duplicatorStrategy_and_not_isSemanticRefutation (n w : ℕ)
    (hn : 2 ≤ n) (hw : 54000 * w < n) :
    ∃ m ≤ 120 * n, ∃ (ends : Fin m → Sym2 (Fin n)) (χ : Fin n → Bool),
      let φ := CNF.tseitinFormula ends χ
      (Multigraph.toSimpleGraph ends).Connected ∧
      φ.length ≤ 2 ^ 120 * n ∧ (∀ c ∈ φ, c.length ≤ 120) ∧ ¬ φ.Satisfiable ∧
      Nonempty (CNF.DuplicatorStrategy φ (3 * w)) ∧
      ∀ (s : ℕ) (init : Set (Set (Fin m → Bool))) (D : Fin s → Set (Fin m → Bool)),
        (∀ A ∈ init, ∃ c ∈ φ, ∀ z : Fin m → Bool, c.eval z = true → z ∈ A) →
        IsSemanticRefutation init D →
        (∀ v : Fin s, ∃ t : DecisionTree (Fin m) Bool, t.depth ≤ w ∧
          ∀ z : Fin m → Bool, z ∈ D v ↔ t.eval z = true) → False := by
  obtain ⟨m, hm, ends, χ, _, hconn, hmb, hlen, hclen, _, hunsat⟩ :=
    exists_expander_tseitinFormula n hn
  have hV : 2 ≤ Fintype.card (Fin n) := by simpa using hn
  obtain ⟨S, -, -, hS⟩ := Multigraph.exists_card_edgeCut_eq_minBalancedCut ends hV
  have hmb_nat : n ≤ 18000 * #(Multigraph.edgeCut ends S) := by
    rw [← hS] at hmb
    exact_mod_cast hmb
  have hw_lt : ((3 * w : ℕ) : ℕ∞) < Multigraph.minBalancedCut ends := by
    rw [← hS, ENat.natCast_lt_natCast]
    omega
  have hw_lt' : (3 * w : ℕ∞) < Multigraph.minBalancedCut ends := by simpa using hw_lt
  exact ⟨m, hm, ends, χ, hconn, hlen, hclen, hunsat,
    ⟨duplicatorStrategyOfLtMinBalancedCut ends hconn hV hw_lt⟩,
    fun _ _ _ hinit hD hcomp =>
      not_isSemanticRefutation_of_three_mul_lt_minBalancedCut ends hconn hV hw_lt' hinit hD hcomp⟩

end MultigraphComponents

end Tseitin

end Cslib.Logic.PL

end
