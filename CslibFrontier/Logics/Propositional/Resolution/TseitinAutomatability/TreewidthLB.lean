/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.Resolution.Regular
public import CslibFrontier.Logics.Propositional.Resolution.TotalSpace
public import CslibFrontier.Logics.Propositional.Resolution.TseitinAutomatability.TreewidthLB.SubgraphMonotonicity
import CslibFrontier.Foundations.Combinatorics.Multigraph.CutSpace
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.TreeDecomposition.Bounds
import CslibFrontier.Logics.Propositional.Resolution.TreeLikeSpace
import CslibFrontier.Logics.Propositional.Resolution.TseitinAutomatability.TreewidthLB.RegularBridgelessLB
import CslibFrontier.Tactic.FinsetCard

/-!
# Treewidth lower bounds for Resolution and regular Resolution on Tseitin formulas

Treewidth-parameterized proof-complexity lower bounds for canonical Tseitin formulas
`Cslib.Logic.PL.CNF.tseitinFormula ends χ` on **arbitrary connected finite multigraphs**,
following [ItsyksonSmirnov2026] and generalizing the expander-only bounds of
`CslibFrontier.Logics.Propositional.Resolution.TseitinExpander`:

1. **Unconditional Resolution width lower bound (`treewidth_le_four_mul_of_refutableInWidth`):**
   On every connected finite multigraph `ends : E → Sym2 V` with no maximum-degree or
   bridgelessness restriction, every unrestricted Resolution refutation of `tseitinFormula ends χ`
   of width `w` satisfies `(toSimpleGraph ends).treewidth ≤ 4 * w`.
2. **Space, total-space, tree-like size, and subgraph-BSW general Resolution lower bounds:**
   - Clause space: `tw(G) ≤ 4 * (s + Δ - 3)` in `ℕ` (when `s + Δ < 3`, truncated `ℕ`-subtraction
     evaluates to `0`, and width `0` forces `tw(G) = 0`; equivalently `tw(G) + 12 ≤ 4 * (s + Δ)`
     when `3 ≤ s + Δ`) (`treewidth_le_of_refutableInSpace`);
   - Total space: `tw(G) ≤ 4 * (2 * Δ + Nat.sqrt (8 * t))`
     (`treewidth_le_of_refutableInTotalSpace`);
   - Tree-like Resolution size: `2 ^ ((tw(G) + 3) / 4 - Δ) ≤ d.size + 1`
     (`two_pow_treewidth_le_treeLike_size`);
   - Connected-subgraph monotonicity for both general and regular Resolution
     (`refutableInSize_of_subgraph`, `regularRefutableInSize_of_subgraph` from
     `TreewidthLB.SubgraphMonotonicity`), yielding the subgraph-compressed Ben-Sasson–Wigderson
     lower bound `exp (((tw(H) + 3) / 4 - Δ_H - 2)² / (8 * |E_H|)) ≤ s` for every connected
     subgraph `H` (`exp_subgraph_treewidth_le_of_refutableInSize`).
3. **Unconditional `2 ^ Ω(tw(G))` regular Resolution size lower bound on arbitrary connected
   multigraphs (`two_pow_treewidth_le_of_regularRefutableInSize`):**
   Every regular Resolution refutation (`CNF.RegularRefutableInSize`) of an odd-charge Tseitin
   formula on any connected multigraph `ends` has size at least
   `2 ^ (((toSimpleGraph ends).treewidth - 1) / 12)` — with **no** maximum-degree loss, **no**
   `1 / log |V|` loss, and **no** bridgelessness assumption. Proved by bridge-block reduction
   (`treewidth_le_max_of_bridgeCut` + `regularRefutableInSize_of_subgraph`) to bridgeless blocks,
   followed by top-down exact coset counting over single-defect Tseitin assignments
   (`TreewidthLB.RegularDAG`, `TreewidthLB.RegularBridgelessLB`).

### Source → Lean mapping

* **Canonical models:** `Cslib.Logic.PL.CNF.tseitinFormula ends χ` over connected finite
  multigraphs `ends : E → Sym2 V` (`Multigraph.toSimpleGraph ends`, `Multigraph.incidence`),
  `SimpleGraph.treewidth`, general Resolution (`CNF.RefutableInWidth`, `CNF.RefutableInSpace`,
  `CNF.RefutableInTotalSpace`, `CNF.Derivation`, `CNF.RefutableInSize`), and regular Resolution
  (`CNF.ResolutionDAG` with `IsRegular` / `CNF.RegularRefutableInSize`).
* **Exact proved constants and degree dependence:**
  - Width: `tw(G) ≤ 4 * w` (degree-free);
  - Clause space: `tw(G) ≤ 4 * (s + Δ - 3)` in `ℕ` (truncated to `0` when `s + Δ < 3`, forcing
    `tw(G) = 0`; linear in max non-loop degree `Δ`);
  - Total space: `tw(G) ≤ 4 * (2 * Δ + Nat.sqrt (8 * t))`;
  - Tree-like size: `2 ^ ((tw(G) + 3) / 4 - Δ) ≤ d.size + 1`;
  - Subgraph Ben-Sasson–Wigderson size: `exp (((tw(H) + 3) / 4 - Δ_H - 2)² / (8 * #ES)) ≤ s`;
  - Regular Resolution size: `2 ^ ((tw(G) - 1) / 12) ≤ s` (degree-free, no bridgelessness
    assumption).

### Scope note

This module proves the unconditional width lower bound `tw(G) / 4` (and space / total-space /
tree-like size / subgraph-BSW size bounds) for unrestricted Resolution, and the unconditional
degree-free `2 ^ ((tw(G) - 1) / 12)` size lower bound for **regular** Resolution on arbitrary
connected multigraphs. An unconditional `2 ^ Ω(tw(G))` size lower bound for unrestricted DAG
Resolution on arbitrary non-expanding (e.g. planar) graphs is not proved in this module.

## Main results

* `Cslib.Logic.PL.Tseitin.treewidth_le_four_mul_of_refutableInWidth`
* `Cslib.Logic.PL.Tseitin.treewidth_le_of_refutableInSpace`
* `Cslib.Logic.PL.Tseitin.treewidth_le_of_refutableInTotalSpace`
* `Cslib.Logic.PL.Tseitin.two_pow_treewidth_le_treeLike_size`
* `Cslib.Logic.PL.Tseitin.refutableInSize_of_subgraph`
* `Cslib.Logic.PL.Tseitin.regularRefutableInSize_of_subgraph`
* `Cslib.Logic.PL.Tseitin.exp_treewidth_le_of_refutableInSize`
* `Cslib.Logic.PL.Tseitin.exp_subgraph_treewidth_le_of_refutableInSize`
* `Cslib.Logic.PL.Tseitin.two_pow_treewidth_le_of_regularRefutableInSize`

## References

* [D. Itsykson, P. Smirnov, *Resolution Is Automatable on Tseitin Formulas*,
  ECCC TR26-332][ItsyksonSmirnov2026]
* [E. Ben-Sasson, A. Wigderson, *Short proofs are narrow—resolution made
  simple*][BenSassonWigderson2001]
* [A. Atserias, V. Dalmau, *A combinatorial characterization of resolution
  width*][AtseriasDalmau2008]
* [J. L. Esteban, J. Torán, *Space bounds for resolution*][EstebanToran2001]
-/

public section

namespace Cslib.Logic.PL.Tseitin

open Finset SimpleGraph Cslib.Multigraph

/-! ### 1. Unconditional Resolution width, space, and tree-like lower bounds via treewidth -/

section WidthBounds

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- Minimum number of `W`-vertices in a vertex subset whose parity constraints imply `c`. -/
private noncomputable def μOn (ends : E → Sym2 V) (χ : V → Bool) (W : Finset V) (c : Clause E) :
    ℕ :=
  sInf {m | ∃ S : Finset V, (S ∩ W).card = m ∧ Implies ends χ S c}

omit [Fintype V] [DecidableEq E] in
private theorem μOn_le {ends : E → Sym2 V} {χ : V → Bool} {W S : Finset V} {c : Clause E}
    (h : Implies ends χ S c) : μOn ends χ W c ≤ (S ∩ W).card :=
  Nat.sInf_le ⟨S, rfl, h⟩

omit [DecidableEq E] in
private theorem exists_min_of_implies_univ {ends : E → Sym2 V} {χ : V → Bool} {W : Finset V}
    {c : Clause E} (h : Implies ends χ Finset.univ c) :
    ∃ S : Finset V, (S ∩ W).card = μOn ends χ W c ∧ Implies ends χ S c ∧
      ∀ v ∈ S, ¬ Implies ends χ (S.erase v) c := by
  classical
  have hne : {m | ∃ S : Finset V, (S ∩ W).card = m ∧ Implies ends χ S c}.Nonempty :=
    ⟨_, Finset.univ, rfl, h⟩
  obtain ⟨S₀, hS₀W, hS₀imp⟩ := Nat.sInf_mem hne
  let cand : Finset (Finset V) :=
    Finset.univ.filter fun S => (S ∩ W).card = μOn ends χ W c ∧ Implies ends χ S c
  obtain ⟨S, hScand, hSmin⟩ := Finset.exists_min_image cand Finset.card
    ⟨S₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, hS₀W, hS₀imp⟩⟩
  obtain ⟨-, hSW, hSimp⟩ := Finset.mem_filter.1 hScand
  refine ⟨S, hSW, hSimp, fun v hv hvimp => ?_⟩
  have hle := μOn_le (W := W) hvimp
  have hsub : (S.erase v ∩ W).card ≤ (S ∩ W).card :=
    Finset.card_le_card (Finset.inter_subset_inter_right (Finset.erase_subset v S))
  have heq : (S.erase v ∩ W).card = μOn ends χ W c := by omega
  have hmem : S.erase v ∈ cand := Finset.mem_filter.2 ⟨Finset.mem_univ _, heq, hvimp⟩
  have hcard : S.card ≤ (S.erase v).card := hSmin (S.erase v) hmem
  finset_card

private theorem implies_univ_of_isProof {ends : E → Sym2 V} {χ : V → Bool}
    {ls : List (Clause E)} (h : (CNF.tseitinFormula ends χ).IsProof ls)
    {c : Clause E} (hc : c ∈ ls) : Implies ends χ Finset.univ c :=
  fun σ hσ => (h.derives hc).eval_eq_true
    ((CNF.eval_tseitinFormula_eq_true_iff σ).2 fun v => hσ v (Finset.mem_univ v))

private theorem one_le_width_of_pos_treewidth {ends : E → Sym2 V} {χ : V → Bool}
    (hG : (toSimpleGraph ends).Connected) {w : ℕ}
    (h : (CNF.tseitinFormula ends χ).RefutableInWidth w)
    (htw : 0 < (toSimpleGraph ends).treewidth) : 1 ≤ w := by
  by_contra hw0
  have hwz : w = 0 := by omega
  subst hwz
  obtain ⟨ls, hpf, hnil, hwidth⟩ := h
  have hmem_ax : ∀ {ls₀ : List (Clause E)}, (CNF.tseitinFormula ends χ).IsProof ls₀ →
      ∀ d ∈ ls₀, ∃ c ∈ CNF.tseitinFormula ends χ, c ∈ ls₀ := by
    intro ls₀ hpf₀
    induction hpf₀ with
    | nil =>
      intro _ hd
      cases hd
    | @mem _ c _ hc _ =>
      intro _ _
      exact ⟨c, hc, List.mem_cons_self⟩
    | @resolvent _ c₁ _ _ _ h₁ _ _ _ ih₀ =>
      intro _ _
      obtain ⟨c, hcφ, hcls⟩ := ih₀ c₁ h₁
      exact ⟨c, hcφ, List.mem_cons_of_mem _ hcls⟩
  obtain ⟨c, hcφ, hcls⟩ := hmem_ax hpf [] hnil
  have hc0 : c.toFinset.card = 0 := Nat.le_zero.1 (hwidth c hcls)
  rw [Finset.card_eq_zero] at hc0
  have hcnil : c = [] := List.eq_nil_iff_forall_not_mem.2 fun l hl =>
    Finset.notMem_empty l (hc0 ▸ List.mem_toFinset.2 hl)
  obtain ⟨v, hv⟩ := CNF.mem_tseitinFormula.1 hcφ
  obtain ⟨y, hy⟩ := CNF.exists_eq_exclude_of_mem_parityOnEq hv
  have hinc_empty : incidence ends v = ∅ := by
    ext e
    simp only [Finset.notMem_empty, iff_false]
    intro he
    have hmem : (e, !y e) ∈ c := hy ▸ Clause.mem_exclude.2 ⟨he, rfl⟩
    rw [hcnil] at hmem
    cases hmem
  have hGbot : toSimpleGraph ends = ⊥ := by
    ext x y
    simp only [SimpleGraph.bot_adj, iff_false]
    intro hxy
    have hzv : ∃ z : V, z ≠ v := by
      by_cases hx : x = v
      · exact ⟨y, fun hy => hxy.ne (hx.trans hy.symm)⟩
      · exact ⟨x, hx⟩
    obtain ⟨z, hzv⟩ := hzv
    obtain ⟨p⟩ := hG.preconnected v z
    cases p with
    | nil => exact hzv rfl
    | @cons _ u _ hvu _ =>
      obtain ⟨⟨e, heends⟩, hne⟩ := (SimpleGraph.fromEdgeSet_adj _).1 hvu
      have heinc : e ∈ incidence ends v := (mem_incidence_of_ends_eq heends).2 ⟨Or.inl rfl, hne⟩
      rw [hinc_empty] at heinc
      exact Finset.notMem_empty e heinc
  rw [hGbot, SimpleGraph.treewidth_bot] at htw
  omega

private theorem exists_mid_μOn_of_isProof {ends : E → Sym2 V} {χ : V → Bool} {W : Finset V}
    {w : ℕ} (hw_pos : 1 ≤ w) {ls : List (Clause E)}
    (hpf : (CNF.tseitinFormula ends χ).IsProof ls) :
    (∀ c ∈ ls, μOn ends χ W c ≤ w) ∨
      ∃ c ∈ ls, w < μOn ends χ W c ∧ μOn ends χ W c ≤ 2 * w := by
  induction hpf with
  | nil => exact Or.inl (by simp)
  | @mem ls' c _ hc ih =>
    refine ih.elim (fun hall => ?_) fun ⟨d, hd, hd'⟩ =>
      Or.inr ⟨d, List.mem_cons_of_mem _ hd, hd'⟩
    obtain ⟨v, hv⟩ := CNF.mem_tseitinFormula.1 hc
    have hvimp : Implies ends χ {v} c := fun σ hσ =>
      (CNF.eval_eq_true_iff σ _).1
        ((CNF.eval_parityOnEq_eq_true_iff _ _ σ).2 (hσ v (Finset.mem_singleton_self v))) c hv
    have hμ1 : μOn ends χ W c ≤ 1 :=
      (μOn_le hvimp).trans ((Finset.card_le_card Finset.inter_subset_left).trans
        (Finset.card_singleton v).le)
    exact Or.inl (List.forall_mem_cons.2 ⟨hμ1.trans hw_pos, hall⟩)
  | @resolvent ls' c₁ c₂ e hp h₁ h₂ _ _ ih =>
    refine ih.elim (fun hall => ?_) fun ⟨d, hd, hd'⟩ =>
      Or.inr ⟨d, List.mem_cons_of_mem _ hd, hd'⟩
    obtain ⟨S₁, hS₁W, hi₁, -⟩ :=
      exists_min_of_implies_univ (W := W) (implies_univ_of_isProof hp h₁)
    obtain ⟨S₂, hS₂W, hi₂, -⟩ :=
      exists_min_of_implies_univ (W := W) (implies_univ_of_isProof hp h₂)
    have hsub : μOn ends χ W (c₁.resolvent c₂ e) ≤ μOn ends χ W c₁ + μOn ends χ W c₂ := by
      calc μOn ends χ W (c₁.resolvent c₂ e)
          ≤ ((S₁ ∪ S₂) ∩ W).card := μOn_le (hi₁.resolvent hi₂ e)
        _ = ((S₁ ∩ W) ∪ (S₂ ∩ W)).card := by rw [Finset.union_inter_distrib_right]
        _ ≤ (S₁ ∩ W).card + (S₂ ∩ W).card := Finset.card_union_le _ _
        _ = μOn ends χ W c₁ + μOn ends χ W c₂ := by rw [hS₁W, hS₂W]
    have h1 := hall c₁ h₁
    have h2 := hall c₂ h₂
    by_cases hw : μOn ends χ W (c₁.resolvent c₂ e) ≤ w
    · exact Or.inl (List.forall_mem_cons.2 ⟨hw, hall⟩)
    · exact Or.inr ⟨_, List.mem_cons_self, by omega, by omega⟩

/-- **Unconditional Resolution width lower bound in terms of treewidth**, following
[ItsyksonSmirnov2026]: on every connected finite multigraph `ends` (with no degree or
bridgelessness restriction), every Resolution refutation of `CNF.tseitinFormula ends χ` of width
`w` satisfies `(toSimpleGraph ends).treewidth ≤ 4 * w`. -/
theorem treewidth_le_four_mul_of_refutableInWidth {ends : E → Sym2 V} {χ : V → Bool}
    (hG : (toSimpleGraph ends).Connected) {w : ℕ}
    (h : (CNF.tseitinFormula ends χ).RefutableInWidth w) :
    (toSimpleGraph ends).treewidth ≤ 4 * w := by
  classical
  by_contra hlt
  push Not at hlt
  obtain ⟨W, hW⟩ := SimpleGraph.exists_isInseparable_of_lt_treewidth hlt
  have hw_pos : 1 ≤ w := one_le_width_of_pos_treewidth hG h (by omega)
  obtain ⟨ls, hpf, hnil, hwidth⟩ := h
  rcases exists_mid_μOn_of_isProof (W := W) hw_pos hpf with hall | ⟨c, hc, hlo, hhi⟩
  · obtain ⟨S, hSW, himp, -⟩ :=
      exists_min_of_implies_univ (W := W) (implies_univ_of_isProof hpf hnil)
    have hSuniv : S = Finset.univ := by
      by_contra hne
      obtain ⟨σ, hσ⟩ := exists_forall_mem_parityOn_incidence_eq hG χ hne
      exact Bool.false_ne_true (himp σ hσ)
    have hle := hall [] hnil
    rw [← hSW, hSuniv, Finset.univ_inter, hW.1] at hle
    omega
  · obtain ⟨S, hSW, himp, hmin⟩ :=
      exists_min_of_implies_univ (W := W) (implies_univ_of_isProof hpf hc)
    let f (e : E) : Literal E :=
      if he : e ∈ edgeCut ends S then
        (e, Classical.choose (exists_mem_of_mem_edgeCut himp hmin he))
      else (e, false)
    have hcut_le : (edgeCut ends S).card ≤ w :=
      (Finset.card_le_card_of_injOn f
        (fun e he => by
          have he' : e ∈ edgeCut ends S := Finset.mem_coe.1 he
          simp only [f, he', ↓reduceDIte]
          exact List.mem_toFinset.2
            (Classical.choose_spec (exists_mem_of_mem_edgeCut himp hmin he')))
        (fun e₁ he₁ e₂ he₂ heq => by
          have he₁' : e₁ ∈ edgeCut ends S := Finset.mem_coe.1 he₁
          have he₂' : e₂ ∈ edgeCut ends S := Finset.mem_coe.1 he₂
          simp only [f, he₁', he₂', ↓reduceDIte] at heq
          exact congrArg Prod.fst heq)).trans (hwidth c hc)
    exact absurd hcut_le
      (not_le.2 (lt_card_edgeCut_of_isInseparable hW (hSW.symm ▸ hlo) (hSW.symm ▸ hhi)))

/-- **Clause-space lower bound via treewidth**: on every connected multigraph of max degree `Δ`,
every Resolution refutation of `tseitinFormula ends χ` in clause space `s` satisfies the
`ℕ`-truncated bound `tw(G) ≤ 4 * (s + Δ - 3)`. When `s + Δ < 3`, Lean's truncated `ℕ`-subtraction
gives `4 * (s + Δ - 3) = 0`, which still holds because `h.refutableInWidth` yields refutation
width `0` and forces `tw(G) = 0`; when `3 ≤ s + Δ`, this is `tw(G) + 12 ≤ 4 * (s + Δ)`. -/
theorem treewidth_le_of_refutableInSpace {ends : E → Sym2 V} {χ : V → Bool}
    (hG : (toSimpleGraph ends).Connected) {Δ s : ℕ}
    (hΔ : ∀ v : V, (incidence ends v).card ≤ Δ)
    (h : (CNF.tseitinFormula ends χ).RefutableInSpace s) :
    (toSimpleGraph ends).treewidth ≤ 4 * (s + Δ - 3) :=
  treewidth_le_four_mul_of_refutableInWidth hG <| h.refutableInWidth fun _ hc =>
    (List.toFinset_card_le _).trans (CNF.length_le_of_mem_tseitinFormula hΔ hc)

/-- **Total-space lower bound via treewidth**: on every connected multigraph of max degree `Δ`,
every Resolution refutation of `tseitinFormula ends χ` in total space `t` satisfies
`tw(G) ≤ 4 * (2 * Δ + Nat.sqrt (8 * t))`. -/
theorem treewidth_le_of_refutableInTotalSpace {ends : E → Sym2 V} {χ : V → Bool}
    (hG : (toSimpleGraph ends).Connected) {Δ t : ℕ}
    (hΔ : ∀ v : V, (incidence ends v).card ≤ Δ)
    (h : (CNF.tseitinFormula ends χ).RefutableInTotalSpace t) :
    (toSimpleGraph ends).treewidth ≤ 4 * (2 * Δ + Nat.sqrt (8 * t)) :=
  treewidth_le_four_mul_of_refutableInWidth hG <| h.refutableInWidth fun _ hc =>
    (List.toFinset_card_le _).trans (CNF.length_le_of_mem_tseitinFormula hΔ hc)

/-- **Exponential tree-like Resolution size lower bound via treewidth**: on every connected
multigraph of max degree `Δ`, every tree-like refutation `d` of `tseitinFormula ends χ` satisfies
`2 ^ ((tw(G) + 3) / 4 - Δ) ≤ d.size + 1`. -/
theorem two_pow_treewidth_le_treeLike_size {ends : E → Sym2 V} {χ : V → Bool}
    (hG : (toSimpleGraph ends).Connected) {Δ : ℕ}
    (hΔ : ∀ v : V, (incidence ends v).card ≤ Δ)
    (d : (CNF.tseitinFormula ends χ).Derivation []) :
    2 ^ (((toSimpleGraph ends).treewidth + 3) / 4 - Δ) ≤ d.size + 1 := by
  by_cases hpos : ((toSimpleGraph ends).treewidth + 3) / 4 - Δ = 0
  · rw [hpos, pow_zero]
    omega
  · refine d.two_pow_le_size_add_one fun hspace => ?_
    have htw := treewidth_le_of_refutableInSpace hG hΔ hspace
    omega

/-- **Ben-Sasson–Wigderson size lower bound via treewidth** on any connected multigraph `ends`
with max degree `Δ` and `Δ + 2 ≤ (tw(G) + 3) / 4`. -/
theorem exp_treewidth_le_of_refutableInSize {ends : E → Sym2 V} {χ : V → Bool}
    (hG : (toSimpleGraph ends).Connected) {Δ N s : ℕ}
    (hΔ : ∀ v : V, (incidence ends v).card ≤ Δ) (hN : Fintype.card E ≤ N)
    (hke : Δ + 2 ≤ ((toSimpleGraph ends).treewidth + 3) / 4)
    (hs : (CNF.tseitinFormula ends χ).RefutableInSize s) :
    Real.exp (((((toSimpleGraph ends).treewidth + 3) / 4 : ℕ) - Δ - 2 : ℝ) ^ 2 / (8 * N)) ≤ s :=
  CNF.exp_le_of_refutableInSize
    (fun c hc => (List.toFinset_card_le c).trans (CNF.length_le_of_mem_tseitinFormula hΔ hc))
    (CNF.card_toFinset_vars_tseitinFormula_le.trans hN)
    (fun _ hw => by
      have := treewidth_le_four_mul_of_refutableInWidth hG hw
      omega)
    hke hs

/-- **Subgraph-compressed Ben-Sasson–Wigderson lower bound**: for any connected multigraph `ends`
and any connected subgraph `(S, ES)` with max degree `Δ_H` and `Δ_H + 2 ≤ (tw(H) + 3) / 4`, every
unrestricted Resolution refutation of `tseitinFormula ends χ` has size at least
`exp (((tw(H) + 3) / 4 - Δ_H - 2)² / (8 * #ES))`. -/
theorem exp_subgraph_treewidth_le_of_refutableInSize {ends : E → Sym2 V}
    (hG : (toSimpleGraph ends).Connected) {χ : V → Bool}
    {S : Finset V} {ES : Finset E}
    (hES : ∀ e ∈ ES, ∀ v : V, v ∈ ends e → v ∈ S)
    (hHconn : (toSimpleGraph (subgraphEnds hES)).Connected)
    {ΔH s : ℕ} (hΔH : ∀ v : {v // v ∈ S}, (incidence (subgraphEnds hES) v).card ≤ ΔH)
    (hke : ΔH + 2 ≤ ((toSimpleGraph (subgraphEnds hES)).treewidth + 3) / 4)
    (hs : (CNF.tseitinFormula ends χ).RefutableInSize s) :
    Real.exp (((((toSimpleGraph (subgraphEnds hES)).treewidth + 3) / 4 : ℕ) - ΔH - 2 : ℝ) ^ 2 /
      (8 * ES.card)) ≤ s := by
  have hSne : S.Nonempty := by
    obtain ⟨⟨v, hv⟩⟩ := hHconn.nonempty
    exact ⟨v, hv⟩
  obtain ⟨χS, -, hs'⟩ := refutableInSize_of_subgraph hG hSne hES hs
  have hcard : Fintype.card {e // e ∈ ES} ≤ ES.card := by simp
  exact exp_treewidth_le_of_refutableInSize hHconn hΔH hcard hke hs'

end WidthBounds

/-! ### 2. Unconditional `2 ^ Ω(tw(G))` regular Resolution size lower bound -/

section RegularLowerBound

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

omit [DecidableEq E] in
private theorem adj_subgraphEnds_of_adj {ends : E → Sym2 V} (S : Finset V)
    {r s : V} (hrS : r ∈ S) (hsS : s ∈ S) (hrs : (toSimpleGraph ends).Adj r s) :
    let ES := Finset.univ.filter fun f : E => ∀ v : V, v ∈ ends f → v ∈ S
    (toSimpleGraph (subgraphEnds (ends := ends) (S := S) (ES := ES)
      fun _ hf => (Finset.mem_filter.1 hf).2)).Adj ⟨r, hrS⟩ ⟨s, hsS⟩ := by
  classical
  intro ES
  obtain ⟨⟨f, hfends⟩, hne⟩ := (SimpleGraph.fromEdgeSet_adj _).1 hrs
  have hES : ∀ g ∈ ES, ∀ v : V, v ∈ ends g → v ∈ S := fun _ hg => (Finset.mem_filter.1 hg).2
  have hfES : f ∈ ES := Finset.mem_filter.2 ⟨Finset.mem_univ f, fun w hw => by
    rw [hfends, Sym2.mem_iff] at hw
    exact hw.elim (· ▸ hrS) (· ▸ hsS)⟩
  rw [toSimpleGraph, SimpleGraph.fromEdgeSet_adj]
  refine ⟨⟨⟨f, hfES⟩, ?_⟩, fun h => hne (congrArg Subtype.val h)⟩
  have hm := subgraphEnds_map hES ⟨f, hfES⟩
  rw [hfends] at hm
  exact Sym2.map.injective Subtype.val_injective hm

omit [DecidableEq E] in
/-- Helper: if `edgeCut ends S = {e}` on a connected multigraph `ends`, then the induced
sub-multigraph on `S` is connected. -/
private theorem connected_of_bridge_side {ends : E → Sym2 V} (hG : (toSimpleGraph ends).Connected)
    {S : Finset V} (hSne : S.Nonempty) {e : E} (hcut : edgeCut ends S = {e}) :
    let ES := Finset.univ.filter fun f : E => ∀ v : V, v ∈ ends f → v ∈ S
    (toSimpleGraph (subgraphEnds (ends := ends) (S := S) (ES := ES)
      fun _ hf => (Finset.mem_filter.1 hf).2)).Connected := by
  classical
  intro ES
  have hES : ∀ f ∈ ES, ∀ v : V, v ∈ ends f → v ∈ S := fun _ hf => (Finset.mem_filter.1 hf).2
  obtain ⟨s₀, hs₀⟩ := hSne
  have : Nonempty {v // v ∈ S} := ⟨⟨s₀, hs₀⟩⟩
  refine SimpleGraph.Connected.mk fun ⟨u, hu⟩ ⟨v, hv⟩ => ?_
  obtain ⟨p, hp⟩ := hG.exists_isPath u v
  have hcut_eq : ∀ {x y : V}, (toSimpleGraph ends).Adj x y → x ∈ S → y ∉ S →
      s(x, y) = ends e := fun {x y} hxy hx hy => by
    obtain ⟨⟨f, hfends⟩, -⟩ := (SimpleGraph.fromEdgeSet_adj _).1 hxy
    have hfcut : f ∈ edgeCut ends S :=
      (mem_edgeCut_of_ends_eq hfends).2 ⟨fun _ => hy, fun _ => hx⟩
    rw [hcut, Finset.mem_singleton] at hfcut
    exact hfends.symm.trans (congrArg ends hfcut)
  have hcross_out : ∀ {a b : V} (q : (toSimpleGraph ends).Walk a b),
      a ∈ S → b ∉ S → ends e ∈ q.edges := by
    intro a b q
    induction q with
    | nil => exact fun ha hb => absurd ha hb
    | @cons x y z hxy q' ih =>
      intro hx hz
      by_cases hy : y ∈ S
      · exact List.mem_cons_of_mem _ (ih hy hz)
      · exact (hcut_eq hxy hx hy) ▸ List.mem_cons_self
  have hno_leave : ∀ {a b : V} (q : (toSimpleGraph ends).Walk a b),
      q.edges.Nodup → a ∈ S → b ∈ S → ∀ x ∈ q.support, x ∈ S := by
    intro a b q
    induction q with
    | nil =>
      intro _ ha _ x hx
      rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hx
      exact hx ▸ ha
    | @cons x y z hxy q' ih =>
      intro hnd hx hz w hw
      rw [SimpleGraph.Walk.edges_cons, List.nodup_cons] at hnd
      by_cases hy : y ∈ S
      · rcases List.mem_cons.1 hw with rfl | hw'
        · exact hx
        · exact ih hnd.2 hy hz w hw'
      · have heq := hcut_eq hxy hx hy
        have hback := hcross_out q'.reverse hz hy
        rw [SimpleGraph.Walk.edges_reverse, List.mem_reverse, ← heq] at hback
        exact absurd hback hnd.1
  have hstay := hno_leave p hp.edges_nodup hu hv
  have hlift : ∀ {a b : V} (q : (toSimpleGraph ends).Walk a b) (hq : ∀ x ∈ q.support, x ∈ S),
      (toSimpleGraph (subgraphEnds hES)).Reachable
        ⟨a, hq a q.start_mem_support⟩ ⟨b, hq b q.end_mem_support⟩ := by
    intro a b q hq
    induction q with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons r s t hrs q' ih =>
      have hadj := adj_subgraphEnds_of_adj S
        (hq r List.mem_cons_self) (hq s (List.mem_cons_of_mem r q'.start_mem_support)) hrs
      exact hadj.reachable.trans (ih fun x hx => hq x (List.mem_cons_of_mem r hx))
  exact hlift p hstay

omit [DecidableEq E] in
private theorem treewidth_induce_le_subgraphEnds {ends : E → Sym2 V} (T : Finset V) :
    let ET := Finset.univ.filter fun f : E => ∀ v : V, v ∈ ends f → v ∈ T
    ((toSimpleGraph ends).induce (T : Set V)).treewidth ≤
      (toSimpleGraph (subgraphEnds (ends := ends) (S := T) (ES := ET)
        fun _ hf => (Finset.mem_filter.1 hf).2)).treewidth :=
  SimpleGraph.treewidth_mono fun ⟨_, ha⟩ ⟨_, hb⟩ hab => adj_subgraphEnds_of_adj T ha hb hab

/-- **Unconditional `2 ^ Ω(tw(G))` regular Resolution size lower bound on arbitrary connected
multigraphs**, following [ItsyksonSmirnov2026]: for every connected finite multigraph `ends` and
charge `χ`, every regular Resolution refutation of `CNF.tseitinFormula ends χ` of size `s`
satisfies `2 ^ (((toSimpleGraph ends).treewidth - 1) / 12) ≤ s`, with no maximum-degree or
bridgelessness assumption. -/
theorem two_pow_treewidth_le_of_regularRefutableInSize.{uV, uE}
    {V : Type uV} {E : Type uE} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {ends : E → Sym2 V} (hG : (toSimpleGraph ends).Connected) {χ : V → Bool} {s : ℕ}
    (h : (CNF.tseitinFormula ends χ).RegularRefutableInSize s) :
    2 ^ (((toSimpleGraph ends).treewidth - 1) / 12) ≤ s := by
  classical
  suffices hgen : ∀ n : ℕ, ∀ (V' : Type uV) (E' : Type uE) [Fintype V'] [DecidableEq V']
      [Fintype E'] [DecidableEq E'] (ends' : E' → Sym2 V') (χ' : V' → Bool),
      Fintype.card V' ≤ n →
      (toSimpleGraph ends').Connected →
      (CNF.tseitinFormula ends' χ').RegularRefutableInSize s →
      2 ^ (((toSimpleGraph ends').treewidth - 1) / 12) ≤ s from
    hgen (Fintype.card V) V E ends χ le_rfl hG h
  intro n
  induction n with
  | zero =>
    intro V' E' _ _ _ _ ends' χ' hcard hG' _
    have := Fintype.card_pos_iff.2 hG'.nonempty
    omega
  | succ n ih =>
    intro V' E' _ _ _ _ ends' χ' hcard hG' hreg
    set tw := (toSimpleGraph ends').treewidth
    by_cases hsmall : tw ≤ 12
    · rw [Nat.div_eq_of_lt (by omega), pow_zero]
      obtain ⟨P, _, hsize⟩ := hreg
      have : 0 < P.size := Fin.pos P.root
      omega
    · by_cases hbr : IsBridgeless ends'
      · have hodd' : Cslib.parityOn Finset.univ χ' = true :=
          Bool.eq_true_of_not_eq_false fun hfalse =>
            (CNF.exists_refutableInSize_iff_not_satisfiable.1 ⟨_, hreg.refutableInSize⟩)
              ((CNF.satisfiable_tseitinFormula_iff hG').2 hfalse)
        obtain ⟨P, hP_reg, hP_sz⟩ := hreg
        have hdiv : (tw - 1) / 4 / 3 = (tw - 1) / 12 := Nat.div_div_eq_div_mul _ _ _
        exact (hdiv ▸ two_pow_le_of_bridgeless_regular hG' hbr hodd'
          (by omega) (by omega) P hP_reg).trans hP_sz
      · simp only [IsBridgeless, not_forall, not_le] at hbr
        obtain ⟨S, hSne, hSneU, hcut_lt⟩ := hbr
        obtain ⟨e, he_cut⟩ := Finset.card_eq_one.1 (le_antisymm (by omega)
          (Finset.card_pos.2 (((connected_toSimpleGraph_iff ends').1 hG').2 S hSne hSneU)))
        have htw_max := treewidth_le_max_of_bridgeCut he_cut
        have hSc_ne : Sᶜ.Nonempty :=
          Finset.ne_empty_iff_nonempty.1 (mt (Finset.compl_eq_empty_iff S).1 hSneU)
        have hrecurse : ∀ (T : Finset V'), T.Nonempty → Tᶜ.Nonempty → edgeCut ends' T = {e} →
            tw ≤ ((toSimpleGraph ends').induce (T : Set V')).treewidth →
            2 ^ ((tw - 1) / 12) ≤ s := by
          intro T hTne hTcne hcutT htwT
          have hlt : T.card < Fintype.card V' := Finset.card_lt_card
            (Finset.ssubset_univ_iff.2 fun h =>
              Finset.not_nonempty_empty ((Finset.compl_univ (α := V')) ▸ h ▸ hTcne))
          have hcardT : Fintype.card {v // v ∈ T} ≤ n :=
            (Fintype.card_coe T).symm ▸ Nat.le_of_lt_succ (hlt.trans_le hcard)
          let ET := Finset.univ.filter fun f : E' => ∀ v : V', v ∈ ends' f → v ∈ T
          have hET : ∀ f ∈ ET, ∀ v : V', v ∈ ends' f → v ∈ T :=
            fun _ hf => (Finset.mem_filter.1 hf).2
          obtain ⟨χT, -, hregT⟩ := regularRefutableInSize_of_subgraph hG' hTne hET hreg
          have htw_sub := treewidth_induce_le_subgraphEnds (ends := ends') T
          have hih := ih {v // v ∈ T} {e // e ∈ ET} (subgraphEnds hET) χT
            hcardT (connected_of_bridge_side hG' hTne hcutT) hregT
          exact (Nat.pow_le_pow_right two_pos (Nat.div_le_div_right (by omega))).trans hih
        by_cases hside : tw ≤ ((toSimpleGraph ends').induce (S : Set V')).treewidth
        · exact hrecurse S hSne hSc_ne he_cut hside
        · exact hrecurse Sᶜ hSc_ne (by simpa using hSne) ((edgeCut_compl ends' S).trans he_cut)
            (Finset.coe_compl S ▸ by omega)

end RegularLowerBound

end Cslib.Logic.PL.Tseitin
