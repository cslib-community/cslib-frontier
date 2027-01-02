/-
Copyright (c) 2027 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.PCP.Approximation.LabelCover
public import CslibFrontier.Logics.Propositional.CSP.CloneDedup
public import CslibFrontier.Logics.Propositional.CSP.DictatorVsNoNotables
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unique Games reduction from a Dictator-vs.-No-Notables test: completeness and soundness

Formalizes the combinatorial and Fourier-analytic core of
[O'Donnell, *Analysis of Boolean Functions*, §7.4 Theorem 7.40 (p. 192) and §7.5 Exercises 7.30–7.31
(pp. 201–203)][ODonnell2014] on Unique Games instances `g : Cslib.PCP.Encoded.Graph (Fin q → Fin q)`
for `0 < q`:

1. **Degree-balanced reduction (`ugReduceRaw`):** For each edge `e = (u, v, π)` of `g`, we emit
   both directed half-edges `(u, v, π)` and `(v, u, invFn hq π)`. At each active vertex `u` with
   `d_u ≥ 1` incident half-edges and `D = 2 * g.edges.length`, repeating the vertex-`u` constraint
   block `weightMult r K D d_u` times (`d_u` when `r = 0`, `(K * D ^ (r - 1)) / d_u ^ (r - 1)` when
   `r ≥ 1`) gives every active vertex total weight within `1 / K` of the exact degree-proportional
   weight `d_u / D` (`abs_weightedAvg_sub_degAvg_le`), avoiding any Khot–Regev regularity
   assumption while keeping total size `O(m ^ r)` for fixed arity cap `r`.
2. **Duplicate-scope repair (`ugReduce`):** Applies Exercise 7.31 (`cloneCSP r M` followed by
   `dedupScopes` from `CloneDedup.lean`) and an injective arithmetic relabeling `varCode q M` into
   `ℕ`, producing genuine distinct-variable `Max-CSP(Ψ)` instances (`wellFormed_ugReduce`,
   `nodup_of_mem_ugReduce`).
3. **Completeness (`le_optVal_ugReduce`):** Any Unique Games labeling of `g` satisfying at least a
   `1 - ε_UG` fraction of edges lifts to a dictator assignment on `ugReduceRaw` (hence `ugReduce`)
   achieving value at least `β - r * ε_UG - 1 / K - r ^ 2 / M`.
4. **Soundness (`le_one_sub_unsatVal_of_le_optVal_ugReduce`):** On loopless Unique Games, using
   `cloneCSP`'s exact randomized-assignment identity, Fourier permutation equivariance
   (`stableInfluence_comp_perm`), convexity of stable influences (`stableInfluence_avg_le`,
   O'Donnell Exercise 2.48), and Proposition 2.54 (`mul_card_filter_le_stableInfluence_le_one`),
   any assignment to `ugReduce` with value at least `α + err + γ + 1 / K + r ^ 2 / M` yields a
   Unique Games labeling satisfying at least a `γ * ε ^ 5 / 18` fraction of `g.edges`.

## Main definitions

* `Cslib.Complexity.UniqueGames.invFn`, `halfEdges`, `activeVerts`, `incEdges`: executable
  bidirected half-edge decomposition of a Unique Game.
* `Cslib.Complexity.UniqueGames.weightMult`, `ugReduceVertex`, `ugReduceRaw`, `ugReduce`:
  degree-balanced, clone-deduplicated Unique Games to `Max-CSP(Ψ)` reduction.
* `Cslib.Complexity.UniqueGames.bitCode`, `varCode`: injective executable variable encoding.

## Main results

* `Cslib.Complexity.UniqueGames.wellFormed_ugReduce`,
  `Cslib.Complexity.UniqueGames.nodup_of_mem_ugReduce`: output admissibility.
* `Cslib.Complexity.UniqueGames.le_optVal_ugReduce`: completeness of the reduction.
* `Cslib.Complexity.UniqueGames.le_one_sub_unsatVal_of_le_optVal_ugReduce`: soundness of the
  reduction on loopless Unique Games.

## References

* [R. O'Donnell, *Analysis of Boolean Functions*, §7.4 Theorem 7.40 (p. 192) and §7.5
  Exercises 7.30–7.31 (pp. 201–203)][ODonnell2014]
-/

public section

namespace Cslib.Complexity.UniqueGames

open Finset Cslib.BitString Cslib.Logic.PL Cslib.Logic.PL.CSP Cslib.PCP Cslib.PCP.Encoded
open scoped BigOperators

/-! ### Executable inverse, half-edges, and variable coding -/

/-- Executable inverse of `π : Fin q → Fin q` (exact whenever `Function.Bijective π`). -/
@[expose] def invFn {q : ℕ} (hq : 0 < q) (π : Fin q → Fin q) (j : Fin q) : Fin q :=
  ((List.finRange q).find? fun i => decide (π i = j)).getD ⟨0, hq⟩

/-- On a bijection `π`, `π (invFn hq π j) = j`. -/
theorem apply_invFn {q : ℕ} (hq : 0 < q) {π : Fin q → Fin q} (hπ : Function.Bijective π)
    (j : Fin q) : π (invFn hq π j) = j := by
  obtain ⟨i, rfl⟩ := hπ.2 j
  have hex : ∃ a ∈ List.finRange q, decide (π a = π i) = true :=
    ⟨i, List.mem_finRange i, by simp⟩
  rcases List.find?_isSome.2 hex |> Option.isSome_iff_exists.1 with ⟨k, hk⟩
  have hpk : π k = π i := by simpa using List.find?_some hk
  simp [invFn, hk, hpk]

/-- On a bijection `π`, `invFn hq π (π i) = i`. -/
theorem invFn_apply {q : ℕ} (hq : 0 < q) {π : Fin q → Fin q} (hπ : Function.Bijective π)
    (i : Fin q) : invFn hq π (π i) = i :=
  hπ.1 (apply_invFn hq hπ (π i))

/-- On a bijection `π`, `invFn hq π` is itself a bijection. -/
theorem bijective_invFn {q : ℕ} (hq : 0 < q) {π : Fin q → Fin q} (hπ : Function.Bijective π) :
    Function.Bijective (invFn hq π) :=
  ⟨Function.LeftInverse.injective (apply_invFn hq hπ),
   Function.RightInverse.surjective (invFn_apply hq hπ)⟩

/-- On a bijection `π`, `invFn hq (invFn hq π) = π`. -/
theorem invFn_invFn {q : ℕ} (hq : 0 < q) {π : Fin q → Fin q} (hπ : Function.Bijective π) :
    invFn hq (invFn hq π) = π := by
  funext i
  exact (bijective_invFn hq hπ).1
    (by rw [apply_invFn hq (bijective_invFn hq hπ), invFn_apply hq hπ])

/-- Executable bidirected half-edges of a Unique Game `g`: each edge `(u, v, π)` contributes
`(u, v, π)` and `(v, u, π⁻¹)`. -/
@[expose] def halfEdges {q : ℕ} (hq : 0 < q) (g : Graph (Fin q → Fin q)) :
    List (Edge (Fin q → Fin q)) :=
  g.edges.flatMap fun e => [e, ⟨e.dst, e.src, invFn hq e.constraint⟩]

/-- Deduplicated list of vertices with at least one incident half-edge. -/
@[expose] def activeVerts {q : ℕ} (hq : 0 < q) (g : Graph (Fin q → Fin q)) : List ℕ :=
  ((halfEdges hq g).map Edge.src).dedup

/-- All half-edges in `halfEdges hq g` leaving vertex `u`. -/
@[expose] def incEdges {q : ℕ} (hq : 0 < q) (g : Graph (Fin q → Fin q)) (u : ℕ) :
    List (Edge (Fin q → Fin q)) :=
  (halfEdges hq g).filter fun e => decide (e.src = u)

/-- Length of `halfEdges hq g` is `2 * g.edges.length`. -/
@[simp] theorem length_halfEdges {q : ℕ} (hq : 0 < q) (g : Graph (Fin q → Fin q)) :
    (halfEdges hq g).length = 2 * g.edges.length := by
  simp [halfEdges, List.length_flatMap, List.map_const', mul_comm]

/-- Every half-edge of a Unique Game carries a bijection. -/
theorem bijective_of_mem_halfEdges {q : ℕ} (hq : 0 < q) {g : Graph (Fin q → Fin q)}
    (hg : IsUniqueGame g) {e : Edge (Fin q → Fin q)} (he : e ∈ halfEdges hq g) :
    Function.Bijective e.constraint := by
  simp only [halfEdges, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with ⟨e₀, he₀, heq | heq⟩
  · rw [heq]; exact hg e₀ he₀
  · rw [heq]; exact bijective_invFn hq (hg e₀ he₀)

/-- Every half-edge of a loopless graph has distinct endpoints. -/
theorem src_ne_dst_of_mem_halfEdges {q : ℕ} (hq : 0 < q) {g : Graph (Fin q → Fin q)}
    (hloopless : ∀ e ∈ g.edges, e.src ≠ e.dst) {e : Edge (Fin q → Fin q)}
    (he : e ∈ halfEdges hq g) : e.src ≠ e.dst := by
  simp only [halfEdges, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with ⟨e₀, he₀, heq | heq⟩
  · rw [heq]; exact hloopless e₀ he₀
  · rw [heq]; exact (hloopless e₀ he₀).symm

/-- Every vertex in `activeVerts hq g` has at least one incident half-edge. -/
theorem incEdges_ne_nil_of_mem_activeVerts {q : ℕ} (hq : 0 < q) {g : Graph (Fin q → Fin q)}
    {u : ℕ} (hu : u ∈ activeVerts hq g) : incEdges hq g u ≠ [] := by
  rw [activeVerts, List.mem_dedup, List.mem_map] at hu
  rcases hu with ⟨e, he, rfl⟩
  intro hnil
  have hmem : e ∈ incEdges hq g e.src := List.mem_filter.2 ⟨he, by simp⟩
  simp [hnil] at hmem

/-- Every half-edge has both endpoints in `activeVerts hq g`. -/
theorem dst_mem_activeVerts_of_mem_halfEdges {q : ℕ} (hq : 0 < q) {g : Graph (Fin q → Fin q)}
    {e : Edge (Fin q → Fin q)} (he : e ∈ halfEdges hq g) : e.dst ∈ activeVerts hq g := by
  simp only [halfEdges, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with ⟨e₀, he₀, heq | heq⟩
  · rw [heq]
    exact List.mem_dedup.2 (List.mem_map.2
      ⟨⟨e₀.dst, e₀.src, invFn hq e₀.constraint⟩, List.mem_flatMap.2 ⟨e₀, he₀, by simp⟩, rfl⟩)
  · rw [heq]
    exact List.mem_dedup.2 (List.mem_map.2
      ⟨e₀, List.mem_flatMap.2 ⟨e₀, he₀, by simp⟩, rfl⟩)

/-- Partitioning a list sum by `Edge.src` over any duplicate-free vertex list covering all edge
sources. -/
theorem sum_filter_partition {q : ℕ} {M : Type*} [AddCommMonoid M]
    (f : Edge (Fin q → Fin q) → M) (us : List ℕ) (es : List (Edge (Fin q → Fin q)))
    (hnd : us.Nodup) (hcov : ∀ e ∈ es, e.src ∈ us) :
    (us.map fun u => ((es.filter fun e => decide (e.src = u)).map f).sum).sum =
      (es.map f).sum := by
  induction es with
  | nil =>
    simp only [List.filter_nil, List.map_nil, List.sum_nil]
    clear hnd hcov
    induction us with
    | nil => simp
    | cons _ _ ihu => simp only [List.map_cons, List.sum_cons, zero_add]; exact ihu
  | cons e es' ih =>
    have he_mem : e.src ∈ us := hcov e List.mem_cons_self
    have hih := ih fun e' he' => hcov e' (List.mem_cons_of_mem e he')
    rw [List.map_cons, List.sum_cons, ← hih]
    clear ih hih hcov
    induction us with
    | nil => simp at he_mem
    | cons u us' ihu =>
      rcases List.nodup_cons.1 hnd with ⟨hnu, hnd'⟩
      simp only [List.map_cons, List.sum_cons]
      by_cases hEq : e.src = u
      · subst hEq
        have hnot : ∀ u' ∈ us', decide (e.src = u') = false := fun u' hu' =>
          decide_eq_false fun h => hnu (h ▸ hu')
        have hrest : (us'.map fun u' =>
            (((e :: es').filter fun x => decide (x.src = u')).map f).sum) =
            us'.map fun u' => ((es'.filter fun x => decide (x.src = u')).map f).sum :=
          List.map_congr_left fun u' hu' => by simp [hnot u' hu']
        rw [hrest]
        simp only [List.filter_cons, decide_true, ↓reduceIte, List.map_cons, List.sum_cons,
          add_assoc]
      · have he_tail : e.src ∈ us' := by
          rcases List.mem_cons.1 he_mem with rfl | h
          · exact (hEq rfl).elim
          · exact h
        have hhead : (e :: es').filter (fun x => decide (x.src = u)) =
            es'.filter (fun x => decide (x.src = u)) := by
          simp [hEq]
        rw [hhead, ihu hnd' he_tail, add_left_comm]

/-- Partitioning a list sum by `Edge.src` over `activeVerts hq g`. -/
theorem sum_activeVerts_incEdges {q : ℕ} (hq : 0 < q) (g : Graph (Fin q → Fin q))
    {M : Type*} [AddCommMonoid M] (f : Edge (Fin q → Fin q) → M) :
    ((activeVerts hq g).map fun u => ((incEdges hq g u).map f).sum).sum =
      ((halfEdges hq g).map f).sum :=
  sum_filter_partition f (activeVerts hq g) (halfEdges hq g) (List.nodup_dedup _) fun e he =>
    List.mem_dedup.2 (List.mem_map.2 ⟨e, he, rfl⟩)

/-- The degrees of active vertices sum to `2 * g.edges.length`. -/
theorem sum_length_incEdges {q : ℕ} (hq : 0 < q) (g : Graph (Fin q → Fin q)) :
    ((activeVerts hq g).map fun u => (incEdges hq g u).length).sum = 2 * g.edges.length := by
  have h := sum_activeVerts_incEdges hq g (f := fun _ => (1 : ℕ))
  simpa [List.map_const', length_halfEdges] using h

private theorem countP_add_countP_not {α : Type*} (l : List α) (p : α → Bool) :
    l.countP p + l.countP (fun a => !p a) = l.length := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.countP_cons, List.length_cons]
    cases p a <;> simp <;> omega

private theorem countP_eq_card_filter_fin {α : Type*} (l : List α) (p : α → Bool) :
    l.countP p = #{i : Fin l.length | p l[i] = true} := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.countP_cons, List.length_cons, Finset.card_filter]
    rw [Fin.sum_univ_succ]
    simp only [Fin.getElem_fin, Fin.val_zero, List.getElem_cons_zero, Fin.val_succ,
      List.getElem_cons_succ]
    have htail : (∑ x : Fin as.length, if p as[x.val] = true then (1 : ℕ) else 0) =
        as.countP p := by
      rw [ih, Finset.card_filter]; rfl
    rw [htail]
    exact Nat.add_comm _ _

private theorem countP_halfEdges_sat_nat {q : ℕ} (hq : 0 < q) {g : Graph (Fin q → Fin q)}
    (hg : IsUniqueGame g) (σ : ℕ → Fin q) :
    (halfEdges hq g).countP (fun e => decide (e.constraint (σ e.src) = σ e.dst)) =
      2 * g.edges.countP (fun e => decide (e.constraint (σ e.src) = σ e.dst)) := by
  rw [halfEdges, List.countP_flatMap]
  have hmap : (g.edges.map fun e =>
        [e, ⟨e.dst, e.src, invFn hq e.constraint⟩].countP
          (fun e' => decide (e'.constraint (σ e'.src) = σ e'.dst))) =
      g.edges.map fun e => 2 * (if e.constraint (σ e.src) = σ e.dst then 1 else 0) := by
    refine List.map_congr_left fun e he => ?_
    have hbi := hg e he
    have hiff : invFn hq e.constraint (σ e.dst) = σ e.src ↔ e.constraint (σ e.src) = σ e.dst :=
      ⟨fun h => by rw [← h, apply_invFn hq hbi], fun h => by rw [← h, invFn_apply hq hbi]⟩
    simp only [List.countP_cons, List.countP_nil, zero_add, hiff]
    by_cases h : e.constraint (σ e.src) = σ e.dst <;> simp [h]
  simp only [Function.comp_def]
  rw [hmap, List.sum_map_mul_left]
  congr 1
  clear hmap hg
  induction g.edges with
  | nil => simp
  | cons e es ih =>
    simp only [List.map_cons, List.sum_cons, List.countP_cons]
    by_cases h : e.constraint (σ e.src) = σ e.dst <;> simp [h, ih, add_comm]

/-- Exact relation between satisfied edges and `(g.toGraph permutationEval).unsatFrac σ`. -/
theorem unsatFrac_eq_countP_div {q : ℕ} {g : Graph (Fin q → Fin q)} (σ : ℕ → Fin q) :
    (g.toGraph permutationEval).unsatFrac σ =
      ((g.edges.countP fun e => !decide (e.constraint (σ e.src) = σ e.dst)) : ℝ) /
        g.edges.length := by
  rw [ConstraintGraph.unsatFrac]
  have hcard : #((g.toGraph permutationEval).unsatEdges σ) =
      g.edges.countP fun e => !decide (e.constraint (σ e.src) = σ e.dst) := by
    rw [countP_eq_card_filter_fin]
    congr 1
    ext i
    simp [ConstraintGraph.mem_unsatEdges, ConstraintGraph.Satisfies, Graph.toGraph, permutationEval]
  rw [hcard]
  simp

/-- Exact relation between satisfied half-edges and `(g.toGraph permutationEval).unsatFrac σ`. -/
theorem countP_halfEdges_sat_eq {q : ℕ} (hq : 0 < q) {g : Graph (Fin q → Fin q)}
    (hg : IsUniqueGame g) (σ : ℕ → Fin q) :
    ((halfEdges hq g).countP (fun e => decide (e.constraint (σ e.src) = σ e.dst)) : ℝ) =
      2 * (g.edges.length : ℝ) * (1 - (g.toGraph permutationEval).unsatFrac σ) := by
  rw [countP_halfEdges_sat_nat hq hg σ]
  push_cast
  by_cases hem : g.edges = []
  · simp [hem]
  · have hpos : (0 : ℝ) < g.edges.length := Nat.cast_pos.2 (List.length_pos_of_ne_nil hem)
    have hcompR : (g.edges.countP (fun e => decide (e.constraint (σ e.src) = σ e.dst)) : ℝ) +
        (g.edges.countP (fun e => !decide (e.constraint (σ e.src) = σ e.dst)) : ℝ) =
        g.edges.length := by
      exact_mod_cast countP_add_countP_not g.edges
        (fun e => decide (e.constraint (σ e.src) = σ e.dst))
    rw [unsatFrac_eq_countP_div σ]
    field_simp [hpos.ne']
    linarith

/-- Executable binary code of a bit string `x : Fin q → Bool`, strictly less than `2 ^ q`. -/
@[expose] def bitCode : {q : ℕ} → (Fin q → Bool) → ℕ
  | 0, _ => 0
  | _ + 1, x => 2 * bitCode (fun i => x i.succ) + if x 0 then 1 else 0

/-- `bitCode x < 2 ^ q`. -/
theorem bitCode_lt {q : ℕ} (x : Fin q → Bool) : bitCode x < 2 ^ q := by
  induction q with
  | zero => simp [bitCode]
  | succ q ih =>
    have h := ih (fun i => x i.succ)
    simp only [bitCode, pow_succ']
    cases x 0 <;> simp <;> omega

/-- `bitCode` is injective. -/
theorem bitCode_injective {q : ℕ} : Function.Injective (bitCode (q := q)) := by
  induction q with
  | zero =>
    intro x y _
    funext i
    exact i.elim0
  | succ q ih =>
    intro x y hxy
    simp only [bitCode] at hxy
    have h0 : x 0 = y 0 := by cases hx : x 0 <;> cases hy : y 0 <;> simp [hx, hy] at hxy ⊢ <;> omega
    have htail : (fun i : Fin q => x i.succ) = (fun i : Fin q => y i.succ) := by
      apply ih
      rw [h0] at hxy
      omega
    funext i
    exact Fin.cases h0 (fun j => congrFun htail j) i

/-- Executable injective encoding of `((v, x), j) : (ℕ × (Fin q → Bool)) × Fin M` into `ℕ`. -/
@[expose] def varCode (q M : ℕ) : (ℕ × (Fin q → Bool)) × Fin M → ℕ
  | ((v, x), j) => v * (M * 2 ^ q) + j.val * 2 ^ q + bitCode x

/-- `varCode q M` is injective. -/
theorem varCode_injective (q M : ℕ) : Function.Injective (varCode q M) := by
  intro ⟨⟨v₁, x₁⟩, j₁⟩ ⟨⟨v₂, x₂⟩, j₂⟩ h
  simp only [varCode] at h
  have hx₁ := bitCode_lt x₁
  have hx₂ := bitCode_lt x₂
  have h2q : 0 < 2 ^ q := Nat.two_pow_pos q
  have hbit : bitCode x₁ = bitCode x₂ := by
    have hmod : (v₁ * (M * 2 ^ q) + j₁.val * 2 ^ q + bitCode x₁) % 2 ^ q =
        (v₂ * (M * 2 ^ q) + j₂.val * 2 ^ q + bitCode x₂) % 2 ^ q := congrArg (· % 2 ^ q) h
    have h1 : v₁ * (M * 2 ^ q) + j₁.val * 2 ^ q + bitCode x₁ =
        bitCode x₁ + (v₁ * M + j₁.val) * 2 ^ q := by ring
    have h2 : v₂ * (M * 2 ^ q) + j₂.val * 2 ^ q + bitCode x₂ =
        bitCode x₂ + (v₂ * M + j₂.val) * 2 ^ q := by ring
    rw [h1, h2, Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt hx₁, Nat.mod_eq_of_lt hx₂] at hmod
    exact hmod
  have hdiv : v₁ * M + j₁.val = v₂ * M + j₂.val := by
    have h' : (v₁ * M + j₁.val) * 2 ^ q = (v₂ * M + j₂.val) * 2 ^ q := by
      have : v₁ * (M * 2 ^ q) + j₁.val * 2 ^ q = v₂ * (M * 2 ^ q) + j₂.val * 2 ^ q := by omega
      linarith
    exact Nat.eq_of_mul_eq_mul_right h2q h'
  have hM : 0 < M := Nat.pos_of_ne_zero fun hM0 => by subst hM0; exact j₁.elim0
  have hj : j₁ = j₂ := by
    have hmod := congrArg (· % M) hdiv
    rw [Nat.mul_comm v₁ M, Nat.mul_comm v₂ M, Nat.mul_add_mod, Nat.mul_add_mod,
      Nat.mod_eq_of_lt j₁.isLt, Nat.mod_eq_of_lt j₂.isLt] at hmod
    exact Fin.ext hmod
  have hv : v₁ = v₂ := by
    rw [hj] at hdiv
    exact Nat.eq_of_mul_eq_mul_right hM (by omega)
  exact Prod.ext (Prod.ext hv (bitCode_injective hbit)) hj

/-! ### Degree-balanced Unique Games reduction -/

/-- Repetition multiplicity for a vertex of degree `d` in a graph with `D` half-edges so that
`weightMult r K D d * d ^ r` approximates `C * d` within relative error `1 / K`. -/
@[expose] def weightMult (r K D d : ℕ) : ℕ :=
  if r = 0 then d else (K * D ^ (r - 1)) / d ^ (r - 1)

/-- `weightMult r K D d` is positive whenever `0 < K`, `0 < d`, and `d ≤ D`. -/
theorem weightMult_pos {r K D d : ℕ} (hK : 0 < K) (hd : 0 < d) (hdD : d ≤ D) :
    0 < weightMult r K D d := by
  cases r with
  | zero => simp [weightMult, hd]
  | succ r =>
    simp only [weightMult, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Nat.add_sub_cancel]
    exact Nat.div_pos
      ((Nat.pow_le_pow_left hdD r).trans (Nat.le_mul_of_pos_left _ hK)) (pow_pos hd r)

/-- Uncloned Exercise 7.30 constraint block emitted for one active vertex with incident half-edges
`inc`. -/
@[expose] def ugReduceVertex {Rel : Type*} {q : ℕ} (T_q : CSP Rel (Fin q → Bool))
    (r K D : ℕ) (hq : 0 < q) (inc : List (Edge (Fin q → Fin q))) :
    CSP Rel (ℕ × (Fin q → Bool)) :=
  (List.replicate (weightMult r K D inc.length) ()).flatMap fun _ =>
    T_q.flatMap fun c =>
      (tupleList inc r).map fun hs =>
        ⟨c.rel, c.scope.zipWith (fun x e => (e.dst, x ∘ invFn hq e.constraint)) hs⟩

/-- Uncloned degree-balanced Exercise 7.30 CSP instance over `ℕ × (Fin q → Bool)`. -/
@[expose] def ugReduceRaw {Rel : Type*} {q : ℕ} (T_q : CSP Rel (Fin q → Bool))
    (r K : ℕ) (hq : 0 < q) (g : Graph (Fin q → Fin q)) : CSP Rel (ℕ × (Fin q → Bool)) :=
  (activeVerts hq g).flatMap fun u =>
    ugReduceVertex T_q r K (2 * g.edges.length) hq (incEdges hq g u)

/-- Full Exercise 7.30 + Exercise 7.31 reduction from a Unique Game `g` on `Fin q` to a
distinct-variable `Max-CSP(Ψ)` instance over `ℕ`. -/
@[expose] def ugReduce {Rel : Type*} {q : ℕ} (T_q : CSP Rel (Fin q → Bool))
    (r K M : ℕ) (hq : 0 < q) (g : Graph (Fin q → Fin q)) : CSP Rel ℕ :=
  (dedupScopes (cloneCSP r M (ugReduceRaw T_q r K hq g))).relabel (varCode q M)

/-- Length of `ugReduceVertex`. -/
@[simp] theorem length_ugReduceVertex {Rel : Type*} {q : ℕ} (T_q : CSP Rel (Fin q → Bool))
    (r K D : ℕ) (hq : 0 < q) (inc : List (Edge (Fin q → Fin q))) :
    (ugReduceVertex T_q r K D hq inc).length =
      weightMult r K D inc.length * (T_q.length * inc.length ^ r) := by
  simp [ugReduceVertex, List.length_flatMap, List.map_const']

/-- `ugReduceRaw` preserves `WellFormed` whenever every check of `T_q` has arity `≤ r`. -/
theorem wellFormed_ugReduceRaw {Rel : Type*} {arity : Rel → ℕ} {q : ℕ}
    {T_q : CSP Rel (Fin q → Bool)} (hTwf : T_q.WellFormed arity) {r K : ℕ}
    (hr : ∀ c ∈ T_q, c.scope.length ≤ r) (hq : 0 < q) (g : Graph (Fin q → Fin q)) :
    (ugReduceRaw T_q r K hq g).WellFormed arity := by
  intro c' hc'
  simp only [ugReduceRaw, ugReduceVertex, List.mem_flatMap, List.mem_map] at hc'
  rcases hc' with ⟨u, _, _, _, c, hcT, hs, hhs, rfl⟩
  simp only [List.length_zipWith, length_mem_tupleList hhs, hTwf c hcT]
  exact Nat.min_eq_left ((hTwf c hcT) ▸ hr c hcT)

/-- Every constraint in `ugReduceRaw` has scope length at most `r`. -/
theorem scope_length_le_ugReduceRaw {Rel : Type*} {q : ℕ} {T_q : CSP Rel (Fin q → Bool)}
    {r K : ℕ} (hq : 0 < q) (g : Graph (Fin q → Fin q))
    {c' : Constraint Rel (ℕ × (Fin q → Bool))} (hc' : c' ∈ ugReduceRaw T_q r K hq g) :
    c'.scope.length ≤ r := by
  simp only [ugReduceRaw, ugReduceVertex, List.mem_flatMap, List.mem_map] at hc'
  rcases hc' with ⟨u, _, _, _, c, _, hs, hhs, rfl⟩
  simp only [List.length_zipWith, length_mem_tupleList hhs]
  exact Nat.min_le_right _ _

/-- `ugReduce` outputs a `WellFormed` CSP instance. -/
theorem wellFormed_ugReduce {Rel : Type*} {arity : Rel → ℕ} {q : ℕ}
    {T_q : CSP Rel (Fin q → Bool)} (hTwf : T_q.WellFormed arity) {r K M : ℕ}
    (hr : ∀ c ∈ T_q, c.scope.length ≤ r) (hq : 0 < q) (g : Graph (Fin q → Fin q)) :
    (ugReduce T_q r K M hq g).WellFormed arity := by
  intro c' hc'
  simp only [ugReduce, CSP.relabel, List.mem_map] at hc'
  rcases hc' with ⟨c, hc, rfl⟩
  have hwf := wellFormed_dedupScopes (wellFormed_cloneCSP (wellFormed_ugReduceRaw hTwf hr hq g)
    (fun _ hc => scope_length_le_ugReduceRaw hq g hc)) c hc
  simpa [Constraint.relabel] using hwf

/-- Every constraint emitted by `ugReduce` has pairwise distinct variables (Exercise 7.31(c)). -/
theorem nodup_of_mem_ugReduce {Rel : Type*} {q : ℕ} {T_q : CSP Rel (Fin q → Bool)}
    {r K M : ℕ} (hq : 0 < q) (g : Graph (Fin q → Fin q))
    {c' : Constraint Rel ℕ} (hc' : c' ∈ ugReduce T_q r K M hq g) : c'.scope.Nodup := by
  simp only [ugReduce, CSP.relabel, List.mem_map] at hc'
  rcases hc' with ⟨c, hc, rfl⟩
  exact (nodup_of_mem_dedupScopes hc).map (varCode_injective q M)

/-- `CSP.relabel` preserves `satFraction`. -/
theorem satFraction_relabel {Rel V W D : Type*} (sem : Rel → List D → Bool) (f : V → W)
    (F : CSP Rel V) (σ : W → D) :
    (F.relabel f).satFraction sem σ = F.satFraction sem (σ ∘ f) := by
  by_cases hF : F = []
  · simp [hF, CSP.relabel]
  · have hne : F.relabel f ≠ [] := by simp [CSP.relabel, hF]
    rw [satFraction_of_ne_nil sem σ hne, satFraction_of_ne_nil sem _ hF]
    simp only [CSP.relabel, List.length_map, List.countP_map]
    congr 2
    exact List.countP_congr fun c _ => by simp [Constraint.eval_relabel]

/-- An injective `CSP.relabel` preserves `optVal` identically. -/
theorem optVal_relabel_of_injective {Rel V W D : Type*} [Nonempty D]
    (sem : Rel → List D → Bool) {f : V → W} (hf : Function.Injective f) (F : CSP Rel V) :
    (F.relabel f).optVal sem = F.optVal sem := by
  obtain ⟨d₀⟩ := ‹Nonempty D›
  refine le_antisymm ?_ ?_
  · rw [optVal_le_iff]
    intro σ
    rw [satFraction_relabel]
    exact F.satFraction_le_optVal sem (σ ∘ f)
  · rw [optVal_le_iff]
    intro τ
    let σ : W → D := Function.extend f τ (fun _ => d₀)
    have hcomp : σ ∘ f = τ := funext fun v => hf.extend_apply τ (fun _ => d₀) v
    rw [← hcomp, ← satFraction_relabel]
    exact (F.relabel f).satFraction_le_optVal sem σ

/-! ### Degree-weight balancing error bound -/

/-- Exact relative weight bound for `weightMult r K D d * d ^ r`. -/
theorem weightMult_mul_pow_bounds {r K D d : ℕ} (hK : 0 < K) (hd : 0 < d) (hdD : d ≤ D) :
    let C : ℝ := if r = 0 then 1 else (K : ℝ) * (D : ℝ) ^ (r - 1)
    (1 - 1 / (K : ℝ)) * (C * d) ≤ (weightMult r K D d : ℝ) * (d : ℝ) ^ r ∧
      (weightMult r K D d : ℝ) * (d : ℝ) ^ r ≤ C * d := by
  intro C
  cases r with
  | zero =>
    have hKpos : (0 : ℝ) < K := by positivity
    simp only [C, weightMult, ↓reduceIte, pow_zero, mul_one, one_mul]
    exact ⟨by nlinarith [div_nonneg (show (0 : ℝ) ≤ 1 by norm_num) hKpos.le,
      Nat.cast_nonneg (α := ℝ) d], le_rfl⟩
  | succ r =>
    simp only [C, weightMult, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Nat.add_sub_cancel]
    have hdm : 0 < d ^ r := pow_pos hd r
    have hdiv_leR : (((K * D ^ r) / d ^ r : ℕ) : ℝ) * (d : ℝ) ^ r ≤ (K : ℝ) * (D : ℝ) ^ r := by
      exact_mod_cast Nat.div_mul_le_self (K * D ^ r) (d ^ r)
    have hltR : (K : ℝ) * (D : ℝ) ^ r ≤
        (((K * D ^ r) / d ^ r : ℕ) : ℝ) * (d : ℝ) ^ r + (d : ℝ) ^ r := by
      have h1 := Nat.div_add_mod (K * D ^ r) (d ^ r)
      have h2 := Nat.mod_lt (K * D ^ r) hdm
      rw [mul_comm] at h1
      exact_mod_cast (show K * D ^ r ≤ ((K * D ^ r) / d ^ r) * d ^ r + d ^ r by omega)
    have hpow_le : (d : ℝ) ^ r ≤ (D : ℝ) ^ r :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.2 hdD) r
    have hKpos : (0 : ℝ) < K := by positivity
    have hdpos : (0 : ℝ) < d := by positivity
    rw [pow_succ (d : ℝ) r]
    constructor
    · have h1 : (1 - 1 / (K : ℝ)) * ((K : ℝ) * (D : ℝ) ^ r) =
          (K : ℝ) * (D : ℝ) ^ r - (D : ℝ) ^ r := by
        field_simp [hKpos.ne']
      have h2 : (K : ℝ) * (D : ℝ) ^ r - (D : ℝ) ^ r ≤
          (((K * D ^ r) / d ^ r : ℕ) : ℝ) * (d : ℝ) ^ r := by linarith
      nlinarith
    · nlinarith

private theorem abs_div_sub_div_le_of_mul_bounds {C D K N1 N2 W : ℝ}
    (hCpos : 0 < C) (hDpos : 0 < D) (hKpos : 0 < K) (hWpos : 0 < W)
    (hW_lo : (1 - 1 / K) * (C * D) ≤ W) (hW_hi : W ≤ C * D)
    (hN1_lo : (1 - 1 / K) * (C * N2) ≤ N1) (hN1_hi : N1 ≤ C * N2)
    (hN1_nonneg : 0 ≤ N1) (hN1_le_W : N1 ≤ W) (hN2_le_D : N2 ≤ D) :
    |N1 / W - N2 / D| ≤ 1 / K := by
  rw [abs_sub_le_iff]
  constructor
  · have h1 : N1 / W - N2 / D ≤ N1 / W - N1 / (C * D) := by
      have : N1 / (C * D) ≤ N2 / D := by
        rw [div_le_div_iff₀ (by positivity) hDpos]
        nlinarith
      linarith
    have h2 : N1 / W - N1 / (C * D) = (N1 / W) * ((C * D - W) / (C * D)) := by
      field_simp [hWpos.ne', hCpos.ne', hDpos.ne']
    have h3 : (C * D - W) / (C * D) ≤ 1 / K := by
      rw [div_le_div_iff₀ (by positivity) hKpos]
      have hW' := mul_le_mul_of_nonneg_right hW_lo hKpos.le
      have hKsimp : (1 - 1 / K) * (C * D) * K = C * D * K - C * D := by field_simp [hKpos.ne']
      linarith
    have h4 : (N1 / W) * ((C * D - W) / (C * D)) ≤ 1 * (1 / K) :=
      mul_le_mul ((div_le_one hWpos).2 hN1_le_W) h3
        (div_nonneg (by linarith) (by positivity)) zero_le_one
    linarith
  · have h1 : N1 / (C * D) ≤ N1 / W := div_le_div_of_nonneg_left hN1_nonneg hWpos hW_hi
    have h2 : N2 / D - N1 / (C * D) = (C * N2 - N1) / (C * D) := by
      field_simp [hCpos.ne', hDpos.ne']
    have h3 : C * N2 - N1 ≤ (1 / K) * (C * N2) := by linarith
    have h4 : (C * N2 - N1) / (C * D) ≤ (1 / K) * (N2 / D) := by
      have : (1 / K) * (C * N2) / (C * D) = (1 / K) * (N2 / D) := by
        field_simp [hCpos.ne', hDpos.ne', hKpos.ne']
      rw [← this]
      exact div_le_div_of_nonneg_right h3 (by positivity)
    have h5 : (1 / K) * (N2 / D) ≤ (1 / K) * 1 :=
      mul_le_mul_of_nonneg_left ((div_le_one hDpos).2 hN2_le_D) (by positivity)
    linarith

private theorem sum_weight_pos {r K D : ℕ} (hK : 0 < K) (us : List ℕ) (deg : ℕ → ℕ)
    (hD : (us.map deg).sum = D) (hDpos : 0 < D) (hpos : ∀ u ∈ us, 0 < deg u) :
    0 < (us.map fun u => (weightMult r K D (deg u) : ℝ) * (deg u : ℝ) ^ r).sum := by
  have hne : us ≠ [] := by
    intro hnil
    subst hnil
    simp at hD
    omega
  obtain ⟨u₀, us', rfl⟩ := List.exists_cons_of_ne_nil hne
  have hd0D : deg u₀ ≤ D := by
    rw [← hD]
    exact List.le_sum_of_mem (List.mem_map.2 ⟨u₀, List.mem_cons_self, rfl⟩)
  have hw0 : 0 < (weightMult r K D (deg u₀) : ℝ) * (deg u₀ : ℝ) ^ r :=
    mul_pos (Nat.cast_pos.2 (weightMult_pos hK (hpos u₀ List.mem_cons_self) hd0D))
      (pow_pos (Nat.cast_pos.2 (hpos u₀ List.mem_cons_self)) r)
  have hrest : 0 ≤ (us'.map fun u => (weightMult r K D (deg u) : ℝ) * (deg u : ℝ) ^ r).sum :=
    List.sum_nonneg fun x hx => by
      rcases List.mem_map.1 hx with ⟨u, _, rfl⟩
      exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _)
  simp only [List.map_cons, List.sum_cons]
  linarith

/-- Replacing exact degree weights `d_u / D` by the integer-balanced weights
`weightMult r K D d_u * d_u ^ r` changes the average of any `[0, 1]`-valued vertex function by at
most `1 / K`. -/
theorem abs_weightedAvg_sub_degAvg_le {r K : ℕ} (hK : 0 < K) (us : List ℕ) (deg : ℕ → ℕ)
    (h : ℕ → ℝ) (D : ℕ) (hD : (us.map deg).sum = D) (hDpos : 0 < D)
    (hpos : ∀ u ∈ us, 0 < deg u) (hh : ∀ u ∈ us, h u ∈ Set.Icc (0 : ℝ) 1) :
    let w : ℕ → ℝ := fun u => (weightMult r K D (deg u) : ℝ) * (deg u : ℝ) ^ r
    |(us.map fun u => w u * h u).sum / (us.map w).sum -
        (us.map fun u => (deg u : ℝ) * h u).sum / D| ≤ 1 / (K : ℝ) := by
  intro w
  set C : ℝ := if r = 0 then 1 else (K : ℝ) * (D : ℝ) ^ (r - 1)
  have hCpos : 0 < C := by
    by_cases hr : r = 0 <;> simp only [C, hr, ↓reduceIte] <;> positivity
  have hw_bounds : ∀ u ∈ us,
      (1 - 1 / (K : ℝ)) * (C * deg u) ≤ w u ∧ w u ≤ C * deg u := fun u hu =>
    weightMult_mul_pow_bounds hK (hpos u hu)
      (hD ▸ List.le_sum_of_mem (List.mem_map.2 ⟨u, hu, rfl⟩))
  have hsum_deg : (us.map fun u => (deg u : ℝ)).sum = D := by
    have : ((us.map deg).sum : ℝ) = D := by exact_mod_cast hD
    simpa [Nat.cast_list_sum, List.map_map, Function.comp_def] using this
  have hW_lo : (1 - 1 / (K : ℝ)) * (C * D) ≤ (us.map w).sum := by
    have h1 := List.sum_le_sum fun u hu => (hw_bounds u hu).1
    have h2 : (us.map fun u => (1 - 1 / (K : ℝ)) * (C * deg u)).sum =
        (1 - 1 / (K : ℝ)) * (C * D) := by
      simp_rw [← mul_assoc]
      rw [List.sum_map_mul_left, hsum_deg, mul_assoc]
    linarith
  have hW_hi : (us.map w).sum ≤ C * D := by
    have h1 := List.sum_le_sum fun u hu => (hw_bounds u hu).2
    rwa [List.sum_map_mul_left, hsum_deg] at h1
  have hN1_hi : (us.map fun u => w u * h u).sum ≤
      C * (us.map fun u => (deg u : ℝ) * h u).sum := by
    have h1 : (us.map fun u => w u * h u).sum ≤ (us.map fun u => C * ((deg u : ℝ) * h u)).sum :=
      List.sum_le_sum fun u hu => by
        have := mul_le_mul_of_nonneg_right (hw_bounds u hu).2 (hh u hu).1; linarith
    rwa [List.sum_map_mul_left] at h1
  have hN1_lo : (1 - 1 / (K : ℝ)) * (C * (us.map fun u => (deg u : ℝ) * h u).sum) ≤
      (us.map fun u => w u * h u).sum := by
    have h1 : (us.map fun u => ((1 - 1 / (K : ℝ)) * C) * ((deg u : ℝ) * h u)).sum ≤
        (us.map fun u => w u * h u).sum :=
      List.sum_le_sum fun u hu => by
        have := mul_le_mul_of_nonneg_right (hw_bounds u hu).1 (hh u hu).1; linarith
    rw [List.sum_map_mul_left] at h1
    linarith
  refine abs_div_sub_div_le_of_mul_bounds hCpos (by positivity) (by positivity)
    (sum_weight_pos hK us deg hD hDpos hpos) hW_lo hW_hi hN1_lo hN1_hi ?_ ?_ ?_
  · exact List.sum_nonneg fun x hx => by
      rcases List.mem_map.1 hx with ⟨u, hu, rfl⟩
      exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _))
        (hh u hu).1
  · exact List.sum_le_sum fun u hu =>
      mul_le_of_le_one_right (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _))
        (hh u hu).2
  · rw [← hsum_deg]
    exact List.sum_le_sum fun u hu => mul_le_of_le_one_right (Nat.cast_nonneg _) (hh u hu).2

/-! ### Fourier permutation equivariance and convexity of stable influences -/

/-- Permuting the coordinates of `f : (Fin q → Bool) → ℝ` by `π⁻¹` permutes Fourier coefficients. -/
theorem fourierCoeff_comp_perm {q : ℕ} (π : Equiv.Perm (Fin q)) (f : (Fin q → Bool) → ℝ)
    (S : Finset (Fin q)) :
    fourierCoeff (fun x => f (x ∘ π.symm)) S = fourierCoeff f (S.map π.toEmbedding) :=
  fourierCoeff_comp_arrowCongr π f S

/-- Permuting coordinates by `π⁻¹` shifts `stableInfluence ρ i` to `stableInfluence ρ (π i)`. -/
theorem stableInfluence_comp_perm {q : ℕ} (ρ : ℝ) (π : Equiv.Perm (Fin q))
    (f : (Fin q → Bool) → ℝ) (i : Fin q) :
    stableInfluence ρ i (fun x => f (x ∘ π.symm)) = stableInfluence ρ (π i) f := by
  rw [stableInfluence_eq_sum, stableInfluence_eq_sum]
  refine Finset.sum_equiv (Equiv.finsetCongr π) ?_ fun S _ => ?_
  · intro S
    simp [Equiv.finsetCongr]
  · simp [Equiv.finsetCongr, fourierCoeff_comp_perm]

private theorem fourierCoeff_avg {α : Type*} {q : ℕ} (l : List α)
    (fs : α → (Fin q → Bool) → ℝ) (S : Finset (Fin q)) :
    fourierCoeff (fun x => (l.map fun a => fs a x).sum / l.length) S =
      (l.map fun a => fourierCoeff (fs a) S).sum / l.length := by
  rw [fourierCoeff, Fintype.expect_eq_sum_div_card]
  have hlin : ∀ (xs : List α),
      (∑ x : Fin q → Bool, ((xs.map fun a => fs a x).sum / l.length) * chi ℝ S x) =
      (xs.map fun a => ∑ x : Fin q → Bool, fs a x * chi ℝ S x).sum / l.length := by
    intro xs
    induction xs with
    | nil => simp
    | cons a as ih =>
      simp only [List.map_cons, List.sum_cons, add_div, add_mul, Finset.sum_add_distrib, ih]
      simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
  rw [hlin l, div_right_comm]
  congr 1
  clear hlin
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons, add_div, ih, fourierCoeff,
      Fintype.expect_eq_sum_div_card]

private theorem sq_avg_le_avg_sq {α : Type*} {l : List α} (hl : l ≠ []) (g : α → ℝ) :
    ((l.map g).sum / l.length) ^ 2 ≤ (l.map fun a => g a ^ 2).sum / l.length := by
  have hlpos : (0 : ℝ) < l.length := Nat.cast_pos.2 (List.length_pos_of_ne_nil hl)
  have hcs : (∑ j : Fin l.length, g l[j]) ^ 2 ≤
      l.length * ∑ j : Fin l.length, g l[j] ^ 2 := by
    simpa using sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin l.length)))
      (f := fun j => g l[j])
  have hsum1 : (l.map g).sum = ∑ j : Fin l.length, g l[j] := by
    conv_lhs => rw [← List.ofFn_getElem (xs := l)]
    rw [List.map_ofFn, List.sum_ofFn]; rfl
  have hsum2 : (l.map fun a => g a ^ 2).sum = ∑ j : Fin l.length, g l[j] ^ 2 := by
    conv_lhs => rw [← List.ofFn_getElem (xs := l)]
    rw [List.map_ofFn, List.sum_ofFn]; rfl
  rw [hsum1, hsum2, div_pow, div_le_div_iff₀ (by positivity) hlpos]
  nlinarith

/-- Convexity of `stableInfluence ρ i` (O'Donnell Exercise 2.48) over a finite average of
functions indexed by a nonempty list. -/
theorem stableInfluence_avg_le {α : Type*} {q : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ) (i : Fin q)
    {l : List α} (hl : l ≠ []) (fs : α → (Fin q → Bool) → ℝ) :
    stableInfluence ρ i (fun x => (l.map fun a => fs a x).sum / l.length) ≤
      (l.map fun a => stableInfluence ρ i (fs a)).sum / l.length := by
  rw [stableInfluence_eq_sum]
  calc
    ∑ S with i ∈ S, ρ ^ (#S - 1) *
        fourierCoeff (fun x => (l.map fun a => fs a x).sum / l.length) S ^ 2
      ≤ ∑ S with i ∈ S, ρ ^ (#S - 1) *
          ((l.map fun a => fourierCoeff (fs a) S ^ 2).sum / l.length) :=
        Finset.sum_le_sum fun S _ => by
          rw [fourierCoeff_avg]
          exact mul_le_mul_of_nonneg_left (sq_avg_le_avg_sq hl fun a => fourierCoeff (fs a) S)
            (pow_nonneg hρ _)
    _ = (l.map fun a => stableInfluence ρ i (fs a)).sum / l.length := by
        simp_rw [← mul_div_assoc, ← Finset.sum_div, stableInfluence_eq_sum]
        congr 1
        clear hl
        induction l with
        | nil => simp
        | cons a as ih =>
          simp only [List.map_cons, List.sum_cons, mul_add, Finset.sum_add_distrib, ih]

/-- For `0 ≤ ρ ≤ 1` and `|f x| ≤ 1`, every `ρ`-stable influence is at most `1`. -/
theorem stableInfluence_le_one_of_abs_le_one {q : ℕ} {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    {f : (Fin q → Bool) → ℝ} (hf : ∀ x, |f x| ≤ 1) (i : Fin q) :
    stableInfluence ρ i f ≤ 1 := by
  rw [stableInfluence_eq_sum]
  calc
    ∑ S with i ∈ S, ρ ^ (#S - 1) * fourierCoeff f S ^ 2
      ≤ ∑ S with i ∈ S, fourierCoeff f S ^ 2 :=
        Finset.sum_le_sum fun S _ =>
          mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ hρ0 hρ1)
    _ ≤ ∑ S : Finset (Fin q), fourierCoeff f S ^ 2 :=
        Finset.sum_le_univ_sum_of_nonneg fun S => sq_nonneg _
    _ = 𝔼 x, f x ^ 2 := (expect_sq_eq_sum_fourierCoeff_sq f).symm
    _ ≤ 1 := by
        rw [Fintype.expect_eq_sum_div_card, div_le_one (by positivity)]
        calc
          ∑ x : Fin q → Bool, f x ^ 2 ≤ ∑ _x : Fin q → Bool, (1 : ℝ) :=
            Finset.sum_le_sum fun x _ => by
              have h1 := hf x; rw [abs_le] at h1; nlinarith
          _ = Fintype.card (Fin q → Bool) := by simp

/-- For `|f x| ≤ 1`, `Var[f] ≤ 1`. -/
theorem expect_sub_expect_sq_le_one_of_abs_le_one {q : ℕ} {f : (Fin q → Bool) → ℝ}
    (hf : ∀ x, |f x| ≤ 1) : 𝔼 x, (f x - 𝔼 y, f y) ^ 2 ≤ 1 := by
  rw [expect_sub_expect_sq_eq_sum_fourierCoeff_sq]
  calc
    ∑ S with S ≠ ∅, fourierCoeff f S ^ 2
      ≤ ∑ S : Finset (Fin q), fourierCoeff f S ^ 2 :=
        Finset.sum_le_univ_sum_of_nonneg fun S => sq_nonneg _
    _ = 𝔼 x, f x ^ 2 := (expect_sq_eq_sum_fourierCoeff_sq f).symm
    _ ≤ 1 := by
        rw [Fintype.expect_eq_sum_div_card, div_le_one (by positivity)]
        calc
          ∑ x : Fin q → Bool, f x ^ 2 ≤ ∑ _x : Fin q → Bool, (1 : ℝ) :=
            Finset.sum_le_sum fun x _ => by
              have h1 := hf x; rw [abs_le] at h1; nlinarith
          _ = Fintype.card (Fin q → Bool) := by simp

/-- Proposition 2.54 for `[-1, 1]`-valued functions:
`δ * θ * #{i | θ ≤ Inf_i^{(1 - δ)}[f]} ≤ 1`. -/
theorem mul_card_filter_le_stableInfluence_le_one {q : ℕ} {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (θ : ℝ) {f : (Fin q → Bool) → ℝ} (hf : ∀ x, |f x| ≤ 1) :
    δ * θ * #{i : Fin q | θ ≤ stableInfluence (1 - δ) i f} ≤ 1 :=
  (mul_card_filter_le_stableInfluence_le hδ0 hδ1 θ f).trans
    (expect_sub_expect_sq_le_one_of_abs_le_one hf)

/-! ### Completeness of `ugReduceRaw` and `ugReduce` -/

private theorem countP_tupleList_any_fail {α : Type*} (xs : List α) (p : α → Bool) (r : ℕ) :
    (tupleList xs r).countP (fun t => !t.all p) ≤
      r * (xs.countP (fun a => !p a) * xs.length ^ (r - 1)) := by
  induction r with
  | zero => simp [tupleList]
  | succ r ih =>
    conv_lhs => rw [tupleList, List.countP_flatMap]
    simp only [Function.comp_def, List.countP_map]
    have hmap : (xs.map fun x => (tupleList xs r).countP fun t => !(x :: t).all p) =
        xs.map fun x => if p x then (tupleList xs r).countP (fun t => !t.all p)
          else xs.length ^ r := by
      refine List.map_congr_left fun x _ => ?_
      cases hx : p x
      · rw [List.countP_eq_length.2 (fun t _ => by simp [hx]), length_tupleList]; simp
      · refine List.countP_congr fun t _ => by simp [hx]
    rw [hmap]
    have hsplit : ∀ l : List α,
        (l.map fun x => if p x then (tupleList xs r).countP (fun t => !t.all p)
          else xs.length ^ r).sum ≤
        l.length * (tupleList xs r).countP (fun t => !t.all p) +
          l.countP (fun a => !p a) * xs.length ^ r := by
      intro l
      induction l with
      | nil => simp
      | cons a as iha =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, List.countP_cons]
        cases p a <;> simp <;> nlinarith
    have h1 := hsplit xs
    cases r with
    | zero =>
      have h0 : (tupleList xs 0).countP (fun t => !t.all p) = 0 := by simp [tupleList]
      rw [h0] at h1 ⊢
      simp only [Nat.sub_self, pow_zero, mul_zero, zero_add, mul_one, one_mul] at h1 ⊢
      exact h1
    | succ r =>
      simp only [Nat.add_sub_cancel] at ih h1 ⊢
      have hpow : xs.length * xs.length ^ r = xs.length ^ (r + 1) := by rw [pow_succ']
      have h2 : xs.length * (tupleList xs (r + 1)).countP (fun t => !t.all p) ≤
          (r + 1) * (xs.countP (fun a => !p a) * xs.length ^ (r + 1)) := by
        calc
          _ ≤ xs.length * ((r + 1) * (xs.countP (fun a => !p a) * xs.length ^ r)) :=
            Nat.mul_le_mul_left _ ih
          _ = (r + 1) * (xs.countP (fun a => !p a) * (xs.length * xs.length ^ r)) := by ring
          _ = _ := by rw [hpow]
      calc
        _ ≤ (r + 1) * (xs.countP (fun a => !p a) * xs.length ^ (r + 1)) +
            xs.countP (fun a => !p a) * xs.length ^ (r + 1) := by omega
        _ = (r + 2) * (xs.countP (fun a => !p a) * xs.length ^ (r + 1)) := by ring

private theorem one_sub_mul_failFrac_le_countP_tupleList {α : Type*}
    {xs : List α} (hxs : xs ≠ []) (p : α → Bool) (r : ℕ) :
    (1 - (r : ℝ) * ((xs.countP (fun a => !p a) : ℝ) / xs.length)) * (xs.length : ℝ) ^ r ≤
      ((tupleList xs r).countP (fun t => t.all p) : ℝ) := by
  have hbad := countP_tupleList_any_fail xs p r
  have htot := countP_add_countP_not (tupleList xs r) (fun t => t.all p)
  rw [length_tupleList] at htot
  have h1 : (xs.length : ℝ) ^ r -
      (r : ℝ) * ((xs.countP (fun a => !p a) : ℝ) * (xs.length : ℝ) ^ (r - 1)) ≤
      ((tupleList xs r).countP (fun t => t.all p) : ℝ) := by
    have hR : (xs.length : ℝ) ^ r ≤ ((tupleList xs r).countP (fun t => t.all p) : ℝ) +
        (r : ℝ) * ((xs.countP (fun a => !p a) : ℝ) * (xs.length : ℝ) ^ (r - 1)) := by
      exact_mod_cast (show xs.length ^ r ≤ (tupleList xs r).countP (fun t => t.all p) +
        r * (xs.countP (fun a => !p a) * xs.length ^ (r - 1)) by omega)
    linarith
  cases r with
  | zero => simpa using h1
  | succ r =>
    have hne : (xs.length : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (List.length_eq_zero_iff.not.2 hxs)
    have hmul : (1 - ((r + 1 : ℕ) : ℝ) * ((xs.countP (fun a => !p a) : ℝ) / xs.length)) *
        (xs.length : ℝ) ^ (r + 1) = (xs.length : ℝ) ^ (r + 1) -
          ((r + 1 : ℕ) : ℝ) * ((xs.countP (fun a => !p a) : ℝ) * (xs.length : ℝ) ^ r) := by
      rw [pow_succ]
      field_simp [hne]
    simpa only [Nat.add_sub_cancel, hmul] using h1

private def ugReduceBlock {Rel : Type*} {q : ℕ} (T_q : CSP Rel (Fin q → Bool))
    (r : ℕ) (hq : 0 < q) (inc : List (Edge (Fin q → Fin q))) : CSP Rel (ℕ × (Fin q → Bool)) :=
  T_q.flatMap fun c =>
    (tupleList inc r).map fun hs =>
      ⟨c.rel, c.scope.zipWith (fun x e => (e.dst, x ∘ invFn hq e.constraint)) hs⟩

private theorem countP_ugReduceBlock_dictator_ge {Rel : Type*} {q : ℕ}
    (sem : Rel → List Bool → Bool) (T_q : CSP Rel (Fin q → Bool)) {r : ℕ}
    (hr : ∀ c ∈ T_q, c.scope.length ≤ r) (hq : 0 < q) (σ : ℕ → Fin q) (u : ℕ)
    {inc : List (Edge (Fin q → Fin q))} (hbi : ∀ e ∈ inc, Function.Bijective e.constraint)
    (hsrc : ∀ e ∈ inc, e.src = u) :
    let F_dict : ℕ × (Fin q → Bool) → Bool := fun p => p.2 (σ p.1)
    let goodP : Edge (Fin q → Fin q) → Bool := fun e => decide (e.constraint (σ e.src) = σ e.dst)
    (T_q.countP (Constraint.eval sem fun x => x (σ u))) *
        (tupleList inc r).countP (fun hs => hs.all goodP) ≤
      (ugReduceBlock T_q r hq inc).countP (Constraint.eval sem F_dict) := by
  intro F_dict goodP
  have hcheck : ∀ c ∈ T_q, c.eval sem (fun x => x (σ u)) = true →
      ((tupleList inc r).map fun hs => Constraint.mk c.rel
        (c.scope.zipWith (fun x e => (e.dst, x ∘ invFn hq e.constraint)) hs)).countP
          (Constraint.eval sem F_dict) ≥
      (tupleList inc r).countP (fun hs => hs.all goodP) := by
    intro c hcT hcok
    rw [List.countP_map]
    refine List.countP_mono_left fun hs hhs hall => ?_
    simp only [Function.comp_def, Constraint.eval]
    have hmap : (c.scope.zipWith (fun x e => (e.dst, fun y => x (invFn hq e.constraint y))) hs).map
        F_dict = c.scope.map (fun x => x (σ u)) := by
      refine List.ext_getElem ?_ fun i hi _ => ?_
      · simp [List.length_zipWith, length_mem_tupleList hhs, Nat.min_eq_left (hr c hcT)]
      · have hi_hs : i < hs.length := by
          simp only [List.length_map, List.length_zipWith] at hi
          exact (Nat.lt_min.1 hi).2
        have he_mem : hs[i] ∈ inc := (mem_tupleList_iff.1 hhs).2 hs[i] (List.getElem_mem hi_hs)
        have hgood : hs[i].constraint (σ hs[i].src) = σ hs[i].dst := by
          simpa [goodP] using List.all_eq_true.1 hall hs[i] (List.getElem_mem hi_hs)
        have hinv : invFn hq hs[i].constraint (σ hs[i].dst) = σ u := by
          rw [← hgood, invFn_apply hq (hbi hs[i] he_mem), hsrc hs[i] he_mem]
        simp [F_dict, hinv]
    rw [hmap]; exact hcok
  rw [ugReduceBlock, List.countP_flatMap]
  have hle : (T_q.map fun c => if c.eval sem (fun x => x (σ u)) then
        (tupleList inc r).countP (fun hs => hs.all goodP) else 0).sum ≤
      (T_q.map ((List.countP (Constraint.eval sem F_dict)) ∘ fun c =>
        (tupleList inc r).map fun hs => Constraint.mk c.rel
          (c.scope.zipWith (fun x e => (e.dst, x ∘ invFn hq e.constraint)) hs))).sum :=
    List.sum_le_sum fun c hc => by
      by_cases h : c.eval sem (fun x => x (σ u)) = true
      · simp only [h, ↓reduceIte, Function.comp_def]; exact hcheck c hc h
      · simp [h]
  refine le_trans ?_ hle
  clear hle hcheck hr
  induction T_q with
  | nil => simp
  | cons c cs ih =>
    simp only [List.countP_cons, List.map_cons, List.sum_cons]
    cases c.eval sem (fun x => x (σ u)) <;> simp <;> nlinarith

private theorem satFraction_ugReduceBlock_dictator {Rel : Type*} {q : ℕ}
    (sem : Rel → List Bool → Bool) (T_q : CSP Rel (Fin q → Bool)) {r : ℕ}
    (hr : ∀ c ∈ T_q, c.scope.length ≤ r) (hq : 0 < q) (σ : ℕ → Fin q) (u : ℕ)
    {inc : List (Edge (Fin q → Fin q))} (hinc : inc ≠ [])
    (hbi : ∀ e ∈ inc, Function.Bijective e.constraint) (hsrc : ∀ e ∈ inc, e.src = u) :
    let F_dict : ℕ × (Fin q → Bool) → Bool := fun p => p.2 (σ p.1)
    let failFrac : ℝ :=
      (inc.countP (fun e => !decide (e.constraint (σ e.src) = σ e.dst)) : ℝ) / inc.length
    (T_q.satFraction sem fun x => x (σ u)) - (r : ℝ) * failFrac ≤
      (ugReduceBlock T_q r hq inc).satFraction sem F_dict := by
  intro F_dict failFrac
  by_cases hT : T_q = []
  · simp only [hT, ugReduceBlock, List.flatMap_nil, satFraction_nil]
    have hfail : 0 ≤ failFrac := by positivity
    nlinarith
  · have hlen_pos : 0 < inc.length := List.length_pos_of_ne_nil hinc
    have hlen_eq : (ugReduceBlock T_q r hq inc).length = T_q.length * inc.length ^ r := by
      simp [ugReduceBlock, List.length_flatMap, List.map_const']
    have hne : ugReduceBlock T_q r hq inc ≠ [] := by
      intro h
      have := congrArg List.length h
      simp [hlen_eq, List.length_eq_zero_iff.not.2 hT, hlen_pos.ne'] at this
    rw [satFraction_of_ne_nil sem F_dict hne, satFraction_of_ne_nil sem _ hT, hlen_eq]
    let goodP : Edge (Fin q → Fin q) → Bool := fun e => decide (e.constraint (σ e.src) = σ e.dst)
    have hgoodR := one_sub_mul_failFrac_le_countP_tupleList hinc goodP r
    have hcountR : ((T_q.countP (Constraint.eval sem fun x => x (σ u)) : ℝ)) *
        ((tupleList inc r).countP (fun hs => hs.all goodP) : ℝ) ≤
        ((ugReduceBlock T_q r hq inc).countP (Constraint.eval sem F_dict) : ℝ) := by
      exact_mod_cast countP_ugReduceBlock_dictator_ge sem T_q hr hq σ u hbi hsrc
    have hTpos : (0 : ℝ) < T_q.length := Nat.cast_pos.2 (List.length_pos_of_ne_nil hT)
    have hIpos : (0 : ℝ) < (inc.length : ℝ) ^ r := by positivity
    have hsat_le : (T_q.countP (Constraint.eval sem fun x => x (σ u)) : ℝ) / T_q.length ≤ 1 :=
      (div_le_one hTpos).2 (Nat.cast_le.2 List.countP_le_length)
    have hfail_nonneg : 0 ≤ (r : ℝ) * failFrac := by positivity
    have hprod : (T_q.countP (Constraint.eval sem fun x => x (σ u)) : ℝ) / T_q.length -
        (r : ℝ) * failFrac ≤
        ((T_q.countP (Constraint.eval sem fun x => x (σ u)) : ℝ) / T_q.length) *
          (1 - (r : ℝ) * failFrac) := by nlinarith
    refine hprod.trans ?_
    rw [Nat.cast_mul, Nat.cast_pow, div_mul_eq_mul_div,
      div_le_div_iff₀ (by positivity) (by positivity)]
    have hstep1 := mul_le_mul_of_nonneg_left hgoodR
      (Nat.cast_nonneg (α := ℝ) (T_q.countP (Constraint.eval sem fun x => x (σ u))))
    nlinarith

private theorem countP_replicate_unit_flatMap {α : Type*} (k : ℕ) (l : List α) (p : α → Bool) :
    ((List.replicate k ()).flatMap fun _ => l).countP p = k * l.countP p := by
  rw [List.countP_flatMap]; simp

private theorem length_ugReduceRaw_eq {Rel : Type*} {q : ℕ} (T_q : CSP Rel (Fin q → Bool))
    (r K : ℕ) (hq : 0 < q) (g : Graph (Fin q → Fin q)) :
    ((ugReduceRaw T_q r K hq g).length : ℝ) = (T_q.length : ℝ) *
      ((activeVerts hq g).map fun u =>
        (weightMult r K (2 * g.edges.length) (incEdges hq g u).length : ℝ) *
          ((incEdges hq g u).length : ℝ) ^ r).sum := by
  rw [ugReduceRaw, List.length_flatMap, Nat.cast_list_sum, List.map_map]
  have hmap : ((activeVerts hq g).map (Nat.cast ∘ fun u =>
        (ugReduceVertex T_q r K (2 * g.edges.length) hq (incEdges hq g u)).length)) =
      (activeVerts hq g).map fun u => (T_q.length : ℝ) *
        ((weightMult r K (2 * g.edges.length) (incEdges hq g u).length : ℝ) *
          ((incEdges hq g u).length : ℝ) ^ r) :=
    List.map_congr_left fun u _ => by
      simp only [Function.comp_def, length_ugReduceVertex]
      push_cast; ring
  rw [hmap, List.sum_map_mul_left]

private theorem ugReduceRaw_ne_nil {Rel : Type*} {q : ℕ} {T_q : CSP Rel (Fin q → Bool)}
    {r K : ℕ} (hK : 0 < K) (hq : 0 < q) {g : Graph (Fin q → Fin q)}
    (hem : g.edges ≠ []) (hT : T_q ≠ []) : ugReduceRaw T_q r K hq g ≠ [] := by
  intro hnil
  have h0 : ((ugReduceRaw T_q r K hq g).length : ℝ) = 0 := by simp [hnil]
  rw [length_ugReduceRaw_eq] at h0
  have hTpos : (0 : ℝ) < T_q.length := Nat.cast_pos.2 (List.length_pos_of_ne_nil hT)
  have hDpos : 0 < 2 * g.edges.length := by have := List.length_pos_of_ne_nil hem; omega
  have hWpos := sum_weight_pos (r := r) hK (activeVerts hq g) (fun u => (incEdges hq g u).length)
    (sum_length_incEdges hq g) hDpos
    (fun u hu => List.length_pos_of_ne_nil (incEdges_ne_nil_of_mem_activeVerts hq hu))
  nlinarith

private theorem satFraction_ugReduceRaw_eq_weightedAvg {Rel : Type*}
    (sem : Rel → List Bool → Bool) {q : ℕ} (T_q : CSP Rel (Fin q → Bool)) {r K : ℕ}
    (hK : 0 < K) (hq : 0 < q) {g : Graph (Fin q → Fin q)} (hem : g.edges ≠ []) (hT : T_q ≠ [])
    (F : ℕ × (Fin q → Bool) → Bool) :
    let w : ℕ → ℝ := fun u =>
      (weightMult r K (2 * g.edges.length) (incEdges hq g u).length : ℝ) *
        ((incEdges hq g u).length : ℝ) ^ r
    let h : ℕ → ℝ := fun u => (ugReduceBlock T_q r hq (incEdges hq g u)).satFraction sem F
    (ugReduceRaw T_q r K hq g).satFraction sem F =
      ((activeVerts hq g).map fun u => w u * h u).sum / ((activeVerts hq g).map w).sum := by
  intro w h
  have hDpos : 0 < 2 * g.edges.length := by have := List.length_pos_of_ne_nil hem; omega
  have hWpos := sum_weight_pos (r := r) hK (activeVerts hq g) (fun u => (incEdges hq g u).length)
    (sum_length_incEdges hq g) hDpos
    (fun u hu => List.length_pos_of_ne_nil (incEdges_ne_nil_of_mem_activeVerts hq hu))
  rw [satFraction_of_ne_nil sem F (ugReduceRaw_ne_nil hK hq hem hT), length_ugReduceRaw_eq]
  have hnum : ((ugReduceRaw T_q r K hq g).countP (Constraint.eval sem F) : ℝ) =
      (T_q.length : ℝ) * ((activeVerts hq g).map fun u => w u * h u).sum := by
    rw [ugReduceRaw, List.countP_flatMap, Nat.cast_list_sum, List.map_map]
    have hmap : ((activeVerts hq g).map (Nat.cast ∘ List.countP (Constraint.eval sem F) ∘
          fun u => ugReduceVertex T_q r K (2 * g.edges.length) hq (incEdges hq g u))) =
        (activeVerts hq g).map fun u => (T_q.length : ℝ) * (w u * h u) := by
      refine List.map_congr_left fun u hu => ?_
      have hinc_ne := incEdges_ne_nil_of_mem_activeVerts hq hu
      have hblk_len : (ugReduceBlock T_q r hq (incEdges hq g u)).length =
          T_q.length * (incEdges hq g u).length ^ r := by
        simp [ugReduceBlock, List.length_flatMap, List.map_const']
      have hblk_ne : ugReduceBlock T_q r hq (incEdges hq g u) ≠ [] := by
        intro hnil
        have := congrArg List.length hnil
        simp [hblk_len, List.length_eq_zero_iff.not.2 hT,
          List.length_eq_zero_iff.not.2 hinc_ne] at this
      have hTpos : (T_q.length : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (List.length_eq_zero_iff.not.2 hT)
      have hIpos : ((incEdges hq g u).length : ℝ) ^ r ≠ 0 :=
        pow_ne_zero r (Nat.cast_ne_zero.2 (List.length_eq_zero_iff.not.2 hinc_ne))
      simp only [Function.comp_def, ugReduceVertex, countP_replicate_unit_flatMap, h,
        satFraction_of_ne_nil sem F hblk_ne, hblk_len, w]
      change ((weightMult r K (2 * g.edges.length) (incEdges hq g u).length *
          (ugReduceBlock T_q r hq (incEdges hq g u)).countP (Constraint.eval sem F) : ℕ) : ℝ) = _
      push_cast
      field_simp [hTpos, hIpos]
    rw [hmap, List.sum_map_mul_left]
  rw [hnum]
  have hTpos : (T_q.length : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (List.length_eq_zero_iff.not.2 hT)
  have hWdef : ((activeVerts hq g).map fun u =>
      (weightMult r K (2 * g.edges.length) (incEdges hq g u).length : ℝ) *
        ((incEdges hq g u).length : ℝ) ^ r).sum = ((activeVerts hq g).map w).sum := rfl
  rw [hWdef]
  field_simp [hTpos, hWpos.ne']

private theorem sum_incEdges_unsat_eq {q : ℕ} (hq : 0 < q) {g : Graph (Fin q → Fin q)}
    (hg : IsUniqueGame g) (σ : ℕ → Fin q) :
    ((activeVerts hq g).map fun u =>
      ((incEdges hq g u).countP (fun e => !decide (e.constraint (σ e.src) = σ e.dst)) : ℝ)).sum =
      (2 * g.edges.length : ℝ) * (g.toGraph permutationEval).unsatFrac σ := by
  have hpart := sum_activeVerts_incEdges hq g
    (f := fun e => if !decide (e.constraint (σ e.src) = σ e.dst) then (1 : ℝ) else 0)
  have hcount_eq : ∀ l : List (Edge (Fin q → Fin q)),
      (l.map fun e => if !decide (e.constraint (σ e.src) = σ e.dst) then (1 : ℝ) else 0).sum =
      (l.countP fun e => !decide (e.constraint (σ e.src) = σ e.dst) : ℝ) := by
    intro l
    induction l with
    | nil => simp
    | cons e es ih =>
      simp only [List.map_cons, List.sum_cons, List.countP_cons, ih]
      cases decide (e.constraint (σ e.src) = σ e.dst) <;> simp [add_comm]
  simp_rw [hcount_eq] at hpart
  rw [hpart]
  have hsat := countP_halfEdges_sat_eq hq hg σ
  have htotR : ((halfEdges hq g).countP
      (fun e => decide (e.constraint (σ e.src) = σ e.dst)) : ℝ) +
      ((halfEdges hq g).countP (fun e => !decide (e.constraint (σ e.src) = σ e.dst)) : ℝ) =
      2 * (g.edges.length : ℝ) := by
    have htot := countP_add_countP_not (halfEdges hq g)
      (fun e => decide (e.constraint (σ e.src) = σ e.dst))
    rw [length_halfEdges] at htot
    exact_mod_cast htot
  linarith

private theorem le_degAvg_dictator {Rel : Type*} (sem : Rel → List Bool → Bool) {q : ℕ}
    (T_q : CSP Rel (Fin q → Bool)) {r : ℕ} (hr : ∀ c ∈ T_q, c.scope.length ≤ r) (hq : 0 < q)
    {β : ℝ} (hdict : ∀ i : Fin q, β ≤ T_q.satFraction sem fun x => x i)
    {g : Graph (Fin q → Fin q)} (hg : IsUniqueGame g) (hem : g.edges ≠ []) (σ : ℕ → Fin q) :
    let F_dict : ℕ × (Fin q → Bool) → Bool := fun p => p.2 (σ p.1)
    let h : ℕ → ℝ := fun u => (ugReduceBlock T_q r hq (incEdges hq g u)).satFraction sem F_dict
    β - (r : ℝ) * (g.toGraph permutationEval).unsatFrac σ ≤
      ((activeVerts hq g).map fun u => ((incEdges hq g u).length : ℝ) * h u).sum /
        (2 * g.edges.length : ℝ) := by
  intro F_dict h
  have hterm : ∀ u ∈ activeVerts hq g,
      β * ((incEdges hq g u).length : ℝ) -
        (r : ℝ) * ((incEdges hq g u).countP
          (fun e => !decide (e.constraint (σ e.src) = σ e.dst)) : ℝ) ≤
      ((incEdges hq g u).length : ℝ) * h u := by
    intro u hu
    have hinc_ne := incEdges_ne_nil_of_mem_activeVerts hq hu
    have hdpos : (0 : ℝ) < (incEdges hq g u).length :=
      Nat.cast_pos.2 (List.length_pos_of_ne_nil hinc_ne)
    have hstep := satFraction_ugReduceBlock_dictator sem T_q hr hq σ u hinc_ne
      (fun e he => bijective_of_mem_halfEdges hq hg (List.mem_filter.1 he).1)
      (fun e he => by simpa using (List.mem_filter.1 he).2)
    have h1 : β - (r : ℝ) * (((incEdges hq g u).countP
        (fun e => !decide (e.constraint (σ e.src) = σ e.dst)) : ℝ) /
        (incEdges hq g u).length) ≤ h u := by linarith [hdict (σ u)]
    have h2 := mul_le_mul_of_nonneg_left h1 hdpos.le
    have h3 : ((incEdges hq g u).length : ℝ) * (β - (r : ℝ) *
        (((incEdges hq g u).countP (fun e => !decide (e.constraint (σ e.src) = σ e.dst)) : ℝ) /
          (incEdges hq g u).length)) =
        β * ((incEdges hq g u).length : ℝ) -
          (r : ℝ) * ((incEdges hq g u).countP
            (fun e => !decide (e.constraint (σ e.src) = σ e.dst)) : ℝ) := by
      field_simp [hdpos.ne']
    linarith
  have hsum_le := List.sum_le_sum hterm
  have hsub_split : ∀ (l : List ℕ) (a b : ℕ → ℝ),
      (l.map fun u => a u - b u).sum = (l.map a).sum - (l.map b).sum := by
    intro l a b; induction l with | nil => simp | cons _ _ ih => simp [ih]; ring
  rw [hsub_split, List.sum_map_mul_left, List.sum_map_mul_left] at hsum_le
  have hsum_d : ((activeVerts hq g).map fun u => ((incEdges hq g u).length : ℝ)).sum =
      (2 * g.edges.length : ℝ) := by
    have : (((activeVerts hq g).map fun u => (incEdges hq g u).length).sum : ℝ) =
        (2 * g.edges.length : ℝ) := by exact_mod_cast sum_length_incEdges hq g
    simpa [Nat.cast_list_sum, List.map_map, Function.comp_def] using this
  rw [hsum_d, sum_incEdges_unsat_eq hq hg σ] at hsum_le
  have hDpos : (0 : ℝ) < 2 * g.edges.length := by
    have := List.length_pos_of_ne_nil hem; positivity
  have hmne : (g.edges.length : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (List.length_eq_zero_iff.not.2 hem)
  have hdiv := div_le_div_of_nonneg_right hsum_le hDpos.le
  have hsimp : (β * (2 * g.edges.length : ℝ) -
      (r : ℝ) * ((2 * g.edges.length : ℝ) * (g.toGraph permutationEval).unsatFrac σ)) /
      (2 * g.edges.length : ℝ) =
      β - (r : ℝ) * (g.toGraph permutationEval).unsatFrac σ := by
    field_simp [hmne]
  rwa [hsimp] at hdiv

/-- **Completeness of `ugReduceRaw`:** if `IsUniqueGame g` has value `≥ 1 - ε_UG` and dictators
pass `T_q` with probability `≥ β`, then `(ugReduceRaw ... g).optVal sem ≥ β - r * ε_UG - 1 / K`. -/
theorem le_optVal_ugReduceRaw {Rel : Type*} (sem : Rel → List Bool → Bool) {q : ℕ}
    (T_q : CSP Rel (Fin q → Bool)) {r K : ℕ} (hK : 0 < K) (hr : ∀ c ∈ T_q, c.scope.length ≤ r)
    (hq : 0 < q) {β εUG : ℝ} (hβ1 : β ≤ 1)
    (hdict : ∀ i : Fin q, β ≤ T_q.satFraction sem fun x => x i)
    {g : Graph (Fin q → Fin q)} (hg : IsUniqueGame g)
    (hval : 1 - εUG ≤ 1 - (g.toGraph permutationEval).unsatVal) :
    β - (r : ℝ) * εUG - 1 / (K : ℝ) ≤ (ugReduceRaw T_q r K hq g).optVal sem := by
  by_cases hem : g.edges = []
  · have hnil : ugReduceRaw T_q r K hq g = [] := by
      simp [ugReduceRaw, activeVerts, halfEdges, hem]
    rw [hnil, optVal_nil]
    have hε0 : 0 ≤ εUG := by linarith [(g.toGraph permutationEval).unsatVal_nonneg]
    have hKpos : (0 : ℝ) < K := by positivity
    nlinarith [div_nonneg (show (0 : ℝ) ≤ 1 by norm_num) hKpos.le]
  · by_cases hT : T_q = []
    · have hnil : ugReduceRaw T_q r K hq g = [] := by
        simp [ugReduceRaw, ugReduceVertex, hT]
      rw [hnil, optVal_nil]
      have hε0 : 0 ≤ εUG := by linarith [(g.toGraph permutationEval).unsatVal_nonneg]
      have hKpos : (0 : ℝ) < K := by positivity
      nlinarith [div_nonneg (show (0 : ℝ) ≤ 1 by norm_num) hKpos.le]
    · have : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
      obtain ⟨σ, hσ⟩ := (g.toGraph permutationEval).exists_unsatFrac_eq_unsatVal
      let F_dict : ℕ × (Fin q → Bool) → Bool := fun p => p.2 (σ p.1)
      refine le_trans ?_ ((ugReduceRaw T_q r K hq g).satFraction_le_optVal sem F_dict)
      rw [satFraction_ugReduceRaw_eq_weightedAvg sem T_q hK hq hem hT F_dict]
      have hDpos : 0 < 2 * g.edges.length := by have := List.length_pos_of_ne_nil hem; omega
      have hbal := (abs_sub_le_iff.1 (abs_weightedAvg_sub_degAvg_le (r := r) hK (activeVerts hq g)
        (fun u => (incEdges hq g u).length)
        (fun u => (ugReduceBlock T_q r hq (incEdges hq g u)).satFraction sem F_dict)
        (2 * g.edges.length) (sum_length_incEdges hq g) hDpos
        (fun u hu => List.length_pos_of_ne_nil (incEdges_ne_nil_of_mem_activeVerts hq hu))
        (fun u _ => (ugReduceBlock T_q r hq (incEdges hq g u)).satFraction_mem_Icc sem F_dict))).2
      have hdeg := le_degAvg_dictator sem T_q hr hq hdict hg hem σ
      have huf : (g.toGraph permutationEval).unsatFrac σ ≤ εUG := by linarith
      have hcast : ((2 * g.edges.length : ℕ) : ℝ) = 2 * (g.edges.length : ℝ) := by push_cast; ring
      rw [hcast] at hbal
      nlinarith

/-- **Completeness of `ugReduce`:** combines `le_optVal_ugReduceRaw`, Exercise 7.31(a)–(b), and
injective relabeling. -/
theorem le_optVal_ugReduce {Rel : Type*} (sem : Rel → List Bool → Bool) {q : ℕ}
    (T_q : CSP Rel (Fin q → Bool)) {r K M : ℕ} (hK : 0 < K) (hM : 0 < M) (hrM : r ≤ M)
    (hr : ∀ c ∈ T_q, c.scope.length ≤ r) (hq : 0 < q) {β εUG : ℝ} (hβ1 : β ≤ 1)
    (hdict : ∀ i : Fin q, β ≤ T_q.satFraction sem fun x => x i)
    {g : Graph (Fin q → Fin q)} (hg : IsUniqueGame g)
    (hval : 1 - εUG ≤ 1 - (g.toGraph permutationEval).unsatVal) :
    β - (r : ℝ) * εUG - 1 / (K : ℝ) - (r : ℝ) ^ 2 / M ≤ (ugReduce T_q r K M hq g).optVal sem := by
  rw [ugReduce, optVal_relabel_of_injective sem (varCode_injective q M)]
  have h1 := le_optVal_ugReduceRaw sem T_q hK hr hq hβ1 hdict hg hval
  have h2 := optVal_le_optVal_cloneCSP sem (F := ugReduceRaw T_q r K hq g) hM
    (fun _ hc => scope_length_le_ugReduceRaw hq g hc)
  have h3 := (abs_sub_le_iff.1 (abs_optVal_dedupScopes_cloneCSP_sub_le sem hM hrM
    (ugReduceRaw T_q r K hq g))).2
  linarith

/-! ### Soundness of `ugReduceRaw` and `ugReduce` -/

/-- Average neighbor function `g_u(x) = E_{(u,v,π) ~ inc(u)} [h(v, x ∘ π⁻¹)]` from
O'Donnell Exercise 7.30(b). -/
noncomputable def avgNbr {q : ℕ} (hq : 0 < q) (g : Graph (Fin q → Fin q))
    (h : ℕ × (Fin q → Bool) → ℝ) (u : ℕ) (x : Fin q → Bool) : ℝ :=
  ((incEdges hq g u).map fun e => h (e.dst, x ∘ invFn hq e.constraint)).sum /
    (incEdges hq g u).length

/-- `avgNbr` preserves the `[-1, 1]` bound. -/
theorem abs_avgNbr_le_one {q : ℕ} (hq : 0 < q) (g : Graph (Fin q → Fin q))
    {h : ℕ × (Fin q → Bool) → ℝ} (hh : ∀ p, |h p| ≤ 1) (u : ℕ) (x : Fin q → Bool) :
    |avgNbr hq g h u x| ≤ 1 := by
  by_cases hinc : incEdges hq g u = []
  · simp [avgNbr, hinc]
  · have hdpos : (0 : ℝ) < (incEdges hq g u).length :=
      Nat.cast_pos.2 (List.length_pos_of_ne_nil hinc)
    rw [avgNbr, abs_div, abs_of_pos hdpos, div_le_one hdpos]
    have hsum : ∀ l : List (Edge (Fin q → Fin q)),
        |(l.map fun e => h (e.dst, x ∘ invFn hq e.constraint)).sum| ≤ l.length := by
      intro l
      induction l with
      | nil => simp
      | cons e es ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
        linarith [abs_add_le (h (e.dst, x ∘ invFn hq e.constraint))
          ((es.map fun e => h (e.dst, x ∘ invFn hq e.constraint)).sum),
          hh (e.dst, x ∘ invFn hq e.constraint)]
    exact hsum (incEdges hq g u)

private theorem sum_flatMap_real {α β : Type*} (l : List α) (f : α → List β) (phi : β → ℝ) :
    ((l.flatMap f).map phi).sum = (l.map fun a => ((f a).map phi).sum).sum := by
  induction l with
  | nil => simp
  | cons a as ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]

private theorem sum_map_eq_sum_fin {α : Type*} (xs : List α) (g : α → ℝ) :
    (xs.map g).sum = ∑ i : Fin xs.length, g xs[i] := by
  conv_lhs => rw [← List.ofFn_getElem (xs := xs)]
  rw [List.map_ofFn, List.sum_ofFn]; rfl

private theorem sum_map_tupleList_idx {α : Type*} {r k : ℕ} (hkr : k ≤ r)
    {xs : List α} (hxs : xs ≠ []) (f : (Fin k → α) → ℝ) :
    ((tupleList xs r).map fun ts =>
      f fun i => ts.getD i.val (xs.head hxs)).sum =
      (xs.length : ℝ) ^ (r - k) * ∑ g : Fin k → Fin xs.length, f (fun i => xs[g i]) := by
  induction r generalizing k with
  | zero =>
    obtain rfl : k = 0 := by omega
    simp only [tupleList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      Nat.sub_self, pow_zero, one_mul, Fintype.sum_unique]
    exact congrArg f (funext fun i => i.elim0)
  | succ r ih =>
    cases k with
    | zero =>
      have h0 : ∀ ts : List α, (fun i : Fin 0 => ts.getD i.val (xs.head hxs)) = default :=
        fun _ => funext fun i => i.elim0
      have h0' : (fun i : Fin 0 => xs[(default : Fin 0 → Fin xs.length) i]) = default :=
        funext fun i => i.elim0
      simp only [h0, h0', List.map_const', List.sum_replicate, length_tupleList, nsmul_eq_mul,
        Nat.cast_pow, Nat.sub_zero, Fintype.sum_unique]
    | succ k =>
      have hkr' : k ≤ r := by omega
      rw [tupleList, sum_flatMap_real]
      have hinner : ∀ x : α,
          (((tupleList xs r).map (x :: ·)).map fun ts =>
            f fun i : Fin (k + 1) => ts.getD i.val (xs.head hxs)).sum =
          (xs.length : ℝ) ^ (r - k) * ∑ g : Fin k → Fin xs.length,
            f (Fin.cons x fun i => xs[g i]) := fun x => by
        rw [List.map_map]
        have heq : ((fun ts : List α =>
              f fun i : Fin (k + 1) => ts.getD i.val (xs.head hxs)) ∘ (x :: ·)) =
            (fun ts : List α =>
              f (Fin.cons x fun i : Fin k => ts.getD i.val (xs.head hxs))) := by
          funext ts; apply congrArg f; funext i
          refine Fin.cases ?_ (fun j => ?_) i <;> simp
        rw [heq]; exact ih hkr' (fun g => f (Fin.cons x g))
      simp_rw [hinner]
      rw [List.sum_map_mul_left, Nat.succ_sub_succ]
      congr 1
      rw [sum_map_eq_sum_fin]
      have hsum := (Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (k + 1) => Fin xs.length))
        (fun g => f (fun i => xs[g i]))).symm
      rw [Fintype.sum_prod_type] at hsum
      rw [hsum]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun g _ => ?_
      apply congrArg f
      funext i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp

private theorem satProb_zipWith_eq_sum_fourierCoeff {Rel : Type*} {q : ℕ}
    (sem : Rel → List Bool → Bool) {r : ℕ} (hq : 0 < q) (h : ℕ × (Fin q → Bool) → ℝ)
    {inc : List (Edge (Fin q → Fin q))} (hinc : inc ≠ [])
    {c : Constraint Rel (Fin q → Bool)} (hr : c.scope.length ≤ r)
    {hs : List (Edge (Fin q → Fin q))} (hhs : hs ∈ tupleList inc r) :
    (⟨c.rel, c.scope.zipWith (fun x e => (e.dst, x ∘ invFn hq e.constraint)) hs⟩ :
      Constraint Rel (ℕ × (Fin q → Bool))).satProb sem h =
      ∑ S : Finset (Fin c.scope.length),
        fourierCoeff (fun a : Fin c.scope.length → Bool =>
          if sem c.rel (List.ofFn a) then (1 : ℝ) else 0) S *
          ∏ i ∈ S, h ((hs.getD i.val (inc.head hinc)).dst,
            c.scope[i] ∘ invFn hq (hs.getD i.val (inc.head hinc)).constraint) := by
  rw [Constraint.satProb_eq_sum_fourierCoeff]
  have hlen : (c.scope.zipWith (fun x e => (e.dst, x ∘ invFn hq e.constraint)) hs).length =
      c.scope.length := by
    simp [List.length_zipWith, length_mem_tupleList hhs, Nat.min_eq_left hr]
  refine Finset.sum_equiv (Equiv.finsetCongr (finCongr hlen)) (by simp) fun S _ => ?_
  congr 1
  · have hf : ∀ b : Fin (c.scope.zipWith
          (fun x e => (e.dst, x ∘ invFn hq e.constraint)) hs).length → Bool,
        sem c.rel (List.ofFn b) = sem c.rel (List.ofFn (b ∘ (finCongr hlen).symm)) := fun b =>
      congrArg (sem c.rel) (List.ext_getElem (by simp [hlen]) fun i hi _ => by simp)
    rw [fourierCoeff, fourierCoeff, Fintype.expect_eq_sum_div_card,
      Fintype.expect_eq_sum_div_card]
    congr 1
    · refine Fintype.sum_equiv (Equiv.arrowCongr (finCongr hlen) (Equiv.refl Bool)) _ _
        fun b => ?_
      rw [hf b]
      congr 1
      simp only [chi, Equiv.finsetCongr_apply, Finset.prod_map, Equiv.coe_toEmbedding,
        Equiv.arrowCongr, Equiv.coe_fn_mk, Equiv.refl_apply, Function.comp_apply,
        Equiv.symm_apply_apply]
    · simp [hlen]
  · simp only [Equiv.finsetCongr_apply, Finset.prod_map, Equiv.coe_toEmbedding]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hi_hs : i.val < hs.length :=
      (hr.trans_eq (length_mem_tupleList hhs).symm).trans_lt' (hlen ▸ i.isLt)
    simp [hi_hs]

private theorem sum_prod_div_pow_eq_prod_avg {k m : ℕ} (hm : 0 < m)
    (F : Fin k → Fin m → ℝ) (S : Finset (Fin k)) :
    (∑ f : Fin k → Fin m, ∏ i ∈ S, F i (f i)) / (m : ℝ) ^ k =
      ∏ i ∈ S, (∑ j : Fin m, F i j) / (m : ℝ) := by
  have hmpos : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hsplit : ∀ f : Fin k → Fin m,
      (∏ i ∈ S, F i (f i)) = ∏ i : Fin k, if i ∈ S then F i (f i) else 1 := fun f => by
    rw [Finset.prod_ite_mem, Finset.univ_inter]
  simp_rw [hsplit]
  rw [(Fintype.prod_sum fun (i : Fin k) (j : Fin m) => if i ∈ S then F i j else (1 : ℝ)).symm,
    ← Finset.prod_mul_prod_compl S]
  have hcompl : (∏ i ∈ Sᶜ, ∑ _j : Fin m, if i ∈ S then F i _j else (1 : ℝ)) =
      (m : ℝ) ^ (k - #S) := by
    have h1 : ∀ i ∈ Sᶜ, (∑ _j : Fin m, if i ∈ S then F i _j else (1 : ℝ)) = m := fun i hi => by
      simp [Finset.mem_compl.1 hi]
    rw [Finset.prod_congr rfl h1, Finset.prod_const, Finset.card_compl, Fintype.card_fin]
  have hin : (∏ i ∈ S, ∑ j : Fin m, if i ∈ S then F i j else (1 : ℝ)) =
      ∏ i ∈ S, ∑ j : Fin m, F i j :=
    Finset.prod_congr rfl fun i hi => by simp [hi]
  rw [hcompl, hin, mul_comm]
  have hcard : #S ≤ k := by simpa [Fintype.card_fin] using Finset.card_le_univ S
  have hpow : (m : ℝ) ^ k = (m : ℝ) ^ (k - #S) * (m : ℝ) ^ #S := by
    rw [← pow_add, Nat.sub_add_cancel hcard]
  rw [hpow, mul_div_mul_left _ _ (by positivity), Finset.prod_div_distrib, Finset.prod_const]

private theorem sum_satProb_tupleList_eq_satProb_avgNbr {Rel : Type*} {q : ℕ}
    (sem : Rel → List Bool → Bool) {r : ℕ} (hq : 0 < q) (g : Graph (Fin q → Fin q))
    (h : ℕ × (Fin q → Bool) → ℝ) (u : ℕ) (hinc : incEdges hq g u ≠ [])
    {c : Constraint Rel (Fin q → Bool)} (hr : c.scope.length ≤ r) :
    ((tupleList (incEdges hq g u) r).map fun hs =>
      (⟨c.rel, c.scope.zipWith (fun x e => (e.dst, x ∘ invFn hq e.constraint)) hs⟩ :
        Constraint Rel (ℕ × (Fin q → Bool))).satProb sem h).sum /
      ((incEdges hq g u).length : ℝ) ^ r =
      c.satProb sem (avgNbr hq g h u) := by
  set inc := incEdges hq g u
  have hlen_pos : 0 < inc.length := List.length_pos_of_ne_nil hinc
  rw [List.map_congr_left fun hs hhs =>
        satProb_zipWith_eq_sum_fourierCoeff sem hq h hinc hr hhs,
      sum_map_tupleList_idx hr hinc (f := fun es : Fin c.scope.length → Edge (Fin q → Fin q) =>
        ∑ S : Finset (Fin c.scope.length),
          fourierCoeff (fun a : Fin c.scope.length → Bool =>
            if sem c.rel (List.ofFn a) then (1 : ℝ) else 0) S *
            ∏ i ∈ S, h ((es i).dst, c.scope[i] ∘ invFn hq (es i).constraint)),
      Constraint.satProb_eq_sum_fourierCoeff]
  have hr_eq : (inc.length : ℝ) ^ r =
      (inc.length : ℝ) ^ (r - c.scope.length) * (inc.length : ℝ) ^ c.scope.length := by
    rw [← pow_add, Nat.sub_add_cancel hr]
  rw [Finset.sum_comm, hr_eq, mul_div_mul_left _ _ (by positivity), Finset.sum_div]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [← Finset.mul_sum, mul_div_assoc,
    sum_prod_div_pow_eq_prod_avg hlen_pos
      (fun i j => h (inc[j].dst, c.scope[i] ∘ invFn hq inc[j].constraint)) S]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  have hsum_eq : (∑ j : Fin inc.length, h (inc[j].dst, c.scope[i] ∘ invFn hq inc[j].constraint)) =
      (inc.map fun e => h (e.dst, c.scope[i] ∘ invFn hq e.constraint)).sum := by
    conv_rhs => rw [← List.ofFn_getElem (xs := inc)]
    rw [List.map_ofFn, List.sum_ofFn]; rfl
  simp only [avgNbr, hsum_eq]; rfl

private theorem expectedSatFraction_ugReduceRaw_eq_weightedAvg {Rel : Type*}
    (sem : Rel → List Bool → Bool) {q : ℕ} (T_q : CSP Rel (Fin q → Bool)) {r K : ℕ}
    (hK : 0 < K) (hr : ∀ c ∈ T_q, c.scope.length ≤ r) (hq : 0 < q)
    {g : Graph (Fin q → Fin q)} (hem : g.edges ≠ []) (hT : T_q ≠ [])
    (h : ℕ × (Fin q → Bool) → ℝ) :
    let w : ℕ → ℝ := fun u =>
      (weightMult r K (2 * g.edges.length) (incEdges hq g u).length : ℝ) *
        ((incEdges hq g u).length : ℝ) ^ r
    (ugReduceRaw T_q r K hq g).expectedSatFraction sem h =
      ((activeVerts hq g).map fun u => w u * T_q.expectedSatFraction sem (avgNbr hq g h u)).sum /
        ((activeVerts hq g).map w).sum := by
  intro w
  have hDpos : 0 < 2 * g.edges.length := by have := List.length_pos_of_ne_nil hem; omega
  have hWpos := sum_weight_pos (r := r) hK (activeVerts hq g) (fun u => (incEdges hq g u).length)
    (sum_length_incEdges hq g) hDpos
    (fun u hu => List.length_pos_of_ne_nil (incEdges_ne_nil_of_mem_activeVerts hq hu))
  rw [expectedSatFraction_of_ne_nil sem h (ugReduceRaw_ne_nil hK hq hem hT), length_ugReduceRaw_eq]
  have hnum : ((ugReduceRaw T_q r K hq g).map (Constraint.satProb sem h)).sum =
      (T_q.length : ℝ) * ((activeVerts hq g).map fun u =>
        w u * T_q.expectedSatFraction sem (avgNbr hq g h u)).sum := by
    rw [ugReduceRaw, sum_flatMap_real]
    have hmap : ((activeVerts hq g).map fun u =>
          ((ugReduceVertex T_q r K (2 * g.edges.length) hq (incEdges hq g u)).map
            (Constraint.satProb sem h)).sum) =
        (activeVerts hq g).map fun u =>
          (T_q.length : ℝ) * (w u * T_q.expectedSatFraction sem (avgNbr hq g h u)) := by
      refine List.map_congr_left fun u hu => ?_
      have hinc_ne := incEdges_ne_nil_of_mem_activeVerts hq hu
      have hIpos : ((incEdges hq g u).length : ℝ) ^ r ≠ 0 :=
        pow_ne_zero r (Nat.cast_ne_zero.2 (List.length_eq_zero_iff.not.2 hinc_ne))
      rw [ugReduceVertex, sum_flatMap_real]
      simp only [List.map_const', List.sum_replicate, nsmul_eq_mul, List.length_replicate,
        sum_flatMap_real, List.map_map]
      have hinner : (T_q.map fun c => ((tupleList (incEdges hq g u) r).map
            (Constraint.satProb sem h ∘ fun hs =>
              ⟨c.rel, c.scope.zipWith (fun x e => (e.dst, x ∘ invFn hq e.constraint)) hs⟩)).sum) =
          T_q.map fun c => ((incEdges hq g u).length : ℝ) ^ r *
            c.satProb sem (avgNbr hq g h u) :=
        List.map_congr_left fun c hcT => by
          have h1 := sum_satProb_tupleList_eq_satProb_avgNbr sem hq g h u hinc_ne (hr c hcT)
          rw [div_eq_iff hIpos] at h1
          simpa only [Function.comp_def, mul_comm] using h1
      rw [hinner, List.sum_map_mul_left, expectedSatFraction_of_ne_nil sem _ hT]
      have hTpos : (T_q.length : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (List.length_eq_zero_iff.not.2 hT)
      simp only [w]; field_simp [hTpos]
    rw [hmap, List.sum_map_mul_left]
  rw [hnum]
  have hTpos : (T_q.length : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (List.length_eq_zero_iff.not.2 hT)
  have hWdef : ((activeVerts hq g).map fun u =>
      (weightMult r K (2 * g.edges.length) (incEdges hq g u).length : ℝ) *
        ((incEdges hq g u).length : ℝ) ^ r).sum = ((activeVerts hq g).map w).sum := rfl
  rw [hWdef]
  field_simp [hTpos, hWpos.ne']

/-- **Exercise 7.30(b) (degree-balanced form):** for any randomized assignment `h`,
`(ugReduceRaw ... g).expectedSatFraction sem h` is within `1 / K` of the degree-weighted average
`E_{u ~ d_u / D} [T_q.expectedSatFraction sem (avgNbr hq g h u)]`. -/
theorem expectedSatFraction_ugReduceRaw_le_degAvg {Rel : Type*} (sem : Rel → List Bool → Bool)
    {q : ℕ} (T_q : CSP Rel (Fin q → Bool)) {r K : ℕ} (hK : 0 < K)
    (hr : ∀ c ∈ T_q, c.scope.length ≤ r) (hq : 0 < q) {g : Graph (Fin q → Fin q)}
    (hem : g.edges ≠ []) (hT : T_q ≠ [])
    {h : ℕ × (Fin q → Bool) → ℝ} (hh : ∀ p, |h p| ≤ 1) :
    (ugReduceRaw T_q r K hq g).expectedSatFraction sem h ≤
      ((activeVerts hq g).map fun u =>
        ((incEdges hq g u).length : ℝ) * T_q.expectedSatFraction sem (avgNbr hq g h u)).sum /
        (2 * g.edges.length : ℝ) + 1 / (K : ℝ) := by
  rw [expectedSatFraction_ugReduceRaw_eq_weightedAvg sem T_q hK hr hq hem hT h]
  have hDpos : 0 < 2 * g.edges.length := by have := List.length_pos_of_ne_nil hem; omega
  have hbal := (abs_sub_le_iff.1 (abs_weightedAvg_sub_degAvg_le (r := r) hK (activeVerts hq g)
    (fun u => (incEdges hq g u).length)
    (fun u => T_q.expectedSatFraction sem (avgNbr hq g h u))
    (2 * g.edges.length) (sum_length_incEdges hq g) hDpos
    (fun u hu => List.length_pos_of_ne_nil (incEdges_ne_nil_of_mem_activeVerts hq hu))
    (fun u _ => T_q.expectedSatFraction_mem_Icc sem (abs_avgNbr_le_one hq g hh u)))).1
  have hDR : ((2 * g.edges.length : ℕ) : ℝ) = (2 * g.edges.length : ℝ) := by push_cast; ring
  rw [hDR] at hbal
  linarith

/-! #### Randomized labeling extraction (Exercise 7.30(c)–(g)) -/

private noncomputable def candPairProb {q : ℕ} (cand : ℕ → Finset (Fin q))
    (e : Edge (Fin q → Fin q)) : ℝ :=
  if (cand e.src).Nonempty ∧ (cand e.dst).Nonempty then
    ((Finset.univ.filter fun p : Fin q × Fin q =>
      p.1 ∈ cand e.src ∧ p.2 ∈ cand e.dst ∧ e.constraint p.1 = p.2).card : ℝ) /
      ((cand e.src).card * (cand e.dst).card)
  else 0

private theorem card_cand_le {q : ℕ} (hq : 0 < q) (g : Graph (Fin q → Fin q))
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) {h : ℕ × (Fin q → Bool) → ℝ} (hh : ∀ p, |h p| ≤ 1)
    (u : ℕ) :
    let notable := Finset.univ.filter fun i : Fin q =>
      ε / 2 ≤ stableInfluence (1 - ε) i (fun x => h (u, x))
    let nbrNotable := Finset.univ.filter fun i : Fin q =>
      ε < stableInfluence (1 - ε) i (avgNbr hq g h u)
    (((notable ∪ nbrNotable).card : ℝ)) ≤ 3 / ε ^ 2 := by
  intro notable nbrNotable
  have h1 := mul_card_filter_le_stableInfluence_le_one hε0.le hε1 (ε / 2) (fun x => hh (u, x))
  have h2 := mul_card_filter_le_stableInfluence_le_one hε0.le hε1 ε (abs_avgNbr_le_one hq g hh u)
  have hsub : nbrNotable ⊆
      Finset.univ.filter fun i => ε ≤ stableInfluence (1 - ε) i (avgNbr hq g h u) := by
    intro i hi
    simp only [nbrNotable, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact le_of_lt hi
  have h2' : ε * ε * (nbrNotable.card : ℝ) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (Nat.cast_le.2 (Finset.card_le_card hsub)) (by positivity)).trans h2
  have hunion : ((notable ∪ nbrNotable).card : ℝ) ≤ notable.card + nbrNotable.card := by
    exact_mod_cast Finset.card_union_le notable nbrNotable
  rw [le_div_iff₀ (sq_pos_of_pos hε0)]
  nlinarith

private theorem degAvg_nbrNotable_ge {Rel : Type*} (sem : Rel → List Bool → Bool) {q : ℕ}
    (T_q : CSP Rel (Fin q → Bool)) (hq : 0 < q) {g : Graph (Fin q → Fin q)} (hem : g.edges ≠ [])
    {α err ε γ : ℝ} (hε0 : 0 < ε)
    (hsound : ∀ f : (Fin q → Bool) → ℝ, (∀ x, |f x| ≤ 1) →
      (∀ i, stableInfluence (1 - ε) i f ≤ ε) → T_q.expectedSatFraction sem f ≤ α + err)
    {h : ℕ × (Fin q → Bool) → ℝ} (hh : ∀ p, |h p| ≤ 1)
    (havg : α + err + γ ≤
      ((activeVerts hq g).map fun u =>
        ((incEdges hq g u).length : ℝ) * T_q.expectedSatFraction sem (avgNbr hq g h u)).sum /
        (2 * g.edges.length : ℝ)) :
    let nbrNotable (u : ℕ) : Finset (Fin q) :=
      Finset.univ.filter fun i => ε < stableInfluence (1 - ε) i (avgNbr hq g h u)
    γ * (2 * g.edges.length : ℝ) ≤
      ((activeVerts hq g).map fun u =>
        if (nbrNotable u).Nonempty then ((incEdges hq g u).length : ℝ) else 0).sum := by
  classical
  intro nbrNotable
  have hDpos : (0 : ℝ) < 2 * g.edges.length := by have := List.length_pos_of_ne_nil hem; positivity
  have hsum_d : ((activeVerts hq g).map fun u => ((incEdges hq g u).length : ℝ)).sum =
      (2 * g.edges.length : ℝ) := by
    have : (((activeVerts hq g).map fun u => (incEdges hq g u).length).sum : ℝ) =
        (2 * g.edges.length : ℝ) := by exact_mod_cast sum_length_incEdges hq g
    simpa [Nat.cast_list_sum, List.map_map, Function.comp_def] using this
  have hae : 0 ≤ α + err := by
    have h0 := (T_q.expectedSatFraction_mem_Icc sem
      (fun _ => by norm_num : ∀ x : Fin q → Bool, |(0 : ℝ)| ≤ 1)).1
    have h0s : T_q.expectedSatFraction sem (fun _ => 0) ≤ α + err :=
      hsound (fun _ => 0) (fun _ => by norm_num) fun i => by
        have hzero : stableInfluence (1 - ε) i (fun _ : Fin q → Bool => (0 : ℝ)) = 0 := by
          rw [stableInfluence_eq_sum]
          refine Finset.sum_eq_zero fun S _ => ?_
          have : fourierCoeff (fun _ : Fin q → Bool => (0 : ℝ)) S = 0 := by
            simp [fourierCoeff]
          simp [this]
        rw [hzero]; exact hε0.le
    linarith
  have hpt : ∀ u ∈ activeVerts hq g,
      ((incEdges hq g u).length : ℝ) * T_q.expectedSatFraction sem (avgNbr hq g h u) ≤
      ((incEdges hq g u).length : ℝ) * (α + err) +
        (if (nbrNotable u).Nonempty then ((incEdges hq g u).length : ℝ) else 0) := by
    intro u _
    have hd0 : (0 : ℝ) ≤ (incEdges hq g u).length := Nat.cast_nonneg _
    by_cases hne : (nbrNotable u).Nonempty
    · have hle1 := (T_q.expectedSatFraction_mem_Icc sem (abs_avgNbr_le_one hq g hh u)).2
      simp only [hne, ↓reduceIte]; nlinarith
    · simp only [hne, ↓reduceIte, add_zero]
      have hall : ∀ i : Fin q, stableInfluence (1 - ε) i (avgNbr hq g h u) ≤ ε := fun i => by
        by_contra hlt; push Not at hlt
        exact hne ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, hlt⟩⟩
      exact mul_le_mul_of_nonneg_left (hsound _ (abs_avgNbr_le_one hq g hh u) hall) hd0
  have hsum_le := List.sum_le_sum hpt
  have hadd_split : ∀ (l : List ℕ) (a b : ℕ → ℝ),
      (l.map fun u => a u + b u).sum = (l.map a).sum + (l.map b).sum := by
    intro l a b; induction l with | nil => simp | cons _ _ ih => simp [ih]; ring
  rw [hadd_split, List.sum_map_mul_right, hsum_d] at hsum_le
  rw [le_div_iff₀ hDpos] at havg
  linarith

private theorem sum_notable_incEdges_ge {q : ℕ} (hq : 0 < q) {g : Graph (Fin q → Fin q)}
    (hg : IsUniqueGame g) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {h : ℕ × (Fin q → Bool) → ℝ} (hh : ∀ p, |h p| ≤ 1)
    {u : ℕ} (hu : u ∈ activeVerts hq g) {i₀ : Fin q}
    (hi₀ : ε < stableInfluence (1 - ε) i₀ (avgNbr hq g h u)) :
    let notable (v : ℕ) : Finset (Fin q) :=
      Finset.univ.filter fun i => ε / 2 ≤ stableInfluence (1 - ε) i (fun x => h (v, x))
    (ε / 2) * (incEdges hq g u).length ≤
      ((incEdges hq g u).map fun e =>
        if e.constraint i₀ ∈ notable e.dst then (1 : ℝ) else 0).sum := by
  classical
  intro notable
  have hinc_ne := incEdges_ne_nil_of_mem_activeVerts hq hu
  have hdpos : (0 : ℝ) < (incEdges hq g u).length :=
    Nat.cast_pos.2 (List.length_pos_of_ne_nil hinc_ne)
  have hconv : stableInfluence (1 - ε) i₀ (avgNbr hq g h u) ≤
      ((incEdges hq g u).map fun e =>
        stableInfluence (1 - ε) i₀ (fun x => h (e.dst, x ∘ invFn hq e.constraint))).sum /
        (incEdges hq g u).length :=
    stableInfluence_avg_le (sub_nonneg.2 hε1) i₀ hinc_ne
      (fun e x => h (e.dst, x ∘ invFn hq e.constraint))
  have hperm_eq : ∀ e ∈ incEdges hq g u,
      stableInfluence (1 - ε) i₀ (fun x => h (e.dst, x ∘ invFn hq e.constraint)) =
      stableInfluence (1 - ε) (e.constraint i₀) (fun x => h (e.dst, x)) := by
    intro e he
    have hbi := bijective_of_mem_halfEdges hq hg (List.mem_filter.1 he).1
    let π : Equiv.Perm (Fin q) := Equiv.ofBijective e.constraint hbi
    have hsymm : (π.symm : Fin q → Fin q) = invFn hq e.constraint := by
      funext j; apply hbi.1
      change π (π.symm j) = e.constraint (invFn hq e.constraint j)
      rw [Equiv.apply_symm_apply, apply_invFn hq hbi]
    simpa [π, hsymm] using stableInfluence_comp_perm (1 - ε) π (fun x => h (e.dst, x)) i₀
  have hsum_inf : ε * (incEdges hq g u).length ≤
      ((incEdges hq g u).map fun e =>
        stableInfluence (1 - ε) (e.constraint i₀) (fun x => h (e.dst, x))).sum := by
    rw [← List.map_congr_left hperm_eq]
    rw [le_div_iff₀ hdpos] at hconv
    nlinarith
  have hpt : ∀ e ∈ incEdges hq g u,
      stableInfluence (1 - ε) (e.constraint i₀) (fun x => h (e.dst, x)) ≤
      ε / 2 + (if e.constraint i₀ ∈ notable e.dst then (1 : ℝ) else 0) := by
    intro e _
    by_cases hm : e.constraint i₀ ∈ notable e.dst
    · simp only [hm, ↓reduceIte]
      have hle1 := stableInfluence_le_one_of_abs_le_one (sub_nonneg.2 hε1)
        (by linarith) (fun x => hh (e.dst, x)) (e.constraint i₀)
      linarith
    · simp only [hm, ↓reduceIte, add_zero]
      have : ¬ (ε / 2 ≤ stableInfluence (1 - ε) (e.constraint i₀) (fun x => h (e.dst, x))) :=
        fun hge => hm (Finset.mem_filter.2 ⟨Finset.mem_univ _, hge⟩)
      linarith
  have hsum_le := List.sum_le_sum hpt
  have hadd_split : ∀ (l : List (Edge (Fin q → Fin q))) (c : ℝ) (b : Edge (Fin q → Fin q) → ℝ),
      (l.map fun e => c + b e).sum = l.length * c + (l.map b).sum := by
    intro l c b; induction l with | nil => simp | cons _ _ ih => simp [ih]; ring
  rw [hadd_split] at hsum_le
  linarith

private theorem sum_candPairProb_incEdges_ge {q : ℕ} (hq : 0 < q) {g : Graph (Fin q → Fin q)}
    (hg : IsUniqueGame g) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {h : ℕ × (Fin q → Bool) → ℝ} (hh : ∀ p, |h p| ≤ 1)
    {u : ℕ} (hu : u ∈ activeVerts hq g) :
    let notable (v : ℕ) : Finset (Fin q) :=
      Finset.univ.filter fun i => ε / 2 ≤ stableInfluence (1 - ε) i (fun x => h (v, x))
    let nbrNotable (v : ℕ) : Finset (Fin q) :=
      Finset.univ.filter fun i => ε < stableInfluence (1 - ε) i (avgNbr hq g h v)
    let cand (v : ℕ) : Finset (Fin q) := notable v ∪ nbrNotable v
    (if (nbrNotable u).Nonempty then ((incEdges hq g u).length : ℝ) else 0) * (ε ^ 5 / 18) ≤
      ((incEdges hq g u).map (candPairProb cand)).sum := by
  classical
  intro notable nbrNotable cand
  by_cases hne : (nbrNotable u).Nonempty
  · simp only [hne, ↓reduceIte]
    obtain ⟨i₀, hi₀⟩ := hne
    have hmarkov := sum_notable_incEdges_ge hq hg hε0 hε1 hh hu (Finset.mem_filter.1 hi₀).2
    have hi₀_cand : i₀ ∈ cand u := Finset.mem_union_right _ hi₀
    have hcu_ne : (cand u).Nonempty := ⟨i₀, hi₀_cand⟩
    have hprob_pt : ∀ e ∈ incEdges hq g u,
        (if e.constraint i₀ ∈ notable e.dst then (1 : ℝ) else 0) * (ε ^ 4 / 9) ≤
        candPairProb cand e := by
      intro e he
      have hsrc : e.src = u := by simpa using (List.mem_filter.1 he).2
      by_cases hm : e.constraint i₀ ∈ notable e.dst
      · have hv_cand : e.constraint i₀ ∈ cand e.dst := Finset.mem_union_left _ hm
        have hcv_ne : (cand e.dst).Nonempty := ⟨e.constraint i₀, hv_cand⟩
        simp only [hm, ↓reduceIte, one_mul, candPairProb, hsrc, hcu_ne, hcv_ne, and_self]
        have hmem : (i₀, e.constraint i₀) ∈ Finset.univ.filter fun p : Fin q × Fin q =>
            p.1 ∈ cand u ∧ p.2 ∈ cand e.dst ∧ e.constraint p.1 = p.2 :=
          Finset.mem_filter.2 ⟨Finset.mem_univ _, hi₀_cand, hv_cand, rfl⟩
        have h1 : (1 : ℝ) ≤ ((Finset.univ.filter fun p : Fin q × Fin q =>
            p.1 ∈ cand u ∧ p.2 ∈ cand e.dst ∧ e.constraint p.1 = p.2).card : ℝ) := by
          exact_mod_cast Finset.one_le_card.2 ⟨_, hmem⟩
        have hcu_pos : (0 : ℝ) < (cand u).card := Nat.cast_pos.2 hcu_ne.card_pos
        have hcv_pos : (0 : ℝ) < (cand e.dst).card := Nat.cast_pos.2 hcv_ne.card_pos
        have hprod_le : ((cand u).card : ℝ) * (cand e.dst).card ≤ 9 / ε ^ 4 := by
          have hmul := mul_le_mul (card_cand_le hq g hε0 hε1 hh u)
            (card_cand_le hq g hε0 hε1 hh e.dst) (Nat.cast_nonneg _) (by positivity)
          have hsq : (3 / ε ^ 2) * (3 / ε ^ 2) = 9 / ε ^ 4 := by ring
          linarith
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have h9 : ε ^ 4 * ((cand u).card * (cand e.dst).card) ≤ 9 := by
          rwa [le_div_iff₀ (pow_pos hε0 4), mul_comm] at hprod_le
        nlinarith
      · simp only [hm, ↓reduceIte, zero_mul, candPairProb]
        split_ifs <;> positivity
    calc
      ((incEdges hq g u).length : ℝ) * (ε ^ 5 / 18)
        = ((ε / 2) * (incEdges hq g u).length) * (ε ^ 4 / 9) := by ring
      _ ≤ (((incEdges hq g u).map fun e =>
            if e.constraint i₀ ∈ notable e.dst then (1 : ℝ) else 0).sum) * (ε ^ 4 / 9) :=
          mul_le_mul_of_nonneg_right hmarkov (by positivity)
      _ = ((incEdges hq g u).map fun e =>
            (if e.constraint i₀ ∈ notable e.dst then (1 : ℝ) else 0) * (ε ^ 4 / 9)).sum := by
          rw [List.sum_map_mul_right]
      _ ≤ _ := List.sum_le_sum hprob_pt
  · simp only [hne, ↓reduceIte, zero_mul]
    exact List.sum_nonneg fun x hx => by
      rcases List.mem_map.1 hx with ⟨e, _, rfl⟩
      simp only [candPairProb]; split_ifs <;> positivity

private theorem expect_edge_sat_eq_pairProb {q : ℕ} (verts : Finset ℕ)
    (choice : ℕ → Finset (Fin q)) (hchoice_ne : ∀ v, (choice v).Nonempty)
    {u v : verts} (huv : u ≠ v) (π : Fin q → Fin q) :
    let Ω := ∀ w : verts, choice w.val
    (∑ ω : Ω, if π (ω u).val = (ω v).val then (1 : ℝ) else 0) / (Fintype.card Ω : ℝ) =
      ((Finset.univ.filter fun p : Fin q × Fin q =>
        p.1 ∈ choice u.val ∧ p.2 ∈ choice v.val ∧ π p.1 = p.2).card : ℝ) /
        ((choice u.val).card * (choice v.val).card) := by
  classical
  intro Ω
  let Rest := ∀ w : {w : verts // w ≠ u ∧ w ≠ v}, choice w.val.val
  let e : Ω ≃ (choice u.val × choice v.val) × Rest :=
    { toFun := fun ω => ((ω u, ω v), fun w => ω w.val)
      invFun := fun p w =>
        if hwu : w = u then hwu ▸ p.1.1
        else if hwv : w = v then hwv ▸ p.1.2
        else p.2 ⟨w, hwu, hwv⟩
      left_inv := fun ω => by
        funext w
        by_cases hwu : w = u
        · subst hwu; simp
        · by_cases hwv : w = v
          · subst hwv; simp [hwu]
          · simp [hwu, hwv]
      right_inv := fun ⟨⟨a, b⟩, r⟩ => by
        refine Prod.ext (Prod.ext ?_ ?_) ?_
        · simp
        · simp [huv.symm]
        · funext ⟨w, hwu, hwv⟩; simp [hwu, hwv] }
  have hcard : Fintype.card Ω =
      (choice u.val).card * (choice v.val).card * Fintype.card Rest := by
    rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_prod,
      Fintype.card_coe, Fintype.card_coe]
  have : Nonempty Rest :=
    ⟨fun w => ⟨(hchoice_ne w.val.val).choose, (hchoice_ne w.val.val).choose_spec⟩⟩
  have hrest_pos : (0 : ℝ) < Fintype.card Rest := Nat.cast_pos.2 Fintype.card_pos
  have hsum : (∑ ω : Ω, if π (ω u).val = (ω v).val then (1 : ℝ) else 0) =
      ((Finset.univ.filter fun p : choice u.val × choice v.val => π p.1.val = p.2.val).card : ℝ) *
        Fintype.card Rest := by
    rw [Fintype.sum_equiv e (fun ω => if π (ω u).val = (ω v).val then (1 : ℝ) else 0)
        (fun p => if π p.1.1.val = p.1.2.val then (1 : ℝ) else 0) (fun _ => rfl),
      Fintype.sum_prod_type]
    have hinner : ∀ x : choice u.val × choice v.val,
        (∑ _r : Rest, if π x.1.val = x.2.val then (1 : ℝ) else 0) =
        (if π x.1.val = x.2.val then (1 : ℝ) else 0) * Fintype.card Rest := fun x => by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
    simp_rw [hinner, ← Finset.sum_mul, Finset.sum_boole]
  have hfilter_eq : (Finset.univ.filter fun p : choice u.val × choice v.val =>
        π p.1.val = p.2.val).card =
      (Finset.univ.filter fun p : Fin q × Fin q =>
        p.1 ∈ choice u.val ∧ p.2 ∈ choice v.val ∧ π p.1 = p.2).card := by
    refine Finset.card_bij (fun p _ => (p.1.val, p.2.val)) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact ⟨p.1.property, p.2.property, hp⟩
    · intro p₁ _ p₂ _ h
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)
    · intro ⟨a, b⟩ hab
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hab
      exact ⟨(⟨a, hab.1⟩, ⟨b, hab.2.1⟩), by simp [hab.2.2], rfl⟩
  rw [hsum, hfilter_eq, hcard, Nat.cast_mul, Nat.cast_mul]
  field_simp [hrest_pos.ne']

/-- **Exercise 7.30(c)–(g) (randomized labeling extraction):** on a loopless Unique Game `g`, if
the degree-weighted average of `T_q.expectedSatFraction sem (avgNbr hq g h u)` is at least
`α + err + γ`, and `T_q` has soundness `≤ α + err` on functions with all `(1 - ε)`-stable
influences `≤ ε`, then `g` has value at least `γ * ε ^ 5 / 18`. -/
theorem le_one_sub_unsatVal_of_degAvg_ge {Rel : Type*} (sem : Rel → List Bool → Bool) {q : ℕ}
    (T_q : CSP Rel (Fin q → Bool)) (hq : 0 < q) {g : Graph (Fin q → Fin q)}
    (hg : IsUniqueGame g) (hloopless : ∀ e ∈ g.edges, e.src ≠ e.dst) (hem : g.edges ≠ [])
    {α err ε γ : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hsound : ∀ f : (Fin q → Bool) → ℝ, (∀ x, |f x| ≤ 1) →
      (∀ i, stableInfluence (1 - ε) i f ≤ ε) → T_q.expectedSatFraction sem f ≤ α + err)
    {h : ℕ × (Fin q → Bool) → ℝ} (hh : ∀ p, |h p| ≤ 1)
    (havg : α + err + γ ≤
      ((activeVerts hq g).map fun u =>
        ((incEdges hq g u).length : ℝ) * T_q.expectedSatFraction sem (avgNbr hq g h u)).sum /
        (2 * g.edges.length : ℝ)) :
    γ * ε ^ 5 / 18 ≤ 1 - (g.toGraph permutationEval).unsatVal := by
  classical
  let notable (u : ℕ) : Finset (Fin q) :=
    Finset.univ.filter fun i => ε / 2 ≤ stableInfluence (1 - ε) i (fun x => h (u, x))
  let nbrNotable (u : ℕ) : Finset (Fin q) :=
    Finset.univ.filter fun i => ε < stableInfluence (1 - ε) i (avgNbr hq g h u)
  let cand (u : ℕ) : Finset (Fin q) := notable u ∪ nbrNotable u
  let verts : Finset ℕ := (activeVerts hq g).toFinset
  let choice (u : ℕ) : Finset (Fin q) := if (cand u).Nonempty then cand u else {⟨0, hq⟩}
  have hchoice_ne : ∀ u, (choice u).Nonempty := fun u => by
    by_cases hc : (cand u).Nonempty <;> simp [choice, hc]
  let Ω := ∀ u : verts, choice u.val
  have : Nonempty Ω := ⟨fun u => ⟨(hchoice_ne u.val).choose, (hchoice_ne u.val).choose_spec⟩⟩
  let toLabel (ω : Ω) (u : ℕ) : Fin q := if hu : u ∈ verts then (ω ⟨u, hu⟩).val else ⟨0, hq⟩
  have hhalf_ge : γ * (2 * g.edges.length : ℝ) * (ε ^ 5 / 18) ≤
      ((halfEdges hq g).map (candPairProb cand)).sum := by
    have hdeg := degAvg_nbrNotable_ge sem T_q hq hem hε0 hsound hh havg
    have hsum := List.sum_le_sum fun u hu => sum_candPairProb_incEdges_ge hq hg hε0 hε1 hh hu
    rw [List.sum_map_mul_right, sum_activeVerts_incEdges] at hsum
    exact (mul_le_mul_of_nonneg_right hdeg (by positivity)).trans hsum
  have hexp_half : ∀ e ∈ halfEdges hq g,
      candPairProb cand e ≤
        (∑ ω : Ω, if e.constraint (toLabel ω e.src) = toLabel ω e.dst then (1 : ℝ) else 0) /
          (Fintype.card Ω : ℝ) := by
    intro e he
    have hu_mem : e.src ∈ verts :=
      List.mem_toFinset.2 (List.mem_dedup.2 (List.mem_map.2 ⟨e, he, rfl⟩))
    have hv_mem : e.dst ∈ verts := List.mem_toFinset.2 (dst_mem_activeVerts_of_mem_halfEdges hq he)
    have huv : (⟨e.src, hu_mem⟩ : verts) ≠ ⟨e.dst, hv_mem⟩ :=
      fun heq => src_ne_dst_of_mem_halfEdges hq hloopless he (congrArg Subtype.val heq)
    by_cases hboth : (cand e.src).Nonempty ∧ (cand e.dst).Nonempty
    · have heq := expect_edge_sat_eq_pairProb verts choice hchoice_ne huv e.constraint
      simp only [candPairProb, hboth, toLabel, hu_mem, hv_mem, ↓reduceDIte]
      simp only [choice, hboth.1, hboth.2, ↓reduceIte] at heq
      exact le_of_eq heq.symm
    · simp only [candPairProb, hboth, ↓reduceIte]; positivity
  have hsum_exp : γ * (2 * g.edges.length : ℝ) * (ε ^ 5 / 18) ≤
      (∑ ω : Ω, ((halfEdges hq g).countP
        (fun e => decide (e.constraint (toLabel ω e.src) = toLabel ω e.dst)) : ℝ)) /
        (Fintype.card Ω : ℝ) := by
    refine hhalf_ge.trans ((List.sum_le_sum hexp_half).trans ?_)
    have hswap : ∀ l : List (Edge (Fin q → Fin q)),
        (l.map fun e => (∑ ω : Ω,
          if e.constraint (toLabel ω e.src) = toLabel ω e.dst then (1 : ℝ) else 0) /
          (Fintype.card Ω : ℝ)).sum =
        (∑ ω : Ω, (l.countP fun e =>
          decide (e.constraint (toLabel ω e.src) = toLabel ω e.dst) : ℝ)) /
          (Fintype.card Ω : ℝ) := by
      intro l
      induction l with
      | nil => simp
      | cons e es ih =>
        simp only [List.map_cons, List.sum_cons, ih, ← add_div, ← Finset.sum_add_distrib,
          List.countP_cons]
        congr 1; refine Finset.sum_congr rfl fun ω _ => ?_
        by_cases h : e.constraint (toLabel ω e.src) = toLabel ω e.dst <;> simp [h, add_comm]
    rw [hswap]
  have hΩpos : (0 : ℝ) < Fintype.card Ω := Nat.cast_pos.2 Fintype.card_pos
  rw [le_div_iff₀ hΩpos] at hsum_exp
  have hex : ∃ ω : Ω, γ * (2 * g.edges.length : ℝ) * (ε ^ 5 / 18) ≤
      ((halfEdges hq g).countP
        (fun e => decide (e.constraint (toLabel ω e.src) = toLabel ω e.dst)) : ℝ) := by
    by_contra hlt; push Not at hlt
    have hsum_lt : (∑ ω : Ω, ((halfEdges hq g).countP
        (fun e => decide (e.constraint (toLabel ω e.src) = toLabel ω e.dst)) : ℝ)) <
        ∑ _ω : Ω, γ * (2 * g.edges.length : ℝ) * (ε ^ 5 / 18) :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun ω _ => hlt ω
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum_lt
    linarith
  obtain ⟨ω₀, hω₀⟩ := hex
  rw [countP_halfEdges_sat_eq hq hg (toLabel ω₀)] at hω₀
  have hDpos : (0 : ℝ) < 2 * g.edges.length := by have := List.length_pos_of_ne_nil hem; positivity
  have huf : γ * ε ^ 5 / 18 ≤ 1 - (g.toGraph permutationEval).unsatFrac (toLabel ω₀) := by nlinarith
  have hmin : (g.toGraph permutationEval).unsatVal ≤
      (g.toGraph permutationEval).unsatFrac (toLabel ω₀) :=
    ConstraintGraph.unsatVal_le _ (toLabel ω₀)
  linarith

/-- **Soundness of `ugReduce` (O'Donnell Exercise 7.30 + Exercise 7.31):** on a loopless Unique
Game `g` with `g.edges ≠ []`, if `(ugReduce T_q r K M hq g).optVal sem` exceeds
`α + err + γ + 1 / K + r ^ 2 / M`, then `g` has value at least `γ * ε ^ 5 / 18`. -/
theorem le_one_sub_unsatVal_of_le_optVal_ugReduce {Rel : Type*} (sem : Rel → List Bool → Bool)
    {q : ℕ} (T_q : CSP Rel (Fin q → Bool)) {r K M : ℕ} (hK : 0 < K) (hM : 0 < M) (hrM : r ≤ M)
    (hr : ∀ c ∈ T_q, c.scope.length ≤ r) (hq : 0 < q) (hT : T_q ≠ [])
    {g : Graph (Fin q → Fin q)} (hg : IsUniqueGame g)
    (hloopless : ∀ e ∈ g.edges, e.src ≠ e.dst) (hem : g.edges ≠ [])
    {α err ε γ : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hsound : ∀ f : (Fin q → Bool) → ℝ, (∀ x, |f x| ≤ 1) →
      (∀ i, stableInfluence (1 - ε) i f ≤ ε) → T_q.expectedSatFraction sem f ≤ α + err)
    (hopt : α + err + γ + 1 / (K : ℝ) + (r : ℝ) ^ 2 / M ≤
      (ugReduce T_q r K M hq g).optVal sem) :
    γ * ε ^ 5 / 18 ≤ 1 - (g.toGraph permutationEval).unsatVal := by
  rw [ugReduce, optVal_relabel_of_injective sem (varCode_injective q M)] at hopt
  have hdedup := (abs_sub_le_iff.1 (abs_optVal_dedupScopes_cloneCSP_sub_le sem hM hrM
    (ugReduceRaw T_q r K hq g))).1
  have hclone_ge : α + err + γ + 1 / (K : ℝ) ≤
      (cloneCSP r M (ugReduceRaw T_q r K hq g)).optVal sem := by linarith
  obtain ⟨σ, hσ⟩ := (cloneCSP r M (ugReduceRaw T_q r K hq g)).exists_satFraction_eq_optVal sem
  rw [← hσ, satFraction_cloneCSP_eq_expectedSatFraction sem hM
    (fun _ hc => scope_length_le_ugReduceRaw hq g hc) σ] at hclone_ge
  have havg_le := expectedSatFraction_ugReduceRaw_le_degAvg sem T_q hK hr hq hem hT
    (abs_cloneAvgSign_le_one M σ)
  exact le_one_sub_unsatVal_of_degAvg_ge sem T_q hq hg hloopless hem hε0 hε1 hsound
    (abs_cloneAvgSign_le_one M σ) (by linarith)

end Cslib.Complexity.UniqueGames
