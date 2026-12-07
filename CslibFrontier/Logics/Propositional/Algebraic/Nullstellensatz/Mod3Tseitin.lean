/-
Copyright (c) 2026 Swarat Chaudhuri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Swarat Chaudhuri
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.Multigraph
public import CslibFrontier.Logics.Propositional.Algebraic.CNF.Boolean
public import CslibFrontier.Logics.Propositional.CNF.Parity
public import Mathlib.Data.ZMod.Defs
import CslibFrontier.Foundations.Combinatorics.Expander.MultigraphExistence
import CslibFrontier.Foundations.Combinatorics.Multigraph.CutSpace
import CslibFrontier.Foundations.Data.MvPolynomial.Degrees
import CslibFrontier.Logics.Propositional.Algebraic.CNF.ModQIncidence
import CslibFrontier.Logics.Propositional.Algebraic.CNF.Parity
import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.Tseitin
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.Support
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Polynomial.Basic

/-!
# `Mod₃`-Tseitin formulas and all-field hard constant-width CNFs for Nullstellensatz

For any finite multigraph `ends : E → Sym2 V` and vertex charge `χ : V → ZMod 3`, the 2-bit
**`Mod₃`-Tseitin formula** (`Cslib.Logic.PL.CNF.mod3TseitinFormula`) introduces two Boolean
variables `(e, 0), (e, 1)` per edge encoding `0 ↦ (0, 0)`, `1 ↦ (1, 0)`, `2 ↦ (0, 1)`, excludes
`(1, 1)` via 2-clauses, and at each vertex `v` excludes every assignment to the non-loop incident
edges whose oriented `ZMod 3` sum differs from `χ v`.

Over any field `K` with `(3 : K) ≠ 0` (in particular fixed `𝔽₂ = ZMod 2`), embedding `K` into a
field `L` with a root `ω` of `X² + X + 1 = 0` and mapping `MvPolynomial (E × Fin 2) L` into the
group algebra `AddMonoidAlgebra L (E → ZMod 3)` (`z_e³ = 1`) proves the exact-cut Nullstellensatz
degree lower bound `Multigraph.minBalancedCut ends ≤ d`
(`Cslib.Logic.PL.Tseitin.minBalancedCut_le_of_mod3Tseitin_ns_refutableInDegree`).

Combining `CNF.tseitinFormula` (`char K ≠ 2`) and `CNF.mod3TseitinFormula` (`char K ≠ 3`) on the
same `120`-regular expander from `Cslib.Multigraph.exists_expander` via a single selector bit yields
a **field-independent linear-size constant-width CNF family** (width `≤ 241`, pairwise distinct
variables per clause) whose Nullstellensatz refutation degree is `Ω(m)` simultaneously over
**every** field `K : Type u` (`Cslib.Logic.PL.CNF.exists_forall_univ_ns_refutableInDegree_le`).

## Main definitions

* `Cslib.Logic.PL.CNF.mod3TseitinFormula`: 2-bit `Mod₃`-Tseitin CNF on a finite multigraph.

## Main results

* `Cslib.Logic.PL.CNF.not_satisfiable_mod3TseitinFormula`: unsatisfiability when `∑ v, χ v ≠ 0`.
* `Cslib.Logic.PL.CNF.length_le_of_mem_mod3TseitinFormula`,
  `Cslib.Logic.PL.CNF.nodup_vars_of_mem_mod3TseitinFormula`,
  `Cslib.Logic.PL.CNF.length_mod3TseitinFormula_le`: width, variable-`Nodup`, and clause-count
  bounds.
* `Cslib.Logic.PL.Tseitin.minBalancedCut_le_of_mod3Tseitin_ns_refutableInDegree`: over every field
  `K` with `(3 : K) ≠ 0` (including `ZMod 2`), on a connected multigraph with `|V| ≥ 2`, every
  Nullstellensatz refutation of `mod3TseitinFormula ends χ` with Boolean axioms has degree at least
  `Multigraph.minBalancedCut ends`.
* `Cslib.Logic.PL.CNF.exists_forall_univ_ns_refutableInDegree_le`: for every `n ≥ 2`, an
  unsatisfiable CNF `φ : CNF (Fin m)` (`n ≤ m ≤ 360 * n + 1`) with `O(m)` clauses of width at most
  `241` and pairwise distinct variables per clause requiring Nullstellensatz degree `Ω(m)`
  simultaneously over every field `K : Type u`.

## References

* [S. Buss, D. Grigoriev, R. Impagliazzo, T. Pitassi, *Linear gaps between degrees for the
  polynomial calculus modulo distinct primes*][BussGrigorievImpagliazzoPitassi2001]
* [D. Grigoriev, *Tseitin's tautologies and lower bounds for Nullstellensatz
  proofs*][Grigoriev1998]
-/

public section

namespace Cslib.Logic.PL

open Finset MvPolynomial Cslib.BitString Cslib.Logic.PL.Algebraic
open scoped Polynomial

/-! ### 1. Multigraph orientation and 2-bit `Mod₃`-Tseitin CNF -/

section Orientation

variable {V E : Type*}

private noncomputable def coboundary [Fintype V] [DecidableEq V] (ends : E → Sym2 V)
    (u : V → ZMod 3) (e : E) : ZMod 3 :=
  ∑ v : V, modQIncSign 3 ends v e * u v

private theorem coboundary_apply [Fintype V] [DecidableEq V] (ends : E → Sym2 V)
    (u : V → ZMod 3) (e : E) :
    coboundary ends u e =
      if (ends e).IsDiag then 0
      else u (modQEndpointPair ends e).1 - u (modQEndpointPair ends e).2 :=
  sum_modQIncSign_mul 3 ends u e

private theorem coboundary_zero [Fintype V] [DecidableEq V] (ends : E → Sym2 V) :
    coboundary ends 0 = 0 := by
  funext e
  simp only [coboundary, Pi.zero_apply, mul_zero, sum_const_zero]

private theorem coboundary_add [Fintype V] [DecidableEq V] (ends : E → Sym2 V)
    (u₁ u₂ : V → ZMod 3) :
    coboundary ends (u₁ + u₂) = coboundary ends u₁ + coboundary ends u₂ := by
  funext e
  simp only [coboundary, Pi.add_apply, mul_add, sum_add_distrib]

private theorem coboundary_single [Fintype V] [DecidableEq V] (ends : E → Sym2 V)
    (v : V) (c : ZMod 3) :
    coboundary ends (Pi.single v c) = fun e => modQIncSign 3 ends v e * c := by
  funext e
  unfold coboundary
  rw [sum_eq_single v]
  · simp only [Pi.single_eq_same]
  · intro w _ hne
    rw [Pi.single_eq_of_ne hne, mul_zero]
  · intro hv
    exact absurd (mem_univ v) hv

private theorem edgeCut_supp_subset_supp_coboundary [Fintype V] [DecidableEq V] [Fintype E]
    (ends : E → Sym2 V) (u : V → ZMod 3) :
    Multigraph.edgeCut ends (univ.filter fun v => u v ≠ 0) ⊆
      univ.filter fun e => coboundary ends u e ≠ 0 := by
  intro e he
  rw [mem_filter]
  refine ⟨mem_univ e, ?_⟩
  have hs := modQEndpointPair_spec ends e
  rw [Multigraph.mem_edgeCut_of_ends_eq hs] at he
  simp only [mem_filter, mem_univ, true_and, not_not] at he
  have hne_val : u (modQEndpointPair ends e).1 ≠ u (modQEndpointPair ends e).2 := by
    intro heq
    by_cases h1 : u (modQEndpointPair ends e).1 = 0
    · exact (he.2 (heq ▸ h1)) h1
    · exact h1 (heq ▸ he.1 h1)
  have hnd : ¬(ends e).IsDiag := by
    rw [hs, Sym2.mk_isDiag_iff]
    intro h
    exact hne_val (congrArg u h)
  rw [coboundary_apply]
  by_cases hd : (ends e).IsDiag
  · exact absurd hd hnd
  · simp only [hd, ↓reduceIte]
    exact sub_ne_zero.2 hne_val

private theorem eq_of_coboundary_eq_of_small [Fintype V] [DecidableEq V] [Finite E]
    {ends : E → Sym2 V} (hG : (Multigraph.toSimpleGraph ends).Connected)
    {u₁ u₂ : V → ZMod 3} (hcob : coboundary ends u₁ = coboundary ends u₂)
    (h₁ : 3 * #(univ.filter fun v => u₁ v ≠ 0) < Fintype.card V)
    (h₂ : 3 * #(univ.filter fun v => u₂ v ≠ 0) < Fintype.card V) : u₁ = u₂ := by
  let _ := Fintype.ofFinite E
  let w : V → ZMod 3 := u₁ - u₂
  have hcw : ∀ e, coboundary ends w e = 0 := fun e => by
    have hce := congrFun hcob e
    rw [coboundary_apply, coboundary_apply] at hce
    rw [coboundary_apply]
    by_cases hd : (ends e).IsDiag
    · simp only [hd, ↓reduceIte]
    · simp only [hd, ↓reduceIte] at hce ⊢
      simp only [w, Pi.sub_apply]
      grind
  have hconst : ∀ c : ZMod 3, (univ.filter fun v => w v = c) = ∅ ∨
      (univ.filter fun v => w v = c) = univ :=
    fun c => Multigraph.eq_empty_or_eq_univ_of_edgeCut_eq_empty hG <| by
      classical
      ext e
      simp only [notMem_empty, iff_false]
      intro he
      have hs := modQEndpointPair_spec ends e
      rw [Multigraph.mem_edgeCut_of_ends_eq hs] at he
      simp only [mem_filter, mem_univ, true_and] at he
      have hne_w : w (modQEndpointPair ends e).1 ≠ w (modQEndpointPair ends e).2 := by
        intro heq
        by_cases h1 : w (modQEndpointPair ends e).1 = c
        · exact he.1 h1 (heq ▸ h1)
        · exact h1 (he.2 (heq ▸ h1))
      have hnd : ¬(ends e).IsDiag := by
        rw [hs, Sym2.mk_isDiag_iff]
        intro h
        exact hne_w (congrArg w h)
      have h0 := hcw e
      rw [coboundary_apply] at h0
      simp only [hnd, ↓reduceIte] at h0
      exact hne_w (sub_eq_zero.1 h0)
  have hcard : #((univ.filter fun v => u₁ v ≠ 0) ∪ (univ.filter fun v => u₂ v ≠ 0)) <
      Fintype.card V := by
    have := card_union_le (univ.filter fun v => u₁ v ≠ 0) (univ.filter fun v => u₂ v ≠ 0)
    omega
  have hex : ∃ v₀ : V,
      v₀ ∉ ((univ.filter fun v => u₁ v ≠ 0) ∪ (univ.filter fun v => u₂ v ≠ 0)) := by
    by_contra hall
    have hall' : ∀ v : V,
        v ∈ ((univ.filter fun v => u₁ v ≠ 0) ∪ (univ.filter fun v => u₂ v ≠ 0)) := fun v =>
      Classical.byContradiction fun hv => hall ⟨v, hv⟩
    have huniv : (univ.filter fun v => u₁ v ≠ 0) ∪ (univ.filter fun v => u₂ v ≠ 0) = univ :=
      eq_univ_of_forall hall'
    rw [huniv, card_univ] at hcard
    exact lt_irrefl _ hcard
  obtain ⟨v₀, hv₀⟩ := hex
  simp only [mem_union, mem_filter, mem_univ, true_and, not_or, not_not] at hv₀
  have hw0 : w v₀ = 0 := by simp [w, hv₀.1, hv₀.2]
  have hmem0 : v₀ ∈ (univ.filter fun v => w v = 0) := by simp [hw0]
  rcases hconst 0 with hemp | huniv
  · exact absurd (hemp ▸ hmem0) (notMem_empty v₀)
  · funext v
    have hv : v ∈ (univ.filter fun v => w v = 0) := by
      rw [huniv]
      exact mem_univ v
    simp only [mem_filter, mem_univ, true_and, w, Pi.sub_apply, sub_eq_zero] at hv
    exact hv

end Orientation

section Mod3Encoding

private def mod3Bit0 (t : ZMod 3) : Bool := decide (t = 1)
private def mod3Bit1 (t : ZMod 3) : Bool := decide (t = 2)
private def decodeMod3 (b0 b1 : Bool) : ZMod 3 :=
  if b0 then 1 else if b1 then 2 else 0

private theorem mod3Bits_decode {b0 b1 : Bool} (h : ¬(b0 = true ∧ b1 = true)) :
    mod3Bit0 (decodeMod3 b0 b1) = b0 ∧ mod3Bit1 (decodeMod3 b0 b1) = b1 := by
  cases b0 <;> cases b1
  · decide
  · decide
  · decide
  · exact absurd ⟨rfl, rfl⟩ h

private theorem not_both_mod3Bits (t : ZMod 3) : ¬(mod3Bit0 t = true ∧ mod3Bit1 t = true) := by
  fin_cases t <;> decide

private def mod3Assign {E : Type*} (b : E → ZMod 3) (p : E × Fin 2) : Bool :=
  if p.2 = 0 then mod3Bit0 (b p.1) else mod3Bit1 (b p.1)

private noncomputable def edgeExclClause {E : Type*} [DecidableEq E] (e : E) : Clause (E × Fin 2) :=
  Clause.exclude ({(e, 0), (e, 1)} : Finset (E × Fin 2)) (fun _ => true)

private noncomputable def vertexMod3Clauses {V E : Type*} [DecidableEq V] [Fintype E]
    [DecidableEq E] (ends : E → Sym2 V) (v : V) (c : ZMod 3) : CNF (E × Fin 2) :=
  let inc := Multigraph.incidence ends v
  let bad : Finset (inc → ZMod 3) :=
    univ.filter fun b => ∑ e : inc, modQIncSign 3 ends v e.val * b e ≠ c
  bad.toList.map fun b =>
    Clause.exclude (inc ×ˢ (univ : Finset (Fin 2)))
      (mod3Assign fun e => if h : e ∈ inc then b ⟨e, h⟩ else 0)

/-- The **2-bit `Mod₃`-Tseitin CNF** of a finite multigraph `ends : E → Sym2 V` with vertex
charges `χ : V → ZMod 3`: two Boolean variables `(e, 0), (e, 1)` per edge with exclusivity
2-clauses forbidding `(1, 1)`, and at each vertex `v` an exclusion clause for every `ZMod 3`
assignment to `Multigraph.incidence ends v` whose oriented sum differs from `χ v`. -/
noncomputable def CNF.mod3TseitinFormula {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] (ends : E → Sym2 V) (χ : V → ZMod 3) : CNF (E × Fin 2) :=
  ((univ : Finset E).toList.map edgeExclClause) ++
    ((univ : Finset V).toList.flatMap fun v => vertexMod3Clauses ends v (χ v))

private theorem nodup_vars_exclude {ι : Type*} (B : Finset ι) (y : ι → Bool) :
    ((Clause.exclude B y).map Prod.fst).Nodup := by
  rw [Clause.exclude, List.map_map]
  have h : (Prod.fst ∘ fun i : ι => (i, !y i)) = id := rfl
  rw [h, List.map_id]
  exact B.nodup_toList

/-- Every clause of `CNF.mod3TseitinFormula ends χ` has pairwise distinct variables. -/
theorem CNF.nodup_vars_of_mem_mod3TseitinFormula {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] {ends : E → Sym2 V} {χ : V → ZMod 3}
    {cl : Clause (E × Fin 2)} (hcl : cl ∈ CNF.mod3TseitinFormula ends χ) :
    (cl.map Prod.fst).Nodup := by
  rw [CNF.mod3TseitinFormula, List.mem_append] at hcl
  rcases hcl with he | hv
  · obtain ⟨e, -, rfl⟩ := List.mem_map.1 he
    exact nodup_vars_exclude _ _
  · obtain ⟨v, -, hclv⟩ := List.mem_flatMap.1 hv
    obtain ⟨b, -, rfl⟩ := List.mem_map.1 hclv
    exact nodup_vars_exclude _ _

/-- If every vertex has at most `k` non-loop incident edges (`k ≥ 1`), every clause of
`CNF.mod3TseitinFormula ends χ` has length at most `2 * k`. -/
theorem CNF.length_le_of_mem_mod3TseitinFormula {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] {ends : E → Sym2 V} {χ : V → ZMod 3} {k : ℕ}
    (hk1 : 1 ≤ k) (hk : ∀ v, #(Multigraph.incidence ends v) ≤ k)
    {cl : Clause (E × Fin 2)} (hcl : cl ∈ CNF.mod3TseitinFormula ends χ) :
    cl.length ≤ 2 * k := by
  rw [CNF.mod3TseitinFormula, List.mem_append] at hcl
  rcases hcl with he | hv
  · obtain ⟨e, -, rfl⟩ := List.mem_map.1 he
    rw [edgeExclClause, Clause.length_exclude]
    have hne : ((e, 0) : E × Fin 2) ≠ (e, 1) := fun h => by
      have hv : (0 : Fin 2) = 1 := congrArg Prod.snd h
      exact absurd hv (by decide)
    rw [card_pair hne]
    omega
  · obtain ⟨v, -, hclv⟩ := List.mem_flatMap.1 hv
    obtain ⟨b, -, rfl⟩ := List.mem_map.1 hclv
    rw [Clause.length_exclude, card_product, card_univ, Fintype.card_fin]
    have := hk v
    omega

/-- Clause-count bound for `CNF.mod3TseitinFormula ends χ`. -/
theorem CNF.length_mod3TseitinFormula_le {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] {ends : E → Sym2 V} {χ : V → ZMod 3} {k : ℕ}
    (hk : ∀ v, #(Multigraph.incidence ends v) ≤ k) :
    (CNF.mod3TseitinFormula ends χ).length ≤ Fintype.card E + Fintype.card V * 3 ^ k := by
  rw [CNF.mod3TseitinFormula, List.length_append, List.length_map, length_toList, card_univ]
  refine Nat.add_le_add_left ?_ _
  rw [List.length_flatMap, ← card_univ, ← length_toList,
    ← List.length_map (f := fun v => (vertexMod3Clauses ends v (χ v)).length), ← smul_eq_mul]
  refine List.sum_le_length_nsmul _ _ fun m hm => ?_
  obtain ⟨v, -, rfl⟩ := List.mem_map.1 hm
  rw [vertexMod3Clauses, List.length_map, length_toList]
  calc
    #(univ.filter fun b : Multigraph.incidence ends v → ZMod 3 =>
        ∑ e : Multigraph.incidence ends v, modQIncSign 3 ends v e.val * b e ≠ χ v)
        ≤ Fintype.card (Multigraph.incidence ends v → ZMod 3) := card_le_univ _
    _ = 3 ^ #(Multigraph.incidence ends v) := by
          rw [Fintype.card_fun, ZMod.card, Fintype.card_coe]
    _ ≤ 3 ^ k := Nat.pow_le_pow_right (by omega) (hk v)

/-- **`Mod₃`-Tseitin formulas with nonzero total charge are unsatisfiable.** -/
theorem CNF.not_satisfiable_mod3TseitinFormula {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] {ends : E → Sym2 V} {χ : V → ZMod 3}
    (hχ : ∑ v : V, χ v ≠ 0) : ¬ (CNF.mod3TseitinFormula ends χ).Satisfiable := by
  rintro ⟨σ, hσ⟩
  rw [CNF.eval_eq_true_iff] at hσ
  have hexcl : ∀ e : E, ¬(σ (e, 0) = true ∧ σ (e, 1) = true) := fun e => by
    have hmem : edgeExclClause e ∈ CNF.mod3TseitinFormula ends χ := by
      rw [CNF.mod3TseitinFormula, List.mem_append]
      exact Or.inl (List.mem_map.2 ⟨e, mem_toList.2 (mem_univ e), rfl⟩)
    have hev := (Clause.eval_exclude_eq_true_iff _ _ σ).1 (hσ _ hmem)
    rintro ⟨h0, h1⟩
    obtain ⟨p, hp, hne⟩ := hev
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact hne h0
    · exact hne h1
  let val : E → ZMod 3 := fun e => decodeMod3 (σ (e, 0)) (σ (e, 1))
  have hbits : ∀ e : E, mod3Bit0 (val e) = σ (e, 0) ∧ mod3Bit1 (val e) = σ (e, 1) :=
    fun e => mod3Bits_decode (hexcl e)
  have hv_eq : ∀ v : V,
      ∑ e ∈ Multigraph.incidence ends v, modQIncSign 3 ends v e * val e = χ v := by
    intro v
    by_contra hne
    let b : Multigraph.incidence ends v → ZMod 3 := fun e => val e.val
    have hsum_ne : ∑ e : Multigraph.incidence ends v, modQIncSign 3 ends v e.val * b e ≠ χ v := by
      rwa [Finset.sum_coe_sort (Multigraph.incidence ends v)
        (fun e => modQIncSign 3 ends v e * val e)]
    have hmem : Clause.exclude (Multigraph.incidence ends v ×ˢ (univ : Finset (Fin 2)))
        (mod3Assign fun e => if h : e ∈ Multigraph.incidence ends v then b ⟨e, h⟩ else 0) ∈
        CNF.mod3TseitinFormula ends χ := by
      rw [CNF.mod3TseitinFormula, List.mem_append]
      refine Or.inr (List.mem_flatMap.2 ⟨v, mem_toList.2 (mem_univ v), ?_⟩)
      exact List.mem_map.2 ⟨b, mem_toList.2 (mem_filter.2 ⟨mem_univ b, hsum_ne⟩), rfl⟩
    obtain ⟨⟨e, j⟩, hp, hneq⟩ := (Clause.eval_exclude_eq_true_iff _ _ σ).1 (hσ _ hmem)
    rw [mem_product] at hp
    have he : e ∈ Multigraph.incidence ends v := hp.1
    fin_cases j
    · change σ (e, 0) ≠ mod3Bit0 (if h : e ∈ Multigraph.incidence ends v then b ⟨e, h⟩ else 0)
        at hneq
      simp only [he, ↓reduceDIte, b, (hbits e).1] at hneq
      exact hneq rfl
    · change σ (e, 1) ≠ mod3Bit1 (if h : e ∈ Multigraph.incidence ends v then b ⟨e, h⟩ else 0)
        at hneq
      simp only [he, ↓reduceDIte, b, (hbits e).2] at hneq
      exact hneq rfl
  have hsum : ∑ v : V, χ v = 0 := by
    calc
      ∑ v : V, χ v = ∑ v : V, ∑ e ∈ Multigraph.incidence ends v, modQIncSign 3 ends v e * val e :=
        sum_congr rfl fun v _ => (hv_eq v).symm
      _ = ∑ v : V, ∑ e : E, modQIncSign 3 ends v e * val e := by
            refine sum_congr rfl fun v _ => sum_subset (subset_univ _) fun e _ he => ?_
            have hz : modQIncSign 3 ends v e = 0 :=
              Classical.byContradiction fun hne =>
                he ((modQIncSign_ne_zero_iff (by omega) ends v e).1 hne)
            rw [hz, zero_mul]
      _ = ∑ e : E, (∑ v : V, modQIncSign 3 ends v e) * val e := by
            rw [sum_comm]
            exact sum_congr rfl fun e _ => (sum_mul univ _ _).symm
      _ = 0 := sum_eq_zero fun e _ => by rw [sum_modQIncSign_eq_zero 3 ends e, zero_mul]
  exact hχ hsum

/-- The oriented `ZMod 3` incidence sign (`+1`, `-1`, or `0`) used by `CNF.mod3TseitinFormula`. -/
noncomputable def CNF.mod3IncSign {V E : Type*} [DecidableEq V] (ends : E → Sym2 V)
    (v : V) (e : E) : ZMod 3 :=
  modQIncSign 3 ends v e

/-- `CNF.mod3IncSign` vanishes on self-loops. -/
theorem CNF.mod3IncSign_eq_zero_of_isDiag {V E : Type*} [DecidableEq V]
    (ends : E → Sym2 V) (v : V) {e : E} (he : (ends e).IsDiag) :
    CNF.mod3IncSign ends v e = 0 :=
  modQIncSign_eq_zero_of_isDiag 3 v he

/-- `CNF.mod3IncSign` vanishes on any vertex not incident to `e`. -/
theorem CNF.mod3IncSign_eq_zero_of_notMem {V E : Type*} [DecidableEq V]
    {ends : E → Sym2 V} {v : V} {e : E} (hv : v ∉ ends e) :
    CNF.mod3IncSign ends v e = 0 :=
  modQIncSign_eq_zero_of_notMem 3 hv

/-- `CNF.mod3IncSign` is nonzero precisely on edges in `Multigraph.incidence ends v` (non-loop edges
incident to `v`). -/
theorem CNF.mod3IncSign_ne_zero_iff {V E : Type*} [Fintype E] [DecidableEq V]
    (ends : E → Sym2 V) (v : V) (e : E) :
    CNF.mod3IncSign ends v e ≠ 0 ↔ e ∈ Multigraph.incidence ends v :=
  modQIncSign_ne_zero_iff (by omega) ends v e

/-- The oriented `ZMod 3` incidence signs of any edge sum to `0` across all vertices. -/
theorem CNF.sum_mod3IncSign_eq_zero {V E : Type*} [Fintype V] [DecidableEq V]
    (ends : E → Sym2 V) (e : E) :
    ∑ v : V, CNF.mod3IncSign ends v e = 0 :=
  sum_modQIncSign_eq_zero 3 ends e

/-- On every non-loop edge `e` joining distinct vertices `v ≠ w`, the two incidence signs are
negatives of each other in `ZMod 3`. -/
theorem CNF.mod3IncSign_other_eq_neg {V E : Type*} [DecidableEq V]
    {ends : E → Sym2 V} {v w : V} {e : E} (hne : v ≠ w)
    (hv : v ∈ ends e) (hw : w ∈ ends e) :
    CNF.mod3IncSign ends w e = - CNF.mod3IncSign ends v e :=
  modQIncSign_other_eq_neg 3 hne hv hw

/-- **Local falsified-clause extraction for `CNF.mod3TseitinFormula`**: if vertex `v`'s oriented
`ZMod 3` sum under the 2-bit edge decoding differs from `χ v`, then `CNF.mod3TseitinFormula ends χ`
contains a clause supported solely on edges incident to `v` that is falsified by `σ`. -/
theorem CNF.exists_local_falsified_clause_mod3TseitinFormula
    {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {ends : E → Sym2 V} {χ : V → ZMod 3} (σ : E × Fin 2 → Bool) (v : V)
    (hne : ∑ e ∈ Multigraph.incidence ends v,
      CNF.mod3IncSign ends v e *
        (if σ (e, 0) then (1 : ZMod 3) else if σ (e, 1) then 2 else 0) ≠ χ v) :
    ∃ c ∈ CNF.mod3TseitinFormula ends χ,
      (∀ e j pol, ((e, j), pol) ∈ c → e ∈ Multigraph.incidence ends v) ∧ c.eval σ = false := by
  classical
  by_cases hbad : ∃ e ∈ Multigraph.incidence ends v, σ (e, 0) = true ∧ σ (e, 1) = true
  · obtain ⟨e, he, h0, h1⟩ := hbad
    refine ⟨edgeExclClause e, ?_, ?_, ?_⟩
    · rw [CNF.mod3TseitinFormula, List.mem_append]
      exact Or.inl (List.mem_map.mpr ⟨e, mem_toList.mpr (mem_univ e), rfl⟩)
    · intro e' j pol hl
      simp only [edgeExclClause, Clause.exclude, List.mem_map, mem_toList, mem_insert,
        mem_singleton] at hl
      obtain ⟨p, hp, hpeq⟩ := hl
      have heq : (e', j) = p := (Prod.mk.inj hpeq).1.symm
      rcases hp with rfl | rfl
      · exact (Prod.mk.inj heq).1 ▸ he
      · exact (Prod.mk.inj heq).1 ▸ he
    · cases hev : (edgeExclClause e).eval σ with
      | false => rfl
      | true =>
        exfalso
        obtain ⟨p, hp, hneq⟩ := (Clause.eval_exclude_eq_true_iff _ _ σ).mp hev
        simp only [mem_insert, mem_singleton] at hp
        rcases hp with rfl | rfl
        · exact hneq h0
        · exact hneq h1
  · push Not at hbad
    let b : Multigraph.incidence ends v → ZMod 3 := fun e => decodeMod3 (σ (e.val, 0)) (σ (e.val,
        1))
    have hsum_ne : ∑ e : Multigraph.incidence ends v, modQIncSign 3 ends v e.val * b e ≠ χ v := by
      rw [Finset.sum_coe_sort (Multigraph.incidence ends v) (fun e =>
        modQIncSign 3 ends v e * decodeMod3 (σ (e, 0)) (σ (e, 1)))]
      exact hne
    let c := Clause.exclude (Multigraph.incidence ends v ×ˢ (univ : Finset (Fin 2)))
      (mod3Assign fun e => if h : e ∈ Multigraph.incidence ends v then b ⟨e, h⟩ else 0)
    refine ⟨c, ?_, ?_, ?_⟩
    · rw [CNF.mod3TseitinFormula, List.mem_append]
      refine Or.inr (List.mem_flatMap.mpr ⟨v, mem_toList.mpr (mem_univ v), ?_⟩)
      exact List.mem_map.mpr ⟨b, mem_toList.mpr (mem_filter.mpr ⟨mem_univ b, hsum_ne⟩), rfl⟩
    · intro e' j pol hl
      simp only [c, Clause.exclude, List.mem_map, mem_toList, mem_product] at hl
      obtain ⟨p, hp, hpeq⟩ := hl
      have heq : (e', j) = p := (Prod.mk.inj hpeq).1.symm
      exact (Prod.mk.inj heq).1 ▸ hp.1
    · cases hev : c.eval σ with
      | false => rfl
      | true =>
        exfalso
        obtain ⟨⟨e, j⟩, hp, hneq⟩ := (Clause.eval_exclude_eq_true_iff _ _ σ).mp hev
        have he : e ∈ Multigraph.incidence ends v := (mem_product.mp hp).1
        have hbits := mod3Bits_decode (show ¬(σ (e, 0) = true ∧ σ (e, 1) = true) from
          fun ⟨h0, h1⟩ => absurd h1 (hbad e he h0))
        fin_cases j
        · change σ (e, 0) ≠ mod3Bit0 (if h : e ∈ Multigraph.incidence ends v then b ⟨e, h⟩ else 0)
            at hneq
          simp only [he, ↓reduceDIte, b, hbits.1] at hneq
          exact hneq rfl
        · change σ (e, 1) ≠ mod3Bit1 (if h : e ∈ Multigraph.incidence ends v then b ⟨e, h⟩ else 0)
            at hneq
          simp only [he, ↓reduceDIte, b, hbits.2] at hneq
          exact hneq rfl

end Mod3Encoding

/-! ### 2. Field extension with a primitive cube root of unity -/

section CubeRoot

universe u

private theorem exists_cubeRoot_extension (K : Type u) [Field K] (h3 : (3 : K) ≠ 0) :
    ∃ (L : Type u) (_ : Field L) (_ : K →+* L) (ω : L),
      ω ^ 2 + ω + 1 = 0 ∧ (3 : L) ≠ 0 := by
  by_cases hsplit : ∃ ω : K, ω ^ 2 + ω + 1 = 0
  · obtain ⟨ω, hω⟩ := hsplit
    exact ⟨K, inferInstance, RingHom.id K, ω, hω, h3⟩
  · let q : K[X] := Polynomial.X ^ 2 + Polynomial.X + 1
    have hq_deg : q.natDegree = 2 := by
      have h1 : (Polynomial.X ^ 2 + Polynomial.X : K[X]).natDegree = 2 := by
        rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
        · exact Polynomial.natDegree_X_pow 2
        · rw [Polynomial.natDegree_X, Polynomial.natDegree_X_pow]; omega
      rw [show q = (Polynomial.X ^ 2 + Polynomial.X) + 1 from rfl,
        Polynomial.natDegree_add_eq_left_of_natDegree_lt]
      · exact h1
      · rw [Polynomial.natDegree_one, h1]; omega
    have hq_ne : q ≠ 0 := fun h => by rw [h, Polynomial.natDegree_zero] at hq_deg; omega
    have hirr : Irreducible q := by
      refine ⟨fun hu => ?_, fun a b hab => ?_⟩
      · have := Polynomial.natDegree_eq_zero_of_isUnit hu
        omega
      · have ha0 : a ≠ 0 := fun h => hq_ne (by simp [hab, h])
        have hb0 : b ≠ 0 := fun h => hq_ne (by simp [hab, h])
        have hsum : a.natDegree + b.natDegree = 2 := by
          rw [← Polynomial.natDegree_mul ha0 hb0, ← hab, hq_deg]
        by_cases ha : a.natDegree = 0
        · exact Or.inl (Polynomial.isUnit_iff_degree_eq_zero.2
            (by rw [Polynomial.degree_eq_natDegree ha0, ha]; rfl))
        · by_cases hb : b.natDegree = 0
          · exact Or.inr (Polynomial.isUnit_iff_degree_eq_zero.2
              (by rw [Polynomial.degree_eq_natDegree hb0, hb]; rfl))
          · have ha1 : a.natDegree = 1 := by omega
            have hlead : a.coeff 1 ≠ 0 := by
              rw [← ha1]
              exact Polynomial.leadingCoeff_ne_zero.2 ha0
            let r : K := -(a.coeff 0) * (a.coeff 1)⁻¹
            have har : Polynomial.eval r a = 0 := by
              have hlin : a = Polynomial.C (a.coeff 1) * Polynomial.X + Polynomial.C (a.coeff 0) :=
                Polynomial.eq_X_add_C_of_natDegree_le_one (le_of_eq ha1)
              rw [hlin, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
                Polynomial.eval_X, Polynomial.eval_C]
              simp only [r]
              field_simp [hlead]
              ring
            have hqr : Polynomial.eval r q = 0 := by
              rw [hab, Polynomial.eval_mul, har, zero_mul]
            exact absurd ⟨r, by simpa [q] using hqr⟩ hsplit
    let _ : Fact (Irreducible q) := ⟨hirr⟩
    refine ⟨AdjoinRoot q, inferInstance, AdjoinRoot.of q, AdjoinRoot.root q, ?_, ?_⟩
    · have h0 := AdjoinRoot.eval₂_root q
      simpa [q] using h0
    · intro h3L
      have hcast : (AdjoinRoot.of q) (3 : K) = 0 := by
        simpa only [map_ofNat] using h3L
      exact h3 ((AdjoinRoot.of q).injective (by simpa only [map_zero] using hcast))

private theorem cubeRoot_pow_three {L : Type*} [Field L] {ω : L} (hω : ω ^ 2 + ω + 1 = 0) :
    ω ^ 3 = 1 := by
  have h : (ω - 1) * (ω ^ 2 + ω + 1) = 0 := by rw [hω, mul_zero]
  have h' : ω ^ 3 - 1 = 0 := by linear_combination h
  exact sub_eq_zero.1 h'

private theorem zPow_injective {L : Type*} [Field L] {ω : L} (hω : ω ^ 2 + ω + 1 = 0)
    (h3 : (3 : L) ≠ 0) : Function.Injective (zPow (q := 3) ω) := by
  have hω1 : ω ≠ 1 := fun h => by
    rw [h] at hω
    exact h3 (by linear_combination hω)
  have hω0 : ω ≠ 0 := fun h => by
    rw [h] at hω
    norm_num at hω
  have hω21 : ω ^ 2 ≠ 1 := fun h => by
    have h1 : ω = -2 := by linear_combination hω - h
    rw [h1] at h
    exact h3 (by linear_combination h)
  have hω2ω : ω ^ 2 ≠ ω := fun h => hω1 (mul_left_cancel₀ hω0 (by rw [← sq, h, mul_one]))
  intro a b hab
  fin_cases a <;> fin_cases b
  · rfl
  · exact absurd (show ω = 1 by
      have h : ω ^ 1 = ω ^ 0 := hab.symm
      simpa only [pow_one, pow_zero] using h) hω1
  · exact absurd (show ω ^ 2 = ω ^ 0 from hab.symm) (by simpa using hω21)
  · exact absurd (show ω = 1 by
      have h : ω ^ 1 = ω ^ 0 := hab
      simpa only [pow_one, pow_zero] using h) hω1
  · rfl
  · exact absurd (show ω ^ 2 = ω ^ 1 from hab.symm) (by simpa using hω2ω)
  · exact absurd (show ω ^ 2 = ω ^ 0 from hab) (by simpa using hω21)
  · exact absurd (show ω ^ 2 = ω ^ 1 from hab) (by simpa using hω2ω)
  · rfl

end CubeRoot

/-! ### 3. Group-algebra Nullstellensatz degree lower bound (`char K ≠ 3`) -/

section DegreeLowerBound

universe u

variable {V E L : Type*} [Field L]

private noncomputable def zVar [DecidableEq E] (e : E) : AddMonoidAlgebra L (E → ZMod 3) :=
  AddMonoidAlgebra.single (Pi.single e (1 : ZMod 3)) (1 : L)

private theorem zVar_pow [DecidableEq E] (e : E) (n : ℕ) :
    (zVar (L := L) e) ^ n = AddMonoidAlgebra.single (Pi.single e (n : ZMod 3)) 1 := by
  induction n with
  | zero => simp [AddMonoidAlgebra.one_def]
  | succ n ih =>
    rw [pow_succ, ih, zVar, AddMonoidAlgebra.single_mul_single, one_mul, ← Pi.single_add,
      Nat.cast_succ]

private theorem zVar_pow_three [DecidableEq E] (e : E) :
    (zVar (L := L) e) ^ 3 = 1 := by
  rw [zVar_pow]
  have h : ((3 : ℕ) : ZMod 3) = 0 := rfl
  rw [h, Pi.single_zero, AddMonoidAlgebra.one_def]

private noncomputable def imgBit0 [DecidableEq E] (ω : L) (e : E) :
    AddMonoidAlgebra L (E → ZMod 3) :=
  (3 : L)⁻¹ • (1 + ω ^ 2 • zVar e + ω • zVar e ^ 2)

private noncomputable def imgBit1 [DecidableEq E] (ω : L) (e : E) :
    AddMonoidAlgebra L (E → ZMod 3) :=
  (3 : L)⁻¹ • (1 + ω • zVar e + ω ^ 2 • zVar e ^ 2)

private noncomputable def mod3AlgHom [DecidableEq E] (ω : L) :
    MvPolynomial (E × Fin 2) L →ₐ[L] AddMonoidAlgebra L (E → ZMod 3) :=
  MvPolynomial.aeval fun p => if p.2 = 0 then imgBit0 ω p.1 else imgBit1 ω p.1

private theorem abstract_bit0_idemp {A : Type*} [CommRing A] [Algebra L A]
    {ω : L} (hω : ω ^ 2 + ω + 1 = 0) (h3 : (3 : L) ≠ 0) (z : A) (hz : z ^ 3 = 1) :
    ((3 : L)⁻¹ • (1 + ω ^ 2 • z + ω • z ^ 2)) ^ 2 -
      (3 : L)⁻¹ • (1 + ω ^ 2 • z + ω • z ^ 2) = 0 := by
  let a : A := algebraMap L A (3 : L)⁻¹
  let w : A := algebraMap L A ω
  have hw : w ^ 2 + w + 1 = 0 := by
    have := congrArg (algebraMap L A) hω
    simpa only [map_add, map_pow, map_one, map_zero, w] using this
  have hw3 : w ^ 3 = 1 := by linear_combination (w - 1) * hw
  have ha : 3 * a = 1 := by
    have := congrArg (algebraMap L A) (mul_inv_cancel₀ h3)
    simpa only [map_mul, map_ofNat, map_one, a] using this
  simp only [Algebra.smul_def, map_pow]
  change (a * (1 + w ^ 2 * z + w * z ^ 2)) ^ 2 - a * (1 + w ^ 2 * z + w * z ^ 2) = 0
  have h1 : (1 + w ^ 2 * z + w * z ^ 2) ^ 2 = 3 * (1 + w ^ 2 * z + w * z ^ 2) := by
    linear_combination (2 * w ^ 3 + w ^ 2 * z) * hz + (2 + w * z ^ 2) * hw3
  rw [mul_pow, h1]
  linear_combination (a * (1 + w ^ 2 * z + w * z ^ 2)) * ha

private theorem abstract_bit0_mul_bit1 {A : Type*} [CommRing A] [Algebra L A]
    {ω : L} (hω : ω ^ 2 + ω + 1 = 0) (z : A) (hz : z ^ 3 = 1) :
    ((3 : L)⁻¹ • (1 + ω ^ 2 • z + ω • z ^ 2)) *
      ((3 : L)⁻¹ • (1 + ω • z + ω ^ 2 • z ^ 2)) = 0 := by
  let a : A := algebraMap L A (3 : L)⁻¹
  let w : A := algebraMap L A ω
  have hw : w ^ 2 + w + 1 = 0 := by
    have := congrArg (algebraMap L A) hω
    simpa only [map_add, map_pow, map_one, map_zero, w] using this
  have hw3 : w ^ 3 = 1 := by linear_combination (w - 1) * hw
  simp only [Algebra.smul_def, map_pow]
  change (a * (1 + w ^ 2 * z + w * z ^ 2)) * (a * (1 + w * z + w ^ 2 * z ^ 2)) = 0
  linear_combination
    a ^ 2 * ((w ^ 4 + w ^ 2 + w ^ 3 * z) * hz + (w + z + z ^ 2) * hw3 + (1 + z + z ^ 2) * hw)

private theorem abstract_z_mul_bit0 {A : Type*} [CommRing A] [Algebra L A]
    {ω : L} (hω : ω ^ 2 + ω + 1 = 0) (z : A) (hz : z ^ 3 = 1) :
    z * ((3 : L)⁻¹ • (1 + ω ^ 2 • z + ω • z ^ 2)) =
      ω • ((3 : L)⁻¹ • (1 + ω ^ 2 • z + ω • z ^ 2)) := by
  let a : A := algebraMap L A (3 : L)⁻¹
  let w : A := algebraMap L A ω
  have hw : w ^ 2 + w + 1 = 0 := by
    have := congrArg (algebraMap L A) hω
    simpa only [map_add, map_pow, map_one, map_zero, w] using this
  have hw3 : w ^ 3 = 1 := by linear_combination (w - 1) * hw
  simp only [Algebra.smul_def, map_pow]
  change z * (a * (1 + w ^ 2 * z + w * z ^ 2)) = w * (a * (1 + w ^ 2 * z + w * z ^ 2))
  linear_combination a * (w * hz - z * hw3)

private theorem abstract_z_mul_bit1 {A : Type*} [CommRing A] [Algebra L A]
    {ω : L} (hω : ω ^ 2 + ω + 1 = 0) (z : A) (hz : z ^ 3 = 1) :
    z * ((3 : L)⁻¹ • (1 + ω • z + ω ^ 2 • z ^ 2)) =
      ω ^ 2 • ((3 : L)⁻¹ • (1 + ω • z + ω ^ 2 • z ^ 2)) := by
  let a : A := algebraMap L A (3 : L)⁻¹
  let w : A := algebraMap L A ω
  have hw : w ^ 2 + w + 1 = 0 := by
    have := congrArg (algebraMap L A) hω
    simpa only [map_add, map_pow, map_one, map_zero, w] using this
  have hw3 : w ^ 3 = 1 := by linear_combination (w - 1) * hw
  simp only [Algebra.smul_def, map_pow]
  change z * (a * (1 + w * z + w ^ 2 * z ^ 2)) = w ^ 2 * (a * (1 + w * z + w ^ 2 * z ^ 2))
  linear_combination a * (w ^ 2 * hz - (z + w * z ^ 2) * hw3)

private theorem abstract_z_mul_zero_ind {A : Type*} [CommRing A] [Algebra L A]
    {ω : L} (hω : ω ^ 2 + ω + 1 = 0) (h3 : (3 : L) ≠ 0) (z : A) (hz : z ^ 3 = 1) :
    let b0 : A := (3 : L)⁻¹ • (1 + ω ^ 2 • z + ω • z ^ 2)
    let b1 : A := (3 : L)⁻¹ • (1 + ω • z + ω ^ 2 • z ^ 2)
    z * ((1 - b0) * (1 - b1)) = (1 - b0) * (1 - b1) := by
  intro b0 b1
  have h01 : b0 * b1 = 0 := abstract_bit0_mul_bit1 hω z hz
  have hsum : (1 - b0) * (1 - b1) = (3 : L)⁻¹ • (1 + z + z ^ 2) := by
    rw [show (1 - b0) * (1 - b1) = 1 - b0 - b1 + b0 * b1 by ring, h01, add_zero]
    let a : A := algebraMap L A (3 : L)⁻¹
    let w : A := algebraMap L A ω
    have hw : w ^ 2 + w + 1 = 0 := by
      have := congrArg (algebraMap L A) hω
      simpa only [map_add, map_pow, map_one, map_zero, w] using this
    have ha : 3 * a = 1 := by
      have := congrArg (algebraMap L A) (mul_inv_cancel₀ h3)
      simpa only [map_mul, map_ofNat, map_one, a] using this
    simp only [b0, b1, Algebra.smul_def, map_pow]
    change 1 - a * (1 + w ^ 2 * z + w * z ^ 2) - a * (1 + w * z + w ^ 2 * z ^ 2) =
      a * (1 + z + z ^ 2)
    linear_combination -ha - a * (z + z ^ 2) * hw
  rw [hsum, mul_smul_comm]
  congr 1
  linear_combination hz

private theorem imgBit0_idemp [DecidableEq E] {ω : L} (hω : ω ^ 2 + ω + 1 = 0)
    (h3 : (3 : L) ≠ 0) (e : E) : imgBit0 ω e ^ 2 - imgBit0 ω e = 0 :=
  abstract_bit0_idemp hω h3 (zVar e) (zVar_pow_three e)

private theorem imgBit1_idemp [DecidableEq E] {ω : L} (hω : ω ^ 2 + ω + 1 = 0)
    (h3 : (3 : L) ≠ 0) (e : E) : imgBit1 ω e ^ 2 - imgBit1 ω e = 0 := by
  have hω2 : (ω ^ 2) ^ 2 + ω ^ 2 + 1 = 0 := by
    linear_combination (ω ^ 2 - ω + 1) * hω
  have h4 : (ω ^ 2) ^ 2 = ω := by
    linear_combination (ω ^ 2 - ω) * hω
  have heq : imgBit1 ω e = imgBit0 (ω ^ 2) e := by
    simp only [imgBit1, imgBit0, h4]
  rw [heq]
  exact imgBit0_idemp hω2 h3 e

private theorem imgBit0_mul_imgBit1 [DecidableEq E] {ω : L} (hω : ω ^ 2 + ω + 1 = 0) (e : E) :
    imgBit0 ω e * imgBit1 ω e = 0 :=
  abstract_bit0_mul_bit1 hω (zVar e) (zVar_pow_three e)

private theorem zVar_mul_imgBit0 [DecidableEq E] {ω : L} (hω : ω ^ 2 + ω + 1 = 0) (e : E) :
    zVar e * imgBit0 ω e = ω • imgBit0 ω e :=
  abstract_z_mul_bit0 hω (zVar e) (zVar_pow_three e)

private theorem zVar_mul_imgBit1 [DecidableEq E] {ω : L} (hω : ω ^ 2 + ω + 1 = 0) (e : E) :
    zVar e * imgBit1 ω e = ω ^ 2 • imgBit1 ω e :=
  abstract_z_mul_bit1 hω (zVar e) (zVar_pow_three e)

private theorem zVar_mul_one_sub_imgs [DecidableEq E] {ω : L} (hω : ω ^ 2 + ω + 1 = 0)
    (h3 : (3 : L) ≠ 0) (e : E) :
    zVar e * ((1 - imgBit0 ω e) * (1 - imgBit1 ω e)) =
      (1 - imgBit0 ω e) * (1 - imgBit1 ω e) :=
  abstract_z_mul_zero_ind hω h3 (zVar e) (zVar_pow_three e)

private theorem mod3AlgHom_edge_factor [DecidableEq E] {ω : L} (hω : ω ^ 2 + ω + 1 = 0)
    (h3 : (3 : L) ≠ 0) (e : E) (t : ZMod 3) :
    let fac : AddMonoidAlgebra L (E → ZMod 3) :=
      (if mod3Bit0 t then imgBit0 ω e else 1 - imgBit0 ω e) *
      (if mod3Bit1 t then imgBit1 ω e else 1 - imgBit1 ω e)
    zVar e * fac = zPow ω t • fac := by
  intro fac
  have h01 := imgBit0_mul_imgBit1 hω e
  fin_cases t
  · have hfac : fac = (1 - imgBit0 ω e) * (1 - imgBit1 ω e) := rfl
    change zVar e * fac = ω ^ 0 • fac
    rw [pow_zero, one_smul, hfac]
    exact zVar_mul_one_sub_imgs hω h3 e
  · have hfac : fac = imgBit0 ω e := by
      change imgBit0 ω e * (1 - imgBit1 ω e) = imgBit0 ω e
      rw [mul_sub, mul_one, h01, sub_zero]
    rw [hfac]
    change zVar e * imgBit0 ω e = ω ^ 1 • imgBit0 ω e
    rw [pow_one]
    exact zVar_mul_imgBit0 hω e
  · have hfac : fac = imgBit1 ω e := by
      change (1 - imgBit0 ω e) * imgBit1 ω e = imgBit1 ω e
      rw [sub_mul, one_mul, h01, sub_zero]
    rw [hfac]
    exact zVar_mul_imgBit1 hω e

private theorem zVar_pow_mul_edge_factor [DecidableEq E] {ω : L} (hω : ω ^ 2 + ω + 1 = 0)
    (h3 : (3 : L) ≠ 0) (e : E) (s t : ZMod 3) :
    let fac : AddMonoidAlgebra L (E → ZMod 3) :=
      (if mod3Bit0 t then imgBit0 ω e else 1 - imgBit0 ω e) *
      (if mod3Bit1 t then imgBit1 ω e else 1 - imgBit1 ω e)
    zVar e ^ s.val * fac = zPow ω (s * t) • fac := by
  intro fac
  have hstep := mod3AlgHom_edge_factor hω h3 e t
  change zVar e * fac = zPow ω t • fac at hstep
  have hpow : ∀ n : ℕ, zVar e ^ n * fac = zPow ω ((n : ZMod 3) * t) • fac := fun n => by
    induction n with
    | zero => simp [zPow_zero]
    | succ n ih =>
      rw [pow_succ', mul_assoc, ih, mul_smul_comm, hstep, smul_smul,
        ← zPow_add (by omega) (cubeRoot_pow_three hω)]
      congr 2
      push_cast
      ring
  have hs : ((s.val : ℕ) : ZMod 3) = s := ZMod.natCast_zmod_val s
  simpa only [hs] using hpow s.val

private theorem single_prod_eq [DecidableEq E] (s : Finset E) (f : E → ZMod 3) :
    ∏ e ∈ s, (zVar (L := L) e) ^ (f e).val =
      AddMonoidAlgebra.single (fun e => if e ∈ s then f e else 0) 1 := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [prod_empty, notMem_empty, ↓reduceIte, AddMonoidAlgebra.one_def]
    rfl
  | insert e s he ih =>
    rw [prod_insert he, ih, zVar_pow, AddMonoidAlgebra.single_mul_single, one_mul]
    congr 1
    funext e'
    rw [Pi.add_apply]
    by_cases h' : e' = e
    · subst h'
      simp only [Pi.single_eq_same, ZMod.natCast_zmod_val, he, ↓reduceIte, add_zero, mem_insert,
        true_or]
    · simp only [Pi.single_eq_of_ne h', zero_add, mem_insert, h', false_or]

private theorem mod3AlgHom_vertexClause_mul [Fintype E] [DecidableEq V] [DecidableEq E]
    {ω : L} (hω : ω ^ 2 + ω + 1 = 0) (h3 : (3 : L) ≠ 0)
    (ends : E → Sym2 V) (v : V) (b : Multigraph.incidence ends v → ZMod 3) :
    let cl := Clause.exclude (Multigraph.incidence ends v ×ˢ (univ : Finset (Fin 2)))
      (mod3Assign fun e => if h : e ∈ Multigraph.incidence ends v then b ⟨e, h⟩ else 0)
    AddMonoidAlgebra.single (fun e => modQIncSign 3 ends v e) 1 * mod3AlgHom ω (cl.toBoolPoly L) =
      zPow ω (∑ e : Multigraph.incidence ends v, modQIncSign 3 ends v e.val * b e) •
        mod3AlgHom ω (cl.toBoolPoly L) := by
  intro cl
  have hcl : mod3AlgHom ω (cl.toBoolPoly L) =
      ∏ e ∈ Multigraph.incidence ends v,
        ((if mod3Bit0 (if h : e ∈ Multigraph.incidence ends v then b ⟨e, h⟩ else 0)
            then imgBit0 ω e else 1 - imgBit0 ω e) *
         (if mod3Bit1 (if h : e ∈ Multigraph.incidence ends v then b ⟨e, h⟩ else 0)
            then imgBit1 ω e else 1 - imgBit1 ω e)) := by
    rw [Clause.toBoolPoly_exclude, map_prod, Finset.prod_product]
    refine prod_congr rfl fun e _ => ?_
    rw [Fin.prod_univ_two]
    simp only [mod3AlgHom, mod3Assign, ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one]
    congr 1 <;> split_ifs <;> simp [map_sub, map_one, aeval_X]
  have hsingle : AddMonoidAlgebra.single (fun e => modQIncSign 3 ends v e) (1 : L) =
      ∏ e ∈ Multigraph.incidence ends v, (zVar (L := L) e) ^ (modQIncSign 3 ends v e).val := by
    rw [single_prod_eq]
    congr 1
    funext e
    split_ifs with he
    · rfl
    · exact Classical.byContradiction fun hne =>
        he ((modQIncSign_ne_zero_iff (by omega) ends v e).1 hne)
  rw [hcl, hsingle, ← prod_mul_distrib]
  calc
    ∏ e ∈ Multigraph.incidence ends v,
        zVar e ^ (modQIncSign 3 ends v e).val *
          ((if mod3Bit0 (if h : e ∈ Multigraph.incidence ends v then b ⟨e, h⟩ else 0)
              then imgBit0 ω e else 1 - imgBit0 ω e) *
           (if mod3Bit1 (if h : e ∈ Multigraph.incidence ends v then b ⟨e, h⟩ else 0)
              then imgBit1 ω e else 1 - imgBit1 ω e))
      = ∏ e ∈ Multigraph.incidence ends v,
          zPow ω (modQIncSign 3 ends v e *
            (if h : e ∈ Multigraph.incidence ends v then b ⟨e, h⟩ else 0)) •
          ((if mod3Bit0 (if h : e ∈ Multigraph.incidence ends v then b ⟨e, h⟩ else 0)
              then imgBit0 ω e else 1 - imgBit0 ω e) *
           (if mod3Bit1 (if h : e ∈ Multigraph.incidence ends v then b ⟨e, h⟩ else 0)
              then imgBit1 ω e else 1 - imgBit1 ω e)) :=
        prod_congr rfl fun e _ => zVar_pow_mul_edge_factor hω h3 e _ _
    _ = (∏ e ∈ Multigraph.incidence ends v,
          zPow ω (modQIncSign 3 ends v e *
            (if h : e ∈ Multigraph.incidence ends v then b ⟨e, h⟩ else 0))) •
          ∏ e ∈ Multigraph.incidence ends v,
            ((if mod3Bit0 (if h : e ∈ Multigraph.incidence ends v then b ⟨e, h⟩ else 0)
                then imgBit0 ω e else 1 - imgBit0 ω e) *
             (if mod3Bit1 (if h : e ∈ Multigraph.incidence ends v then b ⟨e, h⟩ else 0)
                then imgBit1 ω e else 1 - imgBit1 ω e)) := by
        have hps : ∀ (s : Finset E) (c : E → L) (g : E → AddMonoidAlgebra L (E → ZMod 3)),
            ∏ e ∈ s, c e • g e = (∏ e ∈ s, c e) • ∏ e ∈ s, g e := fun s c g => by
          induction s using Finset.induction_on with
          | empty => simp
          | insert e s he ih =>
            rw [prod_insert he, prod_insert he, prod_insert he, ih, smul_mul_smul_comm]
        exact hps _ _ _
    _ = _ := by
        congr 1
        rw [← zPow_sum (by omega) (cubeRoot_pow_three hω)]
        congr 1
        rw [← Finset.sum_coe_sort (Multigraph.incidence ends v)]
        exact sum_congr rfl fun e _ => by simp only [e.property, ↓reduceDIte]

private theorem supp_subset_of_mem_support_imgBit [Fintype E] [DecidableEq E]
    (ω : L) (e : E) (j : Fin 2) :
    ∀ β ∈ (if j = 0 then imgBit0 ω e else imgBit1 ω e).coeff.support,
      ({e' | β e' ≠ 0} : Finset E) ⊆ {e} := by
  intro β hβ e' he'
  rw [mem_singleton]
  rw [mem_filter] at he'
  by_contra hne
  have h0 : (if j = 0 then imgBit0 ω e else imgBit1 ω e).coeff β = 0 := by
    have hz0 : ((1 : AddMonoidAlgebra L (E → ZMod 3))).coeff β = 0 := by
      rw [AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      split_ifs with h
      · have h0 : β e' = 0 := by rw [← h]; rfl
        exact absurd h0 he'.2
      · rfl
    have hz1 : (zVar (L := L) e).coeff β = 0 := by
      rw [zVar, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      split_ifs with h
      · have := congrFun h e'
        rw [Pi.single_eq_of_ne hne] at this
        exact absurd this.symm he'.2
      · rfl
    have hz2 : (zVar (L := L) e ^ 2).coeff β = 0 := by
      rw [zVar_pow, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      split_ifs with h
      · have := congrFun h e'
        rw [Pi.single_eq_of_ne hne] at this
        exact absurd this.symm he'.2
      · rfl
    split_ifs <;> simp [imgBit0, imgBit1, hz0, hz1, hz2]
  exact (Finsupp.mem_support_iff.1 hβ) h0

private theorem exists_add_of_mem_support_coeff_mul
    {A B : AddMonoidAlgebra L (E → ZMod 3)} {δ : E → ZMod 3}
    (hδ : δ ∈ (A * B).coeff.support) :
    ∃ β ∈ A.coeff.support, ∃ γ ∈ B.coeff.support, β + γ = δ := by
  classical
  have hmem := AddMonoidAlgebra.support_coeff_mul_subset A B hδ
  exact Finset.mem_add.1 hmem

private theorem supp_card_mul_le [Fintype E]
    (A B : AddMonoidAlgebra L (E → ZMod 3)) (a b : ℕ)
    (hA : ∀ β ∈ A.coeff.support, #(univ.filter fun e => β e ≠ 0) ≤ a)
    (hB : ∀ γ ∈ B.coeff.support, #(univ.filter fun e => γ e ≠ 0) ≤ b) :
    ∀ δ ∈ (A * B).coeff.support, #(univ.filter fun e => δ e ≠ 0) ≤ a + b := by
  classical
  intro δ hδ
  obtain ⟨β, hβ, γ, hγ, rfl⟩ := exists_add_of_mem_support_coeff_mul hδ
  have hsub : (univ.filter fun e => (β + γ) e ≠ 0) ⊆
      (univ.filter fun e => β e ≠ 0) ∪ (univ.filter fun e => γ e ≠ 0) := by
    intro e he
    simp only [mem_filter, mem_univ, true_and, Pi.add_apply, mem_union] at he ⊢
    by_contra h
    rw [not_or, not_not, not_not] at h
    exact he (by rw [h.1, h.2, add_zero])
  exact (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add (hA β hβ) (hB γ hγ)))

private theorem supp_card_mod3AlgHom_X_pow [Fintype E] [DecidableEq E]
    (ω : L) (p : E × Fin 2) :
    ∀ n : ℕ, ∀ γ ∈ (mod3AlgHom ω (X p) ^ n).coeff.support,
      #(univ.filter fun e => γ e ≠ 0) ≤ n := by
  intro n
  induction n with
  | zero =>
    intro γ hγ
    rw [pow_zero, AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single] at hγ
    have hγ0 : γ = 0 := mem_singleton.1 (Finsupp.support_single_subset hγ)
    simp [hγ0]
  | succ n ihn =>
    intro γ hγ
    rw [pow_succ] at hγ
    exact supp_card_mul_le _ _ n 1 ihn (fun δ hδ => by
      have hX : mod3AlgHom ω (X p) = if p.2 = 0 then imgBit0 ω p.1 else imgBit1 ω p.1 :=
        aeval_X _ p
      rw [hX] at hδ
      exact (card_le_card (supp_subset_of_mem_support_imgBit ω p.1 p.2 δ hδ)).trans
        (by simp)) γ hγ

private theorem supp_card_mod3AlgHom_monomial [Fintype E] [DecidableEq E]
    (ω : L) (m : (E × Fin 2) →₀ ℕ) (c : L) :
    ∀ β ∈ (mod3AlgHom ω (monomial m c)).coeff.support,
      #(univ.filter fun e => β e ≠ 0) ≤ m.degree := by
  induction m using Finsupp.induction with
  | zero =>
    intro β hβ
    rw [monomial_zero'] at hβ
    have hC : mod3AlgHom ω (C c) =
        algebraMap L (AddMonoidAlgebra L (E → ZMod 3)) c := aeval_C _ c
    rw [hC, Algebra.algebraMap_eq_smul_one, AddMonoidAlgebra.coeff_smul] at hβ
    have hsub := Finsupp.support_smul hβ
    rw [AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single] at hsub
    have hβ0 : β = 0 := mem_singleton.1 (Finsupp.support_single_subset hsub)
    simp [hβ0]
  | single_add p k m hp hk ih =>
    intro β hβ
    have hmul_eq : monomial (Finsupp.single p k + m) c = X p ^ k * monomial m c := by
      rw [X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul]
    rw [hmul_eq, map_mul, map_pow] at hβ
    have hdeg : (Finsupp.single p k + m).degree = k + m.degree := by
      rw [map_add, Finsupp.degree_apply, Finsupp.support_single p hk, sum_singleton,
        Finsupp.single_eq_same]
    rw [hdeg]
    exact supp_card_mul_le _ _ k m.degree (supp_card_mod3AlgHom_X_pow ω p k) ih β hβ

private theorem supp_card_of_mem_support_mod3AlgHom [Fintype E] [DecidableEq E]
    (ω : L) (P : MvPolynomial (E × Fin 2) L) :
    ∀ β ∈ (mod3AlgHom ω P).coeff.support, #(univ.filter fun e => β e ≠ 0) ≤ P.totalDegree := by
  have hsum_supp : ∀ (s : Finset ((E × Fin 2) →₀ ℕ))
      (f : ((E × Fin 2) →₀ ℕ) → AddMonoidAlgebra L (E → ZMod 3))
      (k : ℕ), (∀ i ∈ s, ∀ β ∈ (f i).coeff.support, #(univ.filter fun e => β e ≠ 0) ≤ k) →
      ∀ β ∈ (∑ i ∈ s, f i).coeff.support, #(univ.filter fun e => β e ≠ 0) ≤ k := by
    intro s f k hf
    induction s using Finset.induction_on with
    | empty => intro β hβ; simp at hβ
    | insert a s ha ih =>
      intro β hβ
      rw [sum_insert ha, AddMonoidAlgebra.coeff_add] at hβ
      rcases mem_union.1 (Finsupp.support_add hβ) with h1 | h2
      · exact hf a (mem_insert_self a s) β h1
      · exact ih (fun i hi => hf i (mem_insert_of_mem hi)) β h2
  have h1 : mod3AlgHom ω P = ∑ m ∈ P.support, mod3AlgHom ω (monomial m (P.coeff m)) := by
    conv_lhs => rw [P.as_sum]
    exact map_sum _ _ _
  rw [h1]
  exact hsum_supp P.support _ P.totalDegree fun m hm β hβ =>
    (supp_card_mod3AlgHom_monomial ω m (P.coeff m) β hβ).trans (le_totalDegree hm)

private theorem supp_subset_of_mem_support_exclude [Fintype E] [DecidableEq E]
    (ω : L) (S : Finset E) (y : E × Fin 2 → Bool) :
    ∀ β ∈ (mod3AlgHom ω
        ((Clause.exclude (S ×ˢ (univ : Finset (Fin 2))) y).toBoolPoly L)).coeff.support,
      ({e | β e ≠ 0} : Finset E) ⊆ S := by
  have hmul : ∀ (A B : AddMonoidAlgebra L (E → ZMod 3)),
      (∀ β ∈ A.coeff.support, ({e | β e ≠ 0} : Finset E) ⊆ S) →
      (∀ γ ∈ B.coeff.support, ({e | γ e ≠ 0} : Finset E) ⊆ S) →
      ∀ δ ∈ (A * B).coeff.support, ({e | δ e ≠ 0} : Finset E) ⊆ S := by
    intro A B hA hB δ hδ
    obtain ⟨β, hβ, γ, hγ, rfl⟩ := exists_add_of_mem_support_coeff_mul hδ
    intro e he
    simp only [mem_filter, mem_univ, true_and, Pi.add_apply] at he
    by_cases h1 : β e ≠ 0
    · exact hA β hβ (mem_filter.2 ⟨mem_univ e, h1⟩)
    · have h2 : γ e ≠ 0 := by
        rw [not_not] at h1
        rwa [h1, zero_add] at he
      exact hB γ hγ (mem_filter.2 ⟨mem_univ e, h2⟩)
  have hterm : ∀ p ∈ S ×ˢ (univ : Finset (Fin 2)),
      ∀ β ∈ (mod3AlgHom ω (if y p then X p else 1 - X p)).coeff.support,
        ({e | β e ≠ 0} : Finset E) ⊆ S := by
    intro p hp β hβ
    have hp1 : p.1 ∈ S := (mem_product.1 hp).1
    split_ifs at hβ with hy
    · simp only [mod3AlgHom, aeval_X] at hβ
      exact (supp_subset_of_mem_support_imgBit ω p.1 p.2 β hβ).trans
        (singleton_subset_iff.2 hp1)
    · simp only [map_sub, map_one, mod3AlgHom, aeval_X, AddMonoidAlgebra.coeff_sub] at hβ
      have hmem := Finsupp.support_sub hβ
      rcases mem_union.1 hmem with h1 | h2
      · rw [AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single] at h1
        have hβ0 : β = 0 := mem_singleton.1 (Finsupp.support_single_subset h1)
        simp [hβ0]
      · exact (supp_subset_of_mem_support_imgBit ω p.1 p.2 β h2).trans
          (singleton_subset_iff.2 hp1)
  rw [Clause.toBoolPoly_exclude, map_prod]
  suffices h : ∀ T : Finset (E × Fin 2), T ⊆ S ×ˢ (univ : Finset (Fin 2)) →
      ∀ β ∈ (∏ p ∈ T, mod3AlgHom ω (if y p then X p else 1 - X p)).coeff.support,
        (univ.filter fun e => β e ≠ 0) ⊆ S from
    h (S ×ˢ (univ : Finset (Fin 2))) (Subset.refl _)
  intro T hsub
  induction T using Finset.induction_on with
  | empty =>
    intro β hβ
    rw [prod_empty, AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single] at hβ
    have hβ0 : β = 0 := mem_singleton.1 (Finsupp.support_single_subset hβ)
    simp [hβ0]
  | insert p T hp ih =>
    intro β hβ
    rw [prod_insert hp] at hβ
    exact hmul _ _ (hterm p (hsub (mem_insert_self p T)))
      (ih (Subset.trans (subset_insert p T) hsub)) β hβ

open scoped Classical in
private noncomputable def mod3CutWeight [Fintype V] [DecidableEq V]
    (ends : E → Sym2 V) (χ : V → ZMod 3) (ω : L) (β : E → ZMod 3) : L :=
  if h : ∃ u : V → ZMod 3, 3 * #(univ.filter fun v => u v ≠ 0) < Fintype.card V ∧
      coboundary ends u = β
  then zPow ω (∑ v : V, h.choose v * χ v)
  else 0

private theorem mod3CutWeight_zero [Fintype V] [DecidableEq V] [Finite E]
    {ends : E → Sym2 V} (hG : (Multigraph.toSimpleGraph ends).Connected)
    (χ : V → ZMod 3) (ω : L) : mod3CutWeight ends χ ω 0 = 1 := by
  classical
  let _ := Fintype.ofFinite E
  obtain ⟨v₀⟩ := hG.nonempty
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.2 ⟨v₀⟩
  have hex : ∃ u : V → ZMod 3, 3 * #(univ.filter fun v => u v ≠ 0) < Fintype.card V ∧
      coboundary ends u = 0 := ⟨0, by simpa using hpos, coboundary_zero ends⟩
  simp only [mod3CutWeight, hex, ↓reduceDIte]
  have heq : hex.choose = 0 :=
    eq_of_coboundary_eq_of_small hG (hex.choose_spec.2.trans (coboundary_zero ends).symm)
      hex.choose_spec.1 (by simpa using hpos)
  simp [heq, zPow_zero]

private theorem mod3CutWeight_add_incSign [Fintype V] [DecidableEq V] [Fintype E]
    {ends : E → Sym2 V} (hG : (Multigraph.toSimpleGraph ends).Connected)
    (hV2 : 2 ≤ Fintype.card V) (χ : V → ZMod 3) {ω : L} (hω : ω ^ 2 + ω + 1 = 0)
    (v : V) (β : E → ZMod 3)
    (hβ : #(univ.filter fun e => β e ≠ 0) < Multigraph.minBalancedCut ends)
    (hβ' : #(univ.filter fun e => (β + fun e => modQIncSign 3 ends v e) e ≠ 0) <
      Multigraph.minBalancedCut ends) :
    mod3CutWeight ends χ ω (β + fun e => modQIncSign 3 ends v e) =
      zPow ω (χ v) * mod3CutWeight ends χ ω β := by
  have hδ : (fun e => modQIncSign 3 ends v e) = coboundary ends (Pi.single v 1) := by
    rw [coboundary_single]
    funext e
    rw [mul_one]
  by_cases h1 : ∃ u : V → ZMod 3, 3 * #(univ.filter fun w => u w ≠ 0) < Fintype.card V ∧
      coboundary ends u = β
  · obtain ⟨u, hu, hcu⟩ := h1
    let u' : V → ZMod 3 := u + Pi.single v 1
    have hcu' : coboundary ends u' = β + fun e => modQIncSign 3 ends v e := by
      rw [coboundary_add, hcu, ← hδ]
    have hsupp_sub : (univ.filter fun w => u' w ≠ 0) ⊆ insert v (univ.filter fun w => u w ≠ 0) := by
      intro w hw
      simp only [mem_filter, mem_univ, true_and, u', Pi.add_apply, mem_insert] at hw ⊢
      by_cases hwv : w = v
      · exact Or.inl hwv
      · rw [Pi.single_eq_of_ne hwv, add_zero] at hw
        exact Or.inr hw
    have hcard_le : #(univ.filter fun w => u' w ≠ 0) ≤ #(univ.filter fun w => u w ≠ 0) + 1 :=
      (card_le_card hsupp_sub).trans (card_insert_le _ _)
    have htwo_thirds : 3 * #(univ.filter fun w => u' w ≠ 0) ≤ 2 * Fintype.card V := by omega
    have hcut_lt : #(Multigraph.edgeCut ends (univ.filter fun w => u' w ≠ 0)) <
        Multigraph.minBalancedCut ends :=
      (card_le_card (edgeCut_supp_subset_supp_coboundary ends u')).trans_lt (hcu' ▸ hβ')
    have hu' : 3 * #(univ.filter fun w => u' w ≠ 0) < Fintype.card V :=
      Multigraph.three_mul_card_lt_of_card_edgeCut_lt hcut_lt htwo_thirds
    have h1' : ∃ u : V → ZMod 3, 3 * #(univ.filter fun w => u w ≠ 0) < Fintype.card V ∧
        coboundary ends u = β := ⟨u, hu, hcu⟩
    have h2' : ∃ u : V → ZMod 3, 3 * #(univ.filter fun w => u w ≠ 0) < Fintype.card V ∧
        coboundary ends u = β + fun e => modQIncSign 3 ends v e := ⟨u', hu', hcu'⟩
    simp only [mod3CutWeight, h1', h2', ↓reduceDIte]
    have heq1 : h1'.choose = u :=
      eq_of_coboundary_eq_of_small hG (h1'.choose_spec.2.trans hcu.symm) h1'.choose_spec.1 hu
    have heq2 : h2'.choose = u' :=
      eq_of_coboundary_eq_of_small hG (h2'.choose_spec.2.trans hcu'.symm) h2'.choose_spec.1 hu'
    rw [heq1, heq2, ← zPow_add (by omega) (cubeRoot_pow_three hω)]
    congr 1
    simp only [u', Pi.add_apply, add_mul, sum_add_distrib]
    have hsingle : ∑ w : V, Pi.single (M := fun _ : V => ZMod 3) v (1 : ZMod 3) w * χ w = χ v := by
      rw [sum_eq_single v]
      · simp
      · intro w _ hne; simp [Pi.single_eq_of_ne hne]
      · intro hv; exact absurd (mem_univ v) hv
    rw [hsingle, add_comm]
  · have h2 : ¬ ∃ u' : V → ZMod 3, 3 * #(univ.filter fun w => u' w ≠ 0) < Fintype.card V ∧
        coboundary ends u' = β + fun e => modQIncSign 3 ends v e := by
      rintro ⟨u', hu', hcu'⟩
      let u : V → ZMod 3 := u' + Pi.single v (-1)
      have hcu : coboundary ends u = β := by
        rw [coboundary_add, hcu', coboundary_single]
        funext e
        simp only [Pi.add_apply, mul_neg_one, add_neg_cancel_right]
      have hsupp_sub : (univ.filter fun w => u w ≠ 0) ⊆
          insert v (univ.filter fun w => u' w ≠ 0) := by
        intro w hw
        simp only [mem_filter, mem_univ, true_and, u, Pi.add_apply, mem_insert] at hw ⊢
        by_cases hwv : w = v
        · exact Or.inl hwv
        · rw [Pi.single_eq_of_ne hwv, add_zero] at hw
          exact Or.inr hw
      have hcard_le : #(univ.filter fun w => u w ≠ 0) ≤ #(univ.filter fun w => u' w ≠ 0) + 1 :=
        (card_le_card hsupp_sub).trans (card_insert_le _ _)
      have htwo_thirds : 3 * #(univ.filter fun w => u w ≠ 0) ≤ 2 * Fintype.card V := by omega
      have hcut_lt : #(Multigraph.edgeCut ends (univ.filter fun w => u w ≠ 0)) <
          Multigraph.minBalancedCut ends :=
        (card_le_card (edgeCut_supp_subset_supp_coboundary ends u)).trans_lt (hcu ▸ hβ)
      exact h1 ⟨u, Multigraph.three_mul_card_lt_of_card_edgeCut_lt hcut_lt htwo_thirds, hcu⟩
    simp only [mod3CutWeight, h1, h2, ↓reduceDIte, mul_zero]

private noncomputable def mod3LinForm [Fintype V] [DecidableEq V]
    (ends : E → Sym2 V) (χ : V → ZMod 3) (ω : L) :
    AddMonoidAlgebra L (E → ZMod 3) →ₗ[L] L :=
  (Finsupp.linearCombination L (mod3CutWeight ends χ ω)).comp
    (AddMonoidAlgebra.coeffLinearEquiv L).toLinearMap

private theorem mod3LinForm_single [Fintype V] [DecidableEq V]
    (ends : E → Sym2 V) (χ : V → ZMod 3) (ω : L) (β : E → ZMod 3) (c : L) :
    mod3LinForm ends χ ω (AddMonoidAlgebra.single β c) = c * mod3CutWeight ends χ ω β := by
  simp [mod3LinForm, Finsupp.linearCombination_single, smul_eq_mul]

private theorem mod3LinForm_one [Fintype V] [DecidableEq V] [Finite E]
    {ends : E → Sym2 V} (hG : (Multigraph.toSimpleGraph ends).Connected)
    (χ : V → ZMod 3) (ω : L) : mod3LinForm ends χ ω 1 = 1 := by
  let _ := Fintype.ofFinite E
  rw [AddMonoidAlgebra.one_def, mod3LinForm_single, one_mul, mod3CutWeight_zero hG]

private theorem mod3LinForm_single_mul_sub_eq_zero [Fintype V] [DecidableEq V] [Fintype E]
    {ends : E → Sym2 V} (hG : (Multigraph.toSimpleGraph ends).Connected)
    (hV2 : 2 ≤ Fintype.card V) (χ : V → ZMod 3) {ω : L} (hω : ω ^ 2 + ω + 1 = 0)
    (v : V) (H : AddMonoidAlgebra L (E → ZMod 3))
    (hH : ∀ β ∈ H.coeff.support, #(univ.filter fun e => β e ≠ 0) < Multigraph.minBalancedCut ends ∧
      #(univ.filter fun e => (β + fun e => modQIncSign 3 ends v e) e ≠ 0) <
        Multigraph.minBalancedCut ends) :
    mod3LinForm ends χ ω
      ((AddMonoidAlgebra.single (fun e => modQIncSign 3 ends v e) 1 -
          algebraMap L _ (zPow ω (χ v))) * H) = 0 := by
  rw [sub_mul, map_sub, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, map_smul,
    smul_eq_mul]
  have hH_sum : H = H.coeff.sum fun β c => AddMonoidAlgebra.single β c := by
    apply (AddMonoidAlgebra.coeffEquiv (R := L) (M := E → ZMod 3)).injective
    simp only [AddMonoidAlgebra.coeffEquiv, Equiv.coe_fn_mk, AddMonoidAlgebra.coeff_finsuppSum,
      AddMonoidAlgebra.coeff_single, Finsupp.sum_single]
  have hmul : AddMonoidAlgebra.single (fun e => modQIncSign 3 ends v e) (1 : L) * H =
      H.coeff.sum fun β c => AddMonoidAlgebra.single (β + fun e => modQIncSign 3 ends v e) c := by
    conv_lhs => rw [hH_sum]
    rw [Finsupp.mul_sum]
    refine Finsupp.sum_congr fun β _ => ?_
    rw [AddMonoidAlgebra.single_mul_single, one_mul, add_comm]
  rw [hmul, map_finsuppSum]
  have hR : mod3LinForm ends χ ω H =
      H.coeff.sum fun β c => c * mod3CutWeight ends χ ω β := by
    conv_lhs => rw [hH_sum]
    rw [map_finsuppSum]
    exact Finsupp.sum_congr fun β _ => mod3LinForm_single ends χ ω β _
  rw [hR, Finsupp.mul_sum]
  refine sub_eq_zero.2 (Finsupp.sum_congr fun β hβ => ?_)
  rw [mod3LinForm_single,
    mod3CutWeight_add_incSign hG hV2 χ hω v β (hH β hβ).1 (hH β hβ).2]
  ring

private theorem ns_refutableInDegree_map {σ K L : Type*} [Field K] [Field L] [Fintype σ]
    (ι : K →+* L) {φ : CNF σ} {d : ℕ}
    (h : NS.RefutableInDegree (φ.toBoolPolys K ++ boolAxioms σ K) d) :
    NS.RefutableInDegree (φ.toBoolPolys L ++ boolAxioms σ L) d := by
  obtain ⟨P, hP, hdeg⟩ := h
  rw [NS.degree_le_iff] at hdeg
  have hmap_clause : ∀ c : Clause σ, MvPolynomial.map ι (c.toBoolPoly K) = c.toBoolPoly L := by
    intro c
    induction c with
    | nil => simp
    | cons l c ih =>
      rw [Clause.toBoolPoly_cons, Clause.toBoolPoly_cons, map_mul, ih]
      congr 1
      obtain ⟨v, b⟩ := l
      cases b <;> simp [Literal.truthPoly]
  have hmap_bool : ∀ i : σ, MvPolynomial.map ι (boolAxiom i : MvPolynomial σ K) = boolAxiom i :=
    fun i => by simp [boolAxiom]
  have hlen : (φ.toBoolPolys K ++ boolAxioms σ K).length =
      (φ.toBoolPolys L ++ boolAxioms σ L).length := by
    simp [CNF.toBoolPolys, boolAxioms]
  have hget : ∀ i : Fin (φ.toBoolPolys K ++ boolAxioms σ K).length,
      MvPolynomial.map ι ((φ.toBoolPolys K ++ boolAxioms σ K).get i) =
        (φ.toBoolPolys L ++ boolAxioms σ L).get (i.cast hlen) := by
    intro i
    simp only [List.get_eq_getElem, Fin.val_cast]
    by_cases hi : i.val < (φ.toBoolPolys K).length
    · have hiL : i.val < (φ.toBoolPolys L).length := by simpa [CNF.toBoolPolys] using hi
      rw [List.getElem_append_left hi, List.getElem_append_left hiL]
      simp [CNF.toBoolPolys, hmap_clause]
    · have hiL : ¬ i.val < (φ.toBoolPolys L).length := by simpa [CNF.toBoolPolys] using hi
      rw [List.getElem_append_right (not_lt.1 hi), List.getElem_append_right (not_lt.1 hiL)]
      have hlen1 : (φ.toBoolPolys K).length = (φ.toBoolPolys L).length := by simp [CNF.toBoolPolys]
      simp [boolAxioms, hlen1, hmap_bool]
  let Q : Fin (φ.toBoolPolys L ++ boolAxioms σ L).length → MvPolynomial σ L :=
    fun j => MvPolynomial.map ι (P (j.cast hlen.symm))
  refine ⟨Q, ?_, NS.degree_le_iff.2 fun j hj => ?_⟩
  · change ∑ j, (φ.toBoolPolys L ++ boolAxioms σ L).get j * Q j = 1
    have h1 := congrArg (MvPolynomial.map ι) hP
    rw [map_sum, map_one] at h1
    rw [← h1]
    symm
    refine Fintype.sum_equiv (finCongr hlen) _ _ fun i => ?_
    rw [map_mul, hget i]
    rfl
  · have hPne : P (j.cast hlen.symm) ≠ 0 := fun h0 => hj (by simp [Q, h0])
    have hd1 : ((φ.toBoolPolys L ++ boolAxioms σ L).get j).totalDegree ≤
        ((φ.toBoolPolys K ++ boolAxioms σ K).get (j.cast hlen.symm)).totalDegree := by
      have := hget (j.cast hlen.symm)
      rw [show (j.cast hlen.symm).cast hlen = j from Fin.ext rfl] at this
      rw [← this]
      exact MvPolynomial.totalDegree_map_le ι _
    have hd2 : (Q j).totalDegree ≤ (P (j.cast hlen.symm)).totalDegree :=
      MvPolynomial.totalDegree_map_le ι _
    exact (Nat.add_le_add hd1 hd2).trans (hdeg _ hPne)

/-- **Exact-cut Nullstellensatz degree lower bound for `Mod₃`-Tseitin formulas**: over every field
`K` with `(3 : K) ≠ 0` (including fixed `𝔽₂ = ZMod 2`), on a connected multigraph with at least `2`
vertices and any charge `χ : V → ZMod 3`, every Nullstellensatz refutation of
`CNF.mod3TseitinFormula ends χ` with Boolean axioms has degree at least
`Multigraph.minBalancedCut ends`. -/
theorem Tseitin.minBalancedCut_le_of_mod3Tseitin_ns_refutableInDegree
    {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {ends : E → Sym2 V} (hG : (Multigraph.toSimpleGraph ends).Connected)
    (hV2 : 2 ≤ Fintype.card V) {χ : V → ZMod 3}
    {K : Type u} [Field K] (h3 : (3 : K) ≠ 0) {d : ℕ}
    (h : NS.RefutableInDegree
      ((CNF.mod3TseitinFormula ends χ).toBoolPolys K ++ boolAxioms (E × Fin 2) K) d) :
    Multigraph.minBalancedCut ends ≤ d := by
  by_contra hlt
  have hd_lt : d < Multigraph.minBalancedCut ends := not_le.1 hlt
  obtain ⟨L, _, ι, ω, hω, h3L⟩ := exists_cubeRoot_extension K h3
  obtain ⟨P, hP, hdeg⟩ := ns_refutableInDegree_map ι h
  rw [NS.degree_le_iff] at hdeg
  have h1 : mod3LinForm ends χ ω (mod3AlgHom ω 1) = 1 := by
    rw [map_one]
    exact mod3LinForm_one hG χ ω
  have h0 : mod3LinForm ends χ ω (mod3AlgHom ω 1) = 0 := by
    rw [← hP, map_sum, map_sum]
    refine sum_eq_zero fun i _ => ?_
    by_cases hPi : P i = 0
    · rw [hPi, mul_zero, map_zero, map_zero]
    · have hdi := hdeg i hPi
      have hmem := List.get_mem ((CNF.mod3TseitinFormula ends χ).toBoolPolys L ++
        boolAxioms (E × Fin 2) L) i
      rw [List.mem_append] at hmem
      rcases hmem with hcl_mem | hbool_mem
      · obtain ⟨cl, hcl, hcl_eq⟩ := List.mem_map.1 hcl_mem
        rw [← hcl_eq] at hdi ⊢
        rw [CNF.mod3TseitinFormula, List.mem_append] at hcl
        rcases hcl with hedge | hvert
        · obtain ⟨e, -, rfl⟩ := List.mem_map.1 hedge
          have hzero : mod3AlgHom ω ((edgeExclClause e).toBoolPoly L) = 0 := by
            rw [edgeExclClause, Clause.toBoolPoly_exclude]
            have hne : ((e, 0) : E × Fin 2) ≠ (e, 1) := fun h => by
              have h01 : (0 : Fin 2) = 1 := congrArg Prod.snd h
              exact absurd h01 (by decide)
            rw [prod_pair hne]
            simp only [↓reduceIte, map_mul, mod3AlgHom, aeval_X, Fin.one_eq_zero_iff,
              OfNat.ofNat_ne_one]
            exact imgBit0_mul_imgBit1 hω e
          rw [map_mul, hzero, zero_mul, map_zero]
        · obtain ⟨v, -, hclv⟩ := List.mem_flatMap.1 hvert
          obtain ⟨b, hb_mem, rfl⟩ := List.mem_map.1 hclv
          have hsum_ne : ∑ e : Multigraph.incidence ends v,
              modQIncSign 3 ends v e.val * b e ≠ χ v :=
            (mem_filter.1 (mem_toList.1 hb_mem)).2
          let s_b : ZMod 3 := ∑ e : Multigraph.incidence ends v, modQIncSign 3 ends v e.val * b e
          have hdiff_ne : zPow ω s_b - zPow ω (χ v) ≠ 0 :=
            sub_ne_zero.2 fun heq => hsum_ne (zPow_injective hω h3L heq)
          let cl₀ := Clause.exclude (Multigraph.incidence ends v ×ˢ (univ : Finset (Fin 2)))
            (mod3Assign fun e => if h : e ∈ Multigraph.incidence ends v then b ⟨e, h⟩ else 0)
          have hdeg_cl : (cl₀.toBoolPoly L).totalDegree = 2 * #(Multigraph.incidence ends v) := by
            rw [Clause.totalDegree_toBoolPoly_exclude, card_product, card_univ, Fintype.card_fin,
              mul_comm]
          have hP_deg : (P i).totalDegree + #(Multigraph.incidence ends v) ≤ d := by
            change (cl₀.toBoolPoly L).totalDegree + (P i).totalDegree ≤ d at hdi
            rw [hdeg_cl] at hdi
            omega
          let H : AddMonoidAlgebra L (E → ZMod 3) :=
            (zPow ω s_b - zPow ω (χ v))⁻¹ • (mod3AlgHom ω (cl₀.toBoolPoly L) * mod3AlgHom ω (P i))
          have hfac : mod3AlgHom ω (cl₀.toBoolPoly L * P i) =
              (AddMonoidAlgebra.single (fun e => modQIncSign 3 ends v e) 1 -
                algebraMap L _ (zPow ω (χ v))) * H := by
            rw [map_mul, mul_smul_comm, ← mul_assoc, sub_mul,
              mod3AlgHom_vertexClause_mul hω h3L ends v b,
              Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, ← sub_smul,
              smul_mul_assoc, smul_smul, inv_mul_cancel₀ hdiff_ne, one_smul]
          rw [hfac]
          refine mod3LinForm_single_mul_sub_eq_zero hG hV2 χ hω v H fun β hβ => ?_
          rw [AddMonoidAlgebra.coeff_smul] at hβ
          have hβ' := Finsupp.support_smul hβ
          obtain ⟨γ₁, hγ₁, γ₂, hγ₂, rfl⟩ := exists_add_of_mem_support_coeff_mul hβ'
          have hsub1 : (univ.filter fun e => γ₁ e ≠ 0) ⊆ Multigraph.incidence ends v :=
            supp_subset_of_mem_support_exclude ω _ _ γ₁ hγ₁
          have hcard2 : #(univ.filter fun e => γ₂ e ≠ 0) ≤ (P i).totalDegree :=
            supp_card_of_mem_support_mod3AlgHom ω (P i) γ₂ hγ₂
          have hcard_union : #(Multigraph.incidence ends v ∪ (univ.filter fun e => γ₂ e ≠ 0)) ≤ d :=
            (card_union_le _ _).trans (by omega)
          have hsub_a : (univ.filter fun e => (γ₁ + γ₂) e ≠ 0) ⊆
              Multigraph.incidence ends v ∪ (univ.filter fun e => γ₂ e ≠ 0) := by
            intro e he
            simp only [mem_filter, mem_univ, true_and, Pi.add_apply, mem_union] at he ⊢
            by_cases h1 : γ₁ e ≠ 0
            · exact Or.inl (hsub1 (mem_filter.2 ⟨mem_univ e, h1⟩))
            · rw [not_not] at h1
              rw [h1, zero_add] at he
              exact Or.inr he
          have hsub_b : (univ.filter fun e => (γ₁ + γ₂ + fun e => modQIncSign 3 ends v e) e ≠ 0) ⊆
              Multigraph.incidence ends v ∪ (univ.filter fun e => γ₂ e ≠ 0) := by
            intro e he
            simp only [mem_filter, mem_univ, true_and, Pi.add_apply, mem_union] at he ⊢
            by_cases hinc : e ∈ Multigraph.incidence ends v
            · exact Or.inl hinc
            · have hz1 : γ₁ e = 0 :=
                Classical.byContradiction fun h => hinc (hsub1 (mem_filter.2 ⟨mem_univ e, h⟩))
              have hz3 : modQIncSign 3 ends v e = 0 :=
                Classical.byContradiction fun h =>
                  hinc ((modQIncSign_ne_zero_iff (by omega) ends v e).1 h)
              rw [hz1, zero_add, hz3, add_zero] at he
              exact Or.inr he
          exact ⟨(card_le_card hsub_a).trans_lt (hcard_union.trans_lt hd_lt),
            (card_le_card hsub_b).trans_lt (hcard_union.trans_lt hd_lt)⟩
      · obtain ⟨⟨e, j⟩, hbeq⟩ := mem_boolAxioms.1 hbool_mem
        rw [← hbeq, map_mul]
        have hzero : mod3AlgHom ω (boolAxiom (e, j) : MvPolynomial (E × Fin 2) L) = 0 := by
          rw [boolAxiom, map_sub, map_pow]
          fin_cases j
          · simp only [Fin.zero_eta, mod3AlgHom, aeval_X, ↓reduceIte]
            exact imgBit0_idemp hω h3L e
          · simp only [Fin.mk_one, mod3AlgHom, aeval_X, Fin.one_eq_zero_iff]
            exact imgBit1_idemp hω h3L e
        rw [hzero, zero_mul, map_zero]
  exact zero_ne_one (h0.symm.trans h1)

end DegreeLowerBound

/-! ### 4. Universal linear-size constant-width CNF hard over every field -/

section UniversalCNF

universe u

private theorem nodup_vars_of_mem_tseitinFormula {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] {ends : E → Sym2 V} {χ : V → Bool}
    {c : Clause E} (hc : c ∈ CNF.tseitinFormula ends χ) : (c.map Prod.fst).Nodup := by
  obtain ⟨v, hv⟩ := CNF.mem_tseitinFormula.1 hc
  obtain ⟨A, -, rfl⟩ := List.mem_map.1 hv
  exact nodup_vars_exclude _ _

private theorem totalDegree_aeval_const_or_X_le {α β R : Type*} [CommSemiring R]
    (g : α → MvPolynomial β R) (hg : ∀ a, (g a).totalDegree ≤ 1) (p : MvPolynomial α R) :
    (MvPolynomial.aeval g p).totalDegree ≤ p.totalDegree := by
  have heq : MvPolynomial.aeval g p =
      ∑ m ∈ p.support, MvPolynomial.aeval g (monomial m (p.coeff m)) := by
    conv_lhs => rw [p.as_sum, map_sum]
  rw [heq]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
  rw [aeval_monomial, algebraMap_eq]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine ((totalDegree_finsetProd _ _).trans ?_).trans (le_totalDegree hm)
  calc
    ∑ a ∈ m.support, (g a ^ m a).totalDegree
        ≤ ∑ a ∈ m.support, m a * (g a).totalDegree :=
          sum_le_sum fun a _ => totalDegree_pow _ _
    _ ≤ ∑ a ∈ m.support, m a := sum_le_sum fun a _ => by
          simpa only [mul_one] using Nat.mul_le_mul_left (m a) (hg a)
    _ = m.degree := rfl

private theorem card_le_two_mul_card_edges_of_connected {V E : Type*} [Fintype V]
    [Fintype E] {ends : E → Sym2 V}
    (hG : (Multigraph.toSimpleGraph ends).Connected) (hV2 : 2 ≤ Fintype.card V) :
    Fintype.card V ≤ 2 * Fintype.card E := by
  classical
  have h1 : ∀ v : V, 1 ≤ #(Multigraph.incidence ends v) := fun v => by
    have hne : ({v} : Finset V) ≠ univ := fun h => by
      have := congrArg Finset.card h
      simp only [card_singleton, card_univ] at this
      omega
    obtain ⟨e, he⟩ := ((Multigraph.connected_toSimpleGraph_iff ends).1 hG).2 {v}
      (singleton_nonempty v) hne
    rw [Multigraph.edgeCut_singleton] at he
    exact card_pos.2 ⟨e, he⟩
  have hsum_le : ∑ v : V, #(Multigraph.incidence ends v) ≤ 2 * Fintype.card E := by
    calc
      ∑ v : V, #(Multigraph.incidence ends v)
          = ∑ v : V, ∑ e : E, if e ∈ Multigraph.incidence ends v then 1 else 0 :=
            sum_congr rfl fun v _ => by
              simp only [sum_boole, Nat.cast_id, filter_mem_eq_inter, univ_inter]
      _ = ∑ e : E, ∑ v : V, if e ∈ Multigraph.incidence ends v then 1 else 0 := sum_comm
      _ ≤ ∑ _e : E, 2 := sum_le_sum fun e _ => by
            have hs := modQEndpointPair_spec ends e
            have hsub : ({v : V | e ∈ Multigraph.incidence ends v} : Finset V) ⊆
                {(modQEndpointPair ends e).1, (modQEndpointPair ends e).2} := by
              intro v hv
              rw [mem_filter, Multigraph.mem_incidence_of_ends_eq hs] at hv
              simp only [mem_insert, mem_singleton]
              exact hv.2.1
            have hcard_f : #(univ.filter fun v : V => e ∈ Multigraph.incidence ends v) ≤ 2 :=
              (card_le_card hsub).trans card_le_two
            simpa only [sum_boole, Nat.cast_id] using hcard_f
      _ = 2 * Fintype.card E := by simp [mul_comm]
  calc
    Fintype.card V = ∑ _v : V, 1 := by simp
    _ ≤ ∑ v : V, #(Multigraph.incidence ends v) := sum_le_sum fun v _ => h1 v
    _ ≤ 2 * Fintype.card E := hsum_le

private theorem ns_refutableInDegree_rename {α β K : Type*} [Field K] [Fintype α] [Fintype β]
    (e : α ≃ β) {φ : CNF α} {d : ℕ}
    (h : NS.RefutableInDegree
      (CNF.toBoolPolys K (φ.map fun c => c.map fun l => (e l.1, l.2)) ++ boolAxioms β K) d) :
    NS.RefutableInDegree (φ.toBoolPolys K ++ boolAxioms α K) d := by
  let σ : MvPolynomial β K →ₐ[K] MvPolynomial α K := MvPolynomial.aeval (fun b => X (e.symm b))
  have hdeg_σ : ∀ p : MvPolynomial β K, (σ p).totalDegree ≤ p.totalDegree :=
    totalDegree_aeval_const_or_X_le _ (fun b => MvPolynomial.totalDegree_X_le _)
  obtain ⟨P, hP, hdeg⟩ := h
  rw [NS.degree_le_iff] at hdeg
  have hcl : ∀ c : Clause α,
      σ (Clause.toBoolPoly K (c.map fun l => (e l.1, l.2))) = c.toBoolPoly K := by
    intro c
    induction c with
    | nil => simp
    | cons l c ih =>
      rw [List.map_cons, Clause.toBoolPoly_cons, Clause.toBoolPoly_cons, map_mul, ih]
      congr 1
      obtain ⟨v, b⟩ := l
      cases b <;> simp [Literal.truthPoly, σ]
  let L₀ := CNF.toBoolPolys K (φ.map fun c => c.map fun l => (e l.1, l.2)) ++ boolAxioms β K
  have hmem : ∀ i ∈ (univ : Finset (Fin L₀.length)),
      σ (L₀.get i) ∈ φ.toBoolPolys K ++ boolAxioms α K := by
    intro i _
    have hm := List.get_mem L₀ i
    rw [List.mem_append] at hm ⊢
    rcases hm with hc | hb
    · obtain ⟨c', hc', hc'eq⟩ := List.mem_map.1 hc
      rw [← hc'eq]
      obtain ⟨c, hc0, rfl⟩ := List.mem_map.1 hc'
      rw [hcl c]
      exact Or.inl (List.mem_map.2 ⟨c, hc0, rfl⟩)
    · obtain ⟨b, hbeq⟩ := mem_boolAxioms.1 hb
      rw [← hbeq]
      have : σ (boolAxiom b) = boolAxiom (e.symm b) := by simp [boolAxiom, σ]
      rw [this]
      exact Or.inr (boolAxiom_mem_boolAxioms _)
  obtain ⟨Q, hQ, hQd⟩ := NS.exists_isProof_of_sum univ
    (fun i : Fin L₀.length => σ (L₀.get i)) (fun i => σ (P i)) hmem fun i _ hne => by
      have hPne : P i ≠ 0 := fun h0 => hne (by rw [h0, map_zero])
      exact (Nat.add_le_add (hdeg_σ _) (hdeg_σ _)).trans (hdeg i hPne)
  have h1 := congrArg σ hP
  rw [map_sum, map_one] at h1
  simp only [map_mul] at h1
  exact ⟨Q, hQ.trans h1, hQd⟩

private def selectorCNF {α β : Type*} (φ₁ : CNF α) (φ₂ : CNF β) : CNF ((α ⊕ β) ⊕ Unit) :=
  (φ₁.map fun c => (Sum.inr (), true) :: c.map fun l => (Sum.inl (Sum.inl l.1), l.2)) ++
  (φ₂.map fun c => (Sum.inr (), false) :: c.map fun l => (Sum.inl (Sum.inr l.1), l.2))

private theorem ns_refutableInDegree_selector_left {α β K : Type*} [Field K]
    [Fintype α] [Fintype β] {φ₁ : CNF α} {φ₂ : CNF β} {d : ℕ}
    (h : NS.RefutableInDegree
      ((selectorCNF φ₁ φ₂).toBoolPolys K ++ boolAxioms ((α ⊕ β) ⊕ Unit) K) d) :
    NS.RefutableInDegree (φ₁.toBoolPolys K ++ boolAxioms α K) d := by
  classical
  let g : (α ⊕ β) ⊕ Unit → MvPolynomial α K :=
    Sum.elim (Sum.elim X (fun _ => 0)) (fun _ => 0)
  let σ : MvPolynomial ((α ⊕ β) ⊕ Unit) K →ₐ[K] MvPolynomial α K := MvPolynomial.aeval g
  have hdeg_σ : ∀ p, (σ p).totalDegree ≤ p.totalDegree :=
    totalDegree_aeval_const_or_X_le g fun u => by
      rcases u with (a | b) | ⟨⟩
      · exact MvPolynomial.totalDegree_X_le a
      · simp [g]
      · simp [g]
  have hcl1 : ∀ c : Clause α,
      σ (Clause.toBoolPoly K ((Sum.inr (), true) :: c.map fun l =>
          (Sum.inl (Sum.inl l.1), l.2))) = c.toBoolPoly K := by
    intro c
    rw [Clause.toBoolPoly_cons, map_mul]
    have hsel : σ (1 - Literal.truthPoly K (Sum.inr (), true)) = 1 := by
      simp [Literal.truthPoly, σ, g]
    rw [hsel, one_mul]
    induction c with
    | nil => simp
    | cons l c ih =>
      rw [List.map_cons, Clause.toBoolPoly_cons, Clause.toBoolPoly_cons, map_mul, ih]
      congr 1
      obtain ⟨v, b⟩ := l
      cases b <;> simp [Literal.truthPoly, σ, g]
  have hcl2 : ∀ c : Clause β,
      σ (Clause.toBoolPoly K ((Sum.inr (), false) :: c.map fun l =>
          (Sum.inl (Sum.inr l.1), l.2))) = 0 := by
    intro c
    rw [Clause.toBoolPoly_cons, map_mul]
    have hsel : σ (1 - Literal.truthPoly K (Sum.inr (), false)) = 0 := by
      simp [Literal.truthPoly, σ, g]
    rw [hsel, zero_mul]
  obtain ⟨P, hP, hdeg⟩ := h
  rw [NS.degree_le_iff] at hdeg
  let L₀ := (selectorCNF φ₁ φ₂).toBoolPolys K ++ boolAxioms ((α ⊕ β) ⊕ Unit) K
  let active := (univ : Finset (Fin L₀.length)).filter fun i => σ (L₀.get i) ≠ 0
  have hmem : ∀ i ∈ active, σ (L₀.get i) ∈ φ₁.toBoolPolys K ++ boolAxioms α K := by
    intro i hi
    have hne : σ (L₀.get i) ≠ 0 := (mem_filter.1 hi).2
    have hm := List.get_mem L₀ i
    rw [List.mem_append] at hm ⊢
    rcases hm with hc | hb
    · obtain ⟨c', hc', hc'eq⟩ := List.mem_map.1 hc
      rw [← hc'eq] at hne ⊢
      rw [selectorCNF, List.mem_append] at hc'
      rcases hc' with h1 | h2
      · obtain ⟨c, hc0, rfl⟩ := List.mem_map.1 h1
        rw [hcl1 c]
        exact Or.inl (List.mem_map.2 ⟨c, hc0, rfl⟩)
      · obtain ⟨c, -, rfl⟩ := List.mem_map.1 h2
        exact absurd (hcl2 c) hne
    · obtain ⟨u, hueq⟩ := mem_boolAxioms.1 hb
      rw [← hueq] at hne ⊢
      rcases u with (a | b) | ⟨⟩
      · have : σ (boolAxiom (Sum.inl (Sum.inl a))) = boolAxiom a := by simp [boolAxiom, σ, g]
        rw [this]
        exact Or.inr (boolAxiom_mem_boolAxioms a)
      · exact absurd (by simp [boolAxiom, σ, g]) hne
      · exact absurd (by simp [boolAxiom, σ, g]) hne
  obtain ⟨Q, hQ, hQd⟩ := NS.exists_isProof_of_sum active (fun i => σ (L₀.get i)) (fun i => σ (P i))
    hmem fun i _ hne => by
      have hPne : P i ≠ 0 := fun h0 => hne (by rw [h0, map_zero])
      exact (Nat.add_le_add (hdeg_σ _) (hdeg_σ _)).trans (hdeg i hPne)
  have h1 := congrArg σ hP
  rw [map_sum, map_one] at h1
  simp only [map_mul] at h1
  have hsub : ∑ i ∈ active, σ (L₀.get i) * σ (P i) = ∑ i, σ (L₀.get i) * σ (P i) :=
    sum_subset (filter_subset _ _) fun i _ hi => by
      have hz : σ (L₀.get i) = 0 := Classical.byContradiction fun hne =>
        hi (mem_filter.2 ⟨mem_univ i, hne⟩)
      rw [hz, zero_mul]
  exact ⟨Q, hQ.trans (hsub.trans h1), hQd⟩

private theorem ns_refutableInDegree_selector_right {α β K : Type*} [Field K]
    [Fintype α] [Fintype β] {φ₁ : CNF α} {φ₂ : CNF β} {d : ℕ}
    (h : NS.RefutableInDegree
      ((selectorCNF φ₁ φ₂).toBoolPolys K ++ boolAxioms ((α ⊕ β) ⊕ Unit) K) d) :
    NS.RefutableInDegree (φ₂.toBoolPolys K ++ boolAxioms β K) d := by
  classical
  let g : (α ⊕ β) ⊕ Unit → MvPolynomial β K :=
    Sum.elim (Sum.elim (fun _ => 0) X) (fun _ => 1)
  let σ : MvPolynomial ((α ⊕ β) ⊕ Unit) K →ₐ[K] MvPolynomial β K := MvPolynomial.aeval g
  have hdeg_σ : ∀ p, (σ p).totalDegree ≤ p.totalDegree :=
    totalDegree_aeval_const_or_X_le g fun u => by
      rcases u with (a | b) | ⟨⟩
      · simp [g]
      · exact MvPolynomial.totalDegree_X_le b
      · simp [g]
  have hcl1 : ∀ c : Clause α,
      σ (Clause.toBoolPoly K ((Sum.inr (), true) :: c.map fun l =>
          (Sum.inl (Sum.inl l.1), l.2))) = 0 := by
    intro c
    rw [Clause.toBoolPoly_cons, map_mul]
    have hsel : σ (1 - Literal.truthPoly K (Sum.inr (), true)) = 0 := by
      simp [Literal.truthPoly, σ, g]
    rw [hsel, zero_mul]
  have hcl2 : ∀ c : Clause β,
      σ (Clause.toBoolPoly K ((Sum.inr (), false) :: c.map fun l =>
          (Sum.inl (Sum.inr l.1), l.2))) = c.toBoolPoly K := by
    intro c
    rw [Clause.toBoolPoly_cons, map_mul]
    have hsel : σ (1 - Literal.truthPoly K (Sum.inr (), false)) = 1 := by
      simp [Literal.truthPoly, σ, g]
    rw [hsel, one_mul]
    induction c with
    | nil => simp
    | cons l c ih =>
      rw [List.map_cons, Clause.toBoolPoly_cons, Clause.toBoolPoly_cons, map_mul, ih]
      congr 1
      obtain ⟨v, b⟩ := l
      cases b <;> simp [Literal.truthPoly, σ, g]
  obtain ⟨P, hP, hdeg⟩ := h
  rw [NS.degree_le_iff] at hdeg
  let L₀ := (selectorCNF φ₁ φ₂).toBoolPolys K ++ boolAxioms ((α ⊕ β) ⊕ Unit) K
  let active := (univ : Finset (Fin L₀.length)).filter fun i => σ (L₀.get i) ≠ 0
  have hmem : ∀ i ∈ active, σ (L₀.get i) ∈ φ₂.toBoolPolys K ++ boolAxioms β K := by
    intro i hi
    have hne : σ (L₀.get i) ≠ 0 := (mem_filter.1 hi).2
    have hm := List.get_mem L₀ i
    rw [List.mem_append] at hm ⊢
    rcases hm with hc | hb
    · obtain ⟨c', hc', hc'eq⟩ := List.mem_map.1 hc
      rw [← hc'eq] at hne ⊢
      rw [selectorCNF, List.mem_append] at hc'
      rcases hc' with h1 | h2
      · obtain ⟨c, -, rfl⟩ := List.mem_map.1 h1
        exact absurd (hcl1 c) hne
      · obtain ⟨c, hc0, rfl⟩ := List.mem_map.1 h2
        rw [hcl2 c]
        exact Or.inl (List.mem_map.2 ⟨c, hc0, rfl⟩)
    · obtain ⟨u, hueq⟩ := mem_boolAxioms.1 hb
      rw [← hueq] at hne ⊢
      rcases u with (a | b) | ⟨⟩
      · exact absurd (by simp [boolAxiom, σ, g]) hne
      · have : σ (boolAxiom (Sum.inl (Sum.inr b))) = boolAxiom b := by simp [boolAxiom, σ, g]
        rw [this]
        exact Or.inr (boolAxiom_mem_boolAxioms b)
      · exact absurd (by simp [boolAxiom, σ, g]) hne
  obtain ⟨Q, hQ, hQd⟩ := NS.exists_isProof_of_sum active (fun i => σ (L₀.get i)) (fun i => σ (P i))
    hmem fun i _ hne => by
      have hPne : P i ≠ 0 := fun h0 => hne (by rw [h0, map_zero])
      exact (Nat.add_le_add (hdeg_σ _) (hdeg_σ _)).trans (hdeg i hPne)
  have h1 := congrArg σ hP
  rw [map_sum, map_one] at h1
  simp only [map_mul] at h1
  have hsub : ∑ i ∈ active, σ (L₀.get i) * σ (P i) = ∑ i, σ (L₀.get i) * σ (P i) :=
    sum_subset (filter_subset _ _) fun i _ hi => by
      have hz : σ (L₀.get i) = 0 := Classical.byContradiction fun hne =>
        hi (mem_filter.2 ⟨mem_univ i, hne⟩)
      rw [hz, zero_mul]
  exact ⟨Q, hQ.trans (hsub.trans h1), hQd⟩

/-- **Field-independent linear-size constant-width CNFs requiring linear Nullstellensatz degree
over every field `K : Type u`** (including fixed `𝔽₂ = ZMod 2`, `𝔽₃ = ZMod 3`, and `ℚ`): for
every `n ≥ 2`, there exist `m` (`n ≤ m ≤ 360 * n + 1`) and an unsatisfiable formula
`φ : CNF (Fin m)` with at most `(2 ^ 120 + 3 ^ 120 + 120) * m` clauses, each of length at most
`241` with pairwise distinct variables, such that over **every** field `K : Type u`, every
Nullstellensatz refutation of `φ.toBoolPolys K ++ boolAxioms (Fin m) K` has degree `d` satisfying
`m ≤ 12996000 * d`. -/
theorem CNF.exists_forall_univ_ns_refutableInDegree_le :
    ∀ n ≥ 2, ∃ m, n ≤ m ∧ m ≤ 360 * n + 1 ∧ ∃ φ : CNF (Fin m),
      φ.length ≤ (2 ^ 120 + 3 ^ 120 + 120) * m ∧
      (∀ c ∈ φ, c.length ≤ 241 ∧ (c.map Prod.fst).Nodup) ∧
      ¬ φ.Satisfiable ∧
      ∀ (K : Type u) [Field K] (d : ℕ),
        NS.RefutableInDegree (φ.toBoolPolys K ++ boolAxioms (Fin m) K) d →
        m ≤ 12996000 * d := by
  intro n hn
  have : NeZero n := ⟨by omega⟩
  obtain ⟨m₁, hm₁, ends, hdeg, hG, he⟩ := Multigraph.exists_expander n hn
  have hn_le_2m1 : n ≤ 2 * m₁ := by
    simpa only [Fintype.card_fin] using
      card_le_two_mul_card_edges_of_connected hG (by simpa using hn)
  let χ₁ : Fin n → Bool := fun v => decide (v = 0)
  let χ₂ : Fin n → ZMod 3 := fun v => if v = 0 then 1 else 0
  let φ₁ : CNF (Fin m₁) := CNF.tseitinFormula ends χ₁
  let φ₂ : CNF (Fin m₁ × Fin 2) := CNF.mod3TseitinFormula ends χ₂
  let raw : CNF ((Fin m₁ ⊕ (Fin m₁ × Fin 2)) ⊕ Unit) := selectorCNF φ₁ φ₂
  let m : ℕ := Fintype.card ((Fin m₁ ⊕ (Fin m₁ × Fin 2)) ⊕ Unit)
  have hm_eq : m = 3 * m₁ + 1 := by
    simp only [m, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
    omega
  let e : ((Fin m₁ ⊕ (Fin m₁ × Fin 2)) ⊕ Unit) ≃ Fin m := Fintype.equivFin _
  let φ : CNF (Fin m) := raw.map fun c => c.map fun l => (e l.1, l.2)
  refine ⟨m, by omega, by omega, φ, ?_, ?_, ?_, ?_⟩
  · have hlen1 : φ₁.length ≤ n * 2 ^ 120 := by
      simpa only [Fintype.card_fin] using CNF.length_tseitinFormula_le (χ := χ₁) hdeg
    have hlen2 : φ₂.length ≤ m₁ + n * 3 ^ 120 := by
      simpa only [Fintype.card_fin] using CNF.length_mod3TseitinFormula_le (χ := χ₂) hdeg
    have hraw : raw.length = φ₁.length + φ₂.length := by
      simp [raw, selectorCNF]
    rw [show φ.length = raw.length from List.length_map _, hraw]
    calc
      φ₁.length + φ₂.length ≤ n * 2 ^ 120 + (120 * n + n * 3 ^ 120) := by omega
      _ = (2 ^ 120 + 3 ^ 120 + 120) * n := by ring
      _ ≤ (2 ^ 120 + 3 ^ 120 + 120) * m := Nat.mul_le_mul_left _ (by omega)
  · intro c hc
    obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.1 hc
    rw [List.length_map, List.map_map]
    have hmap_eq : (Prod.fst ∘ fun l : Literal _ => (e l.1, l.2)) = e ∘ Prod.fst := rfl
    rw [hmap_eq, ← List.map_map, List.nodup_map_iff e.injective]
    dsimp only [raw, selectorCNF] at hc₀
    rw [List.mem_append] at hc₀
    rcases hc₀ with h1 | h2
    · obtain ⟨c₁, hc₁, rfl⟩ := List.mem_map.1 h1
      have hl1 := CNF.length_le_of_mem_tseitinFormula hdeg hc₁
      have hnd1 := nodup_vars_of_mem_tseitinFormula hc₁
      refine ⟨by simp; omega, ?_⟩
      rw [List.map_cons, List.nodup_cons]
      refine ⟨fun hm => ?_, ?_⟩
      · simp only [List.map_map, List.mem_map] at hm
        obtain ⟨l, -, hcontra⟩ := hm
        cases hcontra
      · rw [List.map_map]
        have hinj : Function.Injective (fun a : Fin m₁ =>
            (Sum.inl (Sum.inl a) : (Fin m₁ ⊕ (Fin m₁ × Fin 2)) ⊕ Unit)) :=
          Sum.inl_injective.comp Sum.inl_injective
        have hcomp : (Prod.fst ∘ fun l : Literal (Fin m₁) =>
            ((Sum.inl (Sum.inl l.1) : (Fin m₁ ⊕ (Fin m₁ × Fin 2)) ⊕ Unit), l.2)) =
            (fun a => Sum.inl (Sum.inl a)) ∘ Prod.fst := rfl
        rw [hcomp, ← List.map_map]
        exact (List.nodup_map_iff hinj).2 hnd1
    · obtain ⟨c₂, hc₂, rfl⟩ := List.mem_map.1 h2
      have hl2 := CNF.length_le_of_mem_mod3TseitinFormula (by omega) hdeg hc₂
      have hnd2 := CNF.nodup_vars_of_mem_mod3TseitinFormula hc₂
      refine ⟨by simp; omega, ?_⟩
      rw [List.map_cons, List.nodup_cons]
      refine ⟨fun hm => ?_, ?_⟩
      · simp only [List.map_map, List.mem_map] at hm
        obtain ⟨l, -, hcontra⟩ := hm
        cases hcontra
      · rw [List.map_map]
        have hinj : Function.Injective (fun a : Fin m₁ × Fin 2 =>
            (Sum.inl (Sum.inr a) : (Fin m₁ ⊕ (Fin m₁ × Fin 2)) ⊕ Unit)) :=
          Sum.inl_injective.comp Sum.inr_injective
        have hcomp : (Prod.fst ∘ fun l : Literal (Fin m₁ × Fin 2) =>
            ((Sum.inl (Sum.inr l.1) : (Fin m₁ ⊕ (Fin m₁ × Fin 2)) ⊕ Unit), l.2)) =
            (fun a => Sum.inl (Sum.inr a)) ∘ Prod.fst := rfl
        rw [hcomp, ← List.map_map]
        exact (List.nodup_map_iff hinj).2 hnd2
  · rintro ⟨σ, hσ⟩
    rw [CNF.eval_eq_true_iff] at hσ
    cases hsel : σ (e (Sum.inr ())) with
    | false =>
      apply CNF.not_satisfiable_tseitinFormula (ends := ends) (χ := χ₁)
      · simp [χ₁, parityOn, filter_eq']
      · refine ⟨fun i => σ (e (Sum.inl (Sum.inl i))), (CNF.eval_eq_true_iff _ _).2 fun c₁ hc₁ => ?_⟩
        have hmem : (((Sum.inr (), true) :: c₁.map fun l =>
            (Sum.inl (Sum.inl l.1), l.2)).map fun l => (e l.1, l.2)) ∈ φ :=
          List.mem_map.2 ⟨_, List.mem_append_left _ (List.mem_map.2 ⟨c₁, hc₁, rfl⟩), rfl⟩
        have hev := (Clause.eval_eq_true_iff _ _).1 (hσ _ hmem)
        obtain ⟨l', hl', hl'e⟩ := hev
        rw [List.map_cons, List.mem_cons] at hl'
        rcases hl' with rfl | hl'
        · simp [hsel] at hl'e
        · obtain ⟨l₀, hl₀, rfl⟩ := List.mem_map.1 hl'
          obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hl₀
          exact (Clause.eval_eq_true_iff _ _).2 ⟨l, hl, hl'e⟩
    | true =>
      apply CNF.not_satisfiable_mod3TseitinFormula (ends := ends) (χ := χ₂)
      · have : ∑ v : Fin n, χ₂ v = 1 := by simp [χ₂]
        rw [this]
        decide
      · refine ⟨fun i => σ (e (Sum.inl (Sum.inr i))), (CNF.eval_eq_true_iff _ _).2 fun c₂ hc₂ => ?_⟩
        have hmem : (((Sum.inr (), false) :: c₂.map fun l =>
            (Sum.inl (Sum.inr l.1), l.2)).map fun l => (e l.1, l.2)) ∈ φ :=
          List.mem_map.2 ⟨_, List.mem_append_right _ (List.mem_map.2 ⟨c₂, hc₂, rfl⟩), rfl⟩
        have hev := (Clause.eval_eq_true_iff _ _).1 (hσ _ hmem)
        obtain ⟨l', hl', hl'e⟩ := hev
        rw [List.map_cons, List.mem_cons] at hl'
        rcases hl' with rfl | hl'
        · simp [hsel] at hl'e
        · obtain ⟨l₀, hl₀, rfl⟩ := List.mem_map.1 hl'
          obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hl₀
          exact (Clause.eval_eq_true_iff _ _).2 ⟨l, hl, hl'e⟩
  · intro K _ d hns
    have hraw := ns_refutableInDegree_rename e hns
    have hnd : n ≤ 36000 * d := by
      by_cases h2 : (2 : K) ≠ 0
      · have h1 := ns_refutableInDegree_selector_left hraw
        have hcut : (Multigraph.minBalancedCut ends : ℝ) ≤ 2 * d := by
          exact_mod_cast Tseitin.minBalancedCut_le_two_mul_of_ns_refutableInDegree h2 hG h1
        have : (n : ℝ) ≤ 36000 * d := by linarith
        exact_mod_cast this
      · have h3 : (3 : K) ≠ 0 := by
          intro h3z
          have h2z : (2 : K) = 0 := not_not.1 h2
          exact one_ne_zero (by linear_combination h3z - h2z : (1 : K) = 0)
        have h2ns := ns_refutableInDegree_selector_right hraw
        have hcut : (Multigraph.minBalancedCut ends : ℝ) ≤ d := by
          exact_mod_cast Tseitin.minBalancedCut_le_of_mod3Tseitin_ns_refutableInDegree hG
            (by simpa using hn) h3 h2ns
        have : (n : ℝ) ≤ 18000 * d := by linarith
        have : n ≤ 18000 * d := by exact_mod_cast this
        omega
    omega

end UniversalCNF

end Cslib.Logic.PL
