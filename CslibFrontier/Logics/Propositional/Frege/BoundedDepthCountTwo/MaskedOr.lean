/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.CountingPrinciple
public import CslibFrontier.Logics.Propositional.Frege.TseitinUpperBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Masked disjunction trees and vertex-parity derivation for `Count₂`

This module constructs balanced masked disjunction trees `maskedOr`, relates them to
`maskedXor` on incident edges of `Count₂(2n + 1)` using the at-most-one clauses, and derives the
per-vertex parity equation `maskedXor (vertexMask u) es ↔ ⊤` from the at-least-one clauses in
polynomial `Frege` symbol size.

## Main definitions

* `Cslib.Logic.PL.Frege.countTwoTautC`: constant overhead factor for `4`-variable tautology schema
  instantiations in the `Count₂` `Frege` upper bound.
* `Cslib.Logic.PL.Frege.countTwoVertexMask`: incidence indicator for vertex `u` on `CountEdge`.

## Main results

* `Cslib.Logic.PL.Frege.derives_vertex_maskedXor_true`: polynomial-size `Frege` derivation of
  `maskedXor (countTwoVertexMask u) es ↔ ⊤` from `CNF.countTwo (2 * n + 1)`.
-/

public section

namespace Cslib.Logic.PL.Frege

open Finset Cslib.Logic.PL Cslib.Logic.PL.Frege.Formula

attribute [local simp] Formula.size_var Formula.size_bot Formula.size_neg subst_atom subst_falsum

private abbrev v0 : Formula (Fin 4) := var 0
private abbrev v1 : Formula (Fin 4) := var 1
private abbrev v2 : Formula (Fin 4) := var 2
private abbrev v3 : Formula (Fin 4) := var 3

/-- Constant overhead factor for 4-variable tautology schema instantiations in `Count₂` upper
bounds. -/
def countTwoTautC : ℕ := 3 * 10 ^ 13

private theorem hundred_le_countTwoTautC : 100 ≤ countTwoTautC := by decide

private theorem derives_taut4 {V : Type*} {Γ : List (Formula V)} (ψ : Formula (Fin 4))
    (hψ : ∀ a b c d : Bool, ψ.eval ![a, b, c, d] = true)
    (hbd : ψ.size ≤ 210) (A B C D : Formula V) {M : ℕ}
    (hA : A.size ≤ M) (hB : B.size ≤ M) (hC : C.size ≤ M) (hD : D.size ≤ M)
    {target : Formula V} (ht : Proposition.subst ![A, B, C, D] ψ = target := by rfl) :
    DerivesIn Γ target (countTwoTautC * (M + 1)) := by
  subst ht
  refine (tpl_valid ψ hbd hψ A B C D hA hB hC hD).derivesIn.mono ?_
  rw [show 35000000 * (700000 * (M + 1)) = 24500000000000 * (M + 1) by ring]
  exact Nat.mul_le_mul_right (M + 1) (by decide : 24500000000000 ≤ countTwoTautC)

private theorem derives_taut4_mp1 {V : Type*} {Γ : List (Formula V)}
    (ψ₁ ψ₂ : Formula (Fin 4))
    (hψ : ∀ a b c d : Bool, (imp ψ₁ ψ₂).eval ![a, b, c, d] = true)
    (hbd : (imp ψ₁ ψ₂).size ≤ 210)
    (A B C D : Formula V) {M s₁ : ℕ}
    (hA : A.size ≤ M) (hB : B.size ≤ M) (hC : C.size ≤ M) (hD : D.size ≤ M)
    {P Q : Formula V} (h1 : DerivesIn Γ P s₁)
    (hP : Proposition.subst ![A, B, C, D] ψ₁ = P := by rfl)
    (hQ : Proposition.subst ![A, B, C, D] ψ₂ = Q := by rfl) :
    DerivesIn Γ Q (Q.size + countTwoTautC * (M + 1) + s₁) :=
  (derives_taut4 (imp ψ₁ ψ₂) hψ hbd A B C D hA hB hC hD (by
    subst hP hQ
    rfl)).dMp h1

private theorem derives_taut4_mp2 {V : Type*} {Γ : List (Formula V)}
    (ψ₁ ψ₂ ψ₃ : Formula (Fin 4))
    (hψ : ∀ a b c d : Bool, (imp ψ₁ (imp ψ₂ ψ₃)).eval ![a, b, c, d] = true)
    (hbd : (imp ψ₁ (imp ψ₂ ψ₃)).size ≤ 210)
    (A B C D : Formula V) {M s₁ s₂ : ℕ}
    (hA : A.size ≤ M) (hB : B.size ≤ M) (hC : C.size ≤ M) (hD : D.size ≤ M)
    {P Q R : Formula V} (h1 : DerivesIn Γ P s₁) (h2 : DerivesIn Γ Q s₂)
    (hP : Proposition.subst ![A, B, C, D] ψ₁ = P := by rfl)
    (hQ : Proposition.subst ![A, B, C, D] ψ₂ = Q := by rfl)
    (hR : Proposition.subst ![A, B, C, D] ψ₃ = R := by rfl) :
    DerivesIn Γ R (R.size + (Q.size + R.size + 1 + countTwoTautC * (M + 1) + s₁) + s₂) :=
  ((derives_taut4 (imp ψ₁ (imp ψ₂ ψ₃)) hψ hbd A B C D hA hB hC hD (by
    subst hP hQ hR
    rfl)).dMp h1).dMp h2

private theorem derives_imp_neg_bot {V : Type*} {Γ : List (Formula V)} (e : V) :
    DerivesIn Γ (imp (var e) (Proposition.neg ⊥)) (countTwoTautC * 2) :=
  derives_taut4 (imp v0 (Proposition.neg ⊥)) (by decide) (by decide) (var e) ⊥ ⊥ ⊥
    (M := 1) le_rfl le_rfl le_rfl le_rfl

private theorem treeNodes_mul_pow_le {c C a b k : ℕ} (hab : a ≤ b) :
    c * C * treeNodes a * (b + 1) ^ k ≤ (2 * c) * C * (b + 1) ^ (k + 1) := by
  have hbn : treeNodes a ≤ 2 * (b + 1) := (treeNodes_le a).trans (by omega)
  calc c * C * treeNodes a * (b + 1) ^ k
      ≤ c * C * (2 * (b + 1)) * (b + 1) ^ k :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hbn)
    _ = (2 * c) * C * (b + 1) ^ (k + 1) := by
      rw [pow_succ]
      ring

/-- Balanced binary disjunction tree over `es` matching the split structure of `maskedXor`. -/
private def maskedOr {E : Type*} (p : E → Bool) (es : List E) : Formula E :=
  match es with
  | [] => ⊥
  | [e] => if p e then var e else ⊥
  | a :: b :: rest =>
    let l := a :: b :: rest
    let mid := l.length / 2
    .or (maskedOr p (l.take mid)) (maskedOr p (l.drop mid))
termination_by es.length
decreasing_by
  all_goals
    simp only [List.length_take, List.length_drop, List.length_cons]
    omega

private theorem maskedOr_nil {E : Type*} (p : E → Bool) : maskedOr p [] = ⊥ := by
  unfold maskedOr
  rfl

private theorem maskedOr_singleton {E : Type*} (p : E → Bool) (e : E) :
    maskedOr p [e] = if p e then var e else ⊥ := by
  unfold maskedOr
  rfl

private theorem maskedOr_cons_cons {E : Type*} (p : E → Bool) (a b : E) (rest : List E) :
    let l := a :: b :: rest
    maskedOr p l = .or (maskedOr p (l.take (l.length / 2)))
      (maskedOr p (l.drop (l.length / 2))) := by
  intro l
  conv_lhs => unfold maskedOr

private theorem balancedSplit_rec {E : Type*} {P : List E → Prop}
    (hnil : P []) (hsingle : ∀ e, P [e])
    (hsplit : ∀ (a b : E) (rest : List E),
      let l := a :: b :: rest
      let L := l.take (l.length / 2)
      let R := l.drop (l.length / 2)
      L.length < l.length → R.length < l.length →
      1 ≤ L.length → 1 ≤ R.length →
      L.length + R.length = l.length →
      treeNodes L.length + treeNodes R.length + 1 = treeNodes l.length →
      L ++ R = l → P L → P R → P l) :
    ∀ es, P es := by
  intro es
  induction hn : es.length using Nat.strong_induction_on generalizing es with
  | ind k ih =>
    match es with
    | [] => exact hnil
    | [e] => exact hsingle e
    | a :: b :: rest =>
      subst hn
      set l := a :: b :: rest
      set L := l.take (l.length / 2)
      set R := l.drop (l.length / 2)
      have ⟨hL_lt, hR_lt, hL1, hR1, hsum⟩ :
          L.length < l.length ∧ R.length < l.length ∧ 1 ≤ L.length ∧ 1 ≤ R.length ∧
            L.length + R.length = l.length := by
        simp only [L, R, l, List.length_take, List.length_drop, List.length_cons]
        omega
      exact hsplit a b rest hL_lt hR_lt hL1 hR1 hsum (treeNodes_split hL1 hR1 hsum)
        (List.take_append_drop ..) (ih L.length hL_lt L rfl) (ih R.length hR_lt R rfl)

private theorem size_maskedOr_le_treeNodes {E : Type*} (p : E → Bool) (es : List E) :
    (maskedOr p es).size ≤ treeNodes es.length := by
  revert es
  refine balancedSplit_rec (by simp [maskedOr_nil, treeNodes])
    (fun e => by cases h : p e <;> simp [maskedOr_singleton, h, treeNodes])
    (fun a b rest _ _ _ _ _ hbn _ ihL ihR => ?_)
  rw [maskedOr_cons_cons]
  change (maskedOr p _).size + (maskedOr p _).size + 1 ≤ treeNodes _
  omega

private theorem size_maskedOr_le {E : Type*} (p : E → Bool) (es : List E) :
    (maskedOr p es).size ≤ 2 * es.length + 1 :=
  (size_maskedOr_le_treeNodes p es).trans (treeNodes_le es.length)

private theorem size_maskedOr_le_of_le {E : Type*} (p : E → Bool) {es : List E} {M : ℕ}
    (h : 2 * es.length + 1 ≤ M) : (maskedOr p es).size ≤ M :=
  (size_maskedOr_le p es).trans h

/-- Incidence mask of vertex `u` on `CountEdge (2 * n + 1)`. -/
@[expose] def countTwoVertexMask {n : ℕ} (u : Fin (2 * n + 1)) (e : CountEdge (2 * n + 1)) : Bool :=
  decide (e.val.1 = u ∨ e.val.2 = u)

private def otherEndpoint {m : ℕ} (u : Fin m) (e : CountEdge m) : Fin m :=
  if e.val.1 = u then e.val.2 else e.val.1

private theorem otherEndpoint_spec {n : ℕ} {u : Fin (2 * n + 1)} {e : CountEdge (2 * n + 1)}
    (hu : countTwoVertexMask u e = true) :
    ∃ hne : u ≠ otherEndpoint u e, countEdgeOfNe u (otherEndpoint u e) hne = e := by
  simp only [countTwoVertexMask, decide_eq_true_eq] at hu
  rcases hu with h1 | h2
  · have hoe : otherEndpoint u e = e.val.2 := by simp [otherEndpoint, h1]
    have hne : u ≠ otherEndpoint u e := by
      rw [hoe]
      exact h1 ▸ e.property.ne
    exact ⟨hne, (countEdgeOfNe_eq_edge_iff hne e).mpr (Or.inl ⟨h1.symm, hoe⟩)⟩
  · have hne1 : e.val.1 ≠ u := h2 ▸ e.property.ne
    have hoe : otherEndpoint u e = e.val.1 := by simp [otherEndpoint, hne1]
    have hne : u ≠ otherEndpoint u e := by
      rw [hoe]
      exact hne1.symm
    exact ⟨hne, (countEdgeOfNe_eq_edge_iff hne e).mpr (Or.inr ⟨h2.symm, hoe⟩)⟩

private theorem atMostOneClause_mem_countTwo {n : ℕ} {u v₁ v₂ : Fin (2 * n + 1)}
    (hlt : v₁ < v₂) (hv1 : u ≠ v₁) (hv2 : u ≠ v₂)
    (hne : countEdgeOfNe u v₁ hv1 ≠ countEdgeOfNe u v₂ hv2) :
    imp (var (countEdgeOfNe u v₁ hv1)) (imp (var (countEdgeOfNe u v₂ hv2)) ⊥) ∈
      (CNF.countTwo (2 * n + 1)).map Clause.toFormula := by
  refine List.mem_map.mpr ⟨CNF.atMostOneClause u v₁ v₂ hv1 hv2,
    CNF.mem_countTwo.mpr (Or.inr ⟨u, v₁, v₂, hlt, hv1, hv2, rfl⟩), ?_⟩
  have hnd : ([(countEdgeOfNe u v₁ hv1, false), (countEdgeOfNe u v₂ hv2, false)] :
      Clause (CountEdge (2 * n + 1))).Nodup := by simp [hne]
  simp only [CNF.atMostOneClause, Clause.toFormula, hnd.dedup, List.map_cons, List.map_nil,
    Literal.negFormula, Bool.false_eq_true, ↓reduceIte, imps_cons, imps_nil]

private theorem derives_edge_imp_not_edge {n : ℕ} {u : Fin (2 * n + 1)}
    {e₁ e₂ : CountEdge (2 * n + 1)} (h1 : countTwoVertexMask u e₁ = true)
    (h2 : countTwoVertexMask u e₂ = true) (hne : e₁ ≠ e₂) :
    DerivesIn ((CNF.countTwo (2 * n + 1)).map Clause.toFormula)
      (imp (var e₁) (Proposition.neg (var e₂))) (2 * countTwoTautC + 20) := by
  set Γ := (CNF.countTwo (2 * n + 1)).map Clause.toFormula
  obtain ⟨hv1, he1⟩ := otherEndpoint_spec h1
  obtain ⟨hv2, he2⟩ := otherEndpoint_spec h2
  set v₁ := otherEndpoint u e₁
  set v₂ := otherEndpoint u e₂
  have hvne : v₁ ≠ v₂ := fun hEq =>
    hne (he1.symm.trans ((by congr 1 : countEdgeOfNe u v₁ hv1 = countEdgeOfNe u v₂ hv2).trans he2))
  rcases lt_or_gt_of_ne hvne with hlt | hgt
  · have hmem : imp (var e₁) (imp (var e₂) ⊥) ∈ Γ := by
      rw [← he1, ← he2]
      exact atMostOneClause_mem_countTwo hlt hv1 hv2 (he1.symm ▸ he2.symm ▸ hne)
    exact (DerivesIn.dHyp hmem).mono (by simp [Proposition.size, countTwoTautC])
  · have hmem : imp (var e₂) (imp (var e₁) ⊥) ∈ Γ := by
      rw [← he1, ← he2]
      exact atMostOneClause_mem_countTwo hgt hv2 hv1 (he1.symm ▸ he2.symm ▸ hne.symm)
    refine (derives_taut4_mp1 (imp v0 (imp v1 ⊥)) (imp v1 (imp v0 ⊥))
      (by decide) (by decide) (var e₂) (var e₁) ⊥ ⊥ (M := 1) le_rfl le_rfl le_rfl le_rfl
      (DerivesIn.dHyp hmem)).mono ?_
    simp only [Proposition.size]
    omega

private theorem derives_edge_imp_not_maskedOr {n : ℕ} (u : Fin (2 * n + 1))
    {e₁ : CountEdge (2 * n + 1)} (he₁ : countTwoVertexMask u e₁ = true) :
    ∀ (R : List (CountEdge (2 * n + 1))), e₁ ∉ R →
      DerivesIn ((CNF.countTwo (2 * n + 1)).map Clause.toFormula)
        (imp (var e₁) (Proposition.neg (maskedOr (countTwoVertexMask u) R)))
        (10 * countTwoTautC * treeNodes R.length * (R.length + 1)) := by
  set Γ := (CNF.countTwo (2 * n + 1)).map Clause.toFormula
  refine balancedSplit_rec
    (fun _ => by
      rw [maskedOr_nil]
      exact (derives_imp_neg_bot e₁).mono (by simp [treeNodes, countTwoTautC]))
    (fun e₂ hnot => by
      rw [maskedOr_singleton]
      by_cases hm2 : countTwoVertexMask u e₂ = true
      · simp only [hm2, ↓reduceIte]
        exact (derives_edge_imp_not_edge he₁ hm2 (fun h => hnot (by simp [h]))).mono
          (by simp [treeNodes, countTwoTautC])
      · simp only [hm2, Bool.false_eq_true, ↓reduceIte]
        exact (derives_imp_neg_bot e₁).mono (by simp [treeNodes, countTwoTautC]))
    (fun a b rest hL_lt hR_lt _ _ _ hbn _ ihL ihR hnot => ?_)
  set l := a :: b :: rest
  set L := l.take (l.length / 2)
  set R' := l.drop (l.length / 2)
  rw [maskedOr_cons_cons]
  set M := 2 * l.length + 1
  have hsL : (maskedOr (countTwoVertexMask u) L).size ≤ M := size_maskedOr_le_of_le _ (by omega)
  have hsR : (maskedOr (countTwoVertexMask u) R').size ≤ M := size_maskedOr_le_of_le _ (by omega)
  refine (derives_taut4_mp2 (imp v0 (Proposition.neg v1)) (imp v0 (Proposition.neg v2))
      (imp v0 (Proposition.neg (.or v1 v2))) (by decide) (by decide)
      (var e₁) (maskedOr (countTwoVertexMask u) L) (maskedOr (countTwoVertexMask u) R') ⊥
      (M := M) (by simp [M]) hsL hsR (by simp [M])
      (ihL fun h => hnot (List.mem_of_mem_take h))
      (ihR fun h => hnot (List.mem_of_mem_drop h))).mono ?_
  have hc : 100 ≤ countTwoTautC := hundred_le_countTwoTautC
  generalize countTwoTautC = C at *
  have hLle := Nat.mul_le_mul_left (10 * C * treeNodes L.length)
    (show L.length + 1 ≤ l.length + 1 by omega)
  have hRle := Nat.mul_le_mul_left (10 * C * treeNodes R'.length)
    (show R'.length + 1 ≤ l.length + 1 by omega)
  simp only [Proposition.size]
  rw [← hbn]
  dsimp only [M] at hsL hsR ⊢
  nlinarith

private theorem derives_bot_imp_not_maskedOr {n : ℕ} (u : Fin (2 * n + 1))
    (R : List (CountEdge (2 * n + 1))) (k : ℕ) (hbk : 1 ≤ treeNodes k) :
    DerivesIn ((CNF.countTwo (2 * n + 1)).map Clause.toFormula)
      (imp ⊥ (Proposition.neg (maskedOr (countTwoVertexMask u) R)))
      (20 * countTwoTautC * treeNodes k * (k + R.length + 1) ^ 2) := by
  refine (derives_taut4 (imp ⊥ (Proposition.neg v0)) (by decide) (by decide)
    (maskedOr (countTwoVertexMask u) R) ⊥ ⊥ ⊥ (M := 2 * R.length + 1) (size_maskedOr_le _ R)
    (by simp) (by simp) (by simp)).mono ?_
  have h1 : 20 * (k + R.length + 1) ^ 2 ≤ 20 * treeNodes k * (k + R.length + 1) ^ 2 := by
    rw [mul_assoc]
    exact Nat.mul_le_mul_left 20 (Nat.le_mul_of_pos_left _ hbk)
  have hfac : (2 * R.length + 1) + 1 ≤ 20 * treeNodes k * (k + R.length + 1) ^ 2 :=
    ((show (2 * R.length + 1) + 1 ≤ 20 * (k + R.length + 1) by omega).trans
      (Nat.mul_le_mul_left 20 (Nat.le_self_pow (by decide) _))).trans h1
  calc countTwoTautC * (2 * R.length + 1 + 1)
      ≤ countTwoTautC * (20 * treeNodes k * (k + R.length + 1) ^ 2) :=
        Nat.mul_le_mul_left _ hfac
    _ = 20 * countTwoTautC * treeNodes k * (k + R.length + 1) ^ 2 := by ring

private theorem derives_maskedOr_imp_not_maskedOr {n : ℕ} (u : Fin (2 * n + 1))
    (R : List (CountEdge (2 * n + 1))) :
    ∀ (L : List (CountEdge (2 * n + 1))), (∀ e ∈ L, e ∉ R) →
      DerivesIn ((CNF.countTwo (2 * n + 1)).map Clause.toFormula)
        (imp (maskedOr (countTwoVertexMask u) L)
          (Proposition.neg (maskedOr (countTwoVertexMask u) R)))
        (20 * countTwoTautC * treeNodes L.length * (L.length + R.length + 1) ^ 2) := by
  refine balancedSplit_rec
    (fun _ => by
      rw [maskedOr_nil]
      exact derives_bot_imp_not_maskedOr u R 0 (by simp [treeNodes]))
    (fun e₁ hdisj => by
      rw [maskedOr_singleton]
      by_cases hm1 : countTwoVertexMask u e₁ = true
      · simp only [hm1, ↓reduceIte]
        refine (derives_edge_imp_not_maskedOr u hm1 R (hdisj e₁ List.mem_cons_self)).mono ?_
        have hbn1 : treeNodes [e₁].length = 1 := rfl
        rw [hbn1, mul_one]
        calc 10 * countTwoTautC * treeNodes R.length * (R.length + 1)
            ≤ 20 * countTwoTautC * (R.length + 1) ^ 2 := by
              simpa only [pow_one] using treeNodes_mul_pow_le (c := 10) (C := countTwoTautC)
                (a := R.length) (b := R.length) (k := 1) le_rfl
          _ ≤ 20 * countTwoTautC * (1 + R.length + 1) ^ 2 :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)
      · simp only [hm1, Bool.false_eq_true, ↓reduceIte]
        exact derives_bot_imp_not_maskedOr u R 1 (by simp [treeNodes]))
    (fun a b rest _ _ _ _ _ hbn _ ih1 ih2 hdisj => ?_)
  set l := a :: b :: rest
  set L₁ := l.take (l.length / 2)
  set L₂ := l.drop (l.length / 2)
  rw [maskedOr_cons_cons]
  set M := 2 * (l.length + R.length) + 1
  have hs1 : (maskedOr (countTwoVertexMask u) L₁).size ≤ M := size_maskedOr_le_of_le _ (by omega)
  have hs2 : (maskedOr (countTwoVertexMask u) L₂).size ≤ M := size_maskedOr_le_of_le _ (by omega)
  have hsR : (maskedOr (countTwoVertexMask u) R).size ≤ M := size_maskedOr_le_of_le _ (by omega)
  refine (derives_taut4_mp2 (imp v0 (Proposition.neg v2)) (imp v1 (Proposition.neg v2))
      (imp (.or v0 v1) (Proposition.neg v2)) (by decide) (by decide)
      (maskedOr (countTwoVertexMask u) L₁) (maskedOr (countTwoVertexMask u) L₂)
      (maskedOr (countTwoVertexMask u) R) ⊥
      (M := M) hs1 hs2 hsR (by simp [M])
      (ih1 fun e he => hdisj e (List.mem_of_mem_take he))
      (ih2 fun e he => hdisj e (List.mem_of_mem_drop he))).mono ?_
  have hc : 100 ≤ countTwoTautC := hundred_le_countTwoTautC
  generalize countTwoTautC = C at *
  have hsq : l.length + R.length + 1 ≤ (l.length + R.length + 1) ^ 2 :=
    Nat.le_self_pow (by decide) _
  have hL1m := Nat.mul_le_mul_left (20 * C * treeNodes L₁.length)
    (Nat.pow_le_pow_left (show L₁.length + R.length + 1 ≤ l.length + R.length + 1 by omega) 2)
  have hL2m := Nat.mul_le_mul_left (20 * C * treeNodes L₂.length)
    (Nat.pow_le_pow_left (show L₂.length + R.length + 1 ≤ l.length + R.length + 1 by omega) 2)
  simp only [Proposition.size]
  rw [← hbn]
  dsimp only [M] at hs1 hs2 hsR ⊢
  nlinarith

private theorem derives_maskedOr_iff_maskedXor {n : ℕ} (u : Fin (2 * n + 1)) :
    ∀ (es : List (CountEdge (2 * n + 1))), es.Nodup →
      DerivesIn ((CNF.countTwo (2 * n + 1)).map Clause.toFormula)
        (Formula.iff (maskedOr (countTwoVertexMask u) es) (maskedXor (countTwoVertexMask u) es))
        (100 * countTwoTautC * treeNodes es.length * (es.length + 1) ^ 3) := by
  set Γ := (CNF.countTwo (2 * n + 1)).map Clause.toFormula
  have hrefl : ∀ (φ : Formula (CountEdge (2 * n + 1))), φ.size ≤ 1 →
      DerivesIn Γ (Formula.iff φ φ) (countTwoTautC * 2) := fun φ hφ =>
    derives_taut4 (Γ := Γ) (Formula.iff v0 v0) (by decide) (by decide)
      φ ⊥ ⊥ ⊥ (M := 1) hφ le_rfl le_rfl le_rfl
  refine balancedSplit_rec
    (fun _ => by
      rw [maskedOr_nil, maskedXor_nil]
      exact (hrefl ⊥ le_rfl).mono (by simp [treeNodes, countTwoTautC]))
    (fun e _ => by
      rw [maskedOr_singleton, maskedXor_singleton]
      exact (hrefl _ (by cases countTwoVertexMask u e <;> rfl)).mono
        (by simp [treeNodes, countTwoTautC]))
    (fun a b rest hL_lt hR_lt _ _ hsum hbn hsplitEq ihL ihR hnd => ?_)
  set l := a :: b :: rest
  set L := l.take (l.length / 2)
  set R := l.drop (l.length / 2)
  rw [← hsplitEq] at hnd
  obtain ⟨hndL, hndR, hdisj⟩ := List.nodup_append.mp hnd
  have hnot := derives_maskedOr_imp_not_maskedOr u R L fun e he hR => hdisj e he e hR rfl
  rw [maskedOr_cons_cons, maskedXor_cons_cons]
  set M := 10 * (l.length + 1) ^ 3
  have hlin3 : 2 * l.length + 1 ≤ M :=
    (show 2 * l.length + 1 ≤ 10 * (l.length + 1) by omega).trans
      (Nat.mul_le_mul_left 10 (Nat.le_self_pow (by decide) (l.length + 1)))
  have hsOL : (maskedOr (countTwoVertexMask u) L).size ≤ M := size_maskedOr_le_of_le _ (by omega)
  have hsOR : (maskedOr (countTwoVertexMask u) R).size ≤ M := size_maskedOr_le_of_le _ (by omega)
  have hsXL : (maskedXor (countTwoVertexMask u) L).size ≤ M :=
    (size_maskedXor_le _ L).trans (Nat.mul_le_mul_left 10 (Nat.pow_le_pow_left (by omega) 3))
  have hsXR : (maskedXor (countTwoVertexMask u) R).size ≤ M :=
    (size_maskedXor_le _ R).trans (Nat.mul_le_mul_left 10 (Nat.pow_le_pow_left (by omega) 3))
  refine ((((derives_taut4 (Γ := Γ)
      (imp (Formula.iff v0 v2) (imp (Formula.iff v1 v3) (imp (imp v0 (Proposition.neg v1))
        (Formula.iff (.or v0 v1) (xor v2 v3))))) (by decide) (by decide)
      (maskedOr (countTwoVertexMask u) L) (maskedOr (countTwoVertexMask u) R)
      (maskedXor (countTwoVertexMask u) L) (maskedXor (countTwoVertexMask u) R)
      hsOL hsOR hsXL hsXR).dMp
      (ihL hndL)).dMp (ihR hndR)).dMp hnot).mono ?_
  have hc : 100 ≤ countTwoTautC := hundred_le_countTwoTautC
  generalize countTwoTautC = C at *
  have hm3 : 1 ≤ (l.length + 1) ^ 3 := Nat.one_le_pow 3 (l.length + 1) (Nat.succ_pos _)
  have hnot_le : 20 * C * treeNodes L.length * (L.length + R.length + 1) ^ 2 ≤
      40 * C * (l.length + 1) ^ 3 := by
    rw [hsum]
    exact treeNodes_mul_pow_le (c := 20) (C := C) (k := 2) (le_of_lt hL_lt)
  have hLle := Nat.mul_le_mul_left (100 * C * treeNodes L.length)
    (Nat.pow_le_pow_left (show L.length + 1 ≤ l.length + 1 by omega) 3)
  have hRle := Nat.mul_le_mul_left (100 * C * treeNodes R.length)
    (Nat.pow_le_pow_left (show R.length + 1 ≤ l.length + 1 by omega) 3)
  simp only [Proposition.size, Formula.size_iff, size_xor]
  rw [← hbn]
  dsimp only [M] at hsOL hsOR hsXL hsXR ⊢
  nlinarith

private theorem derives_edge_imp_maskedOr {E : Type*} {Γ : List (Formula E)} (p : E → Bool)
    {e : E} (hp : p e = true) :
    ∀ (es : List E), e ∈ es →
      DerivesIn Γ (imp (var e) (maskedOr p es)) (10 * countTwoTautC * (es.length + 1) ^ 2) := by
  refine balancedSplit_rec
    (fun hmem => by cases hmem)
    (fun e' hmem => by
      simp only [List.mem_singleton] at hmem
      subst hmem
      rw [maskedOr_singleton, hp]
      simp only [↓reduceIte]
      exact (derives_taut4 (Γ := Γ) (imp v0 v0) (by decide) (by decide)
        (var e) ⊥ ⊥ ⊥ (M := 1) le_rfl le_rfl le_rfl le_rfl).mono (by simp [countTwoTautC]))
    (fun a b rest hL_lt hR_lt _ _ _ _ hsplit ihL ihR hmem => ?_)
  set l := a :: b :: rest
  set L := l.take (l.length / 2)
  set R := l.drop (l.length / 2)
  rw [maskedOr_cons_cons]
  set M := 2 * l.length + 1
  have hsL : (maskedOr p L).size ≤ M := size_maskedOr_le_of_le p (by omega)
  have hsR : (maskedOr p R).size ≤ M := size_maskedOr_le_of_le p (by omega)
  have hfinish : ∀ {side : List E} (hslt : side.length < l.length)
      (h : DerivesIn Γ (imp (var e) (.or (maskedOr p L) (maskedOr p R)))
        ((imp (var e) (.or (maskedOr p L) (maskedOr p R))).size +
          countTwoTautC * (M + 1) + 10 * countTwoTautC * (side.length + 1) ^ 2)),
      DerivesIn Γ (imp (var e) (.or (maskedOr p L) (maskedOr p R)))
        (10 * countTwoTautC * (l.length + 1) ^ 2) := fun {side} hslt h => by
    refine h.mono ?_
    have hc : 100 ≤ countTwoTautC := hundred_le_countTwoTautC
    generalize countTwoTautC = C at *
    have hsq : (side.length + 1) ^ 2 + (l.length + 1) ≤ (l.length + 1) ^ 2 := by
      nlinarith
    simp only [Proposition.size]
    dsimp only [M] at hsL hsR ⊢
    nlinarith
  rcases List.mem_append.mp (hsplit.symm ▸ hmem) with hL | hR
  · exact hfinish hL_lt (derives_taut4_mp1 (imp v0 v1) (imp v0 (.or v1 v2))
      (by decide) (by decide) (var e) (maskedOr p L) (maskedOr p R) ⊥ (M := M)
      (by simp [M]) hsL hsR (by simp [M]) (ihL hL))
  · exact hfinish hR_lt (derives_taut4_mp1 (imp v0 v2) (imp v0 (.or v1 v2))
      (by decide) (by decide) (var e) (maskedOr p L) (maskedOr p R) ⊥ (M := M)
      (by simp [M]) hsL hsR (by simp [M]) (ihR hR))

private theorem size_imps_negFormula_le {V : Type*} (ms : List (Literal V)) :
    (imps (ms.map Literal.negFormula) ⊥).size ≤ 4 * ms.length + 1 := by
  induction ms with
  | nil => simp [imps]
  | cons a t iht =>
    have ha : (Literal.negFormula a).size ≤ 3 := by
      rcases a with ⟨e, b⟩
      cases b <;> simp [Literal.negFormula, Proposition.size]
    simp only [List.map_cons, imps_cons, Proposition.size, List.length_cons]
    omega

private theorem atLeastOneClause_dedup_spec {n : ℕ} (u : Fin (2 * n + 1)) :
    let ls := (CNF.atLeastOneClause u).dedup
    let es := (Finset.univ : Finset (CountEdge (2 * n + 1))).toList
    (∀ l ∈ ls, l.2 = true ∧ countTwoVertexMask u l.1 = true) ∧ ls.length ≤ es.length := by
  intro ls es
  have hspec : ∀ l ∈ ls, l.2 = true ∧ countTwoVertexMask u l.1 = true := fun l hl => by
    have hmem := List.mem_dedup.mp hl
    simp only [CNF.atLeastOneClause, List.mem_filterMap, List.mem_finRange, true_and] at hmem
    obtain ⟨v, hv⟩ := hmem
    split_ifs at hv with huv
    injection hv with hl'
    subst hl'
    refine ⟨rfl, ?_⟩
    simp only [countTwoVertexMask, countEdgeOfNe]
    split_ifs <;> simp
  refine ⟨hspec, ?_⟩
  have hinj : ls.toFinset.card ≤ ((ls.map Prod.fst).toFinset).card :=
    Finset.card_le_card_of_injOn Prod.fst
      (fun l hl => Finset.mem_coe.mpr (List.mem_toFinset.mpr
        (List.mem_map.mpr ⟨l, List.mem_toFinset.mp (Finset.mem_coe.mp hl), rfl⟩)))
      fun l₁ hl₁ l₂ hl₂ hEq => Prod.ext hEq
        ((hspec l₁ (List.mem_toFinset.mp (Finset.mem_coe.mp hl₁))).1.trans
          (hspec l₂ (List.mem_toFinset.mp (Finset.mem_coe.mp hl₂))).1.symm)
  rw [← List.toFinset_card_of_nodup (List.nodup_dedup (CNF.atLeastOneClause u)),
    show es.length = (Finset.univ : Finset (CountEdge (2 * n + 1))).card from
      Finset.length_toList _]
  exact hinj.trans (Finset.card_le_univ _)

private theorem derives_strip_atLeastOneClause {n : ℕ} (u : Fin (2 * n + 1))
    (es : List (CountEdge (2 * n + 1))) (hes : ∀ e, e ∈ es)
    (ms : List (Literal (CountEdge (2 * n + 1)))) :
    (∀ l ∈ ms, l.2 = true ∧ countTwoVertexMask u l.1 = true) →
    ms.length ≤ es.length →
    DerivesIn ((CNF.countTwo (2 * n + 1)).map Clause.toFormula)
      (imp (Proposition.neg (maskedOr (countTwoVertexMask u) es))
        (imps (ms.map Literal.negFormula) ⊥))
      (10 * countTwoTautC * (es.length + 1) +
        (es.length - ms.length) * (25 * countTwoTautC * (es.length + 1) ^ 2)) →
    DerivesIn ((CNF.countTwo (2 * n + 1)).map Clause.toFormula)
      (imp (Proposition.neg (maskedOr (countTwoVertexMask u) es)) ⊥)
      (10 * countTwoTautC * (es.length + 1) +
        es.length * (25 * countTwoTautC * (es.length + 1) ^ 2)) := by
  have hG_sz : (maskedOr (countTwoVertexMask u) es).size ≤ 2 * es.length + 1 :=
    size_maskedOr_le _ es
  induction ms with
  | nil =>
    intro _ _ hder
    simpa only [List.map_nil, imps_nil, List.length_nil, Nat.sub_zero] using hder
  | cons l tl ih =>
    intro hms hlen hder
    obtain ⟨hl2, hlmask⟩ := hms l List.mem_cons_self
    have hnegF : Literal.negFormula l = Proposition.neg (var l.1) := by
      simp [Literal.negFormula, hl2]
    have hng_ne : DerivesIn ((CNF.countTwo (2 * n + 1)).map Clause.toFormula)
        (imp (Proposition.neg (maskedOr (countTwoVertexMask u) es))
          (Proposition.neg (var l.1))) _ :=
      derives_taut4_mp1 (imp v0 v1) (imp (Proposition.neg v1) (Proposition.neg v0))
        (by decide) (by decide) (var l.1) (maskedOr (countTwoVertexMask u) es) ⊥ ⊥
        (M := 2 * es.length + 1) (by simp) hG_sz (by simp) (by simp)
        (derives_edge_imp_maskedOr (Γ := (CNF.countTwo (2 * n + 1)).map Clause.toFormula)
          (countTwoVertexMask u) hlmask es (hes l.1))
    set Rest := imps (tl.map Literal.negFormula) ⊥
    have hRest_sz : Rest.size ≤ 4 * es.length + 1 :=
      (size_imps_negFormula_le tl).trans
        (Nat.add_le_add_right (Nat.mul_le_mul_left 4 (Nat.le_of_succ_le hlen)) 1)
    simp only [List.map_cons, imps_cons, hnegF] at hder
    have hG_neg :
        (Proposition.neg (maskedOr (countTwoVertexMask u) es)).size ≤ 4 * es.length + 5 := by
      rw [Formula.size_neg]
      omega
    have hvar_neg : (Proposition.neg (var l.1)).size ≤ 4 * es.length + 5 := by
      rw [Formula.size_neg, Formula.size_var]
      omega
    have hnext : DerivesIn ((CNF.countTwo (2 * n + 1)).map Clause.toFormula)
        (imp (Proposition.neg (maskedOr (countTwoVertexMask u) es)) Rest) _ :=
      derives_taut4_mp2 (imp v0 (imp v1 v2)) (imp v0 v1) (imp v0 v2)
        (by decide) (by decide)
        (Proposition.neg (maskedOr (countTwoVertexMask u) es)) (Proposition.neg (var l.1)) Rest ⊥
        (M := 4 * es.length + 5) hG_neg hvar_neg
        (hRest_sz.trans (Nat.le_add_right _ 4)) (Nat.le_add_left 1 _) hder hng_ne
    refine ih (fun x hx => hms x (List.mem_cons_of_mem _ hx)) (Nat.le_of_succ_le hlen)
      (hnext.mono ?_)
    have hlen1 : (l :: tl).length = tl.length + 1 := rfl
    have hsubEq : es.length - tl.length = (es.length - (l :: tl).length) + 1 := by omega
    have hc : 100 ≤ countTwoTautC := hundred_le_countTwoTautC
    generalize countTwoTautC = C at *
    have hsq : es.length + 1 ≤ (es.length + 1) ^ 2 := Nat.le_self_pow (by decide) _
    rw [hsubEq, Nat.add_mul, one_mul]
    simp only [Proposition.size]
    nlinarith

private theorem derives_neg_maskedOr_imp_bot {n : ℕ} (u : Fin (2 * n + 1)) :
    let es := (Finset.univ : Finset (CountEdge (2 * n + 1))).toList
    DerivesIn ((CNF.countTwo (2 * n + 1)).map Clause.toFormula)
      (imp (Proposition.neg (maskedOr (countTwoVertexMask u) es)) ⊥)
      (10 * countTwoTautC * (es.length + 1) +
        es.length * (25 * countTwoTautC * (es.length + 1) ^ 2)) := by
  intro es
  set Γ := (CNF.countTwo (2 * n + 1)).map Clause.toFormula
  set G := maskedOr (countTwoVertexMask u) es
  have hG_sz : G.size ≤ 2 * es.length + 1 := size_maskedOr_le _ es
  set ls := (CNF.atLeastOneClause u).dedup
  obtain ⟨hls_spec, hls_len⟩ := atLeastOneClause_dedup_spec u
  change ∀ l ∈ ls, l.2 = true ∧ countTwoVertexMask u l.1 = true at hls_spec
  change ls.length ≤ es.length at hls_len
  have hcl_mem : imps (ls.map Literal.negFormula) ⊥ ∈ Γ :=
    List.mem_map.mpr ⟨CNF.atLeastOneClause u, CNF.mem_countTwo.mpr (Or.inl ⟨u, rfl⟩), rfl⟩
  have hcl_sz := size_imps_negFormula_le ls
  have hG_neg : (Proposition.neg G).size ≤ 4 * es.length + 5 := by
    rw [Formula.size_neg]
    omega
  have hlift : DerivesIn Γ (imp (Proposition.neg G) (imps (ls.map Literal.negFormula) ⊥)) _ :=
    derives_taut4_mp1 v0 (imp v1 v0) (by decide) (by decide)
      (imps (ls.map Literal.negFormula) ⊥) (Proposition.neg G) ⊥ ⊥ (M := 4 * es.length + 5)
      (hcl_sz.trans (by omega)) hG_neg
      (Nat.le_add_left 1 _) (Nat.le_add_left 1 _) (DerivesIn.dHyp hcl_mem)
  refine derives_strip_atLeastOneClause u es (fun _ => Finset.mem_toList.mpr (Finset.mem_univ _))
    ls hls_spec hls_len (hlift.mono ?_)
  have hc : 100 ≤ countTwoTautC := hundred_le_countTwoTautC
  generalize countTwoTautC = C at *
  simp only [Proposition.size]
  exact (show _ ≤ 10 * C * (es.length + 1) by nlinarith).trans (Nat.le_add_right _ _)

/-- Polynomial-size `Frege` derivation of `maskedXor (countTwoVertexMask u) es ↔ ⊤` from
`CNF.countTwo (2 * n + 1)`. -/
theorem derives_vertex_maskedXor_true {n : ℕ} (u : Fin (2 * n + 1)) :
    let es := (Finset.univ : Finset (CountEdge (2 * n + 1))).toList
    DerivesIn ((CNF.countTwo (2 * n + 1)).map Clause.toFormula)
      (Formula.iff (maskedXor (countTwoVertexMask u) es) (boolConst true))
      (1000 * countTwoTautC * (es.length + 1) ^ 4) := by
  intro es
  set Γ := (CNF.countTwo (2 * n + 1)).map Clause.toFormula
  set G := maskedOr (countTwoVertexMask u) es
  set X := maskedXor (countTwoVertexMask u) es
  have hG_sz : G.size ≤ 2 * es.length + 1 := size_maskedOr_le _ es
  have hX_sz : X.size ≤ 10 * (es.length + 1) ^ 3 := size_maskedXor_le _ es
  have hG_der : DerivesIn Γ G _ :=
    derives_taut4_mp1 (imp (Proposition.neg v0) ⊥) v0 (by decide) (by decide)
      G ⊥ ⊥ ⊥ (M := 2 * es.length + 1) hG_sz (by simp) (by simp) (by simp)
      (derives_neg_maskedOr_imp_bot u)
  have hGX := derives_maskedOr_iff_maskedXor u es (Finset.nodup_toList _)
  have hm3 : 1 ≤ (es.length + 1) ^ 3 := Nat.one_le_pow 3 (es.length + 1) (Nat.succ_pos _)
  have hG_le : G.size ≤ 10 * (es.length + 1) ^ 3 :=
    (hG_sz.trans (show 2 * es.length + 1 ≤ 10 * (es.length + 1) by omega)).trans
      (Nat.mul_le_mul_left 10 (Nat.le_self_pow (by decide) (es.length + 1)))
  refine (derives_taut4_mp2 v0 (Formula.iff v0 v1) (Formula.iff v1 (boolConst true))
      (by decide) (by decide) G X ⊥ ⊥ (M := 10 * (es.length + 1) ^ 3) hG_le hX_sz
      (Formula.size_bot.le.trans (Nat.mul_pos (by decide) hm3))
      (Formula.size_bot.le.trans (Nat.mul_pos (by decide) hm3))
      hG_der hGX).mono ?_
  have hc : 100 ≤ countTwoTautC := hundred_le_countTwoTautC
  generalize countTwoTautC = C at *
  have hGX_le : 100 * C * treeNodes es.length * (es.length + 1) ^ 3 ≤
      200 * C * (es.length + 1) ^ 4 :=
    treeNodes_mul_pow_le (c := 100) (C := C) (a := es.length) (b := es.length) (k := 3) le_rfl
  have hbc := size_boolConst_le (V := CountEdge (2 * n + 1)) true
  have hpow34 : (es.length + 1) ^ 3 ≤ (es.length + 1) ^ 4 :=
    Nat.pow_le_pow_right (Nat.succ_pos _) (by decide)
  have hpow14 : es.length + 1 ≤ (es.length + 1) ^ 4 := Nat.le_self_pow (by decide) _
  have hespow : es.length * (25 * C * (es.length + 1) ^ 2) ≤ 25 * C * (es.length + 1) ^ 4 := by
    nlinarith [Nat.le_succ es.length]
  simp only [Formula.size_iff]
  change _ ≤ _
  nlinarith

end Cslib.Logic.PL.Frege
