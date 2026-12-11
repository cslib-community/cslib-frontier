/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.TuttePolynomialAndStanleyReciprocity.TuttePoly
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tutte's nowhere-zero `H`-flow and integer `k`-flow theorems

Develops Tutte's algebraic flow theory on finite edge-indexed multigraphs `EdgeGraph V E`:

* Nowhere-zero abelian group flows `IsNowhereZeroFlow` and integer `k`-flows
  `IsIntNowhereZeroKFlow`, represented as documented `Prop`-valued structures.
* **Tutte's (1954) group-independent flow theorem** (`card_nowhereZeroFlows_eq_tuttePoly`):
  over any finite abelian group `H`, the number of nowhere-zero `H`-flows depends only on `|H|`
  and equals `(-1) ^ n(G) * T_G(0, 1 - |H|)`, derived from the universal Tutte–Grothendieck
  recipe (`eq_tutteRecipeEval`).
* **Tutte's (1950) integer `k`-flow equivalence** (`exists_intNowhereZeroKFlow_iff`):
  for every `k ≥ 2`, `G` admits an integer nowhere-zero `k`-flow (`0 < |f e| < k`) iff
  `0 < (-1) ^ n(G) * T_G(0, 1 - k)`, proved by lifting a `ZMod k`-flow to `ℤ` and pushing `k`
  units of flow along simple residual chains until total vertex excess reaches `0`.

## Main definitions

* `Cslib.Combinatorics.TuttePolynomial.IsNowhereZeroFlow`: nowhere-zero `H`-flow with Kirchhoff
  conservation at every vertex (`Prop`-valued structure with `kirchhoff` and `nowhereZero`).
* `Cslib.Combinatorics.TuttePolynomial.IsIntNowhereZeroKFlow`: integer nowhere-zero `k`-flow
  (`Prop`-valued structure with `kirchhoff`, `nowhereZero`, and `abs_lt`).

## Main results

* `Cslib.Combinatorics.TuttePolynomial.card_nowhereZeroFlows_eq_tuttePoly`: Tutte's
  group-independent nowhere-zero `H`-flow counting theorem.
* `Cslib.Combinatorics.TuttePolynomial.exists_intNowhereZeroKFlow_iff`: Tutte's equivalence
  between integer nowhere-zero `k`-flows and positivity of the flow polynomial at `k`.

## Implementation notes

* Kirchhoff outflow/inflow sums are unified through the private `flowEnd` helper so cut,
  deletion, contraction, and single-edge update identities are proved once for both endpoints.
* The integer-flow lifting argument factors out `exists_nodup_isChain_of_reflTransGen` (extracting
  a simple path in any binary relation) and `intFlow_push_edge` / `intFlow_push_chain` (shifting
  `k` units of excess along a simple residual path while maintaining `0 < |f e| < k`).
* No `Real` or `Complex` imports are used (`assert_not_exists Real`).

## References

* [B. Bollobás, *Modern Graph Theory*, Chapter X][Bollobas1998]
* [R. P. Stanley, *Enumerative Combinatorics*, Vol. 2][Stanley1999]
* W. T. Tutte (1950, 1954)
-/

assert_not_exists Real

public section

namespace Cslib.Combinatorics.TuttePolynomial

open Finset

universe u v

variable {V E : Type u} {H : Type v}

/-- Nowhere-zero `H`-flow on `G` with Kirchhoff conservation at every vertex. -/
structure IsNowhereZeroFlow [DecidableEq V] [Fintype E] [AddCommGroup H]
    (G : EdgeGraph V E) (f : E → H) : Prop where
  /-- Kirchhoff conservation: outflow equals inflow at every vertex. -/
  kirchhoff : ∀ v : V,
    ∑ e ∈ univ.filter (fun e => (G.ends e).fst = v), f e =
      ∑ e ∈ univ.filter (fun e => (G.ends e).snd = v), f e
  /-- Every edge carries a nonzero group element. -/
  nowhereZero : ∀ e : E, f e ≠ 0

instance instDecidableIsNowhereZeroFlow [Fintype V] [DecidableEq V] [Fintype E]
    [AddCommGroup H] [DecidableEq H] (G : EdgeGraph V E) (f : E → H) :
    Decidable (IsNowhereZeroFlow G f) :=
  decidable_of_iff
    ((∀ v : V, ∑ e ∈ univ.filter (fun e => (G.ends e).fst = v), f e =
      ∑ e ∈ univ.filter (fun e => (G.ends e).snd = v), f e) ∧
      ∀ e : E, f e ≠ 0)
    ⟨fun ⟨h1, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2⟩⟩

section TutteFlows

private def flowEnd [DecidableEq V] [Fintype E] [AddCommGroup H]
    (endFn : V × V → V) (G : EdgeGraph V E) (f : E → H) (v : V) : H :=
  ∑ e ∈ univ.filter (fun e => endFn (G.ends e) = v), f e

private def flowOut [DecidableEq V] [Fintype E] [AddCommGroup H]
    (G : EdgeGraph V E) (f : E → H) (v : V) : H :=
  flowEnd Prod.fst G f v

private def flowIn [DecidableEq V] [Fintype E] [AddCommGroup H]
    (G : EdgeGraph V E) (f : E → H) (v : V) : H :=
  flowEnd Prod.snd G f v

private theorem sum_flowEnd [DecidableEq V] [Fintype E] [AddCommGroup H]
    (endFn : V × V → V) (G : EdgeGraph V E) (f : E → H) (S : Finset V) :
    ∑ v ∈ S, flowEnd endFn G f v =
      ∑ e ∈ univ.filter (fun e => endFn (G.ends e) ∈ S), f e := by
  unfold flowEnd
  have hfib := Finset.sum_fiberwise_of_maps_to (s := univ.filter fun e => endFn (G.ends e) ∈ S)
    (t := S) (g := fun e => endFn (G.ends e)) (f := f) (fun e he => (mem_filter.mp he).right)
  rw [← hfib]
  refine Finset.sum_congr rfl fun v hv => ?_
  congr 1
  ext e
  simp only [mem_filter, mem_univ, true_and]
  exact ⟨fun h => ⟨h ▸ hv, h⟩, fun h => h.right⟩

private theorem flowEnd_deleteEdge_split [DecidableEq V] [Fintype E] [DecidableEq E]
    [AddCommGroup H] (endFn : V × V → V) (G : EdgeGraph V E) (e : E) (f : E → H) (v : V) :
    flowEnd endFn G f v = (if endFn (G.ends e) = v then f e else 0) +
      flowEnd endFn (deleteEdge G e) (fun e' => f e'.val) v := by
  unfold flowEnd
  have h1 : univ.filter (fun x : E => endFn (G.ends x) = v) =
      (if endFn (G.ends e) = v then {e} else ∅) ∪
      (univ.filter (fun x : {e' : E // e' ≠ e} => endFn ((deleteEdge G e).ends x) = v)).map
        ⟨Subtype.val, Subtype.val_injective⟩ := by
    ext x
    split_ifs with h
    · simp only [mem_filter, mem_univ, true_and, mem_union, mem_singleton, mem_map,
        Function.Embedding.coeFn_mk]
      dsimp only [deleteEdge]
      exact ⟨fun hx => if hxe : x = e then Or.inl hxe else Or.inr ⟨⟨x, hxe⟩, hx, rfl⟩,
        fun hx => hx.elim (fun hxe => hxe ▸ h) (fun ⟨_, hy, hyx⟩ => hyx ▸ hy)⟩
    · simp only [mem_filter, mem_univ, true_and, empty_union, mem_map,
        Function.Embedding.coeFn_mk]
      dsimp only [deleteEdge]
      exact ⟨fun hx => ⟨⟨x, fun hxe => h (hxe ▸ hx)⟩, hx, rfl⟩,
        fun ⟨_, hy, hyx⟩ => hyx ▸ hy⟩
  have hdisj : Disjoint (if endFn (G.ends e) = v then ({e} : Finset E) else ∅)
      ((univ.filter (fun x : {e' : E // e' ≠ e} => endFn ((deleteEdge G e).ends x) = v)).map
        ⟨Subtype.val, Subtype.val_injective⟩) := by
    split_ifs
    · rw [Finset.disjoint_singleton_left, mem_map]
      rintro ⟨y, _, hy⟩
      exact y.property hy
    · simp
  rw [h1, Finset.sum_union hdisj, Finset.sum_map]
  split_ifs <;> simp

private theorem flowEnd_contractEdge_other [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [AddCommGroup H] (endFn : ∀ {W : Type u}, W × W → W)
    (hend_map : ∀ {W₁ W₂ : Type u} (φ : W₁ → W₂) (p : W₁ × W₁),
      endFn (φ p.fst, φ p.snd) = φ (endFn p))
    (G : EdgeGraph V E) {e : E} (f' : {e' : E // e' ≠ e} → H)
    {w : V} (hwu : w ≠ (G.ends e).fst) (hwv : w ≠ (G.ends e).snd) :
    flowEnd endFn (contractEdge G e) f' (Quotient.mk _ w) =
      flowEnd endFn (deleteEdge G e) f' w := by
  unfold flowEnd
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext x
  simp only [mem_filter, mem_univ, true_and]
  dsimp only [contractEdge, deleteEdge]
  rw [hend_map]
  constructor
  · intro h
    rcases (edgeConn_singleton_iff G e _ _).mp (Quotient.exact h) with h0 | ⟨_, h2⟩ | ⟨_, h2⟩
    · exact h0
    · exact absurd h2 hwv
    · exact absurd h2 hwu
  · intro h
    rw [h]

private theorem flowEnd_contractEdge_uv [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [AddCommGroup H] (endFn : ∀ {W : Type u}, W × W → W)
    (hend_map : ∀ {W₁ W₂ : Type u} (φ : W₁ → W₂) (p : W₁ × W₁),
      endFn (φ p.fst, φ p.snd) = φ (endFn p))
    (G : EdgeGraph V E) {e : E} (huv : (G.ends e).fst ≠ (G.ends e).snd)
    (f' : {e' : E // e' ≠ e} → H) :
    flowEnd endFn (contractEdge G e) f' (Quotient.mk _ (G.ends e).fst) =
      flowEnd endFn (deleteEdge G e) f' (G.ends e).fst +
        flowEnd endFn (deleteEdge G e) f' (G.ends e).snd := by
  unfold flowEnd
  let u := (G.ends e).fst
  let v := (G.ends e).snd
  have hsplit : univ.filter (fun x : {e' : E // e' ≠ e} =>
      endFn ((contractEdge G e).ends x) = Quotient.mk _ u) =
      univ.filter (fun x : {e' : E // e' ≠ e} => endFn ((deleteEdge G e).ends x) = u) ∪
      univ.filter (fun x : {e' : E // e' ≠ e} => endFn ((deleteEdge G e).ends x) = v) := by
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_union]
    dsimp only [contractEdge, deleteEdge]
    rw [hend_map]
    constructor
    · intro h
      rcases (edgeConn_singleton_iff G e _ _).mp (Quotient.exact h) with h0 | ⟨_, h2⟩ | ⟨h1, _⟩
      · exact Or.inl h0
      · exact absurd h2 huv
      · exact Or.inr h1
    · rintro (h | h)
      · rw [h]
      · rw [h]
        exact Quotient.sound ((edgeConn_singleton_iff G e _ _).mpr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
  have hdisj : Disjoint
      (univ.filter fun x : {e' : E // e' ≠ e} => endFn ((deleteEdge G e).ends x) = u)
      (univ.filter fun x : {e' : E // e' ≠ e} => endFn ((deleteEdge G e).ends x) = v) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    exact huv ((mem_filter.mp h1).right.symm.trans (mem_filter.mp h2).right)
  rw [hsplit, Finset.sum_union hdisj]

private theorem flowEnd_update_sub [DecidableEq V] [Fintype E] [DecidableEq E] [AddCommGroup H]
    (endFn : V × V → V) (G : EdgeGraph V E) (g' : E → H) (e : E) (val : H) (w : V) :
    flowEnd endFn G (Function.update g' e val) w - flowEnd endFn G g' w =
      if endFn (G.ends e) = w then val - g' e else 0 := by
  unfold flowEnd
  rw [← Finset.sum_sub_distrib]
  by_cases h : endFn (G.ends e) = w
  · rw [Finset.sum_eq_single e]
    · rw [Function.update_self]
      simp [h]
    · intro x _ hxe
      rw [Function.update_of_ne hxe, sub_self]
    · intro hnot
      exact absurd (mem_filter.mpr ⟨mem_univ e, h⟩) hnot
  · simp only [h, ↓reduceIte]
    refine Finset.sum_eq_zero fun x hx => ?_
    have hxe : x ≠ e := fun hxe => h (hxe ▸ (mem_filter.mp hx).right)
    rw [Function.update_of_ne hxe, sub_self]

private theorem sum_flowOut_sub_flowIn [DecidableEq V] [Fintype E]
    [AddCommGroup H] (G : EdgeGraph V E) (f : E → H) (S : Finset V) :
    ∑ v ∈ S, (flowOut G f v - flowIn G f v) =
      (∑ e ∈ univ.filter (fun e => (G.ends e).fst ∈ S ∧ (G.ends e).snd ∉ S), f e) -
      (∑ e ∈ univ.filter (fun e => (G.ends e).fst ∉ S ∧ (G.ends e).snd ∈ S), f e) := by
  classical
  have hout := sum_flowEnd Prod.fst G f S
  have hin := sum_flowEnd Prod.snd G f S
  change ∑ v ∈ S, flowOut G f v = _ at hout
  change ∑ v ∈ S, flowIn G f v = _ at hin
  have hsplit_out :
      univ.filter (fun e => (G.ends e).fst ∈ S) =
        univ.filter (fun e => (G.ends e).fst ∈ S ∧ (G.ends e).snd ∈ S) ∪
        univ.filter (fun e => (G.ends e).fst ∈ S ∧ (G.ends e).snd ∉ S) := by
    ext e
    simp only [mem_union, mem_filter, mem_univ, true_and]
    tauto
  have hdisj_out : Disjoint (univ.filter fun e => (G.ends e).fst ∈ S ∧ (G.ends e).snd ∈ S)
      (univ.filter fun e => (G.ends e).fst ∈ S ∧ (G.ends e).snd ∉ S) := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    obtain ⟨_, h1b⟩ := (mem_filter.mp h1).right
    obtain ⟨_, h2b⟩ := (mem_filter.mp h2).right
    exact h2b h1b
  have hsplit_in :
      univ.filter (fun e => (G.ends e).snd ∈ S) =
        univ.filter (fun e => (G.ends e).fst ∈ S ∧ (G.ends e).snd ∈ S) ∪
        univ.filter (fun e => (G.ends e).fst ∉ S ∧ (G.ends e).snd ∈ S) := by
    ext e
    simp only [mem_union, mem_filter, mem_univ, true_and]
    tauto
  have hdisj_in : Disjoint (univ.filter fun e => (G.ends e).fst ∈ S ∧ (G.ends e).snd ∈ S)
      (univ.filter fun e => (G.ends e).fst ∉ S ∧ (G.ends e).snd ∈ S) := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    obtain ⟨h1a, _⟩ := (mem_filter.mp h1).right
    obtain ⟨h2a, _⟩ := (mem_filter.mp h2).right
    exact h2a h1a
  rw [Finset.sum_sub_distrib, hout, hin, hsplit_out, hsplit_in,
    Finset.sum_union hdisj_out, Finset.sum_union hdisj_in]
  abel

private theorem sum_univ_flowOut_sub_flowIn [Fintype V] [DecidableEq V] [Fintype E]
    [AddCommGroup H] (G : EdgeGraph V E) (f : E → H) :
    ∑ v : V, (flowOut G f v - flowIn G f v) = 0 := by
  rw [sum_flowOut_sub_flowIn]
  simp

private theorem card_nowhereZeroFlows_isEmpty [Fintype V] [DecidableEq V] [Fintype E]
    [DecidableEq E] [AddCommGroup H] [Fintype H] [DecidableEq H] [IsEmpty E]
    (G : EdgeGraph V E) :
    ((univ.filter (IsNowhereZeroFlow (H := H) G)).card : ℤ) = 1 := by
  have huniv : univ.filter (IsNowhereZeroFlow (H := H) G) = {isEmptyElim} := by
    ext f
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · intro _
      funext e
      exact isEmptyElim e
    · rintro rfl
      exact ⟨fun v => by simp [eq_empty_of_isEmpty], fun e => isEmptyElim e⟩
  rw [huniv, card_singleton, Nat.cast_one]

private theorem card_nowhereZeroFlows_isLoop [Fintype V] [DecidableEq V] [Fintype E]
    [DecidableEq E] [AddCommGroup H] [Fintype H] [DecidableEq H]
    (G : EdgeGraph V E) {e : E} (he : IsLoop G e) :
    ((univ.filter (IsNowhereZeroFlow (H := H) G)).card : ℤ) =
      ((Fintype.card H : ℤ) - 1) *
        ((univ.filter (IsNowhereZeroFlow (H := H) (deleteEdge G e))).card : ℤ) := by
  have hiff (f : E → H) :
      IsNowhereZeroFlow G f ↔
        f e ≠ 0 ∧ IsNowhereZeroFlow (deleteEdge G e) (fun e' => f e'.val) := by
    have hout_eq (v : V) :
        flowOut G f v = (if (G.ends e).fst = v then f e else 0) +
          flowOut (deleteEdge G e) (fun e' => f e'.val) v :=
      flowEnd_deleteEdge_split Prod.fst G e f v
    have hin_eq (v : V) :
        flowIn G f v = (if (G.ends e).snd = v then f e else 0) +
          flowIn (deleteEdge G e) (fun e' => f e'.val) v :=
      flowEnd_deleteEdge_split Prod.snd G e f v
    constructor
    · rintro ⟨hkir, hnz⟩
      refine ⟨hnz e, ⟨fun v => ?_, fun e' => hnz e'.val⟩⟩
      have hv := hkir v
      change flowOut G f v = flowIn G f v at hv
      rw [hout_eq v, hin_eq v, he] at hv
      exact add_left_cancel hv
    · rintro ⟨hne, ⟨hkir, hnz⟩⟩
      refine ⟨fun v => ?_, fun x => if hx : x = e then hx ▸ hne else hnz ⟨x, hx⟩⟩
      change flowOut G f v = flowIn G f v
      rw [hout_eq v, hin_eq v, he]
      exact congrArg _ (hkir v)
  let eqv : {f : E → H // IsNowhereZeroFlow G f} ≃
      {a : H // a ≠ 0} × {f' : {e' : E // e' ≠ e} → H // IsNowhereZeroFlow (deleteEdge G e) f'} :=
    { toFun := fun ⟨f, hf⟩ =>
        let h := (hiff f).mp hf
        (⟨f e, h.left⟩, ⟨fun e' => f e'.val, h.right⟩)
      invFun := fun ⟨⟨a, ha⟩, ⟨f', hf'⟩⟩ =>
        ⟨fun x => if hx : x = e then a else f' ⟨x, hx⟩, (hiff _).mpr
          ⟨by simp [ha], by
            have heq : (fun e' : {e' : E // e' ≠ e} =>
                if hx : e'.val = e then a else f' ⟨e'.val, hx⟩) = f' := by
              funext ⟨x, hx⟩
              simp [hx]
            rw [heq]
            exact hf'⟩⟩
      left_inv := fun ⟨f, _⟩ => Subtype.ext (funext fun x => by by_cases h : x = e <;> simp [h])
      right_inv := fun ⟨⟨a, _⟩, ⟨f', _⟩⟩ => by
        refine Prod.ext (Subtype.ext (by simp)) (Subtype.ext (funext fun ⟨x, hx⟩ => by simp [hx])) }
  have hcard : (univ.filter (IsNowhereZeroFlow (H := H) G)).card =
      (Fintype.card H - 1) * (univ.filter (IsNowhereZeroFlow (H := H) (deleteEdge G e))).card := by
    rw [← Fintype.card_subtype, Fintype.card_congr eqv, Fintype.card_prod,
      Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_subtype]
  have hH1 : 1 ≤ Fintype.card H := Fintype.card_pos_iff.mpr ⟨0⟩
  have hcast : ((univ.filter (IsNowhereZeroFlow (H := H) G)).card : ℤ) =
      (((Fintype.card H - 1 : ℕ) *
        (univ.filter (IsNowhereZeroFlow (H := H) (deleteEdge G e))).card : ℕ) : ℤ) :=
    congrArg Nat.cast hcard
  rw [hcast, Nat.cast_mul, Nat.cast_sub hH1, Nat.cast_one]

private theorem card_nowhereZeroFlows_isBridge [Fintype V] [DecidableEq V] [Fintype E]
    [DecidableEq E] [AddCommGroup H] [Fintype H] [DecidableEq H]
    (G : EdgeGraph V E) {e : E} (he : IsBridge G e) :
    ((univ.filter (IsNowhereZeroFlow (H := H) G)).card : ℤ) = 0 := by
  have hemp : univ.filter (IsNowhereZeroFlow (H := H) G) = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro f hf
    obtain ⟨hkir, hnz⟩ := (mem_filter.mp hf).right
    let S : Finset V := univ.filter fun w => EdgeConn G (univ.erase e) w (G.ends e).fst
    have hsum0 : ∑ v ∈ S, (flowOut G f v - flowIn G f v) = 0 :=
      Finset.sum_eq_zero fun v _ => sub_eq_zero.mpr (hkir v)
    rw [sum_flowOut_sub_flowIn] at hsum0
    have hcross_out : univ.filter (fun x : E => (G.ends x).fst ∈ S ∧ (G.ends x).snd ∉ S) = {e} := by
      ext x
      simp only [mem_filter, mem_univ, true_and, mem_singleton, S]
      constructor
      · rintro ⟨h1, h2⟩
        by_contra hxe
        have hadj : EdgeAdj G (univ.erase e) (G.ends x).fst (G.ends x).snd :=
          ⟨x, mem_erase.mpr ⟨hxe, mem_univ x⟩, Or.inl Prod.mk.eta.symm⟩
        exact h2 (Relation.EqvGen.trans _ _ _
          (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ hadj)) h1)
      · rintro rfl
        exact ⟨Relation.EqvGen.refl _, fun hc => he (Relation.EqvGen.symm _ _ hc)⟩
    have hcross_in : univ.filter (fun x : E => (G.ends x).fst ∉ S ∧ (G.ends x).snd ∈ S) = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro x hx
      obtain ⟨h1, h2⟩ := (mem_filter.mp hx).right
      simp only [mem_filter, mem_univ, true_and, S] at h1 h2
      by_cases hxe : x = e
      · subst hxe
        exact h1 (Relation.EqvGen.refl _)
      · have hadj : EdgeAdj G (univ.erase e) (G.ends x).fst (G.ends x).snd :=
          ⟨x, mem_erase.mpr ⟨hxe, mem_univ x⟩, Or.inl Prod.mk.eta.symm⟩
        exact h1 (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ hadj) h2)
    rw [hcross_out, hcross_in, Finset.sum_singleton, Finset.sum_empty, sub_zero] at hsum0
    exact hnz e hsum0
  rw [hemp, card_empty, Nat.cast_zero]

private theorem card_nowhereZeroFlows_isOrdinary [Fintype V] [DecidableEq V] [Fintype E]
    [DecidableEq E] [AddCommGroup H] [Fintype H] [DecidableEq H]
    (G : EdgeGraph V E) {e : E} (he : IsOrdinary G e) :
    ((univ.filter (IsNowhereZeroFlow (H := H) G)).card : ℤ) =
      (-1 : ℤ) * ((univ.filter (IsNowhereZeroFlow (H := H) (deleteEdge G e))).card : ℤ) +
      (1 : ℤ) * ((univ.filter (IsNowhereZeroFlow (H := H) (contractEdge G e))).card : ℤ) := by
  let u := (G.ends e).fst
  let v := (G.ends e).snd
  have huv : u ≠ v := he.not_loop
  have heconn_sing := edgeConn_singleton_iff G e
  -- Phase 1: Relate outflow and inflow on `G / e`, `G \ e`, and `G`.
  have hq_out_other (f' : {e' : E // e' ≠ e} → H) {w : V} (hwu : w ≠ u) (hwv : w ≠ v) :
      flowOut (contractEdge G e) f' (Quotient.mk _ w) = flowOut (deleteEdge G e) f' w :=
    flowEnd_contractEdge_other (fun p => p.fst) (fun _ _ => rfl) G f' hwu hwv
  have hq_in_other (f' : {e' : E // e' ≠ e} → H) {w : V} (hwu : w ≠ u) (hwv : w ≠ v) :
      flowIn (contractEdge G e) f' (Quotient.mk _ w) = flowIn (deleteEdge G e) f' w :=
    flowEnd_contractEdge_other (fun p => p.snd) (fun _ _ => rfl) G f' hwu hwv
  have hq_out_uv (f' : {e' : E // e' ≠ e} → H) :
      flowOut (contractEdge G e) f' (Quotient.mk _ u) =
        flowOut (deleteEdge G e) f' u + flowOut (deleteEdge G e) f' v :=
    flowEnd_contractEdge_uv (fun p => p.fst) (fun _ _ => rfl) G huv f'
  have hq_in_uv (f' : {e' : E // e' ≠ e} → H) :
      flowIn (contractEdge G e) f' (Quotient.mk _ u) =
        flowIn (deleteEdge G e) f' u + flowIn (deleteEdge G e) f' v :=
    flowEnd_contractEdge_uv (fun p => p.snd) (fun _ _ => rfl) G huv f'
  have hout_G (f : E → H) (w : V) :
      flowOut G f w = (if u = w then f e else 0) +
        flowOut (deleteEdge G e) (fun x => f x.val) w :=
    flowEnd_deleteEdge_split Prod.fst G e f w
  have hin_G (f : E → H) (w : V) :
      flowIn G f w = (if v = w then f e else 0) +
        flowIn (deleteEdge G e) (fun x => f x.val) w :=
    flowEnd_deleteEdge_split Prod.snd G e f w
  have hkir_con_iff (f' : {e' : E // e' ≠ e} → H) :
      (∀ q, flowOut (contractEdge G e) f' q = flowIn (contractEdge G e) f' q) ↔
        (flowOut (deleteEdge G e) f' u + flowOut (deleteEdge G e) f' v =
          flowIn (deleteEdge G e) f' u + flowIn (deleteEdge G e) f' v) ∧
        (∀ w : V, w ≠ u → w ≠ v →
          flowOut (deleteEdge G e) f' w = flowIn (deleteEdge G e) f' w) := by
    have hqvu : Quotient.mk (connSetoid G {e}) v = Quotient.mk (connSetoid G {e}) u :=
      Quotient.sound ((heconn_sing v u).mpr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
    constructor
    · intro hkir
      refine ⟨by have h := hkir (Quotient.mk _ u); rwa [hq_out_uv, hq_in_uv] at h,
        fun w hwu hwv => by
          have h := hkir (Quotient.mk _ w)
          rwa [hq_out_other f' hwu hwv, hq_in_other f' hwu hwv] at h⟩
    · rintro ⟨huv_k, hother⟩ q
      refine Quotient.inductionOn q fun w => ?_
      by_cases hwu : w = u
      · subst hwu
        rwa [hq_out_uv, hq_in_uv]
      · by_cases hwv : w = v
        · subst hwv
          rwa [hqvu, hq_out_uv, hq_in_uv]
        · rw [hq_out_other f' hwu hwv, hq_in_other f' hwu hwv]
          exact hother w hwu hwv
  -- Phase 2: Split flows on `G / e` by whether the forced edge value `δ f'` on `e` vanishes.
  let δ (f' : {e' : E // e' ≠ e} → H) : H :=
    flowIn (deleteEdge G e) f' u - flowOut (deleteEdge G e) f' u
  have hpart : univ.filter (IsNowhereZeroFlow (H := H) (contractEdge G e)) =
      (univ.filter fun f' => IsNowhereZeroFlow (contractEdge G e) f' ∧ δ f' = 0) ∪
      (univ.filter fun f' => IsNowhereZeroFlow (contractEdge G e) f' ∧ δ f' ≠ 0) := by
    ext f'
    simp only [mem_union, mem_filter, mem_univ, true_and]
    tauto
  have hdisj : Disjoint
      (univ.filter fun f' => IsNowhereZeroFlow (contractEdge G e) f' ∧ δ f' = 0)
      (univ.filter fun f' => IsNowhereZeroFlow (contractEdge G e) f' ∧ δ f' ≠ 0) := by
    rw [Finset.disjoint_left]
    intro f' h1 h2
    obtain ⟨_, hδ0⟩ := (mem_filter.mp h1).right
    obtain ⟨_, hδne⟩ := (mem_filter.mp h2).right
    exact hδne hδ0
  have hdel_eq :
      (univ.filter fun f' => IsNowhereZeroFlow (contractEdge G e) f' ∧ δ f' = 0) =
        univ.filter (IsNowhereZeroFlow (H := H) (deleteEdge G e)) := by
    ext f'
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨⟨hkir, hnz⟩, hδ⟩
      obtain ⟨huv_k, hother⟩ := (hkir_con_iff f').mp hkir
      have hu : flowOut (deleteEdge G e) f' u = flowIn (deleteEdge G e) f' u :=
        (sub_eq_zero.mp hδ).symm
      refine ⟨fun w => ?_, hnz⟩
      by_cases hwu : w = u
      · exact hwu ▸ hu
      · by_cases hwv : w = v
        · rw [hu] at huv_k
          exact hwv ▸ add_left_cancel huv_k
        · exact hother w hwu hwv
    · rintro ⟨hkir, hnz⟩
      exact ⟨⟨(hkir_con_iff f').mpr ⟨congrArg₂ (· + ·) (hkir u) (hkir v),
          fun w _ _ => hkir w⟩, hnz⟩, sub_eq_zero.mpr (hkir u).symm⟩
  -- Phase 3: Biject flows on `G / e` with `δ f' ≠ 0` against nowhere-zero flows on `G`.
  have hG_card :
      (univ.filter fun f' => IsNowhereZeroFlow (contractEdge G e) f' ∧ δ f' ≠ 0).card =
        (univ.filter (IsNowhereZeroFlow (H := H) G)).card := by
    refine Finset.card_bij
      (fun f' _ => fun x : E => if hx : x = e then δ f' else f' ⟨x, hx⟩)
      (fun f' hf' => by
        obtain ⟨⟨hkir, hnz⟩, hδ⟩ := (mem_filter.mp hf').right
        obtain ⟨huv_k, hother⟩ := (hkir_con_iff f').mp hkir
        have hres : (fun x : {e' : E // e' ≠ e} =>
            if hx : x.val = e then δ f' else f' ⟨x.val, hx⟩) = f' :=
          funext fun ⟨_, hx⟩ => by simp [hx]
        rw [mem_filter]
        refine ⟨mem_univ _, ⟨fun w => ?_, fun x => if hx : x = e then by simp [hx, hδ] else by
            simp [hx, hnz ⟨x, hx⟩]⟩⟩
        change flowOut G _ w = flowIn G _ w
        rw [hout_G, hin_G, hres]
        simp only [↓reduceDIte]
        by_cases hwu : w = u
        · subst hwu
          simp only [↓reduceIte, huv.symm, zero_add, δ]
          abel
        · by_cases hwv : w = v
          · subst hwv
            simp only [huv, ↓reduceIte, zero_add, δ]
            exact eq_add_of_sub_eq (by
              calc flowOut (deleteEdge G e) f' v - flowIn (deleteEdge G e) f' v
                  = (flowOut (deleteEdge G e) f' u + flowOut (deleteEdge G e) f' v) -
                      flowOut (deleteEdge G e) f' u - flowIn (deleteEdge G e) f' v := by abel
                _ = (flowIn (deleteEdge G e) f' u + flowIn (deleteEdge G e) f' v) -
                      flowOut (deleteEdge G e) f' u - flowIn (deleteEdge G e) f' v := by rw [huv_k]
                _ = flowIn (deleteEdge G e) f' u - flowOut (deleteEdge G e) f' u := by abel)
          · simp only [Ne.symm hwu, Ne.symm hwv, ↓reduceIte, zero_add]
            exact hother w hwu hwv)
      (fun _ _ _ _ h => funext fun ⟨x, hx⟩ => by simpa [hx] using congrFun h x)
      (fun f hf => by
        obtain ⟨hkir, hnz⟩ := (mem_filter.mp hf).right
        let f' : {e' : E // e' ≠ e} → H := fun x => f x.val
        have hkir_w (w : V) :
            (if u = w then f e else 0) + flowOut (deleteEdge G e) f' w =
              (if v = w then f e else 0) + flowIn (deleteEdge G e) f' w := by
          have hw := hkir w
          change flowOut G f w = flowIn G f w at hw
          rwa [hout_G f w, hin_G f w] at hw
        have hu := hkir_w u
        have hv := hkir_w v
        simp only [↓reduceIte, huv, huv.symm, zero_add] at hu hv
        have hfe : f e = δ f' := eq_sub_of_add_eq hu
        refine ⟨f', mem_filter.mpr ⟨mem_univ _, ⟨⟨(hkir_con_iff f').mpr ⟨?_, fun w hwu hwv => ?_⟩,
            fun x => hnz x.val⟩, hfe ▸ hnz e⟩⟩,
          funext fun x => by split_ifs with hx <;> simp [hx, hfe, f']⟩
        · calc flowOut (deleteEdge G e) f' u + flowOut (deleteEdge G e) f' v
              = flowOut (deleteEdge G e) f' u + (f e + flowIn (deleteEdge G e) f' v) := by rw [hv]
            _ = (f e + flowOut (deleteEdge G e) f' u) + flowIn (deleteEdge G e) f' v := by abel
            _ = flowIn (deleteEdge G e) f' u + flowIn (deleteEdge G e) f' v := by rw [hu]
        · simpa only [Ne.symm hwu, Ne.symm hwv, ↓reduceIte, zero_add] using hkir_w w)
  have hsum_card :
      (univ.filter (IsNowhereZeroFlow (H := H) (contractEdge G e))).card =
        (univ.filter (IsNowhereZeroFlow (H := H) (deleteEdge G e))).card +
        (univ.filter (IsNowhereZeroFlow (H := H) G)).card := by
    rw [hpart, card_union_of_disjoint hdisj, hdel_eq, hG_card]
  have hcast : ((univ.filter (IsNowhereZeroFlow (H := H) (contractEdge G e))).card : ℤ) =
      ((univ.filter (IsNowhereZeroFlow (H := H) (deleteEdge G e))).card : ℤ) +
      ((univ.filter (IsNowhereZeroFlow (H := H) G)).card : ℤ) := by
    exact_mod_cast hsum_card
  linarith

/-- **Tutte's (1954) group-independent nowhere-zero `H`-flow theorem**: over every finite abelian
group `H`, the number of nowhere-zero `H`-flows depends only on `|H|` and equals
`(-1) ^ n(G) * T_G(0, 1 - |H|)`. -/
theorem card_nowhereZeroFlows_eq_tuttePoly [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [AddCommGroup H] [Fintype H] [DecidableEq H] (G : EdgeGraph V E) :
    ((univ.filter (IsNowhereZeroFlow (H := H) G)).card : ℤ) =
      (-1 : ℤ) ^ edgeNullity G univ *
        MvPolynomial.eval ![0, 1 - (Fintype.card H : ℤ)] (tuttePoly G) := by
  have hrec := eq_tutteRecipeEval (R := ℤ) (-1) 1 0 ((Fintype.card H : ℤ) - 1)
    (fun {W F} _ _ _ _ G' => ((univ.filter (IsNowhereZeroFlow (H := H) G')).card : ℤ))
    (fun G' => card_nowhereZeroFlows_isEmpty (H := H) G')
    (fun G' _ h => card_nowhereZeroFlows_isLoop (H := H) G' h)
    (fun G' _ h => by rw [card_nowhereZeroFlows_isBridge (H := H) G' h, zero_mul])
    (fun G' _ h => card_nowhereZeroFlows_isOrdinary (H := H) G' h)
    G
  rw [hrec, tutteRecipeEval]
  simp only [Int.cast_id]
  rw [Finset.sum_range_succ']
  have hpos_zero : ∑ k ∈ range (edgeRank G univ),
      ∑ j ∈ range (edgeNullity G univ + 1),
        (tuttePoly G).coeff (Finsupp.single 0 (k + 1) + Finsupp.single 1 j) *
          (0 : ℤ) ^ (k + 1) * ((Fintype.card H : ℤ) - 1) ^ j *
          (-1 : ℤ) ^ (edgeNullity G univ - j) * (1 : ℤ) ^ (edgeRank G univ - (k + 1)) = 0 := by
    refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun j _ => ?_
    simp [zero_pow (Nat.succ_ne_zero k)]
  rw [hpos_zero, zero_add]
  have heval_eq :
      MvPolynomial.eval ![0, 1 - (Fintype.card H : ℤ)] (tuttePoly G) =
        ∑ j ∈ range (edgeNullity G univ + 1),
          (tuttePoly G).coeff (Finsupp.single 1 j) * (1 - (Fintype.card H : ℤ)) ^ j := by
    rw [MvPolynomial.eval_eq']
    let S := (range (edgeNullity G univ + 1)).image (Finsupp.single (1 : Fin 2))
    have hsum_S : ∑ d ∈ (tuttePoly G).support,
        (tuttePoly G).coeff d * ∏ i : Fin 2, (![0, 1 - (Fintype.card H : ℤ)] i) ^ d i =
        ∑ d ∈ S, (tuttePoly G).coeff d *
          ∏ i : Fin 2, (![0, 1 - (Fintype.card H : ℤ)] i) ^ d i := by
      calc ∑ d ∈ (tuttePoly G).support,
            (tuttePoly G).coeff d * ∏ i : Fin 2, (![0, 1 - (Fintype.card H : ℤ)] i) ^ d i
          = ∑ d ∈ (tuttePoly G).support ∩ S,
              (tuttePoly G).coeff d * ∏ i : Fin 2, (![0, 1 - (Fintype.card H : ℤ)] i) ^ d i := by
            symm
            refine Finset.sum_subset_zero_on_sdiff inter_subset_left (fun d hd => ?_)
              (fun _ _ => rfl)
            rw [mem_sdiff, mem_inter] at hd
            have hmem : d ∈ (tuttePoly G).support := hd.left
            have hnotS : d ∉ S := fun h => hd.right ⟨hmem, h⟩
            have hdeg := degree_bounds_of_coeff_tuttePoly_ne_zero G
              (MvPolynomial.mem_support_iff.mp hmem)
            have hd0 : d 0 ≠ 0 := by
              intro h0
              apply hnotS
              rw [mem_image]
              refine ⟨d 1, mem_range.mpr (Nat.lt_succ_of_le hdeg.right), ?_⟩
              ext i
              fin_cases i <;> simp [h0]
            have hprod : ∏ i : Fin 2, (![(0 : ℤ), 1 - (Fintype.card H : ℤ)] i) ^ d i = 0 := by
              refine Finset.prod_eq_zero (mem_univ (0 : Fin 2)) ?_
              simp only [Matrix.cons_val_zero, zero_pow hd0]
            rw [hprod, mul_zero]
        _ = ∑ d ∈ S, (tuttePoly G).coeff d *
              ∏ i : Fin 2, (![0, 1 - (Fintype.card H : ℤ)] i) ^ d i := by
            refine Finset.sum_subset_zero_on_sdiff inter_subset_right (fun d hd => ?_)
              (fun _ _ => rfl)
            rw [mem_sdiff, mem_inter] at hd
            have hnot : d ∉ (tuttePoly G).support := fun h => hd.right ⟨h, hd.left⟩
            simp only [MvPolynomial.mem_support_iff, ne_eq, Decidable.not_not] at hnot
            simp [hnot]
    rw [hsum_S, Finset.sum_image (fun a _ b _ h => by
      have := DFunLike.congr_fun h 1
      simpa using this)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Fin.prod_univ_two]
    simp
  rw [heval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj_le : j ≤ edgeNullity G univ := Nat.lt_succ_iff.mp (mem_range.mp hj)
  simp only [Finsupp.single_zero, zero_add, pow_zero, mul_one, one_pow]
  have h1 : (1 - (Fintype.card H : ℤ)) = (-1 : ℤ) * ((Fintype.card H : ℤ) - 1) := by ring
  rw [h1, mul_pow]
  have hpow : (-1 : ℤ) ^ edgeNullity G univ * (-1 : ℤ) ^ j =
      (-1 : ℤ) ^ (edgeNullity G univ - j) := by
    have hsplit : edgeNullity G univ = (edgeNullity G univ - j) + j :=
      (Nat.sub_add_cancel hj_le).symm
    conv_lhs => rw [hsplit, pow_add, mul_assoc, ← pow_add, ← two_mul, pow_mul]
    have hsq : (-1 : ℤ) ^ 2 = 1 := by decide
    rw [hsq, one_pow, mul_one]
  calc (tuttePoly G).coeff (Finsupp.single 1 j) * ((Fintype.card H : ℤ) - 1) ^ j *
          (-1 : ℤ) ^ (edgeNullity G univ - j)
      = (-1 : ℤ) ^ (edgeNullity G univ - j) *
          ((tuttePoly G).coeff (Finsupp.single 1 j) * ((Fintype.card H : ℤ) - 1) ^ j) := by ring
    _ = ((-1 : ℤ) ^ edgeNullity G univ * (-1 : ℤ) ^ j) *
          ((tuttePoly G).coeff (Finsupp.single 1 j) * ((Fintype.card H : ℤ) - 1) ^ j) := by
        rw [hpow]
    _ = (-1 : ℤ) ^ edgeNullity G univ *
          ((tuttePoly G).coeff (Finsupp.single 1 j) *
            ((-1 : ℤ) ^ j * ((Fintype.card H : ℤ) - 1) ^ j)) := by ring

/-! ### Integer Nowhere-Zero `k`-Flows -/

/-- Integer nowhere-zero `k`-flow (`0 < |f e| < k` and Kirchhoff conservation in `ℤ`). -/
structure IsIntNowhereZeroKFlow [DecidableEq V] [Fintype E]
    (G : EdgeGraph V E) (k : ℕ) (f : E → ℤ) : Prop where
  /-- Kirchhoff conservation in `ℤ`: outflow equals inflow at every vertex. -/
  kirchhoff : ∀ v : V,
    ∑ e ∈ univ.filter (fun e => (G.ends e).fst = v), f e =
      ∑ e ∈ univ.filter (fun e => (G.ends e).snd = v), f e
  /-- Every edge carries a nonzero integer value. -/
  nowhereZero : ∀ e : E, f e ≠ 0
  /-- Every edge value has absolute value strictly less than `k`. -/
  abs_lt : ∀ e : E, (f e).natAbs < k

private theorem exists_nodup_isChain_of_reflTransGen {α : Type*}
    {R : α → α → Prop} {s v : α} (hrt : Relation.ReflTransGen R s v) :
    ∃ vs : List α, vs.head? = some s ∧ vs.getLast? = some v ∧ vs.Nodup ∧ vs.IsChain R := by
  classical
  induction hrt with
  | refl => exact ⟨[s], rfl, rfl, List.nodup_singleton s, List.isChain_singleton s⟩
  | @tail b c _ hbc ih =>
    obtain ⟨vs, hhd, hlt, hnd, hch⟩ := ih
    by_cases hc : c ∈ vs
    · obtain ⟨i, hi, hvi⟩ := List.getElem_of_mem hc
      refine ⟨vs.take (i + 1), ?_, ?_, hnd.take, hch.take (i + 1)⟩
      · rw [List.head?_take]
        simp [hhd]
      · rw [List.getLast?_eq_getElem?, List.length_take, Nat.min_eq_left hi,
          Nat.succ_sub_one, List.getElem?_take_of_lt (Nat.lt_succ_self i),
          List.getElem?_eq_getElem hi, hvi]
    · refine ⟨vs ++ [c], ?_, by simp, ?_, ?_⟩
      · cases vs with
        | nil => simp at hhd
        | cons _ _ => simpa using hhd
      · rw [List.nodup_append]
        exact ⟨hnd, List.nodup_singleton c, fun x hx y hy => by
          rw [List.mem_singleton.mp hy]
          exact fun h => hc (h ▸ hx)⟩
      · rw [List.isChain_append]
        refine ⟨hch, List.isChain_singleton c, fun x hx y hy => ?_⟩
        rw [hlt, Option.mem_def, Option.some.injEq] at hx
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
        subst hx
        subst hy
        exact hbc

/-- Net excess `outflow - inflow` of an integer edge assignment at vertex `v`. -/
private def intFlowExcess [DecidableEq V] [Fintype E]
    (G : EdgeGraph V E) (f : E → ℤ) (v : V) : ℤ :=
  flowOut G f v - flowIn G f v

/-- Shift flow value on a single residual edge `e` by `±k`, preserving `0 < |f e| < k` and
transferring `k` units of excess from `a` to `b`. -/
private def pushEdgeVal (k : ℕ) (fwd : Bool) (x : ℤ) : ℤ :=
  if fwd then x - (k : ℤ) else x + (k : ℤ)

private theorem intFlow_push_edge [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : EdgeGraph V E) (k : ℕ) (g' : E → ℤ) (e : E) (a b : V) (fwd : Bool)
    (hends : if fwd then G.ends e = (a, b) else G.ends e = (b, a))
    (hsign : if fwd then 0 < g' e else g' e < 0)
    (hbd : (g' e).natAbs < k) :
    (pushEdgeVal k fwd (g' e) ≠ 0 ∧ (pushEdgeVal k fwd (g' e)).natAbs < k) ∧
      ∀ w : V, intFlowExcess G (Function.update g' e (pushEdgeVal k fwd (g' e))) w =
        intFlowExcess G g' w - (if w = a then (k : ℤ) else 0) +
          (if w = b then (k : ℤ) else 0) := by
  let val := pushEdgeVal k fwd (g' e)
  have hnz_bd : val ≠ 0 ∧ val.natAbs < k := by
    dsimp only [val, pushEdgeVal]
    cases fwd <;> simp only [↓reduceIte, Bool.false_eq_true] at hsign ⊢ <;> omega
  refine ⟨hnz_bd, fun w => ?_⟩
  have hdiff_out : flowOut G (Function.update g' e val) w - flowOut G g' w =
      if (G.ends e).fst = w then (if fwd then -(k : ℤ) else (k : ℤ)) else 0 := by
    have h := flowEnd_update_sub Prod.fst G g' e val w
    change flowOut G (Function.update g' e val) w - flowOut G g' w = _ at h
    rw [h]
    dsimp only [val, pushEdgeVal]
    cases fwd <;> simp
  have hdiff_in : flowIn G (Function.update g' e val) w - flowIn G g' w =
      if (G.ends e).snd = w then (if fwd then -(k : ℤ) else (k : ℤ)) else 0 := by
    have h := flowEnd_update_sub Prod.snd G g' e val w
    change flowIn G (Function.update g' e val) w - flowIn G g' w = _ at h
    rw [h]
    dsimp only [val, pushEdgeVal]
    cases fwd <;> simp
  have hstep : intFlowExcess G (Function.update g' e val) w - intFlowExcess G g' w =
      (flowOut G (Function.update g' e val) w - flowOut G g' w) -
        (flowIn G (Function.update g' e val) w - flowIn G g' w) := by
    unfold intFlowExcess
    abel
  rw [hdiff_out, hdiff_in] at hstep
  have heq_w : ∀ x : V, (x = w) ↔ (w = x) := fun _ => eq_comm
  cases fwd <;>
    (simp only [Bool.false_eq_true, ↓reduceIte] at hends hstep
     rw [(Prod.ext_iff.mp hends).1, (Prod.ext_iff.mp hends).2] at hstep
     simp only [heq_w] at hstep
     split_ifs at hstep ⊢ <;> linarith)

/-- Residual digraph relation for an integer assignment `f`: `a → b` if some edge can shift `k`
units of excess from `a` to `b` while keeping its flow value in `(-k, k) \ {0}`. -/
private def ResidualEdge (G : EdgeGraph V E) (f : E → ℤ) (a b : V) : Prop :=
  ∃ e : E, (G.ends e = (a, b) ∧ 0 < f e) ∨ (G.ends e = (b, a) ∧ f e < 0)

private theorem intFlow_push_chain [DecidableEq V] [Fintype E]
    (G : EdgeGraph V E) (k : ℕ) (f : E → ℤ)
    (hf_bd : ∀ e : E, f e ≠ 0 ∧ (f e).natAbs < k) :
    ∀ (vs : List V) (a b : V),
      vs.head? = some a → vs.getLast? = some b → vs.Nodup → vs.IsChain (ResidualEdge G f) →
      ∃ f' : E → ℤ,
        (∀ e : E, f' e ≠ 0 ∧ (f' e).natAbs < k) ∧
        (∀ e : E, ((G.ends e).fst ∉ vs ∨ (G.ends e).snd ∉ vs) → f' e = f e) ∧
        (∀ w : V, intFlowExcess G f' w =
          intFlowExcess G f w - (if w = a then (k : ℤ) else 0) +
            (if w = b then (k : ℤ) else 0)) := by
  classical
  intro vs
  induction vs with
  | nil =>
    intro a _ h
    simp at h
  | cons x rest ih =>
    intro a b hhead hlast hnd hch
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    cases rest with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      subst hlast
      exact ⟨f, hf_bd, fun _ _ => rfl, fun _ => by abel⟩
    | cons y ys =>
      rw [List.nodup_cons] at hnd
      rw [List.isChain_cons_cons] at hch
      have hlast' : (y :: ys).getLast? = some b := by simpa using hlast
      obtain ⟨f₁, hf1_bd, hf1_eq, hf1_exc⟩ := ih y b rfl hlast' hnd.2 hch.2
      obtain ⟨e, he_res⟩ := hch.1
      have he_untouched : f₁ e = f e := hf1_eq e (he_res.elim
        (fun h => Or.inl (by rw [(Prod.ext_iff.mp h.1).1]; exact hnd.1))
        (fun h => Or.inr (by rw [(Prod.ext_iff.mp h.1).2]; exact hnd.1)))
      obtain ⟨fwd, hends, hsign⟩ : ∃ fwd : Bool,
          (if fwd then G.ends e = (x, y) else G.ends e = (y, x)) ∧
          (if fwd then 0 < f₁ e else f₁ e < 0) :=
        he_res.elim
          (fun ⟨h, hp⟩ => ⟨true, h, by simpa [he_untouched] using hp⟩)
          (fun ⟨h, hn⟩ => ⟨false, h, by simpa [he_untouched] using hn⟩)
      obtain ⟨hbd_e, hexc⟩ := intFlow_push_edge G k f₁ e x y fwd hends hsign (hf1_bd e).2
      refine ⟨Function.update f₁ e (pushEdgeVal k fwd (f₁ e)),
        fun e' => if h : e' = e then by subst h; rw [Function.update_self]; exact hbd_e else by
          rw [Function.update_of_ne h]
          exact hf1_bd e',
        fun e' he' => ?_, fun w => by rw [hexc w, hf1_exc w]; abel⟩
      have hne : e' ≠ e := by
        rintro rfl
        cases fwd <;> simp only [Bool.false_eq_true, ↓reduceIte] at hends <;>
          rcases he' with h | h <;>
          [exact h ((Prod.ext_iff.mp hends).1 ▸ List.mem_cons_of_mem x List.mem_cons_self);
           exact h ((Prod.ext_iff.mp hends).2 ▸ List.mem_cons_self);
           exact h ((Prod.ext_iff.mp hends).1 ▸ List.mem_cons_self);
           exact h ((Prod.ext_iff.mp hends).2 ▸ List.mem_cons_of_mem x List.mem_cons_self)]
      rw [Function.update_of_ne hne]
      exact hf1_eq e' (he'.imp (fun h hm => h (List.mem_cons_of_mem x hm))
        (fun h hm => h (List.mem_cons_of_mem x hm)))

/-- **Tutte's (1950) integer `k`-flow equivalence**: for `k ≥ 2`, `G` admits an integer
nowhere-zero `k`-flow iff `0 < (-1) ^ n(G) * T_G(0, 1 - k)`. -/
theorem exists_intNowhereZeroKFlow_iff [Fintype V] [DecidableEq V] [Fintype E]
    (G : EdgeGraph V E) {k : ℕ} (hk : 2 ≤ k) :
    (∃ f : E → ℤ, IsIntNowhereZeroKFlow G k f) ↔
      0 < (-1 : ℤ) ^ edgeNullity G univ * MvPolynomial.eval ![0, 1 - (k : ℤ)] (tuttePoly G) := by
  classical
  -- Phase 1: Reduce to existence of a nowhere-zero `ZMod k`-flow via Tutte's `H`-flow theorem.
  have : NeZero k := ⟨by omega⟩
  have hcard_zmod := card_nowhereZeroFlows_eq_tuttePoly (H := ZMod k) G
  rw [ZMod.card k] at hcard_zmod
  rw [← hcard_zmod]
  have hpos_iff :
      (0 : ℤ) < ((univ.filter (IsNowhereZeroFlow (H := ZMod k) G)).card : ℤ) ↔
        ∃ g : E → ZMod k, IsNowhereZeroFlow G g := by
    rw [Int.natCast_pos, Finset.card_pos]
    exact ⟨fun ⟨g, hg⟩ => ⟨g, (mem_filter.mp hg).right⟩,
      fun ⟨g, hg⟩ => ⟨g, mem_filter.mpr ⟨mem_univ g, hg⟩⟩⟩
  rw [hpos_iff]
  constructor
  · -- Forward direction: reduce an integer `k`-flow modulo `k`.
    rintro ⟨f, hkir, hnz, hlt⟩
    refine ⟨fun e => (f e : ZMod k), ⟨fun v => ?_, fun e he0 => ?_⟩⟩
    · have h := congrArg (Int.castRingHom (ZMod k)) (hkir v)
      simpa only [map_sum, Int.coe_castRingHom] using h
    · have hdvd : (k : ℤ) ∣ f e := (ZMod.intCast_zmod_eq_zero_iff_dvd (f e) k).mp he0
      have hdvd_nat : k ∣ (f e).natAbs := Int.natCast_dvd.mp hdvd
      have hpos : 0 < (f e).natAbs := Int.natAbs_pos.mpr (hnz e)
      have hle : k ≤ (f e).natAbs := Nat.le_of_dvd hpos hdvd_nat
      have := hlt e
      omega
  · -- Reverse direction: lift `g : E → ZMod k` to `ℤ` and minimize total vertex excess.
    rintro ⟨g, hkir_g, hnz_g⟩
    let Valid (f : E → ℤ) : Prop :=
      (∀ e : E, f e ≠ 0 ∧ (f e).natAbs < k) ∧ (∀ v : V, (k : ℤ) ∣ intFlowExcess G f v)
    let totExc (f : E → ℤ) : ℕ := ∑ v : V, (intFlowExcess G f v).natAbs
    let f₀ : E → ℤ := fun e => ((g e).val : ℤ)
    have hf₀_valid : Valid f₀ := by
      refine ⟨fun e => ?_, fun v => ?_⟩
      · have hval_pos : 0 < (g e).val := Nat.pos_of_ne_zero fun h0 =>
          hnz_g e (by rw [← ZMod.natCast_zmod_val (g e), h0]; simp)
        have hval_lt : (g e).val < k := ZMod.val_lt (g e)
        exact ⟨by dsimp only [f₀]; omega,
          by dsimp only [f₀]; rw [Int.natAbs_natCast]; exact hval_lt⟩
      · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        unfold intFlowExcess flowOut flowIn flowEnd
        simp only [Int.cast_sub, Int.cast_sum, f₀, Int.cast_natCast, ZMod.natCast_zmod_val]
        exact sub_eq_zero.mpr (hkir_g v)
    obtain ⟨f, hf_valid, hfm⟩ :=
      Nat.find_spec (⟨totExc f₀, f₀, hf₀_valid, rfl⟩ : ∃ m, ∃ f, Valid f ∧ totExc f = m)
    have hf_min : ∀ f', Valid f' → totExc f ≤ totExc f' := fun f' hf' => by
      rw [hfm]
      exact Nat.find_min' _ ⟨f', hf', rfl⟩
    by_cases hzero : totExc f = 0
    · refine ⟨f, fun v => ?_, fun e => (hf_valid.left e).left, fun e => (hf_valid.left e).right⟩
      have hv0 : (intFlowExcess G f v).natAbs = 0 :=
        Finset.sum_eq_zero_iff.mp hzero v (mem_univ v)
      exact sub_eq_zero.mp (Int.natAbs_eq_zero.mp hv0)
    · exfalso
      -- Phase 2: Find a source `s` with positive excess and a reachable sink `t` with `< 0` excess.
      have hsum_exc : ∑ v : V, intFlowExcess G f v = 0 := sum_univ_flowOut_sub_flowIn G f
      have hex_pos : ∃ s : V, 0 < intFlowExcess G f s := by
        by_contra hall
        push Not at hall
        have hall0 : ∀ v : V, intFlowExcess G f v = 0 := fun v => by
          have hle := hall v
          have hsum_le : ∑ w ∈ univ.erase v, intFlowExcess G f w ≤ 0 :=
            Finset.sum_nonpos fun w _ => hall w
          have hsplit : intFlowExcess G f v + ∑ w ∈ univ.erase v, intFlowExcess G f w = 0 := by
            rw [Finset.add_sum_erase univ _ (mem_univ v)]
            exact hsum_exc
          linarith
        apply hzero
        refine Finset.sum_eq_zero fun v _ => ?_
        rw [hall0 v]
        rfl
      obtain ⟨s, hs_pos⟩ := hex_pos
      let R : Finset V := univ.filter fun v => Relation.ReflTransGen (ResidualEdge G f) s v
      have hsR : s ∈ R := mem_filter.mpr ⟨mem_univ s, Relation.ReflTransGen.refl⟩
      have hex_neg : ∃ t ∈ R, intFlowExcess G f t < 0 := by
        by_contra hnone
        push Not at hnone
        have hpos_sum : 0 < ∑ v ∈ R, intFlowExcess G f v := by
          have hrest : 0 ≤ ∑ v ∈ R.erase s, intFlowExcess G f v :=
            Finset.sum_nonneg fun v hv => hnone v (mem_of_mem_erase hv)
          rw [← Finset.add_sum_erase R (intFlowExcess G f) hsR]
          linarith
        have hcut := sum_flowOut_sub_flowIn G f R
        have hout_le : ∑ e ∈ univ.filter (fun e => (G.ends e).fst ∈ R ∧ (G.ends e).snd ∉ R),
            f e ≤ 0 := by
          refine Finset.sum_nonpos fun e he => ?_
          obtain ⟨h1, h2⟩ := (mem_filter.mp he).right
          by_contra hgt
          push Not at hgt
          have hreach : Relation.ReflTransGen (ResidualEdge G f) s (G.ends e).snd :=
            Relation.ReflTransGen.tail (mem_filter.mp h1).right
              ⟨e, Or.inl ⟨Prod.mk.eta.symm, hgt⟩⟩
          exact h2 (mem_filter.mpr ⟨mem_univ _, hreach⟩)
        have hin_ge : 0 ≤ ∑ e ∈ univ.filter (fun e => (G.ends e).fst ∉ R ∧ (G.ends e).snd ∈ R),
            f e := by
          refine Finset.sum_nonneg fun e he => ?_
          obtain ⟨h1, h2⟩ := (mem_filter.mp he).right
          by_contra hlt
          push Not at hlt
          have hreach : Relation.ReflTransGen (ResidualEdge G f) s (G.ends e).fst :=
            Relation.ReflTransGen.tail (mem_filter.mp h2).right
              ⟨e, Or.inr ⟨Prod.mk.eta.symm, hlt⟩⟩
          exact h1 (mem_filter.mpr ⟨mem_univ _, hreach⟩)
        change ∑ v ∈ R, intFlowExcess G f v = _ at hcut
        linarith
      obtain ⟨t, htR, ht_neg⟩ := hex_neg
      -- Phase 3: Push `k` units along a simple `s → t` residual chain to strictly reduce `totExc`.
      obtain ⟨vs, hhd, hlt, hnd, hch⟩ :=
        exists_nodup_isChain_of_reflTransGen (mem_filter.mp htR).right
      obtain ⟨f', hf'_bd, _, hf'_exc⟩ :=
        intFlow_push_chain G k f hf_valid.left vs s t hhd hlt hnd hch
      have hf'_valid : Valid f' := by
        refine ⟨hf'_bd, fun w => ?_⟩
        rw [hf'_exc w]
        refine dvd_add (dvd_sub (hf_valid.right w) ?_) ?_
        · split_ifs <;> simp
        · split_ifs <;> simp
      have hst_ne : s ≠ t := fun h => by
        subst h
        linarith
      have hs_ge : (k : ℤ) ≤ intFlowExcess G f s := by
        obtain ⟨q, hq⟩ := hf_valid.right s
        have hqpos : 0 < q := by nlinarith
        nlinarith
      have ht_le : intFlowExcess G f t ≤ -(k : ℤ) := by
        obtain ⟨q, hq⟩ := hf_valid.right t
        have hqneg : q < 0 := by nlinarith
        nlinarith
      have hlt_tot : totExc f' < totExc f := by
        have hle_each : ∀ w : V,
            (intFlowExcess G f' w).natAbs ≤ (intFlowExcess G f w).natAbs := fun w => by
          rw [hf'_exc w]
          by_cases hws : w = s
          · subst hws
            simp only [↓reduceIte, hst_ne, add_zero]
            omega
          · by_cases hwt : w = t
            · subst hwt
              simp only [hws, ↓reduceIte, sub_zero]
              omega
            · simp only [hws, hwt, ↓reduceIte, sub_zero, add_zero, le_rfl]
        have hlt_s : (intFlowExcess G f' s).natAbs < (intFlowExcess G f s).natAbs := by
          rw [hf'_exc s]
          simp only [↓reduceIte, hst_ne, add_zero]
          omega
        exact Finset.sum_lt_sum (fun w _ => hle_each w) ⟨s, mem_univ s, hlt_s⟩
      exact absurd (hf_min f' hf'_valid) (not_le.mpr hlt_tot)

end TutteFlows

end Cslib.Combinatorics.TuttePolynomial
