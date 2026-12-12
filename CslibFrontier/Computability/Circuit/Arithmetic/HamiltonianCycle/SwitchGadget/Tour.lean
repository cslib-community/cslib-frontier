/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Arithmetic.HamiltonianCycle.SwitchGadget.Graph
import CslibFrontier.Foundations.Data.List.ConsecutivePairs

/-!
# Explicit Hamiltonian Tour Construction for the Switch-Gadget Graph

This module constructs the forward map of the exact weight-preserving bijection between active
pairs `(α, S)` (a Boolean assignment `α : Fin m → Bool` and an active internal-vertex set
`S : Finset (Fin k)` satisfying `G.IsActivePath α S`) and valid Hamiltonian cycles in the
switch-gadget graph `GatedDAG.hcMatrix G`.

For any `(α, S)`, the tour list `tourList G α S` concatenates three segments:

1. **DAG tour (`dagTour`)**: traverses `G.chainNodes S` from `src` to `snk`, inserting the forward
   switch triple `varSw r l 0 → 1 → 2` for each traversed gated edge and `dagIn i → dagOut i` for
   each active internal vertex `i ∈ S`.
2. **Variable-diamond tour (`varTour`)**: visits each variable diamond `r` left-to-right when
   `α r = true` (detouring in reverse through unused `r`-gated switches and bypassing used ones) or
   right-to-left when `α r = false` (detouring through every `r`-gated switch).
3. **Master-chain tour (`masterTour`)**: traverses each internal equality coupler `i`, bypassing
   `dagIn i → dagOut i` when `i ∈ S` and absorbing it when `i ∉ S`.

Converting `tourList G α S` via `List.formPerm` yields `buildTourPerm G α S`, which is shown to be
a `ValidCycle`, invert `(extractAssign, extractActive)`, and have cycle weight `G.pathWeight α S`.

## Main definitions

* `Cslib.Circuits.Arithmetic.GatedDAG.SwitchGadget.buildTourPerm`: explicit Hamiltonian cycle
  permutation built from an active pair `(α, S)` via `List.formPerm`.

## Main results

* `Cslib.Circuits.Arithmetic.GatedDAG.SwitchGadget.buildTourPerm_valid`: `buildTourPerm G α S` is a
  `ValidCycle` whenever `G.IsActivePath α S`.
* `Cslib.Circuits.Arithmetic.GatedDAG.SwitchGadget.extractAssign_buildTourPerm`:
  `extractAssign G (buildTourPerm G α S) = α`.
* `Cslib.Circuits.Arithmetic.GatedDAG.SwitchGadget.extractActive_buildTourPerm`:
  `extractActive G (buildTourPerm G α S) = S`.
* `Cslib.Circuits.Arithmetic.GatedDAG.SwitchGadget.prod_hcMatrix_buildTourPerm`: the matrix edge
  product of `buildTourPerm G α S` equals `G.pathWeight α S`.

## Implementation notes

* Duplicate-freeness of `tourList G α S` is deduced via `nodup_of_complete_length` from global
  coverage (`mem_tourList`) and exact cardinality accounting (`tourList_length`), avoiding
  quadratic pairwise disjointness proofs across vertex constructors.
* Every auxiliary tour builder, length lemma, and chain lemma stays `private`; only
  `buildTourPerm` and its four interface theorems are exported to the umbrella module.

## References

* [L. G. Valiant, *Completeness classes in algebra*][Valiant1979Algebra]
* [P. Bürgisser, *Completeness and Reduction in Algebraic Complexity Theory*][Burgisser2000],
  Chapter 2
-/

public section

namespace Cslib.Circuits.Arithmetic.GatedDAG.SwitchGadget

open MvPolynomial Finset Equiv

universe u

/-! ### 1. List-Tour and `List.formPerm` Helpers -/

section ListHelpers

private theorem formPerm_rel_of_isChain {V : Type*} [DecidableEq V] {R : V → V → Prop} :
    ∀ (L : List V) (_hnd : L.Nodup) (_hmem : ∀ x : V, x ∈ L) (hne : L ≠ []),
      List.IsChain R (L ++ [L.head hne]) → ∀ x : V, R x (L.formPerm x)
  | [], _, _, hne, _, _ => absurd rfl hne
  | a :: tl, hnd, hmem, _, hc, x => by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 (hmem x)
    have hstep := hc.getElem i (by
      simp only [List.length_append, List.length_singleton]
      omega)
    rw [List.getElem_append_left hi] at hstep
    by_cases hlt : i + 1 < (a :: tl).length
    · rw [List.formPerm_apply_lt_getElem (a :: tl) hnd i hlt]
      rwa [List.getElem_append_left hlt] at hstep
    · have hil : i = tl.length := by
        simp only [List.length_cons] at hi hlt
        omega
      subst hil
      rw [List.formPerm_apply_getElem_length]
      rw [List.getElem_append_right (by
        simp only [List.length_cons]
        omega)] at hstep
      simpa only [List.length_cons, Nat.sub_self, List.getElem_singleton, List.head_cons] using
        hstep

private theorem listEdgeProd_eq_prod_fin {V R : Type*} [CommSemiring R] (w : V → V → R) :
    ∀ (L : List V) (a : V),
      listEdgeProd w (L ++ [a]) =
        ∏ i : Fin L.length, w L[i.val] (if h : i.val + 1 < L.length then L[i.val + 1] else a)
  | [], a => by
    simp only [List.nil_append, listEdgeProd, List.length_nil, Finset.univ_eq_empty,
      Finset.prod_empty]
  | b :: rest, a => by
    rw [List.cons_append]
    cases rest with
    | nil =>
      simp only [List.nil_append, listEdgeProd, mul_one, List.length_singleton,
        Fin.prod_univ_one]
      rfl
    | cons c tl =>
      change w b c * listEdgeProd w ((c :: tl) ++ [a]) = _
      rw [listEdgeProd_eq_prod_fin w (c :: tl) a]
      symm
      let f : Fin ((c :: tl).length + 1) → R := fun i =>
        w (b :: c :: tl)[i.val]
          (if h : i.val + 1 < (b :: c :: tl).length then (b :: c :: tl)[i.val + 1] else a)
      change (∏ i : Fin ((c :: tl).length + 1), f i) = _
      rw [Fin.prod_univ_succ]
      refine congrArg (w b c * ·) (Finset.prod_congr rfl fun i _ => ?_)
      dsimp only [f]
      simp only [Fin.val_succ, List.getElem_cons_succ, List.length_cons,
        Nat.add_lt_add_iff_right]

private theorem formPerm_prod_eq_listEdgeProd {V R : Type*} [DecidableEq V] [Fintype V]
    [CommSemiring R] (M : Matrix V V R) :
    ∀ (L : List V) (_hnd : L.Nodup) (_hmem : ∀ x : V, x ∈ L) (hne : L ≠ []),
      (∏ x : V, M x (L.formPerm x)) = listEdgeProd (fun a b => M a b) (L ++ [L.head hne])
  | [], _, _, hne => absurd rfl hne
  | a :: tl, hnd, hmem, _ => by
    let e := List.Nodup.getEquivOfForallMemList (a :: tl) hnd hmem
    rw [← Fintype.prod_equiv e (fun i => M (e i) ((a :: tl).formPerm (e i)))
      (fun x => M x ((a :: tl).formPerm x)) (fun _ => rfl), listEdgeProd_eq_prod_fin]
    refine Finset.prod_congr rfl fun i _ => ?_
    change M (a :: tl)[i.val] ((a :: tl).formPerm (a :: tl)[i.val]) = _
    by_cases hlt : i.val + 1 < (a :: tl).length
    · rw [dite_eq_left hlt, List.formPerm_apply_lt_getElem (a :: tl) hnd i.val hlt]
    · rw [dite_eq_right hlt, List.head_cons]
      have hil : i.val = tl.length := by
        have := i.isLt
        simp only [List.length_cons] at this hlt
        omega
      simp only [hil, List.formPerm_apply_getElem_length]

private theorem listEdgeProd_eq_one_of_isChain {V R : Type*} [CommSemiring R] {w : V → V → R} :
    ∀ {L : List V}, List.IsChain (fun a b => w a b = 1) L → listEdgeProd w L = 1
  | [], _ => rfl
  | [_], _ => rfl
  | a :: b :: rest, hc => by
    rw [List.isChain_cons_cons] at hc
    dsimp only [listEdgeProd]
    rw [hc.1, one_mul]
    exact listEdgeProd_eq_one_of_isChain hc.2

private theorem formPerm_apply_of_pair {V : Type*} [DecidableEq V] (L : List V) (hnd : L.Nodup)
    {pre suf : List V} {a b : V} (hL : L = pre ++ a :: b :: suf) :
    L.formPerm a = b := by
  have hi1 : pre.length + 1 < L.length := hL ▸ by
    simp only [List.length_append, List.length_cons]
    omega
  have ha : L[pre.length] = a := by
    simp only [hL, List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero]
  have hb : L[pre.length + 1] = b := by
    have hsub : pre.length + 1 - pre.length = 1 := by omega
    simp only [hL, List.getElem_append_right (Nat.le_succ _), hsub,
      List.getElem_cons_succ, List.getElem_cons_zero]
  rw [← ha, List.formPerm_apply_lt_getElem L hnd pre.length hi1, hb]

private theorem isChain_finRange_flatMap {V : Type*} {R : V → V → Prop} :
    ∀ (N : ℕ) (block : Fin N → List V) (headV : Fin N → V) (endV : V),
      (∀ i : Fin N, ∃ rest, block i = headV i :: rest) →
      (∀ i : Fin N, List.IsChain R
        (block i ++ [if h : i.val + 1 < N then headV ⟨i.val + 1, h⟩ else endV])) →
      List.IsChain R ((List.finRange N).flatMap block ++ [endV])
  | 0, _, _, endV, _, _ => List.isChain_singleton endV
  | N + 1, block, headV, endV, hhd, hch => by
    rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map, List.append_assoc]
    cases N with
    | zero =>
      have h0 := hch 0
      rw [dite_eq_right (by simp)] at h0
      simpa only [List.finRange_zero, List.flatMap_nil, List.nil_append] using h0
    | succ m' =>
      have hrec := isChain_finRange_flatMap (m' + 1) (fun j => block j.succ)
        (fun j => headV j.succ) endV
        (fun j => hhd j.succ) (fun j => by
          have hj := hch j.succ
          by_cases hlt : j.val + 1 < m' + 1
          · have hlt' : j.succ.val + 1 < m' + 1 + 1 := by
              simp only [Fin.val_succ]
              omega
            rw [dite_eq_left hlt'] at hj
            rw [dite_eq_left hlt]
            exact hj
          · have hlt' : ¬ j.succ.val + 1 < m' + 1 + 1 := by
              simp only [Fin.val_succ]
              omega
            rw [dite_eq_right hlt'] at hj
            rw [dite_eq_right hlt]
            exact hj)
      obtain ⟨rest1, h1⟩ := hhd ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ m')⟩
      have hsucc0 : Fin.succ (0 : Fin (m' + 1)) = ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ m')⟩ := rfl
      have htail_hd : ∃ tl,
          (List.finRange (m' + 1)).flatMap (fun a => block a.succ) ++ [endV] =
            headV ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ m')⟩ :: tl := by
        rw [List.finRange_succ, List.flatMap_cons, List.append_assoc, hsucc0, h1, List.cons_append]
        exact ⟨_, rfl⟩
      obtain ⟨tl, htl⟩ := htail_hd
      rw [htl] at hrec ⊢
      have h0 := hch 0
      have h01 : (0 : Fin (m' + 1 + 1)).val + 1 < m' + 1 + 1 := Nat.one_lt_succ_succ m'
      rw [dite_eq_left h01] at h0
      exact List.isChain_split.2 ⟨h0, hrec⟩

private theorem nodup_of_complete_length {V : Type*} [Fintype V]
    (L : List V) (hmem : ∀ x : V, x ∈ L) (hlen : L.length = Fintype.card V) :
    L.Nodup := by
  classical
  have huniv : L.toFinset = Finset.univ := Finset.eq_univ_iff_forall.2 fun x =>
    List.mem_toFinset.2 (hmem x)
  have hdedup_len : L.dedup.length = L.length := by
    rw [← List.card_toFinset, huniv, Finset.card_univ, hlen]
  have heq : L.dedup = L := (List.dedup_sublist L).eq_of_length hdedup_len
  rw [← heq]
  exact List.nodup_dedup L

private theorem finRange_eq_cons_of_pos (N : ℕ) (hN : 0 < N) :
    List.finRange N = ⟨0, hN⟩ :: (List.finRange N).tail := by
  cases N with
  | zero => omega
  | succ m' =>
    rw [List.finRange_succ]
    rfl

private theorem sum_map_ite_const {β : Type*} (L : List β) (p : β → Bool) (c₁ c₂ : ℕ) :
    (L.map fun x => if p x then c₁ else c₂).sum + c₂ * (L.filter p).length =
      c₁ * (L.filter p).length + c₂ * L.length := by
  induction L with
  | nil => simp only [List.map_nil, List.sum_nil, List.filter_nil, List.length_nil, mul_zero]
  | cons a tl ih =>
    simp only [List.map_cons, List.sum_cons, List.filter_cons, List.length_cons]
    cases p a with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.mul_succ]
      omega
    | true =>
      simp only [↓reduceIte, List.length_cons, Nat.mul_succ]
      omega

end ListHelpers

/-! ### 2. Explicit Tour List Construction, Coverage, and Exact Length -/

section TourConstruction

variable {K : Type u} {n m k : ℕ} (G : GatedDAG K n m k)

private theorem varBot_ne_varSpine (r r' : Fin m) (j : Fin (max 1 (segCount G r') + 1)) :
    varBot (sc := segCount G) G.pos r ≠ .varSpine r' j := by
  dsimp only [varBot]
  split_ifs <;> intro h <;> cases h

private theorem varBot_ne_varSw (r r' : Fin m) (l : Fin (segCount G r')) (p : Fin 3) :
    varBot (sc := segCount G) G.pos r ≠ .varSw r' l p := by
  dsimp only [varBot]
  split_ifs <;> intro h <;> cases h

/-- Target vertex segment emitted for the destination `v` of a DAG edge along `chainNodes S`. -/
private def dagTargetSeg {sc : Fin m → ℕ} (v : Fin (k + 2)) : List (HCVertex k m sc) :=
  if h0 : v.val = 0 then []
  else if h1 : v.val ≤ k then [.dagIn ⟨v.val - 1, by omega⟩, .dagOut ⟨v.val - 1, by omega⟩]
  else [.snk]

private theorem dagTargetSeg_internal (i : Fin k) :
    dagTargetSeg (sc := segCount G) (G.internal i) = [.dagIn i, .dagOut i] := by
  dsimp only [dagTargetSeg, internal]
  rw [dite_eq_right (Nat.succ_ne_zero _), dite_eq_left (Nat.succ_le_of_lt i.isLt)]
  simp only [Nat.add_sub_cancel, Fin.eta]

private theorem dagTargetSeg_snk :
    dagTargetSeg (sc := segCount G) G.snk = [.snk] := by
  dsimp only [dagTargetSeg, snk, Fin.last]
  rw [dite_eq_right (by omega), dite_eq_right (by omega)]

/-- Vertex segment emitted for a single DAG edge `(u, v)` along `chainNodes S`. -/
private def dagEdgeBody (u v : Fin (k + 2)) : List (HCVertex k m (segCount G)) :=
  (match G.edge u v with
   | some (_, some r) =>
     match findGatedIdx G r (u, v) with
     | some l => [.varSw r l 0, .varSw r l 1, .varSw r l 2]
     | none => []
   | _ => []) ++
  dagTargetSeg v

/-- DAG portion of the Hamiltonian tour (`src` through `snk`). -/
private def dagTour (S : Finset (Fin k)) : List (HCVertex k m (segCount G)) :=
  .src :: (((G.chainNodes S).zip (G.chainNodes S).tail).flatMap fun p => dagEdgeBody G p.1 p.2)

/-- One segment of variable diamond `r` when `α r = true` (L→R). -/
private def varSegTrue (S : Finset (Fin k)) (r : Fin m) (l : Fin (segCount G r)) :
    List (HCVertex k m (segCount G)) :=
  (if isUsedEdge G S (gatedEdge G r l) then []
   else [.varSw r l 2, .varSw r l 1, .varSw r l 0]) ++
  [.varSpine r (spineRight l)]

/-- One segment of variable diamond `r` when `α r = false` (R→L). -/
private def varSegFalse (r : Fin m) (l : Fin (segCount G r)) :
    List (HCVertex k m (segCount G)) :=
  [.varSw r l 2, .varSw r l 1, .varSw r l 0, .varSpine r (spineLeft l)]

/-- Tour block through variable diamond `r`. -/
private def varBlock (α : Fin m → Bool) (S : Finset (Fin k)) (r : Fin m) :
    List (HCVertex k m (segCount G)) :=
  .varTop r ::
  if segCount G r = 0 then
    if α r then [.varSpine r 0, .varSpine r (spineLast r)]
    else [.varSpine r (spineLast r), .varSpine r 0]
  else if α r then
    .varSpine r 0 :: ((List.finRange (segCount G r)).flatMap (varSegTrue G S r))
  else
    .varSpine r (spineLast r) ::
      (((List.finRange (segCount G r)).reverse).flatMap (varSegFalse G r))

/-- Variable-diamond portion of the Hamiltonian tour. -/
private def varTour (α : Fin m → Bool) (S : Finset (Fin k)) :
    List (HCVertex k m (segCount G)) :=
  (List.finRange m).flatMap (varBlock G α S)

/-- Tour block through internal-vertex equality coupler `i`. -/
private def masterBlock (S : Finset (Fin k)) (i : Fin k) :
    List (HCVertex k m (segCount G)) :=
  if i ∈ S then
    [.master i, .eqSw1 i 2, .eqSw1 i 1, .eqSw1 i 0, .eqSw2 i 2, .eqSw2 i 1, .eqSw2 i 0]
  else
    [.master i, .eqSw1 i 0, .eqSw1 i 1, .eqSw1 i 2, .dagIn i, .dagOut i,
     .eqSw2 i 0, .eqSw2 i 1, .eqSw2 i 2]

/-- Master-chain portion of the Hamiltonian tour. -/
private def masterTour (S : Finset (Fin k)) : List (HCVertex k m (segCount G)) :=
  (List.finRange k).flatMap (masterBlock G S)

/-- Full Hamiltonian tour list corresponding to `(α, S)`. -/
private def tourList (α : Fin m → Bool) (S : Finset (Fin k)) :
    List (HCVertex k m (segCount G)) :=
  dagTour G S ++ varTour G α S ++ masterTour G S

private theorem tourList_ne_nil (α : Fin m → Bool) (S : Finset (Fin k)) :
    tourList G α S ≠ [] := by
  dsimp only [tourList, dagTour]
  simp only [List.cons_append, ne_eq, reduceCtorEq, not_false_eq_true]

private theorem mem_tourList_of_dagEdge (α : Fin m → Bool) (S : Finset (Fin k))
    {p : Fin (k + 2) × Fin (k + 2)} {x : HCVertex k m (segCount G)}
    (hp : p ∈ (G.chainNodes S).zip (G.chainNodes S).tail) (hx : x ∈ dagEdgeBody G p.1 p.2) :
    x ∈ tourList G α S :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem _
    (List.mem_flatMap.2 ⟨p, hp, hx⟩)))

private theorem mem_tourList_of_varBlock (α : Fin m → Bool) (S : Finset (Fin k))
    (r : Fin m) {x : HCVertex k m (segCount G)} (hx : x ∈ varBlock G α S r) :
    x ∈ tourList G α S :=
  List.mem_append_left _ (List.mem_append_right _
    (List.mem_flatMap.2 ⟨r, List.mem_finRange r, hx⟩))

private theorem mem_tourList_of_masterBlock (α : Fin m → Bool) (S : Finset (Fin k))
    (i : Fin k) {x : HCVertex k m (segCount G)} (hx : x ∈ masterBlock G S i) :
    x ∈ tourList G α S :=
  List.mem_append_right _ (List.mem_flatMap.2 ⟨i, List.mem_finRange i, hx⟩)

/-- Every vertex of `HCVertex` occurs in `tourList G α S`. -/
private theorem mem_tourList (α : Fin m → Bool) (S : Finset (Fin k))
    (x : HCVertex k m (segCount G)) :
    x ∈ tourList G α S := by
  -- Internal DAG pairs `(dagIn i, dagOut i)` appear in `dagTour` if `i ∈ S`, else in `masterTour`.
  have hdag_io (i : Fin k) :
      HCVertex.dagIn i ∈ tourList G α S ∧ HCVertex.dagOut i ∈ tourList G α S := by
    by_cases hi : i ∈ S
    · obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.1
        ((mem_chainNodes_iff G S _).2 (Or.inr (Or.inl ⟨i, hi, rfl⟩)))
      have hpos : 0 < idx := Nat.pos_of_ne_zero fun h0 => by
        subst h0
        have hval := congrArg Fin.val ((chainNodes_getElem_zero G S).symm.trans hget)
        change 0 = i.val + 1 at hval
        omega
      have hp : ((G.chainNodes S)[idx - 1], G.internal i) ∈
          (G.chainNodes S).zip (G.chainNodes S).tail :=
        List.mem_consecutivePairs_iff_exists_getElem.2 ⟨idx - 1, by omega, rfl,
          by simpa only [Nat.sub_add_cancel hpos] using hget⟩
      have hmem {v} (hv : v ∈ ([.dagIn i, .dagOut i] : List _)) : v ∈ tourList G α S :=
        mem_tourList_of_dagEdge G α S hp
          (List.mem_append_right _ ((dagTargetSeg_internal G i).symm ▸ hv))
      exact ⟨hmem List.mem_cons_self, hmem (List.mem_cons_of_mem _ List.mem_cons_self)⟩
    · refine ⟨mem_tourList_of_masterBlock G α S i ?_, mem_tourList_of_masterBlock G α S i ?_⟩ <;>
        simp [masterBlock, hi]
  -- Dispatch on each vertex family of `HCVertex`.
  cases x with
  | src => exact List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self)
  | snk =>
    have hlen := chainNodes_length_ge_two G S
    set t := (G.chainNodes S).length - 2
    have hv : (G.chainNodes S)[t + 1]'(by omega) = G.snk := by
      simpa only [show t + 1 = (G.chainNodes S).length - 1 from by omega] using
        chainNodes_getElem_last G S
    refine mem_tourList_of_dagEdge G α S
      (List.mem_consecutivePairs_iff_exists_getElem.2 ⟨t, by omega, rfl, hv⟩)
      (List.mem_append_right _ ?_)
    rw [dagTargetSeg_snk]
    exact List.mem_singleton_self _
  | dagIn i => exact (hdag_io i).1
  | dagOut i => exact (hdag_io i).2
  | master i =>
    refine mem_tourList_of_masterBlock G α S i ?_
    dsimp only [masterBlock]
    split_ifs <;> exact List.mem_cons_self
  | eqSw1 i p | eqSw2 i p =>
    refine mem_tourList_of_masterBlock G α S i ?_
    dsimp only [masterBlock]
    split_ifs <;> fin_cases p <;> simp
  | varTop r => exact mem_tourList_of_varBlock G α S r List.mem_cons_self
  | varSpine r j =>
    -- Spine vertices appear inside `varBlock G α S r` in both orientations.
    refine mem_tourList_of_varBlock G α S r (List.mem_cons_of_mem _ ?_)
    by_cases h0 : segCount G r = 0
    · rw [ite_eq_left h0]
      rcases spine_eq_zero_or_last G h0 j with rfl | rfl <;> cases α r <;> simp
    · rw [ite_eq_right h0]
      cases α r with
      | true =>
        rw [ite_eq_left rfl]
        by_cases hj0 : j.val = 0
        · exact (Fin.ext hj0 : j = 0).symm ▸ List.mem_cons_self
        · refine List.mem_cons_of_mem _ (List.mem_flatMap.2
            ⟨⟨j.val - 1, by omega⟩, List.mem_finRange _, List.mem_append_right _ ?_⟩)
          have hj : spineRight (⟨j.val - 1, by omega⟩ : Fin (segCount G r)) = j :=
            Fin.ext (Nat.sub_add_cancel (Nat.pos_of_ne_zero hj0))
          rw [hj]
          exact List.mem_singleton_self _
      | false =>
        rw [ite_eq_right (by decide)]
        by_cases hjlast : j.val = segCount G r
        · have hjL : j = spineLast r := Fin.ext (by
            rw [Fin.val_last]
            omega)
          exact hjL.symm ▸ List.mem_cons_self
        · refine List.mem_cons_of_mem _ (List.mem_flatMap.2
            ⟨⟨j.val, by omega⟩, List.mem_reverse.2 (List.mem_finRange _), ?_⟩)
          simp [varSegFalse]
  | varSw r l p =>
    -- Used gated switches appear in `dagTour`; unused ones appear in `varBlock G α S r`.
    by_cases hused : isUsedEdge G S (gatedEdge G r l) = true
    · refine mem_tourList_of_dagEdge G α S (of_decide_eq_true hused) (List.mem_append_left _ ?_)
      obtain ⟨wt, he⟩ := gatedEdge_spec G r l
      have hf := findGatedIdx_gatedEdge G r l
      rw [he]
      dsimp only
      rw [hf]
      fin_cases p <;> simp
    · refine mem_tourList_of_varBlock G α S r (List.mem_cons_of_mem _ ?_)
      rw [ite_eq_right (Nat.ne_of_gt (Nat.zero_lt_of_lt l.isLt))]
      cases α r with
      | true =>
        rw [ite_eq_left rfl]
        refine List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨l, List.mem_finRange l, ?_⟩)
        fin_cases p <;> simp [varSegTrue, hused]
      | false =>
        rw [ite_eq_right (by decide)]
        refine List.mem_cons_of_mem _ (List.mem_flatMap.2
          ⟨l, List.mem_reverse.2 (List.mem_finRange l), ?_⟩)
        fin_cases p <;> simp [varSegFalse]

private theorem isUsedEdge_eq_false_of_assign_false {α : Fin m → Bool} {S : Finset (Fin k)}
    (hact : G.IsActivePath α S) {r : Fin m} (hα : α r = false) (l : Fin (segCount G r)) :
    isUsedEdge G S (gatedEdge G r l) = false := by
  rw [isUsedEdge, decide_eq_false_iff_not]
  intro hused
  change ((gatedEdge G r l).1, (gatedEdge G r l).2) ∈ (G.chainNodes S).consecutivePairs at hused
  obtain ⟨t, ht, h1, h2⟩ := List.mem_consecutivePairs_iff_exists_getElem.1 hused
  obtain ⟨wt, g, hedge, hact_e⟩ := List.isChain_iff_getElem.1 hact t ht
  obtain ⟨wt', he'⟩ := gatedEdge_spec G r l
  rw [← h1, ← h2, hedge] at he'
  have htrue := hact_e r (Prod.mk.inj (Option.some.inj he')).2
  rw [hα] at htrue
  cases htrue

private theorem toFinset_filter_finRange_mem (S : Finset (Fin k)) :
    ((List.finRange k).filter fun i => decide (i ∈ S)).toFinset = S :=
  Finset.ext fun i => by
    simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]

/-- Number of gated edges traversed by `G.chainNodes S`. -/
private def gUsedCount (S : Finset (Fin k)) : ℕ :=
  (((G.chainNodes S).zip (G.chainNodes S).tail).filter
    fun p => ((G.edge p.1 p.2).bind Prod.snd).isSome).length

private theorem length_dagTour (S : Finset (Fin k)) :
    (dagTour G S).length = 2 + 2 * S.card + 3 * gUsedCount G S := by
  let pairs := (G.chainNodes S).zip (G.chainNodes S).tail
  dsimp only [dagTour, gUsedCount]
  rw [List.length_cons, List.length_flatMap]
  -- Split each edge body's length into its gated-switch part (`3` or `0`) and target-vertex part.
  have hbody : ∀ p ∈ pairs,
      (dagEdgeBody G p.1 p.2).length =
        (if ((G.edge p.1 p.2).bind Prod.snd).isSome then 3 else 0) +
        (dagTargetSeg (sc := segCount G) p.2).length := fun p _ => by
    dsimp only [dagEdgeBody]
    rw [List.length_append]
    congr 1
    rcases he : G.edge p.1 p.2 with _ | ⟨wt, _ | r⟩
    · rfl
    · rfl
    · obtain ⟨l, hf, _⟩ := findGatedIdx_of_edge G he
      dsimp only
      rw [hf]
      rfl
  rw [List.map_congr_left hbody, List.sum_map_add]
  have hsum_g : (pairs.map fun p => if ((G.edge p.1 p.2).bind Prod.snd).isSome then 3 else 0).sum =
      3 * (pairs.filter fun p => ((G.edge p.1 p.2).bind Prod.snd).isSome).length := by
    have h := sum_map_ite_const pairs (fun p => ((G.edge p.1 p.2).bind Prod.snd).isSome) 3 0
    omega
  -- Sum target-segment lengths over `(G.chainNodes S).tail`: `2` per active node + `1` for `snk`.
  have hsum_v : (pairs.map fun p => (dagTargetSeg (sc := segCount G) p.2).length).sum =
      2 * S.card + 1 := by
    have hmap_snd :
        (pairs.map fun p => (dagTargetSeg (sc := segCount G) p.2).length) =
          (pairs.map Prod.snd).map (fun v => (dagTargetSeg (sc := segCount G) v).length) := by
      rw [List.map_map]
      rfl
    rw [hmap_snd, List.map_snd_consecutivePairs]
    dsimp only [chainNodes]
    rw [List.cons_append, List.tail_cons, List.map_append, List.sum_append, List.map_singleton,
      List.sum_singleton, List.map_map]
    have hsnk_len : (dagTargetSeg (sc := segCount G) G.snk).length = 1 := by
      rw [dagTargetSeg_snk]
      rfl
    have hint_len : ∀ i ∈ (List.finRange k).filter (fun i => decide (i ∈ S)),
        ((fun v => (dagTargetSeg (sc := segCount G) v).length) ∘ G.internal) i = 2 := fun i _ => by
      simp only [Function.comp_apply, dagTargetSeg_internal, List.length_cons, List.length_nil]
    rw [hsnk_len, List.map_congr_left hint_len, List.map_const', List.sum_replicate, smul_eq_mul,
      ← List.toFinset_card_of_nodup ((List.nodup_finRange k).filter _),
      toFinset_filter_finRange_mem, mul_comm]
  change (pairs.map _).sum + (pairs.map _).sum + 1 = _
  rw [hsum_g, hsum_v]
  dsimp only [pairs]
  omega

private theorem length_masterTour (S : Finset (Fin k)) :
    (masterTour G S).length + 2 * S.card = 9 * k := by
  have hlen_block (i : Fin k) :
      (masterBlock G S i).length = if decide (i ∈ S) then 7 else 9 := by
    dsimp only [masterBlock]
    by_cases hi : i ∈ S <;>
      simp only [hi, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte] <;> rfl
  dsimp only [masterTour]
  rw [List.length_flatMap, List.map_congr_left fun i _ => hlen_block i]
  have h1 := sum_map_ite_const (List.finRange k) (fun i => decide (i ∈ S)) 7 9
  have hflt : ((List.finRange k).filter fun i => decide (i ∈ S)).length = S.card := by
    rw [← List.toFinset_card_of_nodup ((List.nodup_finRange k).filter _),
      toFinset_filter_finRange_mem]
  rw [List.length_finRange, hflt] at h1
  omega

private theorem length_varTour (α : Fin m → Bool) (S : Finset (Fin k))
    (hact : G.IsActivePath α S) :
    (varTour G α S).length + 3 * gUsedCount G S =
      m + (∑ r : Fin m, (max 1 (segCount G r) + 1)) + ∑ r : Fin m, segCount G r * 3 := by
  let gUsedR (r : Fin m) : ℕ :=
    ((List.finRange (segCount G r)).filter fun l => isUsedEdge G S (gatedEdge G r l)).length
  -- Compute each variable-diamond block's length plus `3` per used `r`-gated switch.
  have hblock : ∀ r : Fin m,
      (varBlock G α S r).length + 3 * gUsedR r =
        1 + (max 1 (segCount G r) + 1) + segCount G r * 3 := fun r => by
    dsimp only [varBlock, gUsedR]
    by_cases h0 : segCount G r = 0
    · rw [ite_eq_left h0]
      have hlen0 := (List.length_filter_le (fun l => isUsedEdge G S (gatedEdge G r l))
        (List.finRange (segCount G r))).trans_eq List.length_finRange
      cases α r <;> simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons,
        List.length_nil] <;> omega
    · rw [ite_eq_right h0]
      cases hα : α r with
      | true =>
        have hlen_seg (l : Fin (segCount G r)) :
            (varSegTrue G S r l).length =
              if isUsedEdge G S (gatedEdge G r l) then 1 else 4 := by
          dsimp only [varSegTrue]
          split_ifs <;> rfl
        rw [ite_eq_left rfl, List.length_cons, List.length_cons, List.length_flatMap,
          List.map_congr_left fun l _ => hlen_seg l]
        have h1 := sum_map_ite_const (List.finRange (segCount G r))
          (fun l => isUsedEdge G S (gatedEdge G r l)) 1 4
        rw [List.length_finRange] at h1
        omega
      | false =>
        rw [ite_eq_right (by decide), List.length_cons, List.length_cons, List.length_flatMap,
          List.map_congr_left (f := fun a => (varSegFalse G r a).length) (g := fun _ => 4)
            (fun _ _ => rfl),
          List.map_const', List.sum_replicate, smul_eq_mul,
          List.length_reverse, List.length_finRange]
        have hnone_used : ((List.finRange (segCount G r)).filter
            fun l => isUsedEdge G S (gatedEdge G r l)).length = 0 := by
          rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
          intro l _ hused
          rw [isUsedEdge_eq_false_of_assign_false G hact hα l] at hused
          cases hused
        rw [hnone_used]
        omega
  -- Partition the traversed gated edges across the variables `r : Fin m`.
  have hsum_gUsedR : ∑ r : Fin m, gUsedR r = gUsedCount G S := by
    let grFin (r : Fin m) : Finset (Fin (k + 2) × Fin (k + 2)) :=
      (Finset.univ.filter fun l : Fin (segCount G r) => isUsedEdge G S (gatedEdge G r l)).image
        (gatedEdge G r)
    have hcard_r : ∀ r : Fin m, gUsedR r = (grFin r).card := fun r => by
      dsimp only [gUsedR, grFin]
      rw [Finset.card_image_of_injective _ (fun _ _ h => gatedEdge_inj_same G r h),
        ← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
      exact congrArg Finset.card (Finset.ext fun l => by
        simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
          Finset.mem_filter, Finset.mem_univ])
    simp_rw [hcard_r]
    rw [← Finset.card_biUnion]
    · dsimp only [gUsedCount]
      rw [← List.toFinset_card_of_nodup
        ((List.Nodup.consecutivePairs ((pairwise_lt_chainNodes G S).imp ne_of_lt)).filter _)]
      refine congrArg Finset.card (Finset.ext fun p => ?_)
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, grFin, Finset.mem_image,
        Finset.mem_filter]
      simp only [List.mem_toFinset, List.mem_filter, isUsedEdge, decide_eq_true_eq]
      constructor
      · rintro ⟨r, l, hp_in, rfl⟩
        obtain ⟨wt, he⟩ := gatedEdge_spec G r l
        exact ⟨hp_in, by
          rw [he]
          rfl⟩
      · rintro ⟨hp_in, hsome⟩
        rcases he : G.edge p.1 p.2 with _ | ⟨wt, _ | r⟩
        · exact Bool.noConfusion (he ▸ hsome)
        · exact Bool.noConfusion (he ▸ hsome)
        · obtain ⟨l, _, hl⟩ := findGatedIdx_of_edge G he
          exact ⟨r, l, hl.symm ▸ hp_in, hl⟩
    · intro r₁ _ r₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      obtain ⟨l₁, _, rfl⟩ := Finset.mem_image.1 hp1
      obtain ⟨l₂, _, heq⟩ := Finset.mem_image.1 hp2
      exact hne (gatedEdge_gate_eq G heq.symm)
  -- Sum the block identities over `r : Fin m`.
  dsimp only [varTour]
  rw [List.length_flatMap, ← List.sum_toFinset _ (List.nodup_finRange m), List.toFinset_finRange,
    ← hsum_gUsedR, Finset.mul_sum, ← Finset.sum_add_distrib]
  simp_rw [hblock, Finset.sum_add_distrib]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]

/-- Exact length identity: `(tourList G α S).length = Fintype.card (HCVertex k m (segCount G))`
whenever `G.IsActivePath α S`. -/
private theorem tourList_length (α : Fin m → Bool) (S : Finset (Fin k))
    (hact : G.IsActivePath α S) :
    (tourList G α S).length = Fintype.card (HCVertex k m (segCount G)) := by
  have hdag := length_dagTour G S
  have hmas := length_masterTour G S
  have hvar := length_varTour G α S hact
  dsimp only [tourList]
  rw [List.length_append, List.length_append, card_hcVertex]
  omega

private theorem tourList_nodup (α : Fin m → Bool) (S : Finset (Fin k))
    (hact : G.IsActivePath α S) : (tourList G α S).Nodup :=
  nodup_of_complete_length (tourList G α S) (mem_tourList G α S) (tourList_length G α S hact)

/-! ### 3. Chain Validity, Weight Product, and Exported Tour Permutation -/

section ChainAndWeight

variable [CommSemiring K]

private theorem hcMatrix_eq_one_of_label_one
    {x y : HCVertex k m (segCount G)} (h : hcEdgeLabel G x y = some (.inr 1)) :
    hcMatrix G x y = 1 := by
  rw [hcMatrix_eq_of_label G h]
  simp only [Sum.elim_inr, map_one]

/-- Every edge of `masterBlock G S i ++ [nextMaster i]` has label `some (.inr 1)`. -/
private theorem isChain_masterBlock (S : Finset (Fin k)) (i : Fin k) :
    List.IsChain (fun a b => hcEdgeLabel G a b = some (.inr 1))
      (masterBlock G S i ++ [nextMaster i]) := by
  dsimp only [masterBlock]
  by_cases hi : i ∈ S
  · rw [ite_eq_left hi]
    simp [hcEdgeLabel]
  · rw [ite_eq_right hi]
    simp [hcEdgeLabel]

/-- Every edge of `masterTour G S ++ [.src]` has label `some (.inr 1)`. -/
private theorem isChain_masterTour (S : Finset (Fin k)) :
    List.IsChain (fun a b => hcEdgeLabel G a b = some (.inr 1))
      (masterTour G S ++ [.src]) :=
  isChain_finRange_flatMap k (masterBlock G S) HCVertex.master .src
    (fun i => by
      dsimp only [masterBlock]
      split_ifs <;> exact ⟨_, rfl⟩)
    (isChain_masterBlock G S)

omit [CommSemiring K] in
private theorem masterTour_cons (S : Finset (Fin k)) :
    ∃ rest, masterTour G S = .master ⟨0, G.pos⟩ :: rest := by
  dsimp only [masterTour]
  rw [finRange_eq_cons_of_pos k G.pos, List.flatMap_cons]
  dsimp only [masterBlock]
  split_ifs <;> exact ⟨_, rfl⟩

/-- Reverse 4-edge switch traversal `varSpine r j₁ → varSw r l 2 → 1 → 0 → varSpine r j₂`. -/
private theorem isChain_varSw_rev {r : Fin m} {l : Fin (segCount G r)}
    {j₁ j₂ : Fin (max 1 (segCount G r) + 1)} {rest : List (HCVertex k m (segCount G))}
    (h0 : segCount G r ≠ 0)
    (hj₁ : l.val = j₁.val ∨ l.val + 1 = j₁.val)
    (hj₂ : j₂ = spineLeft l ∨ j₂ = spineRight l)
    (hrest : List.IsChain (fun a b => hcEdgeLabel G a b = some (.inr 1)) (.varSpine r j₂ :: rest)) :
    List.IsChain (fun a b => hcEdgeLabel G a b = some (.inr 1))
      (.varSpine r j₁ :: .varSw r l 2 :: .varSw r l 1 :: .varSw r l 0 ::
        .varSpine r j₂ :: rest) := by
  simp only [List.isChain_cons_cons]
  refine ⟨?_, ?_, ?_, ?_, hrest⟩
  · dsimp only [hcEdgeLabel]
    rw [ite_eq_right (fun h => varBot_ne_varSw G r r l 2 h.1.symm), ite_eq_right h0]
    exact ite_eq_left ⟨rfl, rfl, hj₁⟩
  · exact ite_eq_left (Or.inl rfl)
  · exact ite_eq_left (Or.inl rfl)
  · exact ite_eq_left (Or.inr (hj₂.imp (congrArg (HCVertex.varSpine r))
      (congrArg (HCVertex.varSpine r))))

/-- Every edge of `varBlock G α S r ++ [varBot G.pos r]` has label `some (.inr 1)`. -/
private theorem isChain_varBlock (α : Fin m → Bool) (S : Finset (Fin k)) (r : Fin m) :
    List.IsChain (fun a b => hcEdgeLabel G a b = some (.inr 1))
      (varBlock G α S r ++ [varBot G.pos r]) := by
  dsimp only [varBlock]
  rw [List.cons_append]
  have htop_step {y} (hy : y = .varSpine r 0 ∨ y = .varSpine r (spineLast r)) :
      hcEdgeLabel G (.varTop r) y = some (.inr 1) := by
    dsimp only [hcEdgeLabel]
    exact ite_eq_left hy
  have hbot_step {j} (hj : j = 0 ∨ j = spineLast r) :
      hcEdgeLabel G (.varSpine r j) (varBot G.pos r) = some (.inr 1) := by
    dsimp only [hcEdgeLabel]
    exact ite_eq_left ⟨rfl, hj⟩
  by_cases h0 : segCount G r = 0
  · -- Empty diamond (`segCount G r = 0`): direct bridge between `0` and `spineLast r`.
    rw [ite_eq_left h0]
    cases α r with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append]
      simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
      exact ⟨htop_step (Or.inr rfl), by
        dsimp only [hcEdgeLabel]
        rw [ite_eq_right (fun h => varBot_ne_varSpine G r r 0 h.1.symm), ite_eq_left h0]
        exact ite_eq_left (Or.inr ⟨rfl, rfl⟩), hbot_step (Or.inl rfl)⟩
    | true =>
      simp only [↓reduceIte, List.cons_append, List.nil_append]
      simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
      exact ⟨htop_step (Or.inl rfl), by
        dsimp only [hcEdgeLabel]
        rw [ite_eq_right (fun h => varBot_ne_varSpine G r r (spineLast r) h.1.symm), ite_eq_left h0]
        exact ite_eq_left (Or.inl ⟨rfl, rfl⟩), hbot_step (Or.inr rfl)⟩
  · rw [ite_eq_right h0]
    cases α r with
    | true =>
      -- `α r = true`: induct over remaining suffix length `d` along L→R traversal.
      rw [ite_eq_left rfl, List.cons_append, List.isChain_cons_cons]
      refine ⟨htop_step (Or.inl rfl), ?_⟩
      have hsuf : ∀ (d : ℕ) (hd : d ≤ segCount G r),
          List.IsChain (fun a b => hcEdgeLabel G a b = some (.inr 1))
            (.varSpine r ⟨segCount G r - d, by omega⟩ ::
              (((List.finRange (segCount G r)).drop (segCount G r - d)).flatMap
                (varSegTrue G S r) ++ [varBot G.pos r])) := fun d => by
        induction d with
        | zero =>
          intro _
          have hdrop : (List.finRange (segCount G r)).drop (segCount G r - 0) = [] := by
            rw [Nat.sub_zero, List.drop_eq_nil_iff, List.length_finRange]
          rw [hdrop, List.flatMap_nil, List.nil_append, List.isChain_cons_cons]
          have hlast_eq : (⟨segCount G r - 0, by omega⟩ : Fin (max 1 (segCount G r) + 1)) =
              spineLast r := Fin.ext (by
            simp only [Fin.val_last]
            omega)
          exact ⟨hbot_step (Or.inr hlast_eq), List.isChain_singleton _⟩
        | succ d ih =>
          intro hd
          let l : Fin (segCount G r) := ⟨segCount G r - (d + 1), by omega⟩
          have hidx : segCount G r - (d + 1) + 1 = segCount G r - d := by omega
          rw [List.drop_eq_getElem_cons (List.length_finRange.symm ▸ by omega),
            List.getElem_finRange, Fin.cast_mk, hidx, List.flatMap_cons, List.append_assoc]
          have hsp : spineRight l = ⟨segCount G r - d, by omega⟩ := Fin.ext hidx
          dsimp only [varSegTrue]
          rw [hsp, List.append_assoc, List.singleton_append]
          by_cases hu : isUsedEdge G S (gatedEdge G r l) = true
          · rw [ite_eq_left hu, List.nil_append, List.isChain_cons_cons]
            refine ⟨?_, ih (by omega)⟩
            dsimp only [hcEdgeLabel]
            rw [ite_eq_right (fun h => varBot_ne_varSpine G r r _ h.1.symm), ite_eq_right h0]
            exact ite_eq_left ⟨rfl, by omega⟩
          · rw [ite_eq_right hu, List.cons_append, List.cons_append, List.cons_append,
              List.nil_append]
            exact isChain_varSw_rev G h0 (Or.inl rfl) (Or.inr hsp.symm) (ih (by omega))
      simpa only [Fin.mk_zero, Nat.sub_self, List.drop_zero] using hsuf (segCount G r) le_rfl
    | false =>
      -- `α r = false`: induct over prefix length `t` along reversed R→L traversal.
      rw [ite_eq_right (by decide), List.cons_append, List.isChain_cons_cons]
      refine ⟨htop_step (Or.inr rfl), ?_⟩
      have hpre : ∀ (t : ℕ) (ht : t ≤ segCount G r),
          List.IsChain (fun a b => hcEdgeLabel G a b = some (.inr 1))
            (.varSpine r ⟨t, by omega⟩ ::
              ((((List.finRange (segCount G r)).take t).reverse).flatMap (varSegFalse G r) ++
                [varBot G.pos r])) := fun t => by
        induction t with
        | zero =>
          intro _
          simp [hbot_step (Or.inl rfl)]
        | succ t ih =>
          intro ht
          rw [List.take_add_one, List.getElem?_eq_getElem (List.length_finRange.symm ▸ by omega),
            Option.toList_some, List.getElem_finRange, List.reverse_append, List.reverse_singleton,
            List.singleton_append, List.flatMap_cons, List.append_assoc]
          dsimp only [varSegFalse]
          simp only [List.cons_append, List.nil_append]
          exact isChain_varSw_rev G h0 (Or.inr rfl) (Or.inl rfl) (ih (by omega))
      have htake : (List.finRange (segCount G r)).take (segCount G r) =
          List.finRange (segCount G r) :=
        List.take_of_length_le (by rw [List.length_finRange])
      have hlast_eq : (⟨segCount G r, by omega⟩ : Fin (max 1 (segCount G r) + 1)) =
          spineLast r := Fin.ext (by
        simp only [Fin.val_last]
        omega)
      simpa only [htake, hlast_eq] using hpre (segCount G r) le_rfl

/-- Every edge of `varTour G α S ++ [.master ⟨0, G.pos⟩]` has label `some (.inr 1)`. -/
private theorem isChain_varTour (α : Fin m → Bool) (S : Finset (Fin k)) :
    List.IsChain (fun a b => hcEdgeLabel G a b = some (.inr 1))
      (varTour G α S ++ [.master ⟨0, G.pos⟩]) :=
  isChain_finRange_flatMap m (varBlock G α S) HCVertex.varTop (.master ⟨0, G.pos⟩)
    (fun _ => ⟨_, rfl⟩)
    (isChain_varBlock G α S)

omit [CommSemiring K] in
private theorem varTour_append_master_cons (α : Fin m → Bool) (S : Finset (Fin k)) :
    ∃ rest, varTour G α S ++ masterTour G S = afterSnk G.pos :: rest := by
  by_cases hm : 0 < m
  · dsimp only [varTour]
    rw [finRange_eq_cons_of_pos m hm, List.flatMap_cons, List.append_assoc]
    have ha : afterSnk (sc := segCount G) G.pos = .varTop ⟨0, hm⟩ := by
      dsimp only [afterSnk]
      rw [dite_eq_left hm]
    rw [ha]
    exact ⟨_, rfl⟩
  · have hm0 : m = 0 := by omega
    have hnil : varTour G α S = [] := by
      dsimp only [varTour]
      have : List.finRange m = [] := by
        rw [List.eq_nil_iff_length_eq_zero, List.length_finRange, hm0]
      rw [this, List.flatMap_nil]
    rw [hnil, List.nil_append]
    have ha : afterSnk (sc := segCount G) G.pos = .master ⟨0, G.pos⟩ := by
      dsimp only [afterSnk]
      rw [dite_eq_right hm]
    rw [ha]
    exact masterTour_cons G S

/-- Single-edge chain validity and weight product for `dagEdgeBody G u v`. -/
private theorem dagEdgeBody_chain_and_prod (α : Fin m → Bool) {u v : Fin (k + 2)}
    (hlt_uv : u.val < v.val) (hact_e : G.IsActiveEdge α u v) :
    ∃ pre : List (HCVertex k m (segCount G)),
      dagEdgeBody G u v = pre ++ [dagSrcV v] ∧
      List.IsChain (hcAllow G) ((dagSrcV u :: pre) ++ [dagSrcV v]) ∧
      listEdgeProd (fun a b => hcMatrix G a b) ((dagSrcV u :: pre) ++ [dagSrcV v]) =
        G.edgeWeight α u v := by
  obtain ⟨wt, g, hedge, hact_g⟩ := hact_e
  have hu_cases : u = G.src ∨ ∃ i : Fin k, u = G.internal i :=
    if h0 : u.val = 0 then Or.inl (Fin.ext h0)
    else Or.inr ⟨⟨u.val - 1, by omega⟩, Fin.ext (Nat.sub_add_cancel (by omega)).symm⟩
  have hv_cases : (∃ j : Fin k, v = G.internal j) ∨ v = G.snk :=
    if hle : v.val ≤ k then
      Or.inl ⟨⟨v.val - 1, by omega⟩, Fin.ext (Nat.sub_add_cancel (by omega)).symm⟩
    else Or.inr (Fin.ext (by
      have := v.isLt
      dsimp only [snk, Fin.last]
      omega))
  have hallow {a b : HCVertex k m (segCount G)} {w : Fin n ⊕ K}
      (h : hcEdgeLabel G a b = some w) : hcAllow G a b :=
    show (hcEdgeLabel G a b).isSome = true from h ▸ rfl
  -- Handle the target segment `dagTargetSeg v` entering from any predecessor `x` with weight `w`.
  have hd_chain (w : Fin n ⊕ K) (x : HCVertex k m (segCount G))
      (hx : hcEdgeLabel G x (dagDstV v) = some w) :
      ∃ pre',
        dagTargetSeg (sc := segCount G) v = pre' ++ [dagSrcV v] ∧
        List.IsChain (hcAllow G) ((x :: pre') ++ [dagSrcV v]) ∧
        listEdgeProd (fun a b => hcMatrix G a b) ((x :: pre') ++ [dagSrcV v]) =
          Sum.elim X C w := by
    rcases hv_cases with ⟨j, rfl⟩ | rfl
    · rw [dagTargetSeg_internal, dagSrcV_internal]
      rw [dagDstV_internal] at hx
      refine ⟨[.dagIn j], rfl, ?_, ?_⟩
      · simp only [List.cons_append, List.nil_append, List.isChain_cons_cons,
          List.isChain_singleton, and_true]
        exact ⟨hallow hx, hallow (ite_eq_left rfl)⟩
      · simp only [List.cons_append, List.nil_append, listEdgeProd, mul_one]
        have hio : hcEdgeLabel G (.dagIn j) (.dagOut j) = some (.inr 1) := ite_eq_left rfl
        rw [hcMatrix_eq_of_label G hx, hcMatrix_eq_one_of_label_one G hio, mul_one]
    · rw [dagTargetSeg_snk, dagSrcV_snk]
      rw [dagDstV_snk] at hx
      refine ⟨[], rfl, ?_, ?_⟩
      · simp only [List.cons_append, List.nil_append, List.isChain_cons_cons,
          List.isChain_singleton, and_true]
        exact hallow hx
      · simp only [List.cons_append, List.nil_append, listEdgeProd, mul_one]
        exact hcMatrix_eq_of_label G hx
  -- Dispatch on whether the DAG edge `(u, v)` is ungated or gated by variable `r`.
  cases g with
  | none =>
    have hlab : hcEdgeLabel G (dagSrcV u) (dagDstV v) = some wt := by
      rcases hu_cases with rfl | ⟨i, rfl⟩ <;> rcases hv_cases with ⟨j, rfl⟩ | rfl
      · simp only [dagSrcV_src, dagDstV_internal, hcEdgeLabel, hedge]
      · dsimp only [src, snk] at hedge
        rw [G.no_st] at hedge
        cases hedge
      · simp only [dagSrcV_internal, dagDstV_internal, hcEdgeLabel, hedge]
      · simp only [dagSrcV_internal, dagDstV_snk, hcEdgeLabel, hedge]
    obtain ⟨pre', hpre', hch', hpr'⟩ := hd_chain wt (dagSrcV u) hlab
    refine ⟨pre', by
      dsimp only [dagEdgeBody]
      rw [hedge, List.nil_append, hpre'], hch',
      hpr'.trans (by
        dsimp only [edgeWeight]
        rw [hedge])⟩
  | some r =>
    have hαr : α r = true := hact_g r rfl
    obtain ⟨l, hf, hl⟩ := findGatedIdx_of_edge G (p := (u, v)) hedge
    have hwt_eq : gatedEdgeWeight G r l = wt := gatedEdgeWeight_eq G hl hedge
    have hlab0 : hcEdgeLabel G (dagSrcV u) (.varSw r l 0) = some wt := by
      rcases hu_cases with rfl | ⟨i, rfl⟩
      · rw [dagSrcV_src, hcEdgeLabel, ite_eq_left ⟨rfl, congrArg Prod.fst hl⟩, hwt_eq]
      · rw [dagSrcV_internal, hcEdgeLabel, ite_eq_left ⟨rfl, congrArg Prod.fst hl⟩, hwt_eq]
    have hlab01 : hcEdgeLabel G (.varSw r l 0) (.varSw r l 1) = some (.inr 1) :=
      ite_eq_left (Or.inl rfl)
    have hlab12 : hcEdgeLabel G (.varSw r l 1) (.varSw r l 2) = some (.inr 1) :=
      ite_eq_left (Or.inr rfl)
    have hlab2 : hcEdgeLabel G (.varSw r l 2) (dagDstV v) = some (.inr 1) :=
      ite_eq_left (Or.inr (congrArg dagDstV (congrArg Prod.snd hl).symm))
    obtain ⟨pre', hpre', hch', hpr'⟩ := hd_chain (.inr 1) (.varSw r l 2) hlab2
    refine ⟨[.varSw r l 0, .varSw r l 1, .varSw r l 2] ++ pre', ?_, ?_, ?_⟩
    · dsimp only [dagEdgeBody]
      rw [hedge]
      dsimp only
      rw [hf, hpre', List.append_assoc]
    · simp only [List.cons_append, List.nil_append, List.isChain_cons_cons] at hch' ⊢
      exact ⟨hallow hlab0, hallow hlab01, hallow hlab12, hch'⟩
    · simp only [List.cons_append, List.nil_append, listEdgeProd] at hpr' ⊢
      rw [hcMatrix_eq_of_label G hlab0, hcMatrix_eq_one_of_label_one G hlab01,
        hcMatrix_eq_one_of_label_one G hlab12, hpr']
      simp only [Sum.elim_inr, map_one, mul_one, edgeWeight, hedge]
      exact (ite_eq_left hαr).symm

/-- Chain validity and exact weight-product identity on the DAG tour segment. -/
private theorem dagTour_chain_and_prod (α : Fin m → Bool) (S : Finset (Fin k))
    (hact : G.IsActivePath α S) :
    List.IsChain (hcAllow G) (dagTour G S ++ [afterSnk G.pos]) ∧
    listEdgeProd (fun a b => hcMatrix G a b) (dagTour G S ++ [afterSnk G.pos]) =
      G.pathWeight α S := by
  -- Prove the chain and product identity by induction on any strictly increasing active tail `L`.
  have haux : ∀ (L : List (Fin (k + 2))) (hne : L ≠ []),
      L.Pairwise (· < ·) → List.IsChain (G.IsActiveEdge α) L → L.getLast hne = G.snk →
      let tour := dagSrcV (sc := segCount G) (L.head hne) ::
        (L.zip L.tail).flatMap (fun p => dagEdgeBody G p.1 p.2)
      List.IsChain (hcAllow G) (tour ++ [afterSnk G.pos]) ∧
      listEdgeProd (fun a b => hcMatrix G a b) (tour ++ [afterSnk G.pos]) =
        listEdgeProd (G.edgeWeight α) L := fun L => by
    induction L with
    | nil => exact fun hne => absurd rfl hne
    | cons u rest ih =>
      intro hne hpw hch hlast
      cases rest with
      | nil =>
        have husnk : u = G.snk := hlast
        subst husnk
        simp only [List.head_cons, List.tail_cons, List.zip_nil_right, List.flatMap_nil,
          List.singleton_append, dagSrcV_snk]
        simp only [List.isChain_cons_cons, List.isChain_singleton, and_true, listEdgeProd, mul_one]
        have hlab : hcEdgeLabel G .snk (afterSnk G.pos) = some (.inr 1) := ite_eq_left rfl
        exact ⟨show (hcEdgeLabel G .snk (afterSnk G.pos)).isSome = true from hlab ▸ rfl,
          hcMatrix_eq_one_of_label_one G hlab⟩
      | cons v tl =>
        rw [List.isChain_cons_cons] at hch
        obtain ⟨ih_ch, ih_prod⟩ := ih (List.cons_ne_nil v tl) (List.pairwise_cons.1 hpw).2 hch.2
          (by simpa only [List.getLast_cons (List.cons_ne_nil v tl)] using hlast)
        obtain ⟨pre, hpre, hch_pre, hpr_pre⟩ := dagEdgeBody_chain_and_prod G α
          ((List.pairwise_cons.1 hpw).1 v List.mem_cons_self) hch.1
        have hstep_list :
            (dagSrcV (sc := segCount G) u ::
              ((u :: v :: tl).zip (u :: v :: tl).tail).flatMap
                (fun p => dagEdgeBody G p.1 p.2)) ++ [afterSnk G.pos] =
            (dagSrcV u :: pre) ++
              dagSrcV v ::
                (((v :: tl).zip (v :: tl).tail).flatMap (fun p => dagEdgeBody G p.1 p.2) ++
                  [afterSnk G.pos]) := by
          simp only [List.tail_cons, List.zip_cons_cons, List.flatMap_cons, hpre,
            List.cons_append, List.append_assoc]
          rfl
        dsimp only [List.head_cons, listEdgeProd]
        rw [hstep_list]
        refine ⟨List.isChain_split.2 ⟨hch_pre, ih_ch⟩, ?_⟩
        rw [listEdgeProd_append_mid, hpr_pre]
        exact congrArg (G.edgeWeight α u v * ·) ih_prod
  have hne : G.chainNodes S ≠ [] :=
    List.ne_nil_of_length_pos (by
      have := chainNodes_length_ge_two G S
      omega)
  have hlast : (G.chainNodes S).getLast hne = G.snk :=
    (List.getLast_eq_getElem hne).trans (chainNodes_getElem_last G S)
  simpa only [show (G.chainNodes S).head hne = G.src from rfl, dagSrcV_src, dagTour,
    pathWeight] using haux (G.chainNodes S) hne (pairwise_lt_chainNodes G S) hact hlast

/-- Full cyclic tour `tourList G α S ++ [.src]` uses only allowed edges and has edge-weight
product equal to `G.pathWeight α S`. -/
private theorem tourList_chain_and_prod (α : Fin m → Bool) (S : Finset (Fin k))
    (hact : G.IsActivePath α S) :
    List.IsChain (hcAllow G) (tourList G α S ++ [.src]) ∧
    listEdgeProd (fun a b => hcMatrix G a b) (tourList G α S ++ [.src]) = G.pathWeight α S := by
  have ⟨hdag_ch, hdag_pr⟩ := dagTour_chain_and_prod G α S hact
  have hvar_ch := isChain_varTour G α S
  have hmas_ch := isChain_masterTour G S
  obtain ⟨restM, hmas_hd⟩ := masterTour_cons G S
  -- Concatenate the unit-weight variable-diamond and master-chain segments.
  have hvm_lab : List.IsChain (fun a b => hcEdgeLabel G a b = some (.inr 1))
      (varTour G α S ++ masterTour G S ++ [.src]) := by
    rw [List.append_assoc, hmas_hd, List.cons_append]
    rw [hmas_hd, List.cons_append] at hmas_ch
    exact List.isChain_split.2 ⟨hvar_ch, hmas_ch⟩
  have hvm_allow : List.IsChain (hcAllow G) (varTour G α S ++ masterTour G S ++ [.src]) :=
    hvm_lab.imp fun _ _ h => by
      dsimp only [hcAllow]
      rw [h]
      rfl
  have hvm_prod : listEdgeProd (fun a b => hcMatrix G a b)
      (varTour G α S ++ masterTour G S ++ [.src]) = 1 :=
    listEdgeProd_eq_one_of_isChain (hvm_lab.imp fun _ _ h => hcMatrix_eq_one_of_label_one G h)
  -- Join the DAG tour segment to `varTour ++ masterTour ++ [.src]` at `afterSnk G.pos`.
  obtain ⟨restVM, hvm_hd⟩ := varTour_append_master_cons G α S
  have hsplit :
      tourList G α S ++ [.src] = dagTour G S ++ (afterSnk G.pos :: (restVM ++ [.src])) := by
    dsimp only [tourList]
    rw [List.append_assoc, List.append_assoc, ← List.append_assoc (varTour G α S), hvm_hd,
      List.cons_append]
  rw [hvm_hd, List.cons_append] at hvm_allow hvm_prod
  rw [hsplit]
  refine ⟨List.isChain_split.2 ⟨hdag_ch, hvm_allow⟩, ?_⟩
  rw [listEdgeProd_append_mid, hdag_pr, hvm_prod, mul_one]

/-- Permutation built from `(α, S)` via `List.formPerm`. -/
def buildTourPerm (α : Fin m → Bool) (S : Finset (Fin k)) :
    Perm (HCVertex k m (segCount G)) :=
  (tourList G α S).formPerm

/-- `buildTourPerm G α S` is a valid Hamiltonian cycle whenever `G.IsActivePath α S`. -/
theorem buildTourPerm_valid (α : Fin m → Bool) (S : Finset (Fin k))
    (hact : G.IsActivePath α S) : ValidCycle G (buildTourPerm G α S) := by
  have hset : {a | a ∈ tourList G α S} = Set.univ :=
    Set.eq_univ_iff_forall.2 (mem_tourList G α S)
  refine ⟨hset ▸ (tourList_nodup G α S hact).isCycleOn_formPerm, fun x => ?_⟩
  exact formPerm_rel_of_isChain (tourList G α S) (tourList_nodup G α S hact)
    (mem_tourList G α S) (tourList_ne_nil G α S) (tourList_chain_and_prod G α S hact).1 x

omit [CommSemiring K] in
/-- Extracting the Boolean assignment from `buildTourPerm G α S` recovers `α`. -/
theorem extractAssign_buildTourPerm (α : Fin m → Bool) (S : Finset (Fin k))
    (hact : G.IsActivePath α S) :
    extractAssign G (buildTourPerm G α S) = α := by
  funext r
  obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem (List.mem_finRange r)
  have hblock_split : ∃ suf,
      varBlock G α S r =
        .varTop r :: (if α r then .varSpine r 0 else .varSpine r (spineLast r)) :: suf := by
    dsimp only [varBlock]
    by_cases h0 : segCount G r = 0
    · rw [ite_eq_left h0]
      cases α r <;> exact ⟨_, rfl⟩
    · rw [ite_eq_right h0]
      cases α r <;> exact ⟨_, rfl⟩
  obtain ⟨suf, hsuf⟩ := hblock_split
  have hL : tourList G α S =
      (dagTour G S ++ l₁.flatMap (varBlock G α S)) ++
        .varTop r :: (if α r then .varSpine r 0 else .varSpine r (spineLast r)) ::
          (suf ++ l₂.flatMap (varBlock G α S) ++ masterTour G S) := by
    dsimp only [tourList, varTour]
    rw [hl, List.flatMap_append, List.flatMap_cons, hsuf]
    simp only [List.append_assoc, List.cons_append]
  have hstep := formPerm_apply_of_pair (tourList G α S) (tourList_nodup G α S hact) hL
  dsimp only [extractAssign, buildTourPerm]
  rw [hstep]
  cases α r with
  | true => simp only [↓reduceIte, decide_true]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_false_iff_not]
    intro h
    exact (zero_ne_spineLast G r) (eq_of_heq (HCVertex.varSpine.inj h).2).symm

omit [CommSemiring K] in
/-- Extracting the active internal-vertex set from `buildTourPerm G α S` recovers `S`. -/
theorem extractActive_buildTourPerm (α : Fin m → Bool) (S : Finset (Fin k))
    (hact : G.IsActivePath α S) :
    extractActive G (buildTourPerm G α S) = S := by
  ext i
  simp only [extractActive, Finset.mem_filter, Finset.mem_univ, true_and]
  obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem (List.mem_finRange i)
  by_cases hi : i ∈ S
  · have hL : tourList G α S =
        (dagTour G S ++ varTour G α S ++ l₁.flatMap (masterBlock G S) ++
          [.master i, .eqSw1 i 2]) ++
          .eqSw1 i 1 :: .eqSw1 i 0 ::
            ([.eqSw2 i 2, .eqSw2 i 1, .eqSw2 i 0] ++ l₂.flatMap (masterBlock G S)) := by
      dsimp only [tourList, masterTour]
      rw [hl, List.flatMap_append, List.flatMap_cons]
      dsimp only [masterBlock]
      rw [ite_eq_left hi]
      simp only [List.append_assoc, List.cons_append, List.nil_append]
    have hstep := formPerm_apply_of_pair (tourList G α S) (tourList_nodup G α S hact) hL
    exact ⟨fun _ => hi, fun _ => hstep⟩
  · have hL : tourList G α S =
        (dagTour G S ++ varTour G α S ++ l₁.flatMap (masterBlock G S) ++
          [.master i, .eqSw1 i 0]) ++
          .eqSw1 i 1 :: .eqSw1 i 2 ::
            ([.dagIn i, .dagOut i, .eqSw2 i 0, .eqSw2 i 1, .eqSw2 i 2] ++
              l₂.flatMap (masterBlock G S)) := by
      dsimp only [tourList, masterTour]
      rw [hl, List.flatMap_append, List.flatMap_cons]
      dsimp only [masterBlock]
      rw [ite_eq_right hi]
      simp only [List.append_assoc, List.cons_append, List.nil_append]
    have hstep := formPerm_apply_of_pair (tourList G α S) (tourList_nodup G α S hact) hL
    refine ⟨fun h => ?_, fun h => absurd h hi⟩
    change buildTourPerm G α S (.eqSw1 i 1) = .eqSw1 i 0 at h
    dsimp only [buildTourPerm] at h
    rw [hstep] at h
    cases h

/-- The matrix weight product along `buildTourPerm G α S` equals `G.pathWeight α S`. -/
theorem prod_hcMatrix_buildTourPerm (α : Fin m → Bool) (S : Finset (Fin k))
    (hact : G.IsActivePath α S) :
    (∏ x, hcMatrix G x (buildTourPerm G α S x)) = G.pathWeight α S := by
  dsimp only [buildTourPerm]
  rw [formPerm_prod_eq_listEdgeProd (hcMatrix G) (tourList G α S)
    (tourList_nodup G α S hact) (mem_tourList G α S) (tourList_ne_nil G α S)]
  exact (tourList_chain_and_prod G α S hact).2

end ChainAndWeight

end TourConstruction

end Cslib.Circuits.Arithmetic.GatedDAG.SwitchGadget
