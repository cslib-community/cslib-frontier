/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Streaming
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Bounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.StreamFold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Tactic.EncLen
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tight streaming list-pass combinators in `ComputableInO`

Single-pass streaming list operations built on
`Turing.MultiTapeTM.ComputableInTimeAndSpace.streamFold_pair_list`. Unlike the general fold-based
combinators in `Complexity.BigO.Lists` (whose time is quadratic in the list length when an
accumulator grows with the list), these list-producing combinators stream emitted framed elements
directly to the output tape in time `O(|encList L| + (|L| + 1) * (maxElemLen + 1) ^ d)` (and
`ComputableInO.streamAnyWith` composes `streamFilterWith` with `not' ∘ isEmpty'`, materializing
the filtered list in workspace).

## Main definitions

* `Turing.MultiTapeTM.encStreamInput`: framed pair encoding of a state or parameter followed by a
  framed element list.
* `Turing.MultiTapeTM.streamEvens`: elements at even positions `0, 2, 4, …`.
* `Turing.MultiTapeTM.pairAdjacent`: combine consecutive disjoint pairs `(a, b)` of a list.

## Main results

* `Turing.MultiTapeTM.ComputableInO.streamFold`: single-pass streaming fold in `ComputableInO`
  with affine-shift absorption on the state/element size bound.
* `Turing.MultiTapeTM.ComputableInO.streamFold_const`: streaming fold from a fixed initial state.
* `Turing.MultiTapeTM.ComputableInO.streamMap`: streaming `List.map`.
* `Turing.MultiTapeTM.ComputableInO.streamFilterWith`: streaming parameterized `List.filter`.
* `Turing.MultiTapeTM.ComputableInO.streamAnyWith`: streaming parameterized `List.any`.
* `Turing.MultiTapeTM.ComputableInO.streamEvens`: streaming `streamEvens`.
* `Turing.MultiTapeTM.ComputableInO.streamPairAdjacentWith`: streaming parameterized
  `pairAdjacent`.
-/

public section

namespace Turing.MultiTapeTM

open Encodings

/-- Framed pair encoding of a state or parameter (`encP`) paired with a framed list of elements
(`encList encA`): the framed state/parameter word appears first, followed by the framed element
words in list order. -/
abbrev encStreamInput {π α : Type*} (encP : π ↪ List Bool) (encA : α ↪ List Bool) :
    π × List α ↪ List Bool :=
  encProd encP (encList encA)

/-- Elements of a list at even indices `0, 2, 4, …`. -/
@[expose] def streamEvens {α : Type*} : List α → List α
  | [] => []
  | [x] => [x]
  | x :: _ :: rest => x :: streamEvens rest

/-- Combine consecutive disjoint pairs `(a, b)` of a list via `f`, dropping any trailing unpaired
element. -/
@[expose] def pairAdjacent {α β : Type*} (f : α → α → β) : List α → List β
  | [] => []
  | [_] => []
  | a :: b :: rest => f a b :: pairAdjacent f rest

private theorem encList_le_of_poly_elem {α β : Type} (encB : β ↪ List Bool)
    {out : α → List β} {len M : α → ℕ} {c d : ℕ}
    (hlen : ∀ x, (out x).length ≤ len x)
    (helem : ∀ x, ∀ b ∈ out x, (encB b).length ≤ c * (M x + 1) ^ d) :
    (fun x => (encList encB (out x)).length) ≼ fun x => (len x + 1) * (M x + 1) ^ d := by
  refine ⟨2 * c + 1, fun x => ?_⟩
  have h1 : 1 ≤ (M x + 1) ^ d := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hlist := length_encList_le encB (out x) (helem x)
  calc (encList encB (out x)).length
      ≤ len x * ((2 * c + 1) * (M x + 1) ^ d) :=
        hlist.trans (Nat.mul_le_mul (hlen x) (by nlinarith))
    _ ≤ (len x + 1) * ((2 * c + 1) * (M x + 1) ^ d) := Nat.mul_le_mul_right _ (Nat.le_succ _)
    _ = (2 * c + 1) * ((len x + 1) * (M x + 1) ^ d) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_succ _)

private theorem pow_affine_le (k m d : ℕ) :
    (k * (m + 1) + 1) ^ d ≤ (k + 1) ^ d * (m + 1) ^ d := by
  calc (k * (m + 1) + 1) ^ d ≤ ((k + 1) * (m + 1)) ^ d := Nat.pow_le_pow_left (by nlinarith) d
    _ = (k + 1) ^ d * (m + 1) ^ d := Nat.mul_pow _ _ _

private theorem computableInO_pair_const_id {α σ : Type} {encA : α ↪ List Bool}
    {encS : σ ↪ List Bool} (s : σ) :
    ComputableInO (fun L : List α => (s, L)) (encList encA) (encProd encS (encList encA))
      (fun L => (encList encA L).length) (fun L => (encList encA L).length) :=
  ((ComputableInO.constZero s).prod ComputableInO.id').weaken (by bigO) (by bigO)

namespace ComputableInO

/-- Single-pass streaming fold in `ComputableInO` over a framed pair-encoded list
`(init x, elems x)` with polynomial-time `next`/`emit` callbacks, an affine-bounded per-round
state/element size bound `k * (lMax x + 1)`, and an output-length bound `B`. -/
theorem streamFold {α σ β γ : Type}
    {encA : α ↪ List Bool} {encS : σ ↪ List Bool} {encB : β ↪ List Bool}
    {encIn : γ ↪ List Bool}
    (init : γ → σ) (elems : γ → List α)
    (hL : ∀ x, encIn x = encStreamInput encS encA (init x, elems x))
    {next : σ × α → σ} {emit : σ × α → List β} {g : γ → List β}
    (hnext : ComputableInPolyTime next (encProd encS encA) encS)
    (hemit : ComputableInPolyTime emit (encProd encS encA) (encList encB))
    (hg : ∀ x, encList encB (g x) =
      streamEmit next (fun p => encList encB (emit p)) (init x) (elems x))
    {lMax B : γ → ℕ} (k : ℕ)
    (hS : ∀ x j, j ≤ (elems x).length →
      (encS (streamState (init x) next (elems x) j)).length ≤ k * (lMax x + 1))
    (hA : ∀ x j (hj : j < (elems x).length), (encA (elems x)[j]).length ≤ k * (lMax x + 1))
    (hl : (fun x => (encList encB (g x)).length) ≼ B) :
    ∃ d, ComputableInO g encIn (encList encB)
      (fun x => (encIn x).length + ((elems x).length + 1) * (lMax x + 1) ^ d)
      (fun x => (lMax x + 1) ^ d + B x) := by
  obtain ⟨c, d, hf⟩ := ComputableInTimeAndSpace.streamFold_pair_list init elems hL hnext hemit hg
    (lMax := fun x => k * (lMax x + 1)) hS hA
  have hpow : (fun x => (k * (lMax x + 1) + 1) ^ d) ≼ fun x => (lMax x + 1) ^ d :=
    ⟨(k + 1) ^ d, fun x =>
      (pow_affine_le k (lMax x) d).trans (Nat.mul_le_mul_left _ (Nat.le_succ _))⟩
  refine ⟨d, (ComputableInBigO.of_bounds hf ?_ ?_).with_output_bound
    (hl.trans_le fun _ => Nat.le_add_left _ _)⟩
  · refine .const_mul c (.add (.add (.of_le fun _ => Nat.le_add_right _ _) ?_) (.const 1 _))
    exact (hpow.mul_left (fun x => (elems x).length + 1) fun _ =>
      Nat.one_le_pow _ _ (Nat.succ_pos _)).trans_le fun _ => Nat.le_add_left _ _
  · exact .const_mul c (.add (hpow.trans_le fun _ => Nat.le_add_right _ _) (.const 1 _))

/-- Single-pass streaming fold on `List α` starting from a fixed state `s₀ : σ`, absorbing the
constant `(encS s₀).length` and the affine factor `k` into the `ComputableInO` constant. -/
theorem streamFold_const {α σ β : Type}
    {encA : α ↪ List Bool} {encS : σ ↪ List Bool} {encB : β ↪ List Bool}
    (s₀ : σ) {next : σ × α → σ} {emit : σ × α → List β} {g : σ → List α → List β}
    (hnext : ComputableInPolyTime next (encProd encS encA) encS)
    (hemit : ComputableInPolyTime emit (encProd encS encA) (encList encB))
    (hg : ∀ s L, encList encB (g s L) =
      streamEmit next (fun p => encList encB (emit p)) s L)
    {lMax : List α → ℕ} {B : σ × List α → ℕ} (k : ℕ)
    (hS : ∀ (s : σ) (L : List α) j, j ≤ L.length →
      (encS (streamState s next L j)).length ≤ k * ((encS s).length + lMax L + 1))
    (hA : ∀ (s : σ) (L : List α) j (hj : j < L.length),
      (encA L[j]).length ≤ k * ((encS s).length + lMax L + 1))
    (hl : (fun q : σ × List α => (encList encB (g q.1 q.2)).length) ≼ B) :
    ∃ d, ComputableInO (g s₀) (encList encA) (encList encB)
      (fun L => (encList encA L).length + (L.length + 1) * (lMax L + 1) ^ d)
      (fun L => (encList encA L).length + (lMax L + 1) ^ d + B (s₀, L)) := by
  obtain ⟨d, hpair⟩ := streamFold Prod.fst Prod.snd (fun _ => rfl) hnext hemit
    (g := fun q : σ × List α => g q.1 q.2) (fun q => hg q.1 q.2)
    (lMax := fun q => (encS q.1).length + lMax q.2) k
    (fun q j hj => hS q.1 q.2 j hj) (fun q j hj => hA q.1 q.2 j hj) hl
  have hpow : (fun L => ((encS s₀).length + lMax L + 1) ^ d) ≼ fun L => (lMax L + 1) ^ d :=
    ⟨((encS s₀).length + 1) ^ d, fun L => by
      calc ((encS s₀).length + lMax L + 1) ^ d
          ≤ (((encS s₀).length + 1) * (lMax L + 1)) ^ d := Nat.pow_le_pow_left (by nlinarith) d
        _ = ((encS s₀).length + 1) ^ d * (lMax L + 1) ^ d := Nat.mul_pow _ _ _
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_succ _)⟩
  refine ⟨d, (hpair.comp (computableInO_pair_const_id s₀)).weaken ?_ ?_⟩
  · refine .add (.of_le fun _ => Nat.le_add_right _ _) (.add ?_ ?_)
    · exact .of_le_linear 1 (2 * (encS s₀).length + 1) fun L => by
        rw [length_encProd]; dsimp only; omega
    · exact (hpow.mul_left (fun L => L.length + 1) fun _ =>
        Nat.one_le_pow _ _ (Nat.succ_pos _)).trans_le fun _ => Nat.le_add_left _ _
  · exact .add (.of_le fun _ => by omega)
      (.add (hpow.trans_le fun _ => by omega) (.of_le fun _ => by omega))

/-- Streaming `List.map` in `ComputableInO`: runs in time and space
`O(|encList L| + (|L| + 1) * (maxElemLen + 1) ^ d)`. -/
theorem streamMap {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {f : α → β} (hf : ComputableInPolyTime f encA encB) :
    ∃ d, ComputableInO (List.map f) (encList encA) (encList encB)
      (fun L => (encList encA L).length +
        (L.length + 1) * (listMax (fun a => (encA a).length) L + 1) ^ d)
      (fun L => (encList encA L).length +
        (L.length + 1) * (listMax (fun a => (encA a).length) L + 1) ^ d) := by
  have hnext : ComputableInPolyTime (fun q : Unit × α => q.1) (encProd encUnit encA) encUnit := by
    fun_prop
  have hemit : ComputableInPolyTime (fun q : Unit × α => [f q.2])
      (encProd encUnit encA) (encList encB) :=
    (hf.comp (ComputableInPolyTime.snd encUnit encA)).cons' (ComputableInPolyTime.const [])
  have hg : ∀ (s : Unit) (L : List α), encList encB (L.map f) =
      streamEmit (fun q : Unit × α => q.1) (fun q => encList encB [f q.2]) s L := by
    intro s L; induction L with | nil => rfl | cons a t ih => simp [streamEmit, encList_cons, ih]
  obtain ⟨d_out, _, hdeg⟩ := hf.exists_degree
  obtain ⟨c_out, hc_out⟩ := hdeg.inO.length_le
  have hout : (fun q : Unit × List α => (encList encB (q.2.map f)).length) ≼
      fun q => (q.2.length + 1) * (listMax (fun a => (encA a).length) q.2 + 1) ^ d_out :=
    encList_le_of_poly_elem encB (c := 2 * c_out) (fun q => by simp) fun q b hb => by
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hb
      have h1 := Nat.pow_le_pow_left
        (Nat.add_le_add_right (le_listMax (f := fun a => (encA a).length) ha) 1) d_out
      have h2 : 1 ≤ (listMax (fun a => (encA a).length) q.2 + 1) ^ d_out :=
        Nat.one_le_pow _ _ (Nat.succ_pos _)
      nlinarith [hc_out a]
  obtain ⟨d, hsf⟩ := streamFold_const (encA := encA) (encS := encUnit) (encB := encB) ()
    hnext hemit (g := fun _ L => L.map f) hg
    (lMax := fun L => listMax (fun a => (encA a).length) L) 1
    (fun _ _ _ _ => by simp [encUnit_apply])
    (fun _ L j hj => by
      have := le_listMax (f := fun a => (encA a).length) (List.getElem_mem hj); omega)
    hout
  refine ⟨max d d_out, hsf.mono 2 (fun L => ?_) (fun L => ?_)⟩
  · have hp := Nat.mul_le_mul_left (L.length + 1) (Nat.pow_le_pow_right
      (by omega : 1 ≤ listMax (fun a => (encA a).length) L + 1) (le_max_left d d_out))
    omega
  · have hp1 := (Nat.pow_le_pow_right (by omega : 1 ≤ listMax (fun a => (encA a).length) L + 1)
      (le_max_left d d_out)).trans (Nat.le_mul_of_pos_left _ (by omega : 0 < L.length + 1))
    have hp2 := Nat.mul_le_mul_left (L.length + 1) (Nat.pow_le_pow_right
      (by omega : 1 ≤ listMax (fun a => (encA a).length) L + 1) (le_max_right d d_out))
    dsimp only; omega

/-- Streaming parameterized `List.filter` in `ComputableInO`: filters `L` by `p (par, ·)` in
time `O(|encList L| + (|L| + 1) * (|encP par| + maxElemLen + 1) ^ d)` and space
`O(|encList L| + (|encP par| + maxElemLen + 1) ^ d)`. -/
theorem streamFilterWith {π α : Type} {encP : π ↪ List Bool} {encA : α ↪ List Bool}
    {p : π × α → Bool} (hp : ComputableInPolyTime p (encProd encP encA) encBool) :
    ∃ d, ComputableInO (fun q : π × List α => q.2.filter fun a => p (q.1, a))
      (encStreamInput encP encA) (encList encA)
      (fun q => (encList encA q.2).length + (q.2.length + 1) *
        ((encP q.1).length + listMax (fun a => (encA a).length) q.2 + 1) ^ d)
      (fun q => (encList encA q.2).length +
        ((encP q.1).length + listMax (fun a => (encA a).length) q.2 + 1) ^ d) := by
  have hnext : ComputableInPolyTime (fun q : π × α => q.1) (encProd encP encA) encP := by
    fun_prop
  have hemit : ComputableInPolyTime (fun q : π × α => if p q then [q.2] else [])
      (encProd encP encA) (encList encA) :=
    hp.ite ((ComputableInPolyTime.snd encP encA).cons' (ComputableInPolyTime.const []))
      (ComputableInPolyTime.const [])
  have hg : ∀ q : π × List α, encList encA (q.2.filter fun a => p (q.1, a)) =
      streamEmit (fun r : π × α => r.1)
        (fun r => encList encA (if p r then [r.2] else [])) q.1 q.2 := by
    rintro ⟨par, L⟩
    induction L with
    | nil => rfl
    | cons a t ih =>
      rw [List.filter_cons, streamEmit]
      cases p (par, a) <;> simp [encList_cons, encList_nil, ih]
  obtain ⟨d, hsf⟩ := streamFold Prod.fst Prod.snd (fun _ => rfl) hnext hemit hg
    (lMax := fun q => (encP q.1).length + listMax (fun a => (encA a).length) q.2)
    (B := fun q => (encList encA q.2).length) 1
    (fun q j _ => by simp only [streamState, List.foldl_fixed]; omega)
    (fun q j hj => by
      have := le_listMax (f := fun a => (encA a).length) (List.getElem_mem hj); omega)
    (BigOLe.of_le fun q => length_encList_sublist encA (List.filter_sublist))
  refine ⟨max d 1, hsf.mono 3 (fun q => ?_) (fun q => ?_)⟩
  · rw [length_encProd]
    have hpow := Nat.mul_le_mul_left (q.2.length + 1) (Nat.pow_le_pow_right
      (by omega : 1 ≤ (encP q.1).length + listMax (fun a => (encA a).length) q.2 + 1)
      (le_max_left d 1))
    have hpar : (encP q.1).length ≤ (q.2.length + 1) *
        ((encP q.1).length + listMax (fun a => (encA a).length) q.2 + 1) ^ max d 1 :=
      ((by omega : (encP q.1).length ≤ _ + 1).trans
        (Nat.le_self_pow (by omega : max d 1 ≠ 0) _)).trans
        (Nat.le_mul_of_pos_left _ (by omega : 0 < q.2.length + 1))
    omega
  · have hpow := Nat.pow_le_pow_right
      (by omega : 1 ≤ (encP q.1).length + listMax (fun a => (encA a).length) q.2 + 1)
      (le_max_left d 1)
    omega

/-- Streaming parameterized `List.any` in `ComputableInO`: tests whether any element of `L`
satisfies `p (par, ·)` in time `O(|encList L| + (|L| + 1) * (|encP par| + maxElemLen + 1) ^ d)` and
space `O(|encList L| + (|encP par| + maxElemLen + 1) ^ d)`. -/
theorem streamAnyWith {π α : Type} {encP : π ↪ List Bool} {encA : α ↪ List Bool}
    {p : π × α → Bool} (hp : ComputableInPolyTime p (encProd encP encA) encBool) :
    ∃ d, ComputableInO (fun q : π × List α => q.2.any fun a => p (q.1, a))
      (encStreamInput encP encA) encBool
      (fun q => (encList encA q.2).length + (q.2.length + 1) *
        ((encP q.1).length + listMax (fun a => (encA a).length) q.2 + 1) ^ d)
      (fun q => (encList encA q.2).length +
        ((encP q.1).length + listMax (fun a => (encA a).length) q.2 + 1) ^ d) := by
  obtain ⟨d, hfilt⟩ := streamFilterWith hp
  refine ⟨d, ((ComputableInO.not' (ComputableInO.isEmpty' hfilt)).of_enc_eq fun q =>
      congrArg encBool ?_).mono 2 (fun q => ?_) (fun q => ?_)⟩
  · cases h : q.2.any fun a => p (q.1, a)
    · simp [List.filter_eq_nil_iff.2 fun a ha => by simpa using List.any_eq_false.1 h a ha]
    · obtain ⟨a, ha, hpa⟩ := List.any_eq_true.1 h
      have hne : (q.2.filter fun a => p (q.1, a)) ≠ [] :=
        List.ne_nil_of_mem (List.mem_filter.2 ⟨ha, hpa⟩)
      simp [List.isEmpty_eq_false_iff.2 hne]
  · have := length_encList_sublist encA (List.filter_sublist (l := q.2) (p := fun a => p (q.1, a)))
    omega
  · have := length_encList_sublist encA (List.filter_sublist (l := q.2) (p := fun a => p (q.1, a)))
    omega

private def evensOrOdds {α : Type*} (keep : Bool) : List α → List α
  | [] => []
  | x :: xs => if keep then x :: evensOrOdds false xs else evensOrOdds true xs

private theorem evensOrOdds_true {α : Type*} :
    ∀ L : List α, evensOrOdds true L = Turing.MultiTapeTM.streamEvens L
  | [] => rfl
  | [_] => rfl
  | _ :: _ :: rest => congrArg _ (evensOrOdds_true rest)

private theorem evensOrOdds_sublist {α : Type*} (b : Bool) (L : List α) :
    (evensOrOdds b L).Sublist L := by
  induction L generalizing b with
  | nil => exact .slnil
  | cons a t ih =>
    cases b
    · exact .cons a (ih true)
    · exact .cons_cons a (ih false)

/-- Streaming `streamEvens` (keeping elements at even indices) in `ComputableInO`: runs in time
`O(|encList L| + (|L| + 1) * (maxElemLen + 1) ^ d)` and space
`O(|encList L| + (maxElemLen + 1) ^ d)`. -/
theorem streamEvens {α : Type} (encA : α ↪ List Bool) :
    ∃ d, ComputableInO (Turing.MultiTapeTM.streamEvens (α := α)) (encList encA) (encList encA)
      (fun L => (encList encA L).length +
        (L.length + 1) * (listMax (fun a => (encA a).length) L + 1) ^ d)
      (fun L => (encList encA L).length +
        (listMax (fun a => (encA a).length) L + 1) ^ d) := by
  have hnext : ComputableInPolyTime (fun q : Bool × α => !q.1) (encProd encBool encA) encBool := by
    fun_prop
  have hemit : ComputableInPolyTime (fun q : Bool × α => if q.1 then [q.2] else [])
      (encProd encBool encA) (encList encA) :=
    (ComputableInPolyTime.fst encBool encA).ite
      ((ComputableInPolyTime.snd encBool encA).cons' (ComputableInPolyTime.const []))
      (ComputableInPolyTime.const [])
  have hg : ∀ (b : Bool) (L : List α), encList encA (evensOrOdds b L) =
      streamEmit (fun q : Bool × α => !q.1)
        (fun q => encList encA (if q.1 then [q.2] else [])) b L := by
    intro b L
    induction L generalizing b with
    | nil => cases b <;> rfl
    | cons a t ih => cases b <;> simp [evensOrOdds, streamEmit, encList_cons, encList_nil, ih]
  obtain ⟨d, hsf⟩ := streamFold_const (encA := encA) (encS := encBool) (encB := encA) true
    hnext hemit (g := evensOrOdds) hg
    (lMax := fun L => listMax (fun a => (encA a).length) L)
    (B := fun q => (encList encA q.2).length) 2
    (fun s L j _ => by simp only [encBool_apply, List.length_singleton]; omega)
    (fun _ L j hj => by
      have := le_listMax (f := fun a => (encA a).length) (List.getElem_mem hj); omega)
    (BigOLe.of_le fun q => length_encList_sublist encA (evensOrOdds_sublist q.1 q.2))
  exact ⟨d, (hsf.of_enc_eq fun L => congrArg (encList encA) (evensOrOdds_true L).symm).mono 2
    (fun _ => by omega) (fun _ => by dsimp only; omega)⟩

private def pairAdjFrom {π α β : Type*} (f : π → α → α → β) (p : π) :
    Option α → List α → List β
  | _, [] => []
  | none, a :: rest => pairAdjFrom f p (some a) rest
  | some a₀, a₁ :: rest => f p a₀ a₁ :: pairAdjFrom f p none rest

private theorem pairAdjFrom_none {π α β : Type*} (f : π → α → α → β) (p : π) :
    ∀ L : List α, pairAdjFrom f p none L = pairAdjacent (f p) L
  | [] => rfl
  | [_] => rfl
  | _ :: _ :: rest => congrArg _ (pairAdjFrom_none f p rest)

private theorem pairAdjFrom_streamEmit {π α β : Type*} (encB : β ↪ List Bool)
    (f : π → α → α → β) (s : π × Option α) (L : List α) :
    encList encB (pairAdjFrom f s.1 s.2 L) =
      streamEmit (fun q : (π × Option α) × α => (q.1.1, q.1.2.elim (some q.2) fun _ => none))
        (fun q => encList encB (q.1.2.elim [] fun a₀ => [f q.1.1 a₀ q.2])) s L := by
  rcases s with ⟨p, o⟩
  induction L generalizing o with
  | nil => rfl
  | cons a t ih =>
    cases o <;> simp [pairAdjFrom, streamEmit, encList_cons, encList_nil, ih]

private theorem streamState_pairAdj_mem {π α : Type*} (p : π) (o : Option α) (L : List α) (j : ℕ) :
    let st := streamState (p, o)
      (fun q : (π × Option α) × α => (q.1.1, q.1.2.elim (some q.2) fun _ => none)) L j
    st.1 = p ∧ (st.2 = none ∨ st.2 = o ∨ ∃ a ∈ L, st.2 = some a) := by
  have htake : ∀ (xs : List α), (∀ a ∈ xs, a ∈ L) → ∀ s : Option α,
      let st := xs.foldl (fun (st : π × Option α) (a : α) =>
        (st.1, st.2.elim (some a) fun _ => none)) (p, s)
      st.1 = p ∧ (st.2 = none ∨ st.2 = s ∨ ∃ a ∈ L, st.2 = some a) := by
    intro xs hsub s
    induction xs generalizing s with
    | nil => exact ⟨rfl, Or.inr (Or.inl rfl)⟩
    | cons a t ih =>
      simp only [List.foldl_cons]
      have ha : a ∈ L := hsub a List.mem_cons_self
      have hsub' : ∀ b ∈ t, b ∈ L := fun b hb => hsub b (List.mem_cons_of_mem _ hb)
      cases s with
      | none =>
        obtain ⟨h1, h2⟩ := ih hsub' (some a)
        exact ⟨h1, h2.imp_right fun h => h.elim (fun h => Or.inr ⟨a, ha, h⟩) Or.inr⟩
      | some _ =>
        obtain ⟨h1, h2⟩ := ih hsub' none
        exact ⟨h1, h2.elim Or.inl fun h => h.elim Or.inl (Or.inr ∘ Or.inr)⟩
  exact htake (L.take j) (fun a ha => List.take_subset j L ha) o

private theorem pairAdjFrom_mem_args {π α β : Type*} {f : π → α → α → β} {p : π} :
    ∀ (o : Option α) (L : List α), (pairAdjFrom f p o L).length ≤ L.length ∧
      ∀ b ∈ pairAdjFrom f p o L, ∃ a₀ a₁, (o = some a₀ ∨ a₀ ∈ L) ∧ a₁ ∈ L ∧ b = f p a₀ a₁
  | _, [] => ⟨le_rfl, fun _ h => absurd h List.not_mem_nil⟩
  | none, a :: t => by
    obtain ⟨hl, hm⟩ := pairAdjFrom_mem_args (some a) t
    refine ⟨hl.trans (Nat.le_succ _), fun b hb => ?_⟩
    obtain ⟨a₀, a₁, h₀, h₁, rfl⟩ := hm b hb
    exact ⟨a₀, a₁, Or.inr (h₀.elim (fun h => Option.some.inj h ▸ List.mem_cons_self)
      (List.mem_cons_of_mem _)), List.mem_cons_of_mem _ h₁, rfl⟩
  | some a₀, a₁ :: t => by
    obtain ⟨hl, hm⟩ := pairAdjFrom_mem_args none t
    refine ⟨Nat.succ_le_succ hl, fun b hb => ?_⟩
    rcases List.mem_cons.1 hb with rfl | hb
    · exact ⟨a₀, a₁, Or.inl rfl, List.mem_cons_self, rfl⟩
    · obtain ⟨x, y, hx, hy, rfl⟩ := hm b hb
      exact ⟨x, y, Or.inr (hx.elim (fun h => by simp at h) (List.mem_cons_of_mem _)),
        List.mem_cons_of_mem _ hy, rfl⟩

/-- Streaming parameterized `pairAdjacent` in `ComputableInO`: combines consecutive disjoint pairs
`(a, b)` of `L` via `f par a b` in time and space
`O(|encProd (par, L)| + (|L| + 1) * (|encP par| + maxElemLen + 1) ^ d)`. -/
theorem streamPairAdjacentWith {π α β : Type}
    {encP : π ↪ List Bool} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {f : π → α → α → β}
    (hf : ComputableInPolyTime (fun q : (π × α) × α => f q.1.1 q.1.2 q.2)
      (encProd (encProd encP encA) encA) encB) :
    ∃ d, ComputableInO (fun q : π × List α => pairAdjacent (f q.1) q.2)
      (encStreamInput encP encA) (encList encB)
      (fun q => (encStreamInput encP encA q).length + (q.2.length + 1) *
        ((encP q.1).length + listMax (fun a => (encA a).length) q.2 + 1) ^ d)
      (fun q => (encStreamInput encP encA q).length + (q.2.length + 1) *
        ((encP q.1).length + listMax (fun a => (encA a).length) q.2 + 1) ^ d) := by
  let encS := encProd encP (encOption encA)
  have hnext : ComputableInPolyTime
      (fun q : (π × Option α) × α => (q.1.1, q.1.2.elim (some q.2) fun _ => none))
      (encProd encS encA) encS :=
    ((ComputableInPolyTime.fst encP (encOption encA)).comp
      (ComputableInPolyTime.fst encS encA)).prod
      (ComputableInPolyTime.optionElimWithInput
        ((ComputableInPolyTime.snd encP (encOption encA)).comp (ComputableInPolyTime.fst encS encA))
        ((ComputableInPolyTime.optionSome encA).comp (ComputableInPolyTime.snd encS encA))
        (ComputableInPolyTime.const none))
  have hemit : ComputableInPolyTime
      (fun q : (π × Option α) × α => q.1.2.elim [] fun a₀ => [f q.1.1 a₀ q.2])
      (encProd encS encA) (encList encB) :=
    ComputableInPolyTime.optionElimWithInput
      ((ComputableInPolyTime.snd encP (encOption encA)).comp (ComputableInPolyTime.fst encS encA))
      (ComputableInPolyTime.const [])
      ((hf.comp ((((ComputableInPolyTime.fst encP (encOption encA)).comp
          (ComputableInPolyTime.fst encS encA)).comp
            (ComputableInPolyTime.fst (encProd encS encA) encA)).prod
          (ComputableInPolyTime.snd (encProd encS encA) encA) |>.prod
        ((ComputableInPolyTime.snd encS encA).comp
          (ComputableInPolyTime.fst (encProd encS encA) encA)))).cons'
        (ComputableInPolyTime.const []))
  obtain ⟨d_out, _, hdeg⟩ := hf.exists_degree
  obtain ⟨c_out, hc_out⟩ := hdeg.inO.length_le
  let M (q : (π × Option α) × List α) : ℕ :=
    (encP q.1.1).length + (encOption encA q.1.2).length + listMax (fun a => (encA a).length) q.2
  have hout : (fun q : (π × Option α) × List α =>
      (encList encB (pairAdjFrom f q.1.1 q.1.2 q.2)).length) ≼
      fun q => (q.2.length + 1) * (M q + 1) ^ d_out :=
    encList_le_of_poly_elem encB (c := 2 * c_out * 6 ^ d_out)
      (fun q => (pairAdjFrom_mem_args q.1.2 q.2).1) fun q b hb => by
        obtain ⟨a₀, a₁, h₀, h₁, rfl⟩ := (pairAdjFrom_mem_args q.1.2 q.2).2 b hb
        have ha₀ : (encA a₀).length ≤ (encOption encA q.1.2).length +
            listMax (fun a => (encA a).length) q.2 := by
          rcases h₀ with h₀ | h₀
          · rw [h₀, encOption_some, List.length_cons]; omega
          · exact (le_listMax (f := fun a => (encA a).length) h₀).trans (Nat.le_add_left _ _)
        have ha₁ : (encA a₁).length ≤ listMax (fun a => (encA a).length) q.2 :=
          le_listMax (f := fun a => (encA a).length) h₁
        have harg : (encProd (encProd encP encA) encA ((q.1.1, a₀), a₁)).length + 1 ≤
            6 * (M q + 1) := by dsimp only [M]; enc_len
        have hpow : ((encProd (encProd encP encA) encA ((q.1.1, a₀), a₁)).length + 1) ^ d_out ≤
            6 ^ d_out * (M q + 1) ^ d_out :=
          (Nat.pow_le_pow_left harg d_out).trans_eq (Nat.mul_pow _ _ _)
        have h1 : 1 ≤ 6 ^ d_out * (M q + 1) ^ d_out :=
          Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (Nat.succ_pos _))
        nlinarith [hc_out ((q.1.1, a₀), a₁)]
  obtain ⟨d, hsf⟩ := streamFold Prod.fst Prod.snd (fun _ => rfl) hnext hemit
    (g := fun q : (π × Option α) × List α => pairAdjFrom f q.1.1 q.1.2 q.2)
    (fun q => pairAdjFrom_streamEmit encB f q.1 q.2)
    (lMax := M) (B := fun q => (q.2.length + 1) * (M q + 1) ^ d_out) 3
    (fun q j _ => by
      obtain ⟨h1, h2⟩ := streamState_pairAdj_mem q.1.1 q.1.2 q.2 j
      dsimp only [encS, M]
      rw [length_encProd, h1]
      rcases h2 with h2 | h2 | ⟨a, ha, h2⟩
      · rw [h2]; simp [encOption_none]; omega
      · rw [h2]; omega
      · rw [h2, encOption_some, List.length_cons]
        have := le_listMax (f := fun a => (encA a).length) ha; omega)
    (fun q j hj => by
      have := le_listMax (f := fun a => (encA a).length) (List.getElem_mem hj)
      dsimp only [M]; omega)
    hout
  have hwrap : ComputableInO (fun q : π × List α => ((q.1, (none : Option α)), q.2))
      (encProd encP (encList encA)) (encProd encS (encList encA))
      (fun q => (encProd encP (encList encA) q).length)
      (fun q => (encProd encP (encList encA) q).length) := by
    have h := ((ComputableInO.fst encP (encList encA)).prod
      (ComputableInO.const (encIn := encProd encP (encList encA))
        (encMid := encOption encA) (none : Option α))).prod
      (ComputableInO.snd encP (encList encA))
    refine h.mono 3 (fun q => ?_) (fun q => ?_) <;> enc_len
  refine ⟨max d d_out, ((hsf.comp hwrap).of_enc_eq fun q =>
    congrArg (encList encB) (pairAdjFrom_none f q.1 q.2).symm).mono 5 (fun q => ?_) (fun q => ?_)⟩
  · dsimp only [M, encS, encStreamInput]
    have hlen : (encProd (encProd encP (encOption encA)) (encList encA) ((q.1, none), q.2)).length ≤
        2 * (encProd encP (encList encA) q).length + 3 := by enc_len
    simp only [encOption_none, List.length_nil, add_zero]
    have hp := Nat.mul_le_mul_left (q.2.length + 1) (Nat.pow_le_pow_right
      (by omega : 1 ≤ (encP q.1).length + listMax (fun a => (encA a).length) q.2 + 1)
      (le_max_left d d_out))
    omega
  · dsimp only [M, encS, encStreamInput]
    simp only [encOption_none, List.length_nil, add_zero]
    have hp1 := (Nat.pow_le_pow_right
      (by omega : 1 ≤ (encP q.1).length + listMax (fun a => (encA a).length) q.2 + 1)
      (le_max_left d d_out)).trans (Nat.le_mul_of_pos_left _ (by omega : 0 < q.2.length + 1))
    have hp2 := Nat.mul_le_mul_left (q.2.length + 1) (Nat.pow_le_pow_right
      (by omega : 1 ≤ (encP q.1).length + listMax (fun a => (encA a).length) q.2 + 1)
      (le_max_right d d_out))
    omega

end ComputableInO

end Turing.MultiTapeTM
