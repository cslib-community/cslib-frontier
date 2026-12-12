/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.FpFourierSwitching.Core
public import CslibFrontier.Computability.Circuit.Boolean.FpFourierSwitching.Restriction
import CslibFrontier.Foundations.Data.Nat.Choose
import Mathlib.Tactic.Ring

/-!
# The switching lemma for generalized DNFs over `𝔽_p`

This module proves Håstad's switching lemma over the alphabet `ZMod p` for generalized `w`-DNFs
whose literals are arbitrary nonempty unary constraints `xᵢ ∈ Sᵢ` (`Sᵢ ⊆ ZMod p`), via a `p`-ary
Razborov encoding [Hastad1986], [Razborov1995]. In particular, this handles generalized `AND`/`OR`
clauses `xᵢ ≠ aᵢ` (`Sᵢ = univ.erase aᵢ`) as well as point literals `xᵢ = aᵢ` (`Sᵢ = {aᵢ}`).

Given a `w`-DNF `F` over `(ZMod p)^n` and a base restriction `ρ₀` with `m` free variables, for
any `s ≤ ℓ` at most `#(withFreeExt ρ₀ (ℓ - s)) * (2 * p * w)^s` extensions of `ρ₀` leaving `ℓ`
variables free fail to reduce `F` to a `p`-ary decision tree of depth `< s`
(`fpDNF_card_switching_le`), hence at most a `2^(-s)` fraction fail whenever
`(4 * p^2 * w + 1) * ℓ ≤ m` (`fpDNF_card_not_shallow_le`).

## Main definitions

* `Cslib.Circuits.Boolean.FpFourierSwitching.FpLit`: unary `𝔽_p` literal `(i, S)`.
* `Cslib.Circuits.Boolean.FpFourierSwitching.FpTerm`: conjunction of unary `𝔽_p` literals.
* `Cslib.Circuits.Boolean.FpFourierSwitching.FpDNF`: disjunction of `𝔽_p` terms.
* `Cslib.Circuits.Boolean.FpFourierSwitching.ShallowFp`: a Boolean function on `(ZMod p)^n` has a
  `p`-ary decision tree of depth `< s` under a restriction `ρ`.
* `Cslib.Circuits.Boolean.FpFourierSwitching.canonTree`: canonical `p`-ary decision tree of a DNF.
* `Cslib.Circuits.Boolean.FpFourierSwitching.canonPathLen`: path length traced in `canonTree`.
* `Cslib.Circuits.Boolean.FpFourierSwitching.fpEncode`,
  `Cslib.Circuits.Boolean.FpFourierSwitching.fpDecode`: `p`-ary Razborov encoding and decoding.

## Main results

* `Cslib.Circuits.Boolean.FpFourierSwitching.eval_canonTree`: semantic correctness of `canonTree`.
* `Cslib.Circuits.Boolean.FpFourierSwitching.exists_canonPathLen_ge_of_depth`: depth-to-path-length
  witness linking `canonTree` and `canonPathLen`.
* `Cslib.Circuits.Boolean.FpFourierSwitching.fpEncode_spec`: joint specification (extension,
  free-coordinate drop, code length, literal-index bound, and invertibility) of `fpEncode` /
  `fpDecode`.
* `Cslib.Circuits.Boolean.FpFourierSwitching.fpDecode_fpEncode`: invertibility of the encoding.
* `Cslib.Circuits.Boolean.FpFourierSwitching.fpDNF_card_switching_le`: counting switching lemma
  over `𝔽_p`.
* `Cslib.Circuits.Boolean.FpFourierSwitching.fpDNF_card_not_shallow_le`: `2^(-s)` failure-fraction
  switching lemma over `𝔽_p`.

## References

* [J. Håstad, *Almost optimal lower bounds for small depth circuits*][Hastad1986]
* [A. A. Razborov, *Bounded arithmetic and lower bounds in Boolean complexity*][Razborov1995]
-/

public section

namespace Cslib.Circuits.Boolean.FpFourierSwitching

open Finset

variable {p n : ℕ}

/-- A unary `𝔽_p` literal `(i, S)` asserting `x i ∈ S`. -/
abbrev FpLit (p n : ℕ) := Fin n × Finset (ZMod p)

/-- A conjunction of unary `𝔽_p` literals. -/
abbrev FpTerm (p n : ℕ) := List (FpLit p n)

/-- A disjunction of `𝔽_p` terms (generalized DNF over `𝔽_p`). -/
abbrev FpDNF (p n : ℕ) := List (FpTerm p n)

/-- Evaluate an `𝔽_p` term on `x`. -/
@[expose] def FpTerm.eval (t : FpTerm p n) (x : Fin n → ZMod p) : Bool :=
  t.all fun l => decide (x l.1 ∈ l.2)

/-- Evaluate an `𝔽_p` DNF on `x`. -/
@[expose] def FpDNF.eval (F : FpDNF p n) (x : Fin n → ZMod p) : Bool :=
  F.any fun t => t.eval x

/-- A term is width-`w` well-formed if it has at most `w` literals, distinct coordinates, and
nonempty allowed sets. -/
@[expose] def FpTerm.WellFormed (w : ℕ) (t : FpTerm p n) : Prop :=
  t.length ≤ w ∧ (t.map Prod.fst).Nodup ∧ ∀ l ∈ t, l.2.Nonempty

/-- A DNF is width-`w` well-formed if every term is width-`w` well-formed. -/
@[expose] def FpDNF.WellFormed (w : ℕ) (F : FpDNF p n) : Prop :=
  ∀ t ∈ F, t.WellFormed w

/-- A term is falsified by `ρ` if `ρ` fixes some literal coordinate outside its allowed set. -/
@[expose] def FpTerm.FalsifiedBy (t : FpTerm p n) (ρ : FpRestrict p n) : Prop :=
  ∃ l ∈ t, ∃ a, ρ l.1 = some a ∧ a ∉ l.2

instance (t : FpTerm p n) (ρ : FpRestrict p n) : Decidable (t.FalsifiedBy ρ) := by
  unfold FpTerm.FalsifiedBy
  haveI (l : FpLit p n) : Decidable (∃ a, ρ l.1 = some a ∧ a ∉ l.2) :=
    match ρ l.1 with
    | none => isFalse (by rintro ⟨_, ⟨⟩, _⟩)
    | some a =>
      if hm : a ∈ l.2 then
        isFalse (by rintro ⟨b, hb, hnb⟩; exact hnb (Option.some.inj hb ▸ hm))
      else
        isTrue ⟨a, rfl, hm⟩
  exact inferInstance

/-- The literals of `t` whose coordinates are left free (`none`) by `ρ`. -/
@[expose] def FpTerm.freeLits (t : FpTerm p n) (ρ : FpRestrict p n) : List (FpLit p n) :=
  t.filter fun l => (ρ l.1).isNone

/-- The first term in `F` not falsified by `ρ`. -/
@[expose] def FpDNF.firstLive (F : FpDNF p n) (ρ : FpRestrict p n) : Option (FpTerm p n) :=
  F.find? fun t => !decide (t.FalsifiedBy ρ)

/-- A Boolean function `f` on `(ZMod p)^n` is `s`-shallow under restriction `ρ` if its `{0, 1}`
indicator on `ρ.fill ·` is computed by a `p`-ary decision tree of depth `< s`. -/
@[expose] def ShallowFp [NeZero p] (s : ℕ) (ρ : FpRestrict p n)
    (f : (Fin n → ZMod p) → Bool) : Prop :=
  ∃ t : FpTree p n, (∀ x, t.eval x = if f (fill ρ x) then 1 else 0) ∧ t.depth < s

/-! ### List updates on `p`-ary restrictions -/

/-- Fix each coordinate `v ∈ vs` in `ρ` to `some (x v)` from left to right. -/
@[expose] def setList : List (Fin n) → (Fin n → ZMod p) → FpRestrict p n → FpRestrict p n
  | [], _, ρ => ρ
  | v :: vs, x, ρ => setList vs x (Function.update ρ v (some (x v)))

/-- Canonical element of a nonempty subset `S ⊆ ZMod p` (or `0` if empty). -/
@[expose] noncomputable def satVal (S : Finset (ZMod p)) : ZMod p :=
  if h : S.Nonempty then h.choose else 0

/-- Fix each literal coordinate `l.1` in `ls` to `some (satVal l.2)`. -/
@[expose] noncomputable def setSat : List (FpLit p n) → FpRestrict p n → FpRestrict p n
  | [], ρ => ρ
  | l :: ls, ρ => setSat ls (Function.update ρ l.1 (some (satVal l.2)))

/-- Unfix (`none`) every coordinate `v ∈ vs` in `ρ`. -/
@[expose] def eraseList : List (Fin n) → FpRestrict p n → FpRestrict p n
  | [], ρ => ρ
  | v :: vs, ρ => eraseList vs (Function.update ρ v none)

private lemma satVal_mem {S : Finset (ZMod p)} (hS : S.Nonempty) : satVal S ∈ S := by
  unfold satVal
  split_ifs
  exact hS.choose_spec

private lemma setList_apply_of_notMem {vs : List (Fin n)} {x : Fin n → ZMod p} {ρ : FpRestrict p n}
    {v : Fin n} (hv : v ∉ vs) : setList vs x ρ v = ρ v := by
  induction vs generalizing ρ with
  | nil => rfl
  | cons u us ih =>
    have hvu : v ≠ u := fun h => hv (List.mem_cons.2 (Or.inl h))
    have hvus : v ∉ us := fun h => hv (List.mem_cons.2 (Or.inr h))
    rw [setList, ih hvus, Function.update_of_ne hvu]

private lemma setList_apply_of_mem {vs : List (Fin n)} {x : Fin n → ZMod p} {ρ : FpRestrict p n}
    {v : Fin n} (hv : v ∈ vs) : setList vs x ρ v = some (x v) := by
  induction vs generalizing ρ with
  | nil => cases hv
  | cons u us ih =>
    simp only [setList]
    by_cases hvu : v ∈ us
    · exact ih hvu
    · have heq : v = u := (List.mem_cons.1 hv).resolve_right hvu
      subst heq
      rw [setList_apply_of_notMem hvu, Function.update_self]

private lemma setList_congr {vs : List (Fin n)} {x y : Fin n → ZMod p} {ρ : FpRestrict p n}
    (hxy : ∀ v ∈ vs, x v = y v) : setList vs x ρ = setList vs y ρ := by
  funext i
  by_cases hi : i ∈ vs
  · rw [setList_apply_of_mem hi, setList_apply_of_mem hi, hxy i hi]
  · rw [setList_apply_of_notMem hi, setList_apply_of_notMem hi]

private lemma setSat_apply_of_notMem {ls : List (FpLit p n)} {ρ : FpRestrict p n}
    {v : Fin n} (hv : v ∉ ls.map Prod.fst) : setSat ls ρ v = ρ v := by
  induction ls generalizing ρ with
  | nil => rfl
  | cons l rest ih =>
    have hvl : v ≠ l.1 := fun h => hv (by simp [h])
    have hvr : v ∉ rest.map Prod.fst := fun h => hv (by simp [h])
    rw [setSat, ih hvr, Function.update_of_ne hvl]

private lemma setSat_apply_of_mem {ls : List (FpLit p n)} {ρ : FpRestrict p n}
    (hnd : (ls.map Prod.fst).Nodup) {l : FpLit p n} (hl : l ∈ ls) :
    setSat ls ρ l.1 = some (satVal l.2) := by
  induction ls generalizing ρ with
  | nil => cases hl
  | cons l₀ rest ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.1 hl with rfl | hrest
    · rw [setSat, setSat_apply_of_notMem hnd.1, Function.update_self]
    · exact ih hnd.2 hrest

private lemma eraseList_apply_of_notMem {vs : List (Fin n)} {ρ : FpRestrict p n}
    {v : Fin n} (hv : v ∉ vs) : eraseList vs ρ v = ρ v := by
  induction vs generalizing ρ with
  | nil => rfl
  | cons u us ih =>
    have hvu : v ≠ u := fun h => hv (List.mem_cons.2 (Or.inl h))
    have hvus : v ∉ us := fun h => hv (List.mem_cons.2 (Or.inr h))
    rw [eraseList, ih hvus, Function.update_of_ne hvu]

private lemma eraseList_apply_of_mem {vs : List (Fin n)} {ρ : FpRestrict p n}
    {v : Fin n} (hv : v ∈ vs) : eraseList vs ρ v = none := by
  induction vs generalizing ρ with
  | nil => cases hv
  | cons u us ih =>
    simp only [eraseList]
    by_cases hvu : v ∈ us
    · exact ih hvu
    · have heq : v = u := (List.mem_cons.1 hv).resolve_right hvu
      subst heq
      rw [eraseList_apply_of_notMem hvu, Function.update_self]

private lemma extends_setList {vs : List (Fin n)} {x : Fin n → ZMod p} {ρ : FpRestrict p n}
    (hfree : ∀ v ∈ vs, ρ v = none) : Extends (setList vs x ρ) ρ := by
  intro i a ha
  have hni : i ∉ vs := fun h => by rw [hfree i h] at ha; cases ha
  rw [setList_apply_of_notMem hni, ha]

private lemma fill_setList {vs : List (Fin n)} {x : Fin n → ZMod p} {ρ : FpRestrict p n}
    (hfree : ∀ v ∈ vs, ρ v = none) : fill (setList vs x ρ) x = fill ρ x := by
  funext i
  by_cases hi : i ∈ vs
  · simp [fill, setList_apply_of_mem hi, hfree i hi]
  · simp [fill, setList_apply_of_notMem hi]

private lemma freeCoords_setList {vs : List (Fin n)} {x : Fin n → ZMod p} {ρ : FpRestrict p n} :
    freeCoords (setList vs x ρ) = freeCoords ρ \ vs.toFinset := by
  ext i
  simp only [freeCoords, mem_filter, mem_univ, true_and, mem_sdiff, List.mem_toFinset]
  by_cases hi : i ∈ vs
  · simp [hi, setList_apply_of_mem hi]
  · simp [hi, setList_apply_of_notMem hi]

private lemma card_freeCoords_setList {vs : List (Fin n)} {x : Fin n → ZMod p} {ρ : FpRestrict p n}
    (hnd : vs.Nodup) (hfree : ∀ v ∈ vs, ρ v = none) :
    #(freeCoords (setList vs x ρ)) + vs.length = #(freeCoords ρ) := by
  have hsub : vs.toFinset ⊆ freeCoords ρ := fun v hv =>
    mem_filter.2 ⟨mem_univ v, hfree v (List.mem_toFinset.1 hv)⟩
  rw [freeCoords_setList, card_sdiff_of_subset hsub, List.toFinset_card_of_nodup hnd]
  exact Nat.sub_add_cancel ((List.toFinset_card_of_nodup hnd) ▸ card_le_card hsub)

private lemma freeCoords_setSat_eq {ls : List (FpLit p n)} {ρ : FpRestrict p n}
    (hnd : (ls.map Prod.fst).Nodup) (hfix : ∀ l ∈ ls, ρ l.1 ≠ none) :
    freeCoords (setSat ls ρ) = freeCoords ρ := by
  ext i
  simp only [freeCoords, mem_filter, mem_univ, true_and]
  by_cases hi : i ∈ ls.map Prod.fst
  · rcases List.mem_map.1 hi with ⟨l, hl, rfl⟩
    rw [setSat_apply_of_mem hnd hl]
    exact ⟨by simp, fun h => absurd h (hfix l hl)⟩
  · rw [setSat_apply_of_notMem hi]

private lemma setList_setSat_eq {ls : List (FpLit p n)} {x : Fin n → ZMod p}
    {θ : FpRestrict p n} (hθ : ∀ l ∈ ls, θ l.1 = some (x l.1)) :
    setList (ls.map Prod.fst) x (setSat ls θ) = θ := by
  funext i
  by_cases hi : i ∈ ls.map Prod.fst
  · rcases List.mem_map.1 hi with ⟨l, hl, rfl⟩
    rw [setList_apply_of_mem hi, hθ l hl]
  · rw [setList_apply_of_notMem hi, setSat_apply_of_notMem hi]

private lemma eraseList_setList_eq {vs : List (Fin n)} {x : Fin n → ZMod p} {ρ : FpRestrict p n}
    (hfree : ∀ v ∈ vs, ρ v = none) : eraseList vs (setList vs x ρ) = ρ := by
  funext i
  by_cases hi : i ∈ vs
  · rw [eraseList_apply_of_mem hi, hfree i hi]
  · rw [eraseList_apply_of_notMem hi, setList_apply_of_notMem hi]

private lemma extends_setSat {ls : List (FpLit p n)} {x : Fin n → ZMod p}
    {ρ θ : FpRestrict p n} (hfree : ∀ l ∈ ls, ρ l.1 = none)
    (hθ : Extends θ (setList (ls.map Prod.fst) x ρ)) : Extends (setSat ls θ) ρ := by
  intro i a ha
  have hni : i ∉ ls.map Prod.fst := by
    intro hm
    rcases List.mem_map.1 hm with ⟨l, hl, rfl⟩
    rw [hfree l hl] at ha
    cases ha
  rw [setSat_apply_of_notMem hni]
  exact hθ i a (by rw [setList_apply_of_notMem hni, ha])

/-! ### Canonical `p`-ary decision tree and path length -/

/-- Query every variable in `vs` sequentially, passing the extended restriction to `cont`. -/
@[expose] def queryList :
    List (Fin n) → FpRestrict p n → (FpRestrict p n → FpTree p n) → FpTree p n
  | [], ρ, cont => cont ρ
  | v :: vs, ρ, cont => FpTree.branch v fun a => queryList vs (Function.update ρ v (some a)) cont

private lemma eval_queryList (vs : List (Fin n)) (ρ : FpRestrict p n)
    (cont : FpRestrict p n → FpTree p n) (x : Fin n → ZMod p) :
    (queryList vs ρ cont).eval x = (cont (setList vs x ρ)).eval x := by
  induction vs generalizing ρ with
  | nil => rfl
  | cons v vs ih =>
    simp only [queryList, FpTree.eval, setList]
    exact ih _

private lemma exists_setList_depth_ge [NeZero p] {vs : List (Fin n)}
    (ρ : FpRestrict p n) (cont : FpRestrict p n → FpTree p n) {s : ℕ}
    (hs : s ≤ (queryList vs ρ cont).depth) :
    ∃ x : Fin n → ZMod p, s ≤ vs.length + (cont (setList vs x ρ)).depth := by
  induction vs generalizing ρ s with
  | nil => exact ⟨0, by simpa [queryList, setList] using hs⟩
  | cons v vs ih =>
    simp only [queryList, FpTree.depth, List.length_cons] at hs ⊢
    rcases Nat.eq_zero_or_pos s with rfl | hpos
    · exact ⟨0, Nat.zero_le _⟩
    · have hlt : s - 1 ≤ univ.sup fun a : ZMod p =>
          (queryList vs (Function.update ρ v (some a)) cont).depth := by omega
      obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_sup univ (univ_nonempty (α := ZMod p))
        (fun a : ZMod p => (queryList vs (Function.update ρ v (some a)) cont).depth)
      rw [ha] at hlt
      obtain ⟨x, hx⟩ := ih (Function.update ρ v (some a)) hlt
      by_cases hv : v ∈ vs
      · refine ⟨x, ?_⟩
        have hset : setList (v :: vs) x ρ = setList vs x (Function.update ρ v (some a)) := by
          funext i
          by_cases hi : i ∈ vs
          · rw [setList, setList_apply_of_mem hi, setList_apply_of_mem hi]
          · have hiv : i ≠ v := fun h => hi (h ▸ hv)
            rw [setList, setList_apply_of_notMem hi, setList_apply_of_notMem hi,
              Function.update_of_ne hiv, Function.update_of_ne hiv]
        rw [hset]
        omega
      · refine ⟨Function.update x v a, ?_⟩
        have hset : setList (v :: vs) (Function.update x v a) ρ =
            setList vs x (Function.update ρ v (some a)) := by
          simp only [setList, Function.update_self]
          exact setList_congr fun u hu =>
            Function.update_of_ne (fun (heq : u = v) => hv (heq ▸ hu)) a x
        rw [hset]
        omega

/-- Any Boolean function on `(ZMod p)^n` is `s`-shallow under any restriction `ρ` with strictly
fewer than `s` free coordinates (by querying all free coordinates). -/
theorem shallowFp_of_card_freeCoords_lt [NeZero p] {s : ℕ} {ρ : FpRestrict p n}
    (hlt : #(freeCoords ρ) < s) (f : (Fin n → ZMod p) → Bool) : ShallowFp s ρ f := by
  let vs := (freeCoords ρ).toList
  let t : FpTree p n := queryList vs ρ fun ρ' => .leaf (if f (fill ρ' 0) then 1 else 0)
  have hlen : vs.length = #(freeCoords ρ) := Finset.length_toList (freeCoords ρ)
  have hdep : ∀ (ws : List (Fin n)) (r : FpRestrict p n),
      (queryList ws r fun ρ' => .leaf (if f (fill ρ' 0) then 1 else 0)).depth ≤ ws.length := by
    intro ws
    induction ws with
    | nil => intro _; simp [queryList, FpTree.depth]
    | cons u us ih =>
      intro r
      simp only [queryList, FpTree.depth, List.length_cons]
      have hsup : (univ.sup fun a : ZMod p =>
          (queryList us (Function.update r u (some a)) fun ρ' =>
            .leaf (if f (fill ρ' 0) then 1 else 0)).depth) ≤ us.length :=
        Finset.sup_le fun a _ => ih _
      omega
  refine ⟨t, fun x => ?_, (hdep vs ρ).trans_lt (hlen.symm ▸ hlt)⟩
  rw [eval_queryList]
  simp only [FpTree.eval]
  have hfill : fill (setList vs x ρ) 0 = fill ρ x := by
    ext i
    by_cases hi : i ∈ vs
    · have hi' : i ∈ freeCoords ρ := (Finset.mem_toList).1 hi
      rw [fill, fill, setList_apply_of_mem hi, (mem_filter.1 hi').2]
      rfl
    · have hni : i ∉ freeCoords ρ := fun h => hi ((Finset.mem_toList).2 h)
      have hne : ρ i ≠ none := fun h0 => hni (mem_filter.2 ⟨mem_univ i, h0⟩)
      rcases Option.ne_none_iff_exists'.1 hne with ⟨a, ha⟩
      rw [fill, fill, setList_apply_of_notMem hi, ha]
      rfl
  rw [hfill]

/-- Canonical `p`-ary decision tree of `F : FpDNF p n` under `ρ` with recursion `fuel`. -/
@[expose] def canonTree (F : FpDNF p n) : ℕ → FpRestrict p n → FpTree p n
  | 0, _ => .leaf 0
  | fuel + 1, ρ =>
    match F.firstLive ρ with
    | none => .leaf 0
    | some t =>
      match t.freeLits ρ with
      | [] => .leaf 1
      | l :: rest =>
        queryList ((l :: rest).map Prod.fst) ρ fun ρ' => canonTree F fuel ρ'

/-- Path length traced by `x` in `canonTree F fuel ρ`. -/
@[expose] def canonPathLen (F : FpDNF p n) : ℕ → FpRestrict p n → (Fin n → ZMod p) → ℕ
  | 0, _, _ => 0
  | fuel + 1, ρ, x =>
    match F.firstLive ρ with
    | none => 0
    | some t =>
      match t.freeLits ρ with
      | [] => 0
      | l :: rest =>
        (l :: rest).length +
          canonPathLen F fuel (setList ((l :: rest).map Prod.fst) x ρ) x

/-- One-stage lower bound on `canonPathLen` from the first live term's free literals. -/
theorem le_canonPathLen_of_firstLive {F : FpDNF p n} {fuel : ℕ} {ρ : FpRestrict p n}
    {t : FpTerm p n} (hfl : F.firstLive ρ = some t) (x : Fin n → ZMod p) :
    (t.freeLits ρ).length ≤ canonPathLen F (fuel + 1) ρ x := by
  simp only [canonPathLen, hfl]
  cases t.freeLits ρ <;> simp

private lemma term_eval_fill_false_of_falsified {t : FpTerm p n} {ρ : FpRestrict p n}
    (hf : t.FalsifiedBy ρ) (x : Fin n → ZMod p) : t.eval (fill ρ x) = false := by
  rcases hf with ⟨l, hl, a, hρ, hna⟩
  simp only [FpTerm.eval, List.all_eq_false]
  exact ⟨l, hl, by simp [fill, hρ, hna]⟩

private lemma term_eval_fill_true_of_freeLits_nil {t : FpTerm p n} {ρ : FpRestrict p n}
    (hnf : ¬ t.FalsifiedBy ρ) (hnil : t.freeLits ρ = []) (x : Fin n → ZMod p) :
    t.eval (fill ρ x) = true := by
  simp only [FpTerm.eval, List.all_eq_true, decide_eq_true_eq]
  intro l hl
  cases hρ : ρ l.1 with
  | none =>
    have hmem : l ∈ t.freeLits ρ := List.mem_filter.2 ⟨hl, by simp [hρ]⟩
    rw [hnil] at hmem
    cases hmem
  | some a =>
    have ha : a ∈ l.2 := by
      by_contra hna
      exact hnf ⟨l, hl, a, hρ, hna⟩
    simpa [fill, hρ] using ha

private lemma freeLits_fst_eq_none {t : FpTerm p n} {ρ : FpRestrict p n} {ls : List (FpLit p n)}
    (hls : t.freeLits ρ = ls) : ∀ v ∈ ls.map Prod.fst, ρ v = none := by
  intro v hv
  rcases List.mem_map.1 hv with ⟨l', hl', rfl⟩
  have hl'' : l' ∈ t.freeLits ρ := hls ▸ hl'
  exact Option.isNone_iff_eq_none.1 (List.mem_filter.1 hl'').2

/-- For any DNF `F` and recursion fuel strictly exceeding `#(freeCoords ρ)`,
`canonTree F fuel ρ` evaluates to the `{0, 1}` indicator of `F.eval (fill ρ ·)`. -/
theorem eval_canonTree (F : FpDNF p n) :
    ∀ (fuel : ℕ) (ρ : FpRestrict p n), #(freeCoords ρ) < fuel →
      ∀ x, (canonTree F fuel ρ).eval x = if F.eval (fill ρ x) then 1 else 0
  | 0, _, hlt, _ => by omega
  | fuel + 1, ρ, hlt, x => by
    simp only [canonTree]
    cases hfl : F.firstLive ρ with
    | none =>
      have hEv : F.eval (fill ρ x) = false := by
        simp only [FpDNF.eval, List.any_eq_false]
        intro t ht
        have hf : t.FalsifiedBy ρ := by
          have h := List.find?_eq_none.1 hfl t ht; simpa using h
        rw [term_eval_fill_false_of_falsified hf x]; simp
      simp [FpTree.eval, hEv]
    | some t =>
      dsimp only
      have htMem := List.mem_of_find?_eq_some hfl
      have hnf : ¬ t.FalsifiedBy ρ := by
        have h := List.find?_some hfl; simpa using h
      cases hls : t.freeLits ρ with
      | nil =>
        have hEv : F.eval (fill ρ x) = true := by
          simp only [FpDNF.eval, List.any_eq_true]
          exact ⟨t, htMem, term_eval_fill_true_of_freeLits_nil hnf hls x⟩
        simp [FpTree.eval, hEv]
      | cons l rest =>
        dsimp only
        rw [eval_queryList]
        have hfree := freeLits_fst_eq_none hls
        have hss : freeCoords (setList ((l :: rest).map Prod.fst) x ρ) ⊂ freeCoords ρ := by
          rw [freeCoords_setList]
          refine (Finset.ssubset_iff_of_subset sdiff_subset).2 ⟨l.1, ?_, by simp⟩
          exact mem_filter.2 ⟨mem_univ l.1, hfree l.1 (by simp)⟩
        have hlt' : #(freeCoords (setList ((l :: rest).map Prod.fst) x ρ)) < fuel :=
          Nat.lt_of_lt_of_le (Finset.card_lt_card hss) (Nat.lt_succ_iff.1 hlt)
        rw [eval_canonTree F fuel _ hlt' x, fill_setList hfree]

/-- `canonPathLen F fuel ρ x` depends only on the values of `x` on `freeCoords ρ`. -/
theorem canonPathLen_congr (F : FpDNF p n) :
    ∀ (fuel : ℕ) (ρ : FpRestrict p n) {x y : Fin n → ZMod p},
      (∀ i ∈ freeCoords ρ, x i = y i) →
      canonPathLen F fuel ρ x = canonPathLen F fuel ρ y
  | 0, _, _, _, _ => rfl
  | fuel + 1, ρ, x, y, hxy => by
    simp only [canonPathLen]
    cases hfl : F.firstLive ρ with
    | none => rfl
    | some t =>
      dsimp only
      cases hls : t.freeLits ρ with
      | nil => rfl
      | cons l rest =>
        dsimp only
        have hfree := freeLits_fst_eq_none hls
        have hset : setList ((l :: rest).map Prod.fst) x ρ =
            setList ((l :: rest).map Prod.fst) y ρ :=
          setList_congr fun v hv => hxy v (mem_filter.2 ⟨mem_univ v, hfree v hv⟩)
        rw [hset]
        congr 1
        refine canonPathLen_congr F fuel _ fun i hi => hxy i ?_
        exact (extends_setList hfree).freeCoords_subset hi

/-- For any DNF `F`, if `canonTree F fuel ρ` has depth at least `s`, then some input `x` traces a
canonical path of length at least `s` in `canonPathLen F fuel ρ`. -/
theorem exists_canonPathLen_ge_of_depth [NeZero p] (F : FpDNF p n) :
    ∀ (fuel : ℕ) (ρ : FpRestrict p n) {s : ℕ},
      s ≤ (canonTree F fuel ρ).depth → ∃ x : Fin n → ZMod p, s ≤ canonPathLen F fuel ρ x
  | 0, _, s, hs => ⟨0, by simpa [canonTree, FpTree.depth, canonPathLen] using hs⟩
  | fuel + 1, ρ, s, hs => by
    simp only [canonTree] at hs
    cases hfl : F.firstLive ρ with
    | none =>
      simp only [hfl] at hs
      exact ⟨0, by simpa [canonPathLen, FpTree.depth, hfl] using hs⟩
    | some t =>
      simp only [hfl] at hs
      cases hls : t.freeLits ρ with
      | nil =>
        simp only [hls] at hs
        exact ⟨0, by simpa [canonPathLen, FpTree.depth, hfl, hls] using hs⟩
      | cons l rest =>
        simp only [hls] at hs
        let vs := (l :: rest).map Prod.fst
        obtain ⟨x₁, hx₁⟩ := exists_setList_depth_ge (vs := vs) ρ (canonTree F fuel) hs
        have hsub_s : s - vs.length ≤ (canonTree F fuel (setList vs x₁ ρ)).depth := by omega
        obtain ⟨x₂, hx₂⟩ := exists_canonPathLen_ge_of_depth F fuel (setList vs x₁ ρ) hsub_s
        let x : Fin n → ZMod p := vs.toFinset.piecewise x₁ x₂
        have hset : setList vs x ρ = setList vs x₁ ρ :=
          setList_congr fun v hv => by simp [x, hv]
        have hcongr : canonPathLen F fuel (setList vs x₁ ρ) x =
            canonPathLen F fuel (setList vs x₁ ρ) x₂ := by
          refine canonPathLen_congr F fuel _ fun i hi => ?_
          have hni : i ∉ vs.toFinset := by
            rw [freeCoords_setList] at hi
            exact (mem_sdiff.1 hi).2
          simp [x, hni]
        refine ⟨x, ?_⟩
        simp only [canonPathLen, hfl, hls]
        change s ≤ (l :: rest).length + canonPathLen F fuel (setList vs x ρ) x
        rw [hset, hcongr]
        have hlen : vs.length = (l :: rest).length := List.length_map Prod.fst
        omega

/-! ### `p`-ary Razborov encoding and decoding -/

/-- Encode one stage of free literals `step` of term `t` under input `x`. -/
@[expose] def encodeStage (t : FpTerm p n) (x : Fin n → ZMod p) :
    List (FpLit p n) → List (ℕ × ZMod p × Bool)
  | [] => []
  | [l] => [((t.map Prod.fst).idxOf l.1, x l.1, true)]
  | l :: l' :: rest =>
    ((t.map Prod.fst).idxOf l.1, x l.1, false) :: encodeStage t x (l' :: rest)

/-- Decode one stage of tokens for term `t` starting from restriction `θ`. -/
@[expose] def decodeStage (t : FpTerm p n) :
    FpRestrict p n → List (ℕ × ZMod p × Bool) →
    FpRestrict p n × List (Fin n) × List (ℕ × ZMod p × Bool)
  | θ, [] => (θ, [], [])
  | θ, (idx, val, isEnd) :: rest =>
    match (t.map Prod.fst)[idx]? with
    | none => (θ, [], rest)
    | some v =>
      let θ' := Function.update θ v (some val)
      if isEnd then (θ', [v], rest)
      else
        let (θ'', vs, rem) := decodeStage t θ' rest
        (θ'', v :: vs, rem)

private lemma encodeStage_length (t : FpTerm p n) (x : Fin n → ZMod p) (step : List (FpLit p n)) :
    (encodeStage t x step).length = step.length := by
  induction step with
  | nil => rfl
  | cons l rest ih =>
    cases rest with
    | nil => rfl
    | cons l' rest' => simp [encodeStage, ih]

private lemma encodeStage_idx_lt {w : ℕ} {t : FpTerm p n} (ht : t.WellFormed w)
    (x : Fin n → ZMod p) {step : List (FpLit p n)} (hsub : ∀ l ∈ step, l ∈ t) :
    ∀ e ∈ encodeStage t x step, e.1 < w := by
  induction step with
  | nil => intro e he; cases he
  | cons l rest ih =>
    have hl : l.1 ∈ t.map Prod.fst := List.mem_map.2 ⟨l, hsub l (List.mem_cons.2 (Or.inl rfl)), rfl⟩
    have hlt : (t.map Prod.fst).idxOf l.1 < w :=
      (List.idxOf_lt_length_iff.2 hl).trans_le (by simpa using ht.1)
    cases rest with
    | nil =>
      intro e he
      simp only [encodeStage, List.mem_singleton] at he
      rw [he]
      exact hlt
    | cons l' rest' =>
      intro e he
      rcases List.mem_cons.1 he with rfl | he'
      · exact hlt
      · exact ih (fun u hu => hsub u (List.mem_cons.2 (Or.inr hu))) e he'

private lemma decodeStage_length_lt (t : FpTerm p n) (θ : FpRestrict p n)
    (c : ℕ × ZMod p × Bool) (cs : List (ℕ × ZMod p × Bool)) :
    (decodeStage t θ (c :: cs)).2.2.length < (c :: cs).length := by
  induction cs generalizing θ c with
  | nil =>
    rcases c with ⟨idx, val, isEnd⟩
    simp only [decodeStage]
    cases h : (t.map Prod.fst)[idx]? with
    | none => simp
    | some v =>
      by_cases he : isEnd <;> simp [he]
  | cons c' cs' ih =>
    rcases c with ⟨idx, val, isEnd⟩
    simp only [decodeStage]
    cases h : (t.map Prod.fst)[idx]? with
    | none => simp
    | some v =>
      by_cases he : isEnd
      · simp [he]
      · simp only [he]
        exact (ih _ c').trans (Nat.lt_succ_self _)

private lemma decodeStage_encodeStage {t : FpTerm p n}
    (x : Fin n → ZMod p) (θ : FpRestrict p n) {step : List (FpLit p n)}
    (hne : step ≠ []) (hsub : ∀ l ∈ step, l ∈ t) (rest : List (ℕ × ZMod p × Bool)) :
    decodeStage t θ (encodeStage t x step ++ rest) =
      (setList (step.map Prod.fst) x θ, step.map Prod.fst, rest) := by
  induction step generalizing θ with
  | nil => exact absurd rfl hne
  | cons l tail ih =>
    have hlMem : l.1 ∈ t.map Prod.fst :=
      List.mem_map.2 ⟨l, hsub l (List.mem_cons.2 (Or.inl rfl)), rfl⟩
    have hidx : (t.map Prod.fst)[(t.map Prod.fst).idxOf l.1]? = some l.1 := by
      have hlt : (t.map Prod.fst).idxOf l.1 < (t.map Prod.fst).length :=
        List.idxOf_lt_length_iff.2 hlMem
      rw [List.getElem?_eq_getElem hlt, List.getElem_idxOf hlt]
    cases tail with
    | nil =>
      simp [encodeStage, decodeStage, hidx, setList]
    | cons l' tail' =>
      have hne' : l' :: tail' ≠ [] := List.cons_ne_nil _ _
      have hsub' : ∀ u ∈ l' :: tail', u ∈ t := fun u hu => hsub u (List.mem_cons.2 (Or.inr hu))
      simp only [encodeStage, List.cons_append, decodeStage, hidx, Bool.false_eq_true, ite_false,
        List.map_cons, setList]
      rw [ih (Function.update θ l.1 (some (x l.1))) hne' hsub']
      rfl

/-- `p`-ary Razborov encoder: extends `ρ` along up to `rem` queried coordinates of `canonTree`
on `x`, emitting one code token per fixed coordinate (length `rem` whenever
`rem ≤ canonPathLen F fuel ρ x`). -/
@[expose] noncomputable def fpEncode (F : FpDNF p n) (x : Fin n → ZMod p) :
    ℕ → FpRestrict p n → FpRestrict p n × List (ℕ × ZMod p × Bool)
  | 0, ρ => (ρ, [])
  | rem + 1, ρ =>
    match F.firstLive ρ with
    | none => (ρ, [])
    | some t =>
      match t.freeLits ρ with
      | [] => (ρ, [])
      | l :: rest =>
        let step := (l :: rest).take (rem + 1)
        let ρ' := setList (step.map Prod.fst) x ρ
        let r := fpEncode F x (rem + 1 - step.length) ρ'
        (setSat step r.1, encodeStage t x step ++ r.2)
termination_by rem => rem
decreasing_by
  simp only [List.length_take, List.length_cons]
  omega

/-- `p`-ary Razborov decoder: replays the encoded stages and erases the queried coordinates to
recover `ρ`. -/
@[expose] def fpDecode (F : FpDNF p n) :
    FpRestrict p n → List (ℕ × ZMod p × Bool) → FpRestrict p n
  | θ, [] => θ
  | θ, c :: cs =>
    match F.firstLive θ with
    | none => θ
    | some t =>
      match _h : decodeStage t θ (c :: cs) with
      | (θ', vs, rem) => eraseList vs (fpDecode F θ' rem)
termination_by _ cs => cs.length
decreasing_by
  have hlt := decodeStage_length_lt t θ c cs
  rw [_h] at hlt
  exact hlt

private lemma find?_eq_some_of_imp {α : Type*} (L : List α) (p q : α → Bool) {a : α}
    (h : L.find? p = some a) (himp : ∀ b ∈ L, q b = true → p b = true) (hqa : q a = true) :
    L.find? q = some a := by
  induction L with
  | nil => simp at h
  | cons x xs ih =>
    simp only [List.find?_cons] at h ⊢
    cases hpx : p x
    · have hqx : q x = false := by
        cases hq : q x
        · rfl
        · exact absurd (himp x (List.mem_cons.2 (Or.inl rfl)) hq) (by simp [hpx])
      simp only [hpx] at h
      simp only [hqx]
      exact ih h (fun b hb => himp b (List.mem_cons.2 (Or.inr hb)))
    · simp only [hpx, Option.some.injEq] at h
      subst h
      simp [hqa]

private lemma firstLive_setSat {w : ℕ} {F : FpDNF p n} (hF : F.WellFormed w)
    {ρ θ_rest : FpRestrict p n} {t : FpTerm p n} {x : Fin n → ZMod p}
    (hfl : F.firstLive ρ = some t) {step : List (FpLit p n)}
    (hstep_sub : step.Sublist (t.freeLits ρ))
    (hθ_ext : Extends θ_rest (setList (step.map Prod.fst) x ρ))
    (hrest_free : ∀ l ∈ t.freeLits ρ, l ∉ step → θ_rest l.1 = none) :
    F.firstLive (setSat step θ_rest) = some t := by
  have htMem := List.mem_of_find?_eq_some hfl
  have hwt := hF t htMem
  have hnf : ¬ t.FalsifiedBy ρ := by
    have h := List.find?_some hfl; simpa using h
  have hfree : ∀ l ∈ step, ρ l.1 = none := fun l hl =>
    Option.isNone_iff_eq_none.1 (List.mem_filter.1 (hstep_sub.subset hl)).2
  have hExt : Extends (setSat step θ_rest) ρ := extends_setSat hfree hθ_ext
  have hnd_step : (step.map Prod.fst).Nodup :=
    hwt.2.1.sublist ((hstep_sub.trans List.filter_sublist).map Prod.fst)
  have hnf_θ : ¬ t.FalsifiedBy (setSat step θ_rest) := by
    rintro ⟨l, hl, a, ha, hna⟩
    by_cases hls : l ∈ step
    · rw [setSat_apply_of_mem hnd_step hls, Option.some.injEq] at ha
      exact hna (ha ▸ satVal_mem (hwt.2.2 l hl))
    · have hni : l.1 ∉ step.map Prod.fst := by
        intro hm
        rcases List.mem_map.1 hm with ⟨l', hl', heq⟩
        have hl't : l' ∈ t := (List.mem_filter.1 (hstep_sub.subset hl')).1
        exact hls ((List.inj_on_of_nodup_map hwt.2.1 hl hl't heq.symm) ▸ hl')
      rw [setSat_apply_of_notMem hni] at ha
      cases hρ : ρ l.1 with
      | none =>
        have hlfl : l ∈ t.freeLits ρ := List.mem_filter.2 ⟨hl, by simp [hρ]⟩
        rw [hrest_free l hlfl hls] at ha
        cases ha
      | some b =>
        have hθb := hExt l.1 b hρ
        rw [setSat_apply_of_notMem hni, ha, Option.some.injEq] at hθb
        exact hnf ⟨l, hl, a, hθb ▸ hρ, hna⟩
  refine find?_eq_some_of_imp F _ _ hfl (fun t' _ hq => ?_) (by simp [hnf_θ])
  simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hq ⊢
  intro hf
  rcases hf with ⟨l, hl, a, hρ, hna⟩
  exact hq ⟨l, hl, a, hExt l.1 a hρ, hna⟩

private lemma fpEncode_rest_free {w : ℕ} {F : FpDNF p n} {t : FpTerm p n} (hwt : t.WellFormed w)
    (x : Fin n → ZMod p) {m : ℕ} {ρ : FpRestrict p n} {l : FpLit p n} {rest : List (FpLit p n)}
    (hls : t.freeLits ρ = l :: rest) :
    let step := (l :: rest).take (m + 1)
    let r := fpEncode F x (m + 1 - step.length) (setList (step.map Prod.fst) x ρ)
    ∀ u ∈ t.freeLits ρ, u ∉ step → r.1 u.1 = none := by
  intro step r u hu hnu
  have hstep_sub : step.Sublist (t.freeLits ρ) := hls ▸ List.take_sublist _ _
  have hstep_t : ∀ u' ∈ step, u' ∈ t := fun u' hu' =>
    (List.mem_filter.1 (hstep_sub.subset hu')).1
  by_cases hcase : m + 1 ≤ (l :: rest).length
  · have hzero : m + 1 - step.length = 0 := by
      have hlen : step.length = m + 1 := List.length_take_of_le hcase; omega
    have hr1 : r.1 = setList (step.map Prod.fst) x ρ := by
      have : r = (setList (step.map Prod.fst) x ρ, []) := by
        change fpEncode F x (m + 1 - step.length) (setList (step.map Prod.fst) x ρ) = _
        rw [hzero]; unfold fpEncode; rfl
      exact congrArg Prod.fst this
    rw [hr1]
    have hni : u.1 ∉ step.map Prod.fst := fun hm => by
      rcases List.mem_map.1 hm with ⟨u', hu', heq⟩
      exact hnu
        ((List.inj_on_of_nodup_map hwt.2.1 (List.mem_filter.1 hu).1 (hstep_t u' hu') heq.symm) ▸
          hu')
    rw [setList_apply_of_notMem hni]
    exact Option.isNone_iff_eq_none.1 (List.mem_filter.1 hu).2
  · have hEq : step = l :: rest := List.take_of_length_le (by omega)
    exact absurd (by rw [hEq]; simpa [← hls] using hu) hnu

private lemma fpEncode_step_spec {w : ℕ} {F : FpDNF p n} (hF : F.WellFormed w)
    (x : Fin n → ZMod p) {m : ℕ} {ρ : FpRestrict p n} {t : FpTerm p n} {l : FpLit p n}
    {rest : List (FpLit p n)} (hfl : F.firstLive ρ = some t) (hls : t.freeLits ρ = l :: rest)
    (hih : let step := (l :: rest).take (m + 1)
      let ρ' := setList (step.map Prod.fst) x ρ
      let r := fpEncode F x (m + 1 - step.length) ρ'
      Extends r.1 ρ' ∧ #(freeCoords r.1) + (m + 1 - step.length) = #(freeCoords ρ') ∧
        r.2.length = m + 1 - step.length ∧ (∀ e ∈ r.2, e.1 < w) ∧ fpDecode F r.1 r.2 = ρ') :
    let r := fpEncode F x (m + 1) ρ
    Extends r.1 ρ ∧ #(freeCoords r.1) + (m + 1) = #(freeCoords ρ) ∧
      r.2.length = m + 1 ∧ (∀ e ∈ r.2, e.1 < w) ∧ fpDecode F r.1 r.2 = ρ := by
  set ls := l :: rest
  set step := ls.take (m + 1)
  set ρ' := setList (step.map Prod.fst) x ρ
  set r := fpEncode F x (m + 1 - step.length) ρ'
  rcases hih with ⟨hExt', hCard', hLen', hIdx', hDec'⟩
  have hwt := hF t (List.mem_of_find?_eq_some hfl)
  have hstep_sub : step.Sublist (t.freeLits ρ) := hls ▸ List.take_sublist _ _
  have hstep_t : ∀ u ∈ step, u ∈ t := fun u hu => (List.mem_filter.1 (hstep_sub.subset hu)).1
  have hfree_step : ∀ u ∈ step, ρ u.1 = none := fun u hu =>
    Option.isNone_iff_eq_none.1 (List.mem_filter.1 (hstep_sub.subset hu)).2
  have hfree_vs : ∀ v ∈ step.map Prod.fst, ρ v = none := fun v hv => by
    rcases List.mem_map.1 hv with ⟨u, hu, rfl⟩
    exact hfree_step u hu
  have hnd_step : (step.map Prod.fst).Nodup :=
    hwt.2.1.sublist ((hstep_sub.trans List.filter_sublist).map Prod.fst)
  have hstep_ne : step ≠ [] := by simp [step, ls]
  have hEnc : fpEncode F x (m + 1) ρ = (setSat step r.1, encodeStage t x step ++ r.2) := by
    conv_lhs => unfold fpEncode
    simp only [hfl, hls]
    rfl
  rw [hEnc]
  dsimp only
  have hfl_θ : F.firstLive (setSat step r.1) = some t :=
    firstLive_setSat hF hfl hstep_sub hExt' (fpEncode_rest_free hwt x hls)
  have hfix_r1 : ∀ u ∈ step, r.1 u.1 = some (x u.1) := fun u hu =>
    hExt' u.1 (x u.1) (setList_apply_of_mem (List.mem_map.2 ⟨u, hu, rfl⟩))
  have hcard_ρ' := card_freeCoords_setList (x := x) hnd_step hfree_vs
  have hcard_θ : #(freeCoords (setSat step r.1)) = #(freeCoords r.1) :=
    congrArg Finset.card (freeCoords_setSat_eq hnd_step fun u hu => by rw [hfix_r1 u hu]; simp)
  have hstep_le : step.length ≤ m + 1 := List.length_take_le _ _
  refine ⟨extends_setSat hfree_step hExt', ?_, ?_, ?_, ?_⟩
  · simp only [List.length_map] at hcard_ρ'
    have hcard_p : #(freeCoords ρ') + step.length = #(freeCoords ρ) := hcard_ρ'
    have hcard_r : #(freeCoords r.1) + (m + 1 - step.length) = #(freeCoords ρ') := hCard'
    rw [hcard_θ]
    omega
  · rw [List.length_append, encodeStage_length, hLen']
    omega
  · intro e he
    rcases List.mem_append.1 he with h1 | h2
    · exact encodeStage_idx_lt hwt x hstep_t e h1
    · exact hIdx' e h2
  · cases hc : encodeStage t x step with
    | nil =>
      have hlen0 := congrArg List.length hc
      rw [encodeStage_length, List.length_nil] at hlen0
      have hpos := List.length_pos_iff.2 hstep_ne
      omega
    | cons c₀ cs₀ =>
      rw [List.cons_append]
      conv_lhs => unfold fpDecode
      rw [hfl_θ]
      dsimp only
      simp only [← List.cons_append, ← hc,
        decodeStage_encodeStage x (setSat step r.1) hstep_ne hstep_t r.2]
      rw [setList_setSat_eq hfix_r1, hDec', eraseList_setList_eq hfree_vs]

/-- Joint specification and invertibility of `fpEncode` / `fpDecode`: whenever
`rem ≤ canonPathLen F fuel ρ x`, `r := fpEncode F x rem ρ` extends `ρ`, fixes exactly `rem`
additional free coordinates, emits a length-`rem` code whose literal indices are `< w`, and
decodes back to `ρ` under `fpDecode F`. -/
theorem fpEncode_spec {w : ℕ} {F : FpDNF p n} (hF : F.WellFormed w)
    (x : Fin n → ZMod p) :
    ∀ (rem fuel : ℕ) (ρ : FpRestrict p n), rem ≤ canonPathLen F fuel ρ x →
      let r := fpEncode F x rem ρ
      Extends r.1 ρ ∧
      #(freeCoords r.1) + rem = #(freeCoords ρ) ∧
      r.2.length = rem ∧
      (∀ e ∈ r.2, e.1 < w) ∧
      fpDecode F r.1 r.2 = ρ := by
  intro rem
  induction rem using Nat.strongRecOn with
  | ind rem ih =>
    intro fuel ρ hle
    cases rem with
    | zero =>
      have h0 : fpEncode F x 0 ρ = (ρ, []) := by unfold fpEncode; rfl
      simp only [h0]
      refine ⟨Extends.refl ρ, Nat.add_zero _, rfl, (fun _ h => nomatch h), ?_⟩
      unfold fpDecode
      rfl
    | succ m =>
      cases fuel with
      | zero => simp [canonPathLen] at hle
      | succ fuel' =>
        simp only [canonPathLen] at hle
        cases hfl : F.firstLive ρ with
        | none => simp [hfl] at hle
        | some t =>
          simp only [hfl] at hle
          cases hls : t.freeLits ρ with
          | nil => simp [hls] at hle
          | cons l rest =>
            simp only [hls] at hle
            let step := (l :: rest).take (m + 1)
            have hpos : 0 < step.length := by simp [step]
            have hrem_le : m + 1 - step.length ≤
                canonPathLen F fuel' (setList (step.map Prod.fst) x ρ) x := by
              by_cases hcase : m + 1 ≤ (l :: rest).length
              · have hlen : step.length = m + 1 := List.length_take_of_le hcase; omega
              · have hEq : step = l :: rest := List.take_of_length_le (by omega)
                rw [hEq]; omega
            exact fpEncode_step_spec hF x hfl hls
              (ih (m + 1 - step.length) (by omega) fuel' _ hrem_le)

/-- Invertibility of `fpEncode` via `fpDecode` whenever `s ≤ canonPathLen F fuel ρ x` for a
well-formed DNF `F`. -/
theorem fpDecode_fpEncode {w : ℕ} {F : FpDNF p n} (hF : F.WellFormed w)
    (x : Fin n → ZMod p) {s fuel : ℕ} {ρ : FpRestrict p n} (hle : s ≤ canonPathLen F fuel ρ x) :
    let r := fpEncode F x s ρ
    fpDecode F r.1 r.2 = ρ :=
  (fpEncode_spec hF x s fuel ρ hle).2.2.2.2

/-- **Counting switching lemma over `𝔽_p`**: for a width-`w` generalized DNF `F` over `(ZMod p)^n`
and `s ≤ ℓ`, at most `#(withFreeExt ρ₀ (ℓ - s)) * (2 * p * w)^s` extensions of `ρ₀` with `ℓ` free
coordinates fail to make `F` `s`-shallow. -/
theorem fpDNF_card_switching_le [NeZero p] {w s ℓ : ℕ} {F : FpDNF p n} (hF : F.WellFormed w)
    (ρ₀ : FpRestrict p n) (hsℓ : s ≤ ℓ)
    [DecidablePred fun ρ : FpRestrict p n => ¬ ShallowFp s ρ F.eval] :
    #((withFreeExt ρ₀ ℓ).filter fun ρ => ¬ ShallowFp s ρ F.eval) ≤
      #(withFreeExt ρ₀ (ℓ - s)) * (2 * p * w) ^ s := by
  let bad := (withFreeExt ρ₀ ℓ).filter fun ρ => ¬ ShallowFp s ρ F.eval
  let cod := withFreeExt ρ₀ (ℓ - s) ×ˢ (univ : Finset (Fin s → Fin w × ZMod p × Bool))
  have hlong (ρ : FpRestrict p n) (hρ : ρ ∈ bad) :
      ∃ x : Fin n → ZMod p, s ≤ canonPathLen F (ℓ + 1) ρ x := by
    have hmem := mem_filter.1 hρ
    have hfc : #(freeCoords ρ) = ℓ := (mem_withFreeExt_iff.1 hmem.1).2
    have hdep : s ≤ (canonTree F (ℓ + 1) ρ).depth := by
      by_contra hlt
      push Not at hlt
      exact hmem.2 ⟨canonTree F (ℓ + 1) ρ, eval_canonTree F (ℓ + 1) ρ (by omega), hlt⟩
    exact exists_canonPathLen_ge_of_depth F (ℓ + 1) ρ hdep
  let enc (ρ : {ρ : FpRestrict p n // ρ ∈ bad}) :
      FpRestrict p n × (Fin s → Fin w × ZMod p × Bool) :=
    let x := (hlong ρ.val ρ.property).choose
    let r := fpEncode F x s ρ.val
    have hspec := fpEncode_spec hF x s (ℓ + 1) ρ.val (hlong ρ.val ρ.property).choose_spec
    (r.1, fun j =>
      let e := r.2[j.val]'(hspec.2.2.1.symm ▸ j.isLt)
      (⟨e.1, hspec.2.2.2.1 e (List.getElem_mem _)⟩, e.2))
  have hmaps : ∀ ρ ∈ bad.attach, enc ρ ∈ cod := by
    intro ρ _
    have hρ₀ := mem_withFreeExt_iff.1 (mem_filter.1 ρ.property).1
    have hspec := fpEncode_spec hF (hlong ρ.val ρ.property).choose s (ℓ + 1) ρ.val
      (hlong ρ.val ρ.property).choose_spec
    refine mem_product.2 ⟨mem_withFreeExt_iff.2 ⟨hspec.1.trans hρ₀.1, ?_⟩, mem_univ _⟩
    have hc := hspec.2.1
    change #(freeCoords (fpEncode F (hlong ρ.val ρ.property).choose s ρ.val).1) = ℓ - s
    omega
  have hinj : Set.InjOn enc bad.attach := by
    intro ρ₁ _ ρ₂ _ heq
    have h1 := fpEncode_spec hF (hlong ρ₁.val ρ₁.property).choose s (ℓ + 1) ρ₁.val
      (hlong ρ₁.val ρ₁.property).choose_spec
    have h2 := fpEncode_spec hF (hlong ρ₂.val ρ₂.property).choose s (ℓ + 1) ρ₂.val
      (hlong ρ₂.val ρ₂.property).choose_spec
    have hfst : (enc ρ₁).1 = (enc ρ₂).1 := congrArg Prod.fst heq
    dsimp only [enc] at hfst
    have hsnd : (fpEncode F (hlong ρ₁.val ρ₁.property).choose s ρ₁.val).2 =
        (fpEncode F (hlong ρ₂.val ρ₂.property).choose s ρ₂.val).2 := by
      refine List.ext_getElem (h1.2.2.1.trans h2.2.2.1.symm) fun k hk₁ hk₂ => ?_
      have hj : (enc ρ₁).2 ⟨k, h1.2.2.1 ▸ hk₁⟩ = (enc ρ₂).2 ⟨k, h1.2.2.1 ▸ hk₁⟩ :=
        congrFun (congrArg Prod.snd heq) ⟨k, h1.2.2.1 ▸ hk₁⟩
      dsimp only [enc] at hj
      have h1' := congrArg (fun q => q.1.val) hj
      have h2' := congrArg Prod.snd hj
      exact Prod.ext h1' h2'
    apply Subtype.ext
    rw [← h1.2.2.2.2, ← h2.2.2.2.2, hfst, hsnd]
  have hcard : #bad ≤ #cod := by
    rw [← card_attach (s := bad)]
    exact Finset.card_le_card_of_injOn enc hmaps hinj
  refine hcard.trans_eq ?_
  rw [card_product, card_univ, Fintype.card_fun, Fintype.card_prod, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin, ZMod.card, Fintype.card_bool]
  ring

/-- **Failure-fraction switching lemma over `𝔽_p`**: for a width-`w` generalized DNF `F` and base
restriction `ρ₀` with `m` free coordinates, at most a `2^(-s)` fraction of extensions of `ρ₀`
leaving `ℓ` variables free fail to make `F` `s`-shallow whenever `(4 * p^2 * w + 1) * ℓ ≤ m`. -/
theorem fpDNF_card_not_shallow_le [NeZero p] {w s ℓ : ℕ} {F : FpDNF p n} (hF : F.WellFormed w)
    (ρ₀ : FpRestrict p n) (hℓ : (4 * p ^ 2 * w + 1) * ℓ ≤ #(freeCoords ρ₀))
    [DecidablePred fun ρ : FpRestrict p n => ¬ ShallowFp s ρ F.eval] :
    2 ^ s * #((withFreeExt ρ₀ ℓ).filter fun ρ => ¬ ShallowFp s ρ F.eval) ≤ #(withFreeExt ρ₀ ℓ) := by
  set m := #(freeCoords ρ₀)
  rcases lt_or_ge ℓ s with hlt | hsℓ
  · have hemp : ((withFreeExt ρ₀ ℓ).filter fun ρ => ¬ ShallowFp s ρ F.eval) = ∅ := by
      rw [filter_eq_empty_iff]
      intro ρ hρ hns
      exact hns (shallowFp_of_card_freeCoords_lt ((mem_withFreeExt_iff.1 hρ).2.symm ▸ hlt) F.eval)
    rw [hemp]
    simp
  · have hℓm : ℓ ≤ m := (Nat.le_mul_of_pos_left ℓ (by omega)).trans hℓ
    have hsw := fpDNF_card_switching_le hF ρ₀ hsℓ
    rw [card_withFreeExt] at hsw ⊢
    have hpow : m - (ℓ - s) = (m - ℓ) + s := by omega
    have hch := Nat.pow_mul_choose_sub_le_choose_of_mul_le hsℓ hℓ
    have h4 : (4 * p ^ 2 * w) ^ s = 2 ^ s * p ^ s * (2 * p * w) ^ s := by
      rw [← mul_pow, ← mul_pow]
      congr 1
      ring
    calc 2 ^ s * #((withFreeExt ρ₀ ℓ).filter fun ρ => ¬ ShallowFp s ρ F.eval)
        ≤ 2 ^ s * (m.choose (ℓ - s) * p ^ (m - (ℓ - s)) * (2 * p * w) ^ s) :=
          Nat.mul_le_mul_left _ hsw
      _ = (4 * p ^ 2 * w) ^ s * m.choose (ℓ - s) * p ^ (m - ℓ) := by
          rw [hpow, pow_add, h4]; ring
      _ ≤ m.choose ℓ * p ^ (m - ℓ) := Nat.mul_le_mul_right _ hch

end Cslib.Circuits.Boolean.FpFourierSwitching
