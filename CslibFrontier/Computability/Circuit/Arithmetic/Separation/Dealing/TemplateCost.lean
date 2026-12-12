/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC, Aviv Bar Natan
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Arithmetic.Separation.Dealing.Cut
import CslibFrontier.Tactic.CircuitBound

/-!
# The cost of the templates of the dealing program

At a state with the values of the end (`Final`), the template of the instance of GROUP at the
script of a group (`Codes.pieceTm`) costs at most `pieceBound Lc X` to fill
(`cost_pieceTm_le`), where `Lc` bounds the lengths of the codes of the names and of the digits,
and `X` bounds the numbers of the tapes, the base parties, the units, the roles and the slots and
channels of a role, and the units of a string plus one.

## Main definitions

* `pieceBound`: a bound for the cost of filling the template of a piece.

## Main results

* `cost_pieceTm_le`: the cost of filling the template of a piece.

## References

From *VP ≠ VNP over every field* [AnthropicVPVNP2026], Appendix J.3: the program `G` in the proof
of Theorem J.3 (p. 54: it writes for each piece its script). Ported from the source module
`Nc.Dl.Bd3`.
-/

public section

namespace Cslib.Circuits.Arithmetic.Separation.Dealing

open Function Finset Interpreter Interpreter.Tree Cut GroupProgram

/-- A bound for the cost of filling the template of a piece, for codes of length at most `Lc`
and at most `X` tapes, base parties, units, roles, slots and channels of a role, and units of a
string plus one. -/
@[expose] def pieceBound (Lc X : ℕ) : ℕ :=
  X * (3 * (X * (30 * Lc + 150)) + 360 * Lc + 62 * X + 2000) +
    X * (X * (X * (270 * Lc + 700) + 120) + X * (30 * Lc + 150) + 300 * Lc + 1500) +
    X * (2000 * Lc + 5000) + 1000

section Lists

variable {σ : List Bool → Tree}

@[circuit_bound] private theorem cost_listTm_le {ts : List Tm} {b : ℕ}
    (h : ∀ t ∈ ts, t.cost σ ≤ b) : (listTm ts).cost σ ≤ ts.length * (b + 100) + 20 := by
  induction ts with
  | nil => simp [listTm, Tm.cost]
  | cons t ts ih =>
    have := h t List.mem_cons_self
    have := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    simp only [listTm, Tm.cost, List.length_cons]; nlinarith

@[circuit_bound] private theorem cost_listTm_map_le {α : Type*} {l : List α} {f : α → Tm} {b : ℕ}
    (h : ∀ a ∈ l, (f a).cost σ ≤ b) :
    (listTm (l.map f)).cost σ ≤ l.length * (b + 100) + 20 := by
  simpa using cost_listTm_le (ts := l.map f) (by simpa using h)

@[circuit_bound] private theorem cost_catTm_map_le {α : Type*} {l : List α} {f : α → Tm}
    {b k : ℕ} (hc : ∀ a ∈ l, (f a).cost σ ≤ b)
    (hl : ∀ a ∈ l, ((f a).expand σ).toList.length ≤ k) :
    (catTm (l.map f)).cost σ ≤ l.length * (b + 62 * k + 250) + 20 := by
  induction l with
  | nil => simp [catTm, Tm.cost]
  | cons a l ih =>
    have := hc a List.mem_cons_self
    have := hl a List.mem_cons_self
    have := ih (fun x hx => hc x (List.mem_cons_of_mem _ hx))
      (fun x hx => hl x (List.mem_cons_of_mem _ hx))
    simp only [List.map_cons, catTm, Tm.cost, List.length_cons]; nlinarith

@[circuit_bound] private theorem cost_catTm_append (a b : List Tm) :
    (catTm (a ++ b)).cost σ ≤ (catTm a).cost σ + (catTm b).cost σ := by
  induction a with
  | nil => simp [catTm, Tm.cost]
  | cons t a ih => simp only [List.cons_append, catTm, Tm.cost]; omega

@[circuit_bound] private theorem length_expand_ifeq (p : List Bool) (t : Tree) (a b : Tm) :
    ((Tm.ifeq p t a b).expand σ).toList.length ≤
      max (a.expand σ).toList.length (b.expand σ).toList.length := by
  rw [Tm.expand]; split_ifs <;> simp

@[circuit_bound] private theorem length_expand_c (t : Tree) :
    ((Tm.c t).expand σ).toList.length = t.toList.length := rfl

@[circuit_bound] private theorem length_expand_cons (a b : Tm) :
    ((Tm.cons a b).expand σ).toList.length = (b.expand σ).toList.length + 1 := rfl

end Lists

variable {F : Type} [CommSemiring F] {K A' E U0 U1 D nI pS mm ub : ℕ}
  {M : Moves F (K + K + A') E} {S Q : Type} [Fintype S] {C : Codes S M U0 U1 D pS}
  {P : Plan M U0 U1} {grp : PlanInput M U0 U1 → Fin (K + K + A') → Fin mm}
  {tab : SlpTab P grp D nI pS} {qn : Q → ℕ} {pt : Fin K → Tree} {q : Fin (K + 1) → Q}
  {ρ : Option S → Fin (K + K) → RowData (K + K)} {n : Fin (K + K) → Fin (K + K) → Fin (U0 + 1)}
  {o : M.Channel → Fin U1} {b : UnitId (K + K) U0 M.Channel U1 → UnitContent ub}
  {st : PlanName S M U0 U1 pS → Tree} {Lc X : ℕ} {hD : 1 < D}
  (hst : Final C tab qn pt q ρ n o b st) (hnm : ∀ y, (C.name y).length ≤ Lc)
  (hdc : ∀ d, (C.digit d).length ≤ Lc)

include hst hnm hdc

omit [Fintype S] hnm in
/-- A gate value in `st` is the tree of a digit, of size at most `4 * Lc + 1`. -/
private theorem size_gate (k : Fin pS) :
    ((extend C.name st fun _ => .nil) (C.name (.gate k))).size ≤ 4 * Lc + 1 := by
  have := size_ofBits (C.digit (tab.fn k ⟨n, o⟩))
  have := hdc (tab.fn k ⟨n, o⟩)
  rw [C.name_injective.extend_apply, hst.gate, Codes.digitTree]
  omega

variable (hS : Fintype.card (Option S) ≤ X) (hK2 : K + K ≤ X)
  (hId : Fintype.card (UnitId (K + K) U0 M.Channel U1) ≤ X)
include hS hK2

omit hst hdc in
private theorem cost_basesTm (p : Fin (K + K)) :
    (C.basesTm p).cost (extend C.name st fun _ => .nil) ≤
      3 * (X * (30 * Lc + 150)) + 90 * Lc + 1000 := by
  induction p using Fin.addCases <;>
    circuit_bound [Codes.basesTm, Codes.baseTm, Fin.addCases_left, Fin.addCases_right,
      Codes.bodyTm, Codes.valueTm, Tm.cost, tapes, Finset.length_toList, Finset.card_univ,
      List.length_ofFn]

include hId

omit [Fintype S] hS hK2 in
private theorem cost_slotTm (z : M.Slot) (a : Fin (K + K + A')) :
    (C.slotTm tab hD z a).cost (extend C.name st fun _ => .nil) ≤ X * (270 * Lc + 700) + 20 := by
  have := size_gate hst hdc
  circuit_bound [Codes.slotTm, ifTm, Tm.cost, ite_self, toList_listT, Tree.toList,
    List.length_singleton, List.length_nil, UnitId.list, List.length_reverse,
    Finset.length_toList, Finset.card_univ]

variable (hSl : ∀ r : M.Role, Fintype.card ((M.law r.1).SlotAt r.2) ≤ X)
  (hCn : ∀ r : M.Role, Fintype.card ((M.law r.1).ChannelAt r.2) ≤ X)
include hSl hCn

omit [Fintype S] hS hK2 in
private theorem cost_roleTm (tg : M.Role → ℕ) (r : M.Role) :
    (C.roleTm tab tg hD r).cost (extend C.name st fun _ => .nil) ≤
      X * (X * (270 * Lc + 700) + 120) + X * (30 * Lc + 150) + 30 * Lc + 500 := by
  have := hSl r; have := hCn r; have := cost_slotTm (hD := hD) hst hnm hdc hId
  circuit_bound [Codes.roleTm, Codes.valueTm, Tm.cost, Finset.length_toList, Finset.card_univ]

omit [Fintype S] hS hK2 hId hSl hCn in
private theorem cost_endTm (hmm : mm ≤ D) (g : Fin mm) (u : UnitId (K + K) U0 M.Channel U1) :
    (C.endTm tab hD hmm g u).cost (extend C.name st fun _ => .nil) ≤ 2000 * Lc + 4000 := by
  have := size_gate hst hdc
  simp only [Codes.endTm, ifTm, Codes.fixedTm, Codes.valueTm, listTm, Tm.cost, ite_self]
  circuit_bound

omit [Fintype S] hst hnm hdc hS hK2 hId hSl hCn in
private theorem length_expand_endTm (hmm : mm ≤ D) (g : Fin mm)
    (u : UnitId (K + K) U0 M.Channel U1) :
    ((C.endTm tab hD hmm g u).expand (extend C.name st fun _ => .nil)).toList.length ≤ 1 := by
  circuit_bound [Codes.endTm, ifTm, Codes.fixedTm, listTm, toList_listT, Tree.toList,
    List.length_singleton, List.length_nil]

include hId hSl hCn

/-- **The cost of a piece.** At a state with the values of the end, filling the template of the
instance of GROUP at the script of a group costs at most `pieceBound Lc X`, if `Lc` bounds the
lengths of the codes of the names and the digits and `X` bounds the numbers of the tapes, the
base parties, the units, the roles and the slots and channels of a role, and the units of a
string plus one. -/
theorem cost_pieceTm_le (hXU0 : U0 + 1 ≤ X) (hR : Fintype.card M.Role ≤ X) (tg : M.Role → ℕ)
    (bT bub : List Bool) (hmm : mm ≤ D) (gp : Tree) (g : Fin mm) :
    (C.pieceTm tab tg bT bub hD hmm gp g).cost (extend C.name st fun _ => .nil) ≤
      pieceBound Lc X := by
  have := size_gate hst hdc
  have := cost_basesTm (st := st) hnm hS hK2
  have := cost_roleTm (hD := hD) hst hnm hdc hId hSl hCn tg
  have := cost_endTm (hD := hD) hst hnm hdc hmm g
  have := length_expand_endTm (C := C) (tab := tab) (hD := hD) (st := st) hmm g
  have : ∀ p : Fin (K + K), ((C.basesTm p).expand (extend C.name st fun _ => .nil)).toList.length ≤
      X := fun p => by
    simp [Codes.basesTm, Tm.expand, Codes.valueTm, C.name_injective.extend_apply,
      hst.selfAgree, Codes.selfAgreeTree, Tree.toList]; omega
  have : (List.finRange (K + K)).length ≤ X := by simpa using hK2
  have : (allRoles M).length ≤ X :=
    (List.Nodup.length_le_card ((pairwise_allRoles M).imp And.left)).trans hR
  circuit_bound [Codes.pieceTm, Codes.scriptTm, ifTm, listTm, Tm.cost, ite_self, Tree.toList,
    UnitId.list, List.length_singleton, List.length_nil, Nat.max_zero,
    Finset.length_toList, Finset.card_univ, pieceBound]

end Cslib.Circuits.Arithmetic.Separation.Dealing
