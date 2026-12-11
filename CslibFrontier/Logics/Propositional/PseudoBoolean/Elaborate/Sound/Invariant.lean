/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.PseudoBoolean.Elaborate.Propagate
public import CslibFrontier.Logics.Propositional.PseudoBoolean.RupComplete

/-!
# Structural invariants and helpers for propagation engine soundness

Shared array/byte-array lemmas, literal-code decoding, stored-term representations (`Rep`),
assignment well-formedness (`AsgOk`, `AsgExt`, `AsgProgress`), forcing chains (`ChainFrom`),
the engine state invariant (`InvCore`, `SlackOk`, `SlackOkBut`, `Inv`), and propagation/loop
postconditions (`PropOut`, `LitsPerm`) used by the `Elaborate.Sound` proof modules.
-/

public section

namespace Cslib.Logic.PL.VeriPB.Elab.Sound

open PBConstr

/-! ### Arrays and byte arrays -/

theorem getElem!_eq {α : Type} [Inhabited α] (a : Array α) (i : ℕ) :
    a[i]! = a[i]?.getD default := by
  simp [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?]

theorem ByteArray.get!_eq (b : ByteArray) (i : ℕ) : b.get! i = b.data[i]! := by
  cases b
  rfl

theorem ByteArray.data_set! (b : ByteArray) (i : ℕ) (v : UInt8) :
    (b.set! i v).data = b.data.set! i v := by
  cases b
  rfl

/-- A byte read after a write. -/
theorem ByteArray.get!_set! (b : ByteArray) (i j : ℕ) (v : UInt8) :
    (b.set! i v).get! j = if i = j ∧ i < b.size then v else b.get! j := by
  simp only [ByteArray.get!_eq, ByteArray.data_set!, getElem!_eq, Array.set!_eq_setIfInBounds,
    Array.getElem?_setIfInBounds, ← ByteArray.size_data]
  split_ifs <;> grind

/-- A byte read after writing two distinct in-bounds indices. -/
theorem ByteArray.get!_setPair (b : ByteArray) {i j : ℕ} (hi : i < b.size) (hj : j < b.size)
    (x y : UInt8) (m : ℕ) :
    ((b.set! i x).set! j y).get! m = if m = j then y else if m = i then x else b.get! m := by
  rw [ByteArray.get!_set!, ByteArray.get!_set!, ByteArray.size_set!]
  by_cases h1 : m = j
  · subst h1
    simp [hj]
  · by_cases h2 : m = i
    · subst h2
      simp [hi, h1, Ne.symm h1]
    · simp [h1, h2, Ne.symm h1, Ne.symm h2]

theorem ByteArray.get!_push (b : ByteArray) (j : ℕ) (v : UInt8) :
    (b.push v).get! j = if j = b.size then v else b.get! j := by
  simp only [ByteArray.get!_eq, ByteArray.data_push, getElem!_eq, Array.getElem?_push,
    ← ByteArray.size_data]
  split_ifs <;> simp

theorem ByteArray.get!_ge (b : ByteArray) {j : ℕ} (h : b.size ≤ j) : b.get! j = 0 := by
  rw [ByteArray.get!_eq, getElem!_eq, Array.getElem?_eq_none (by
    rw [ByteArray.size_data]
    exact h)]
  rfl

theorem ByteArray.get!_set!_zero (b : ByteArray) (i c : ℕ) :
    (b.set! i 0).get! c = if c = i then 0 else b.get! c := by
  rw [ByteArray.get!_set!]
  by_cases hc : c = i
  · subst hc
    by_cases hl : c < b.size
    · simp [hl]
    · simp [hl, ByteArray.get!_ge _ (Nat.le_of_not_lt hl)]
  · simp [hc, Ne.symm hc]

theorem getElem!_set! {α : Type} [Inhabited α] (a : Array α) (i j : ℕ) (v : α) :
    (a.set! i v)[j]! = if i = j ∧ i < a.size then v else a[j]! := by
  simp only [getElem!_eq, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
  split_ifs <;> grind

theorem getElem!_set {α : Type} [Inhabited α] (a : Array α) (i j : ℕ) (v : α)
    (hi : i < a.size) : (a.set i v hi)[j]! = if i = j then v else a[j]! := by
  simp only [getElem!_eq, Array.getElem?_set]
  split_ifs <;> grind

theorem getElem!_set!_of_lt {α : Type} [Inhabited α] (a : Array α) {i : ℕ}
    (hi : i < a.size) (j : ℕ) (v : α) : (a.set! i v)[j]! = if i = j then v else a[j]! := by
  rw [getElem!_set!]
  simp only [hi, and_true]

theorem filter_beq_eq_nil {α β : Type} [DecidableEq β] {l : List α} {f : α → β} {x : β}
    (h : ∀ a ∈ l, f a ≠ x) : l.filter (f · == x) = [] :=
  List.filter_eq_nil_iff.2 fun a ha => by simpa [beq_iff_eq] using h a ha

theorem getElem!_push {α : Type} [Inhabited α] (a : Array α) (x : α) (i : ℕ) :
    (a.push x)[i]! = if i = a.size then x else a[i]! := by
  simp only [getElem!_eq, Array.getElem?_push]
  split <;> rfl

theorem getElem!_pop {α : Type} [Inhabited α] (a : Array α) {c : ℕ}
    (hc : c + 1 < a.size) : a.pop[c]! = a[c]! := by
  simp only [getElem!_eq, Array.getElem?_pop]
  rw [ite_eq_left (show c < a.size - 1 by omega)]

theorem getElem!_shrink {α : Type} [Inhabited α] (a : Array α) {n c : ℕ} (hc : c < n) :
    (a.shrink n)[c]! = a[c]! := by
  simp only [getElem!_eq, Array.shrink_eq_take]
  congr 1
  rw [Array.take_eq_extract, Array.getElem?_extract]
  split
  · simp
  · rename_i h'
    rw [Array.getElem?_eq_none (by omega)]

theorem getElem?_swapIfInBounds {α : Type} (a : Array α) (i j k : ℕ) :
    (a.swapIfInBounds i j)[k]? =
      if i < a.size ∧ j < a.size then (if k = i then a[j]? else if k = j then a[i]? else a[k]?)
      else a[k]? := by
  by_cases hi : i < a.size <;> by_cases hj : j < a.size
  · rw [Array.swapIfInBounds_def]
    simp only [hi, hj, dite_true]
    rw [Array.getElem?_swap]
    grind
  all_goals simp [Array.swapIfInBounds_def, hi, hj]

/-- A pure `Id` `forIn` loop with a conditional update is a `List.foldl`. -/
theorem forIn_ite_yield {α β : Type} (p : α → β → Prop) [∀ a b, Decidable (p a b)]
    (f : α → β → β) (L : List α) (init : β) :
    forIn (m := Id) L init (fun a b =>
      if p a b then pure (.yield (f a b)) else pure (.yield b)) =
    pure (L.foldl (fun b a => if p a b then f a b else b) init) := by
  have h : (fun a b => if p a b then (pure (.yield (f a b)) : Id (ForInStep β))
      else pure (.yield b)) =
      fun a b => pure (.yield (if p a b then f a b else b)) := by
    funext a b
    split <;> rfl
  rw [h, List.forIn_pure_yield_eq_foldl]

/-! ### Literal codes -/

theorem xor_one_div_two (ℓ : ℕ) : (ℓ ^^^ 1) / 2 = ℓ / 2 := by
  rw [Nat.xor_div_two]
  simp

theorem xor_one_mod_two (ℓ : ℕ) : (ℓ ^^^ 1) % 2 = (ℓ + 1) % 2 := by
  have := @Nat.xor_mod_two_eq_one ℓ 1
  grind

theorem xor_one_xor_one (ℓ : ℕ) : ℓ ^^^ 1 ^^^ 1 = ℓ := by
  rw [Nat.xor_assoc]
  simp

theorem xor_one_ne (ℓ : ℕ) : ℓ ^^^ 1 ≠ ℓ := fun h => by
  have := xor_one_mod_two ℓ
  rw [h] at this
  omega

theorem xor_one_lt {ℓ n : ℕ} : ℓ ^^^ 1 < 2 * n ↔ ℓ < 2 * n := by
  have := xor_one_div_two ℓ
  omega

/-- Two codes on the same variable with the same sign are equal. -/
theorem code_eq {ℓ m : ℕ} (h1 : ℓ / 2 = m / 2) (h2 : ℓ % 2 = m % 2) : ℓ = m := by omega

/-- Codes on the same variable are equal or opposite. -/
theorem code_eq_or_xor {ℓ m : ℕ} (h : ℓ / 2 = m / 2) : m = ℓ ∨ m = ℓ ^^^ 1 := by
  have h1 := xor_one_div_two ℓ
  have h2 := xor_one_mod_two ℓ
  by_cases hm : m % 2 = ℓ % 2
  · exact Or.inl (code_eq h.symm hm)
  · exact Or.inr (code_eq (by omega) (by omega))

/-- The literal of a code: `2 i` is the `i`-th variable met, `2 i + 1` its negation. -/
@[expose] def dec (vars : Array ℕ) (ℓ : ℕ) : Literal ℕ := (vars[ℓ / 2]!, ℓ % 2 == 0)

theorem dec_xor (vars : Array ℕ) (ℓ : ℕ) :
    dec vars (ℓ ^^^ 1) = Std.Sat.Literal.negate (dec vars ℓ) := by
  simp only [dec, xor_one_div_two, Std.Sat.Literal.negate, xor_one_mod_two]
  congr 1
  rcases Nat.mod_two_eq_zero_or_one ℓ with h | h <;> simp [h, Nat.add_mod]

/-- Decoding is injective on the codes of the variables met. -/
theorem dec_inj {vars : Array ℕ} (hv : vars.toList.Nodup) {ℓ m : ℕ}
    (hℓ : ℓ < 2 * vars.size) (hm : m < 2 * vars.size) (h : dec vars ℓ = dec vars m) : ℓ = m := by
  simp only [dec, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  have hi : ℓ / 2 < vars.size := by omega
  have hj : m / 2 < vars.size := by omega
  rw [getElem!_pos vars _ hi, getElem!_pos vars _ hj] at h1
  have := (List.Nodup.getElem_inj_iff hv (i := ℓ / 2) (j := m / 2) (hi := by simpa using hi)
    (hj := by simpa using hj)).1 (by simpa using h1)
  refine code_eq this ?_
  rcases Nat.mod_two_eq_zero_or_one ℓ with a | a <;>
    rcases Nat.mod_two_eq_zero_or_one m with b | b <;>
    simp_all

/-- The literals of the first `k` entries of a trail of codes. -/
@[expose] def tlits (vars : Array ℕ) (trail : Array ℕ) (k : ℕ) : List (Literal ℕ) :=
  (trail.toList.take k).map (dec vars)

/-- Membership of a decoded literal in a decoded trail is membership of the code. -/
theorem dec_mem_tlits {vars trail : Array ℕ} (hv : vars.toList.Nodup)
    (ht : ∀ m ∈ trail, m < 2 * vars.size) {ℓ : ℕ} (hℓ : ℓ < 2 * vars.size) (k : ℕ) :
    dec vars ℓ ∈ tlits vars trail k ↔ ℓ ∈ trail.toList.take k := by
  simp only [tlits, List.mem_map]
  constructor
  · rintro ⟨m, hm, he⟩
    have hm' : m < 2 * vars.size := ht m (by simpa using List.mem_of_mem_take hm)
    rw [dec_inj hv hℓ hm' he.symm]
    exact hm
  · exact fun h => ⟨ℓ, h, rfl⟩

/-- Codes of the variables met decode the same once more variables are met. -/
theorem dec_ext {vars vars' : Array ℕ} (h : vars.toList <+: vars'.toList) {ℓ : ℕ}
    (hℓ : ℓ < 2 * vars.size) : dec vars' ℓ = dec vars ℓ := by
  have hi : ℓ / 2 < vars.size := by omega
  have hi' : ℓ / 2 < vars'.size := by
    have := h.length_le
    simp only [Array.length_toList] at this
    omega
  simp only [dec]
  rw [getElem!_pos vars _ hi, getElem!_pos vars' _ hi']
  congr 1
  have := h.getElem (i := ℓ / 2) (by simpa using hi)
  simpa using this.symm

theorem tlits_ext {vars vars' trail : Array ℕ} (h : vars.toList <+: vars'.toList)
    (ht : ∀ m ∈ trail, m < 2 * vars.size) (k : ℕ) : tlits vars' trail k = tlits vars trail k := by
  simp only [tlits]
  refine List.map_congr_left fun m hm => dec_ext h (ht m ?_)
  simpa using List.mem_of_mem_take hm

theorem tlits_take_sub {vars trail : Array ℕ} {k : ℕ} :
    ∀ l ∈ tlits vars trail k, l ∈ tlits vars trail trail.size := by
  intro l hl
  simp only [tlits, List.mem_map] at hl ⊢
  obtain ⟨m, hm, rfl⟩ := hl
  exact ⟨m, by
    rw [List.take_of_length_le (by simp)]
    exact List.mem_of_mem_take hm, rfl⟩

theorem take_succ {a : Array ℕ} {i : ℕ} (hi : i < a.size) :
    a.toList.take (i + 1) = a.toList.take i ++ [a[i]] := by
  simp [List.take_add_one, hi]

theorem tlits_succ {vars trail : Array ℕ} {i : ℕ} (hi : i < trail.size) :
    tlits vars trail (i + 1) = tlits vars trail i ++ [dec vars trail[i]] := by
  simp [tlits, take_succ hi]

/-! ### The invariant -/

/-- The consecutive pairs of a list. -/
@[expose] def pairsL : List ℕ → List (ℕ × ℕ)
  | a :: b :: r => (a, b) :: pairsL r
  | _ => []

/-- A list of pairs, flattened. -/
@[expose] def flatL : List (ℕ × ℕ) → List ℕ
  | [] => []
  | p :: ps => p.1 :: p.2 :: flatL ps

/-- The total of the second components of the pairs naming `c`. -/
@[expose] def psum (c : ℕ) (P : List (ℕ × ℕ)) : ℕ := ((P.filter (·.1 == c)).map (·.2)).sum

/-- The total of the second components of the pairs of `os` naming `c`. -/
abbrev wsum (c : ℕ) (os : Array ℕ) : ℕ := psum c (pairsL os.toList)

theorem pairsL_drop (l : List ℕ) (i : ℕ) (h : i + 1 < l.length) :
    pairsL (l.drop i) = (l[i], l[i + 1]) :: pairsL (l.drop (i + 2)) := by
  rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons h]
  rfl

theorem pairsL_short {l : List ℕ} (h : l.length ≤ 1) : pairsL l = [] := by
  match l, h with
  | [], _ => rfl
  | [_], _ => rfl

theorem flatL_append (A B : List (ℕ × ℕ)) : flatL (A ++ B) = flatL A ++ flatL B := by
  induction A with
  | nil => rfl
  | cons p A ih => simp [flatL, ih]

theorem pairsL_flatL (L : List (ℕ × ℕ)) : pairsL (flatL L) = L := by
  induction L with
  | nil => rfl
  | cons p L ih => simp [flatL, pairsL, ih]

theorem flatL_even (L : List (ℕ × ℕ)) : (flatL L).length % 2 = 0 := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    simp only [flatL, List.length_cons]
    omega

theorem pairsL_append : ∀ (A : List ℕ), A.length % 2 = 0 → ∀ B : List (ℕ × ℕ),
    pairsL (A ++ flatL B) = pairsL A ++ B
  | [], _, B => pairsL_flatL B
  | [_], h, _ => by simp at h
  | a :: b :: A, h, B => by
    simp only [List.cons_append, pairsL, List.cons.injEq, true_and]
    exact pairsL_append A (by
      simp only [List.length_cons] at h
      omega) B

theorem length_flatL : ∀ B : List (ℕ × ℕ), (flatL B).length = 2 * B.length
  | [] => rfl
  | p :: B => by
    simp [flatL, length_flatL B]
    omega

theorem flatL_pairsL : ∀ A : List ℕ, A.length % 2 = 0 → flatL (pairsL A) = A
  | [], _ => rfl
  | [_], h => by simp at h
  | a :: b :: A, h => by
    simp only [pairsL, flatL, List.cons.injEq, true_and]
    exact flatL_pairsL A (by
      simp only [List.length_cons] at h
      omega)

theorem psum_append (c : ℕ) (A B : List (ℕ × ℕ)) :
    psum c (A ++ B) = psum c A + psum c B := by
  simp [psum, List.filter_append]

theorem psum_single (c : ℕ) (p : ℕ × ℕ) :
    psum c [p] = if p.1 = c then p.2 else 0 := by
  by_cases h : p.1 = c <;> simp [psum, h]

/-- Dropping the pairs of dead constraints keeps the weight of a live one. -/
theorem wsum_filter {alive : ByteArray} {c : ℕ} (hc : alive.get! c ≠ 0)
    {os arr : Array ℕ}
    (harr : arr.toList = flatL ((pairsL os.toList).filter fun p => alive.get! p.1 != 0)) :
    wsum c arr = wsum c os := by
  simp only [wsum, psum, harr, pairsL_flatL, List.filter_filter]
  congr 2
  refine List.filter_congr fun p _ => ?_
  by_cases hp : p.1 = c
  · simp [hp, hc]
  · simp [hp]

theorem wsum_append {os : Array ℕ} {A : List ℕ} {B : List (ℕ × ℕ)}
    (hos : os.toList = A ++ flatL B) (hA : A.length % 2 = 0) (c : ℕ) :
    wsum c os = psum c (pairsL A) + psum c B := by
  rw [wsum, hos, pairsL_append A hA B, psum_append]

/-- The terms of `c` with positive coefficients. -/
@[expose] def posTerms (c : PBConstr) : List (ℕ × Literal ℕ) := c.terms.filter (0 < ·.1)

/-- The terms the engine stores for the record `r`: coefficient and literal code by position. -/
@[expose] def stored (lits coeffs : Array ℕ) (r : CRec) : List (ℕ × ℕ) :=
  (List.range r.size).map fun k => (coeffs[r.start + k]!, lits[r.start + k]!)

/-- The codes at positions `[p, p + k)`. -/
@[expose] def seg (L : Array ℕ) (p k : ℕ) : List ℕ :=
  (List.range k).map fun t => L[p + t]!

theorem seg_succ (L : Array ℕ) (p k : ℕ) :
    seg L p (k + 1) = seg L p k ++ [L[p + k]!] := by
  simp [seg, List.range_succ]

/-- The literal codes the engine stores for the record `r`. -/
abbrev scodes (lits : Array ℕ) (r : CRec) : List ℕ := seg lits r.start r.size

/-- The stored literal codes are the second projections of the stored `(coeff, code)` pairs. -/
theorem scodes_eq_map_stored (lits coeffs : Array ℕ) (r : CRec) :
    scodes lits r = (stored lits coeffs r).map Prod.snd := by
  simp [scodes, seg, stored, List.map_map, Function.comp_def]

theorem mem_scodes {lits coeffs : Array ℕ} {r : CRec} {p : ℕ × ℕ}
    (hp : p ∈ stored lits coeffs r) : p.2 ∈ scodes lits r := by
  rw [scodes_eq_map_stored lits coeffs r]
  exact List.mem_map_of_mem hp

/-- The record `r` propagates through slack counters. -/
@[expose] def reg (r : CRec) : Bool := !r.clause && decide (0 < r.degree)

theorem reg_clause_false {r : CRec} (h : reg r = true) : r.clause = false := by
  simp only [reg, Bool.and_eq_true, Bool.not_eq_true'] at h
  exact h.1

theorem reg_of_clause {r : CRec} (h : r.clause = true) : reg r = false := by
  simp [reg, h]

/-- A recorded conflict `cf` names a live constraint with negative slack on the full trail. -/
@[expose] def ConflOk (vars : Array ℕ) (G : ℕ → Option PBConstr) (trail : Array ℕ)
    (cf : Option ℕ) : Prop :=
  ∀ k, cf = some k → ∃ pc, G k = some pc ∧ VeriPB.slack (tlits vars trail trail.size) pc < 0

theorem ConflOk.none {vars : Array ℕ} {G : ℕ → Option PBConstr} {trail : Array ℕ} :
    ConflOk vars G trail none := fun _ h => by cases h

theorem ConflOk.some {vars : Array ℕ} {G : ℕ → Option PBConstr} {trail : Array ℕ}
    {k : ℕ} {pc : PBConstr} (hG : G k = some pc)
    (hsl : VeriPB.slack (tlits vars trail trail.size) pc < 0) :
    ConflOk vars G trail (some k) := fun _ h => by
  cases h
  exact ⟨pc, hG, hsl⟩

/-- The assignment carried by a `Hot` loop result. -/
abbrev hotAsg (h : Hot) : Asg := ⟨h.value, h.reason, h.tpos, h.trail⟩

/-- Every occurrence list is either unchanged or compacted by dropping dead constraints. -/
@[expose] def OccFiltered (alive : ByteArray) (occ occ' : Array (Array ℕ)) : Prop :=
  ∀ ℓ : ℕ, occ'[ℓ]! = occ[ℓ]! ∨
    occ'[ℓ]!.toList = flatL ((pairsL occ[ℓ]!.toList).filter fun p => alive.get! p.1 != 0)

theorem OccFiltered.refl (alive : ByteArray) (occ : Array (Array ℕ)) :
    OccFiltered alive occ occ := fun _ => Or.inl rfl

/-- Filtering out the dead pairs twice is filtering once. -/
theorem OccFiltered.trans {alive : ByteArray} {occ₀ occ₁ occ₂ : Array (Array ℕ)}
    (h1 : OccFiltered alive occ₀ occ₁) (h2 : OccFiltered alive occ₁ occ₂) :
    OccFiltered alive occ₀ occ₂ := fun ℓ => by
  rcases h2 ℓ with h2 | h2
  · rw [h2]
    exact h1 ℓ
  · rcases h1 ℓ with h1 | h1
    · rw [← h1]
      exact Or.inr h2
    · refine Or.inr ?_
      rw [h2, h1, pairsL_flatL, List.filter_filter]
      exact congrArg flatL (List.filter_congr fun p _ => by simp)

/-- The engine record `r`, with the term arrays, represents the constraint `pc`: the same degree
and the codes of its terms with positive coefficients; for a constraint propagating through its
slack, the same coefficients too; for a clause, a positive degree, two terms at least, and a
slack of the empty trail at least the true one. -/
structure Rep (vars lits coeffs : Array ℕ) (r : CRec) (pc : PBConstr) : Prop where
  degree : r.degree = pc.degree
  lt : ∀ ℓ ∈ scodes lits r, ℓ < 2 * vars.size
  codes : ((scodes lits r).map (dec vars)).Perm ((posTerms pc).map (·.2))
  terms : r.clause = false →
    ((stored lits coeffs r).map fun p => (p.1, dec vars p.2)).Perm (posTerms pc)
  clause : r.clause = true →
    0 < pc.degree ∧ 2 ≤ r.size ∧ (coeffSum pc.terms : ℤ) - pc.degree ≤ r.slack0

/-- A well-formed assignment over `n` variables: values agree with the trail, which assigns each
variable at most once, and the trail positions are recorded. -/
structure AsgOk (n : ℕ) (a : Asg) : Prop where
  value_size : a.value.size = 2 * n
  reason_size : a.reason.size = n
  tpos_size : a.tpos.size = n
  trail_lt : ∀ ℓ ∈ a.trail, ℓ < 2 * n
  nodup : (a.trail.toList.map (· / 2)).Nodup
  value_eq : ∀ ℓ, ℓ < 2 * n →
    a.value.get! ℓ = if ℓ ∈ a.trail then 1 else if ℓ ^^^ 1 ∈ a.trail then 2 else 0
  tpos_eq : ∀ k (hk : k < a.trail.size), a.tpos[a.trail[k] / 2]! = k

/-- A code and its negation are not both on the trail. -/
theorem not_both {n : ℕ} {a : Asg} (h : AsgOk n a) {m : ℕ} (hm : m ∈ a.trail)
    (hm' : m ^^^ 1 ∈ a.trail) : False := by
  have := List.inj_on_of_nodup_map h.nodup (Array.mem_def.1 hm) (Array.mem_def.1 hm')
    (xor_one_div_two m).symm
  exact xor_one_ne m this.symm

/-- Every trail entry from `m` on is forced, on the entries before it, by its reason. -/
@[expose] def ChainFrom (vars : Array ℕ) (G : ℕ → Option PBConstr) (m : ℕ) (a : Asg) : Prop :=
  ∀ k (hk : k < a.trail.size), m ≤ k → ∃ pc, G a.reason[a.trail[k] / 2]! = some pc ∧
    Forces (tlits vars a.trail k) pc (dec vars a.trail[k])

/-- `a'` extends the trail of `a`, keeping the reasons of its entries. -/
@[expose] def AsgExt (a a' : Asg) : Prop :=
  a.trail.toList <+: a'.trail.toList ∧ ∀ ℓ ∈ a.trail, a'.reason[ℓ / 2]! = a.reason[ℓ / 2]!

/-- The structural invariant of the engine, relative to the constraints `G` of its live engine
indices. -/
structure InvCore (s : EState) (G : ℕ → Option PBConstr) : Prop where
  nodup : s.vars.toList.Nodup
  idx_some : ∀ x i, s.varIdx[x]? = some i → i < s.vars.size ∧ s.vars[i]! = x
  idx_mem : ∀ i, i < s.vars.size → s.varIdx[s.vars[i]!]? = some i
  asg : AsgOk s.vars.size s.asg
  watches_size : s.watches.size = 2 * s.vars.size
  occ_size : s.occ.size = 2 * s.vars.size
  qhead_le : s.qhead ≤ s.asg.trail.size
  cons_pos : 1 ≤ s.cons.size
  cpos_size : s.cpos.size = s.cons.size
  slack_size : s.slack.size = s.cons.size
  alive_size : s.cons.size ≤ s.alive.size
  rr_size : s.cons.size ≤ s.rootReason.size
  coeffs_size : s.coeffs.size = s.lits.size
  layout : ∀ c, 1 ≤ c → c < s.cons.size → s.cons[c]!.start = s.cpos[c]! ∧
    s.cons[c]!.start + s.cons[c]!.size =
      if c + 1 < s.cons.size then s.cpos[c + 1]! else s.lits.size
  alive0 : s.alive.get! 0 = 0
  live : ∀ c, (G c).isSome ↔ c < s.cons.size ∧ s.alive.get! c ≠ 0
  rep : ∀ c pc, G c = some pc → Rep s.vars s.lits s.coeffs s.cons[c]! pc
  occ_even : ∀ ℓ : ℕ, s.occ[ℓ]!.size % 2 = 0
  occ_name : ∀ ℓ : ℕ, ∀ p ∈ pairsL s.occ[ℓ]!.toList, p.1 < s.cons.size ∧
    (s.alive.get! p.1 ≠ 0 → reg s.cons[p.1]! = true)
  occ_exact : ∀ c pc, G c = some pc → reg s.cons[c]! = true → ∀ ℓ : ℕ,
    wsum c s.occ[ℓ]! = (((stored s.lits s.coeffs s.cons[c]!).filter (·.2 == ℓ)).map (·.1)).sum
  watch_name : ∀ ℓ : ℕ, ∀ c ∈ s.watches[ℓ]!, c < s.cons.size ∧ s.cons[c]!.clause = true
  watch_count : ∀ c pc, G c = some pc → s.cons[c]!.clause = true → ∀ ℓ : ℕ,
    s.watches[ℓ]!.count c ≤ [s.lits[s.cons[c]!.start]!, s.lits[s.cons[c]!.start + 1]!].count ℓ
  roots : ∀ i ∈ s.roots, i < s.cons.size ∧ (s.cons[i]!.clause = true ∨ 0 < s.cons[i]!.degree)

/-- The slack counter of every live constraint propagating through it is its slack on the
processed part of the trail. -/
@[expose] def SlackOk (s : EState) (G : ℕ → Option PBConstr) : Prop :=
  ∀ c pc, G c = some pc → reg s.cons[c]! = true →
    s.slack[c]! = VeriPB.slack (tlits s.vars s.asg.trail s.qhead) pc

/-- The slack counters are right, except perhaps that of the record `i`. -/
@[expose] def SlackOkBut (s : EState) (G : ℕ → Option PBConstr) (i : ℕ) : Prop :=
  ∀ c pc, G c = some pc → reg s.cons[c]! = true → c ≠ i →
    s.slack[c]! = VeriPB.slack (tlits s.vars s.asg.trail s.qhead) pc

/-- A record `i` that does not propagate through its slack counter needs no right counter. -/
theorem SlackOkBut.of_not_reg {s : EState} {G : ℕ → Option PBConstr} {i : ℕ}
    (hs : SlackOkBut s G i) (hi : reg s.cons[i]! = false) : SlackOk s G :=
  fun c pc hc hreg => hs c pc hc hreg (by
    rintro rfl
    rw [hi] at hreg
    cases hreg)

/-- Setting the slack counter of the record `i` to its slack makes all the counters right. -/
theorem SlackOkBut.set {s : EState} {G : ℕ → Option PBConstr} {i : ℕ} {pc : PBConstr}
    (hs : SlackOkBut s G i) (hG : G i = some pc) (hi : i < s.slack.size) :
    SlackOk { s with slack := s.slack.set! i (VeriPB.slack (tlits s.vars s.asg.trail s.qhead) pc) }
      G := by
  intro c pc' hc hreg
  by_cases hci : c = i
  · subst hci
    rw [hG] at hc
    cases hc
    exact Array.getElem!_set!_self _ _ _ hi
  · rw [Array.getElem!_set!_ne _ _ _ _ (Ne.symm hci)]
    exact hs c pc' hc hreg hci

/-- A live engine index names a record other than the dummy record `0`. -/
theorem InvCore.live_pos {s : EState} {G : ℕ → Option PBConstr} (h : InvCore s G)
    {c : ℕ} {pc : PBConstr} (hc : G c = some pc) : 1 ≤ c ∧ c < s.cons.size := by
  have hl := (h.live c).1 (by simp [hc])
  exact ⟨Nat.pos_of_ne_zero fun he => hl.2 (he ▸ h.alive0), hl.1⟩

/-- No constraint has the next engine index. -/
theorem InvCore.none_of_size {s : EState} {G : ℕ → Option PBConstr} (h : InvCore s G) :
    G s.cons.size = none := by
  cases hg : G s.cons.size with
  | none => rfl
  | some _ =>
    have := ((h.live s.cons.size).1 (by simp [hg])).1
    omega

/-- The invariant of the engine between its operations: the structural invariant, the slack
counters and, unless the root level is to be rebuilt, a root level whose entries are forced by
live reasons, marked as root reasons, and whose conflict, if any, is real. -/
structure Inv (s : EState) (G : ℕ → Option PBConstr) : Prop extends InvCore s G where
  slack : SlackOk s G
  rootLen : s.dirty = false → s.rootLen = s.asg.trail.size
  rr : s.dirty = false → ∀ k (hk : k < s.asg.trail.size),
    s.rootReason.get! s.asg.reason[s.asg.trail[k] / 2]! ≠ 0
  chain : s.dirty = false → ChainFrom s.vars G 0 s.asg
  conflict : s.dirty = false → ConflOk s.vars G s.asg.trail s.rootConflict

/-- A state to be rebuilt needs only the structural invariant and the slack counters. -/
theorem Inv.of_dirty {s : EState} {G : ℕ → Option PBConstr} (h : InvCore s G)
    (hs : SlackOk s G) (hd : s.dirty = true) : Inv s G :=
  { h with
    slack := hs
    rootLen := by simp [hd]
    rr := by simp [hd]
    chain := by simp [hd]
    conflict := by simp [hd] }

/-! ### Slack through the stored terms -/

/-- Dropping the terms with a zero coefficient changes no sum of coefficients. -/
theorem sum_posTerms (ts : List (ℕ × Literal ℕ)) (p : ℕ × Literal ℕ → Bool) :
    ((ts.filter p).map (·.1)).sum = (((ts.filter (0 < ·.1)).filter p).map (·.1)).sum := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    by_cases h0 : 0 < t.1
    · by_cases hp : p t <;> simp [h0, hp, ih]
    · have : t.1 = 0 := by omega
      by_cases hp : p t <;> simp [hp, ih, this]

theorem coeffSum_posTerms (c : PBConstr) : coeffSum (posTerms c) = coeffSum c.terms := by
  simpa [coeffSum, posTerms] using (sum_posTerms c.terms fun _ => true).symm

theorem slack_posTerms (ρ : List (Literal ℕ)) (pc : PBConstr) :
    VeriPB.slack ρ pc =
      (coeffSum ((posTerms pc).filter fun t => !falsified ρ t) : ℤ) - pc.degree := by
  unfold VeriPB.slack coeffSum posTerms
  rw [sum_posTerms]

/-- The slack of a constraint is at most the sum of its coefficients less its degree. -/
theorem slack_le_coeffSum (ρ : List (Literal ℕ)) (c : PBConstr) :
    VeriPB.slack ρ c ≤ (coeffSum c.terms : ℤ) - c.degree := by
  have := slack_anti (ρ := []) (ρ' := ρ) (by simp) c
  have h0 : VeriPB.slack [] c = (coeffSum c.terms : ℤ) - c.degree := by
    simp [VeriPB.slack, falsified]
  omega

/-- The trail falsifies the term on the code `ℓ` exactly when it holds `ℓ ^^^ 1`. -/
theorem falsified_dec {vars trail : Array ℕ} (hv : vars.toList.Nodup)
    (ht : ∀ m ∈ trail, m < 2 * vars.size) {ℓ : ℕ} (hℓ : ℓ < 2 * vars.size) (k a : ℕ) :
    falsified (tlits vars trail k) (a, dec vars ℓ) = decide (ℓ ^^^ 1 ∈ trail.toList.take k) := by
  rw [falsified, ← dec_xor]
  have := dec_mem_tlits hv ht (xor_one_lt.2 hℓ) k
  by_cases h : ℓ ^^^ 1 ∈ trail.toList.take k
  · simp [this.2 h, h]
  · simp only [h, decide_false, Bool.eq_false_iff, ne_eq, List.contains_iff_mem]
    exact fun h' => h (this.1 h')

/-! ### Assignments -/

theorem AsgExt.refl (a : Asg) : AsgExt a a := ⟨List.prefix_refl _, fun _ _ => rfl⟩

theorem AsgExt.trans {a b c : Asg} (h₁ : AsgExt a b) (h₂ : AsgExt b c) : AsgExt a c :=
  ⟨h₁.1.trans h₂.1, fun ℓ hℓ => by
    rw [h₂.2 ℓ (Array.mem_def.2 (h₁.1.subset (Array.mem_def.1 hℓ))), h₁.2 ℓ hℓ]⟩

theorem AsgExt.size_le {a b : Asg} (h : AsgExt a b) : a.trail.size ≤ b.trail.size := by
  simpa using h.1.length_le

/-- The entries of a trail prefix are those of the extended trail. -/
theorem ext_getElem {a b : Asg} (h : AsgExt a b) {k : ℕ} (hk : k < a.trail.size) :
    b.trail[k]'(Nat.lt_of_lt_of_le hk h.size_le) = a.trail[k] := by
  have := h.1.getElem (i := k) (by simpa using hk)
  simpa using this.symm

theorem AsgExt.take_eq {a b : Asg} (h : AsgExt a b) :
    b.trail.take a.trail.size = a.trail := by
  apply Array.toList_inj.1
  simpa using (List.prefix_iff_eq_take.1 h.1).symm

theorem ext_tlits {vars : Array ℕ} {a b : Asg} (h : AsgExt a b) {k : ℕ}
    (hk : k ≤ a.trail.size) : tlits vars b.trail k = tlits vars a.trail k := by
  unfold tlits
  obtain ⟨t, ht⟩ := h.1
  rw [← ht, List.take_append_of_le_length (by simpa using hk)]

/-- The trail positions of an assignment hold distinct variables. -/
theorem idx_unique {N : ℕ} {a : Asg} (h : AsgOk N a) {j k : ℕ}
    (hj : j < a.trail.size) (hk : k < a.trail.size) (he : a.trail[j] / 2 = a.trail[k] / 2) :
    j = k :=
  (List.Nodup.getElem_inj_iff h.nodup (hi := by simpa using hj) (hj := by simpa using hk)).1
    (by simpa using he)

theorem var_notin {N : ℕ} {a : Asg} (h : AsgOk N a) {i : ℕ} (hi : i < a.trail.size)
    {m : ℕ} (hm : m ∈ a.trail.toList.take i) : m / 2 ≠ a.trail[i] / 2 := by
  obtain ⟨j, hj, rfl⟩ := List.mem_take_iff_getElem.1 hm
  intro he
  have := idx_unique h (j := j) (k := i) (by
    simp only [Array.length_toList] at hj
    omega) hi (by simpa using he)
  simp at hj
  omega

/-- A code is on the first `q` entries of the trail exactly when its recorded position is
below `q`. -/
theorem mem_take_iff {N : ℕ} {a : Asg} (h : AsgOk N a) {m : ℕ} (hm : m ∈ a.trail)
    (q : ℕ) : m ∈ a.trail.toList.take q ↔ a.tpos[m / 2]! < q := by
  obtain ⟨k, hk, rfl⟩ := Array.mem_iff_getElem.1 hm
  rw [h.tpos_eq k hk, List.mem_take_iff_getElem]
  constructor
  · rintro ⟨j, hj, he⟩
    have hj' : j < a.trail.size := by
      simp at hj
      omega
    have := idx_unique h hj' hk (by
      simp only [Array.getElem_toList] at he
      rw [he])
    simp at hj
    omega
  · intro hq
    exact ⟨k, by
      simp only [Array.length_toList]
      omega, by simp⟩

/-- A code is falsified by the processed part of the trail exactly when its value is false and
its variable was assigned before `q`. -/
theorem falseProc {N : ℕ} {a : Asg} (h : AsgOk N a) {ℓ : ℕ} (hℓ : ℓ < 2 * N) (q : ℕ) :
    (litVal a.value ℓ == 2 && decide (a.tpos[ℓ / 2]! < q)) =
      decide (ℓ ^^^ 1 ∈ a.trail.toList.take q) := by
  unfold litVal
  rw [h.value_eq ℓ hℓ]
  by_cases hx : ℓ ^^^ 1 ∈ a.trail
  · have hn : ℓ ∉ a.trail := fun hl => not_both h hl hx
    have := mem_take_iff h hx q
    rw [xor_one_div_two] at this
    simp [hn, hx, this]
  · have : ℓ ^^^ 1 ∉ a.trail.toList.take q := fun h' =>
      hx (by simpa using List.mem_of_mem_take h')
    by_cases hl : ℓ ∈ a.trail <;> simp [hl, hx, this]

/-- Extending a chain by an assignment whose new entries are forced. -/
theorem ChainFrom.ext {vars : Array ℕ} {G : ℕ → Option PBConstr} {m : ℕ} {a a' : Asg}
    (h : ChainFrom vars G m a) (he : AsgExt a a') (hn : ChainFrom vars G a.trail.size a') :
    ChainFrom vars G m a' := by
  intro k hk hm
  by_cases hka : k < a.trail.size
  · obtain ⟨pc, hG, hF⟩ := h k hka hm
    have hmem : a.trail[k] ∈ a.trail := Array.getElem_mem hka
    refine ⟨pc, ?_, ?_⟩
    · rw [ext_getElem he hka, he.2 _ hmem]
      exact hG
    · rw [ext_getElem he hka, ext_tlits he (Nat.le_of_lt hka)]
      exact hF
  · exact hn k hk (by omega)

theorem ChainFrom.of_size (vars : Array ℕ) (G : ℕ → Option PBConstr) (a : Asg) :
    ChainFrom vars G a.trail.size a := fun _ hk hm => absurd hk (by omega)

theorem ChainFrom.vars_ext {vars vars' : Array ℕ} {G : ℕ → Option PBConstr} {m : ℕ}
    {a : Asg} (hc : ChainFrom vars G m a) (h : vars.toList <+: vars'.toList)
    (ht : ∀ ℓ ∈ a.trail, ℓ < 2 * vars.size) : ChainFrom vars' G m a := fun k hk hm => by
  obtain ⟨pc, hpc, hF⟩ := hc k hk hm
  exact ⟨pc, hpc, by
    rw [tlits_ext h ht, dec_ext h (ht _ (by simp))]
    exact hF⟩

theorem ChainFrom.mono {vars : Array ℕ} {G G' : ℕ → Option PBConstr} {m : ℕ} {a : Asg}
    (hc : ChainFrom vars G m a) (hG : ∀ c pc, G c = some pc → G' c = some pc) :
    ChainFrom vars G' m a := fun k hk hm => by
  obtain ⟨pc, hpc, hF⟩ := hc k hk hm
  exact ⟨pc, hG _ _ hpc, hF⟩

/-- The constraints of a new engine index extend those before. -/
theorem update_some_of {G : ℕ → Option PBConstr} {i : ℕ} (hi : G i = none)
    {pc : PBConstr} {c : ℕ} {pc' : PBConstr} (hc : G c = some pc') :
    Function.update G i (some pc) c = some pc' := by
  have : c ≠ i := fun he => by
    rw [he, hi] at hc
    cases hc
  simpa [Function.update, this] using hc

/-- Lifting a root chain across new variables, a pushed constraint, and new forced propagations. -/
theorem ChainFrom.extend_added {s s' : EState} {G : ℕ → Option PBConstr} {pc : PBConstr}
    (h : Inv s G) (hd : s.dirty = false) (hGi : G s.cons.size = none)
    (hv : s.vars.toList <+: s'.vars.toList) (he : AsgExt s.asg s'.asg)
    (hn : ChainFrom s'.vars (Function.update G s.cons.size (some pc)) s.asg.trail.size s'.asg) :
    ChainFrom s'.vars (Function.update G s.cons.size (some pc)) 0 s'.asg :=
  (((h.chain hd).vars_ext hv h.asg.trail_lt).mono fun _ _ => update_some_of hGi).ext he hn

/-- A chain carries over to an assignment with the same trail and the same reasons on it. -/
theorem ChainFrom.congr {vars : Array ℕ} {G : ℕ → Option PBConstr} {m : ℕ} {a a' : Asg}
    (hc : ChainFrom vars G m a) (ht : a'.trail = a.trail)
    (hr : ∀ ℓ ∈ a.trail, a'.reason[ℓ / 2]! = a.reason[ℓ / 2]!) : ChainFrom vars G m a' := by
  intro k hk hm
  have hk' : k < a.trail.size := ht ▸ hk
  obtain ⟨pc, hpc, hF⟩ := hc k hk' hm
  have htk : a'.trail[k] = a.trail[k] := by simp [ht]
  exact ⟨pc, by
      rw [htk, hr _ (by simp)]
      exact hpc,
    by
      rw [htk, ht]
      exact hF⟩

/-- A state with the root trail, the reasons and the root marks of an invariant state, and more
variables, has its root level. -/
theorem Inv.of_root {s₁ X : EState} {G : ℕ → Option PBConstr} (h₁ : Inv s₁ G)
    (hd₁ : s₁.dirty = false) (hX : InvCore X G) (hXS : SlackOk X G)
    (e2 : X.rootLen = s₁.rootLen) (e3 : X.rootConflict = s₁.rootConflict)
    (htr : X.asg.trail = s₁.asg.trail)
    (hre : ∀ ℓ ∈ s₁.asg.trail, X.asg.reason[ℓ / 2]! = s₁.asg.reason[ℓ / 2]!)
    (hv : s₁.vars.toList <+: X.vars.toList)
    (hrr : ∀ j, (G j).isSome → X.rootReason.get! j = s₁.rootReason.get! j) : Inv X G := by
  have hch := ((h₁.chain hd₁).vars_ext hv h₁.asg.trail_lt).congr htr hre
  exact { hX with
    slack := hXS
    rootLen := fun _ => by
      rw [e2, htr]
      exact h₁.rootLen hd₁
    rr := fun _ k hk => by
      obtain ⟨pc, hpc, -⟩ := hch k hk (Nat.zero_le _)
      have hk' : k < s₁.asg.trail.size := htr ▸ hk
      have htk : X.asg.trail[k] = s₁.asg.trail[k] := by simp [htr]
      rw [hrr _ (hpc ▸ rfl), htk, hre _ (by simp)]
      exact h₁.rr hd₁ k hk'
    chain := fun _ => hch
    conflict := fun _ k hk => by
      obtain ⟨pc, hpc, hsl⟩ := h₁.conflict hd₁ k (e3 ▸ hk)
      exact ⟨pc, hpc, by
        rw [htr, tlits_ext hv h₁.asg.trail_lt]
        exact hsl⟩ }

/-- An unassigned code is not on the trail, nor is its negation. -/
theorem zero {n : ℕ} {a : Asg} (h : AsgOk n a) {ℓ : ℕ} (hℓ : ℓ < 2 * n)
    (h0 : a.value.get! ℓ = 0) : ℓ ∉ a.trail ∧ ℓ ^^^ 1 ∉ a.trail := by
  have hv0 := h.value_eq ℓ hℓ
  rw [h0] at hv0
  by_cases h1 : ℓ ∈ a.trail
  · simp [h1] at hv0
  · by_cases h2 : ℓ ^^^ 1 ∈ a.trail
    · simp [h1, h2] at hv0
    · exact ⟨h1, h2⟩

/-- An unassigned code is neither true nor false on the trail. -/
theorem AsgOk.not_mem_of_zero {vars : Array ℕ} {a : Asg} (h : AsgOk vars.size a)
    (hv : vars.toList.Nodup) {ℓ : ℕ} (hℓ : ℓ < 2 * vars.size) (h0 : a.value.get! ℓ = 0) :
    Std.Sat.Literal.negate (dec vars ℓ) ∉ tlits vars a.trail a.trail.size := by
  rw [← dec_xor, dec_mem_tlits hv h.trail_lt (xor_one_lt.2 hℓ)]
  exact fun hm => (zero h hℓ h0).2 (Array.mem_def.2 (List.mem_of_mem_take hm))

/-- The variable of an unassigned code is not on the trail. -/
theorem var_ne {n : ℕ} {a : Asg} (h : AsgOk n a) {ℓ : ℕ} (hℓ : ℓ < 2 * n)
    (h0 : a.value.get! ℓ = 0) {m : ℕ} (hm : m ∈ a.trail) : m / 2 ≠ ℓ / 2 := fun he => by
  obtain ⟨h1, h2⟩ := zero h hℓ h0
  rcases code_eq_or_xor he.symm with rfl | rfl
  · exact h1 hm
  · exact h2 hm

theorem AsgOk.assign {n : ℕ} {a : Asg} (h : AsgOk n a) {ℓ r : ℕ} (hℓ : ℓ < 2 * n)
    (h0 : a.value.get! ℓ = 0) :
    AsgOk n (a.assign ℓ r) ∧ AsgExt a (a.assign ℓ r) ∧ (a.assign ℓ r).trail = a.trail.push ℓ ∧
      (a.assign ℓ r).reason[ℓ / 2]! = r := by
  obtain ⟨hz1, hz2⟩ := zero h hℓ h0
  have hne : ∀ m ∈ a.trail, m / 2 ≠ ℓ / 2 := fun m hm => var_ne h hℓ h0 hm
  have hx : ℓ ^^^ 1 < 2 * n := xor_one_lt.2 hℓ
  have hv2 : ℓ / 2 < n := by omega
  obtain ⟨value, reason, tpos, trail⟩ := a
  obtain ⟨hvs, hrs, hts, htl, hnd, hve, htp⟩ := h
  simp only [Asg.assign]
  refine ⟨⟨by simp [hvs], by simp [hrs], by simp [hts], ?_, ?_, ?_, ?_⟩,
    ⟨by simp [List.prefix_append], ?_⟩, trivial, by
      rw [getElem!_set!]
      simp [hrs, hv2]⟩
  · intro m hm
    rcases Array.mem_push.1 hm with hm | rfl
    · exact htl m hm
    · exact hℓ
  · simp only [Array.toList_push, List.map_append, List.map_cons, List.map_nil]
    refine List.nodup_append.2 ⟨hnd, List.nodup_singleton _, fun x hx' y hy => ?_⟩
    obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hx'
    rw [List.mem_singleton.1 hy]
    exact hne _ (Array.mem_def.2 hm)
  · intro m hm
    rw [ByteArray.get!_setPair value (hvs ▸ hℓ) (hvs ▸ hx)]
    by_cases h1 : m = ℓ ^^^ 1
    · subst h1
      have hnt : ℓ ^^^ 1 ∉ trail.push ℓ := by
        rw [Array.mem_push]
        rintro (h' | h')
        · exact hz2 h'
        · exact xor_one_ne ℓ h'
      have h3 : ℓ ^^^ 1 ^^^ 1 ∈ trail.push ℓ := by
        rw [xor_one_xor_one]
        exact Array.mem_push_self
      simp [hnt, h3]
    · by_cases h2 : m = ℓ
      · subst h2
        simp [h1]
      · have h3 : m ^^^ 1 ≠ ℓ := fun e => h1 (by rw [← e, xor_one_xor_one])
        simp only [h1, h2, ↓reduceIte, Array.mem_push, h3, or_false]
        exact hve m hm
  · intro k hk
    simp only [Array.size_push] at hk
    by_cases hk' : k < trail.size
    · rw [Array.getElem_push_lt hk', getElem!_set!]
      have : ℓ / 2 ≠ trail[k] / 2 := fun e => hne _ (Array.getElem_mem hk') e.symm
      simp [this, htp k hk']
    · have hk2 : k = trail.size := by omega
      subst hk2
      rw [Array.getElem_push_eq, getElem!_set!]
      simp [hts, hv2]
  · intro m hm
    rw [getElem!_set!]
    simp [show ℓ / 2 ≠ m / 2 from fun e => hne _ hm e.symm]

theorem AsgOk.assign_chain {vars : Array ℕ} {G : ℕ → Option PBConstr} {a : Asg}
    (h : AsgOk vars.size a) {ℓ r : ℕ} (hℓ : ℓ < 2 * vars.size) (h0 : a.value.get! ℓ = 0)
    {pc : PBConstr} (hG : G r = some pc)
    (hF : Forces (tlits vars a.trail a.trail.size) pc (dec vars ℓ)) :
    ChainFrom vars G a.trail.size (a.assign ℓ r) := by
  obtain ⟨-, -, ht, hr⟩ := h.assign (r := r) hℓ h0
  intro k hk hm
  have hk2 : k = a.trail.size := by
    simp only [ht, Array.size_push] at hk
    omega
  subst hk2
  refine ⟨pc, by simp [ht, hr, hG], ?_⟩
  have htl : tlits vars (a.assign ℓ r).trail a.trail.size = tlits vars a.trail a.trail.size := by
    simp [tlits, ht, List.take_of_length_le]
  rw [htl]
  simpa [ht] using hF

/-- A valid assignment extension whose new trail entries are all forced. -/
structure AsgProgress (vars : Array ℕ) (G : ℕ → Option PBConstr) (a a' : Asg) :
    Prop where
  ok : AsgOk vars.size a'
  ext : AsgExt a a'
  chain : ChainFrom vars G a.trail.size a'

theorem AsgProgress.refl {vars : Array ℕ} {G : ℕ → Option PBConstr} {a : Asg}
    (ha : AsgOk vars.size a) : AsgProgress vars G a a :=
  ⟨ha, AsgExt.refl a, ChainFrom.of_size vars G a⟩

theorem AsgProgress.trans {vars : Array ℕ} {G : ℕ → Option PBConstr} {a b c : Asg}
    (h1 : AsgProgress vars G a b) (h2 : AsgProgress vars G b c) : AsgProgress vars G a c :=
  ⟨h2.ok, h1.ext.trans h2.ext, h1.chain.ext h2.ext h2.chain⟩

theorem AsgProgress.assign {vars : Array ℕ} {G : ℕ → Option PBConstr} {a : Asg}
    (ha : AsgOk vars.size a) {ℓ r : ℕ} (hℓ : ℓ < 2 * vars.size) (h0 : a.value.get! ℓ = 0)
    {pc : PBConstr} (hG : G r = some pc)
    (hF : Forces (tlits vars a.trail a.trail.size) pc (dec vars ℓ)) :
    AsgProgress vars G a (a.assign ℓ r) := by
  obtain ⟨h1, h2, -, -⟩ := ha.assign (r := r) hℓ h0
  exact ⟨h1, h2, ha.assign_chain hℓ h0 hG hF⟩

/-! ### Propagation primitives and term-slice lemmas -/

theorem mem_stored_of_range {lits coeffs : Array ℕ} {r : CRec} {k : ℕ} (h1 : r.start ≤ k)
    (h2 : k < r.start + r.size) :
    (coeffs[k]!, lits[k]!) ∈ stored lits coeffs r ∧ lits[k]! ∈ scodes lits r := by
  have e : r.start + (k - r.start) = k := by omega
  have hmem : (coeffs[k]!, lits[k]!) ∈ stored lits coeffs r := by
    simp only [stored, List.mem_map, List.mem_range]
    exact ⟨k - r.start, by omega, by rw [e]⟩
  exact ⟨hmem, mem_scodes hmem⟩

/-- A stored term of a constraint propagating through its slack is a term of the constraint. -/
theorem term_mem {vars lits coeffs : Array ℕ} {r : CRec} {pc : PBConstr}
    (hrep : Rep vars lits coeffs r pc) (hcl : r.clause = false) {k : ℕ} (h1 : r.start ≤ k)
    (h2 : k < r.start + r.size) :
    (coeffs[k]!, dec vars lits[k]!) ∈ pc.terms ∧ lits[k]! < 2 * vars.size := by
  obtain ⟨hm, hs⟩ := mem_stored_of_range (lits := lits) (coeffs := coeffs) h1 h2
  refine ⟨?_, hrep.lt _ hs⟩
  have : (coeffs[k]!, dec vars lits[k]!) ∈ posTerms pc :=
    (hrep.terms hcl).mem_iff.1 (List.mem_map.2 ⟨_, hm, rfl⟩)
  exact List.mem_of_mem_filter this

theorem tlits_sub {vars t : Array ℕ} {k k' : ℕ} (h : k ≤ k') {l : Literal ℕ}
    (hl : l ∈ tlits vars t k) : l ∈ tlits vars t k' := by
  unfold tlits at *
  obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hl
  refine List.mem_map.2 ⟨m, ?_, rfl⟩
  have : List.take k t.toList = List.take k (List.take k' t.toList) := by
    rw [List.take_take, Nat.min_eq_left h]
  rw [this] at hm
  exact List.mem_of_mem_take hm

/-- The literals of a trail are among those of an extension. -/
theorem tlits_ext_sub {vars : Array ℕ} {a b : Asg} (h : AsgExt a b) {l : Literal ℕ}
    (hl : l ∈ tlits vars a.trail a.trail.size) : l ∈ tlits vars b.trail b.trail.size := by
  rw [← ext_tlits h (le_refl _)] at hl
  exact tlits_sub h.size_le hl

/-- The slack falls along an extension. -/
theorem slack_ext {vars : Array ℕ} {a b : Asg} (h : AsgExt a b) (pc : PBConstr) :
    VeriPB.slack (tlits vars b.trail b.trail.size) pc ≤
      VeriPB.slack (tlits vars a.trail a.trail.size) pc :=
  slack_anti (fun _ hl => tlits_ext_sub h hl) pc

private theorem propagatePB_go {vars : Array ℕ} {G : ℕ → Option PBConstr} {cons : Array CRec}
    {lits coeffs : Array ℕ} {c : ℕ} {sl : ℤ} {pc : PBConstr}
    (hv : vars.toList.Nodup) (hrep : Rep vars lits coeffs cons[c]! pc)
    (hcl : cons[c]!.clause = false) (hG : G c = some pc) :
    ∀ n k (a : Asg), cons[c]!.start + cons[c]!.size - k = n → cons[c]!.start ≤ k →
      AsgOk vars.size a → VeriPB.slack (tlits vars a.trail a.trail.size) pc ≤ sl →
      AsgProgress vars G a
        (propagatePB.go lits coeffs c sl (cons[c]!.start + cons[c]!.size) k a)
  | 0, k, a, hn, _, ha, _ => by
    rw [propagatePB.go]
    split
    · rename_i h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      omega
    · exact AsgProgress.refl ha
  | n + 1, k, a, hn, hk, ha, hsl => by
    rw [propagatePB.go]
    split
    · rename_i h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨hmem, hlt⟩ := term_mem hrep hcl hk h.1
      have h1 : AsgProgress vars G a (if (litVal a.value lits[k]! == 0) = true then
          a.assign lits[k]! c else a) := by
        by_cases hz : a.value.get! lits[k]! = 0
        · simp only [litVal, hz, beq_self_eq_true, ↓reduceIte]
          exact AsgProgress.assign ha hlt hz hG ⟨ha.not_mem_of_zero hv hlt hz, _, hmem, by omega⟩
        · simp only [litVal, beq_iff_eq, hz, ↓reduceIte]
          exact AsgProgress.refl ha
      exact h1.trans (propagatePB_go hv hrep hcl hG n (k + 1) _ (by omega) (by omega) h1.ok
        (le_trans (slack_ext h1.ext pc) hsl))
    · exact AsgProgress.refl ha

theorem propagatePB_spec {vars : Array ℕ} {G : ℕ → Option PBConstr} {cons : Array CRec}
    {lits coeffs : Array ℕ} {c : ℕ} {sl : ℤ} {a : Asg} {pc : PBConstr}
    (hv : vars.toList.Nodup) (ha : AsgOk vars.size a)
    (hrep : Rep vars lits coeffs cons[c]! pc) (hcl : cons[c]!.clause = false)
    (hG : G c = some pc) (hsl : VeriPB.slack (tlits vars a.trail a.trail.size) pc ≤ sl) :
    AsgProgress vars G a (Elab.propagatePB cons lits coeffs c sl a) :=
  propagatePB_go hv hrep hcl hG _ _ a rfl le_rfl ha hsl

/-- The coefficients of a constraint on a literal are those its stored terms put on the code. -/
theorem sum_lit {vars lits coeffs : Array ℕ} {r : CRec} {pc : PBConstr}
    (hrep : Rep vars lits coeffs r pc) (hcl : r.clause = false) (hv : vars.toList.Nodup)
    {ℓ : ℕ} (hℓ : ℓ < 2 * vars.size) :
    ((pc.terms.filter (·.2 == dec vars ℓ)).map (·.1)).sum =
      (((stored lits coeffs r).filter (·.2 == ℓ)).map (·.1)).sum := by
  rw [sum_posTerms, ← posTerms,
    ← (((hrep.terms hcl).filter (·.2 == dec vars ℓ)).map (·.1)).sum_nat, List.filter_map,
    List.map_map]
  have hf : (stored lits coeffs r).filter
      ((fun t => t.2 == dec vars ℓ) ∘ fun p => (p.1, dec vars p.2)) =
      (stored lits coeffs r).filter (·.2 == ℓ) := List.filter_congr fun p hp => by
    have hp2 : p.2 < 2 * vars.size := hrep.lt _ (mem_scodes hp)
    simp only [Function.comp_apply]
    by_cases he : p.2 = ℓ
    · simp [he]
    · have : dec vars p.2 ≠ dec vars ℓ := fun h => he (dec_inj hv hp2 hℓ h)
      simp [he, this]
  rw [hf]
  simp [Function.comp_def]

/-- Processing the trail entry at `q` lowers the slack by the coefficients of the terms on the
negation of its literal. -/
theorem slack_succ {vars lits coeffs : Array ℕ} {r : CRec} {pc : PBConstr} {a : Asg}
    {q : ℕ} (hv : vars.toList.Nodup) (ha : AsgOk vars.size a) (hq : q < a.trail.size)
    (hrep : Rep vars lits coeffs r pc) (hcl : r.clause = false) :
    VeriPB.slack (tlits vars a.trail (q + 1)) pc = VeriPB.slack (tlits vars a.trail q) pc -
      (((stored lits coeffs r).filter (·.2 == a.trail[q]! ^^^ 1)).map (·.1)).sum := by
  have htq : a.trail[q] < 2 * vars.size := ha.trail_lt _ (Array.getElem_mem hq)
  have hm : dec vars a.trail[q] ∉ tlits vars a.trail q := by
    rw [dec_mem_tlits hv ha.trail_lt htq]
    exact fun hm => var_notin ha hq hm rfl
  rw [tlits_succ hq, slack_append_singleton hm]
  congr 2
  rw [getElem!_pos a.trail q hq, ← dec_xor]
  exact sum_lit hrep hcl hv (xor_one_lt.2 htq)

theorem perm_swap_map (g : ℕ → ℕ) {n x y : ℕ} (hx : x < n) (hy : y < n) :
    ((List.range n).map fun k => g (if k = x then y else if k = y then x else k)).Perm
      ((List.range n).map g) := by
  have hτ : ((List.range n).map fun k => if k = x then y else if k = y then x else k).Perm
      (List.range n) := by
    rw [List.perm_ext_iff_of_nodup ?_ List.nodup_range]
    · intro a
      simp only [List.mem_map, List.mem_range]
      constructor
      · rintro ⟨k, hk, rfl⟩
        grind
      · intro ha
        exact ⟨if a = x then y else if a = y then x else a, by grind, by grind⟩
    · exact List.pairwise_map.2 (List.Pairwise.imp (fun {a b} h => by grind) List.nodup_range)
  have := hτ.map g
  simpa [List.map_map, Function.comp_def] using this

theorem get_swap (lits : Array ℕ) {x y : ℕ} (hx : x < lits.size) (hy : y < lits.size)
    (q : ℕ) : (lits.swapIfInBounds x y)[q]! =
      if q = x then lits[y]! else if q = y then lits[x]! else lits[q]! := by
  simp only [getElem!_eq, getElem?_swapIfInBounds, hx, hy, and_self, ↓reduceIte]
  split_ifs <;> rfl

/-- A swap inside `[p, p + n)` permutes the slice `seg lits p n`. -/
theorem seg_swap {lits : Array ℕ} {p n x y : ℕ} (hx : x < n) (hy : y < n)
    (hr : p + n ≤ lits.size) :
    (seg (lits.swapIfInBounds (p + x) (p + y)) p n).Perm (seg lits p n) := by
  have : seg (lits.swapIfInBounds (p + x) (p + y)) p n =
      (List.range n).map fun k =>
        (fun k => lits[p + k]!) (if k = x then y else if k = y then x else k) := by
    unfold seg
    refine List.map_congr_left fun k hk => ?_
    simp only [List.mem_range] at hk
    rw [get_swap lits (by omega) (by omega)]
    by_cases h1 : k = x
    · subst h1
      simp
    · by_cases h2 : k = y
      · subst h2
        simp [h1]
      · simp [h1, h2]
  rw [this]
  exact perm_swap_map (fun k => lits[p + k]!) hx hy

/-- A swap inside the range of a record permutes its codes. -/
theorem scodes_swap {lits : Array ℕ} {r : CRec} {x y : ℕ} (hx : x < r.size)
    (hy : y < r.size) (hr : r.start + r.size ≤ lits.size) :
    (scodes (lits.swapIfInBounds (r.start + x) (r.start + y)) r).Perm (scodes lits r) :=
  seg_swap hx hy hr

theorem stored_congr {lits lits' coeffs coeffs' : Array ℕ} {r : CRec}
    (hk : ∀ k, r.start ≤ k → k < r.start + r.size →
      lits'[k]! = lits[k]! ∧ coeffs'[k]! = coeffs[k]!) :
    stored lits' coeffs' r = stored lits coeffs r ∧ scodes lits' r = scodes lits r := by
  have hst : stored lits' coeffs' r = stored lits coeffs r := by
    unfold stored
    refine List.map_congr_left fun k hk' => ?_
    have := hk (r.start + k) (by omega) (by
      simp only [List.mem_range] at hk'
      omega)
    rw [this.1, this.2]
  refine ⟨hst, ?_⟩
  rw [scodes_eq_map_stored lits' coeffs' r, scodes_eq_map_stored lits coeffs r, hst]

theorem rep_congr {vars lits lits' coeffs coeffs' : Array ℕ} {r : CRec} {pc : PBConstr}
    (hr : Rep vars lits coeffs r pc) (h1 : stored lits' coeffs' r = stored lits coeffs r)
    (h2 : scodes lits' r = scodes lits r) : Rep vars lits' coeffs' r pc where
  degree := hr.degree
  lt := h2 ▸ hr.lt
  codes := h2 ▸ hr.codes
  terms := h1 ▸ hr.terms
  clause := hr.clause

/-- Ranges of later records start after the end of earlier ones. -/
theorem range_le {cons : Array CRec} {cpos : Array ℕ} {n : ℕ}
    (hlay : ∀ c, 1 ≤ c → c < cons.size → cons[c]!.start = cpos[c]! ∧
      cons[c]!.start + cons[c]!.size = if c + 1 < cons.size then cpos[c + 1]! else n)
    {c : ℕ} (h1 : 1 ≤ c) : ∀ c', c < c' → c' < cons.size →
      cons[c]!.start + cons[c]!.size ≤ cons[c']!.start := by
  intro c' hlt hc'
  induction c' with
  | zero => omega
  | succ m ih =>
    have hm := (hlay m (by omega) (by omega)).2
    have hm1 := (hlay (m + 1) (by omega) hc').1
    simp only [show m + 1 < cons.size from hc', ↓reduceIte] at hm
    rcases Nat.lt_or_ge c m with h | h
    · have := ih h (by omega)
      omega
    · have : c = m := by omega
      subst this
      omega

/-- Every record ends within the term arrays. -/
theorem range_end {cons : Array CRec} {cpos : Array ℕ} {n : ℕ}
    (hlay : ∀ c, 1 ≤ c → c < cons.size → cons[c]!.start = cpos[c]! ∧
      cons[c]!.start + cons[c]!.size = if c + 1 < cons.size then cpos[c + 1]! else n) :
    ∀ (d c : ℕ), cons.size - c = d → 1 ≤ c → c < cons.size →
      cons[c]!.start + cons[c]!.size ≤ n
  | 0, c, hd, _, hc => by omega
  | d + 1, c, hd, h1, hc => by
    have := (hlay c h1 hc).2
    by_cases h : c + 1 < cons.size
    · simp only [h, ↓reduceIte] at this
      have h2 := (hlay (c + 1) (by omega) h).1
      have := range_end hlay d (c + 1) (by omega) (by omega) h
      omega
    · simp only [h, ↓reduceIte] at this
      omega

/-- On a well-formed assignment, the full trail falsifies a code's term exactly when the code is
false. -/
theorem falsified_iff {vars : Array ℕ} {a : Asg} (hv : vars.toList.Nodup)
    (ha : AsgOk vars.size a) {ℓ : ℕ} (hℓ : ℓ < 2 * vars.size) (x : ℕ) :
    falsified (tlits vars a.trail a.trail.size) (x, dec vars ℓ) = decide (a.value.get! ℓ = 2) := by
  rw [falsified_dec hv ha.trail_lt hℓ, ha.value_eq ℓ hℓ]
  have htake : a.trail.toList.take a.trail.size = a.trail.toList :=
    List.take_of_length_le (by simp)
  rw [htake]
  by_cases h1 : ℓ ∈ a.trail
  · have h2 : ℓ ^^^ 1 ∉ a.trail.toList := fun h2 => not_both ha h1 (Array.mem_def.2 h2)
    simp [h1, h2]
  · by_cases h2 : ℓ ^^^ 1 ∈ a.trail <;> simp [h1, h2]

/-- The unfalsified terms of a represented constraint are those of its non-false codes. -/
theorem filter_perm_value {vars lits coeffs : Array ℕ} {r : CRec} {pc : PBConstr} {a : Asg}
    (hv : vars.toList.Nodup) (ha : AsgOk vars.size a) (hrep : Rep vars lits coeffs r pc) :
    (((posTerms pc).filter fun t => !falsified (tlits vars a.trail a.trail.size) t).map (·.2)).Perm
      (((scodes lits r).filter fun ℓ => a.value.get! ℓ != 2).map (dec vars)) := by
  have h1 : ((posTerms pc).filter fun t =>
      !falsified (tlits vars a.trail a.trail.size) t).map (·.2) =
      ((posTerms pc).map (·.2)).filter fun L =>
        !(tlits vars a.trail a.trail.size).contains (Std.Sat.Literal.negate L) := by
    rw [List.filter_map]
    rfl
  have h2 : ((scodes lits r).filter fun ℓ => a.value.get! ℓ != 2).map (dec vars) =
      ((scodes lits r).map (dec vars)).filter fun L =>
        !(tlits vars a.trail a.trail.size).contains (Std.Sat.Literal.negate L) := by
    rw [List.filter_map]
    congr 1
    refine List.filter_congr fun ℓ hℓ => ?_
    have := falsified_iff hv ha (hrep.lt ℓ hℓ) 0
    simp only [falsified] at this
    have this' : Std.Sat.Literal.negate (dec vars ℓ) ∈ tlits vars a.trail a.trail.size ↔
        a.value.get! ℓ = 2 := by simpa using this
    by_cases hx : a.value.get! ℓ = 2 <;> simp [hx, this']
  rw [h1, h2]
  exact (hrep.codes.symm).filter _

/-- A constraint with one non-false code, unassigned, forces it. -/
theorem slack_one {vars lits coeffs : Array ℕ} {r : CRec} {pc : PBConstr} {a : Asg}
    (hv : vars.toList.Nodup) (ha : AsgOk vars.size a) (hrep : Rep vars lits coeffs r pc)
    {o : ℕ} (hf : (scodes lits r).filter (fun ℓ => a.value.get! ℓ != 2) = [o])
    (hd : 0 < pc.degree) :
    ∃ x, (x, dec vars o) ∈ pc.terms ∧ VeriPB.slack (tlits vars a.trail a.trail.size) pc < x := by
  have hp := filter_perm_value hv ha hrep
  rw [hf, List.map_singleton, List.perm_singleton, List.map_eq_singleton_iff] at hp
  obtain ⟨t, ht, hto⟩ := hp
  have hmem : t ∈ posTerms pc := List.mem_of_mem_filter (ht ▸ List.mem_singleton_self t)
  refine ⟨t.1, ?_, ?_⟩
  · have := List.mem_of_mem_filter hmem
    rw [← hto]
    exact this
  · rw [slack_posTerms, ht]
    simp [coeffSum]
    omega

/-- A constraint with no non-false code has a negative slack. -/
theorem slack_none {vars lits coeffs : Array ℕ} {r : CRec} {pc : PBConstr} {a : Asg}
    (hv : vars.toList.Nodup) (ha : AsgOk vars.size a) (hrep : Rep vars lits coeffs r pc)
    (hf : (scodes lits r).filter (fun ℓ => a.value.get! ℓ != 2) = [])
    (hd : 0 < pc.degree) : VeriPB.slack (tlits vars a.trail a.trail.size) pc < 0 := by
  have hp := filter_perm_value hv ha hrep
  rw [hf, List.map_nil, List.perm_nil, List.map_eq_nil_iff] at hp
  rw [slack_posTerms, hp]
  simp [coeffSum]
  omega

/-- The codes of a record that are true for `P`, when only its first one can be. -/
theorem scodes_filter {lits : Array ℕ} {r : CRec} {P : ℕ → Bool} (h1 : 1 ≤ r.size)
    (hrest : ∀ k, 1 ≤ k → k < r.size → P lits[r.start + k]! = false) :
    (scodes lits r).filter P = if P lits[r.start]! then [lits[r.start]!] else [] := by
  obtain ⟨m, hm⟩ : ∃ m, r.size = m + 1 := ⟨r.size - 1, by omega⟩
  unfold scodes seg
  rw [hm, List.range_succ_eq_map]
  have hnil : ((List.range m).map fun k => lits[r.start + (k + 1)]!).filter P = [] :=
    List.filter_eq_nil_iff.2 fun ℓ hℓ => by
      obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hℓ
      simp only [List.mem_range] at hk
      simpa using hrest (k + 1) (by omega) (by omega)
  simp only [List.map_cons, List.map_map, Function.comp_def, Nat.add_zero, List.filter_cons, hnil]

/-- Effect of permuting the literal slice of a live clause `c0` from `lits` to `L`: every live
representation holds, non-clause stored terms are unchanged, and every other live clause keeps its
watched literals. -/
structure LitsPerm (s : EState) (G : ℕ → Option PBConstr) (c0 : ℕ)
    (lits L : Array ℕ) : Prop where
  rep : ∀ c pc, G c = some pc → Rep s.vars L s.coeffs s.cons[c]! pc
  stored_nonclause : ∀ c pc, G c = some pc → s.cons[c]!.clause = false →
    stored L s.coeffs s.cons[c]! = stored lits s.coeffs s.cons[c]!
  watches_other : ∀ c pc, G c = some pc → s.cons[c]!.clause = true → c ≠ c0 →
    L[s.cons[c]!.start]! = lits[s.cons[c]!.start]! ∧
      L[s.cons[c]!.start + 1]! = lits[s.cons[c]!.start + 1]!

theorem LitsPerm.refl {s : EState} {G : ℕ → Option PBConstr} {c0 : ℕ} {lits : Array ℕ}
    (hrep : ∀ c pc, G c = some pc → Rep s.vars lits s.coeffs s.cons[c]! pc) :
    LitsPerm s G c0 lits lits :=
  ⟨hrep, fun _ _ _ _ => rfl, fun _ _ _ _ _ => ⟨rfl, rfl⟩⟩

/-- Permuting the literal slice of a live clause `c0` keeps every live representation and leaves
every other live record untouched. -/
theorem lits_perm_live {s : EState} {G : ℕ → Option PBConstr} (h : InvCore s G)
    {lits L : Array ℕ} (hrep : ∀ c pc, G c = some pc → Rep s.vars lits s.coeffs s.cons[c]! pc)
    {c0 : ℕ} {pc0 : PBConstr} (hG0 : G c0 = some pc0) (hcl0 : s.cons[c0]!.clause = true)
    (hperm : (scodes L s.cons[c0]!).Perm (scodes lits s.cons[c0]!))
    (hout : ∀ q, q < s.cons[c0]!.start ∨ s.cons[c0]!.start + s.cons[c0]!.size ≤ q →
      L[q]! = lits[q]!) : LitsPerm s G c0 lits L := by
  obtain ⟨h01, h0lt⟩ := h.live_pos hG0
  have hpos : ∀ c pc, G c = some pc → c ≠ c0 → ∀ q, s.cons[c]!.start ≤ q →
      q < s.cons[c]!.start + s.cons[c]!.size → L[q]! = lits[q]! := fun c pc hc hne q hq1 hq2 => by
    obtain ⟨h1, hlt⟩ := h.live_pos hc
    apply hout
    rcases Nat.lt_or_gt_of_ne hne with h' | h'
    · have := range_le h.layout h1 c0 h' h0lt
      omega
    · have := range_le h.layout h01 c h' hlt
      omega
  have hsto : ∀ c pc, G c = some pc → c ≠ c0 →
      stored L s.coeffs s.cons[c]! = stored lits s.coeffs s.cons[c]! ∧
      scodes L s.cons[c]! = scodes lits s.cons[c]! :=
    fun c pc hc hne => stored_congr fun k h1 h2 => ⟨hpos c pc hc hne k h1 h2, rfl⟩
  refine ⟨fun c pc hc => ?_, fun c pc hc hcl => (hsto c pc hc fun h' => by
      subst h'
      simp [hcl0] at hcl).1, fun c pc hc hcl hne => ?_⟩
  · by_cases hne : c = c0
    · subst hne
      rw [hG0] at hc
      cases hc
      have hr := hrep c pc0 hG0
      exact ⟨hr.degree, fun ℓ hℓ => hr.lt ℓ (hperm.subset hℓ),
        (hperm.map _).trans hr.codes, fun h' => absurd hcl0 (by simp [h']), hr.clause⟩
    · obtain ⟨e1, e2⟩ := hsto c pc hc hne
      exact rep_congr (hrep c pc hc) e1 e2
  · obtain ⟨-, h2, -⟩ := (hrep c pc hc).clause hcl
    exact ⟨hpos c pc hc hne _ le_rfl (by omega), hpos c pc hc hne _ (by omega) (by omega)⟩

/-- A swap inside the range of a live clause keeps every live representation and touches no
other live record. -/
theorem swap_live {s : EState} {G : ℕ → Option PBConstr} (h : InvCore s G)
    {lits : Array ℕ} (hls : lits.size = s.lits.size)
    (hrep : ∀ c pc, G c = some pc → Rep s.vars lits s.coeffs s.cons[c]! pc)
    {c0 : ℕ} {pc0 : PBConstr} (hG0 : G c0 = some pc0) (hcl0 : s.cons[c0]!.clause = true)
    {x y : ℕ} (hx1 : s.cons[c0]!.start ≤ x) (hx2 : x < s.cons[c0]!.start + s.cons[c0]!.size)
    (hy1 : s.cons[c0]!.start ≤ y) (hy2 : y < s.cons[c0]!.start + s.cons[c0]!.size) :
    LitsPerm s G c0 lits (lits.swapIfInBounds x y) := by
  obtain ⟨h01, h0lt⟩ := h.live_pos hG0
  have hend0 := range_end h.layout _ c0 rfl h01 h0lt
  refine lits_perm_live h hrep hG0 hcl0 ?_ fun q hq => by
    rw [get_swap lits (by omega) (by omega)]
    simp only [show q ≠ x by omega, show q ≠ y by omega, ↓reduceIte]
  have := scodes_swap (lits := lits) (r := s.cons[c0]!) (x := x - s.cons[c0]!.start)
    (y := y - s.cons[c0]!.start) (by omega) (by omega) (by omega)
  rwa [Nat.add_sub_cancel' hx1, Nat.add_sub_cancel' hy1] at this

theorem count_modify (watches : Array (Array ℕ)) (g c0 c ℓ : ℕ) :
    (watches.modify g (·.push c0))[ℓ]!.count c =
      watches[ℓ]!.count c + (if ℓ = g ∧ g < watches.size ∧ c0 = c then 1 else 0) := by
  simp only [getElem!_eq, Array.getElem?_modify]
  by_cases h1 : g = ℓ
  · subst h1
    by_cases h2 : g < watches.size
    · simp only [Array.getElem?_eq_getElem h2, ↓reduceIte, Option.map_some, Option.getD_some,
        Array.count_push, true_and, h2]
      by_cases h3 : c0 = c <;> simp [h3]
    · simp [h2]
  · simp [h1, Ne.symm h1]

/-- Pushing `c0` on the watch lists of two literals adds, for `c0`, the occurrences of the
literal among the two. -/
theorem count_modify₂ (watches : Array (Array ℕ)) {w0 w1 : ℕ} (c0 c ℓ : ℕ)
    (h0 : w0 < watches.size) (h1 : w1 < watches.size) :
    ((watches.modify w0 (·.push c0)).modify w1 (·.push c0))[ℓ]!.count c =
      watches[ℓ]!.count c + if c = c0 then [w0, w1].count ℓ else 0 := by
  rw [count_modify, count_modify]
  simp only [Array.size_modify, List.count_cons, List.count_nil, beq_iff_eq]
  by_cases hc : c = c0
  · subst hc
    simp only [h0, h1, and_true, ↓reduceIte]
    split_ifs <;> omega
  · simp [hc, Ne.symm hc]

theorem mem_modify {watches : Array (Array ℕ)} {g c0 c ℓ : ℕ}
    (h : c ∈ (watches.modify g (·.push c0))[ℓ]!) : c ∈ watches[ℓ]! ∨ c = c0 := by
  have := count_modify watches g c0 c ℓ
  have hpos : 0 < (watches.modify g (·.push c0))[ℓ]!.count c := Array.count_pos_iff.2 h
  by_cases h2 : ℓ = g ∧ g < watches.size ∧ c0 = c
  · exact Or.inr h2.2.2.symm
  · simp only [h2, ↓reduceIte, Nat.add_zero] at this
    exact Or.inl (Array.count_pos_iff.1 (this ▸ hpos))

theorem modify_ne {watches : Array (Array ℕ)} {g ℓ : ℕ} (h : ℓ ≠ g) (c0 : ℕ) :
    (watches.modify g (·.push c0))[ℓ]! = watches[ℓ]! := by
  simp only [getElem!_eq, Array.getElem?_modify, Ne.symm h, ↓reduceIte]

/-- The postcondition shared by `propLoop`, `propagate`, `checkFresh`, and `propagateFresh`. -/
structure PropOut (s : EState) (G : ℕ → Option PBConstr) (r : EState × Option ℕ) :
    Prop where
  frame : ∃ lits watches occ slack asg qhead,
    r.1 = { s with lits, watches, occ, slack, asg, qhead }
  core : InvCore r.1 G
  slack : SlackOk r.1 G
  ext : AsgExt s.asg r.1.asg
  chain : ChainFrom s.vars G s.asg.trail.size r.1.asg
  occ : OccFiltered s.alive s.occ r.1.occ
  confl : ConflOk s.vars G r.1.asg.trail r.2

theorem PropOut.refl {s : EState} {G : ℕ → Option PBConstr} (h : InvCore s G)
    (hs : SlackOk s G) : PropOut s G (s, none) :=
  ⟨⟨_, _, _, _, _, _, rfl⟩, h, hs, AsgExt.refl _, ChainFrom.of_size _ _ _,
    OccFiltered.refl _ _, ConflOk.none⟩

theorem PropOut.trans {s s₁ s₂ : EState} {G : ℕ → Option PBConstr} {cf₁ cf₂ : Option ℕ}
    (h1 : PropOut s G (s₁, cf₁)) (h2 : PropOut s₁ G (s₂, cf₂)) : PropOut s G (s₂, cf₂) := by
  obtain ⟨⟨_, _, _, _, _, _, e1⟩, -, -, hx1, hc1, ho1, -⟩ := h1
  obtain ⟨⟨_, _, _, _, _, _, e2⟩, hI2, hS2, hx2, hc2, ho2, hk2⟩ := h2
  dsimp only at e1 e2
  have hv : s₁.vars = s.vars := by rw [e1]
  have ha : s₁.alive = s.alive := by rw [e1]
  exact ⟨⟨_, _, _, _, _, _, by rw [e2, e1]⟩, hI2, hS2, hx1.trans hx2,
    hc1.ext hx2 (hv ▸ hc2), ho1.trans (ha ▸ ho2), hv ▸ hk2⟩

theorem PropOut.static_eq {s : EState} {G : ℕ → Option PBConstr} {r : EState × Option ℕ}
    (h : PropOut s G r) :
    r.1.vars = s.vars ∧ r.1.cons = s.cons ∧ r.1.alive = s.alive ∧ r.1.roots = s.roots ∧
      r.1.rootReason = s.rootReason ∧ r.1.rootLen = s.rootLen ∧
      r.1.rootConflict = s.rootConflict := by
  obtain ⟨_, _, _, _, _, _, e⟩ := h.frame
  rw [e]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Extending the trail keeps the structural invariant and the slack counters. -/
theorem InvCore.asg_ext {s : EState} {G : ℕ → Option PBConstr} (h : InvCore s G)
    (hs : SlackOk s G) {a : Asg} (ha : AsgOk s.vars.size a) (he : AsgExt s.asg a) :
    InvCore { s with asg := a } G ∧ SlackOk { s with asg := a } G := by
  refine ⟨{ h with asg := ha, qhead_le := le_trans h.qhead_le he.size_le }, ?_⟩
  intro c pc hc hr
  rw [hs c pc hc hr]
  exact congrArg (VeriPB.slack · pc) (ext_tlits he h.qhead_le).symm

/-- Watching a new clause `i` by its first two literals keeps the invariant. -/
theorem InvCore.watch_new {s : EState} {G : ℕ → Option PBConstr} {i : ℕ} {pc : PBConstr}
    (h : InvCore s G) (hG : G i = some pc) (hcl : s.cons[i]!.clause = true)
    (hw : ∀ ℓ : ℕ, i ∉ s.watches[ℓ]!) :
    InvCore { s with
      watches := (s.watches.modify s.lits[s.cons[i]!.start]! (·.push i)).modify
        s.lits[s.cons[i]!.start + 1]! (·.push i) } G := by
  have hrep := h.rep i pc hG
  have hsz := (hrep.clause hcl).2.1
  have hw' : ∀ k, k < 2 → s.lits[s.cons[i]!.start + k]! < s.watches.size := fun k hk => by
    rw [h.watches_size]
    exact hrep.lt _ (List.mem_map.2 ⟨k, List.mem_range.2 (by omega), rfl⟩)
  have hW2 := fun c ℓ => count_modify₂ s.watches i c ℓ (by simpa using hw' 0 (by omega))
    (hw' 1 (by omega))
  exact { h with
    watches_size := by simp [h.watches_size]
    watch_name := fun ℓ c hc => by
      have hm := Array.count_pos_iff.2 hc
      rw [hW2] at hm
      by_cases hci : c = i
      · subst hci
        exact ⟨(h.live_pos hG).2, hcl⟩
      · rw [ite_eq_right hci, Nat.add_zero] at hm
        exact h.watch_name ℓ c (Array.count_pos_iff.1 hm)
    watch_count := fun c pc' hc hcl' ℓ => by
      dsimp only
      rw [hW2]
      by_cases hci : c = i
      · subst hci
        rw [Array.count_eq_zero_of_not_mem (hw ℓ), Nat.zero_add, ite_eq_left rfl]
      · rw [ite_eq_right hci, Nat.add_zero]
        exact h.watch_count c pc' hc hcl' ℓ }

/-- One step of `markRootReasons`. -/
@[expose] def mark (b : EState) (a : ℕ) : EState :=
  { b with rootReason := b.rootReason.set! b.asg.reason[b.asg.trail[a]! / 2]! 1 }

theorem markRootReasons_spec (s : EState) (n : ℕ) :
    (∃ rr, s.markRootReasons n = { s with rootReason := rr }) ∧
    (s.markRootReasons n).rootReason.size = s.rootReason.size ∧
    (∀ j, s.rootReason.get! j ≠ 0 → (s.markRootReasons n).rootReason.get! j ≠ 0) ∧
    ∀ k (hk : k < s.asg.trail.size), n ≤ k →
      s.asg.reason[s.asg.trail[k] / 2]! < s.rootReason.size →
      (s.markRootReasons n).rootReason.get! s.asg.reason[s.asg.trail[k] / 2]! ≠ 0 := by
  have key : ∀ (L : List ℕ) (t : EState), t.asg = s.asg →
      ∃ rr, L.foldl mark t = { t with rootReason := rr } ∧ rr.size = t.rootReason.size ∧
        (∀ j, t.rootReason.get! j ≠ 0 → rr.get! j ≠ 0) ∧
        ∀ i ∈ L, s.asg.reason[s.asg.trail[i]! / 2]! < t.rootReason.size →
          rr.get! s.asg.reason[s.asg.trail[i]! / 2]! ≠ 0 := by
    intro L
    induction L with
    | nil =>
      intro t _
      exact ⟨t.rootReason, rfl, rfl, fun _ h => h, by simp⟩
    | cons i L ih =>
      intro t ht
      obtain ⟨rr, h1, h2, h3, h4⟩ := ih (mark t i) ht
      simp only [mark] at h1 h2 h3 h4
      refine ⟨rr, by simpa [mark] using h1, by rw [h2, ByteArray.size_set!],
        fun j hj => h3 j ?_, ?_⟩
      · rw [ByteArray.get!_set!]
        split
        · decide
        · exact hj
      · intro i' hi' hlt
        rcases List.mem_cons.1 hi' with rfl | hi'
        · refine h3 _ ?_
          rw [ByteArray.get!_set!, ht]
          simp [hlt]
        · exact h4 i' hi' ((ByteArray.size_set! _ _ _).symm ▸ hlt)
  obtain ⟨rr, h1, h2, h3, h4⟩ := key (List.range' n [n:s.asg.trail.size].size) s rfl
  have hm : s.markRootReasons n = { s with rootReason := rr } := by
    unfold EState.markRootReasons
    simp only [Id.run, Std.Legacy.Range.forIn_eq_forIn_range', List.forIn_pure_yield_eq_foldl]
    exact h1
  rw [hm]
  refine ⟨⟨rr, rfl⟩, h2, h3, fun k hk hnk hlt => ?_⟩
  have := h4 k (by
      simp only [List.mem_range'_1, Std.Legacy.Range.size]
      omega)
    ((getElem!_pos s.asg.trail k hk).symm ▸ hlt)
  rwa [getElem!_pos s.asg.trail k hk] at this

/-- Marking the reasons of the trail entries from `n` on as root reasons, those before `n` being
marked already, and recording the root level and a real conflict gives the invariant. -/
theorem Inv.of_mark {s : EState} {G : ℕ → Option PBConstr} {n : ℕ} (h : InvCore s G)
    (hs : SlackOk s G) (hch : ChainFrom s.vars G 0 s.asg)
    (hrr : ∀ k (hk : k < s.asg.trail.size), k < n →
      s.rootReason.get! s.asg.reason[s.asg.trail[k] / 2]! ≠ 0)
    {rc : Option ℕ} (hrc : ∀ k, rc = some k → ∃ pc, G k = some pc ∧
      VeriPB.slack (tlits s.vars s.asg.trail s.asg.trail.size) pc < 0) (d : Bool) :
    Inv { s.markRootReasons n with
      rootLen := (s.markRootReasons n).asg.trail.size, rootConflict := rc, dirty := d } G := by
  obtain ⟨⟨rr, hm⟩, hsize, hmono, hmark⟩ := markRootReasons_spec s n
  rw [hm] at hsize hmono hmark ⊢
  refine { h with
    rr_size := hsize ▸ h.rr_size
    slack := hs
    rootLen := fun _ => rfl
    rr := fun _ k hk => ?_
    chain := fun _ => hch
    conflict := fun _ => hrc }
  by_cases hkn : k < n
  · exact hmono _ (hrr k hk hkn)
  · obtain ⟨pc, hpc, -⟩ := hch k hk (Nat.zero_le _)
    exact hmark k hk (by omega) (lt_of_lt_of_le (h.live_pos hpc).2 h.rr_size)

/-- The state a step of a `for` loop continues with. -/
@[expose] def stepVal {β : Type} : ForInStep β → β
  | .done b => b
  | .yield b => b

/-- An invariant of the steps of a `for` loop over a list holds after it. -/
theorem forIn_list_inv {α β : Type} (P : β → Prop) (f : α → β → Id (ForInStep β)) :
    ∀ (xs : List α) (init : β), (∀ a ∈ xs, ∀ b, P b → P (stepVal (f a b).run)) → P init →
      P (forIn xs init f).run
  | [], _, _, h0 => by simpa using h0
  | a :: as, init, hf, h0 => by
    rw [List.forIn_cons]
    have h1 := hf a List.mem_cons_self init h0
    cases h : f a init with
    | done b =>
      rw [h] at h1
      exact h1
    | yield b =>
      rw [h] at h1
      exact forIn_list_inv P f as b (fun x hx => hf x (List.mem_cons_of_mem _ hx)) h1

/-- An invariant of a `for` loop over a list, followed by a continuation. -/
theorem bind_forIn_list_inv {α β γ : Type} (P : β → Prop) (Q : γ → Prop) {xs : List α}
    {init : β} {f : α → β → Id (ForInStep β)} {g : β → Id γ} (h0 : P init)
    (hf : ∀ a ∈ xs, ∀ b, P b → P (stepVal (f a b).run)) (hg : ∀ b, P b → Q (g b).run) :
    Q (forIn xs init f >>= g).run :=
  hg _ (forIn_list_inv P f xs init hf h0)

/-- An invariant of a `for` loop over an array, followed by a continuation. -/
theorem bind_forIn_inv {α β γ : Type} (P : β → Prop) (Q : γ → Prop) {xs : Array α}
    {init : β} {f : α → β → Id (ForInStep β)} {g : β → Id γ} (h0 : P init)
    (hf : ∀ a ∈ xs, ∀ b, P b → P (stepVal (f a b).run)) (hg : ∀ b, P b → Q (g b).run) :
    Q (forIn xs init f >>= g).run := by
  rw [← Array.forIn_toList]
  exact bind_forIn_list_inv P Q h0 (fun a ha => hf a (by simpa using ha)) hg

end Cslib.Logic.PL.VeriPB.Elab.Sound

end
