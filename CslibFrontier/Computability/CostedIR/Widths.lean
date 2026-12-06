/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.CostedIR.Core

/-!
# CostedIR: result sizes, key comparators, the dictionary contract of maps

For the expression language of `CslibFrontier/Computability/CostedIR/Core.lean` this file defines
size bounds on values (`Ty.Fits`, `Env.Fits`), the size-honesty condition on interpretations of
atomic operations (`OpsInterp.SizeHonest`), lawful key comparators (`LawfulMapEq`, `LawfulMapOrd`),
and the contract under which the association lists behind `Ty.map` behave as persistent
dictionaries (`MapWellFormed`, `MapEquiv`).

**The map contract.** `Expr.eval` implements `Expr.mGet` and `Expr.mSet` by `mapLookup` and
`mSetVal` on association lists clamped to the capacity of the map type. An update moves the
updated key to the front, so the list itself changes even when the dictionary it represents does
not. Under a key-equality test satisfying `LawfulMapEq`, `mapLookup` and `mSetVal` obey the laws
of a persistent dictionary up to `MapEquiv` (equal lookups): `MapWellFormed.mSetVal` (updates
preserve `MapWellFormed`: at most `cap` entries and pairwise distinct keys), `mapLookup_mSetVal`
(a lookup after an update on any list within capacity), `MapEquiv.length_eq` (equivalent lists
with pairwise distinct keys have equally many entries), and `MapEquiv.mSetVal` (updating
equivalent well-formed maps gives equivalent maps). The order of the list is thus not observable
through the map operations of the language. The empty list is well-formed and, by the first law,
updates keep a list well-formed; a map value that enters through the environment or is returned by
an interpretation need not be, and the laws do not apply to it: at capacity 2 the lists
`[(1, a), (1, b)]` and `[(1, a)]` have equal lookups, but an update of key `2` extends only the
second. An atomic operation (`OpsInterp`), even a size-honest one, receives a map value as its
list and can observe the order. A balanced-tree implementation and downstream WordRAM compilation
in follow-up work (#2205) therefore need one consistent comparator satisfying `LawfulMapOrd` per
map, well-formed map values wherever they enter from outside, and interpretations that respect
`MapEquiv`; its correctness is a statement up to `MapEquiv`, not an equality of lists.

**Scope note.** `Expr.fits_eval_at` bounds the evaluated result as measured by `Ty.Fits`.
Natural numbers use their bit length, base sorts use the supplied `S.words`, and lists and maps
use the maximum of their components' widths and the bit length of their entry count. Only the
entry-count contribution is logarithmic in the count. Since `RAM.bitLength 0 = 1`, an empty list
or map requires width one. `MapWellFormed` separately checks capacity and key uniqueness.
`Expr.costAt` is a declared annotation. Word-RAM compilation and its machine-level bounds
are tracked in #2205.

## Main definitions

- `Ty.Fits`, `Env.Fits`: recursive size bounds on values and environments.
- `OpsInterp.SizeHonest`: the size-honesty obligation on interpretations of atomic operations.
- `LawfulMapEq`, `LawfulMapOrd`: lawful key-equality tests and strict total-order comparators.
- `MapWellFormed`, `MapEquiv`: well-formed association lists, and equality of all lookups.

`Ty.fits_length` projects the natural-number width bound for the length of a list that fits.

## Main results

- `LawfulMapOrd.nat`: the built-in comparator on `.nat` is lawful.
- `mapLookup_append`, `LawfulMapOrd.lt_not_eq`, `mapLookup_eq_none_of_lt`,
  `mapLookup_eq_none_of_gt`: append distribution and ordered-list lookup helpers.
- `MapWellFormed.mSetVal`, `mapLookup_mSetVal`, `MapEquiv.length_eq`, `MapEquiv.mSetVal`: the
  dictionary laws.
- `Ty.fits_mono`, `Env.fits_mono`, `Env.fits_get`: monotonicity and projection of size bounds;
  `Ty.fits_of_sublist`, `Ty.fits_cons`, `Ty.fits_take_append`,
  `Ty.fits_foldr_take`, `Ty.fits_mapLookup`, `Ty.fits_mSetVal`: closure of size bounds under
  list and map operations.
- `Expr.fits_eval_at`: evaluating an expression in an environment that fits at `W`, under a
  size-honest `OpsInterp`, gives a value that fits at `W + e.costAt OI ρ`.
-/

public section

namespace Cslib.Computability.CostedIR

open Cslib

/-! ## 1. Size Bounds on Values and Size-Honest Operations -/

/-- Recursive bit-width bound `W` on a value of type `t`: it bounds `S.words` on `.base`,
`RAM.bitLength` on `.nat`, and `RAM.bitLength l.length` together with component bounds on `.list`
and `.map` (whatever the capacity of the map type). An empty list or map fits exactly when
`1 ≤ W`. -/
@[expose] def Ty.Fits {B : Type} (S : SortInterp B) (W : ℕ) : (t : Ty B) → t.denote S → Prop
  | .base b, x => S.words b x ≤ W
  | .unit, _ => True
  | .bool, _ => True
  | .nat, n => RAM.bitLength n ≤ W
  | .opt _, none => True
  | .opt t, some a => t.Fits S W a
  | .prod t u, x => t.Fits S W x.1 ∧ u.Fits S W x.2
  | .sum t _, .inl a => t.Fits S W a
  | .sum _ u, .inr b => u.Fits S W b
  | .list t, l => RAM.bitLength l.length ≤ W ∧ ∀ x ∈ l, t.Fits S W x
  | .map _ k v, l => RAM.bitLength l.length ≤ W ∧ ∀ p ∈ l, k.Fits S W p.1 ∧ v.Fits S W p.2

/-- Size bound on an environment: every entry of `ρ` satisfies `Ty.Fits S W`. -/
@[expose] def Env.Fits {B : Type} (S : SortInterp B) (W : ℕ) :
    {Γ : List (Ty B)} → Env S Γ → Prop
  | _, .nil => True
  | _, .cons (t := t) x ρ => t.Fits S W x ∧ Env.Fits S W ρ

/-- Size-honesty obligation on `OI : OpsInterp S O`: every atomic operation grows `Ty.Fits` by at
most its declared cost annotation `O.cost o`. -/
@[expose] def OpsInterp.SizeHonest {B : Type} {S : SortInterp B} {O : OpSig B}
    (OI : OpsInterp S O) : Prop :=
  ∀ o x W, (O.dom o).Fits S W x → (O.cod o).Fits S (W + O.cost o) (OI.eval o x)

/-! ## 2. Lawful Key Comparators (`LawfulMapEq`, `LawfulMapOrd`) -/

/-- Lawful key-equality test on `k.denote S`: `eqE` is a Boolean equivalence relation. -/
structure LawfulMapEq {B : Type} {S : SortInterp B} {O : OpSig B}
    (OI : OpsInterp S O) {k : Ty B} (eqE : Expr O [k, k] .bool) : Prop where
  /-- Reflexivity of `eqE`. -/
  eq_refl : ∀ x : k.denote S, eqE.eval OI (.cons x (.cons x .nil)) = true
  /-- Symmetry of `eqE`. -/
  eq_symm : ∀ x y : k.denote S,
    eqE.eval OI (.cons x (.cons y .nil)) = eqE.eval OI (.cons y (.cons x .nil))
  /-- Transitivity of `eqE`. -/
  eq_trans : ∀ x y z : k.denote S,
    eqE.eval OI (.cons x (.cons y .nil)) = true →
    eqE.eval OI (.cons y (.cons z .nil)) = true →
    eqE.eval OI (.cons x (.cons z .nil)) = true

/-- Lawful comparator on `k.denote S`: `eqE` is an equivalence relation (`LawfulMapEq`) and `ltE`
is a strict total order modulo `eqE`, as required for balanced-tree map realizations in follow-up
work (#2205). -/
structure LawfulMapOrd {B : Type} {S : SortInterp B} {O : OpSig B}
    (OI : OpsInterp S O) {k : Ty B} (eqE ltE : Expr O [k, k] .bool) : Prop
    extends LawfulMapEq OI eqE where
  /-- Irreflexivity of `ltE`. -/
  lt_irrefl : ∀ x : k.denote S, ltE.eval OI (.cons x (.cons x .nil)) = false
  /-- Transitivity of `ltE`. -/
  lt_trans : ∀ x y z : k.denote S,
    ltE.eval OI (.cons x (.cons y .nil)) = true →
    ltE.eval OI (.cons y (.cons z .nil)) = true →
    ltE.eval OI (.cons x (.cons z .nil)) = true
  /-- Left congruence of `ltE` modulo `eqE`. -/
  lt_congr_left : ∀ x x' y : k.denote S,
    eqE.eval OI (.cons x (.cons x' .nil)) = true →
    ltE.eval OI (.cons x (.cons y .nil)) = ltE.eval OI (.cons x' (.cons y .nil))
  /-- Right congruence of `ltE` modulo `eqE`. -/
  lt_congr_right : ∀ x y y' : k.denote S,
    eqE.eval OI (.cons y (.cons y' .nil)) = true →
    ltE.eval OI (.cons x (.cons y .nil)) = ltE.eval OI (.cons x (.cons y' .nil))
  /-- Trichotomy of `(ltE, eqE)`. -/
  trichotomy : ∀ x y : k.denote S,
    ltE.eval OI (.cons x (.cons y .nil)) = true ∨
    eqE.eval OI (.cons x (.cons y .nil)) = true ∨
    ltE.eval OI (.cons y (.cons x .nil)) = true

/-- The built-in `.nat` map comparator `MapKeyOrd.nat` satisfies `LawfulMapOrd`. -/
theorem LawfulMapOrd.nat {B : Type} {S : SortInterp B} {O : OpSig B} (OI : OpsInterp S O) :
    LawfulMapOrd OI (MapKeyOrd.nat O).eqE (MapKeyOrd.nat O).ltE where
  eq_refl x := by simp [MapKeyOrd.nat, Expr.eval, Expr.v0, Expr.v1, Env.get]
  eq_symm x y := by
    simp only [MapKeyOrd.nat, Expr.eval, Expr.v0, Expr.v1, Env.get]
    exact Bool.eq_iff_iff.mpr (by simp [eq_comm])
  eq_trans x y z hxy hyz := by
    simp only [MapKeyOrd.nat, Expr.eval, Expr.v0, Expr.v1, Env.get, decide_eq_true_eq] at hxy hyz ⊢
    exact hxy.trans hyz
  lt_irrefl x := by simp [MapKeyOrd.nat, Expr.eval, Expr.v0, Expr.v1, Env.get]
  lt_trans x y z hxy hyz := by
    simp only [MapKeyOrd.nat, Expr.eval, Expr.v0, Expr.v1, Env.get, decide_eq_true_eq] at hxy hyz ⊢
    exact Nat.lt_trans hxy hyz
  lt_congr_left x x' y hxx' := by
    simp only [MapKeyOrd.nat, Expr.eval, Expr.v0, Expr.v1, Env.get, decide_eq_true_eq] at hxx'
    subst hxx'; rfl
  lt_congr_right x y y' hyy' := by
    simp only [MapKeyOrd.nat, Expr.eval, Expr.v0, Expr.v1, Env.get, decide_eq_true_eq] at hyy'
    subst hyy'; rfl
  trichotomy x y := by
    simp only [MapKeyOrd.nat, Expr.eval, Expr.v0, Expr.v1, Env.get, decide_eq_true_eq]
    exact Nat.lt_trichotomy x y

/-! ## 3. The Dictionary Contract of Maps (`MapWellFormed`, `MapEquiv`) -/

section MapContract

variable {B : Type} {S : SortInterp B} {O : OpSig B} {k v : Ty B}

/-- An association list is a well-formed map of capacity `cap` for the key equality test `eqE`
when it has at most `cap` entries and no two of its entries have matching keys. -/
@[expose] def MapWellFormed (OI : OpsInterp S O) (cap : ℕ) (eqE : Expr O [k, k] .bool)
    (l : List (k.denote S × v.denote S)) : Prop :=
  l.length ≤ cap ∧ l.Pairwise fun a b => eqE.eval OI (.cons a.1 (.cons b.1 .nil)) = false

/-- Two association lists are equivalent as maps when every lookup gives the same result in both.
The order of the entries and the representatives of the keys may differ. -/
@[expose] def MapEquiv (OI : OpsInterp S O) (eqE : Expr O [k, k] .bool)
    (l₁ l₂ : List (k.denote S × v.denote S)) : Prop :=
  ∀ x, mapLookup OI eqE l₁ x = mapLookup OI eqE l₂ x

/-- A lookup in a list with a first entry: that entry if its key matches, the rest otherwise. -/
theorem mapLookup_cons (OI : OpsInterp S O) (eqE : Expr O [k, k] .bool)
    (p : k.denote S × v.denote S) (l : List (k.denote S × v.denote S)) (key : k.denote S) :
    mapLookup OI eqE (p :: l) key =
      if eqE.eval OI (.cons p.1 (.cons key .nil)) then some p.2 else mapLookup OI eqE l key := by
  unfold mapLookup
  rw [List.find?_cons]
  cases eqE.eval OI (.cons p.1 (.cons key .nil)) <;> rfl

/-- `mapLookup` distributes over list append via `Option.or`. -/
theorem mapLookup_append (OI : OpsInterp S O) (eqE : Expr O [k, k] .bool)
    (l₁ l₂ : List (k.denote S × v.denote S)) (key : k.denote S) :
    mapLookup OI eqE (l₁ ++ l₂) key =
      (mapLookup OI eqE l₁ key).or (mapLookup OI eqE l₂ key) := by
  simp only [mapLookup, List.find?_append]
  cases l₁.find? _ <;> rfl

/-- A lookup succeeds exactly when some entry of the list has a matching key. -/
theorem isSome_mapLookup (OI : OpsInterp S O) (eqE : Expr O [k, k] .bool)
    (l : List (k.denote S × v.denote S)) (key : k.denote S) :
    (mapLookup OI eqE l key).isSome ↔
      ∃ e ∈ l, eqE.eval OI (.cons e.1 (.cons key .nil)) = true := by
  simp only [mapLookup, Option.isSome_map, List.find?_isSome]

/-- The updated list is a sublist of the old list with the new entry put in front. -/
theorem mSetVal_sublist_cons (OI : OpsInterp S O) (cap : ℕ) (eqE : Expr O [k, k] .bool)
    (l : List (k.denote S × v.denote S)) (key : k.denote S) (val : v.denote S) :
    (mSetVal OI cap eqE l key val).Sublist ((key, val) :: l) := by
  simp only [mSetVal]
  split_ifs
  · exact (List.filter_sublist.trans (List.take_sublist _ _)).cons_cons _
  · exact (List.take_sublist _ _).cons_cons _
  · exact (List.take_sublist _ _).cons _

/-- An updated list has at most `cap` entries, whatever list it was computed from. -/
theorem length_mSetVal_le (OI : OpsInterp S O) (cap : ℕ) (eqE : Expr O [k, k] .bool)
    (l : List (k.denote S × v.denote S)) (key : k.denote S) (val : v.denote S) :
    (mSetVal OI cap eqE l key val).length ≤ cap := by
  have hcap := List.length_take_le cap l
  simp only [mSetVal]
  split_ifs with h₁ h₂
  · exact Nat.succ_le_of_lt (h₁.trans_le hcap)
  · exact Nat.succ_le_of_lt h₂
  · exact hcap

/-- The update of a list within capacity: a present key is removed and put at the front with the
new value, an absent key is put at the front if there is room, and the list is unchanged
otherwise. -/
theorem mSetVal_of_length_le (OI : OpsInterp S O) {cap : ℕ} (eqE : Expr O [k, k] .bool)
    {l : List (k.denote S × v.denote S)} (h : l.length ≤ cap) (key : k.denote S)
    (val : v.denote S) :
    mSetVal OI cap eqE l key val =
      if (mapLookup OI eqE l key).isSome then
        (key, val) :: l.filter fun e => !(eqE.eval OI (.cons e.1 (.cons key .nil)))
      else if l.length < cap then (key, val) :: l else l := by
  have hiff : (l.filter fun e => !(eqE.eval OI (.cons e.1 (.cons key .nil)))).length < l.length ↔
      (mapLookup OI eqE l key).isSome := by
    rw [List.length_filter_lt_length_iff_exists, isSome_mapLookup]
    simp
  simp only [mSetVal, List.take_of_length_le h, hiff]

variable {OI : OpsInterp S O} {cap : ℕ} {eqE : Expr O [k, k] .bool}

/-- Lookups do not distinguish matching keys. -/
theorem mapLookup_congr (heq : LawfulMapEq OI eqE) {key key' : k.denote S}
    (h : eqE.eval OI (.cons key' (.cons key .nil)) = true) (l : List (k.denote S × v.denote S)) :
    mapLookup OI eqE l key' = mapLookup OI eqE l key := by
  have hp : ∀ a, eqE.eval OI (.cons a (.cons key' .nil)) = eqE.eval OI (.cons a (.cons key .nil)) :=
    fun a => Bool.eq_iff_iff.2 ⟨fun ha => heq.eq_trans _ _ _ ha h,
      fun ha => heq.eq_trans _ _ _ ha ((heq.eq_symm _ _).trans h)⟩
  simp only [mapLookup, hp]

/-- Strict order implies comparator non-equality under `LawfulMapOrd`. -/
theorem LawfulMapOrd.lt_not_eq {ltE : Expr O [k, k] .bool} (hord : LawfulMapOrd OI eqE ltE)
    {x y : k.denote S} (hlt : ltE.eval OI (.cons x (.cons y .nil)) = true) :
    eqE.eval OI (.cons x (.cons y .nil)) = false := by
  by_contra h
  have heq : eqE.eval OI (.cons x (.cons y .nil)) = true := Bool.eq_true_of_not_eq_false h
  have hirr := hord.lt_irrefl y
  rw [← hord.lt_congr_left x y y heq] at hirr
  exact Bool.false_ne_true (hirr.symm.trans hlt)

/-- If every key in `l` is strictly less than `key`, `mapLookup` returns `none`. -/
theorem mapLookup_eq_none_of_lt {ltE : Expr O [k, k] .bool} (hord : LawfulMapOrd OI eqE ltE)
    {l : List (k.denote S × v.denote S)} {key : k.denote S}
    (hlt : ∀ p ∈ l, ltE.eval OI (.cons p.1 (.cons key .nil)) = true) :
    mapLookup OI eqE l key = none :=
  Option.not_isSome_iff_eq_none.1 fun h => by
    obtain ⟨p, hp, heq⟩ := (isSome_mapLookup OI eqE l key).1 h
    exact Bool.false_ne_true ((hord.lt_not_eq (hlt p hp)).symm.trans heq)

/-- If `key` is strictly less than every key in `l`, `mapLookup` returns `none`. -/
theorem mapLookup_eq_none_of_gt {ltE : Expr O [k, k] .bool} (hord : LawfulMapOrd OI eqE ltE)
    {l : List (k.denote S × v.denote S)} {key : k.denote S}
    (hgt : ∀ p ∈ l, ltE.eval OI (.cons key (.cons p.1 .nil)) = true) :
    mapLookup OI eqE l key = none :=
  Option.not_isSome_iff_eq_none.1 fun h => by
    obtain ⟨p, hp, heq⟩ := (isSome_mapLookup OI eqE l key).1 h
    exact Bool.false_ne_true
      ((hord.lt_not_eq (hgt p hp)).symm.trans ((hord.eq_symm _ _).trans heq))

/-- Removing the entries that match `key` does not change the lookup of a key that does not
match `key`. -/
private theorem mapLookup_filter_of_ne (heq : LawfulMapEq OI eqE) {key key' : k.denote S}
    (h : eqE.eval OI (.cons key' (.cons key .nil)) = false) (l : List (k.denote S × v.denote S)) :
    mapLookup OI eqE (l.filter fun e => !(eqE.eval OI (.cons e.1 (.cons key .nil)))) key' =
      mapLookup OI eqE l key' := by
  have hp : ∀ a : k.denote S, eqE.eval OI (.cons a (.cons key' .nil)) = true →
      eqE.eval OI (.cons a (.cons key .nil)) = false := fun a ha =>
    Bool.eq_false_iff.2 fun hk => Bool.false_ne_true
      (h.symm.trans (heq.eq_trans _ _ _ ((heq.eq_symm _ _).trans ha) hk))
  simp only [mapLookup, List.find?_filter]
  congr 2
  funext e
  cases ha : eqE.eval OI (.cons e.1 (.cons key' .nil))
  · simp
  · simp [hp e.1 ha]

/-- **Updates preserve well-formedness.** -/
theorem MapWellFormed.mSetVal {l : List (k.denote S × v.denote S)}
    (heq : LawfulMapEq OI eqE) (hl : MapWellFormed OI cap eqE l) (key : k.denote S)
    (val : v.denote S) : MapWellFormed OI cap eqE (mSetVal OI cap eqE l key val) := by
  refine ⟨length_mSetVal_le .., ?_⟩
  rw [mSetVal_of_length_le OI eqE hl.1]
  split_ifs with h₁ h₂
  · refine List.pairwise_cons.2 ⟨fun e he => ?_, hl.2.filter _⟩
    rw [heq.eq_symm]
    simpa using (List.mem_filter.1 he).2
  · refine List.pairwise_cons.2 ⟨fun e he => ?_, hl.2⟩
    rw [heq.eq_symm]
    exact Bool.eq_false_iff.2 fun hk => h₁ ((isSome_mapLookup ..).2 ⟨e, he, hk⟩)
  · exact hl.2

/-- **Lookup after update.** On a list within capacity, a key matching the updated key finds the
new value if the key was present or there was room, and nothing otherwise; any other key finds
what it found before. -/
theorem mapLookup_mSetVal {l : List (k.denote S × v.denote S)}
    (heq : LawfulMapEq OI eqE) (hl : l.length ≤ cap) (key : k.denote S)
    (val : v.denote S) (key' : k.denote S) :
    mapLookup OI eqE (mSetVal OI cap eqE l key val) key' =
      if eqE.eval OI (.cons key' (.cons key .nil)) then
        if (mapLookup OI eqE l key).isSome ∨ l.length < cap then some val else none
      else mapLookup OI eqE l key' := by
  rw [mSetVal_of_length_le OI eqE hl]
  have hk' := heq.eq_symm key key'
  by_cases h₁ : (mapLookup OI eqE l key).isSome
  · simp only [h₁, ↓reduceIte, true_or, mapLookup_cons, hk']
    cases hk : eqE.eval OI (.cons key' (.cons key .nil))
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact mapLookup_filter_of_ne heq hk l
    · rfl
  · by_cases h₂ : l.length < cap
    · simp only [h₁, h₂, Bool.false_eq_true, ↓reduceIte, or_true, mapLookup_cons, hk']
    · simp only [h₁, h₂, Bool.false_eq_true, ↓reduceIte, or_self]
      cases hk : eqE.eval OI (.cons key' (.cons key .nil))
      · rfl
      · rw [mapLookup_congr heq hk]
        exact Option.not_isSome_iff_eq_none.1 h₁

/-- Pigeonhole for lists: if no two entries of `l₁` are related by a symmetric and transitive
relation and every entry of `l₁` is related to an entry of `l₂`, then `l₁` is at most as long as
`l₂`. -/
private theorem length_le_of_forall_exists_rel {α : Type} {r : α → α → Bool}
    (hsymm : ∀ a b, r a b = r b a) (htrans : ∀ a b c, r a b = true → r b c = true → r a c = true) :
    ∀ l₁ l₂ : List α, l₁.Pairwise (fun a b => r a b = false) →
      (∀ a ∈ l₁, ∃ b ∈ l₂, r a b = true) → l₁.length ≤ l₂.length
  | [], _, _, _ => Nat.zero_le _
  | a :: l₁, l₂, hp, hex => by
    obtain ⟨hpa, hp'⟩ := List.pairwise_cons.1 hp
    have hlt : (l₂.filter fun b => !(r a b)).length < l₂.length :=
      List.length_filter_lt_length_iff_exists.2 (by simpa using hex a List.mem_cons_self)
    refine Nat.succ_le_of_lt ((length_le_of_forall_exists_rel hsymm htrans l₁ _ hp'
      fun a' ha' => ?_).trans_lt hlt)
    obtain ⟨b, hb, hab⟩ := hex a' (List.mem_cons_of_mem _ ha')
    refine ⟨b, List.mem_filter.2 ⟨hb, ?_⟩, hab⟩
    cases hr : r a b
    · rfl
    · exact absurd (htrans a b a' hr ((hsymm b a').trans hab)) (by simp [hpa a' ha'])

/-- Equivalent lists with pairwise distinct keys have equally many entries. -/
theorem MapEquiv.length_eq {l₁ l₂ : List (k.denote S × v.denote S)}
    (heq : LawfulMapEq OI eqE)
    (h₁ : l₁.Pairwise fun a b => eqE.eval OI (.cons a.1 (.cons b.1 .nil)) = false)
    (h₂ : l₂.Pairwise fun a b => eqE.eval OI (.cons a.1 (.cons b.1 .nil)) = false)
    (h : MapEquiv OI eqE l₁ l₂) : l₁.length = l₂.length := by
  have key : ∀ l l' : List (k.denote S × v.denote S), MapEquiv OI eqE l l' → ∀ a ∈ l,
      ∃ b ∈ l', eqE.eval OI (.cons a.1 (.cons b.1 .nil)) = true := fun l l' hll a ha => by
    have hs := (isSome_mapLookup OI eqE l a.1).2 ⟨a, ha, heq.eq_refl a.1⟩
    rw [hll a.1] at hs
    obtain ⟨b, hb, hba⟩ := (isSome_mapLookup OI eqE l' a.1).1 hs
    exact ⟨b, hb, (heq.eq_symm _ _).trans hba⟩
  have hle := length_le_of_forall_exists_rel
    (r := fun a b : k.denote S × v.denote S => eqE.eval OI (.cons a.1 (.cons b.1 .nil)))
    (fun a b => heq.eq_symm a.1 b.1) (fun a b c => heq.eq_trans a.1 b.1 c.1)
  exact le_antisymm (hle l₁ l₂ h₁ (key l₁ l₂ h)) (hle l₂ l₁ h₂ (key l₂ l₁ fun x => (h x).symm))

/-- **Updates respect equivalence.** Updating equivalent well-formed maps with the same key and
value gives equivalent maps. -/
theorem MapEquiv.mSetVal {l₁ l₂ : List (k.denote S × v.denote S)}
    (heq : LawfulMapEq OI eqE) (h₁ : MapWellFormed OI cap eqE l₁)
    (h₂ : MapWellFormed OI cap eqE l₂) (h : MapEquiv OI eqE l₁ l₂) (key : k.denote S)
    (val : v.denote S) :
    MapEquiv OI eqE (mSetVal OI cap eqE l₁ key val) (mSetVal OI cap eqE l₂ key val) := by
  have hlen := h.length_eq heq h₁.2 h₂.2
  intro x
  rw [mapLookup_mSetVal heq h₁.1, mapLookup_mSetVal heq h₂.1, h key, h x, hlen]

end MapContract

/-! ## 4. Monotonicity and Closure of Size Bounds -/

/-- Size bounds on values are monotone in the bound `W`. -/
theorem Ty.fits_mono {B : Type} {S : SortInterp B} {W W' : ℕ} (h : W ≤ W') :
    ∀ (t : Ty B) (x : t.denote S), t.Fits S W x → t.Fits S W' x
  | .base _, _, hx => by simp only [Ty.Fits] at hx ⊢; omega
  | .unit, _, _ => trivial
  | .bool, _, _ => trivial
  | .nat, _, hx => by simp only [Ty.Fits] at hx ⊢; omega
  | .opt _, none, _ => trivial
  | .opt t, some a, hx => Ty.fits_mono h t a hx
  | .prod t u, x, hx => ⟨Ty.fits_mono h t _ hx.1, Ty.fits_mono h u _ hx.2⟩
  | .sum t _, .inl a, hx => Ty.fits_mono h t a hx
  | .sum _ u, .inr b, hx => Ty.fits_mono h u b hx
  | .list t, l, hx => by
    simp only [Ty.Fits] at hx ⊢
    exact ⟨by omega, fun x hm => Ty.fits_mono h t x (hx.2 x hm)⟩
  | .map _ k v, l, hx => by
    simp only [Ty.Fits] at hx ⊢
    exact ⟨by omega, fun p hp =>
      ⟨Ty.fits_mono h k p.1 (hx.2 p hp).1, Ty.fits_mono h v p.2 (hx.2 p hp).2⟩⟩

/-- Size bounds on environments are monotone in the bound `W`. -/
theorem Env.fits_mono {B : Type} {S : SortInterp B} {W W' : ℕ} (h : W ≤ W') :
    ∀ {Γ : List (Ty B)} (ρ : Env S Γ), Env.Fits S W ρ → Env.Fits S W' ρ
  | _, .nil, _ => trivial
  | _, .cons (t := t) x ρ, hρ => ⟨Ty.fits_mono h t x hρ.1, Env.fits_mono h ρ hρ.2⟩

/-- Looking up any variable in an environment that fits at `W` gives a value that fits at `W`. -/
theorem Env.fits_get {B : Type} {S : SortInterp B} {W : ℕ} :
    ∀ {Γ : List (Ty B)} {t : Ty B} (ρ : Env S Γ) (v : Var Γ t),
      Env.Fits S W ρ → t.Fits S W (ρ.get v)
  | _, _, .cons _ _, .zero, hρ => hρ.1
  | _, _, .cons _ ρ, .succ v, hρ => Env.fits_get ρ v hρ.2

section Closure

variable {B : Type} {S : SortInterp B} {O : OpSig B}

/-- An optional value fits exactly when the value it holds, if any, fits. -/
theorem Ty.fits_opt_iff {t : Ty B} {W : ℕ} {o : Option (t.denote S)} :
    (Ty.opt t).Fits S W o ↔ ∀ a ∈ o, t.Fits S W a := by
  cases o <;> simp [Ty.Fits]

/-- A sublist of a list that fits at `W` fits at `W`. -/
theorem Ty.fits_of_sublist {t : Ty B} {W : ℕ} {l l' : List (t.denote S)} (h : l'.Sublist l)
    (hl : (Ty.list t).Fits S W l) : (Ty.list t).Fits S W l' :=
  ⟨(RAM.bitLength_mono h.length_le).trans hl.1, fun x hx => hl.2 x (h.subset hx)⟩

/-- The number of entries of a list that fits at `W`, as a natural number, fits at `W`. -/
theorem Ty.fits_length {t : Ty B} {W : ℕ} {l : List (t.denote S)} (hl : (Ty.list t).Fits S W l) :
    (Ty.nat).Fits S W l.length :=
  hl.1

/-- Cons fits at the maximum of the two input bounds and the bit length of the new list length. -/
theorem Ty.fits_cons {t : Ty B} {W₁ W₂ : ℕ} {x : t.denote S} {l : List (t.denote S)}
    (hx : t.Fits S W₁ x) (hl : (Ty.list t).Fits S W₂ l) :
    (Ty.list t).Fits S (max (max W₁ W₂) (RAM.bitLength (l.length + 1))) (x :: l) := by
  refine ⟨by simpa only [List.length_cons] using le_max_right (max W₁ W₂) _, fun y hy => ?_⟩
  rcases List.mem_cons.1 hy with rfl | hy
  · exact Ty.fits_mono (by omega) _ _ hx
  · exact Ty.fits_mono (by omega) _ _ (hl.2 y hy)

private theorem Ty.fits_cons_succ {t : Ty B} {W₁ W₂ : ℕ} {x : t.denote S} {l : List (t.denote S)}
    (hx : t.Fits S W₁ x) (hl : (Ty.list t).Fits S W₂ l) :
    (Ty.list t).Fits S (max W₁ W₂ + 1) (x :: l) := by
  have hlen := (RAM.bitLength_add_le l.length 1).trans (Nat.add_le_add_right hl.1 1)
  exact Ty.fits_mono (by omega) _ _ (Ty.fits_cons hx hl)

/-- Taking the first `K` entries of a concatenation fits at the maximum of both input bounds
and the bit length of the truncated length. -/
theorem Ty.fits_take_append {t : Ty B} {W₁ W₂ : ℕ} (K : ℕ) {l₁ l₂ : List (t.denote S)}
    (h₁ : (Ty.list t).Fits S W₁ l₁) (h₂ : (Ty.list t).Fits S W₂ l₂) :
    (Ty.list t).Fits S (max (max W₁ W₂) (RAM.bitLength (min K (l₁.length + l₂.length))))
      ((l₁ ++ l₂).take K) := by
  refine ⟨by simp only [List.length_take, List.length_append]; exact le_max_right _ _,
    fun y hy => ?_⟩
  rcases List.mem_append.1 (List.mem_of_mem_take hy) with h | h
  · exact Ty.fits_mono (by omega) _ _ (h₁.2 y h)
  · exact Ty.fits_mono (by omega) _ _ (h₂.2 y h)

/-- Folding a step over the first `K` entries of a list. Let `max W₁ W₂` be the larger of the
bounds of the list and of the initial value. If the step turns an entry and an accumulator that
both fit at some `A ≥ max W₁ W₂` into an accumulator that fits at `A + D`, then the result fits
at `max W₁ W₂ + K * D`. -/
theorem Ty.fits_foldr_take {t u : Ty B} {W₁ W₂ D : ℕ} (K : ℕ) {l : List (t.denote S)}
    {g : t.denote S → u.denote S → u.denote S} {z : u.denote S}
    (hl : (Ty.list t).Fits S W₁ l) (hz : u.Fits S W₂ z)
    (hg : ∀ x A b, max W₁ W₂ ≤ A → t.Fits S A x → u.Fits S A b → u.Fits S (A + D) (g x b)) :
    u.Fits S (max W₁ W₂ + K * D) ((l.take K).foldr g z) := by
  induction l generalizing K with
  | nil =>
    rw [List.take_nil, List.foldr_nil]
    exact Ty.fits_mono ((le_max_right W₁ W₂).trans (Nat.le_add_right _ _)) _ _ hz
  | cons x l ih =>
    cases K with
    | zero => exact Ty.fits_mono ((le_max_right W₁ W₂).trans (Nat.le_add_right _ _)) _ _ hz
    | succ K =>
      rw [List.take_succ_cons, List.foldr_cons, Nat.succ_mul, ← Nat.add_assoc]
      exact hg x _ _ (Nat.le_add_right _ _)
        (Ty.fits_mono ((le_max_left W₁ W₂).trans (Nat.le_add_right _ _)) _ _
          (hl.2 x List.mem_cons_self))
        (ih K (Ty.fits_of_sublist (List.sublist_cons_self x l) hl))

variable {k v : Ty B}

/-- A lookup in an association list fits wherever all values of the list fit. -/
theorem Ty.fits_mapLookup {W : ℕ} (OI : OpsInterp S O) (eqE : Expr O [k, k] .bool)
    {l : List (k.denote S × v.denote S)} (hl : ∀ p ∈ l, v.Fits S W p.2) (key : k.denote S) :
    (Ty.opt v).Fits S W (mapLookup OI eqE l key) := by
  refine Ty.fits_opt_iff.2 fun w hw => ?_
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 hw
  exact hl p (List.mem_of_find?_eq_some hp)

/-- Updating a map with a key and a value gives a map that fits at the largest of the bounds of
the map, the key and the value, plus one: `max W₁ (max W₂ W₃) + 1`. -/
theorem Ty.fits_mSetVal {cap W₁ W₂ W₃ : ℕ} (OI : OpsInterp S O) (eqE : Expr O [k, k] .bool)
    {l : List (k.denote S × v.denote S)} {key : k.denote S} {val : v.denote S}
    (hl : (Ty.map cap k v).Fits S W₁ l) (hk : k.Fits S W₂ key) (hv : v.Fits S W₃ val) :
    (Ty.map cap k v).Fits S (max W₁ (max W₂ W₃) + 1) (mSetVal OI cap eqE l key val) := by
  have hcons := Ty.fits_cons_succ (t := .prod k v) (x := (key, val))
    ⟨Ty.fits_mono (le_max_left W₂ W₃) _ _ hk, Ty.fits_mono (le_max_right W₂ W₃) _ _ hv⟩ hl
  rw [max_comm W₁ (max W₂ W₃)]
  exact Ty.fits_of_sublist (t := .prod k v) (mSetVal_sublist_cons ..) hcons

/-! ## 5. The Size of an Evaluated Expression (`Expr.fits_eval_at`) -/

/-- The size of the result of an expression: evaluating `e` in an environment that fits at `W`,
under a size-honest `OpsInterp`, gives a value that fits at `W + e.costAt OI ρ`. This bounds the
evaluated result as `Ty.Fits` measures it; it is not a statement about machine registers or
about memory. -/
theorem Expr.fits_eval_at {OI : OpsInterp S O} (hO : OI.SizeHonest)
    {Γ : List (Ty B)} {t : Ty B} (e : Expr O Γ t) (W : ℕ) (ρ : Env S Γ) (hρ : Env.Fits S W ρ) :
    t.Fits S (W + e.costAt OI ρ) (e.eval OI ρ) := by
  -- `↓`: a map node is rewritten to `mapLookup` / `mSetVal` before `Expr.eval` unfolds it
  induction e generalizing W with
    simp only [Expr.costAt, mapSetOverhead, ↓Expr.eval_mGet, ↓Expr.eval_mSet, Expr.eval]
  | unit | bool | nat | lt | eqN | not | and | none | anyB => simp [Ty.Fits]
  | nil | mEmpty => simp [Ty.Fits]
  | var v => exact Ty.fits_mono (by omega) _ _ (Env.fits_get ρ v hρ)
  | fst a ih => exact Ty.fits_mono (by omega) _ _ (ih W ρ hρ).1
  | snd a ih => exact Ty.fits_mono (by omega) _ _ (ih W ρ hρ).2
  | inl a ih | inr a ih | some a ih => exact Ty.fits_mono (by omega) _ _ (ih W ρ hρ)
  | op o a ih => exact Ty.fits_mono (by omega) _ _ (hO o _ _ (ih W ρ hρ))
  | pair a b iha ihb =>
    exact ⟨Ty.fits_mono (by omega) _ _ (iha W ρ hρ), Ty.fits_mono (by omega) _ _ (ihb W ρ hρ)⟩
  | letE e b ihe ihb =>
    exact Ty.fits_mono (by omega) _ _ (ihb _ _ ⟨ihe W ρ hρ, Env.fits_mono (by omega) ρ hρ⟩)
  | add a b iha ihb =>
    have h := max_le_max (iha W ρ hρ) (ihb W ρ hρ)
    exact (RAM.bitLength_add_le_max _ _).trans (by omega)
  | mulK k a ih =>
    exact (RAM.bitLength_mul_le k _).trans ((Nat.add_le_add_left (ih W ρ hρ) _).trans (by omega))
  | sub a _ ih | divK _ a ih | modK _ a ih =>
    exact (RAM.bitLength_mono (by simp [Nat.div_le_self, Nat.mod_le])).trans
      (Nat.le_trans (ih W ρ hρ) (by omega))
  | len l ih => exact Ty.fits_mono (by omega) _ _ (Ty.fits_length (ih W ρ hρ))
  | ite c a b _ iha ihb =>
    split
    · exact Ty.fits_mono (by omega) _ _ (iha W ρ hρ)
    · exact Ty.fits_mono (by omega) _ _ (ihb W ρ hρ)
  | caseOpt e n s ihe ihn ihs =>
    rcases h : e.eval OI ρ with _ | x <;> dsimp only
    · exact Ty.fits_mono (by omega) _ _ (ihn W ρ hρ)
    · exact Ty.fits_mono (by omega) _ _ (ihs _ _ ⟨h ▸ ihe W ρ hρ, Env.fits_mono (by omega) ρ hρ⟩)
  | caseSum e l r ihe ihl ihr =>
    rcases h : e.eval OI ρ with x | y <;> dsimp only
    · exact Ty.fits_mono (by omega) _ _ (ihl _ _ ⟨h ▸ ihe W ρ hρ, Env.fits_mono (by omega) ρ hρ⟩)
    · exact Ty.fits_mono (by omega) _ _ (ihr _ _ ⟨h ▸ ihe W ρ hρ, Env.fits_mono (by omega) ρ hρ⟩)
  | cons x l ihx ihl =>
    exact Ty.fits_mono (by omega) _ _ (Ty.fits_cons_succ (ihx W ρ hρ) (ihl W ρ hρ))
  | take K n l _ ih =>
    exact Ty.fits_mono (by omega) _ _ (Ty.fits_of_sublist (List.take_sublist _ _) (ih W ρ hρ))
  | appendL K a b iha ihb =>
    have hlen : RAM.bitLength (min K ((a.eval OI ρ).length + (b.eval OI ρ).length)) ≤ K + 1 :=
      (RAM.bitLength_mono (Nat.min_le_left _ _)).trans (Nat.succ_le_succ (Nat.log_le_self 2 K))
    exact Ty.fits_mono (by omega) _ _ (Ty.fits_take_append K (iha W ρ hρ) (ihb W ρ hρ))
  | findB K l p ih _ =>
    exact Ty.fits_opt_iff.2 fun x hx => Ty.fits_mono (by omega) _ _
      ((ih W ρ hρ).2 x (List.mem_of_mem_take (List.mem_of_find?_eq_some hx)))
  | mapB K l f ihl ihf =>
    rw [List.map_eq_foldr]
    refine Ty.fits_mono (by omega) _ _ (Ty.fits_foldr_take (u := .list _) (W₂ := 1)
      (D := f.cost + 1) K (ihl W ρ hρ) ⟨by simp, nofun⟩ fun x A b hA hx h => ?_)
    have hcost := f.costAt_le_cost OI (.cons x ρ)
    exact Ty.fits_mono (by omega) _ _
      (Ty.fits_cons_succ (ihf A _ ⟨hx, Env.fits_mono (by omega) ρ hρ⟩) h)
  | foldrB K l z f ihl ihz ihf =>
    refine Ty.fits_mono (by omega) _ _ (Ty.fits_foldr_take (D := f.cost + 1) K (ihl W ρ hρ)
      (ihz W ρ hρ) fun x A b hA hx hb => ?_)
    have := f.costAt_le_cost OI (.cons x (.cons b ρ))
    exact Ty.fits_mono (by omega) _ _ (ihf A _ ⟨hx, hb, Env.fits_mono (by omega) ρ hρ⟩)
  | mGet eqE ltE m key _ _ ihm _ =>
    exact Ty.fits_mono (by omega) _ _ (Ty.fits_mapLookup OI eqE
      (fun p hp => ((ihm W ρ hρ).2 p (List.mem_of_mem_take hp)).2) _)
  | mSet eqE ltE m key val _ _ hm hk hv =>
    exact Ty.fits_mono (by omega) _ _ (Ty.fits_mSetVal OI eqE (hm W ρ hρ) (hk W ρ hρ) (hv W ρ hρ))

end Closure

end Cslib.Computability.CostedIR
