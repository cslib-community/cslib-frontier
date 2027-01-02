/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Set.Image
public import Mathlib.Order.BoundedOrder.Basic
public import Mathlib.Order.Lattice
public import Mathlib.Order.ModularLattice

/-!
# Truth-value algebras for paraconsistent many-valued propositional logic

This module defines the truth-value algebra `TruthValue ι` parameterized by an arbitrary index
type `ι` of indeterminate truth values, together with two determinate truth values `det true` and
`det false`.

Under the truth order `det false ≤ indet x ≤ det true` (with distinct indeterminate values
pairwise incomparable), `TruthValue ι` forms a height-2 bounded modular lattice `M_ι` equipped with
an involutive order-reversing De Morgan negation `neg` that swaps `det true` and `det false` and
fixes every indeterminate value. It unifies the classical two-element truth table (`IsEmpty ι`),
Kleene's strong three-valued matrix `K₃` and Priest's Logic of Paradox `LP` (`ι = Unit`)
[Kleene, Section 64][Kleene1952], [Priest, Section III][Priest1979], and the Belnap–Dunn four-valued
truth lattice (`ι = Bool`) [Dunn, Section 3][Dunn1976], while extending uniformly to arbitrary
finite and infinite indeterminate domains. Alongside meet (`conj`) and join (`disj`), the algebra
provides a two-valued equality connective `eqv` and a symmetric biconditional `iff` (which returns
`det true` on equal values, acts as identity at `det true` and negation at `det false`, and returns
`det false` on distinct indeterminate values).

## Main definitions

* `Cslib.Logic.Paraconsistent.TruthValue`: determinate (`det b`) and indeterminate
  (`indet x`) truth values indexed by `ι`.
* `Cslib.Logic.Paraconsistent.TruthValue.neg`, `conj`, `disj`, `eqv`, `iff`: the
  primitive and derived truth-table operations.
* `Cslib.Logic.Paraconsistent.TruthValue.toSum`: equivalence `TruthValue ι ≃ Bool ⊕ ι`.
* `Cslib.Logic.Paraconsistent.TruthValue.map`: functorial action of `f : ι → κ`.
* `Cslib.Logic.Paraconsistent.TruthValue.domain`: truth-value subdomain determined by a
  subset `U : Set ι`.

## Main results

* `BoundedOrder (TruthValue ι)`, `Lattice (TruthValue ι)`, and `IsModularLattice (TruthValue ι)`:
  bounded modular lattice structure with `⊥ = det false`, `⊤ = det true`, `⊓ = conj`, `⊔ = disj`.
* `TruthValue.neg_antitone`, `TruthValue.neg_conj`, `TruthValue.neg_disj`: De Morgan laws.
* `TruthValue.card_eq`: `Fintype.card (TruthValue ι) = Fintype.card ι + 2`.
* `TruthValue.map_mono`, `TruthValue.map_conj_of_injective`, `TruthValue.map_disj_of_injective`,
  `TruthValue.map_eqv_of_injective`, `TruthValue.map_iff_of_injective`: monotonicity of `map` and
  truth-algebra homomorphism laws along injective maps.

## References

* [J. M. Dunn, *Intuitive Semantics for First-Degree Entailments and `Coupled Trees'*,
  Section 3][Dunn1976]
* [S. C. Kleene, *Introduction to Metamathematics*, Section 64][Kleene1952]
* [G. Priest, *The Logic of Paradox*, Section III][Priest1979]
-/

@[expose] public section

universe u v w

namespace Cslib.Logic.Paraconsistent

/-- Truth values of a paraconsistent many-valued propositional logic: two determinate values
(`det true` and `det false`) and a family of indeterminate values indexed by `ι`. -/
inductive TruthValue (ι : Type u) : Type u where
  /-- A determinate Boolean truth value. -/
  | det : Bool → TruthValue ι
  /-- An indeterminate truth value indexed by `ι`. -/
  | indet : ι → TruthValue ι
  deriving DecidableEq, Repr

namespace TruthValue

variable {ι : Type u} {κ : Type v} {μ : Type w}

/-- Return `true` iff a truth value is determinate (`det _`). -/
def isDet : TruthValue ι → Bool
  | .det _ => true
  | .indet _ => false

/-- Return `true` iff a truth value is indeterminate (`indet _`). -/
def isIndet (v : TruthValue ι) : Bool := !v.isDet

@[simp] theorem isDet_det (b : Bool) : (det b : TruthValue ι).isDet = true := rfl
@[simp] theorem isDet_indet (x : ι) : (indet x).isDet = false := rfl
@[simp] theorem isIndet_det (b : Bool) : (det b : TruthValue ι).isIndet = false := rfl
@[simp] theorem isIndet_indet (x : ι) : (indet x).isIndet = true := rfl

theorem isDet_eq_true_iff {v : TruthValue ι} : v.isDet = true ↔ ∃ b, v = det b := by
  cases v with
  | det b => exact ⟨fun _ => ⟨b, rfl⟩, fun _ => rfl⟩
  | indet x => simp

theorem isIndet_eq_true_iff {v : TruthValue ι} : v.isIndet = true ↔ ∃ x, v = indet x := by
  cases v with
  | det b => simp
  | indet x => exact ⟨fun _ => ⟨x, rfl⟩, fun _ => rfl⟩

/-! ### Algebraic operations -/

/-- Paraconsistent negation: swaps `det false` and `det true`, and fixes every indeterminate
truth value. -/
def neg : TruthValue ι → TruthValue ι
  | .det b => .det !b
  | .indet x => .indet x

@[simp] theorem neg_det (b : Bool) : neg (det b : TruthValue ι) = det !b := rfl
@[simp] theorem neg_indet (x : ι) : neg (indet x) = indet x := rfl

@[simp] theorem neg_neg (v : TruthValue ι) : neg (neg v) = v := by
  cases v with
  | det b => simp [neg]
  | indet x => rfl

theorem neg_injective : Function.Injective (neg : TruthValue ι → TruthValue ι) :=
  Function.LeftInverse.injective neg_neg

@[simp] theorem neg_eq_det_iff {v : TruthValue ι} {b : Bool} :
    neg v = det b ↔ v = det !b := by
  cases v with
  | det c => cases b <;> cases c <;> simp
  | indet x => simp

/-- General conjunction (meet in the truth order): idempotent, with identity `det true`,
absorbing element `det false`, and returning `det false` on distinct indeterminate values. -/
def conj [DecidableEq ι] (a b : TruthValue ι) : TruthValue ι :=
  if a = b then a
  else if a = .det true then b
  else if b = .det true then a
  else .det false

/-- General disjunction (join in the truth order), defined via De Morgan duality. -/
def disj [DecidableEq ι] (a b : TruthValue ι) : TruthValue ι :=
  neg (conj (neg a) (neg b))

/-- Determinate equality connective: `det true` if `a = b`, and `det false` otherwise. -/
def eqv [DecidableEq ι] (a b : TruthValue ι) : TruthValue ι :=
  .det (decide (a = b))

/-- Symmetric biconditional connective: `det true` on equal arguments, identity with `det true`,
negation with `det false`, and `det false` on distinct indeterminate values (note that on a
single indeterminate value `indet x`, `iff (indet x) (indet x) = det true`, matching
Łukasiewicz's self-equivalence law rather than `conj (disj (neg a) b) (disj (neg b) a)`). -/
def iff [DecidableEq ι] (a b : TruthValue ι) : TruthValue ι :=
  if a = b then .det true
  else if a = .det true then b
  else if b = .det true then a
  else if a = .det false then neg b
  else if b = .det false then neg a
  else .det false

/-! ### Bounded lattice structure -/

/-- The truth order on `TruthValue ι`: `det false` is least, `det true` is greatest, and
distinct indeterminate values are incomparable. -/
instance : LE (TruthValue ι) :=
  ⟨fun a b => a = b ∨ a = .det false ∨ b = .det true⟩

theorem le_def {a b : TruthValue ι} : a ≤ b ↔ a = b ∨ a = .det false ∨ b = .det true :=
  Iff.rfl

instance [DecidableEq ι] : DecidableLE (TruthValue ι) :=
  fun _ _ => inferInstanceAs (Decidable (_ ∨ _))

instance : PartialOrder (TruthValue ι) where
  le_refl _ := Or.inl rfl
  le_trans a b c hab hbc := by
    rcases hab with rfl | rfl | rfl
    · exact hbc
    · exact Or.inr (Or.inl rfl)
    · rcases hbc with rfl | h | rfl
      · exact Or.inr (Or.inr rfl)
      · cases h
      · exact Or.inr (Or.inr rfl)
  le_antisymm a b hab hba := by
    rcases hab with rfl | rfl | rfl
    · rfl
    · rcases hba with rfl | rfl | h
      · rfl
      · rfl
      · cases h
    · rcases hba with rfl | h | rfl
      · rfl
      · cases h
      · rfl

instance : BoundedOrder (TruthValue ι) where
  top := .det true
  le_top _ := Or.inr (Or.inr rfl)
  bot := .det false
  bot_le _ := Or.inr (Or.inl rfl)

theorem top_eq_det_true : (⊤ : TruthValue ι) = .det true := rfl
theorem bot_eq_det_false : (⊥ : TruthValue ι) = .det false := rfl

/-- Negation reverses the truth order. -/
theorem neg_antitone : Antitone (neg : TruthValue ι → TruthValue ι) := by
  intro a b hab
  rcases hab with rfl | rfl | rfl
  · exact le_rfl
  · exact Or.inr (Or.inr rfl)
  · exact Or.inr (Or.inl rfl)

private theorem le_conj_iff [DecidableEq ι] {a b c : TruthValue ι} :
    a ≤ conj b c ↔ a ≤ b ∧ a ≤ c := by
  unfold conj
  split_ifs with h hb hc
  · simp [h]
  · simp [hb, ← top_eq_det_true]
  · simp [hc, ← top_eq_det_true]
  · refine ⟨fun ha => ⟨ha.trans bot_le, ha.trans bot_le⟩, ?_⟩
    rintro ⟨rfl | rfl | he, ha⟩
    · rcases ha with he | he | he
      · exact (h he).elim
      · exact he.le
      · exact (hc he).elim
    · exact le_rfl
    · exact (hb he).elim

private theorem neg_le_iff {a b : TruthValue ι} : neg a ≤ b ↔ neg b ≤ a :=
  ⟨fun h => (neg_antitone h).trans_eq (neg_neg a),
    fun h => (neg_antitone h).trans_eq (neg_neg b)⟩

instance [DecidableEq ι] : Lattice (TruthValue ι) where
  inf := conj
  sup := disj
  inf_le_left _ _ := by exact (le_conj_iff.mp le_rfl).1
  inf_le_right _ _ := by exact (le_conj_iff.mp le_rfl).2
  le_inf _ _ _ hab hac := by exact le_conj_iff.mpr ⟨hab, hac⟩
  le_sup_left a b := by
    exact (neg_neg a).symm.le.trans (neg_antitone (le_conj_iff.mp le_rfl).1)
  le_sup_right a b := by
    exact (neg_neg b).symm.le.trans (neg_antitone (le_conj_iff.mp le_rfl).2)
  sup_le _ _ _ hac hbc := by
    exact neg_le_iff.mpr (le_conj_iff.mpr ⟨neg_antitone hac, neg_antitone hbc⟩)

theorem inf_eq_conj [DecidableEq ι] (a b : TruthValue ι) : a ⊓ b = conj a b := rfl
theorem sup_eq_disj [DecidableEq ι] (a b : TruthValue ι) : a ⊔ b = disj a b := rfl

section Operations

variable [DecidableEq ι]

@[simp] theorem conj_self (a : TruthValue ι) : conj a a = a :=
  inf_idem a

@[simp] theorem true_conj (a : TruthValue ι) : conj (det true) a = a := by
  rcases a with (_ | _) | _ <;> rfl

@[simp] theorem conj_true (a : TruthValue ι) : conj a (det true) = a := by
  rcases a with (_ | _) | _ <;> rfl

@[simp] theorem false_conj (a : TruthValue ι) : conj (det false) a = det false := by
  rcases a with (_ | _) | _ <;> rfl

@[simp] theorem conj_false (a : TruthValue ι) : conj a (det false) = det false := by
  rcases a with (_ | _) | _ <;> rfl

theorem conj_comm (a b : TruthValue ι) : conj a b = conj b a :=
  inf_comm a b

theorem conj_assoc (a b c : TruthValue ι) : conj (conj a b) c = conj a (conj b c) :=
  inf_assoc a b c

@[simp] theorem conj_eq_true_iff {a b : TruthValue ι} :
    conj a b = det true ↔ a = det true ∧ b = det true :=
  inf_eq_top_iff

theorem disj_eq_ite (a b : TruthValue ι) :
    disj a b =
      if a = b then a
      else if a = .det false then b
      else if b = .det false then a
      else .det true := by
  simp [disj, conj, neg_injective.eq_iff, apply_ite neg]

@[simp] theorem disj_self (a : TruthValue ι) : disj a a = a :=
  sup_idem a

@[simp] theorem false_disj (a : TruthValue ι) : disj (det false) a = a := by
  simp [disj]

@[simp] theorem disj_false (a : TruthValue ι) : disj a (det false) = a := by
  simp [disj]

@[simp] theorem true_disj (a : TruthValue ι) : disj (det true) a = det true := by
  simp [disj]

@[simp] theorem disj_true (a : TruthValue ι) : disj a (det true) = det true := by
  simp [disj]

theorem disj_comm (a b : TruthValue ι) : disj a b = disj b a :=
  sup_comm a b

theorem disj_assoc (a b c : TruthValue ι) : disj (disj a b) c = disj a (disj b c) :=
  sup_assoc a b c

@[simp] theorem disj_eq_false_iff {a b : TruthValue ι} :
    disj a b = det false ↔ a = det false ∧ b = det false := by
  simp [disj]

/-- De Morgan law for conjunction. -/
theorem neg_conj (a b : TruthValue ι) : neg (conj a b) = disj (neg a) (neg b) := by
  simp [disj]

/-- De Morgan law for disjunction. -/
theorem neg_disj (a b : TruthValue ι) : neg (disj a b) = conj (neg a) (neg b) := by
  simp [disj]

@[simp] theorem eqv_self (a : TruthValue ι) : eqv a a = det true := by
  simp [eqv]

theorem eqv_comm (a b : TruthValue ι) : eqv a b = eqv b a := by
  simp [eqv, eq_comm]

@[simp] theorem isDet_eqv (a b : TruthValue ι) : (eqv a b).isDet = true := rfl

@[simp] theorem eqv_eq_true_iff {a b : TruthValue ι} : eqv a b = det true ↔ a = b := by
  simp [eqv]

@[simp] theorem iff_self (a : TruthValue ι) : iff a a = det true := by
  simp [iff]

@[simp] theorem true_iff (a : TruthValue ι) : iff (det true) a = a := by
  rcases a with (_ | _) | _ <;> rfl

@[simp] theorem iff_true (a : TruthValue ι) : iff a (det true) = a := by
  rcases a with (_ | _) | _ <;> rfl

@[simp] theorem false_iff (a : TruthValue ι) : iff (det false) a = neg a := by
  rcases a with (_ | _) | _ <;> rfl

@[simp] theorem iff_false (a : TruthValue ι) : iff a (det false) = neg a := by
  rcases a with (_ | _) | _ <;> rfl

theorem iff_comm (a b : TruthValue ι) : iff a b = iff b a := by
  rcases a with (_ | _) | x
  · exact (false_iff _).trans (iff_false _).symm
  · exact (true_iff _).trans (iff_true _).symm
  · rcases b with (_ | _) | y
    · rfl
    · rfl
    · simp [iff, eq_comm]

/-! ### Embedding of `Bool` -/

@[simp] theorem conj_det (a b : Bool) :
    conj (det a : TruthValue ι) (det b) = det (a && b) := by
  cases a <;> cases b <;> simp

@[simp] theorem disj_det (a b : Bool) :
    disj (det a : TruthValue ι) (det b) = det (a || b) := by
  cases a <;> cases b <;> simp

@[simp] theorem eqv_det (a b : Bool) :
    eqv (det a : TruthValue ι) (det b) = det (a == b) := by
  cases a <;> cases b <;> simp [eqv]

@[simp] theorem iff_det (a b : Bool) :
    iff (det a : TruthValue ι) (det b) = det (a == b) := by
  cases a <;> cases b <;> simp

end Operations

/-- The height-2 flat lattice `TruthValue ι` is modular for every index type `ι`. -/
instance [DecidableEq ι] : IsModularLattice (TruthValue ι) where
  sup_inf_le_assoc_of_le := by
    intro x y z hxz
    rcases hxz with rfl | rfl | rfl
    · exact inf_le_right.trans le_sup_left
    · simp [← bot_eq_det_false]
    · simp [← top_eq_det_true]

/-! ### Equivalence with `Bool ⊕ ι` and finiteness -/

/-- `TruthValue ι` is equivalent to `Bool ⊕ ι`. -/
def toSum : TruthValue ι ≃ Bool ⊕ ι where
  toFun
    | .det b => Sum.inl b
    | .indet x => Sum.inr x
  invFun
    | Sum.inl b => .det b
    | Sum.inr x => .indet x
  left_inv v := by cases v <;> rfl
  right_inv s := by cases s <;> rfl

/-- When the indeterminate index type is empty, `TruthValue Empty` is equivalent to `Bool`. -/
def equivBoolOfIsEmpty [IsEmpty ι] : TruthValue ι ≃ Bool where
  toFun
    | .det b => b
    | .indet x => isEmptyElim x
  invFun b := .det b
  left_inv v := by
    cases v with
    | det b => rfl
    | indet x => exact isEmptyElim x
  right_inv _ := rfl

instance [Fintype ι] : Fintype (TruthValue ι) :=
  Fintype.ofEquiv (Bool ⊕ ι) toSum.symm

/-- A finite index type of cardinality `n` yields `n + 2` truth values. -/
theorem card_eq [Fintype ι] : Fintype.card (TruthValue ι) = Fintype.card ι + 2 := by
  rw [Fintype.card_congr toSum, Fintype.card_sum, Fintype.card_bool, Nat.add_comm]

/-! ### Functoriality along maps of indeterminate values -/

/-- Map the indeterminate index type along `f : ι → κ`, fixing determinate values. -/
def map (f : ι → κ) : TruthValue ι → TruthValue κ
  | .det b => .det b
  | .indet x => .indet (f x)

@[simp] theorem map_det (f : ι → κ) (b : Bool) : map f (det b) = det b := rfl
@[simp] theorem map_indet (f : ι → κ) (x : ι) : map f (indet x) = indet (f x) := rfl

@[simp] theorem map_id (v : TruthValue ι) : map id v = v := by
  cases v <;> rfl

theorem map_comp (g : κ → μ) (f : ι → κ) (v : TruthValue ι) :
    map (g ∘ f) v = map g (map f v) := by
  cases v <;> rfl

@[simp] theorem map_eq_det_iff (f : ι → κ) {v : TruthValue ι} {b : Bool} :
    map f v = det b ↔ v = det b := by
  cases v <;> simp

@[simp] theorem isDet_map (f : ι → κ) (v : TruthValue ι) : (map f v).isDet = v.isDet := by
  cases v <;> rfl

@[simp] theorem isIndet_map (f : ι → κ) (v : TruthValue ι) : (map f v).isIndet = v.isIndet := by
  cases v <;> rfl

/-- `map f` is monotone with respect to the truth order for every `f : ι → κ`. -/
theorem map_mono (f : ι → κ) : Monotone (map f) := by
  intro a b hab
  rcases hab with rfl | rfl | rfl
  · exact le_rfl
  · exact bot_le
  · exact le_top

/-- `map f` always commutes with negation. -/
theorem map_neg (f : ι → κ) (v : TruthValue ι) : map f (neg v) = neg (map f v) := by
  cases v <;> rfl

/-- If `f` is injective, then `map f` is injective. -/
theorem map_injective {f : ι → κ} (hf : Function.Injective f) :
    Function.Injective (map f) := by
  intro a b h
  cases a <;> cases b
  · simpa using h
  · cases h
  · cases h
  · simp only [map_indet, indet.injEq] at h ⊢
    exact hf h

/-- Injective maps preserve conjunction. -/
theorem map_conj_of_injective [DecidableEq ι] [DecidableEq κ] {f : ι → κ}
    (hf : Function.Injective f) (a b : TruthValue ι) :
    map f (conj a b) = conj (map f a) (map f b) := by
  simp only [conj, apply_ite (map f), (map_injective hf).eq_iff, map_eq_det_iff, map_det]

/-- Injective maps preserve disjunction. -/
theorem map_disj_of_injective [DecidableEq ι] [DecidableEq κ] {f : ι → κ}
    (hf : Function.Injective f) (a b : TruthValue ι) :
    map f (disj a b) = disj (map f a) (map f b) := by
  simp only [disj, map_neg, map_conj_of_injective hf]

/-- Injective maps preserve determinate equality. -/
theorem map_eqv_of_injective [DecidableEq ι] [DecidableEq κ] {f : ι → κ}
    (hf : Function.Injective f) (a b : TruthValue ι) :
    map f (eqv a b) = eqv (map f a) (map f b) := by
  have hinj := map_injective hf
  simp [eqv, hinj.eq_iff]

/-- Injective maps preserve the general biconditional. -/
theorem map_iff_of_injective [DecidableEq ι] [DecidableEq κ] {f : ι → κ}
    (hf : Function.Injective f) (a b : TruthValue ι) :
    map f (iff a b) = iff (map f a) (map f b) := by
  simp only [iff, apply_ite (map f), (map_injective hf).eq_iff, map_eq_det_iff, map_det, map_neg]

/-! ### Restricted subdomains -/

/-- The truth-value subdomain `{det true, det false} ∪ indet '' U` determined by `U : Set ι`. -/
def domain (U : Set ι) : Set (TruthValue ι) :=
  {det true, det false} ∪ indet '' U

@[simp] theorem det_mem_domain (U : Set ι) (b : Bool) : det b ∈ domain U := by
  cases b <;> simp [domain]

@[simp] theorem indet_mem_domain_iff (U : Set ι) (x : ι) : indet x ∈ domain U ↔ x ∈ U := by
  simp [domain]

/-- Membership in `domain U` is equivalent to lying in the range of `map Subtype.val`. -/
theorem mem_domain_iff_exists_map (U : Set ι) (v : TruthValue ι) :
    v ∈ domain U ↔ ∃ w : TruthValue U, map Subtype.val w = v := by
  cases v with
  | det b =>
    exact ⟨fun _ => ⟨det b, rfl⟩, fun _ => det_mem_domain U b⟩
  | indet x =>
    constructor
    · intro hx
      exact ⟨indet ⟨x, (indet_mem_domain_iff U x).mp hx⟩, rfl⟩
    · rintro ⟨w, hw⟩
      cases w with
      | det b => cases hw
      | indet y =>
        simp only [map_indet, indet.injEq] at hw
        rw [← hw]
        exact (indet_mem_domain_iff U y.val).mpr y.property

theorem neg_mem_domain {U : Set ι} {v : TruthValue ι} (hv : v ∈ domain U) :
    neg v ∈ domain U := by
  cases v with
  | det b => exact det_mem_domain U !b
  | indet x => exact hv

theorem conj_mem_domain [DecidableEq ι] {U : Set ι} {a b : TruthValue ι}
    (ha : a ∈ domain U) (hb : b ∈ domain U) : conj a b ∈ domain U := by
  simp [conj, ite_mem, ha, hb]

theorem disj_mem_domain [DecidableEq ι] {U : Set ι} {a b : TruthValue ι}
    (ha : a ∈ domain U) (hb : b ∈ domain U) : disj a b ∈ domain U :=
  neg_mem_domain (conj_mem_domain (neg_mem_domain ha) (neg_mem_domain hb))

theorem eqv_mem_domain [DecidableEq ι] {U : Set ι} (a b : TruthValue ι) :
    eqv a b ∈ domain U :=
  det_mem_domain U _

theorem iff_mem_domain [DecidableEq ι] {U : Set ι} {a b : TruthValue ι}
    (ha : a ∈ domain U) (hb : b ∈ domain U) : iff a b ∈ domain U := by
  simp [iff, ite_mem, ha, hb, neg_mem_domain ha, neg_mem_domain hb]

end TruthValue

end Cslib.Logic.Paraconsistent
