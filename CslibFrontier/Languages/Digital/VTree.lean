/-
Copyright (c) 2027 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init

/-!
# Complete binary trees of values, for kernel reduction

A complete binary tree (`Cslib.Digital.VTree`) stores values indexed by natural-number addresses,
least significant bit first: address `a` of `node t₀ t₁` is looked up in `t₀` when `a` is even and
in `t₁` when `a` is odd, at address `a / 2`. Reading (`Cslib.Digital.VTree.get`) and writing
(`Cslib.Digital.VTree.set`) are defined with `VTree.rec` rather than pattern matching so that the
kernel reduces lookups and updates quickly under `decide +kernel`; they are therefore
`noncomputable`.

## Main definitions

* `Cslib.Digital.VTree`: a binary tree of values indexed least significant bit first.
* `Cslib.Digital.VTree.get`, `Cslib.Digital.VTree.set`: recursor-based lookup and update.
* `Cslib.Digital.VTree.full`: the complete tree of depth `d` holding a constant value.
* `Cslib.Digital.VTree.Complete`: completeness predicate at depth `d`.

## Main results

* `Cslib.Digital.VTree.get_full`, `Cslib.Digital.VTree.complete_full`,
  `Cslib.Digital.VTree.complete_set`: lookup and completeness preservation.
* `Cslib.Digital.VTree.get_set`: reading after writing at addresses below `2 ^ d`.
-/

@[expose] public section

namespace Cslib.Digital

/-- **A complete binary tree of values**, addressed least significant bit first: the value at
address `a` of `node t₀ t₁` is in `t₀` if `a` is even and in `t₁` if it is odd, at address
`a / 2`. -/
inductive VTree (α : Type*) where
  /-- A value. -/
  | leaf (v : α)
  /-- The even and the odd addresses. -/
  | node (t₀ t₁ : VTree α)

namespace VTree

variable {α : Type*}

/-- The value at address `a`. -/
noncomputable def get (t : VTree α) : ℕ → α :=
  VTree.rec (motive := fun _ => ℕ → α) (fun v _ => v)
    (fun _ _ g₀ g₁ a => cond (Nat.beq (a &&& 1) 0) (g₀ (a >>> 1)) (g₁ (a >>> 1))) t

/-- The tree with the value `v` at address `a`. -/
noncomputable def set (t : VTree α) : ℕ → α → VTree α :=
  VTree.rec (motive := fun _ => ℕ → α → VTree α) (fun _ _ v => leaf v)
    (fun t₀ t₁ s₀ s₁ a v =>
      cond (Nat.beq (a &&& 1) 0) (node (s₀ (a >>> 1) v) t₁) (node t₀ (s₁ (a >>> 1) v))) t

/-- The complete tree of depth `d` holding `v` everywhere. -/
def full (v : α) : ℕ → VTree α
  | 0 => leaf v
  | d + 1 => node (full v d) (full v d)

/-- The tree is complete of depth `d`. -/
def Complete : ℕ → VTree α → Prop
  | 0, leaf _ => True
  | d + 1, node t₀ t₁ => Complete d t₀ ∧ Complete d t₁
  | _, _ => False

/-- Looking up any address in a leaf returns its stored value. -/
@[simp] theorem get_leaf (v : α) (a : ℕ) : (leaf v).get a = v := rfl

/-- Updating any address in a leaf replaces its stored value. -/
@[simp] theorem set_leaf (w : α) (a : ℕ) (v : α) : (leaf w).set a v = leaf v := rfl

/-- Lookup at a node dispatches on the least significant bit of the address. -/
theorem get_node (t₀ t₁ : VTree α) (a : ℕ) :
    (node t₀ t₁).get a = if a % 2 = 0 then t₀.get (a / 2) else t₁.get (a / 2) := by
  change cond (Nat.beq (a &&& 1) 0) (t₀.get (a >>> 1)) (t₁.get (a >>> 1)) = _
  rw [Nat.and_one_is_mod, Nat.shiftRight_succ, Nat.shiftRight_zero]
  by_cases h : a % 2 = 0 <;> simp [h]

/-- Update at a node dispatches on the least significant bit of the address. -/
theorem set_node (t₀ t₁ : VTree α) (a : ℕ) (v : α) :
    (node t₀ t₁).set a v =
      if a % 2 = 0 then node (t₀.set (a / 2) v) t₁ else node t₀ (t₁.set (a / 2) v) := by
  change cond (Nat.beq (a &&& 1) 0) (node (t₀.set (a >>> 1) v) t₁)
    (node t₀ (t₁.set (a >>> 1) v)) = _
  rw [Nat.and_one_is_mod, Nat.shiftRight_succ, Nat.shiftRight_zero]
  by_cases h : a % 2 = 0 <;> simp [h]

/-- Looking up any address in a constant complete tree returns its fill value. -/
theorem get_full (v : α) : ∀ (d a : ℕ), (full v d).get a = v
  | 0, _ => rfl
  | d + 1, a => by rw [full, get_node]; split_ifs <;> exact get_full v d _

/-- A constant complete tree of depth `d` is complete of depth `d`. -/
theorem complete_full (v : α) : ∀ d, Complete d (full v d)
  | 0 => trivial
  | d + 1 => ⟨complete_full v d, complete_full v d⟩

/-- Updating an address preserves completeness at depth `d`. -/
theorem complete_set : ∀ (d : ℕ) (t : VTree α) (a : ℕ) (v : α), Complete d t →
    Complete d (t.set a v)
  | 0, leaf _, _, _, _ => trivial
  | d + 1, node t₀ t₁, a, v, ⟨h₀, h₁⟩ => by
    rw [set_node]
    split_ifs
    · exact ⟨complete_set d t₀ _ _ h₀, h₁⟩
    · exact ⟨h₀, complete_set d t₁ _ _ h₁⟩

/-- **Reading after writing**, at addresses below `2 ^ d` of a complete tree of depth `d`. -/
theorem get_set : ∀ (d : ℕ) (t : VTree α) (a b : ℕ) (v : α), Complete d t → a < 2 ^ d →
    b < 2 ^ d → (t.set a v).get b = if a = b then v else t.get b
  | 0, leaf _, a, b, v, _, ha, hb => by
    have : a = b := by omega
    simp only [this, get_leaf, set_leaf, ↓reduceIte]
  | d + 1, node t₀ t₁, a, b, v, ⟨h₀, h₁⟩, ha, hb => by
    have ha' : a / 2 < 2 ^ d := by rw [Nat.pow_succ] at ha; omega
    have hb' : b / 2 < 2 ^ d := by rw [Nat.pow_succ] at hb; omega
    rw [set_node]
    by_cases hpa : a % 2 = 0 <;> by_cases hpb : b % 2 = 0 <;>
      simp only [hpa, hpb, ↓reduceIte, get_node, get_set d _ _ _ _ h₀ ha' hb',
        get_set d _ _ _ _ h₁ ha' hb'] <;>
      first
      | (by_cases hab : a = b
         · subst hab; simp only [↓reduceIte]
         · have : a / 2 ≠ b / 2 := by omega
           simp only [hab, this, ↓reduceIte])
      | (have : a ≠ b := by omega
         simp only [this, ↓reduceIte])

end VTree

end Cslib.Digital
