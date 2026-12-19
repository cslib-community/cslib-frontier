/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Digital.AnfPoly
public import CslibFrontier.Languages.Digital.Fault
import Mathlib.Data.List.GetD

/-!
# Symbolic evaluation of netlist cones in algebraic normal form

A Boolean function in **algebraic normal form** (ANF) is a sum over `GF(2)` of monomials, each
monomial a product of variables. Here the variables are numbers, a monomial
(`Cslib.Digital.Anf.Mono`) is a list of variables and a polynomial (`Cslib.Digital.Anf.Poly`) a
list of monomials; the value of a polynomial under an assignment `ρ : ℕ → Bool` is
`Cslib.Digital.Anf.Poly.eval`. The operations `Cslib.Digital.Anf.pxor`, `Cslib.Digital.Anf.pmul`
and `Cslib.Digital.Anf.pnot` keep a polynomial whose monomials are strictly increasing lists,
in strictly increasing lexicographic order, in that normal form, so that two such polynomials
of the same function are equal lists and a kernel reduction can compare them; the soundness
lemmas (`Cslib.Digital.Anf.eval_pxor`, `Cslib.Digital.Anf.eval_pmul`) do not depend on the normal
form. `Cslib.Digital.Anf.subst` substitutes polynomials for variables
(`Cslib.Digital.Anf.eval_subst`). These are in `CslibFrontier.Languages.Digital.AnfPoly`.

**Cones of a netlist** (`Cslib.Digital.Netlist.passA`). One pass over the gates of a netlist
computes, for the gates marked by an action list, a polynomial whose variables are signal
numbers: an operand that is a gate already passed and stored gives its polynomial, the previous
gate gives its polynomial directly, and any other operand is a variable, unless the tree the pass
starts from holds a polynomial for it (a constant for a control signal of a known value, or a
known function of other signals). The values of the variables are the signals of one cycle,
possibly faulty (`Cslib.Digital.Netlist.faultySignals`), so a variable is always sound; a gate's
polynomial is sound when no fault touches the gates passed and the starting trees are sound
(`Cslib.Digital.Netlist.passA_sound`). Faults before the pass are allowed: they are in the values
of the variables. A **cut** gate's polynomial, with the cut gates before it substituted
(`Cslib.Digital.Anf.subst`), is stored apart, and the gates after it read it as a
variable: a cut keeps polynomials small where a gate-level expansion would not be, at the product
of two large intermediate polynomials that cancel later.

**Bit vectors** (`Cslib.Digital.Anf.BV`): lists of polynomials, least significant bit first,
denote numbers (`Cslib.Digital.Anf.BV.val`); `Cslib.Digital.Anf.bxor`, `Cslib.Digital.Anf.slice`,
`Cslib.Digital.Anf.fit`, `Cslib.Digital.Anf.constBV` and tables of small functions
(`Cslib.Digital.Anf.tab`, `Cslib.Digital.Anf.val_tab`) compute with them.

The polynomials are kept in a complete binary tree (`Cslib.Digital.Anf.VTree`) addressed by the
bits of the signal number; reading and writing are defined with the recursor, for kernel
reduction.

## Main results

* `Cslib.Digital.Anf.eval_pxor`, `Cslib.Digital.Anf.eval_pmul`, `Cslib.Digital.Anf.eval_subst`.
* `Cslib.Digital.Anf.val_bxor`, `Cslib.Digital.Anf.val_slice`, `Cslib.Digital.Anf.val_tab`.
* `Cslib.Digital.Netlist.getD_faultySignals_gate`: a gate's value in one faulty cycle.
* `Cslib.Digital.Netlist.passA_sound`: the polynomials of a pass are the signals' values.
-/

@[expose] public section

namespace Cslib.Digital.Anf

/-! ### Complete binary trees of values -/

/-- **A complete binary tree of values**, addressed least significant bit first: the value at
address `a` of `node t₀ t₁` is in `t₀` if `a` is even and in `t₁` if it is odd, at address
`a / 2`. -/
inductive VTree (α : Type) where
  /-- A value. -/
  | leaf (v : α)
  /-- The even and the odd addresses. -/
  | node (t₀ t₁ : VTree α)

namespace VTree

variable {α : Type}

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

@[simp] theorem get_leaf (v : α) (a : ℕ) : (leaf v).get a = v := rfl

@[simp] theorem set_leaf (w : α) (a : ℕ) (v : α) : (leaf w).set a v = leaf v := rfl

theorem get_node (t₀ t₁ : VTree α) (a : ℕ) :
    (node t₀ t₁).get a = if a % 2 = 0 then t₀.get (a / 2) else t₁.get (a / 2) := by
  change cond (Nat.beq (a &&& 1) 0) (t₀.get (a >>> 1)) (t₁.get (a >>> 1)) = _
  rw [Nat.and_one_is_mod, Nat.shiftRight_one]
  by_cases h : a % 2 = 0 <;> simp [h]

theorem set_node (t₀ t₁ : VTree α) (a : ℕ) (v : α) :
    (node t₀ t₁).set a v =
      if a % 2 = 0 then node (t₀.set (a / 2) v) t₁ else node t₀ (t₁.set (a / 2) v) := by
  change cond (Nat.beq (a &&& 1) 0) (node (t₀.set (a >>> 1) v) t₁)
    (node t₀ (t₁.set (a >>> 1) v)) = _
  rw [Nat.and_one_is_mod, Nat.shiftRight_one]
  by_cases h : a % 2 = 0 <;> simp [h]

theorem get_full (v : α) : ∀ (d a : ℕ), (full v d).get a = v
  | 0, _ => rfl
  | d + 1, a => by rw [full, get_node]; split_ifs <;> exact get_full v d _

theorem complete_full (v : α) : ∀ d, Complete d (full v d)
  | 0 => trivial
  | d + 1 => ⟨complete_full v d, complete_full v d⟩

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
    have : a = b := by simp at ha hb; omega
    simp [this]
  | d + 1, node t₀ t₁, a, b, v, ⟨h₀, h₁⟩, ha, hb => by
    have ha' : a / 2 < 2 ^ d := by rw [pow_succ] at ha; omega
    have hb' : b / 2 < 2 ^ d := by rw [pow_succ] at hb; omega
    rw [set_node]
    by_cases hpa : a % 2 = 0 <;> by_cases hpb : b % 2 = 0 <;>
      simp only [hpa, hpb, ↓reduceIte, get_node, get_set d _ _ _ _ h₀ ha' hb',
        get_set d _ _ _ _ h₁ ha' hb'] <;>
      first
      | (by_cases hab : a = b
         · subst hab; simp
         · have : a / 2 ≠ b / 2 := by omega
           simp [hab, this])
      | (have : a ≠ b := by omega
         simp [this])

end VTree

/-- The polynomial stored at `v` in a tree of depth `d`, or the variable `v`. -/
noncomputable def lookupP (d : ℕ) (T : VTree (Option Poly)) (v : ℕ) : Poly :=
  cond (Nat.blt v (2 ^ d)) ((T.get v).getD (var v)) (var v)

/-- A tree of depth `d` **holds sound polynomials** for the assignment `ρ`. -/
def Sound (d : ℕ) (ρ : ℕ → Bool) (T : VTree (Option Poly)) : Prop :=
  VTree.Complete d T ∧ ∀ v < 2 ^ d, ∀ p, T.get v = some p → Poly.eval ρ p = ρ v

theorem sound_full (d : ℕ) (ρ : ℕ → Bool) : Sound d ρ (VTree.full none d) :=
  ⟨VTree.complete_full _ d, fun v _ p h => by simp [VTree.get_full] at h⟩

theorem Sound.set {d : ℕ} {ρ : ℕ → Bool} {T : VTree (Option Poly)} (h : Sound d ρ T) {w : ℕ}
    (hw : w < 2 ^ d) {p : Poly} (hp : Poly.eval ρ p = ρ w) : Sound d ρ (T.set w (some p)) := by
  refine ⟨VTree.complete_set d T w _ h.1, fun v hv q hq => ?_⟩
  rw [VTree.get_set d T w v _ h.1 hw hv] at hq
  split_ifs at hq with hwv
  · cases hq; rw [← hwv]; exact hp
  · exact h.2 v hv q hq

theorem eval_lookupP {d : ℕ} {ρ : ℕ → Bool} {T : VTree (Option Poly)} (h : Sound d ρ T) (v : ℕ) :
    Poly.eval ρ (lookupP d T v) = ρ v := by
  unfold lookupP
  cases hb : Nat.blt v (2 ^ d)
  · simp
  · have hv : v < 2 ^ d := (by simpa [Nat.blt_eq] using hb)
    simp only [Bool.cond_true]
    rcases hg : T.get v with _ | p
    · simp
    · exact h.2 v hv p hg


/-! ### Bit vectors of polynomials -/

/-- **A bit vector of polynomials**, least significant bit first: a symbolic natural number. -/
abbrev BV := List Poly

/-- The number a bit vector of polynomials denotes. -/
def BV.val (ρ : ℕ → Bool) (v : BV) : ℕ := v.foldr (fun p n => (Poly.eval ρ p).toNat + 2 * n) 0

@[simp] theorem BV.val_nil (ρ : ℕ → Bool) : BV.val ρ [] = 0 := rfl

@[simp] theorem BV.val_cons (ρ : ℕ → Bool) (p : Poly) (v : BV) :
    BV.val ρ (p :: v) = (Poly.eval ρ p).toNat + 2 * BV.val ρ v := rfl

theorem BV.testBit_val (ρ : ℕ → Bool) : ∀ (v : BV) (i : ℕ),
    (BV.val ρ v).testBit i = Poly.eval ρ (v.getD i zero)
  | [], i => by simp
  | p :: v, 0 => by
    simp only [BV.val_cons, List.getD_cons_zero, Nat.testBit_zero]
    cases Poly.eval ρ p <;> simp [Nat.add_mod]
  | p :: v, i + 1 => by
    have h2 : ((Poly.eval ρ p).toNat + 2 * BV.val ρ v) / 2 = BV.val ρ v := by
      cases Poly.eval ρ p <;> simp; omega
    rw [BV.val_cons, Nat.testBit_succ, h2, BV.testBit_val ρ v i]
    rfl

theorem BV.val_lt (ρ : ℕ → Bool) : ∀ v : BV, BV.val ρ v < 2 ^ v.length
  | [] => by simp
  | p :: v => by
    have := BV.val_lt ρ v
    rw [BV.val_cons, List.length_cons, pow_succ]
    cases Poly.eval ρ p <;> simp <;> omega

/-- Two bit vectors with the same bits in every position denote the same number. -/
theorem BV.val_eq_of_getD {ρ ρ' : ℕ → Bool} {v w : BV}
    (h : ∀ i, Poly.eval ρ (v.getD i zero) = Poly.eval ρ' (w.getD i zero)) :
    BV.val ρ v = BV.val ρ' w :=
  Nat.eq_of_testBit_eq fun i => by rw [BV.testBit_val, BV.testBit_val, h]

/-- The value depends only on the bits' values. -/
theorem BV.val_congr {ρ ρ' : ℕ → Bool} {v w : BV} (h : v.map (Poly.eval ρ) = w.map (Poly.eval ρ')) :
    BV.val ρ v = BV.val ρ' w := by
  induction v generalizing w with
  | nil => cases w <;> simp_all
  | cons p v ih =>
    cases w with
    | nil => simp at h
    | cons q w =>
      simp only [List.map_cons, List.cons.injEq] at h
      rw [BV.val_cons, BV.val_cons, h.1, ih h.2]

/-- Bitwise sum. -/
def bxor : BV → BV → BV
  | [], w => w
  | v, [] => v
  | p :: v, q :: w => pxor p q :: bxor v w

theorem getD_bxor (ρ : ℕ → Bool) : ∀ (v w : BV) (i : ℕ),
    Poly.eval ρ ((bxor v w).getD i zero) =
      (Poly.eval ρ (v.getD i zero) ^^ Poly.eval ρ (w.getD i zero))
  | [], w, i => by simp [bxor]
  | _ :: _, [], i => by simp [bxor]
  | p :: v, q :: w, 0 => by simp [bxor]
  | p :: v, q :: w, i + 1 => by
    simp only [bxor, List.getD_cons_succ]
    exact getD_bxor ρ v w i

@[simp] theorem val_bxor (ρ : ℕ → Bool) (v w : BV) :
    BV.val ρ (bxor v w) = BV.val ρ v ^^^ BV.val ρ w :=
  Nat.eq_of_testBit_eq fun i => by
    rw [Nat.testBit_xor, BV.testBit_val, BV.testBit_val, BV.testBit_val, getD_bxor]

/-- The low `w` bits, padded with zeros. -/
def fit (w : ℕ) (v : BV) : BV := (v ++ List.replicate w zero).take w

@[simp] theorem length_fit (w : ℕ) (v : BV) : (fit w v).length = w := by
  simp [fit]

@[simp] theorem val_fit (ρ : ℕ → Bool) (w : ℕ) (v : BV) :
    BV.val ρ (fit w v) = BV.val ρ v % 2 ^ w :=
  Nat.eq_of_testBit_eq fun i => by
    rw [Nat.testBit_mod_two_pow, BV.testBit_val, BV.testBit_val, fit]
    by_cases hi : i < w
    · simp only [hi, decide_true, Bool.true_and]
      rw [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hi, ← List.getD_eq_getElem?_getD]
      rcases Nat.lt_or_ge i v.length with h | h
      · rw [List.getD_append _ _ _ _ h]
      · rw [List.getD_append_right _ _ _ _ h, List.getD_eq_default _ _ h]
        have : (List.replicate w zero).getD (i - v.length) zero = zero := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]; split <;> rfl
        rw [this]
    · simp only [hi, decide_false, Bool.false_and]
      rw [List.getD_eq_default _ _ (by simp; omega)]
      rfl

/-- Bits `lo` to `lo + w - 1`. -/
def slice (lo w : ℕ) (v : BV) : BV := fit w (v.drop lo)

@[simp] theorem val_drop (ρ : ℕ → Bool) (lo : ℕ) (v : BV) :
    BV.val ρ (v.drop lo) = BV.val ρ v >>> lo :=
  Nat.eq_of_testBit_eq fun i => by
    rw [Nat.testBit_shiftRight, BV.testBit_val, BV.testBit_val, List.getD_eq_getElem?_getD,
      List.getElem?_drop, ← List.getD_eq_getElem?_getD]

@[simp] theorem val_slice (ρ : ℕ → Bool) (lo w : ℕ) (v : BV) :
    BV.val ρ (slice lo w v) = (BV.val ρ v >>> lo) % 2 ^ w := by
  simp [slice]

@[simp] theorem val_append (ρ : ℕ → Bool) (v w : BV) :
    BV.val ρ (v ++ w) = BV.val ρ v + 2 ^ v.length * BV.val ρ w := by
  induction v with
  | nil => simp
  | cons p v ih =>
    rw [List.cons_append, BV.val_cons, BV.val_cons, ih, List.length_cons, pow_succ]
    ring

/-- The bits of a number, as constants. -/
def constBV (x : ℕ) : BV := (List.range (Nat.log2 x + 1)).map fun i => cond (x.testBit i) one zero

@[simp] theorem val_constBV (ρ : ℕ → Bool) (x : ℕ) : BV.val ρ (constBV x) = x :=
  Nat.eq_of_testBit_eq fun i => by
    rw [BV.testBit_val, constBV]
    rcases Nat.lt_or_ge i (Nat.log2 x + 1) with h | h
    · rw [List.getD_eq_getElem _ _ (by simpa using h), List.getElem_map, List.getElem_range]
      cases x.testBit i <;> simp
    · rw [List.getD_eq_default _ _ (by simpa using h)]
      simp only [eval_zero]
      symm
      apply Nat.testBit_lt_two_pow
      rcases Nat.eq_zero_or_pos x with rfl | hx
      · simp
      · calc x < 2 ^ (Nat.log2 x + 1) := Nat.lt_log2_self
          _ ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) h

/-- **A function of `wi` bits as a table**: the polynomials `T` of the function's output bits
over the variables `0` to `wi - 1`, applied to the low `wi` bits of `v`. -/
def tab (wi : ℕ) (T : BV) (v : BV) : BV :=
  T.map (subst fun k => cond (Nat.blt k wi) (v.getD k zero) zero)

/-- The value of a table: if the polynomials `T` compute `f` on every `wi`-bit input, `tab wi T`
computes `f` on the low `wi` bits. -/
theorem val_tab {wi : ℕ} {T : BV} {f : ℕ → ℕ} (hT : ∀ x < 2 ^ wi, BV.val x.testBit T = f x)
    (ρ : ℕ → Bool) (v : BV) : BV.val ρ (tab wi T v) = f (BV.val ρ v % 2 ^ wi) := by
  rw [← hT _ (Nat.mod_lt _ (by positivity))]
  apply BV.val_congr
  rw [tab, List.map_map]
  apply List.map_congr_left
  intro p _
  simp only [Function.comp, eval_subst]
  congr 1
  funext k
  rw [Nat.testBit_mod_two_pow, BV.testBit_val]
  cases hk : Nat.blt k wi
  · have : ¬ k < wi := by intro h; rw [← Nat.blt_eq] at h; simp [h] at hk
    simp [this]
  · have : k < wi := by rw [← Nat.blt_eq]; exact hk
    simp [this]

end Cslib.Digital.Anf

namespace Cslib.Digital.Netlist

open Cslib.Circuits Cslib.Digital.Anf

/-! ### One gate's value -/

private theorem length_foldl_faultyGate (m : ℕ → Bool → Bool) :
    ∀ (gs : List (Op × List ℕ)) (vs : List Bool),
      (gs.foldl (faultyGate m) vs).length = vs.length + gs.length
  | [], vs => rfl
  | g :: gs, vs => by
    rw [List.foldl_cons, length_foldl_faultyGate m gs]
    simp [faultyGate]; omega

private theorem getD_foldl_faultyGate_of_lt (m : ℕ → Bool → Bool) :
    ∀ (gs : List (Op × List ℕ)) (vs : List Bool) (w : ℕ), w < vs.length →
      (gs.foldl (faultyGate m) vs).getD w false = vs.getD w false
  | [], _, _, _ => rfl
  | g :: gs, vs, w, hw => by
    rw [List.foldl_cons, getD_foldl_faultyGate_of_lt m gs _ w (by simp [faultyGate]; omega),
      faultyGate, List.getD_append _ _ _ _ hw]

/-- **The value of a gate** in one faulty cycle: the gate's operation on the values of its
operands, which are earlier signals, passed through the fault map `m` of the gate. -/
theorem getD_faultySignals_gate (N : Netlist) (m : ℕ → Bool → Bool) (u : BitString N.inputs)
    (x : BitString N.regs) {j : ℕ} {g : Op × List ℕ} (hg : N.gates[j]? = some g)
    (hargs : ∀ a ∈ g.2, a < N.inputs + N.regs + j) :
    (N.faultySignals m u x).getD (N.inputs + N.regs + j) false =
      m (N.inputs + N.regs + j)
        (interpretation g.1
          (fun a => g.2[a.val]?.elim false ((N.faultySignals m u x).getD · false))) := by
  have hj : j < N.gates.length := (List.getElem?_eq_some_iff.1 hg).1
  have hdrop : N.gates.drop j = g :: N.gates.drop (j + 1) := by
    rw [← List.getElem_cons_drop hj, (List.getElem?_eq_some_iff.1 hg).2]
  have hsplit : N.gates = N.gates.take j ++ g :: N.gates.drop (j + 1) := by
    conv_lhs => rw [← List.take_append_drop j N.gates, hdrop]
  set E' := (N.gates.take j).foldl (faultyGate m)
    (List.ofFn (fun i => m i (u i)) ++ List.ofFn fun i => m (N.inputs + i) (x i)) with hE'
  have hlen : E'.length = N.inputs + N.regs + j := by
    rw [hE', length_foldl_faultyGate, List.length_take]; simp; omega
  have hsig : N.faultySignals m u x =
      (N.gates.drop (j + 1)).foldl (faultyGate m) (faultyGate m E' g) := by
    unfold faultySignals
    conv_lhs => rw [hsplit]
    rw [List.foldl_append]
    rfl
  have hlen' : (faultyGate m E' g).length = N.inputs + N.regs + j + 1 := by
    simp [faultyGate, hlen]
  have hE : ∀ a < E'.length, (N.faultySignals m u x).getD a false = E'.getD a false := by
    intro a ha
    rw [hsig, getD_foldl_faultyGate_of_lt m _ _ _ (by omega), faultyGate,
      List.getD_append _ _ _ _ ha]
  have hval : (N.faultySignals m u x).getD (N.inputs + N.regs + j) false =
      m (N.inputs + N.regs + j)
        (interpretation g.1 (fun a => g.2[a.val]?.elim false (E'.getD · false))) := by
    rw [hsig, getD_foldl_faultyGate_of_lt m _ _ _ (by omega), faultyGate,
      List.getD_append_right _ _ _ _ (by omega), hlen, Nat.sub_self]
    rfl
  rw [hval]
  congr 2
  funext a
  rcases ha : g.2[a.val]? with _ | w
  · rfl
  · simp only [Option.elim]
    rw [hE w (by rw [hlen]; exact hargs w (List.mem_of_getElem? ha))]

/-! ### The pass -/

/-- An operand of the gate numbered `n`: the previous gate's polynomial `prev` for signal
`n - 1`, otherwise the stored polynomial or the variable. -/
noncomputable def opndA (d n : ℕ) (prev : Poly) (T : VTree (Option Poly)) (w : ℕ) : Poly :=
  cond (Nat.beq (w + 1) n) prev (lookupP d T w)

/-- A gate's polynomial from its operands' (none for a lookup table or a wrong arity). -/
def gateP : Op → List Poly → Option Poly
  | .not, [a] => some (pnot a)
  | .and, [a, b] => some (pmul a b)
  | .or, [a, b] => some (por a b)
  | .xor, [a, b] => some (pxor a b)
  | .xnor, [a, b] => some (pnot (pxor a b))
  | _, _ => none

/-- A gate's polynomial if its operands are earlier signals. -/
noncomputable def gateA (d n : ℕ) (prev : Poly) (T : VTree (Option Poly)) (g : Op × List ℕ) :
    Option Poly :=
  cond (g.2.all (Nat.blt · n)) (gateP g.1 (g.2.map (opndA d n prev T))) none

/-- **The pass** over the gates `gs`, the first being signal `n`, with one action per gate:
`0` skip, `1` evaluate and store in `T`, `2` evaluate for the next gate only, `3` cut: store
the polynomial, with the cuts before substituted, in `D`. `prev` is the polynomial of signal
`n - 1`. Defined with the recursor of lists, for kernel reduction. -/
noncomputable def passA (d : ℕ) (gs : List (Op × List ℕ)) :
    List ℕ → ℕ → Poly → VTree (Option Poly) → VTree (Option Poly) →
      VTree (Option Poly) × VTree (Option Poly) :=
  List.rec (motive := fun _ => List ℕ → ℕ → Poly → VTree (Option Poly) →
      VTree (Option Poly) → VTree (Option Poly) × VTree (Option Poly))
    (fun _ _ _ T D => (T, D))
    (fun g _ ih acts n prev T D =>
      cond (Nat.beq (acts.headD 0) 0) (ih acts.tail (n + 1) (lookupP d T n) T D)
        (match gateA d n prev T g with
          | none => ih acts.tail (n + 1) (lookupP d T n) T D
          | some p =>
            cond (Nat.beq (acts.headD 0) 3)
              (ih acts.tail (n + 1) (lookupP d T n) T (D.set n (some (subst (lookupP d D) p))))
              (cond (Nat.beq (acts.headD 0) 1) (ih acts.tail (n + 1) p (T.set n (some p)) D)
                (ih acts.tail (n + 1) p T D)))) gs

/-- A tree of depth `d` holding the polynomials of a list of signals. -/
noncomputable def treeOf (d : ℕ) (l : List (ℕ × Poly)) : VTree (Option Poly) :=
  l.foldl (fun T e => T.set e.1 (some e.2)) (VTree.full none d)

theorem sound_treeOf {d : ℕ} {ρ : ℕ → Bool} (l : List (ℕ × Poly))
    (h : ∀ e ∈ l, e.1 < 2 ^ d ∧ Poly.eval ρ e.2 = ρ e.1) : Sound d ρ (treeOf d l) := by
  unfold treeOf
  suffices ∀ (l : List (ℕ × Poly)) T, Sound d ρ T → (∀ e ∈ l, e.1 < 2 ^ d ∧
      Poly.eval ρ e.2 = ρ e.1) → Sound d ρ (l.foldl (fun T e => T.set e.1 (some e.2)) T) from
    this l _ (sound_full d ρ) h
  intro l
  induction l with
  | nil => intro T hT _; exact hT
  | cons e l ih =>
    intro T hT hl
    exact ih _ (hT.set (hl e (by simp)).1 (hl e (by simp)).2) fun e' he' => hl e' (by simp [he'])

theorem eval_gateP (ρ : ℕ → Bool) (f : ℕ → Poly) {args : List ℕ}
    (hf : ∀ w ∈ args, Poly.eval ρ (f w) = ρ w) :
    ∀ (op : Op) (p : Poly), gateP op (args.map f) = some p →
      Poly.eval ρ p = interpretation op (fun a => args[a.val]?.elim false ρ) := by
  intro op p h
  rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨e, rest⟩⟩⟩ <;> cases op <;>
    simp only [gateP, List.map_nil, List.map_cons, Option.some.injEq, reduceCtorEq] at h <;>
    subst h <;>
    simp_all [interpretation]

/-- **The pass is sound**: with the values of the signals of one cycle under the fault map `m`,
every stored polynomial (of a gate evaluated, and of a cut gate) has the value of its signal, if
`m` leaves the gates passed unchanged, the trees start sound and `prev` is the value of the signal
before the first gate. -/
theorem passA_sound (N : Netlist) {d : ℕ} (hd : N.signalCount ≤ 2 ^ d) (m : ℕ → Bool → Bool)
    (u : BitString N.inputs) (x : BitString N.regs) :
    ∀ (gs : List (Op × List ℕ)) (j : ℕ) (acts : List ℕ) (prev : Poly)
      (T D : VTree (Option Poly)), N.gates.drop j = gs →
      (∀ i < gs.length, m (N.inputs + N.regs + j + i) = id) →
      Sound d (fun w => (N.faultySignals m u x).getD w false) T →
      Sound d (fun w => (N.faultySignals m u x).getD w false) D →
      (Poly.eval (fun w => (N.faultySignals m u x).getD w false) prev =
        (N.faultySignals m u x).getD (N.inputs + N.regs + j - 1) false) →
      Sound d (fun w => (N.faultySignals m u x).getD w false)
          (passA d gs acts (N.inputs + N.regs + j) prev T D).1 ∧
        Sound d (fun w => (N.faultySignals m u x).getD w false)
          (passA d gs acts (N.inputs + N.regs + j) prev T D).2 := by
  set ρ := fun w => (N.faultySignals m u x).getD w false with hρ
  intro gs
  induction gs with
  | nil => intro j acts prev T D _ _ hT hD _; exact ⟨hT, hD⟩
  | cons g gs ih =>
    intro j acts prev T D hdrop hF hT hD hprev
    have hg : N.gates[j]? = some g := by
      rw [← List.head?_drop, hdrop]; rfl
    have hj : j < N.gates.length := (List.getElem?_eq_some_iff.1 hg).1
    have hn : N.inputs + N.regs + j < 2 ^ d := by unfold signalCount at hd; omega
    have hrest : N.gates.drop (j + 1) = gs := by
      rw [← List.drop_drop, hdrop]; rfl
    have hF' : ∀ i < gs.length, m (N.inputs + N.regs + (j + 1) + i) = id := fun i hi => by
      rw [show N.inputs + N.regs + (j + 1) + i = N.inputs + N.regs + j + (i + 1) by omega]
      exact hF (i + 1) (by simp; omega)
    have ih' := fun acts prev T D => ih (j + 1) acts prev T D hrest hF'
    rw [show N.inputs + N.regs + (j + 1) = N.inputs + N.regs + j + 1 by omega] at ih'
    have hlook : ∀ T', Sound d ρ T' → Poly.eval ρ (lookupP d T' (N.inputs + N.regs + j)) =
        ρ (N.inputs + N.regs + j) := fun T' h => eval_lookupP h _
    have hpv : ∀ T' p, Sound d ρ T' → Poly.eval ρ p = ρ (N.inputs + N.regs + j) →
        Poly.eval ρ p = (N.faultySignals m u x).getD (N.inputs + N.regs + j + 1 - 1) false := by
      intro T' p _ hp; rw [hp]; rfl
    change Sound d ρ (passA d (g :: gs) acts _ prev T D).1 ∧
      Sound d ρ (passA d (g :: gs) acts _ prev T D).2
    unfold passA
    simp only
    cases Nat.beq (acts.headD 0) 0
    · simp only [Bool.cond_false]
      rcases hga : gateA d (N.inputs + N.regs + j) prev T g with _ | p
      · exact ih' _ _ T D hT hD (hpv T _ hT (hlook T hT))
      · have hall : g.2.all (Nat.blt · (N.inputs + N.regs + j)) = true := by
          unfold gateA at hga; cases h : g.2.all (Nat.blt · (N.inputs + N.regs + j)) <;>
            simp_all
        have hargs : ∀ a ∈ g.2, a < N.inputs + N.regs + j := fun a ha => by
          simpa [Nat.blt_eq] using List.all_eq_true.1 hall a ha
        have hgp : gateP g.1 (g.2.map (opndA d (N.inputs + N.regs + j) prev T)) = some p := by
          unfold gateA at hga; rw [hall] at hga; exact hga
        have hop : ∀ w ∈ g.2, Poly.eval ρ (opndA d (N.inputs + N.regs + j) prev T w) = ρ w := by
          intro w hw
          unfold opndA
          cases hb : Nat.beq (w + 1) (N.inputs + N.regs + j)
          · exact eval_lookupP hT w
          · have : w = N.inputs + N.regs + j - 1 := by
              have := Nat.eq_of_beq_eq_true hb; omega
            simp only [Bool.cond_true]; rw [hprev, this]
        have hp : Poly.eval ρ p = ρ (N.inputs + N.regs + j) := by
          rw [eval_gateP ρ _ hop g.1 p hgp]
          change _ = (N.faultySignals m u x).getD _ false
          have hF0 : m (N.inputs + N.regs + j) = id := hF 0 (by simp)
          rw [getD_faultySignals_gate N m u x hg hargs, hF0, id]
        simp only
        cases Nat.beq (acts.headD 0) 3
        · simp only [Bool.cond_false]
          cases Nat.beq (acts.headD 0) 1
          · exact ih' _ _ T D hT hD (hpv T p hT hp)
          · exact ih' _ _ _ D (hT.set hn hp) hD (hpv T p hT hp)
        · simp only [Bool.cond_true]
          refine ih' _ _ T _ hT (hD.set hn ?_) (hpv T _ hT (hlook T hT))
          rw [eval_subst, ← hp]
          congr 1
          funext v
          exact eval_lookupP hD v
    · exact ih' _ _ T D hT hD (hpv T _ hT (hlook T hT))

/-! ### Example -/

/-- A small netlist with inputs `a, b, c` (signals `0, 1, 2`) and the gates
`a ⊕ b` (signal `3`), `(a ⊕ b) c` (signal `4`) and `(a ⊕ b) c ⊕ a` (signal `5`): the pass
computes the polynomial `a + a c + b c` for signal `5`. -/
private example :
    (passA 3 [(.xor, [0, 1]), (.and, [3, 2]), (.xor, [4, 0])] [1, 1, 1] 3 (Anf.var 2)
      (VTree.full none 3) (VTree.full none 3)).1.get 5 = some [[0], [0, 2], [1, 2]] := by
  decide +kernel

/-- **A client of the pass**: in every cycle in which no fault touches the gates, signal `5` of
the netlist above is `a + a c + b c`, whatever faults hit its inputs. -/
private example (m : ℕ → Bool → Bool) (hm : ∀ i, 3 ≤ i → m i = id)
    (u : BitString 3) (x : BitString 0) :
    Poly.eval (fun w =>
      ((Netlist.mk 3 [] [(.xor, [0, 1]), (.and, [3, 2]), (.xor, [4, 0])]).faultySignals
        m u x).getD w false) [[0], [0, 2], [1, 2]] =
      ((Netlist.mk 3 [] [(.xor, [0, 1]), (.and, [3, 2]), (.xor, [4, 0])]).faultySignals
        m u x).getD 5 false := by
  have h := (passA_sound (Netlist.mk 3 [] [(.xor, [0, 1]), (.and, [3, 2]), (.xor, [4, 0])])
    (d := 3) (by decide) m u x _ 0 [1, 1, 1] (Anf.var 2) (VTree.full none 3) (VTree.full none 3)
    rfl (fun i _ => hm _ (by simp [Netlist.regs])) (sound_full _ _) (sound_full _ _)
    (by simp [Netlist.regs])).1
  exact h.2 5 (by norm_num) _ (by decide +kernel)

end Cslib.Digital.Netlist
