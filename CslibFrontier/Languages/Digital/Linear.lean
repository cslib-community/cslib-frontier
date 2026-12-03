/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Digital.Netlist
public import CslibFrontier.Foundations.Data.BitString.Affine
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Algebra.Module.Prod
public import Mathlib.Algebra.Module.Pi
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Ring

/-!
# GF(2)-linear and affine netlists, by their structure

Bits form the field `𝔽₂ = Bool`, with `xor` as addition, so bit strings are `𝔽₂`-vector
spaces. A netlist whose next-state logic uses only wires and `XOR` gates has a linear step map
over `𝔽₂`, and one that also uses `NOT` and `XNOR` has an affine one. This file proves both
once, by induction on the list of gates, with no evaluation on any state.

**Kinds.** Each signal gets a kind (`Cslib.Digital.Kind`), computed gate by gate
(`Cslib.Digital.Netlist.signalKinds`): inputs and flip-flop outputs are `linear`; an `XOR`
gate has the larger kind of its operands, a `NOT` or `XNOR` gate at least `affine`, and an
`AND` or `OR` gate `general`. A kind is an upper bound: a `linear` signal is a linear function
of the inputs and the state, an `affine` one an affine function
(`Cslib.Digital.Netlist.sound_signalKinds`). Only the signals feeding the flip-flops matter, so
`AND` and `OR` gates elsewhere are allowed.

The step map is linear (affine) as a function of the pair `(u, x)` of inputs and state: with
inputs, an `XOR` network is linear in both together. For an affine map this is
`Cslib.BitString.IsAffine`, the three-point form.

## Main definitions

* `Cslib.Digital.Kind`, `Cslib.Digital.Netlist.signalKinds`.
* `Cslib.Digital.Netlist.isLinear`, `Cslib.Digital.Netlist.isAffine`: every flip-flop input is
  a `linear` (an `affine`) signal.

## Main results

* `Cslib.Digital.Netlist.isLinearMap_step`: a netlist with `isLinear` has an `𝔽₂`-linear step
  map.
* `Cslib.Digital.Netlist.isAffine_step`: a netlist with `isAffine` has an affine step map.
-/

@[expose] public section

namespace Cslib.Digital

open Cslib.Circuits (evalCode evalCodeStep)

/-- An upper bound on how a signal depends on the inputs and the state over `𝔽₂`. -/
inductive Kind where
  /-- An `𝔽₂`-linear function. -/
  | linear
  /-- An affine function: a linear function plus a constant. -/
  | affine
  /-- Any function. -/
  | general
  deriving DecidableEq, Repr

namespace Kind

/-- The larger of two kinds, in the order `linear < affine < general`. -/
def join : Kind → Kind → Kind
  | .general, _ | _, .general => .general
  | .affine, _ | _, .affine => .affine
  | .linear, .linear => .linear

/-- What a kind promises about a function. -/
def Sound {Z : Type*} [Add Z] : Kind → (Z → Bool) → Prop
  | .linear, F => ∀ z z', F (z + z') = F z + F z'
  | .affine, F => BitString.IsAffine F
  | .general, _ => True

variable {Z : Type*} [Add Z] {F G : Z → Bool}

private theorem isAffine_of_add (hF : ∀ z z', F (z + z') = F z + F z') : BitString.IsAffine F :=
  fun z z' z'' => by rw [hF, hF]

private theorem Sound.isAffine {k : Kind} (h : k.Sound F) (hk : k ≠ .general) :
    BitString.IsAffine F := by
  cases k
  · exact isAffine_of_add h
  · exact h
  · exact absurd rfl hk

private theorem add_of_add (hF : ∀ z z', F (z + z') = F z + F z')
    (hG : ∀ z z', G (z + z') = G z + G z') :
    ∀ z z', F (z + z') + G (z + z') = (F z + G z) + (F z' + G z') := fun z z' => by
  rw [hF, hG]
  ring

private theorem isAffine_add (hF : BitString.IsAffine F) (hG : BitString.IsAffine G) :
    BitString.IsAffine fun z => F z + G z := fun z z' z'' => by
  change F (z + z' + z'') + G (z + z' + z'') = (F z + G z) + (F z' + G z') + (F z'' + G z'')
  rw [hF, hG]
  ring

/-- The kind of a sum. -/
theorem Sound.add {k k' : Kind} (hF : k.Sound F) (hG : k'.Sound G) :
    (k.join k').Sound (fun z => F z + G z) := by
  cases k <;> cases k'
  · exact add_of_add hF hG
  · exact isAffine_add (isAffine_of_add hF) hG
  · trivial
  · exact isAffine_add hF (isAffine_of_add hG)
  · exact isAffine_add hF hG
  all_goals trivial

/-- The kind of a complement. -/
theorem Sound.not {k : Kind} (hF : k.Sound F) : (k.join .affine).Sound (fun z => !F z) := by
  cases k
  · intro z z' z''
    simp only [isAffine_of_add hF z z' z'']
    cases F z <;> cases F z' <;> cases F z'' <;> rfl
  · intro z z' z''
    simp only [show (F (z + z' + z'')) = _ from hF z z' z'']
    cases F z <;> cases F z' <;> cases F z'' <;> rfl
  · trivial

end Kind

/-- The kind of a gate whose operand `i` has the kind `k i`. -/
def Op.kind (k : ℕ → Kind) : Op → Kind
  | .not => (k 0).join .affine
  | .and | .or => .general
  | .xor => (k 0).join (k 1)
  | .xnor => ((k 0).join (k 1)).join .affine

/-- An additive map between `𝔽₂`-vector spaces is `𝔽₂`-linear. -/
theorem isLinearMap_of_add {V W : Type*} [AddCommGroup V] [Module Bool V] [AddCommGroup W]
    [Module Bool W] (f : V → W) (h : ∀ x y, f (x + y) = f x + f y) : IsLinearMap Bool f := by
  refine ⟨h, fun c x => ?_⟩
  cases c
  · have h0 := h 0 0
    rw [add_zero, left_eq_add] at h0
    change f ((0 : Bool) • x) = (0 : Bool) • f x
    rw [zero_smul, zero_smul, h0]
  · change f ((1 : Bool) • x) = (1 : Bool) • f x
    rw [one_smul, one_smul]

namespace Netlist

/-- The kinds of gates in order, appended to the kinds `ks`; an operand beyond the end of `ks`
is `linear` (it reads `false`). -/
def kindGates (gs : List (Op × List ℕ)) (ks : List Kind) : List Kind :=
  gs.foldl (fun ks g => ks ++ [g.1.kind fun i => g.2[i]?.elim .linear (ks.getD · .linear)]) ks

variable (N : Netlist)

/-- The kinds of all signals: inputs and flip-flop outputs are `linear`. -/
def signalKinds : List Kind :=
  kindGates N.gates (List.replicate (N.inputs + N.regs) .linear)

/-- **Linear by structure**: every flip-flop input is a `linear` signal. -/
def isLinear : Bool := N.next.all fun i => N.signalKinds.getD i .linear == .linear

/-- **Affine by structure**: no flip-flop input is a `general` signal. -/
def isAffine : Bool := N.next.all fun i => N.signalKinds.getD i .linear != .general

/-- **Kinds are sound**, by induction on the gates: if every signal of `E` has its kind in `K`,
so has every signal after evaluating the gates `gs`. -/
theorem sound_kindGates {Z : Type*} [Add Z] (gs : List (Op × List ℕ)) :
    ∀ (E : Z → List Bool) (K : List Kind), (∀ z, (E z).length = K.length) →
      (∀ j, (K.getD j .linear).Sound fun z => (E z).getD j false) →
      ∀ j, ((kindGates gs K).getD j .linear).Sound
        fun z => (evalCode interpretation false (E z) gs).getD j false := by
  induction gs with
  | nil => exact fun _ _ _ hK => hK
  | cons g gs ih =>
    intro E K hlen hK
    obtain ⟨op, args⟩ := g
    refine ih (fun z => evalCodeStep interpretation false (E z, (op, args)))
      (K ++ [op.kind fun i => args[i]?.elim .linear (K.getD · .linear)])
      (fun z => by simp [evalCodeStep, hlen z]) fun j => ?_
    have hA (i : ℕ) : (args[i]?.elim .linear (K.getD · .linear)).Sound
        fun z => args[i]?.elim false ((E z).getD · false) := by
      cases args[i]? with
      | none => exact fun _ _ => rfl
      | some w => exact hK w
    simp only [evalCodeStep, getD_append_singleton, hlen]
    split_ifs with h1 h2
    · exact hK j
    · cases op with
      | not => exact (hA 0).not
      | and => trivial
      | or => trivial
      | xor => exact (hA 0).add (hA 1)
      | xnor => exact ((hA 0).add (hA 1)).not
    · intro z z'
      rfl

/-- The kind of the signal `j` bounds it as a function of the inputs and the state. -/
theorem sound_signalKinds (j : ℕ) :
    (N.signalKinds.getD j .linear).Sound
      fun z : BitString N.inputs × BitString N.regs => (N.signals z.1 z.2).getD j false := by
  refine sound_kindGates N.gates
    (fun z : BitString N.inputs × BitString N.regs => List.ofFn z.1 ++ List.ofFn z.2) _
    (fun z => by simp) (fun j => ?_) j
  have hk : (List.replicate (N.inputs + N.regs) Kind.linear).getD j .linear = .linear := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate]
    split_ifs <;> rfl
  rw [hk]
  intro z z'
  simp only [getD_ofFn_append, Prod.fst_add, Prod.snd_add, Pi.add_apply]
  split_ifs <;> rfl

/-- **A netlist whose flip-flop inputs are `XOR` networks has an `𝔽₂`-linear step map**, as a
function of the inputs and the state together. -/
theorem isLinearMap_step (h : N.isLinear = true) :
    IsLinearMap Bool fun z : BitString N.inputs × BitString N.regs => N.step z.1 z.2 := by
  have hadd : ∀ z z' : BitString N.inputs × BitString N.regs,
      N.step (z + z').1 (z + z').2 = N.step z.1 z.2 + N.step z'.1 z'.2 := by
    intro z z'
    funext i
    have hi : N.next.getD i 0 ∈ N.next := by
      rw [List.getD_eq_getElem _ _ i.isLt]
      exact List.getElem_mem _
    have hl := List.all_eq_true.1 h _ hi
    have hs := N.sound_signalKinds (N.next.getD i 0)
    rw [beq_iff_eq.1 hl] at hs
    exact hs z z'
  exact isLinearMap_of_add _ hadd

/-- **A netlist whose flip-flop inputs are `XOR`, `XNOR` and `NOT` networks has an affine step
map**, as a function of the inputs and the state together. -/
theorem isAffine_step (h : N.isAffine = true) :
    BitString.IsAffine fun z : BitString N.inputs × BitString N.regs => N.step z.1 z.2 := by
  intro z z' z''
  funext i
  have hi : N.next.getD i 0 ∈ N.next := by
    rw [List.getD_eq_getElem _ _ i.isLt]
    exact List.getElem_mem _
  have hl := List.all_eq_true.1 h _ hi
  have hs := N.sound_signalKinds (N.next.getD i 0)
  exact hs.isAffine (by simpa using hl) z z' z''

end Netlist

end Cslib.Digital
