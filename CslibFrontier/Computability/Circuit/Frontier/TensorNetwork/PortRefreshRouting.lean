/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.Expander.Basic

/-!
# Routing slots after degree restoration

Split a port coordinate off the old lane. The former base dart specifies the external slot.
The remaining slots follow the within-block expander rotation or a padding permutation.
The combined permutation gives exactly one incoming and one outgoing dart at each slot.
Only external arcs translate the remaining lane by an old base displacement.

This is the routing step in degree restoration
[OpenAI2026EuclideanSpectrum, Restoring the degree].

## Main definitions

* `Cslib.Circuits.Frontier.PortRefresh.Slot`, `Cslib.Circuits.Frontier.PortRefresh.route`: the
  three slot types and their combined permutation.
* `Cslib.Circuits.Frontier.PortRefresh.oldLaneRoute` and
  `Cslib.Circuits.Frontier.PortRefresh.laneRoute`: the old and restored lane permutations.

## Main results

* `Cslib.Circuits.Frontier.PortRefresh.card_slot`: the exact restored degree.
* `Cslib.Circuits.Frontier.PortRefresh.route_ne`: the slot routes avoid loops when
  the constituent routes do.
* `Cslib.Circuits.Frontier.PortRefresh.laneRoute_translate`: all slots commute with
  translation of the remaining lane.

## References

* [OpenAI, *Euclidean geometry in the asymptotic spectrum of tensors*][OpenAI2026EuclideanSpectrum]
-/

public section

namespace Cslib.Circuits.Frontier.PortRefresh

variable {X J D L : Type*}

/-- One external slot, the expander slots, and the padding slots. -/
abbrev Slot (D : Type*) (pad : ℕ) := Unit ⊕ D ⊕ Fin pad

/-- Route the external slot by the old base, the internal slots by the expander rotation,
and the padding slots by the padding permutation. -/
@[expose] def route (base : Equiv.Perm (X × J)) (G : RotationMap J D) (next : Equiv.Perm J)
    (pad : ℕ) : Equiv.Perm ((X × J) × Slot D pad) :=
  let splitExternal := Equiv.prodSumDistrib (X × J) Unit (D ⊕ Fin pad)
  let splitInternal := Equiv.prodSumDistrib (X × J) D (Fin pad)
  let external := base.prodCongr (Equiv.refl Unit)
  let internal := (Equiv.prodAssoc X J D).symm.permCongr
    ((Equiv.refl X).prodCongr (G.rot_involutive.toPerm G.rot))
  let padding := ((Equiv.refl X).prodCongr next).prodCongr (Equiv.refl (Fin pad))
  splitExternal.symm.permCongr
    (external.sumCongr (splitInternal.symm.permCongr (internal.sumCongr padding)))

/-- Use exactly the shortfall as padding to reach the restored degree. -/
theorem card_slot [Fintype D] {degree : ℕ} (h : 1 + Fintype.card D ≤ degree) :
    Fintype.card (Slot D (degree - (1 + Fintype.card D))) = degree := by
  simp only [Slot, Fintype.card_sum, Fintype.card_unit, Fintype.card_fin]
  omega

/-- A slot does not return to its starting restored vertex `(x, j)` when its constituent route is
loop-free. For external slots it suffices that the old base vertex `x` changes, as in the
degree-restoration construction. The padding condition applies only when a padding slot exists. -/
theorem route_ne (base : Equiv.Perm (X × J)) (G : RotationMap J D) (next : Equiv.Perm J)
    (pad : ℕ) (hbase : ∀ a, base a ≠ a) (hG : ∀ j d, G.neighbor j d ≠ j)
    (hnext : ∀ (_ : Fin pad) j, next j ≠ j) (a : X × J) (s : Slot D pad) :
    ((route base G next pad) (a, s)).1 ≠ a := by
  obtain ⟨x, j⟩ := a
  rcases s with _ | d | t
  · exact hbase (x, j)
  · exact fun h => hG j d (congrArg Prod.snd h)
  · exact fun h => hnext t j (congrArg Prod.snd h)

section

variable [AddGroup L]

/-- The old route acts on the port and remaining lane separately within each old base dart. -/
@[expose] def oldLaneRoute (base : Equiv.Perm (X × J)) (port : X × J → Equiv.Perm J)
    (shift : X × J → L) : Equiv.Perm ((X × J) × (J × L)) :=
  Equiv.prodShear base (fun a => (port a).prodCongr (Equiv.addRight (shift a)))

/-- Lift the refreshed slot permutation to the remaining lane. Only external arcs carry
an old base displacement. -/
@[expose] def laneRoute (base : Equiv.Perm (X × J)) (G : RotationMap J D)
    (next : Equiv.Perm J) (pad : ℕ) (shift : X × J → L) :
    Equiv.Perm (((X × J) × Slot D pad) × L) :=
  Equiv.prodShear (route base G next pad) fun (a, s) =>
    Equiv.addRight (s.elim (fun _ => shift a) (fun _ => 0))

/-- The external slot follows the old base dart and shifts the remaining lane. -/
theorem laneRoute_external (base : Equiv.Perm (X × J)) (G : RotationMap J D)
    (next : Equiv.Perm J) (pad : ℕ) (shift : X × J → L) (a : X × J) (g : L) :
    laneRoute base G next pad shift ((a, .inl ()), g) =
      ((base a, .inl ()), g + shift a) :=
  rfl

end

variable [AddCommGroup L]

/-- Translating every remaining lane commutes with each of the three slot routes. -/
theorem laneRoute_translate (base : Equiv.Perm (X × J)) (G : RotationMap J D)
    (next : Equiv.Perm J) (pad : ℕ) (shift : X × J → L)
    (a : (X × J) × Slot D pad) (g t : L) :
    laneRoute base G next pad shift (a, g + t) =
      Prod.map id (· + t) (laneRoute base G next pad shift (a, g)) := by
  obtain ⟨b, s⟩ := a
  simp [laneRoute, Equiv.prodShear, add_right_comm]

end Cslib.Circuits.Frontier.PortRefresh

end
