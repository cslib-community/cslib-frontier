/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC, Aviv Bar Natan
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.Separation.Cuts.Law
public import CslibFrontier.Foundations.Combinatorics.CoveringTower.Load

/-!
# The relay law and the laws at the vertices of a tower

The moves of the tower plan of [AnthropicVPVNP2026] (Theorem H.2) are of two kinds: a *relay*
leads a bit shared by two roles through a third role (`relayLaw`), and a *law move* applies, at a
vertex of a covering tower, one of finitely many laws whose roles are the places at the vertex and
whose channels are the near pairs (`VertexLaws`). Because `VertexLaws` depends on a tower only
through its places, its near pairs and their ends, an equivalence of local structure transfers the
laws to another tower (`VertexLaws.transfer`), and a ring homomorphism maps them over its target
(`VertexLaws.map`).

## Main definitions

* `RelayRole`, `RelayRole.elim`, `relaySlotEnd`, `relayChannelEnd`, `relayTable`, `relayLaw`:
  the relay law and its three roles.
* `VertexLaws`, `VertexLaws.slotPair`, `VertexLaws.slotCount`: the laws at the vertices of a
  tower, the pair of places at the ends of a slot, and the number of slots on a pair.
* `VertexLaws.transfer`, `VertexLaws.map`: transferring vertex laws to another tower with the same
  local structure and mapping them along a ring homomorphism.

## Main results

* `RelayRole.elim_injective`, `RelayRole.prod_univ`, `RelayRole.sum_univ`: injectivity, products,
  and sums over the three relay roles.
* `VertexLaws.exists_channelEnd`: every role of a vertex law lies at an end of a channel when
  every place is an end of a near pair.

## References

* [Anthropic, *VP ≠ VNP over every field*, paper and Lean formalization][AnthropicVPVNP2026],
  Theorem G.2 (p. 43), Proposition H.1 (p. 44), Appendix H.2 and Theorem H.2; modules
  `Nc.Tow.Relay`, `Nc.Tow.FromPrice`, and `Nc.Vp.Main`
-/

/-! ## Relay law and vertex laws -/

public section

namespace Cslib.Circuits.Arithmetic.Separation.TowerPlan

open Finset Cslib.CoveringTower Cut

section Relay

/-- The roles of a relay: a bit shared by `source` and `sink` is led through `via`. -/
inductive RelayRole where
  /-- the first end of the shared bit -/
  | source
  /-- the role in between -/
  | via
  /-- the second end of the shared bit -/
  | sink
  deriving DecidableEq

instance : Fintype RelayRole := ⟨{.source, .via, .sink}, fun x => by cases x <;> simp⟩

namespace RelayRole

/-- The function on the roles of a relay with the values `x`, `y`, `z`. -/
@[expose] def elim {α : Type*} (x y z : α) : RelayRole → α
  | source => x
  | via => y
  | sink => z

theorem elim_injective {α : Type*} {x y z : α} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    Function.Injective (elim x y z) := by
  intro i j h
  cases i <;> cases j <;> simp_all [elim, eq_comm]

@[to_additive]
theorem prod_univ {M : Type*} [CommMonoid M] (f : RelayRole → M) :
    ∏ p, f p = f source * f via * f sink := by
  rw [show (Finset.univ : Finset RelayRole) = {source, via, sink} from rfl]
  simp [mul_assoc]

end RelayRole

/-- The roles at the ends of the slot of a relay: the bit is shared by `source` and `sink`. -/
@[expose] def relaySlotEnd (_ : Unit) (d : Bool) : RelayRole := bif d then .sink else .source

/-- The roles at the ends of the two channels of a relay: the channel `false` joins `source` and
`via`, and the channel `true` joins `via` and `sink`. -/
@[expose] def relayChannelEnd (ν d : Bool) : RelayRole :=
  bif ν then (bif d then .sink else .via) else (bif d then .via else .source)

variable (F : Type*) [CommSemiring F]

/-- The tables of a relay: `source` and `sink` compare their copy of the bit with the bit on
their channel, and `via` compares the bits on its two channels. -/
@[expose] def relayTable : (p : RelayRole) → ({e : Unit // Play.Holds relaySlotEnd p e} → Bool) →
    ((ν : {ν : Bool // Play.Holds relayChannelEnd p ν}) → BitString 1) → F
  | .source, X, g => if X ⟨(), false, rfl⟩ = g ⟨false, false, rfl⟩ 0 then 1 else 0
  | .via, _, g => if g ⟨false, true, rfl⟩ 0 = g ⟨true, false, rfl⟩ 0 then 1 else 0
  | .sink, X, g => if g ⟨true, true, rfl⟩ 0 = X ⟨(), true, rfl⟩ then 1 else 0

/-- The relay: a bit shared by `source` and `sink` is led through `via`. There is one index, and
each of the two channels carries one bit. -/
@[expose] def relayLaw : Law F where
  Role := RelayRole
  Slot := Unit
  Channel := Bool
  Index := Unit
  slotEnd := relaySlotEnd
  slotEnd_ne := by decide
  channelEnd := relayChannelEnd
  channelEnd_ne := by decide
  labelLength := 0
  label _ := Fin.elim0
  label_injective _ _ _ := rfl
  length _ _ := 1
  table p _ := relayTable F p
  identity X := by
    rw [Fintype.sum_unique, ← ((Equiv.piCongrRight fun _ : Bool =>
      Equiv.funUnique (Fin 1) Bool).trans (Equiv.boolArrowEquivProd Bool)).symm.sum_comp,
      Fintype.sum_prod_type]
    rcases Bool.eq_false_or_eq_true (X .source ()) with h0 | h0 <;>
      rcases Bool.eq_false_or_eq_true (X .sink ()) with h2 | h2 <;>
      simp [RelayRole.prod_univ, relayTable, relaySlotEnd, Equiv.boolArrowEquivProd, h0, h2]
  connected _ _ _ _ := rfl

end Relay

variable {h b D J r : ℕ}

/-- The laws at the vertices of a tower: finitely many kinds of laws whose roles are the places
at a vertex and whose channels are the near pairs, with the constants of their bounds. -/
structure VertexLaws (F : Type*) [CommSemiring F] (T : Tower h b D J r) where
  /-- The kinds of laws. -/
  Kind : Type
  [fintypeKind : Fintype Kind]
  [decEqKind : DecidableEq Kind]
  /-- The law of a kind. -/
  law : Kind → Law F
  /-- The roles of a law are the places at a vertex. -/
  place : ∀ d, (law d).Role ≃ T.Fl
  /-- The channels of a law are the near pairs. -/
  nearPair : ∀ d, (law d).Channel ≃ T.Nr
  place_channelEnd : ∀ d ν, s(place d ((law d).channelEnd ν false),
    place d ((law d).channelEnd ν true)) = s(T.cN (nearPair d ν), T.dN (nearPair d ν))
  labelLength_pos : ∀ d, 1 ≤ (law d).labelLength
  nonempty_index : ∀ d, Nonempty (law d).Index
  /-- The scale: a load of norm at most `scale * t` fits into `t` units at every slot of some
  law. -/
  scale : ℕ
  scale_pos : 0 < scale
  /-- The constant of the contraction. -/
  contraction : ℝ
  contraction_nonneg : 0 ≤ contraction
  /-- The bound for the squares of the lengths of the strings: the integer form of the
  constant. -/
  lengthBound : ℕ
  lengthBound_le : (lengthBound : ℝ) ≤ 2 * contraction * (scale : ℝ) ^ 2
  /-- Every load on the pairs of places is below the slots of one of the laws. -/
  exists_le_card_slot : ∀ (n : Sym2 T.Fl → ℕ) (t : ℕ), √(T.NN2 n) ≤ (scale : ℝ) * t →
    ∃ d, ∀ q : Sym2 T.Fl, ¬ q.IsDiag → n q ≤ (univ.filter fun e : (law d).Slot =>
      s(place d ((law d).slotEnd e false), place d ((law d).slotEnd e true)) = q).card * t
  /-- The strings of the laws are short. -/
  sum_length_sq_le : ∀ d i,
    r * b * ∑ ν, ((law d).labelLength + (law d).length i ν) ^ 2 ≤ lengthBound

attribute [instance] VertexLaws.fintypeKind VertexLaws.decEqKind

namespace VertexLaws

variable {F : Type*} [CommSemiring F] {T : Tower h b D J r} (FL : VertexLaws F T)

/-- The pair of places at the two ends of a slot. -/
@[expose] def slotPair (d : FL.Kind) (e : (FL.law d).Slot) : Sym2 T.Fl :=
  s(FL.place d ((FL.law d).slotEnd e false), FL.place d ((FL.law d).slotEnd e true))

/-- The number of slots on a pair of places. -/
@[expose] def slotCount (d : FL.Kind) (q : Sym2 T.Fl) : ℕ :=
  (univ.filter fun e : (FL.law d).Slot => FL.slotPair d e = q).card

/-- Every role of a law at a vertex is at an end of one of its channels, if every place is an end
of a near pair. -/
theorem exists_channelEnd (hnr : ∀ f : T.Fl, ∃ ν, T.cN ν = f ∨ T.dN ν = f)
    (d : FL.Kind) (p : (FL.law d).Role) : ∃ ν b, (FL.law d).channelEnd ν b = p := by
  obtain ⟨ν, hν⟩ := hnr (FL.place d p)
  have h2 : FL.place d p ∈ s(T.cN ν, T.dN ν) := by rcases hν with hν | hν <;> simp [hν]
  rw [← Equiv.apply_symm_apply (FL.nearPair d) ν, ← FL.place_channelEnd, Sym2.mem_iff] at h2
  rcases h2 with h2 | h2
  exacts [⟨_, false, (FL.place d).injective h2.symm⟩,
    ⟨_, true, (FL.place d).injective h2.symm⟩]

end VertexLaws

end Cslib.Circuits.Arithmetic.Separation.TowerPlan

end

/-! ## Transfer and base change of vertex laws -/

public section

namespace Cslib.Circuits.Arithmetic.Separation.TowerPlan

open Finset Cslib.CoveringTower

/-- An equivalence of types, on unordered pairs. -/
private def sym2Congr {α β : Type*} (φ : α ≃ β) : Sym2 α ≃ Sym2 β where
  toFun := Sym2.map φ
  invFun := Sym2.map φ.symm
  left_inv q := by simp [Sym2.map_map]
  right_inv q := by simp [Sym2.map_map]

namespace VertexLaws

variable {F : Type*} [CommSemiring F] {h b D J r h' D' J' : ℕ} {T : Tower h b D J r}

/-- **Laws at the vertices of another tower.** An equivalence `φ` of the places at a vertex and an
equivalence `ψ` of the near pairs that agree on the ends of the near pairs carry the laws at the
vertices of `T` to a tower `T'` with the same number `b` of places at a vertex and the same `r`.
The laws and their constants are the same. -/
@[expose] def transfer (FL : VertexLaws F T) (T' : Tower h' b D' J' r) (φ : T.Fl ≃ T'.Fl)
    (ψ : T.Nr ≃ T'.Nr) (hφ : ∀ ν, s(φ (T.cN ν), φ (T.dN ν)) = s(T'.cN (ψ ν), T'.dN (ψ ν))) :
    VertexLaws F T' :=
  { FL with
    place d := (FL.place d).trans φ
    nearPair d := (FL.nearPair d).trans ψ
    place_channelEnd d ν := by
      simpa only [Sym2.map_mk, hφ, Equiv.trans_apply] using
        congrArg (Sym2.map φ) (FL.place_channelEnd d ν)
    exists_le_card_slot n t ht := by
      let e := sym2Congr φ
      have hN : T.NN2 (n ∘ e) = T'.NN2 n := by
        rw [Tower.NN2_def, Tower.NN2_def]
        exact congrArg _ (Fintype.sum_equiv e _ _ fun q => by
          simp only [Function.comp_apply, e, sym2Congr, Equiv.coe_fn_mk,
            Sym2.isDiag_map φ.injective])
      obtain ⟨d, hd⟩ := FL.exists_le_card_slot (n ∘ e) t (hN ▸ ht)
      refine ⟨d, fun q hq => ?_⟩
      have h1 := hd (e.symm q) (mt (Sym2.isDiag_map φ.symm.injective).1 hq)
      rw [Function.comp_apply, e.apply_symm_apply] at h1
      refine h1.trans (le_of_eq (congrArg (· * t) (congrArg card (filter_congr fun s _ => ?_))))
      rw [Equiv.trans_apply, Equiv.trans_apply, Equiv.eq_symm_apply]
      rfl }

/-- **Laws at the vertices over an algebra** ([AnthropicVPVNP2026], Appendix G, p. 43, after
Theorem G.2): the images of the laws under a ring homomorphism `f` (`Cut.Law.map`), with the same
places, near pairs and constants. -/
@[expose] def map {R : Type*} [CommSemiring R] (FL : VertexLaws F T) (f : F →+* R) :
    VertexLaws R T :=
  { FL with law d := (FL.law d).map f }

end VertexLaws

end Cslib.Circuits.Arithmetic.Separation.TowerPlan

end
