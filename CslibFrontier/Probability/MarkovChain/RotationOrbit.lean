/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.MarkovChain.Factor
public import CslibFrontier.Probability.MarkovChain.RotationMap

/-!
# Walks on words and on their rotation orbits

**[OpenAI2026HamiltonianPermanent, proof of Lemma 6.3].** For a regular multigraph `G` on an
alphabet `A`, the walk on words `Fin p → A` updates a uniformly chosen coordinate by one step of
`G`. It is the random walk of a regular multigraph on words (`Cslib.RotationOrbit.wordRot`), so
the uniform law is stationary. Words that differ by a cyclic rotation form *orbits*
(`Cslib.RotationOrbit.Orbit`); the walk commutes with rotations, so it descends to a walk on
orbits (`Cslib.RotationOrbit.orbitWalk`) whose steps are the images of the steps of the walk on
words (`Cslib.RotationOrbit.orbitWalk_mk`). This makes the orbit walk a factor of the word walk
along the quotient map.

## Main definitions

* `Cslib.RotationOrbit.rotW`, `Cslib.RotationOrbit.Orbit`, `Cslib.RotationOrbit.wordRot`,
  `Cslib.RotationOrbit.orbitWalk`.

## Main results

* `Cslib.RotationOrbit.orbitWalk_mk`: the orbit walk is a factor of the word walk.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, proof of Lemma 6.3
  ][OpenAI2026HamiltonianPermanent]
-/

public section

open Cslib.Probability Cslib.Probability.MarkovChain

namespace Cslib.RotationOrbit

/-! ### Words and rotations -/

variable {p : ℕ} [NeZero p] {A : Type}

/-- Rotate a word by `k`. -/
@[expose] def rotW (k : Fin p) (x : Fin p → A) : Fin p → A := fun i => x (i + k)

theorem rotW_update (k : Fin p) (x : Fin p → A) (i : Fin p) (c : A) :
    rotW k (Function.update x i c) = Function.update (rotW k x) (i - k) c := by
  ext j
  by_cases hj : j = i - k
  · subst hj; simp [rotW]
  · have : j + k ≠ i := fun h => hj (by rw [← h, add_sub_cancel_right])
    simp [rotW, Function.update_of_ne hj, Function.update_of_ne this]

variable (p A) in
/-- Words are equivalent if they differ by a cyclic rotation. -/
def orbitSetoid : Setoid (Fin p → A) where
  r x y := ∃ k : Fin p, y = rotW k x
  iseqv := {
    refl := fun x => ⟨0, by funext i; simp [rotW]⟩
    symm := fun {x y} hxy => by
      obtain ⟨k, h⟩ := hxy
      exact ⟨-k, by subst h; funext i; simp [rotW]⟩
    trans := fun {x y z} hxy hyz => by
      obtain ⟨k, h⟩ := hxy
      obtain ⟨k', h'⟩ := hyz
      exact ⟨k' + k, by subst h; subst h'; funext i; simp [rotW, add_assoc]⟩ }

variable (p A) in
/-- The rotation orbits of words. -/
abbrev Orbit : Type := Quotient (orbitSetoid p A)

/-- The orbit of a word. -/
@[expose] def mk (x : Fin p → A) : Orbit p A := Quotient.mk _ x

/-- Two words have the same orbit iff one is a rotation of the other. -/
theorem mk_eq_mk_iff {x y : Fin p → A} : mk x = mk y ↔ ∃ k : Fin p, y = rotW k x :=
  Quotient.eq (r := orbitSetoid p A)

theorem mk_rotW (k : Fin p) (x : Fin p → A) : mk (rotW k x) = mk x :=
  (mk_eq_mk_iff.2 ⟨k, rfl⟩).symm

/-- Every orbit is the orbit of a word. -/
theorem exists_mk (v : Orbit p A) : ∃ x, mk x = v := Quotient.exists_rep v

noncomputable instance [Finite A] : Fintype (Orbit p A) := Fintype.ofFinite _

/-! ### The walk on words -/

variable {Dg : Type} [Fintype A] [DecidableEq A] [Fintype Dg] [Nonempty Dg]
  (G : RotationMap A Dg)

/-- The walk on words as a regular multigraph: the label `(i, d)` moves the letter at `i` along the
edge `d` of `G`. -/
@[expose] def wordRot : RotationMap (Fin p → A) (Fin p × Dg) where
  rot := fun ⟨word, i, edge⟩ =>
    let (letter, back) := G.rot (word i, edge)
    (Function.update word i letter, i, back)
  rot_involutive q := by
    obtain ⟨x, i, d⟩ := q
    simp only [Function.update_self, Prod.mk.eta, G.rot_involutive (x i, d),
      Function.update_idem, Function.update_eq_self]

omit [NeZero p] [Fintype A] [DecidableEq A] [Fintype Dg] [Nonempty Dg] in
theorem wordRot_neighbor (x : Fin p → A) (i : Fin p) (d : Dg) :
    (wordRot G).neighbor x (i, d) = Function.update x i (G.neighbor (x i) d) := by
  rw [RotationMap.neighbor_def, RotationMap.neighbor_def]
  rfl

/-- The walk on words. -/
noncomputable abbrev wordWalk : MarkovChain (Fin p → A) := (wordRot (p := p) G).randomWalk

omit [Fintype A] [DecidableEq A] in
/-- **The walk on words commutes with rotations** after passing to orbits. -/
theorem map_mk_wordWalk_rotW (k : Fin p) (x : Fin p → A) :
    (wordWalk G (rotW k x)).map mk = (wordWalk G x).map mk := by
  rw [RotationMap.randomWalk_apply_eq_map, RotationMap.randomWalk_apply_eq_map,
    PMF.map_comp, PMF.map_comp]
  set e : Fin p × Dg ≃ Fin p × Dg := (Equiv.addRight k).prodCongr (Equiv.refl Dg)
  have hcomp : (mk ∘ (wordRot G).neighbor (rotW k x)) = (mk ∘ (wordRot G).neighbor x) ∘ e := by
    funext q
    obtain ⟨i, d⟩ := q
    simp only [Function.comp_apply, wordRot_neighbor, e, Equiv.prodCongr_apply,
      Equiv.coe_addRight, Equiv.coe_refl, Prod.map, id]
    rw [← mk_rotW k (Function.update x (i + k) (G.neighbor (x (i + k)) d)), rotW_update,
      add_sub_cancel_right]
    rfl
  rw [hcomp, ← PMF.map_comp, PMF.uniformOfFintype_map_equiv e]

variable (p) in
/-- The walk on rotation orbits. -/
noncomputable def orbitWalk : MarkovChain (Orbit p A) where
  step v := (wordWalk G (Quotient.out v)).map mk

omit [Fintype A] [DecidableEq A] in
/-- **The walk on orbits is the factor of the walk on words.** -/
theorem orbitWalk_mk : Factor (wordWalk (p := p) G) (orbitWalk p G) mk := fun x => by
  change (wordWalk G (Quotient.out (mk x))).map mk = _
  obtain ⟨k, hk⟩ : (orbitSetoid p A) x (Quotient.out (mk x)) :=
    Quotient.exact (Quotient.out_eq (mk x)).symm
  rw [hk, map_mk_wordWalk_rotW]

end Cslib.RotationOrbit
