/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.MarkovChain.RotationMap
public import CslibFrontier.Probability.MarkovChain.MetricSmoothing
public import CslibFrontier.Probability.PMF.Expect

/-!
# Walks on words and on their rotation orbits

**[OpenAI2026HamiltonianPermanent, proof of Lemma 6.3].** For a regular multigraph `G` on an
alphabet `A`, the walk on words `Fin p → A` updates a uniformly chosen coordinate by one step of
`G`. It is the random walk of a regular multigraph on words (`Cslib.RotationOrbit.wordRot`), so
the uniform law is stationary. Words that differ by a cyclic rotation form *orbits*
(`Cslib.RotationOrbit.Orbit`); the walk commutes with rotations, so it descends to a walk on
orbits (`Cslib.RotationOrbit.orbitWalk`) whose steps are the images of the steps of the walk on
words (`Cslib.RotationOrbit.orbitWalk_mk`). More generally, a chain that is a *factor* of another
along a map inherits stationarity, laziness, powers, and its squared-distance energies are those
of the composite placements (`Cslib.RotationOrbit.Factor`).

## Main definitions

* `Cslib.RotationOrbit.rotW`, `Cslib.RotationOrbit.Orbit`, `Cslib.RotationOrbit.wordRot`,
  `Cslib.RotationOrbit.orbitWalk`.

## Main results

* `Cslib.RotationOrbit.orbitWalk_mk`, `Cslib.RotationOrbit.Factor.pow`,
  `Cslib.RotationOrbit.Factor.lazy`, `Cslib.RotationOrbit.Factor.isStationary`,
  `Cslib.RotationOrbit.Factor.sum_energy`.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, proof of Lemma 6.3
  ][OpenAI2026HamiltonianPermanent]
-/

public section

open Finset Cslib.Probability Cslib.Probability.MarkovChain

namespace Cslib.RotationOrbit

/-! ### Factor chains -/

/-- `Kv` is the factor of `K` along `f`: its step from `f x` is the image of the step of `K` from
`x`. -/
@[expose] def Factor {α β : Type*} (K : MarkovChain α) (Kv : MarkovChain β) (f : α → β) : Prop :=
  ∀ x, Kv (f x) = (K x).map f

namespace Factor

variable {α β : Type*} {K : MarkovChain α} {Kv : MarkovChain β} {f : α → β}

theorem lazy (h : Factor K Kv f) : Factor K.lazy Kv.lazy f := fun x => by
  ext w
  rw [MarkovChain.lazy_apply_eq, h x, ← PMF.pure_map, PMF.map_apply, PMF.map_apply,
    PMF.map_apply, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left,
    ← Summable.tsum_add CompleteLattice.summable CompleteLattice.summable]
  congr 1
  funext a
  rw [MarkovChain.lazy_apply_eq]
  split_ifs <;> simp

theorem pow (h : Factor K Kv f) : ∀ j : ℕ, Factor (K ^ j) (Kv ^ j) f
  | 0 => fun x => by simp [PMF.pure_map]
  | j + 1 => fun x => by
    rw [pow_succ_apply', pow_succ_apply', h x, PMF.bind_map, PMF.map_bind]
    congr 1
    funext y
    exact (pow h j y)

theorem isStationary (h : Factor K Kv f) {μ : PMF α} (hK : K.IsStationary μ) :
    Kv.IsStationary (μ.map f) := by
  change (μ.map f).bind Kv = μ.map f
  rw [PMF.bind_map]
  have : (Kv ∘ f) = fun x => (K x).map f := funext h
  rw [this, ← PMF.map_bind]
  exact congrArg (PMF.map f) hK

/-- **Energies of a factor chain** are the energies of the composite placements. -/
theorem sum_energy [Fintype α] [Fintype β] (h : Factor K Kv f) (μ : PMF α)
    (F : β → β → ℝ) :
    ∑ v, ∑ w, ((μ.map f) v).toReal * (Kv v w).toReal * F v w =
      ∑ x, ∑ y, (μ x).toReal * (K x y).toReal * F (f x) (f y) := by
  have e1 : ∀ v, ∑ w, ((μ.map f) v).toReal * (Kv v w).toReal * F v w =
      ((μ.map f) v).toReal * ∑ w, (Kv v w).toReal * F v w := fun v => by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun w _ => by ring
  simp only [e1]
  rw [Cslib.Probability.PMF.sum_map_mul μ f fun v => ∑ w, (Kv v w).toReal * F v w]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [h x, Cslib.Probability.PMF.sum_map_mul (K x) f (F (f x)), Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ => by ring

end Factor

/-- The random walk of a regular multigraph follows a uniform label. -/
theorem randomWalk_eq {V D : Type*} [Fintype D] [Nonempty D]
    (R : RotationMap V D) (x : V) :
    R.randomWalk x = (PMF.uniformOfFintype D).map (R.neighbor x) := by
  classical
  ext y
  rw [RotationMap.randomWalk_apply, PMF.map_apply, tsum_fintype,
    RotationMap.edgeCount_eq_card_filter]
  simp only [PMF.uniformOfFintype_apply]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  have : (univ.filter fun d => y = R.neighbor x d) = univ.filter fun d => R.neighbor x d = y := by
    ext d; simp [eq_comm]
  rw [this]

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

theorem mk_rotW (k : Fin p) (x : Fin p → A) : mk (rotW k x) = mk x :=
  (Quotient.sound (s := orbitSetoid p A) (by
    change ∃ k', rotW k x = rotW k' x
    exact ⟨k, rfl⟩)).symm

/-- Two words have the same orbit iff one is a rotation of the other. -/
theorem mk_eq_mk_iff {x y : Fin p → A} : mk x = mk y ↔ ∃ k : Fin p, y = rotW k x :=
  Quotient.eq (r := orbitSetoid p A)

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
  rw [randomWalk_eq, randomWalk_eq, PMF.map_comp, PMF.map_comp]
  set e : Fin p × Dg ≃ Fin p × Dg := (Equiv.addRight k).prodCongr (Equiv.refl Dg)
  have hcomp : (mk ∘ (wordRot G).neighbor (rotW k x)) = (mk ∘ (wordRot G).neighbor x) ∘ e := by
    funext q
    obtain ⟨i, d⟩ := q
    simp only [Function.comp_apply, wordRot_neighbor, e, Equiv.prodCongr_apply,
      Equiv.coe_addRight, Equiv.coe_refl, Prod.map, id]
    rw [← mk_rotW k (Function.update x (i + k) (G.neighbor (x (i + k)) d)), rotW_update,
      add_sub_cancel_right]
    rfl
  rw [hcomp, ← PMF.map_comp]
  congr 1
  ext q
  rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single (e.symm q)]
  · simp
  · intro b _ hb
    have : q ≠ e b := fun h => hb (by rw [h, Equiv.symm_apply_apply])
    simp [this]
  · simp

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
