/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.PMF
public import Mathlib.Probability.Independence.Basic
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.Product
import CslibFrontier.Probability.Uniform

/-!
# Independent observables of a PMF

Two observables `X` and `Y` of `ν : PMF Ω` are independent exactly when the law of `(X, Y)` is
the law of `X` paired with an independent draw from the law of `Y`. For countable codomains, this
factorization is equivalent to Mathlib's `IndepFun X Y ν.toMeasure`.

`IndepUniform ν X Y` is the special case in which the law of `Y` is uniform. Security statements
use it for a value that is uniform and independent of an adversary's view.

## Main definitions

* `Cslib.Probability.PMF.IndepUniform`: `Y` is uniform and independent of `X` under `ν`.

## Main results

* `Cslib.Probability.PMF.indepFun_iff_map_pair_eq_bind`: factorization of the joint PMF is
  Mathlib's measure-theoretic independence.
* `Cslib.Probability.PMF.map_bind_pair_eq_of_fixed_second`: a second-stage law that retains the
  first observation and samples from a fixed distribution gives independent observations.
* `Cslib.Probability.PMF.IndepUniform.map_snd`: the second observable is uniform.
* `Cslib.Probability.PMF.IndepUniform.of_shift`: under the uniform law on a finite additive group,
  an observable that a family of translations shifts by `c` is uniform and independent of every
  observable those translations fix.
* `Cslib.Probability.PMF.indepUniform_iff`: `IndepUniform` is independence together with a uniform
  law for `Y`.
-/

public section

namespace Cslib.Probability.PMF

open MeasureTheory ProbabilityTheory

variable {Ω α β : Type*}

/-- If each second-stage law reports the first-stage observation and an independent draw from
`q`, the joint observations have the product law of `p.map first` and `q`. -/
theorem map_bind_pair_eq_of_fixed_second {Ω' : Type*} (p : PMF Ω) (k : Ω → PMF Ω')
    (observe : Ω' → α × β) (first : Ω → α) (q : PMF β)
    (h : ∀ z ∈ p.support, (k z).map observe = q.map (first z, ·)) :
    (p.bind k).map observe = (p.map first).bind fun a => q.map (a, ·) := by
  rw [PMF.map_bind, PMF.bind_map]
  exact PMF.bind_congr_on_support _ _ _ h

/-- A factorization of the joint PMF is Mathlib's measure-theoretic independence. -/
theorem indepFun_iff_map_pair_eq_bind
    [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSingletonClass α] [MeasurableSingletonClass β]
    [Countable α] [Countable β]
    (p : PMF Ω) {f : Ω → α} {g : Ω → β} (hf : Measurable f) (hg : Measurable g) :
    IndepFun f g p.toMeasure ↔
      p.map (fun ω => (f ω, g ω)) = (p.map f).bind (fun a => (p.map g).map (fun b => (a, b))) := by
  rw [indepFun_iff_map_prod_eq_prod_map_map hf.aemeasurable hg.aemeasurable,
    PMF.toMeasure_map _ _ (hf.prodMk hg), PMF.toMeasure_map _ _ hf, PMF.toMeasure_map _ _ hg,
    ← toMeasure_bind_pair, PMF.toMeasure_inj]

/-- `Y` is uniform and independent of `X` under `ν`: drawing `ω ← ν` and reporting `(X ω, Y ω)`
is the same as drawing `X ω` and then an independent uniform `Y`. -/
structure IndepUniform [Fintype β] [Nonempty β] (ν : PMF Ω) (X : Ω → α) (Y : Ω → β) : Prop where
  /-- The joint law of `(X, Y)` is the law of `X` paired with an independent uniform draw. -/
  map_pair_eq : ν.map (fun ω => (X ω, Y ω)) =
    (ν.map X).bind fun x => (PMF.uniformOfFintype β).map (x, ·)

namespace IndepUniform

variable [Fintype β] [Nonempty β] {ν : PMF Ω} {X : Ω → α} {Y : Ω → β}

/-- The second observable of `IndepUniform ν X Y` is uniform. -/
theorem map_snd (h : IndepUniform ν X Y) : ν.map Y = PMF.uniformOfFintype β := by
  have hY : ν.map Y = (ν.map fun ω => (X ω, Y ω)).map Prod.snd := by
    rw [PMF.map_comp]
    rfl
  rw [hY, h.map_pair_eq, PMF.map_bind]
  simp only [PMF.map_comp, Function.comp_def]
  exact (congrArg (ν.map X).bind (funext fun _ => PMF.map_id _)).trans (PMF.bind_const _ _)

/-- **Shift criterion.** Under the uniform law on a finite additive group `Ω`, suppose that
translating by `shift c` leaves the observable `X` unchanged and adds `c` to the observable `Y`.
Then `Y` is uniform and independent of `X`. Secrecy proofs use it with `X` the adversary's view
and `shift c` a perturbation of the secret randomness that the view cannot see. -/
theorem of_shift {Ω : Type*} [Fintype Ω] [AddGroup Ω] [AddGroup β]
    {X : Ω → α} {Y : Ω → β} (shift : β → Ω)
    (hX : ∀ ω c, X (ω + shift c) = X ω) (hY : ∀ ω c, Y (ω + shift c) = Y ω + c) :
    IndepUniform (PMF.uniformOfFintype Ω) X Y := by
  refine ⟨?_⟩
  calc (PMF.uniformOfFintype Ω).map (fun ω => (X ω, Y ω))
      = (PMF.uniformOfFintype β).bind (fun _ =>
          (PMF.uniformOfFintype Ω).map (fun ω => (X ω, Y ω))) :=
        (PMF.bind_const _ _).symm
    _ = (PMF.uniformOfFintype β).bind (fun c =>
          (PMF.uniformOfFintype Ω).map (fun ω => (X (ω + shift c), Y (ω + shift c)))) := by
        congr 1 with c : 1
        conv_lhs => rw [← uniformOfFintype_map_add_right (shift c), PMF.map_comp]
        rfl
    _ = (PMF.uniformOfFintype Ω).bind (fun ω =>
          (PMF.uniformOfFintype β).map (fun c => (X ω, Y ω + c))) := by
        simp_rw [hX, hY, ← PMF.bind_pure_comp]
        exact PMF.bind_comm _ _ _
    _ = ((PMF.uniformOfFintype Ω).map X).bind (fun x =>
          (PMF.uniformOfFintype β).map (fun c => (x, c))) := by
        rw [PMF.bind_map]
        congr 1 with ω : 1
        change (PMF.uniformOfFintype β).map (fun c => (X ω, Y ω + c)) =
          (PMF.uniformOfFintype β).map (fun c => (X ω, c))
        conv_rhs => rw [← uniformOfFintype_map_add_left (Y ω), PMF.map_comp]
        rfl

end IndepUniform

/-- `IndepUniform ν X Y` is Mathlib's independence of `X` and `Y` together with a uniform law for
`Y`. -/
theorem indepUniform_iff [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSingletonClass α] [MeasurableSingletonClass β] [Countable α] [Fintype β]
    [Nonempty β] {ν : PMF Ω} {X : Ω → α} {Y : Ω → β} (hX : Measurable X) (hY : Measurable Y) :
    IndepUniform ν X Y ↔ IndepFun X Y ν.toMeasure ∧ ν.map Y = PMF.uniformOfFintype β := by
  rw [indepFun_iff_map_pair_eq_bind ν hX hY]
  refine ⟨fun h => ⟨?_, h.map_snd⟩, fun ⟨h, hU⟩ => ⟨?_⟩⟩
  · rw [h.map_snd]
    exact h.map_pair_eq
  · rw [h, hU]

end Cslib.Probability.PMF
