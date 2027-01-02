/-
Copyright (c) 2027 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.Uniform.Fiber
import CslibFrontier.Tactic.UniformRelabel
import Mathlib.Algebra.Group.Units.Equiv

/-!
# Observing a uniform solution of an additive equation

A dealer samples a uniform solution of `f x = y`. An observer sees `obs x` and a proposed
release policy reveals `leak y`. To test whether the release suffices to reproduce the
observation law, it is enough to compare two subgroups of the target. A change in the target
is invisible exactly when it lifts to a change of the solution in the kernel of `obs`.

For applications to independent approvals of linear queries, `obs` can collect all the replies
for a fixed list of approved rows. The results here concern a fixed observation, with no
running time claim or assumption that the groups commute.

## Main results

* `uniformOfFintype_map_fiber_eq_iff` compares two nonempty fibers without surjectivity.
* `exists_shifted_section_observation_iff` characterizes when one family of laws indexed
  by the released value works simultaneously for every target.

## References

Independent formulation for the linear query release problem, using the shifted section law
in `CslibFrontier.Probability.Uniform.Fiber`.
-/

public section

namespace Cslib.Probability.PMF

variable {G H K L : Type*} [AddGroup G] [AddGroup H] [AddGroup K] [AddGroup L]

/-- Observations of uniform solutions above `f x` and `f y` have equal laws exactly when
the target difference is the image of an unobservable change of solution. -/
theorem uniformOfFintype_map_fiber_eq_iff (f : G →+ H) [Fintype f.ker] (obs : G →+ K)
    (x y : G) :
    (uniformOfFintype f.ker).map (fun k => obs (x + k.val)) =
        (uniformOfFintype f.ker).map (fun k => obs (y + k.val)) ↔
      f x - f y ∈ obs.ker.map f := by
  constructor
  · intro h
    have hx : obs x ∈ ((uniformOfFintype f.ker).map (fun k => obs (x + k.val))).support := by
      refine (PMF.mem_support_map_iff _ _ _).mpr
        ⟨0, mem_support_uniformOfFintype _, ?_⟩
      change obs (x + 0) = obs x
      rw [add_zero]
    rw [h] at hx
    obtain ⟨k, _, hk⟩ := (PMF.mem_support_map_iff _ _ _).mp hx
    have hfk : f k.val = 0 := k.property
    refine ⟨x - (y + k.val), ?_, ?_⟩
    · change obs (x - (y + k.val)) = 0
      rw [map_sub, hk, sub_self]
    · rw [map_sub, map_add, hfk, add_zero]
  · rintro ⟨d, hd, hfd⟩
    have hd0 : obs d = 0 := hd
    let t : f.ker := ⟨-(d + y) + x, by
      change f (-(d + y) + x) = 0
      rw [map_add, map_neg, map_add, hfd, sub_add_cancel, neg_add_cancel]⟩
    relabel_uniform (Equiv.addLeft t) with k
    change obs (x + k.val) = obs (y + ((-(d + y) + x) + k.val))
    simp only [map_add, map_neg, hd0, zero_add, add_assoc, add_neg_cancel_left]

/-- For a surjective equation with any section, the observation law of the uniformly
shifted solution factors through `leak` precisely when every change hidden by `leak` lifts
through `f` to a change hidden by `obs`. The release map need not be surjective. -/
theorem exists_shifted_section_observation_iff [Fintype G] (f : G →+ H) (s : H → G)
    (hs : Function.RightInverse s f) (obs : G →+ K) (leak : H →+ L) :
    (∃ law : L → PMF K, ∀ y : H,
      (uniformOfFintype G).map (fun r => obs (s (y - f r) + r)) = law (leak y)) ↔
      leak.ker ≤ obs.ker.map f := by
  classical
  let view (y : H) := (uniformOfFintype G).map (fun r => obs (s (y - f r) + r))
  have hfiber (y : H) : view y =
      (uniformOfFintype f.ker).map (fun k => obs (s y + k.val)) := by
    simpa only [view, PMF.map_comp, Function.comp_def] using congrArg (PMF.map obs)
      (uniformOfFintype_map_shifted_section_snd f s hs y (s y) (hs y))
  have hview (y z : H) : view y = view z ↔ y - z ∈ obs.ker.map f := by
    rw [hfiber y, hfiber z, uniformOfFintype_map_fiber_eq_iff f obs (s y) (s z), hs y, hs z]
  change (∃ law : L → PMF K, ∀ y, view y = law (leak y)) ↔ _
  constructor
  · rintro ⟨law, hlaw⟩ y hy
    have hy0 : leak y = 0 := hy
    have heq : view y = view 0 := by rw [hlaw y, hlaw 0, hy0, map_zero]
    simpa only [sub_zero] using (hview y 0).mp heq
  · intro h
    refine ⟨fun z => view (Function.invFun leak z), fun y => (hview _ _).mpr ?_⟩
    apply h
    change leak (y - Function.invFun leak (leak y)) = 0
    rw [map_sub, Function.apply_invFun_apply (f := leak) (a := y), sub_self]

-- Revealing nothing cannot reproduce the identity observation of singleton fibers.
private example [Fintype G] [Nontrivial G] :
    ¬ ∃ law : G → PMF G, ∀ y : G,
      (uniformOfFintype G).map (fun r => (y - r) + r) = law 0 := by
  intro h
  have hle := (exists_shifted_section_observation_iff (AddMonoidHom.id G) id
    (fun _ => rfl) (AddMonoidHom.id G) (0 : G →+ G)).mp h
  obtain ⟨y, hy⟩ := exists_ne (0 : G)
  obtain ⟨x, hx, hxy⟩ := hle (show y ∈ (0 : G →+ G).ker from rfl)
  exact hy ((show x = y from hxy).symm.trans (show x = 0 from hx))

end Cslib.Probability.PMF
