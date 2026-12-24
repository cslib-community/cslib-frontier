/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (addition to `Cslib/Probability/StatisticalDistance.lean`)

public import CslibFrontier.Init
public import Cslib.Probability.StatisticalDistance
import CslibFrontier.Probability.PMF.SupportTsum
import CslibFrontier.Probability.StatisticalDistance

/-!
# Mixture bounds for finite statistical distance

Paired-mixture and right-bind inequalities for finite statistical distance `dist` on `PMF`:
discarding a shared mixing draw from paired mixtures cannot increase statistical distance
(`dist_bind_right_le_pair`), so the distance between two mixtures `p.bind f` and `p.bind g` is at
most the `p`-weighted average conditional distance (`dist_bind_right_le`) and at most any uniform
upper bound holding on `p.support` (`dist_bind_right_le_of_le`).

## Main results

* `Cslib.Probability.PMF.dist_bind_right_le_pair`: discarding the shared sample from paired
  mixtures cannot increase statistical distance.
* `Cslib.Probability.PMF.dist_bind_right_le`: statistical distance between two mixtures with a
  common mixing law is at most the weighted average of their conditional distances.
* `Cslib.Probability.PMF.dist_bind_right_le_of_le`: uniform pointwise distance bound across a
  shared `PMF.bind` mixing law.
-/

public section

namespace Cslib.Probability.PMF

variable {α β : Type*}

/-- Marginalizing the shared first draw from paired mixtures cannot increase statistical
distance. -/
theorem dist_bind_right_le_pair [Fintype α] [Fintype β] (p : PMF α) (f g : α → PMF β) :
    dist (p.bind f) (p.bind g) ≤
      dist (p.bind fun a => (f a).map (a, ·)) (p.bind fun a => (g a).map (a, ·)) := by
  simpa only [PMF.map_bind, PMF.map_comp, Prod.snd_comp_mk, PMF.map_id] using
    dist_map_le (p.bind fun a => (f a).map (a, ·)) (p.bind fun a => (g a).map (a, ·)) Prod.snd

/-- **Mixture averaging**: the statistical distance between two mixtures with a shared mixing law
`p` is at most the `p`-weighted average conditional distance. -/
theorem dist_bind_right_le [Fintype α] [Fintype β] (p : PMF α) (f g : α → PMF β) :
    dist (p.bind f) (p.bind g) ≤ ∑ a, (p a).toReal * dist (f a) (g a) :=
  (dist_bind_right_le_pair p f g).trans_eq (dist_bind_pair p f g)

/-- If two kernels `f, g : α → PMF β` are within statistical distance `δ` on every supported
outcome of `p`, then the mixtures `p.bind f` and `p.bind g` are within statistical distance `δ`. -/
theorem dist_bind_right_le_of_le [Finite α] [Fintype β] (p : PMF α) (f g : α → PMF β)
    {δ : ℝ} (h : ∀ a ∈ p.support, dist (f a) (g a) ≤ δ) :
    dist (p.bind f) (p.bind g) ≤ δ := by
  cases nonempty_fintype α
  exact ((dist_bind_right_le p f g).trans (sum_toReal_mul_mono_support p h)).trans_eq
    (by rw [← Finset.sum_mul, sum_toReal, one_mul])

end Cslib.Probability.PMF
