/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (addition to `Cslib/Probability/PMF.lean`)

public import CslibFrontier.Init
public import Cslib.Probability.PMF

/-!
# Functoriality and marginal projections for discrete distributions

Pointwise laws for `PMF.map` and marginal identities complementing
`Cslib.Probability.PMF.map_fst_bind_pair` in `CslibFrontier.Probability.PMF.Map`. Paired laws here
use first-stage-first `(a, ·)` order, distinct from the observation-first `(·, v)` lemmas in
`CslibFrontier.Probability.Divergence.Pi`.

## Main results

* `Cslib.Probability.PMF.map_fst_apply`, `Cslib.Probability.PMF.map_snd_apply`: pointwise masses of
  the two coordinate marginals.
* `Cslib.Probability.PMF.map_map_eq_self`: `(p.map f).map g = p` whenever `g` is a left inverse of
  `f`.
* `Cslib.Probability.PMF.map_map_eq_map`: `(p.map f).map g = p.map k` whenever `g ∘ f = k`
  pointwise.
* `Cslib.Probability.PMF.map_snd_bind_pair`, `Cslib.Probability.PMF.map_snd_bind_pair_const`:
  second marginal of `p.bind fun a => (f a).map (a, ·)` and its independent case.
* `Cslib.Probability.PMF.bind_map_const`: marginalizing out a second stage whose map depends only on
  the first draw recovers `p.map f`.
-/

public section

namespace Cslib.Probability.PMF

variable {α β γ : Type*}

/-- The first marginal is the sum of the corresponding joint slice. -/
theorem map_fst_apply (joint : PMF (α × β)) (a : α) :
    (joint.map Prod.fst) a = ∑' b, joint (a, b) := by
  classical
  rw [PMF.map_apply, tsum_prod']
  rw [tsum_eq_single a]
  · simp
  · intro x hx
    simp [Ne.symm hx]

/-- The second marginal is the sum of the corresponding joint slice. -/
theorem map_snd_apply (joint : PMF (α × β)) (b : β) :
    (joint.map Prod.snd) b = ∑' a, joint (a, b) := by
  classical
  simp only [PMF.map_apply, tsum_prod', tsum_ite_eq']

/-- Mapping by `f` and then by a left inverse `g` recovers the original distribution. -/
theorem map_map_eq_self (p : PMF α) {f : α → β} {g : β → α} (h : ∀ a, g (f a) = a) :
    (p.map f).map g = p :=
  (PMF.map_comp f p g).trans ((congrArg p.map (funext h)).trans (PMF.map_id p))

/-- Collapsing two consecutive `PMF.map`s along a pointwise identity `∀ a, g (f a) = k a`. -/
theorem map_map_eq_map (p : PMF α) {f : α → β} {g : β → γ} {k : α → γ} (h : ∀ a, g (f a) = k a) :
    (p.map f).map g = p.map k :=
  (PMF.map_comp f p g).trans (congrArg p.map (funext h))

/-- Second marginal of a paired two-stage experiment `p.bind fun a => (f a).map (a, ·)`. -/
theorem map_snd_bind_pair (p : PMF α) (f : α → PMF β) :
    (p.bind fun a => (f a).map (a, ·)).map Prod.snd = p.bind f :=
  (PMF.map_bind ..).trans (congrArg p.bind (funext fun a => map_map_eq_self (f a) fun _ => rfl))

/-- Second marginal of an independent pairing `p.bind fun a => q.map (a, ·)`. -/
theorem map_snd_bind_pair_const (p : PMF α) (q : PMF β) :
    (p.bind fun a => q.map (a, ·)).map Prod.snd = q :=
  (map_snd_bind_pair p fun _ => q).trans (PMF.bind_const p q)

/-- Sampling a second stage `q a` and returning `f a` independent of the second outcome has the same
distribution as `p.map f`. -/
theorem bind_map_const (p : PMF α) (q : α → PMF β) (f : α → γ) :
    (p.bind fun a => (q a).map fun _ => f a) = p.map f :=
  (congrArg p.bind (funext fun a => PMF.map_const (q a) (f a))).trans (PMF.bind_pure_comp f p)

end Cslib.Probability.PMF
