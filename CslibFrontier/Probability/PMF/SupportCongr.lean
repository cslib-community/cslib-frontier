/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (addition to `Cslib/Probability/PMF.lean`)

public import CslibFrontier.Init
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
import CslibFrontier.Probability.PMF.Bind

/-!
# Support quantifiers and support-conditioned monad laws for `PMF`

Universal quantifier transfer across `PMF.pure` and `PMF.map` (complementing
`Cslib.Probability.PMF.forall_mem_support_bind` in `CslibFrontier.Probability.PMF.Support`),
together with support-conditioned congruence and collapse laws combining `PMF.bind`, `PMF.map`,
and `Cslib.Probability.PMF.bind_congr_on_support` without intermediate `Function.comp` rewrites.

## Main results

* `Cslib.Probability.PMF.forall_mem_support_pure`, `Cslib.Probability.PMF.forall_mem_support_map`:
  universal quantification over the support of `PMF.pure` and `PMF.map`.
* `Cslib.Probability.PMF.bind_eq_const_on_support`, `Cslib.Probability.PMF.bind_eq_map_on_support`:
  a two-stage experiment whose continuation is constant or pure on `p.support` collapses to that
  constant distribution or pushforward.
* `Cslib.Probability.PMF.bind_map_congr_on_support`,
  `Cslib.Probability.PMF.map_bind_congr_on_support`,
  `Cslib.Probability.PMF.bind_bind_congr_on_support`,
  `Cslib.Probability.PMF.map_bind_eq_bind_map_on_support`,
  `Cslib.Probability.PMF.bind_map_eq_const_on_support`: support-conditioned congruence and
  collapse across `PMF.map` and `PMF.bind`.
-/

public section

namespace Cslib.Probability.PMF

variable {α β γ δ : Type*}

/-- A predicate holds on the support of `PMF.pure a` iff it holds at `a`. -/
theorem forall_mem_support_pure {a : α} {P : α → Prop} :
    (∀ b ∈ (PMF.pure a).support, P b) ↔ P a :=
  PMF.support_pure a ▸ Set.forall_mem_singleton

/-- A predicate holds on the support of `p.map f` iff it holds at `f a` for every
`a ∈ p.support`. -/
theorem forall_mem_support_map {p : PMF α} {f : α → β} {P : β → Prop} :
    (∀ b ∈ (p.map f).support, P b) ↔ ∀ a ∈ p.support, P (f a) :=
  PMF.support_map f p ▸ Set.forall_mem_image

/-- A two-stage experiment equals `q` whenever every continuation on `p.support` equals `q`. -/
theorem bind_eq_const_on_support {p : PMF α} {f : α → PMF β} {q : PMF β}
    (h : ∀ a ∈ p.support, f a = q) : p.bind f = q :=
  (bind_congr_on_support p f (fun _ => q) h).trans (PMF.bind_const p q)

/-- A two-stage experiment equals `p.map g` whenever every supported continuation is
`PMF.pure (g a)`. -/
theorem bind_eq_map_on_support {p : PMF α} {f : α → PMF β} {g : α → β}
    (h : ∀ a ∈ p.support, f a = PMF.pure (g a)) : p.bind f = p.map g :=
  (bind_congr_on_support p f (PMF.pure ∘ g) h).trans (PMF.bind_pure_comp g p)

/-- Binding after `p.map f` equals `p.bind k` whenever `g (f a) = k a` on `p.support`. -/
theorem bind_map_congr_on_support {p : PMF α} {f : α → β} {g : β → PMF γ} {k : α → PMF γ}
    (h : ∀ a ∈ p.support, g (f a) = k a) : (p.map f).bind g = p.bind k :=
  (PMF.bind_map p f g).trans (bind_congr_on_support p (g ∘ f) k h)

/-- Mapping after `p.bind f` equals `p.bind k` whenever `(f a).map g = k a` on `p.support`. -/
theorem map_bind_congr_on_support {p : PMF α} {f : α → PMF β} {g : β → γ} {k : α → PMF γ}
    (h : ∀ a ∈ p.support, (f a).map g = k a) : (p.bind f).map g = p.bind k :=
  (PMF.map_bind p f g).trans (bind_congr_on_support p (fun a => (f a).map g) k h)

/-- Reassociating `(p.bind f).bind g` equals `p.bind k` whenever `(f a).bind g = k a` on
`p.support`. -/
theorem bind_bind_congr_on_support {p : PMF α} {f : α → PMF β} {g : β → PMF γ} {k : α → PMF γ}
    (h : ∀ a ∈ p.support, (f a).bind g = k a) : (p.bind f).bind g = p.bind k :=
  (PMF.bind_bind p f g).trans (bind_congr_on_support p (fun a => (f a).bind g) k h)

/-- Commuting `PMF.map` and `PMF.bind` on `p.support`: `(p.bind f).map g = (p.map h).bind k`
whenever `(f a).map g = k (h a)` for every `a ∈ p.support`. -/
theorem map_bind_eq_bind_map_on_support {p : PMF α} {f : α → PMF β} {g : β → δ}
    {h : α → γ} {k : γ → PMF δ} (hfg : ∀ a ∈ p.support, (f a).map g = k (h a)) :
    (p.bind f).map g = (p.map h).bind k :=
  (map_bind_congr_on_support hfg).trans (PMF.bind_map p h k).symm

/-- Binding after `p.map f` equals a constant distribution `q` whenever `g (f a) = q` on
`p.support`. -/
theorem bind_map_eq_const_on_support {p : PMF α} {f : α → β} {g : β → PMF γ} {q : PMF γ}
    (h : ∀ a ∈ p.support, g (f a) = q) : (p.map f).bind g = q :=
  (PMF.bind_map p f g).trans (bind_eq_const_on_support h)

end Cslib.Probability.PMF
