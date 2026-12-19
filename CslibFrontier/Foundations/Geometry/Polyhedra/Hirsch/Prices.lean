/-
Copyright (c) 2026 OpenAI, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Polyhedra.Hirsch.Contest

/-!
# Hirsch construction: `Prices`

Formalizes the `Prices` stage of [OpenAI2026Hirsch] on top of `Cslib.Polyhedra`.

## Main definitions

* `Parameters`, `SampleData`, `cost`, `u`, `Locked`, `Prices`, and 1 further entries.

## Main results

* `Prices.upper`, `Prices.locked`, `Prices.pinned`, `Prices.select`.

## Implementation notes

Ported from `OAI.Geometry.Hirsch.Prices` of [OpenAI2026Hirsch] (source revision `3344da5`).

## References

* [OpenAI2026Hirsch]
-/

@[expose] public section

noncomputable section

open Set

namespace Cslib.Polyhedra.Hirsch.Layer

variable {L V : ℕ}

/-- `Parameters` in the `Prices` stage of [OpenAI2026Hirsch]. -/
structure Parameters (code : Bundles L V) where
  /-- Field `M` of `Parameters`. -/
  M : ℝ
  /-- Field `sigma` of `Parameters`. -/
  sigma : ℝ
  /-- Field `mu` of `Parameters`. -/
  mu : ℝ
  /-- Field `eps` of `Parameters`. -/
  eps : ℝ
  /-- Field `lam` of `Parameters`. -/
  lam : ℝ
  /-- Field `delta` of `Parameters`. -/
  delta : ℝ
  /-- Field `K` of `Parameters`. -/
  K : ℝ
  /-- Field `upper` of `Parameters`. -/
  upper : ℝ
  /-- Field `lower` of `Parameters`. -/
  lower : ℝ
  /-- Field `q` of `Parameters`. -/
  q : ℝ
  /-- Field `tau` of `Parameters`. -/
  tau : ℝ
  /-- Field `Mpos` of `Parameters`. -/
  Mpos : 0 < M
  /-- Field `sigpos` of `Parameters`. -/
  sigpos : 0 < sigma
  /-- Field `mupos` of `Parameters`. -/
  mupos : 0 < mu
  /-- Field `epos` of `Parameters`. -/
  epos : 0 < eps
  /-- Field `lpos` of `Parameters`. -/
  lpos : 0 < lam
  /-- Field `lsmall` of `Parameters`. -/
  lsmall : lam ≤ delta / 4
  /-- Field `Kpos` of `Parameters`. -/
  Kpos : 0 < K
  /-- Field `upos` of `Parameters`. -/
  upos : 0 < upper
  /-- Field `qpos` of `Parameters`. -/
  qpos : 0 < q
  /-- Field `qhalf` of `Parameters`. -/
  qhalf : q ≤ 1 / 2
  /-- Field `qsmall` of `Parameters`. -/
  qsmall : q * (2 * upper) ≤ delta / 2
  /-- Field `floorSmall` of `Parameters`. -/
  floorSmall : eps * lam / 4 ≤ mu
  /-- Field `priceSmall` of `Parameters`. -/
  priceSmall : K * eps < 2 * mu
  /-- Field `small` of `Parameters`. -/
  small : mu ≤ tau
  /-- Field `tight` of `Parameters`. -/
  tight : ∀ (e : code.Contest) (u : Values V), (∀ l, u l ≤ upper) →
    code.bid q e u = 0 → ∀ l, code.member e l → -lower ≤ u l

variable {code : Bundles L V} (par : Parameters code)

/-- `SampleData` in the `Prices` stage of [OpenAI2026Hirsch]. -/
structure SampleData where
  /-- Field `cuts` of `SampleData`. -/
  cuts : Finset (Values V)
  /-- Field `site` of `SampleData`. -/
  site : Fin L
  /-- Field `child` of `SampleData`. -/
  child : ℝ
  /-- Field `offset` of `SampleData`. -/
  offset : Fin L → ℝ
  /-- Field `shift` of `SampleData`. -/
  shift : ℝ
  /-- Field `shiftPos` of `SampleData`. -/
  shiftPos : 0 ≤ shift
  /-- Field `shiftSmall` of `SampleData`. -/
  shiftSmall : par.M * (V * shift) ≤ 1
  /-- Field `current` of `SampleData`. -/
  current : -par.delta ≤ offset site + child ∧ offset site + child ≤ -par.delta / 2
  /-- Field `range` of `SampleData`. -/
  range : ∀ s, 0 < offset s + par.K ∧ offset s + par.K ≤ par.upper
  /-- Field `lowPrice` of `SampleData`. -/
  lowPrice : par.eps * (par.lam / 4 - child) + 3 * par.mu ≤ par.tau
  /-- Field `tightPrice` of `SampleData`. -/
  tightPrice : ∀ s, par.eps * (offset s + par.lower) + 3 * par.mu ≤ par.tau
  /-- Field `bounded` of `SampleData`. -/
  bounded : ∀ c ∈ cuts, ∀ l, c l ≤ par.M
  /-- Field `identifies` of `SampleData`. -/
  identifies : ∀ y ∈ (region cuts).body.extremePoints ℝ, code.Identifies site y
  /-- Field `near` of `SampleData`. -/
  near : ∀ x ∈ (region cuts).body, Pinned cuts x par.tau →
    ∃ y ∈ (region cuts).body.extremePoints ℝ,
      (∀ l, x l ≤ par.tau → y l = 0) ∧ ∀ l, y l = 0 → x l < par.sigma / 2

namespace SampleData

variable {par} (data : SampleData par)

/-- Definition `cost` in the `Prices` stage of [OpenAI2026Hirsch]. -/
def cost (p : Values V) (l : Fin V) := p l / par.eps + data.child

/-- Definition `u` in the `Prices` stage of [OpenAI2026Hirsch]. -/
def u (p : Values V) (s : Fin L) (l : Fin V) := data.offset s - p l / par.eps

/-- Definition `Locked` in the `Prices` stage of [OpenAI2026Hirsch]. -/
def Locked (p : Values V) (l : Fin V) : Prop :=
  ∃ e, code.member e l ∧ code.bid par.q e (data.u p e.1) = 0

/-- `Prices` in the `Prices` stage of [OpenAI2026Hirsch]. -/
structure Prices (z p : Values V) : Prop where
  /-- Field `lower` of `Prices`. -/
  lower : ∀ l, -data.shift ≤ z l
  /-- Field `coarse` of `Prices`. -/
  coarse : Expanded data.cuts par.M z
  /-- Field `floor` of `Prices`. -/
  floor : ∀ l, -(par.K * par.eps) ≤ p l
  /-- Field `link` of `Prices`. -/
  link : ∀ l, z l - 3 * par.mu ≤ p l
  /-- Field `contests` of `Prices`. -/
  contests : ∀ e, code.bid par.q e (data.u p e.1) ≤ 0

/-- `Rigid` in the `Prices` stage of [OpenAI2026Hirsch]. -/
structure Rigid (z p : Values V) : Prop where
  /-- Field `pin` of `Rigid`. -/
  pin : ∀ dir : Values V, (∀ l, z l ≤ par.mu → dir l = 0) →
    (∀ l, data.cost p l ≤ par.lam / 4 → dir l = 0) →
    (∀ l, data.Locked p l → dir l = 0) →
    (∀ c ∈ data.cuts, ∀ mask, dot (replace par.M c mask) z = 1 →
      dot (replace par.M c mask) dir = 0) →
    dir = 0
  /-- Field `first` of `Rigid`. -/
  first : ∀ l, z l < par.sigma → z l ≤ par.mu
  /-- Field `second` of `Rigid`. -/
  second : ∀ l, -(3 * par.lam / 4) < data.cost p l → par.lam < data.cost p l
  /-- Field `price` of `Rigid`. -/
  price : ∀ l, z l ≤ par.mu → par.lam < data.cost p l → data.Locked p l

variable {data} {z p : Values V}

/-- Theorem `Prices.upper` in the `Prices` stage of [OpenAI2026Hirsch]. -/
theorem Prices.upper (hf : data.Prices z p) (s : Fin L) (l : Fin V) : data.u p s l ≤ par.upper := by
  have hh : -par.K ≤ p l / par.eps := (le_div_iff₀ par.epos).mpr (by simpa using hf.floor l)
  unfold u
  linarith [(data.range s).2]

/-- Theorem `Prices.locked` in the `Prices` stage of [OpenAI2026Hirsch]. -/
theorem Prices.locked (hf : data.Prices z p) {l : Fin V} (hl : data.Locked p l) :
    z l ≤ par.tau := by
  obtain ⟨e, hm, he⟩ := hl
  have hu := par.tight e _ (hf.upper e.1) he l hm
  unfold u at hu
  have hh : p l / par.eps ≤ data.offset e.1 + par.lower := by linarith
  linarith [(div_le_iff₀ par.epos).mp hh, hf.link l, data.tightPrice e.1]

/-- Theorem `Prices.pinned` in the `Prices` stage of [OpenAI2026Hirsch]. -/
theorem Prices.pinned (hf : data.Prices z p) (hr : data.Rigid z p) :
    Pinned data.cuts (scaled par.M z) par.tau := by
  apply expanded_pinned par.Mpos.le data.bounded hf.coarse (par.mupos.le.trans par.small)
  intro dir hs ha
  refine hr.pin dir (fun l hl => hs l (hl.trans par.small)) ?_ (fun l hl => hs l (hf.locked hl)) ha
  intro l hl
  unfold cost at hl
  have hh : p l / par.eps ≤ par.lam / 4 - data.child := by linarith
  exact hs l (by linarith [(div_le_iff₀ par.epos).mp hh, hf.link l, data.lowPrice])

/-- Theorem `Prices.select` in the `Prices` stage of [OpenAI2026Hirsch]. -/
theorem Prices.select (hf : data.Prices z p) (hr : data.Rigid z p) :
    ∃ l, -par.delta ≤ data.cost p l ∧ data.cost p l ≤ -(3 * par.lam / 4) := by
  have hd := dilation_two par.Mpos.le data.shiftPos hf.lower data.shiftSmall
  have hv := (expanded_iff par.Mpos.le data.bounded).mp hf.coarse
  obtain ⟨y, hy, hsmall, hzero⟩ := data.near _ hv (hf.pinned hr)
  have ht : ∀ e, code.bid par.q e (data.u p e.1) = 0 → ∀ l, code.member e l → y l = 0 := by
    intro e he l hm
    apply hsmall l
    by_contra! hn
    exact (hf.locked ⟨e, hm, he⟩).not_gt
      (scaled_large par.Mpos.le (par.mupos.le.trans par.small) hn)
  obtain ⟨l, hl, hu, hs⟩ :=
    code.select (data.identifies y hy) par.qpos par.qhalf par.upos.le par.qsmall
    (data.u p) hf.upper hf.contests ht
  have he : data.u p data.site l + data.cost p l = data.offset data.site + data.child := by
    unfold u cost
    ring
  refine ⟨l, by linarith [data.current.1], ?_⟩
  by_contra! hn
  have hp := hr.second l hn
  have hz := hr.first l (scaled_small par.Mpos.le hd (hzero l hl))
  obtain ⟨e, hm, ht⟩ := hr.price l hz hp
  exact (hs (by linarith [data.current.2, par.lpos]) e hm).ne ht

end SampleData
end Cslib.Polyhedra.Hirsch.Layer
