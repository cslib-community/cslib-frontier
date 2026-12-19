/-
Copyright (c) 2026 OpenAI, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Polyhedra.Hirsch.Scene

/-!
# Hirsch construction: `Panels`

Formalizes the `Panels` stage of [OpenAI2026Hirsch] on top of `Cslib.Polyhedra`.

## Main definitions

* `Line`, `const`, `Probe`, `Panel`, `Feasible`, `Stops`, and 8 further entries.

## Main results

* `silent`, `size_pos`, `gap_low`.

## Implementation notes

Ported from `OAI.Geometry.Hirsch.Panels` of [OpenAI2026Hirsch] (source revision `3344da5`).

## References

* [OpenAI2026Hirsch]
-/

@[expose] public section

noncomputable section

open Set

namespace Cslib.Polyhedra.Hirsch.Layer

open Forest

/-- `Line` in the `Panels` stage of [OpenAI2026Hirsch]. -/
structure Line where
  /-- Field `slope` of `Line`. -/
  slope : ℝ
  /-- Field `offset` of `Line`. -/
  offset : ℝ

instance : CoeFun Line (fun _ => ℝ → ℝ) := ⟨fun f x => f.slope * x + f.offset⟩

namespace Line

/-- Definition `const` in the `Panels` stage of [OpenAI2026Hirsch]. -/
def const (a : ℝ) : Line := ⟨0, a⟩
instance : Add Line := ⟨fun f g => ⟨f.slope + g.slope, f.offset + g.offset⟩⟩
instance : SMul ℝ Line := ⟨fun a f => ⟨a * f.slope, a * f.offset⟩⟩

@[simp] theorem const_apply (a x : ℝ) : const a x = a := by change 0 * x + a=a; ring
@[simp] theorem add_apply (f g : Line) (x : ℝ) : (f + g) x = f x + g x := by
  change (f.slope + g.slope) * x + (f.offset + g.offset) = (f.slope * x + f.offset) +
    (g.slope * x + g.offset)
  ring
@[simp] theorem smul_apply (a : ℝ) (f : Line) (x : ℝ) : (a • f) x = a * f x := by
  change (a * f.slope) * x + a * f.offset = a * (f.slope * x + f.offset)
  ring

end Line

variable {I : Type*} {L V h B N : ℕ} {code : Bundles L V}

/-- Definition `Probe` in the `Panels` stage of [OpenAI2026Hirsch]. -/
abbrev Probe (N B : ℕ) := Fin N × Fin B

/-- `Panel` in the `Panels` stage of [OpenAI2026Hirsch]. -/
structure Panel (I : Type*) (B V : ℕ) (i : I) where
  /-- Field `Row` of `Panel`. -/
  Row : Type
  [finite : Fintype Row]
  /-- Field `coeff` of `Panel`. -/
  coeff : Row → Form I B V
  /-- Field `rhs` of `Panel`. -/
  rhs : Row → Line
  /-- Field `mono` of `Panel`. -/
  mono : ∀ r, Monotone (coeff r)
  /-- Field `pos` of `Panel`. -/
  pos : ∀ r, 0 < coeff r 1
  /-- Field `individual` of `Panel`. -/
  individual : ∀ role pos, ∃ r, coeff r = LinearMap.proj (i, role, pos)
  /-- Field `localizes` of `Panel`. -/
  localizes : ∀ r, ∃ b : Fin B, ∀ x, (∀ pos, x (i, none, pos) = 0 ∧ x (i, some b, pos) = 0) →
    coeff r x = 0

attribute [instance] Panel.finite

namespace Panel

variable {i : I} (panel : Panel I B V i)

/-- Definition `Feasible` in the `Panels` stage of [OpenAI2026Hirsch]. -/
def Feasible (time : ℝ) (x : Space I B V) : Prop := ∀ r, panel.rhs r time ≤ panel.coeff r x
/-- Definition `Stops` in the `Panels` stage of [OpenAI2026Hirsch]. -/
def Stops (time : ℝ) (x dir : Space I B V) : Prop :=
  ∀ r, panel.coeff r x = panel.rhs r time → panel.coeff r dir = 0

/-- Theorem `silent` in the `Panels` stage of [OpenAI2026Hirsch]. -/
theorem silent {time : ℝ} {x dir : Space I B V} (hs : Silent dir i) : panel.Stops time x dir := by
  intro r _
  obtain ⟨b, hb⟩ := panel.localizes r
  exact hb _ (fun pos => ⟨hs none pos, hs (some b) pos⟩)

/-- Definition `Leaf` in the `Panels` stage of [OpenAI2026Hirsch]. -/
def Leaf (time shift : ℝ) (b : Fin B) : Prop :=
  ∀ x, panel.Feasible time x →
    (∀ pos d, d ≠ b → 1 < terminal i d pos x - shift) ∧
    ((∀ pos, shift ≤ terminal i b pos x) → ∀ f, panel.Stops time x (impulse i b 0 0 f 0))

/-- Definition `Internal` in the `Panels` stage of [OpenAI2026Hirsch]. -/
def Internal {par : Parameters code} (time shift : ℝ) (b : Fin B) (data : SampleData par) : Prop :=
  ∀ x, panel.Feasible time x →
    let z := fun l => W i l x - shift / 2 - data.shift
    let p := fun l => P i l x - shift
    let value := fun pos d => base i pos x + terminal i d pos x - shift
    data.Prices z p ∧
    (∀ l d, d ≠ b → z l ≤ value (false, l) d) ∧
    (∀ l d, d ≠ b → par.eps * (data.cost p l + par.lam) ≤ value (true, l) d) ∧
    ((∀ pos, 0 < value pos b) → ∀ w v f g, data.Motion z p w v f g →
      panel.Stops time x (impulse i b w v f g))

end Panel

/-- `Plan` in the `Panels` stage of [OpenAI2026Hirsch]. -/
structure Plan (tree : Forest I (Fin V) h) (code : Bundles L V) (ep : Episodes N) (B C : ℕ) where
  /-- Field `time` of `Plan`. -/
  time : Probe N B → ℝ
  /-- Field `interior` of `Plan`. -/
  interior : ∀ t, time t ∈ Ioo (ep.left t.1) (ep.right t.1)
  /-- Field `panel` of `Plan`. -/
  panel : ∀ i, Panel I B V i
  /-- Field `rows` of `Plan`. -/
  rows : ∀ i, Fintype.card (panel i).Row ≤ C * N * B ^ 2
  /-- Field `par` of `Plan`. -/
  par : I → Parameters code
  /-- Field `shift` of `Plan`. -/
  shift : I → Probe N B → ℝ
  /-- Field `tangent` of `Plan`. -/
  tangent : I → Probe N B → Line
  /-- Field `touches` of `Plan`. -/
  touches : ∀ i t, tangent i t (time t) = shift i t
  /-- Field `below` of `Plan`. -/
  below : ∀ i s t, tangent i s (time t) ≤ shift i t
  /-- Field `root` of `Plan`. -/
  root : ∀ i, tree.depth i = 0 → ∀ t, shift i t = 0
  /-- Field `margin` of `Plan`. -/
  margin : ∀ i j l, tree.path i = (j, l) :: tree.path j →
    10 * (par j).delta < if tree.depth i < h then (par i).allow else 1 / 2
  /-- Field `data` of `Plan`. -/
  data : ∀ i, tree.depth i < h → Probe N B → SampleData (par i)
  /-- Field `child` of `Plan`. -/
  child : ∀ i j l (he : tree.path i = (j, l) :: tree.path j) t,
    (data j (Network.parent_bound he) t).child = shift i t
  /-- Field `leaf` of `Plan`. -/
  leaf : ∀ i, ¬tree.depth i < h → ∀ t, (panel i).Leaf (time t) (shift i t) t.2
  /-- Field `internal` of `Plan`. -/
  internal : ∀ i hi t, (panel i).Internal (time t) (shift i t) t.2 (data i hi t)

namespace Plan

variable {tree : Forest I (Fin V) h} {ep : Episodes N} {C : ℕ} (plan : Plan tree code ep B C)

/-- Definition `size` in the `Panels` stage of [OpenAI2026Hirsch]. -/
def size (i : I) := if tree.depth i < h then (plan.par i).allow else (1 / 2 : ℝ)
/-- Theorem `size_pos` in the `Panels` stage of [OpenAI2026Hirsch]. -/
theorem size_pos (i : I) : 0 < plan.size i := by
  unfold size
  split
  · exact (plan.par i).allow_pos
  · norm_num

/-- Definition `price` in the `Panels` stage of [OpenAI2026Hirsch]. -/
def price (t : Probe N B) (x : Space I B V) (i : I) (l : Fin V) := P i l x - plan.shift i t

/-- Definition `net` in the `Panels` stage of [OpenAI2026Hirsch]. -/
def net (t : Probe N B) (x : Space I B V) : Network tree code where
  par := plan.par
  cost i := if hi : tree.depth i < h then (plan.data i hi t).cost (plan.price t x i) else 0
  size := plan.size
  positive := plan.size_pos
  internal i hi := by simp [size, hi]
  margin := plan.margin

/-- Definition `eps` in the `Panels` stage of [OpenAI2026Hirsch]. -/
def eps (i : I) := (plan.par i).eps

/-- Definition `gap` in the `Panels` stage of [OpenAI2026Hirsch]. -/
def gap (i : I) (pos : Position V) (k : ℕ) :=
  if k = 0 then if tree.depth i < h then
    if pos.1 then (plan.par i).allow else (plan.par i).mu
    else 1
  else plan.eps (tree.node i k) * (plan.par (tree.node i k)).delta

/-- Theorem `gap_low` in the `Panels` stage of [OpenAI2026Hirsch]. -/
theorem gap_low (i : I) (pos : Position V) {k : ℕ} (hk : k ≤ tree.depth i) :
    plan.size (tree.node i k) ≤ plan.gap i pos k := by
  cases k with
  | zero =>
    change plan.size i ≤ plan.gap i pos 0
    by_cases hi : tree.depth i < h
    · simp only [gap, size, hi, ↓reduceIte]
      split
      · rfl
      · exact (plan.par i).floorSmall
    · norm_num [gap, size, hi]
  | succ k =>
    have hi := Network.parent_bound (tree.step_node i hk)
    simp only [size, gap, hi, Nat.succ_ne_zero, ↓reduceIte, eps, Parameters.allow, mul_div_assoc]
    let par := plan.par (tree.node i (k + 1))
    exact mul_le_mul_of_nonneg_left (by linarith [par.lsmall, par.dpos] : par.lam / 4 ≤ par.delta)
      par.epos.le

end Plan
end Cslib.Polyhedra.Hirsch.Layer
