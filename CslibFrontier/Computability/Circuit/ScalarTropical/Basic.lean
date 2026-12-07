/-
Copyright (c) 2026 Michael Amir. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Amir
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.OpGates
public import Cslib.Computability.Circuit.Basic
public import Cslib.Computability.Circuit.Program
public import Cslib.Computability.Circuit.Signature
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.Lattice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Scalar tropical circuits, recession homogenization, and balanced descent

This module instantiates the canonical `Cslib.Circuits` straight-line circuit framework with the
**scalar tropical circuit (STC)** basis over `ℝ` with optional extremum identity (`-∞` for `max`,
`+∞` for `min`), following [HertrichStargalla2026].

An STC allows:
* arbitrary real additive constant leaves `c : ℝ`;
* the optional extremum identity leaf `extId` (`-∞` for `.max`, `+∞` for `.min`);
* binary addition gates `g₁ + g₂` (including self-addition `g₁ = g₂`);
* nonnegative real scalar multiplication gates `λ · g₁` (`λ ≥ 0`), under either convention for
  `0 · extId` (`ZeroIdRule.toZero` gives `0`; `ZeroIdRule.toId` preserves `extId`);
* arbitrary finite nonempty fan-in extremum gates `ext (r)` taking `r + 1` arguments (`max` or
  `min`, matching `ExtMode`).

We establish the circuit-side core of [HertrichStargalla2026] (specific combinatorial lower bounds
such as directed spanning trees or bipartite matchings are not formalized in this module):
1. **Pruning & recession homogenization (`recession_eq_target`):** dead `extId` branches are
   eliminated syntactically by `genInterp`, and any STC computing a positively homogeneous target
   `target` on `ℝ_{≥ 0}^N` up to raywise sublinear additive error `ApproxRaywise` (including exact
   computation, bounded additive error, and `o(‖x‖₁)` additive error) produces a nonempty finite
   generator set `S_out ⊆ ℝ_{≥ 0}^N` whose exact extremum of linear forms equals `target` on
   `ℝ_{≥ 0}^N`.
2. **Generic `ℓ₀`-support balanced `+`-gate descent (`exists_balancedAddGate`):** for any vector
   `v₀ ∈ S_out` with `k = |supp(v₀)| ≥ 3`, descending through the DAG reaches a binary addition
   gate `j ∈ addGateSet` with positive cross-path multiplier `lam > 0`, generator `vec`, and
   nonnegative remainder `rem` satisfying `lam * vec + rem = v₀`,
   `k < 3 * |supp(vec)| ≤ 2 * k`, and closure `∀ a ∈ S_j, lam * a + rem ∈ S_out`.

## Main definitions

* `Cslib.Circuits.ScalarTropical.ExtMode`, `Cslib.Circuits.ScalarTropical.ZeroIdRule`
* `Cslib.Circuits.ScalarTropical.Op`, `Cslib.Circuits.ScalarTropical.signature`
* `Cslib.Circuits.ScalarTropical.interpretation`, `Cslib.Circuits.ScalarTropical.evalCircuit`
* `Cslib.Circuits.ScalarTropical.addGateSet`, `Cslib.Circuits.ScalarTropical.addGates`,
  `Cslib.Circuits.ScalarTropical.circuitAddGates`
* `Cslib.Circuits.ScalarTropical.ApproxRaywise`
* `Cslib.Circuits.ScalarTropical.NonemptyVecs`, `Cslib.Circuits.ScalarTropical.genInterp`,
  `Cslib.Circuits.ScalarTropical.wireGen`
* `Cslib.Circuits.ScalarTropical.vecSupport`, `Cslib.Circuits.ScalarTropical.BalancedAssignment`

## Main results

* `Cslib.Circuits.ScalarTropical.circuitAddGates_le_size`
* `Cslib.Circuits.ScalarTropical.ApproxRaywise.of_exact`,
  `Cslib.Circuits.ScalarTropical.ApproxRaywise.of_boundedError`,
  `Cslib.Circuits.ScalarTropical.ApproxRaywise.of_sublinearL1`,
  `Cslib.Circuits.ScalarTropical.ApproxRaywise.mapInputs`
* `Cslib.Circuits.ScalarTropical.recession_eq_target`
* `Cslib.Circuits.ScalarTropical.exists_balancedAddGate`

## References

* [C. Hertrich and M. Stargalla, *Tropical Circuits with Scalar Multiplication
  Gates*][HertrichStargalla2026]
-/

public section

namespace Cslib.Circuits.ScalarTropical

open Finset Filter Topology

/-! ### Extremum modes and helper lemmas -/

/-- Choice of tropical extremum operation: `max` or `min`. -/
inductive ExtMode where
  /-- Maximum-plus scalar tropical circuit `(max, +, ·_{≥ 0}, ℝ ∪ {-∞})`. -/
  | max
  /-- Minimum-plus scalar tropical circuit `(min, +, ·_{≥ 0}, ℝ ∪ {+∞})`. -/
  | min
  deriving DecidableEq, Repr

/-- Convention for scaling the extremum identity (`-∞` for `max`, `+∞` for `min`) by `0`. -/
inductive ZeroIdRule where
  /-- `0 · ι = 0` (turns the gate into the finite constant `0`). -/
  | toZero
  /-- `0 · ι = ι` (propagates the dead identity branch). -/
  | toId
  deriving DecidableEq, Repr

/-- Evaluate `max` or `min` of a real-valued function over a nonempty `Finset`. -/
@[expose] def ExtMode.evalFinset {α : Type*} (mode : ExtMode)
    (s : Finset α) (hs : s.Nonempty) (f : α → ℝ) : ℝ :=
  match mode with
  | .max => s.sup' hs f
  | .min => s.inf' hs f

@[simp]
theorem ExtMode.evalFinset_singleton {α : Type*} (mode : ExtMode) (a : α) (f : α → ℝ) :
    mode.evalFinset {a} (Finset.singleton_nonempty a) f = f a := by
  cases mode <;> simp [ExtMode.evalFinset]

theorem ExtMode.exists_mem_eq_evalFinset {α : Type*} (mode : ExtMode)
    {s : Finset α} (hs : s.Nonempty) (f : α → ℝ) :
    ∃ a ∈ s, mode.evalFinset s hs f = f a := by
  cases mode with
  | max =>
    obtain ⟨a, ha, h⟩ := Finset.exists_mem_eq_sup' hs f
    exact ⟨a, ha, h⟩
  | min =>
    obtain ⟨a, ha, h⟩ := Finset.exists_mem_eq_inf' hs f
    exact ⟨a, ha, h⟩

theorem ExtMode.evalFinset_congr {α : Type*} (mode : ExtMode)
    {s : Finset α} (hs : s.Nonempty) {f g : α → ℝ} (h : ∀ a ∈ s, f a = g a) :
    mode.evalFinset s hs f = mode.evalFinset s hs g := by
  cases mode with
  | max => exact Finset.sup'_congr hs rfl h
  | min => exact Finset.inf'_congr hs rfl h

theorem ExtMode.evalFinset_mul_pos {α : Type*} (mode : ExtMode)
    {s : Finset α} (hs : s.Nonempty) (f : α → ℝ) {c : ℝ} (hc : 0 < c) :
    mode.evalFinset s hs (fun a => c * f a) = c * mode.evalFinset s hs f := by
  cases mode with
  | max =>
    dsimp only [ExtMode.evalFinset]
    apply le_antisymm
    · refine Finset.sup'_le hs _ fun a ha => ?_
      exact mul_le_mul_of_nonneg_left (Finset.le_sup' f ha) hc.le
    · obtain ⟨a, ha, h⟩ := Finset.exists_mem_eq_sup' hs f
      rw [h]
      exact Finset.le_sup' (fun b => c * f b) ha
  | min =>
    dsimp only [ExtMode.evalFinset]
    apply le_antisymm
    · obtain ⟨a, ha, h⟩ := Finset.exists_mem_eq_inf' hs f
      rw [h]
      exact Finset.inf'_le (fun b => c * f b) ha
    · refine Finset.le_inf' hs _ fun a ha => ?_
      exact mul_le_mul_of_nonneg_left (Finset.inf'_le f ha) hc.le

theorem ExtMode.evalFinset_div_pos {α : Type*} (mode : ExtMode)
    {s : Finset α} (hs : s.Nonempty) (f : α → ℝ) {c : ℝ} (hc : 0 < c) :
    mode.evalFinset s hs (fun a => f a / c) = mode.evalFinset s hs f / c := by
  have h := mode.evalFinset_mul_pos hs f (inv_pos.mpr hc)
  simpa only [div_eq_inv_mul] using h

private theorem ExtMode.evalFinset_add {α β : Type*} (mode : ExtMode)
    {s : Finset α} (hs : s.Nonempty) {t : Finset β} (ht : t.Nonempty)
    (f : α → ℝ) (g : β → ℝ) :
    mode.evalFinset (s ×ˢ t) (hs.product ht) (fun p => f p.1 + g p.2) =
      mode.evalFinset s hs f + mode.evalFinset t ht g := by
  cases mode with
  | max =>
    dsimp only [ExtMode.evalFinset]
    apply le_antisymm
    · refine Finset.sup'_le (hs.product ht) _ fun p hp => ?_
      rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
      exact add_le_add (Finset.le_sup' f h1) (Finset.le_sup' g h2)
    · obtain ⟨a, ha, hfa⟩ := Finset.exists_mem_eq_sup' hs f
      obtain ⟨b, hb, hgb⟩ := Finset.exists_mem_eq_sup' ht g
      rw [hfa, hgb]
      exact Finset.le_sup' (fun p : α × β => f p.1 + g p.2) (Finset.mk_mem_product ha hb)
  | min =>
    dsimp only [ExtMode.evalFinset]
    apply le_antisymm
    · obtain ⟨a, ha, hfa⟩ := Finset.exists_mem_eq_inf' hs f
      obtain ⟨b, hb, hgb⟩ := Finset.exists_mem_eq_inf' ht g
      rw [hfa, hgb]
      exact Finset.inf'_le (fun p : α × β => f p.1 + g p.2) (Finset.mk_mem_product ha hb)
    · refine Finset.le_inf' (hs.product ht) _ fun p hp => ?_
      rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
      exact add_le_add (Finset.inf'_le f h1) (Finset.inf'_le g h2)

theorem ExtMode.evalFinset_image {α β : Type*} [DecidableEq β] (mode : ExtMode)
    {s : Finset α} (hs : s.Nonempty) (g : α → β) (f : β → ℝ) :
    mode.evalFinset (s.image g) (hs.image g) f = mode.evalFinset s hs (fun a => f (g a)) := by
  cases mode with
  | max =>
    dsimp only [ExtMode.evalFinset]
    rw [Finset.sup'_image]
    rfl
  | min =>
    dsimp only [ExtMode.evalFinset]
    rw [Finset.inf'_image]
    rfl

private theorem ExtMode.evalFinset_biUnion_opt {α β : Type*} [DecidableEq β] (mode : ExtMode)
    {s : Finset α} (hs : s.Nonempty) (t : α → Option { u : Finset β // u.Nonempty })
    (ht : ∀ a ∈ s, (t a).isSome)
    (hU : (s.biUnion fun a => match t a with | some u => u.val | none => ∅).Nonempty)
    (f : β → ℝ) :
    mode.evalFinset (s.biUnion fun a => match t a with | some u => u.val | none => ∅) hU f =
      mode.evalFinset s hs fun a =>
        match t a with
        | some u => mode.evalFinset u.val u.property f
        | none => 0 := by
  have hmem : ∀ a ∈ s, ∃ u, t a = some u := fun a ha => Option.isSome_iff_exists.mp (ht a ha)
  cases mode with
  | max =>
    refine le_antisymm (Finset.sup'_le hU _ fun y hy => ?_) (Finset.sup'_le hs _ fun a ha => ?_)
    · obtain ⟨a, ha, hya⟩ := Finset.mem_biUnion.mp hy
      obtain ⟨u, hu⟩ := hmem a ha
      simp only [hu] at hya
      exact (Finset.le_sup' f hya).trans_eq (by simp [ExtMode.evalFinset, hu]) |>.trans
        (Finset.le_sup' _ ha)
    · obtain ⟨u, hu⟩ := hmem a ha
      simp only [ExtMode.evalFinset, hu]
      exact Finset.sup'_le u.property _ fun y hy =>
        Finset.le_sup' f (Finset.mem_biUnion.mpr ⟨a, ha, by simp [hu, hy]⟩)
  | min =>
    refine le_antisymm (Finset.le_inf' hs _ fun a ha => ?_) (Finset.le_inf' hU _ fun y hy => ?_)
    · obtain ⟨u, hu⟩ := hmem a ha
      simp only [ExtMode.evalFinset, hu]
      exact Finset.le_inf' u.property _ fun y hy =>
        Finset.inf'_le f (Finset.mem_biUnion.mpr ⟨a, ha, by simp [hu, hy]⟩)
    · obtain ⟨a, ha, hya⟩ := Finset.mem_biUnion.mp hy
      obtain ⟨u, hu⟩ := hmem a ha
      simp only [hu] at hya
      exact (Finset.inf'_le _ ha).trans_eq (by simp [ExtMode.evalFinset, hu]) |>.trans
        (Finset.inf'_le f hya)

private theorem ExtMode.tendsto_evalFinset {α : Type*} (mode : ExtMode)
    {s : Finset α} (hs : s.Nonempty) {f : α → ℝ → ℝ} {l : α → ℝ}
    (hf : ∀ a ∈ s, Tendsto (f a) atTop (nhds (l a))) :
    Tendsto (fun M => mode.evalFinset s hs (fun a => f a M)) atTop
      (nhds (mode.evalFinset s hs l)) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    simpa only [ExtMode.evalFinset_singleton] using hf a (Finset.mem_singleton_self a)
  | cons a t hat ht ih =>
    have ha : Tendsto (f a) atTop (nhds (l a)) := hf a (Finset.mem_cons_self a t)
    have hrest := ih (fun b hb => hf b (Finset.mem_cons_of_mem hb))
    cases mode with
    | max =>
      dsimp only [ExtMode.evalFinset] at hrest ⊢
      simp_rw [Finset.sup'_cons ht]
      exact ha.max hrest
    | min =>
      dsimp only [ExtMode.evalFinset] at hrest ⊢
      simp_rw [Finset.inf'_cons ht]
      exact ha.min hrest

/-! ### Scalar tropical circuit signature, semantics, and gate counts -/

/-- Operations of the scalar tropical circuit basis over `ℝ` with optional extremum identity. -/
inductive Op where
  /-- Arbitrary finite real additive constant leaf `c ∈ ℝ`. -/
  | const (c : ℝ)
  /-- Extremum identity leaf (`-∞` for `.max`, `+∞` for `.min`). -/
  | extId
  /-- Binary addition gate `g₁ + g₂` (self-addition `g₁ = g₂` allowed). -/
  | add
  /-- Nonnegative scalar multiplication gate `coeff · g₁` (`0 ≤ coeff`). -/
  | scale (coeff : ℝ) (hcoeff : 0 ≤ coeff)
  /-- Arbitrary finite nonempty fan-in extremum gate of arity `fanInPred + 1 ≥ 1`. -/
  | ext (fanInPred : ℕ)

/-- Signature of scalar tropical circuits: constants (`0`-ary), `extId` (`0`-ary), binary `+`,
nonnegative real scaling (`1`-ary), and unbounded finite fan-in `ext` (`r + 1`-ary). -/
abbrev signature : Signature where
  Op := Op
  Arity
    | .const _ => 0
    | .extId => 0
    | .add => 2
    | .scale _ _ => 1
    | .ext r => r + 1

/-- Scale an `Option ℝ` value (where `none` represents the extremum identity) by `c`. -/
@[expose] noncomputable def evalScale (rule : ZeroIdRule) (c : ℝ) (v : Option ℝ) : Option ℝ :=
  match v with
  | some a => some (c * a)
  | none =>
    match rule with
    | .toZero => if c = 0 then some 0 else none
    | .toId => none

/-- Evaluate an `(r + 1)`-ary extremum gate over `Option ℝ`, dropping `none` identity arguments. -/
@[expose] noncomputable def evalExt (mode : ExtMode) {r : ℕ}
    (args : Fin (r + 1) → Option ℝ) : Option ℝ :=
  let live : Finset (Fin (r + 1)) := Finset.univ.filter fun i => (args i).isSome
  if h : live.Nonempty then
    some (mode.evalFinset live h fun i => (args i).getD 0)
  else
    none

/-- Standard `Option ℝ` interpretation of `signature`, where `none` represents `-∞` for `.max` and
`+∞` for `.min`. -/
@[expose] noncomputable def interpretation (mode : ExtMode) (rule : ZeroIdRule) :
    Interpretation signature (Option ℝ)
  | .const c, _ => some c
  | .extId, _ => none
  | .add, args =>
    match args 0, args 1 with
    | some a, some b => some (a + b)
    | _, _ => none
  | .scale c _, args => evalScale rule c (args 0)
  | .ext _, args => evalExt mode args

/-- Evaluate a single-output scalar tropical circuit on a real input vector `x : Fin N → ℝ`. -/
@[expose] noncomputable def evalCircuit (mode : ExtMode) (rule : ZeroIdRule) {N : ℕ}
    (C : Circuit signature N 1) (x : Fin N → ℝ) : Option ℝ :=
  C.eval (interpretation mode rule) (fun i => some (x i)) 0

/-- Boolean test for whether an STC operation is binary addition. -/
@[expose] def Op.isAdd : Op → Bool
  | .add => true
  | _ => false

/-- Indices of binary addition gates in a scalar tropical program. -/
@[expose] def addGateSet {N g : ℕ} (P : Program signature N g) : Finset (Fin g) :=
  P.opGateSet Op.isAdd

/-- Number of binary addition gates in a scalar tropical program. -/
@[expose] def addGates {N g : ℕ} (P : Program signature N g) : ℕ :=
  (addGateSet P).card

/-- Number of binary addition gates `s_+(C)` in a scalar tropical circuit. -/
@[expose] def circuitAddGates {N o : ℕ} (C : Circuit signature N o) : ℕ :=
  addGates C.program

theorem mem_addGateSet_iff {N g : ℕ} (P : Program signature N g) (j : Fin g) :
    j ∈ addGateSet P ↔ (P.lines j).op = .add := by
  rw [addGateSet, Program.mem_opGateSet_iff]
  cases (P.lines j).op <;> simp [Op.isAdd]

/-- The binary addition-gate count is at most the total gate count `C.size`. -/
theorem circuitAddGates_le_size {N o : ℕ} (C : Circuit signature N o) :
    circuitAddGates C ≤ C.size :=
  Circuit.opGates_le_size (σ := signature) Op.isAdd C

/-- Input relabeling preserves the exact count of binary addition gates. -/
theorem circuitAddGates_mapInputs {N N' o : ℕ} (f : Fin N → Fin N')
    (C : Circuit signature N o) :
    circuitAddGates (C.mapInputs f) = circuitAddGates C :=
  Circuit.opGates_mapInputs (σ := signature) Op.isAdd f C

/-! ### Raywise sublinear approximation (`o(‖x‖₁)`, bounded error, exact) -/

/-- A circuit `C` approximates `target` with sublinear raywise additive error on `ℝ_{≥ 0}^N` when
it evaluates to a finite real number at every `x ≥ 0` and satisfies
`lim_{M → +∞} |f(M · x) - target(M · x)| / M = 0` for every `x ≥ 0`. -/
@[expose] def ApproxRaywise (mode : ExtMode) (rule : ZeroIdRule) {N : ℕ}
    (C : Circuit signature N 1) (target : (Fin N → ℝ) → ℝ) : Prop :=
  (∀ x : Fin N → ℝ, (∀ i, 0 ≤ x i) → (evalCircuit mode rule C x).isSome) ∧
  (∀ x : Fin N → ℝ, (∀ i, 0 ≤ x i) →
    Tendsto
      (fun M : ℝ =>
        |(evalCircuit mode rule C (fun i => M * x i)).getD 0 - target (fun i => M * x i)| / M)
      atTop (nhds 0))

/-- Exact computation on `ℝ_{≥ 0}^N` implies `ApproxRaywise`. -/
theorem ApproxRaywise.of_exact {mode : ExtMode} {rule : ZeroIdRule} {N : ℕ}
    {C : Circuit signature N 1} {target : (Fin N → ℝ) → ℝ}
    (h : ∀ x : Fin N → ℝ, (∀ i, 0 ≤ x i) → evalCircuit mode rule C x = some (target x)) :
    ApproxRaywise mode rule C target := by
  refine ⟨fun x hx => by rw [h x hx]; rfl, fun x hx => ?_⟩
  refine (tendsto_const_nhds (x := (0 : ℝ))).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with M hM
  have hMx : ∀ i, 0 ≤ M * x i := fun i => mul_nonneg hM (hx i)
  rw [h _ hMx]
  simp

/-- Bounded additive error `|f(x) - target(x)| ≤ B` on `ℝ_{≥ 0}^N` implies `ApproxRaywise`. -/
theorem ApproxRaywise.of_boundedError {mode : ExtMode} {rule : ZeroIdRule} {N : ℕ}
    {C : Circuit signature N 1} {target : (Fin N → ℝ) → ℝ} (B : ℝ)
    (hfin : ∀ x : Fin N → ℝ, (∀ i, 0 ≤ x i) → (evalCircuit mode rule C x).isSome)
    (herr : ∀ x : Fin N → ℝ, (∀ i, 0 ≤ x i) →
      |(evalCircuit mode rule C x).getD 0 - target x| ≤ B) :
    ApproxRaywise mode rule C target := by
  refine ⟨hfin, fun x hx => ?_⟩
  have hzero : Tendsto (fun _ : ℝ => (0 : ℝ)) atTop (nhds 0) := tendsto_const_nhds
  have htop : Tendsto (fun M : ℝ => B / M) atTop (nhds 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using
      (tendsto_const_nhds (x := B)).mul tendsto_inv_atTop_zero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hzero htop ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with M hM
    exact div_nonneg (abs_nonneg _) hM.le
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with M hM
    exact div_le_div_of_nonneg_right (herr _ fun i => mul_nonneg hM.le (hx i)) hM.le

/-- Sublinear `o(‖x‖₁)` additive error on `ℝ_{≥ 0}^N` implies `ApproxRaywise`. -/
theorem ApproxRaywise.of_sublinearL1 {mode : ExtMode} {rule : ZeroIdRule} {N : ℕ}
    {C : Circuit signature N 1} {target : (Fin N → ℝ) → ℝ}
    (hfin : ∀ x : Fin N → ℝ, (∀ i, 0 ≤ x i) → (evalCircuit mode rule C x).isSome)
    (herr : ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ x : Fin N → ℝ, (∀ i, 0 ≤ x i) →
      R ≤ ∑ i : Fin N, x i →
        |(evalCircuit mode rule C x).getD 0 - target x| ≤ ε * ∑ i : Fin N, x i) :
    ApproxRaywise mode rule C target := by
  refine ⟨hfin, fun x hx => ?_⟩
  by_cases hsum : ∑ i : Fin N, x i = 0
  · have hx0 : ∀ i, x i = 0 := fun i =>
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hx j).mp hsum i (Finset.mem_univ i)
    have hconst : ∀ M : ℝ, (fun i => M * x i) = 0 := fun M => by
      funext i; simp [hx0 i]
    have hlim : Tendsto
        (fun M : ℝ => |(evalCircuit mode rule C 0).getD 0 - target 0| / M) atTop (nhds 0) := by
      simpa only [div_eq_mul_inv, mul_zero] using
        (tendsto_const_nhds (x := |(evalCircuit mode rule C 0).getD 0 - target 0|)).mul
          tendsto_inv_atTop_zero
    exact hlim.congr fun M => by simp only [hconst M]
  · have hSpos : 0 < ∑ i : Fin N, x i :=
      lt_of_le_of_ne (Finset.sum_nonneg fun i _ => hx i) (Ne.symm hsum)
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨R, hR⟩ := herr (ε / (2 * ∑ i : Fin N, x i)) (by positivity)
    refine ⟨max 1 (R / ∑ i : Fin N, x i), fun M hM => ?_⟩
    have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one (le_trans (le_max_left _ _) hM)
    have hMR : R ≤ M * ∑ i : Fin N, x i := by
      have h1 : R / ∑ i : Fin N, x i ≤ M := le_trans (le_max_right _ _) hM
      exact (div_le_iff₀ hSpos).mp h1
    have hsumM : ∑ i : Fin N, M * x i = M * ∑ i : Fin N, x i := by
      rw [← Finset.mul_sum]
    have hb := hR (fun i => M * x i) (fun i => mul_nonneg hMpos.le (hx i)) (by rwa [hsumM])
    rw [hsumM] at hb
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (abs_nonneg _) hMpos.le)]
    have hdiv :
        |(evalCircuit mode rule C (fun i => M * x i)).getD 0 - target (fun i => M * x i)| / M ≤
          ε / 2 := by
      rw [div_le_iff₀ hMpos]
      calc |(evalCircuit mode rule C (fun i => M * x i)).getD 0 - target (fun i => M * x i)|
          ≤ ε / (2 * ∑ i : Fin N, x i) * (M * ∑ i : Fin N, x i) := hb
        _ = ε / 2 * M := by field_simp [hSpos.ne']
    linarith

/-- Precomposing inputs preserves `ApproxRaywise`. -/
theorem ApproxRaywise.mapInputs {mode : ExtMode} {rule : ZeroIdRule} {N N' : ℕ}
    {C : Circuit signature N 1} {target : (Fin N → ℝ) → ℝ} (f : Fin N → Fin N')
    (h : ApproxRaywise mode rule C target) :
    ApproxRaywise mode rule (C.mapInputs f) (fun x => target (x ∘ f)) := by
  have hev : ∀ x : Fin N' → ℝ,
      evalCircuit mode rule (C.mapInputs f) x = evalCircuit mode rule C (x ∘ f) := by
    intro x
    simp [evalCircuit, Circuit.eval, Program.trace, Function.comp_def]
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · rw [hev]
    exact h.1 (x ∘ f) fun i => hx (f i)
  · have := h.2 (x ∘ f) fun i => hx (f i)
    exact this.congr fun M => by
      rw [hev]
      rfl

/-! ### Finite generator-set semantics and recession homogenization -/

/-- Nonempty finite sets of coefficient vectors in `ℝ^N`. -/
abbrev NonemptyVecs (N : ℕ) :=
  { S : Finset (Fin N → ℝ) // S.Nonempty }

/-- Input generator assignment mapping wire `i` to the singleton `{e_i}`. -/
@[expose] def inputGen (N : ℕ) (i : Fin N) : Option (NonemptyVecs N) :=
  some ⟨{Pi.single i (1 : ℝ)}, Finset.singleton_nonempty _⟩

/-- Syntactic recession generator interpretation over `Option (NonemptyVecs N)`.
Replaces every finite additive constant by `{0}`, eliminates dead `extId` branches, and turns
`0`-scaling into `{0}` (respecting `rule` on `none`). -/
@[expose] noncomputable def genInterp (rule : ZeroIdRule) (N : ℕ) :
    Interpretation signature (Option (NonemptyVecs N))
  | .const _, _ => some ⟨{0}, Finset.singleton_nonempty _⟩
  | .extId, _ => none
  | .add, args =>
    match args 0, args 1 with
    | some S₀, some S₁ =>
      some ⟨(S₀.val ×ˢ S₁.val).image (fun p => p.1 + p.2),
          (S₀.property.product S₁.property).image _⟩
    | _, _ => none
  | .scale c _, args =>
    match args 0 with
    | some S =>
      if c = 0 then some ⟨{0}, Finset.singleton_nonempty _⟩
      else some ⟨S.val.image (fun v i => c * v i), S.property.image _⟩
    | none =>
      match rule with
      | .toZero => if c = 0 then some ⟨{0}, Finset.singleton_nonempty _⟩ else none
      | .toId => none
  | .ext r, args =>
    let live : Finset (Fin (r + 1)) := Finset.univ.filter fun i => (args i).isSome
    if h : live.Nonempty then
      let U : Finset (Fin N → ℝ) :=
        live.biUnion fun i =>
          match args i with
          | some S => S.val
          | none => ∅
      have hU : U.Nonempty := by
        obtain ⟨i, hi⟩ := h
        have his : (args i).isSome = true := (Finset.mem_filter.mp hi).2
        cases harg : args i with
        | none => simp [harg] at his
        | some S =>
          obtain ⟨v, hv⟩ := S.property
          exact ⟨v, Finset.mem_biUnion.mpr ⟨i, hi, by simp [harg, hv]⟩⟩
      some ⟨U, hU⟩
    else
      none

/-- The recession generator set attached to wire `w` of program `P` (`none` iff dead). -/
@[expose] noncomputable def wireGen (rule : ZeroIdRule) {N g : ℕ}
    (P : Program signature N g) (w : Wire N g) : Option (NonemptyVecs N) :=
  P.trace (genInterp rule N) (inputGen N) w

private theorem inputGen_mem_nonneg {N : ℕ} {j : Fin N} {S : NonemptyVecs N}
    (hS : inputGen N j = some S) {v : Fin N → ℝ} (hv : v ∈ S.val) (i : Fin N) : 0 ≤ v i := by
  simp only [inputGen, Option.some.injEq] at hS
  subst hS
  rw [Finset.mem_singleton.mp hv]
  by_cases hij : i = j
  · subst hij
    simp
  · simp [Pi.single_eq_of_ne hij]

/-- Every generator vector in `wireGen` has nonnegative coordinates. -/
theorem wireGen_nonneg (rule : ZeroIdRule) {N g : ℕ} (P : Program signature N g)
    (w : Wire N g) (S : NonemptyVecs N) (hS : wireGen rule P w = some S)
    (v : Fin N → ℝ) (hv : v ∈ S.val) (i : Fin N) : 0 ≤ v i := by
  induction P generalizing S v with
  | empty =>
    cases w with
    | input j => exact inputGen_mem_nonneg hS hv i
    | gate j => exact j.elim0
  | gate p line ih =>
    cases w with
    | input j => exact inputGen_mem_nonneg hS hv i
    | gate j =>
      refine Fin.lastCases ?_ (fun k hcast => ih (.gate k) S ?_ v hv) j hS
      · intro hlast
        rw [wireGen, Program.trace_gateWire, Program.gateFunction_gate_last] at hlast
        rcases line with ⟨op, wires⟩
        simp only [Line.eval, Function.comp_def] at hlast
        cases op with
        | const _ =>
          simp only [genInterp, Option.some.injEq] at hlast
          subst hlast
          simp [Finset.mem_singleton.mp hv]
        | extId => simp [genInterp] at hlast
        | add =>
          simp only [genInterp] at hlast
          cases h0 : wireGen rule p (wires 0) with
          | none =>
            simp only [wireGen, Program.trace] at h0
            simp [h0] at hlast
          | some S₀ =>
            cases h1 : wireGen rule p (wires 1) with
            | none =>
              simp only [wireGen, Program.trace] at h0 h1
              simp [h0, h1] at hlast
            | some S₁ =>
              simp only [wireGen, Program.trace] at h0 h1
              simp only [h0, h1, Option.some.injEq] at hlast
              subst hlast
              obtain ⟨⟨v₀, v₁⟩, hp, rfl⟩ := Finset.mem_image.mp hv
              rcases Finset.mem_product.mp hp with ⟨hv₀, hv₁⟩
              exact add_nonneg (ih (wires 0) S₀ h0 v₀ hv₀) (ih (wires 1) S₁ h1 v₁ hv₁)
        | scale c hc =>
          simp only [genInterp] at hlast
          cases h0 : wireGen rule p (wires 0) with
          | none =>
            simp only [wireGen, Program.trace] at h0
            cases rule with
            | toId => simp [h0] at hlast
            | toZero =>
              by_cases hc0 : c = 0
              · simp only [h0, hc0, ↓reduceIte, Option.some.injEq] at hlast
                subst hlast
                simp [Finset.mem_singleton.mp hv]
              · simp [h0, hc0] at hlast
          | some S₀ =>
            simp only [wireGen, Program.trace] at h0
            by_cases hc0 : c = 0
            · simp only [h0, hc0, ↓reduceIte, Option.some.injEq] at hlast
              subst hlast
              simp [Finset.mem_singleton.mp hv]
            · simp only [h0, hc0, ↓reduceIte, Option.some.injEq] at hlast
              subst hlast
              obtain ⟨v₀, hv₀, rfl⟩ := Finset.mem_image.mp hv
              exact mul_nonneg hc (ih (wires 0) S₀ h0 v₀ hv₀)
        | ext r =>
          simp only [genInterp] at hlast
          split_ifs at hlast with hne
          · injection hlast with hSeq
            subst hSeq
            obtain ⟨idx, _, hvidx⟩ := Finset.mem_biUnion.mp hv
            cases harg : wireGen rule p (wires idx) with
            | none =>
              simp only [wireGen, Program.trace] at harg
              simp [harg] at hvidx
            | some Sidx =>
              simp only [wireGen, Program.trace] at harg
              simp only [harg] at hvidx
              exact ih (wires idx) Sidx harg v hvidx
      · simpa only [wireGen, Program.trace_gateWire, Program.gateFunction_gate_castSucc] using hcast

private theorem trace_isSome_eq_wireGen_isSome (mode : ExtMode) (rule : ZeroIdRule) {N g : ℕ}
    (P : Program signature N g) (w : Wire N g) (x : Fin N → ℝ) :
    (P.trace (interpretation mode rule) (fun i => some (x i)) w).isSome =
      (wireGen rule P w).isSome := by
  induction P with
  | empty =>
    cases w with
    | input _ => rfl
    | gate j => exact j.elim0
  | gate p line ih =>
    cases w with
    | input _ => rfl
    | gate j =>
      refine Fin.lastCases ?_ (fun k => ?_) j
      · rcases line with ⟨op, wires⟩
        simp only [wireGen, Program.trace_gateWire, Program.gateFunction_gate_last, Line.eval,
          Function.comp_def]
        change (interpretation mode rule op
          (fun a => p.trace (interpretation mode rule) (fun i => some (x i)) (wires a))).isSome =
          (genInterp rule N op (fun a => wireGen rule p (wires a))).isSome
        cases op with
        | const _ | extId => rfl
        | add =>
          have h0 := ih (wires 0)
          have h1 := ih (wires 1)
          simp only [interpretation, genInterp]
          cases h0v : p.trace (interpretation mode rule) (fun i => some (x i)) (wires 0) <;>
          cases h0g : wireGen rule p (wires 0) <;>
          cases h1v : p.trace (interpretation mode rule) (fun i => some (x i)) (wires 1) <;>
          cases h1g : wireGen rule p (wires 1) <;>
            simp [h0v, h0g, h1v, h1g] at h0 h1 ⊢
        | scale c _ =>
          have h0 := ih (wires 0)
          simp only [interpretation, genInterp, evalScale]
          cases h0v : p.trace (interpretation mode rule) (fun i => some (x i)) (wires 0) <;>
          cases h0g : wireGen rule p (wires 0) <;>
            simp [h0v, h0g] at h0 ⊢
          · cases rule <;> by_cases hc0 : c = 0 <;> simp [hc0]
          · by_cases hc0 : c = 0 <;> simp [hc0]
        | ext r =>
          simp only [interpretation, genInterp, evalExt]
          have hfilt :
              (Finset.univ.filter fun i : Fin (r + 1) =>
                (p.trace (interpretation mode rule) (fun k => some (x k)) (wires i)).isSome) =
              (Finset.univ.filter fun i : Fin (r + 1) =>
                (wireGen rule p (wires i)).isSome) := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, ih (wires i)]
          by_cases hne : (Finset.univ.filter fun i : Fin (r + 1) =>
              (wireGen rule p (wires i)).isSome).Nonempty
          · have hne' : (Finset.univ.filter fun i : Fin (r + 1) =>
                (p.trace (interpretation mode rule) (fun k => some (x k))
                  (wires i)).isSome).Nonempty := hfilt.symm ▸ hne
            simp only [hne, hne', ↓reduceDIte, Option.isSome_some]
          · have hne' : ¬ (Finset.univ.filter fun i : Fin (r + 1) =>
                (p.trace (interpretation mode rule) (fun k => some (x k))
                  (wires i)).isSome).Nonempty := fun h => hne (hfilt ▸ h)
            simp only [hne, hne', ↓reduceDIte, Option.isSome_none]
      · simpa only [wireGen, Program.trace, Wire.elim_gate, Program.eval_gate_castSucc] using
          ih (.gate k)

private theorem input_recession_tendsto (mode : ExtMode) (rule : ZeroIdRule) {N g : ℕ}
    (P : Program signature N g) (j : Fin N) (S : NonemptyVecs N)
    (hS : wireGen rule P (.input j) = some S) (x : Fin N → ℝ) :
    Tendsto
      (fun M : ℝ =>
        (P.trace (interpretation mode rule) (fun i => some (M * x i)) (.input j)).getD 0 / M)
      atTop
      (nhds (mode.evalFinset S.val S.property fun y => ∑ i : Fin N, y i * x i)) := by
  simp only [wireGen, Program.trace_input, inputGen, Option.some.injEq] at hS
  subst hS
  have hdot : ∑ i : Fin N, (Pi.single j (1 : ℝ) : Fin N → ℝ) i * x i = x j := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      simp [Pi.single_eq_of_ne hij]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  rw [ExtMode.evalFinset_singleton, hdot]
  refine (tendsto_const_nhds (x := x j)).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with M hM
  simp only [Program.trace_input, Option.getD_some]
  field_simp [hM.ne']

private theorem genInterp_add_eq_some_iff {rule : ZeroIdRule} {N g : ℕ}
    {p : Program signature N g} {wires : Fin 2 → Wire N g} {S : NonemptyVecs N} :
    genInterp rule N .add (fun a => wireGen rule p (wires a)) = some S ↔
      ∃ S₀ S₁ : NonemptyVecs N,
        wireGen rule p (wires 0) = some S₀ ∧
        wireGen rule p (wires 1) = some S₁ ∧
        S = ⟨(S₀.val ×ˢ S₁.val).image fun q => q.1 + q.2,
          (S₀.property.product S₁.property).image _⟩ := by
  classical
  simp only [genInterp]
  constructor
  · intro hS
    cases h0 : wireGen rule p (wires 0) with
    | none => simp [h0] at hS
    | some S₀ =>
      cases h1 : wireGen rule p (wires 1) with
      | none => simp [h0, h1] at hS
      | some S₁ =>
        simp only [h0, h1, Option.some.injEq] at hS
        exact ⟨S₀, S₁, rfl, rfl, hS.symm⟩
  · rintro ⟨S₀, S₁, h0, h1, rfl⟩
    simp only [h0, h1]

private theorem add_recession_tendsto (mode : ExtMode) (rule : ZeroIdRule) {N g : ℕ}
    (p : Program signature N g) (wires : Fin 2 → Wire N g) {S : NonemptyVecs N}
    (hS : genInterp rule N .add (fun a => wireGen rule p (wires a)) = some S)
    (x : Fin N → ℝ)
    (ih : ∀ a (Sa : NonemptyVecs N), wireGen rule p (wires a) = some Sa →
      Tendsto (fun M : ℝ =>
        (p.trace (interpretation mode rule) (fun i => some (M * x i)) (wires a)).getD 0 / M)
        atTop (nhds (mode.evalFinset Sa.val Sa.property fun y => ∑ i : Fin N, y i * x i))) :
    Tendsto
      (fun M : ℝ =>
        (interpretation mode rule .add
          (fun a => p.trace (interpretation mode rule) (fun i => some (M * x i))
            (wires a))).getD 0 / M)
      atTop
      (nhds (mode.evalFinset S.val S.property fun y => ∑ i : Fin N, y i * x i)) := by
  classical
  obtain ⟨S₀, S₁, h0, h1, rfl⟩ := genInterp_add_eq_some_iff.mp hS
  have hlim :
      mode.evalFinset ((S₀.val ×ˢ S₁.val).image fun q => q.1 + q.2)
        ((S₀.property.product S₁.property).image _) (fun y => ∑ i : Fin N, y i * x i) =
      mode.evalFinset S₀.val S₀.property (fun y => ∑ i : Fin N, y i * x i) +
      mode.evalFinset S₁.val S₁.property (fun y => ∑ i : Fin N, y i * x i) := by
    rw [ExtMode.evalFinset_image mode (S₀.property.product S₁.property),
      ExtMode.evalFinset_congr mode (S₀.property.product S₁.property)
        (g := fun q => (∑ i : Fin N, q.1 i * x i) + ∑ i : Fin N, q.2 i * x i)
        (fun q _ => by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ => by simp only [Pi.add_apply, add_mul])]
    exact ExtMode.evalFinset_add mode S₀.property S₁.property
      (fun y => ∑ i : Fin N, y i * x i) (fun y => ∑ i : Fin N, y i * x i)
  rw [hlim]
  refine ((ih 0 S₀ h0).add (ih 1 S₁ h1)).congr fun M => ?_
  have hs0 := trace_isSome_eq_wireGen_isSome mode rule p (wires 0) (fun i => M * x i)
  have hs1 := trace_isSome_eq_wireGen_isSome mode rule p (wires 1) (fun i => M * x i)
  rw [h0] at hs0
  rw [h1] at hs1
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp hs0
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hs1
  simp only [interpretation, ha, hb, Option.getD_some, add_div]

private theorem scale_recession_tendsto (mode : ExtMode) (rule : ZeroIdRule) {N g : ℕ}
    (p : Program signature N g) (c : ℝ) (hc : 0 ≤ c) (wires : Fin 1 → Wire N g)
    {S : NonemptyVecs N}
    (hS : genInterp rule N (.scale c hc) (fun a => wireGen rule p (wires a)) = some S)
    (x : Fin N → ℝ)
    (ih : ∀ (S₀ : NonemptyVecs N), wireGen rule p (wires 0) = some S₀ →
      Tendsto (fun M : ℝ =>
        (p.trace (interpretation mode rule) (fun i => some (M * x i)) (wires 0)).getD 0 / M)
        atTop (nhds (mode.evalFinset S₀.val S₀.property fun y => ∑ i : Fin N, y i * x i))) :
    Tendsto
      (fun M : ℝ =>
        (interpretation mode rule (.scale c hc)
          (fun a => p.trace (interpretation mode rule) (fun i => some (M * x i))
            (wires a))).getD 0 / M)
      atTop
      (nhds (mode.evalFinset S.val S.property fun y => ∑ i : Fin N, y i * x i)) := by
  classical
  simp only [genInterp] at hS
  cases h0 : wireGen rule p (wires 0) with
  | none =>
    cases rule with
    | toId => simp [h0] at hS
    | toZero =>
      by_cases hc0 : c = 0
      · simp only [h0, hc0, ↓reduceIte, Option.some.injEq] at hS
        subst hS
        simp only [ExtMode.evalFinset_singleton, Pi.zero_apply, zero_mul, Finset.sum_const_zero]
        refine (tendsto_const_nhds (x := (0 : ℝ))).congr fun M => ?_
        have hn :
            p.trace (interpretation mode .toZero) (fun i => some (M * x i)) (wires 0) = none :=
          Option.not_isSome_iff_eq_none.mp (by
            rw [trace_isSome_eq_wireGen_isSome, h0]
            simp)
        simp [interpretation, evalScale, hn, hc0]
      · simp [h0, hc0] at hS
  | some S₀ =>
    by_cases hc0 : c = 0
    · simp only [h0, hc0, ↓reduceIte, Option.some.injEq] at hS
      subst hS
      simp only [ExtMode.evalFinset_singleton, Pi.zero_apply, zero_mul, Finset.sum_const_zero]
      refine (tendsto_const_nhds (x := (0 : ℝ))).congr fun M => ?_
      have hs0 := trace_isSome_eq_wireGen_isSome mode rule p (wires 0) (fun i => M * x i)
      rw [h0] at hs0
      obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp hs0
      simp [interpretation, evalScale, ha, hc0]
    · have hcpos : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
      simp only [h0, hc0, ↓reduceIte, Option.some.injEq] at hS
      subst hS
      have hlim :
          mode.evalFinset (S₀.val.image fun v i => c * v i) (S₀.property.image _)
            (fun y => ∑ i : Fin N, y i * x i) =
          c * mode.evalFinset S₀.val S₀.property (fun y => ∑ i : Fin N, y i * x i) := by
        rw [ExtMode.evalFinset_image mode S₀.property,
          ExtMode.evalFinset_congr mode S₀.property
            (g := fun v => c * ∑ i : Fin N, v i * x i)
            (fun v _ => by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun i _ => by ring)]
        exact ExtMode.evalFinset_mul_pos mode S₀.property _ hcpos
      rw [hlim]
      refine ((ih S₀ h0).const_mul c).congr fun M => ?_
      have hs0 := trace_isSome_eq_wireGen_isSome mode rule p (wires 0) (fun i => M * x i)
      rw [h0] at hs0
      obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp hs0
      simp only [interpretation, evalScale, ha, Option.getD_some, mul_div_assoc]

private theorem ext_recession_tendsto (mode : ExtMode) (rule : ZeroIdRule) {N g r : ℕ}
    (p : Program signature N g) (wires : Fin (r + 1) → Wire N g) {S : NonemptyVecs N}
    (hS : genInterp rule N (.ext r) (fun a => wireGen rule p (wires a)) = some S)
    (x : Fin N → ℝ)
    (ih : ∀ a (Sa : NonemptyVecs N), wireGen rule p (wires a) = some Sa →
      Tendsto (fun M : ℝ =>
        (p.trace (interpretation mode rule) (fun i => some (M * x i)) (wires a)).getD 0 / M)
        atTop (nhds (mode.evalFinset Sa.val Sa.property fun y => ∑ i : Fin N, y i * x i))) :
    Tendsto
      (fun M : ℝ =>
        (interpretation mode rule (.ext r)
          (fun a => p.trace (interpretation mode rule) (fun i => some (M * x i))
            (wires a))).getD 0 / M)
      atTop
      (nhds (mode.evalFinset S.val S.property fun y => ∑ i : Fin N, y i * x i)) := by
  simp only [genInterp] at hS
  split_ifs at hS with hne
  injection hS with hSeq
  subst hSeq
  dsimp only
  set live : Finset (Fin (r + 1)) :=
    Finset.univ.filter fun i => (wireGen rule p (wires i)).isSome
  have htd := ExtMode.tendsto_evalFinset mode hne (f := fun i M =>
    (p.trace (interpretation mode rule) (fun k => some (M * x k)) (wires i)).getD 0 / M)
    (l := fun i => match wireGen rule p (wires i) with
      | some Si => mode.evalFinset Si.val Si.property fun y => ∑ k : Fin N, y k * x k
      | none => 0) fun i hi => by
    obtain ⟨Si, hwi⟩ := Option.isSome_iff_exists.mp (Finset.mem_filter.mp hi).2
    simpa only [hwi] using ih i Si hwi
  have htd' : Tendsto
      (fun M : ℝ =>
        (interpretation mode rule (.ext r)
          (fun a => p.trace (interpretation mode rule) (fun i => some (M * x i))
            (wires a))).getD 0 / M)
      atTop
      (nhds (mode.evalFinset live hne fun i =>
        match wireGen rule p (wires i) with
        | some Si => mode.evalFinset Si.val Si.property fun y => ∑ k : Fin N, y k * x k
        | none => 0)) := by
    refine htd.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with M hM
    have hfilt :
        (Finset.univ.filter fun i : Fin (r + 1) =>
          (p.trace (interpretation mode rule) (fun k => some (M * x k))
            (wires i)).isSome) = live := by
      ext i
      simp only [live, Finset.mem_filter, Finset.mem_univ, true_and,
        trace_isSome_eq_wireGen_isSome]
    simp only [interpretation, evalExt, hfilt, hne, ↓reduceDIte, Option.getD_some]
    exact mode.evalFinset_div_pos hne _ hM
  convert htd' using 2
  classical
  convert ExtMode.evalFinset_biUnion_opt mode hne (fun i => wireGen rule p (wires i))
    (fun i hi => (Finset.mem_filter.mp hi).2) _ (fun y => ∑ i : Fin N, y i * x i)
  · cases wireGen rule p (wires _) <;> rfl
  · cases wireGen rule p (wires _) <;> rfl
  · obtain ⟨i, hi⟩ := hne
    obtain ⟨Si, hSi⟩ := Option.isSome_iff_exists.mp (Finset.mem_filter.mp hi).2
    obtain ⟨v, hv⟩ := Si.property
    exact ⟨v, Finset.mem_biUnion.mpr ⟨i, hi, by simp [hSi, hv]⟩⟩

/-- Joint pruning and recession limit theorem (Lemma 3.2):
1. A wire evaluates to `some _` iff its syntactic generator set `wireGen` is `some _`.
2. For every live wire with `wireGen = some S` and every input `x : Fin N → ℝ`,
   `f_w(M · x) / M → ext_{y ∈ S} ⟨y, x⟩` as `M → +∞`. -/
theorem trace_recession_tendsto (mode : ExtMode) (rule : ZeroIdRule) {N g : ℕ}
    (P : Program signature N g) (w : Wire N g) :
    (∀ x : Fin N → ℝ,
      (P.trace (interpretation mode rule) (fun i => some (x i)) w).isSome =
        (wireGen rule P w).isSome) ∧
    (∀ (S : NonemptyVecs N), wireGen rule P w = some S →
      ∀ x : Fin N → ℝ,
        Tendsto
          (fun M : ℝ =>
            (P.trace (interpretation mode rule) (fun i => some (M * x i)) w).getD 0 / M)
          atTop
          (nhds (mode.evalFinset S.val S.property fun y => ∑ i : Fin N, y i * x i))) := by
  refine ⟨trace_isSome_eq_wireGen_isSome mode rule P w, ?_⟩
  induction P with
  | empty =>
    cases w with
    | input j => exact fun S hS x => input_recession_tendsto mode rule Program.empty j S hS x
    | gate j => exact j.elim0
  | gate p line ih =>
    cases w with
    | input j => exact fun S hS x => input_recession_tendsto mode rule (p.gate line) j S hS x
    | gate j =>
      refine Fin.lastCases ?_ (fun k => ?_) j
      · intro S hS x
        rcases line with ⟨op, wires⟩
        simp only [wireGen, Program.trace_gateWire, Program.gateFunction_gate_last, Line.eval] at hS
        change genInterp rule N op (fun a => wireGen rule p (wires a)) = some S at hS
        have htr : ∀ M : ℝ,
            (p.gate ⟨op, wires⟩).trace (interpretation mode rule)
              (fun i => some (M * x i)) (.gate (Fin.last _)) =
            interpretation mode rule op
              (fun a => p.trace (interpretation mode rule) (fun i => some (M * x i)) (wires a)) :=
          fun _ => by
            simp only [Program.trace_gateWire, Program.gateFunction_gate_last, Line.eval]
            rfl
        simp_rw [htr]
        cases op with
        | const c =>
          simp only [genInterp, Option.some.injEq] at hS
          subst hS
          simp only [interpretation, Option.getD_some, ExtMode.evalFinset_singleton,
            Pi.zero_apply, zero_mul, Finset.sum_const_zero]
          simpa only [div_eq_mul_inv, mul_zero] using
            (tendsto_const_nhds (x := c)).mul tendsto_inv_atTop_zero
        | extId => simp [genInterp] at hS
        | add =>
          exact add_recession_tendsto mode rule p wires hS x fun a Sa ha => ih (wires a) Sa ha x
        | scale c hc =>
          exact scale_recession_tendsto mode rule p c hc wires hS x fun S₀ h0 =>
            ih (wires 0) S₀ h0 x
        | ext r =>
          exact ext_recession_tendsto mode rule p wires hS x fun a Sa ha => ih (wires a) Sa ha x
      · simpa only [wireGen, Program.trace, Wire.elim_gate, Program.eval_gate_castSucc] using
          ih (.gate k)

/-- **Recession Homogenization (Lemma 3.2 + 3.3(1)):**
If `C` approximates a positively homogeneous function `target` on `ℝ_{≥ 0}^N` up to raywise
sublinear error, then the output wire has a nonempty finite generator set `S_out ⊆ ℝ_{≥ 0}^N`
computing `target` **exactly** on all `x ≥ 0`. -/
theorem recession_eq_target {mode : ExtMode} {rule : ZeroIdRule} {N : ℕ}
    {C : Circuit signature N 1} {target : (Fin N → ℝ) → ℝ}
    (hhom : ∀ M : ℝ, 0 < M → ∀ x : Fin N → ℝ, (∀ i, 0 ≤ x i) →
      target (fun i => M * x i) = M * target x)
    (happrox : ApproxRaywise mode rule C target) :
    ∃ S : NonemptyVecs N, wireGen rule C.program (C.outputs 0) = some S ∧
      ∀ x : Fin N → ℝ, (∀ i, 0 ≤ x i) →
        mode.evalFinset S.val S.property (fun y => ∑ i : Fin N, y i * x i) = target x := by
  have ⟨his, htend⟩ := trace_recession_tendsto mode rule C.program (C.outputs 0)
  have hlive : (wireGen rule C.program (C.outputs 0)).isSome = true := by
    rw [← his 0]
    exact happrox.1 0 fun _ => le_refl 0
  cases hgen : wireGen rule C.program (C.outputs 0) with
  | none => simp [hgen] at hlive
  | some S =>
    refine ⟨S, rfl, fun x hx => ?_⟩
    have h1 := htend S hgen x
    have h2 : Tendsto
        (fun M : ℝ =>
          (evalCircuit mode rule C (fun i => M * x i)).getD 0 / M)
        atTop (nhds (target x)) := by
      have hdiff : Tendsto
          (fun M : ℝ =>
            |(evalCircuit mode rule C (fun i => M * x i)).getD 0 / M - target x|)
          atTop (nhds 0) := by
        refine (happrox.2 x hx).congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with M hM
        rw [hhom M hM x hx, ← abs_of_pos hM, ← abs_div, abs_of_pos hM, sub_div,
          mul_div_cancel_left₀ _ hM.ne']
      rw [Metric.tendsto_atTop] at hdiff ⊢
      intro ε hε
      obtain ⟨M₀, hM₀⟩ := hdiff ε hε
      exact ⟨M₀, fun M hM => by
        have := hM₀ M hM
        simpa only [Real.dist_eq, sub_zero, abs_abs] using this⟩
    exact tendsto_nhds_unique h1 h2

/-! ### Support and generic `ℓ₀`-support balanced `+`-gate descent (Lemma 3.4) -/

/-- The finite support `{i : Fin N | v i ≠ 0}` of a real vector `v : Fin N → ℝ`. -/
@[expose] noncomputable def vecSupport {N : ℕ} (v : Fin N → ℝ) : Finset (Fin N) :=
  letI := Classical.decEq ℝ
  Finset.univ.filter fun i => v i ≠ 0

theorem mem_vecSupport_iff {N : ℕ} {v : Fin N → ℝ} {i : Fin N} :
    i ∈ vecSupport v ↔ v i ≠ 0 := by
  classical
  simp [vecSupport]

theorem vecSupport_zero {N : ℕ} : vecSupport (0 : Fin N → ℝ) = ∅ := by
  ext i; simp [mem_vecSupport_iff]

theorem vecSupport_single_one {N : ℕ} (j : Fin N) :
    vecSupport (Pi.single j (1 : ℝ) : Fin N → ℝ) = {j} := by
  ext i
  rw [mem_vecSupport_iff, Finset.mem_singleton]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

theorem vecSupport_smul_pos {N : ℕ} {c : ℝ} (hc : 0 < c) (v : Fin N → ℝ) :
    vecSupport (fun i => c * v i) = vecSupport v := by
  ext i
  simp only [mem_vecSupport_iff, mul_ne_zero_iff, ne_eq, hc.ne', not_false_eq_true, true_and]

theorem vecSupport_add_subset {N : ℕ} (u v : Fin N → ℝ) :
    vecSupport (u + v) ⊆ vecSupport u ∪ vecSupport v := by
  intro i hi
  rw [mem_vecSupport_iff, Pi.add_apply] at hi
  rw [Finset.mem_union, mem_vecSupport_iff, mem_vecSupport_iff]
  by_contra h
  push Not at h
  exact hi (by simp [h.1, h.2])

/-- Output of the `ℓ₀`-support balanced descent (Lemma 3.4) for a vector `v₀` of support size `k`
in a program `P` with output generator set `S_out`. -/
structure BalancedAssignment (rule : ZeroIdRule) {N g : ℕ} (P : Program signature N g)
    (S_out : NonemptyVecs N) (v₀ : Fin N → ℝ) (k : ℕ) where
  /-- Index of the assigned binary addition gate. -/
  gate : Fin g
  /-- `gate` is a binary addition gate. -/
  gate_mem : gate ∈ addGateSet P
  /-- Generator set at `gate`. -/
  gateGen : NonemptyVecs N
  /-- `gateGen` matches `wireGen` at `gate`. -/
  gateGen_eq : wireGen rule P (.gate gate) = some gateGen
  /-- Positive accumulated cross-path scalar multiplier `Λ > 0`. -/
  lam : ℝ
  /-- Positivity of `lam`. -/
  lam_pos : 0 < lam
  /-- Generator vector `a ∈ S_{gate}`. -/
  vec : Fin N → ℝ
  /-- Membership `vec ∈ gateGen`. -/
  vec_mem : vec ∈ gateGen.val
  /-- Nonnegative complementary vector `w ∈ ℝ_{≥ 0}^N`. -/
  rem : Fin N → ℝ
  /-- Nonnegativity of `rem`. -/
  rem_nonneg : ∀ i, 0 ≤ rem i
  /-- Exact decomposition `lam * vec + rem = v₀`. -/
  decomp : ∀ i, lam * vec i + rem i = v₀ i
  /-- Lower support balance `k / 3 < |supp(vec)|`. -/
  supp_gt : k < 3 * (vecSupport vec).card
  /-- Upper support balance `|supp(vec)| ≤ 2k / 3`. -/
  supp_le : 3 * (vecSupport vec).card ≤ 2 * k
  /-- Substitution closure into the output generator set. -/
  closed : ∀ a ∈ gateGen.val, (fun i => lam * a i + rem i) ∈ S_out.val

private theorem addGateSet_gate_castSucc {N g : ℕ} (p : Program signature N g)
    (line : Line signature N g) {j : Fin g} (hj : j ∈ addGateSet p) :
    j.castSucc ∈ addGateSet (p.gate line) := by
  rw [mem_addGateSet_iff] at hj ⊢
  simpa [Program.lines] using hj

private theorem addGateSet_gate_last {N g : ℕ} (p : Program signature N g)
    (line : Line signature N g) (hop : line.op = .add) :
    Fin.last g ∈ addGateSet (p.gate line) := by
  rw [mem_addGateSet_iff]
  simpa [Program.lines] using hop

private def BalancedAssignment.liftGate {rule : ZeroIdRule} {N g : ℕ}
    {p : Program signature N g} {line : Line signature N g}
    {S_out : NonemptyVecs N} {v₀ : Fin N → ℝ} {k : ℕ}
    (B : BalancedAssignment rule p S_out v₀ k) :
    BalancedAssignment rule (p.gate line) S_out v₀ k where
  gate := B.gate.castSucc
  gate_mem := addGateSet_gate_castSucc p line B.gate_mem
  gateGen := B.gateGen
  gateGen_eq := by
    simpa only [wireGen, Program.trace, Wire.elim_gate, Program.eval_gate_castSucc] using
      B.gateGen_eq
  lam := B.lam
  lam_pos := B.lam_pos
  vec := B.vec
  vec_mem := B.vec_mem
  rem := B.rem
  rem_nonneg := B.rem_nonneg
  decomp := B.decomp
  supp_gt := B.supp_gt
  supp_le := B.supp_le
  closed := B.closed

private theorem descent_input_absurd {N : ℕ} {j : Fin N} {S : NonemptyVecs N}
    (hS : inputGen N j = some S) {v : Fin N → ℝ} (hv : v ∈ S.val)
    (hcard2 : 2 ≤ (vecSupport v).card) : False := by
  simp only [inputGen, Option.some.injEq] at hS
  subst hS
  rw [Finset.mem_singleton.mp hv, vecSupport_single_one, Finset.card_singleton] at hcard2
  omega

private theorem descent_add_step {rule : ZeroIdRule} {N g : ℕ}
    {p : Program signature N g} {S_out : NonemptyVecs N} {v₀ : Fin N → ℝ} {k : ℕ}
    (hk : 3 ≤ k) (wires : Fin 2 → Wire N g) {S : NonemptyVecs N}
    (hlast : wireGen rule (p.gate ⟨.add, wires⟩) (.gate (Fin.last g)) = some S)
    (hlast' : genInterp rule N .add (fun a => wireGen rule p (wires a)) = some S)
    {v : Fin N → ℝ} (hv : v ∈ S.val) {lam : ℝ} (hlam : 0 < lam)
    {rem : Fin N → ℝ} (hrem : ∀ i, 0 ≤ rem i)
    (hdec : ∀ i, lam * v i + rem i = v₀ i)
    (hgt : k < 3 * (vecSupport v).card)
    (hclosed : ∀ a ∈ S.val, (fun i => lam * a i + rem i) ∈ S_out.val)
    (ih : ∀ (w : Wire N g) (T : NonemptyVecs N), wireGen rule p w = some T →
      ∀ u ∈ T.val, ∀ (lam' : ℝ), 0 < lam' → ∀ (rem' : Fin N → ℝ), (∀ i, 0 ≤ rem' i) →
        (∀ i, lam' * u i + rem' i = v₀ i) → k < 3 * (vecSupport u).card →
        (∀ a ∈ T.val, (fun i => lam' * a i + rem' i) ∈ S_out.val) →
        2 ≤ (vecSupport u).card → (u = 0 → False) →
        Nonempty (BalancedAssignment rule p S_out v₀ k)) :
    Nonempty (BalancedAssignment rule (p.gate ⟨.add, wires⟩) S_out v₀ k) := by
  by_cases hbal : 3 * (vecSupport v).card ≤ 2 * k
  · exact ⟨⟨Fin.last _, addGateSet_gate_last p ⟨.add, wires⟩ rfl, S, hlast, lam, hlam,
      v, hv, rem, hrem, hdec, hgt, hbal, hclosed⟩⟩
  · classical
    obtain ⟨S₀, S₁, h0, h1, rfl⟩ := genInterp_add_eq_some_iff.mp hlast'
    obtain ⟨⟨u, u'⟩, hmem, rfl⟩ := Finset.mem_image.mp hv
    dsimp only at hdec hgt hbal hv
    rcases Finset.mem_product.mp hmem with ⟨hu, hu'⟩
    dsimp only at hu hu'
    have hsub : (vecSupport (u + u')).card ≤ (vecSupport u).card + (vecSupport u').card :=
      (Finset.card_le_card (vecSupport_add_subset u u')).trans (Finset.card_union_le _ _)
    have hstep : ∀ {w₁ w₂ : Wire N g} {T₁ T₂ : NonemptyVecs N} {a₁ a₂ : Fin N → ℝ},
        wireGen rule p w₁ = some T₁ → wireGen rule p w₂ = some T₂ →
        a₁ ∈ T₁.val → a₂ ∈ T₂.val →
        (∀ i, a₁ i + a₂ i = (u + u') i) →
        (∀ a ∈ T₁.val, a + a₂ ∈ (S₀.val ×ˢ S₁.val).image fun q => q.1 + q.2) →
        k < 3 * (vecSupport a₁).card →
        Nonempty (BalancedAssignment rule (p.gate ⟨.add, wires⟩) S_out v₀ k) := by
      intro w₁ w₂ T₁ T₂ a₁ a₂ hw₁ hw₂ ha₁ ha₂ hsum hpair hgt'
      obtain ⟨B⟩ := ih w₁ T₁ hw₁ a₁ ha₁ lam hlam (fun i => rem i + lam * a₂ i)
        (fun i => add_nonneg (hrem i)
          (mul_nonneg hlam.le (wireGen_nonneg rule p w₂ T₂ hw₂ a₂ ha₂ i)))
        (fun i => by
          have h1 := hdec i
          have h2 := hsum i
          simp only [Pi.add_apply] at h1 h2
          nlinarith)
        hgt'
        (fun a ha => by
          have heq : (fun i => lam * a i + (rem i + lam * a₂ i)) =
              (fun i => lam * (a + a₂) i + rem i) := by
            funext i
            simp only [Pi.add_apply]
            ring
          rw [heq]
          exact hclosed (a + a₂) (hpair a ha))
        (by omega)
        (fun h0' => by
          rw [h0', vecSupport_zero, Finset.card_empty] at hgt'
          omega)
      exact ⟨B.liftGate⟩
    by_cases hcmp : (vecSupport u').card ≤ (vecSupport u).card
    · exact hstep h0 h1 hu hu' (fun _ => rfl)
        (fun a ha => Finset.mem_image.mpr ⟨(a, u'), Finset.mem_product.mpr ⟨ha, hu'⟩, rfl⟩)
        (by omega)
    · exact hstep h1 h0 hu' hu (fun i => add_comm _ _)
        (fun a ha => Finset.mem_image.mpr
          ⟨(u, a), Finset.mem_product.mpr ⟨hu, ha⟩, add_comm u a⟩)
        (by omega)

/-- Phase 1 + Phase 2 unified induction on `P`: given any invariant tuple with
`k < 3 * |supp(v)|` (and `3 ≤ k`), descend to a binary addition gate with
`k < 3 * |supp(a)| ≤ 2 * k`. -/
private theorem descent_aux {rule : ZeroIdRule} {N g : ℕ} (P : Program signature N g)
    {S_out : NonemptyVecs N} {v₀ : Fin N → ℝ} {k : ℕ} (hk : 3 ≤ k)
    (w : Wire N g) (S : NonemptyVecs N) (hS : wireGen rule P w = some S)
    (v : Fin N → ℝ) (hv : v ∈ S.val)
    (lam : ℝ) (hlam : 0 < lam)
    (rem : Fin N → ℝ) (hrem : ∀ i, 0 ≤ rem i)
    (hdec : ∀ i, lam * v i + rem i = v₀ i)
    (hgt : k < 3 * (vecSupport v).card)
    (hclosed : ∀ a ∈ S.val, (fun i => lam * a i + rem i) ∈ S_out.val) :
    Nonempty (BalancedAssignment rule P S_out v₀ k) := by
  have hcard2 : 2 ≤ (vecSupport v).card := by omega
  have hzero_absurd : v = 0 → False := fun h0 => by
    rw [h0, vecSupport_zero, Finset.card_empty] at hcard2
    omega
  induction P generalizing S v lam rem with
  | empty =>
    cases w with
    | input j => exact (descent_input_absurd hS hv hcard2).elim
    | gate j => exact j.elim0
  | gate p line ih =>
    cases w with
    | input j => exact (descent_input_absurd hS hv hcard2).elim
    | gate j =>
      refine Fin.lastCases ?_ (fun m hcast => ?_) j hS
      · intro hlast
        have hlast' :
            genInterp rule N line.op (fun a => wireGen rule p (line.wires a)) = some S := by
          rw [wireGen, Program.trace_gateWire, Program.gateFunction_gate_last] at hlast
          exact hlast
        rcases line with ⟨op, wires⟩
        cases op with
        | const _ =>
          simp only [genInterp, Option.some.injEq] at hlast'
          subst hlast'
          exact (hzero_absurd (Finset.mem_singleton.mp hv)).elim
        | extId => simp [genInterp] at hlast'
        | scale c hc =>
          classical
          simp only [genInterp] at hlast'
          cases h0 : wireGen rule p (wires 0) with
          | none =>
            cases rule with
            | toId => simp [h0] at hlast'
            | toZero =>
              by_cases hc0 : c = 0
              · simp only [h0, hc0, ↓reduceIte, Option.some.injEq] at hlast'
                subst hlast'
                exact (hzero_absurd (Finset.mem_singleton.mp hv)).elim
              · simp [h0, hc0] at hlast'
          | some S₀ =>
            by_cases hc0 : c = 0
            · simp only [h0, hc0, ↓reduceIte, Option.some.injEq] at hlast'
              subst hlast'
              exact (hzero_absurd (Finset.mem_singleton.mp hv)).elim
            · have hcpos : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
              simp only [h0, hc0, ↓reduceIte, Option.some.injEq] at hlast'
              subst hlast'
              obtain ⟨v₀', hv₀', rfl⟩ := Finset.mem_image.mp hv
              have hsupp := vecSupport_smul_pos hcpos v₀'
              obtain ⟨B⟩ := ih (wires 0) S₀ h0 v₀' hv₀' (lam * c) (mul_pos hlam hcpos)
                rem hrem (fun i => by rw [mul_assoc]; exact hdec i) (hsupp ▸ hgt)
                (fun a ha => by
                  simpa only [mul_assoc] using hclosed (fun i => c * a i)
                    (Finset.mem_image_of_mem _ ha))
                (hsupp ▸ hcard2)
                (fun h0' => hzero_absurd (by funext i; simp [h0']))
              exact ⟨B.liftGate⟩
        | ext r =>
          classical
          simp only [genInterp] at hlast'
          split_ifs at hlast' with hne
          injection hlast' with hSeq
          subst hSeq
          obtain ⟨idx, hidx, hvidx⟩ := Finset.mem_biUnion.mp hv
          cases harg : wireGen rule p (wires idx) with
          | none => simp [harg] at hvidx
          | some Sidx =>
            simp only [harg] at hvidx
            obtain ⟨B⟩ := ih (wires idx) Sidx harg v hvidx lam hlam rem hrem hdec hgt
              (fun a ha => hclosed a (Finset.mem_biUnion.mpr ⟨idx, hidx, by simp [harg, ha]⟩))
              hcard2 hzero_absurd
            exact ⟨B.liftGate⟩
        | add =>
          exact descent_add_step hk wires hlast hlast' hv hlam hrem hdec hgt hclosed ih
      · obtain ⟨B⟩ := ih (.gate m) S
          (by simpa only [wireGen, Program.trace, Wire.elim_gate,
            Program.eval_gate_castSucc] using hcast)
          v hv lam hlam rem hrem hdec hgt hclosed hcard2 hzero_absurd
        exact ⟨B.liftGate⟩

/-- **`ℓ₀`-Support Balanced `+`-Gate Assignment (Lemma 3.4):**
Given any generator vector `v₀ ∈ S_out` of support cardinality `k ≥ 3`, there exists a binary
addition gate assignment `B` with `lam > 0`, `lam * vec + rem = v₀`,
`k < 3 * |supp(vec)| ≤ 2 * k`, and `∀ a ∈ S_{gate}, lam * a + rem ∈ S_out`. -/
theorem exists_balancedAddGate {rule : ZeroIdRule} {N g : ℕ}
    (P : Program signature N g) (out : Wire N g)
    {S_out : NonemptyVecs N} (hout : wireGen rule P out = some S_out)
    {v₀ : Fin N → ℝ} (hv₀ : v₀ ∈ S_out.val)
    {k : ℕ} (hk : 3 ≤ k) (hsupp : (vecSupport v₀).card = k) :
    Nonempty (BalancedAssignment rule P S_out v₀ k) :=
  descent_aux P hk out S_out hout v₀ hv₀ 1 zero_lt_one 0 (fun _ => le_refl 0)
    (fun i => by simp) (by omega)
    (fun a ha => by simpa only [one_mul, Pi.zero_apply, add_zero] using ha)

end Cslib.Circuits.ScalarTropical
