/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.LinearAlgebra.BoxGainCertificate
public import CslibFrontier.Algorithms.LinearAlgebra.BoxLyapunovCertificate
public import CslibFrontier.Foundations.Analysis.ODE.DescriptorPerturbation
public import CslibFrontier.Languages.Electrical.NetlistInstability
public import CslibFrontier.Languages.Electrical.NetlistTolerance
public import CslibFrontier.Languages.Electrical.SparseDecoupling
import Mathlib.Data.List.GetD

/-!
# Certified stability of a circuit for every value of several components

`Cslib.Electrical.Text.NetlistCert.check` certifies a netlist with fixed element values. This module
certifies a parsed netlist `P` with a tolerance declaration `D`
(`Cslib.Electrical.Text.ToleranceDecl`): if `NetlistBoxCert.check cert D P` accepts, then for
**every** admitted `θ` the instance `D.substitute θ P` has an operating point to which every
trajectory with zero input converges exponentially, with the same constants for all `θ`
(`Cslib.Electrical.Text.NetlistBoxCert.exists_stable_of_check`). The operating point may depend on
`θ`. The conclusion for one `θ` is that of `NetlistCert.Guarantee`, parts 1 to 3, with an operating
point that is asserted to exist instead of being computed.

The cost is that of one matrix inequality whose size is the number of differential states plus the
number of varying elements; the corners of the box are not visited.

## The method

One instance, the *centre* (`NetlistBoxCert.centre`, untrusted), is reduced to a state equation by a
structured decoupling, as a fixed netlist is. A resistance, capacitance or inductance that differs
from its value at the centre by `-h` is the centre with an additional input `w = h z` in the
equation of that branch: `z` is the branch current for a resistor, the derivative of the branch
voltage for a capacitor and the derivative of the branch current for an inductor
(`Netlist.VariesTo.isPerturbation`). The additional inputs are the columns of
`Netlist.valueInputs`, so the reduced system with these inputs is checked by the existing
`Cslib.LinearAlgebra.SparseRealizationCert`. The rest is the certificate
`Cslib.LinearAlgebra.BoxLyapunovCert` for a system with constant, unknown gains: a Lyapunov function
that depends on the element values, see
`CslibFrontier.Foundations.Analysis.ODE.ParameterDependentLyapunov`.

`ValueRangeCert.lyap` is a tree of such certificates. A single one is `.leaf c`. A node splits the
range of one varying element, so that a box without a common certificate can be covered by several;
the reduction at the centre is shared.

## Assumptions and limits

* **Constant values.** An element value is unknown but does not change with time.
* **Elements.** A parameter of `D` may set resistors, capacitors and inductors. If it names a source
  or a controlled source, the check fails. A declared name that names no branch sets nothing, as for
  `ToleranceDecl.substitute`.
* **Shared parameters.** If a parameter sets several elements, their values are treated as
  independent. The conclusion still holds, but the check may fail where a check that uses the
  dependence would not.
* **Positive values.** The check requires the lower end of each range to be positive.
* **Rational values.** The instances of a `ToleranceDecl` have rational values.
  `ValueRangeCert.exists_stable_of_check_real` states the same for real values, for the modified
  nodal equations with these values.
* **Zero input.** Nothing is said about the response to an input.
* A rejection says nothing about the circuit. An unstable instance is shown by an instability
  certificate for it, and then every certificate of the box is rejected
  (`Text.NetlistBoxCert.check_eq_false_of_instability`).

## Main definitions

* `Cslib.Electrical.ValueRange`, `Cslib.Electrical.Netlist.VariesTo`: element values in ranges.
* `Cslib.Electrical.ValueRangeCert`, `Cslib.Electrical.ValueRangeCert.check`: the certificate for a
  netlist and a list of ranges.
* `Cslib.Electrical.Text.ToleranceDecl.valueRanges`, `Cslib.Electrical.Text.NetlistBoxCert`,
  `Cslib.Electrical.Text.NetlistBoxCert.check`: the certificate for a tolerance declaration.

## Main results

* `Cslib.Electrical.Netlist.VariesTo.isPerturbation`: the modified nodal equations of an instance
  are those of the centre with the gains closed around them.
* `Cslib.Electrical.ValueRangeCert.exists_stable_of_check_real`,
  `Cslib.Electrical.ValueRangeCert.exists_stable_of_check`.
* `Cslib.Electrical.Text.NetlistBoxCert.exists_stable_of_check`,
  `Cslib.Electrical.Text.NetlistBoxCert.check_eq_false_of_instability`.
-/

public section

open Set Matrix Mathlib.Tactic.Matrix Cslib.LinearAlgebra
open Cslib.ForMathlib (ParametricLoop)
open Cslib.ForMathlib.DescriptorSystem (IsPerturbation loop)
open Cslib.LinearAlgebra.BoxGain (BoxTree)

namespace Cslib.Electrical

/-- Whether the value of an element multiplies a derivative: a capacitor or an inductor. -/
@[expose] def Element.isReactive : Element → Bool
  | .capacitor _ | .inductor _ => true
  | _ => false

/-- A branch whose element takes a value in a range. -/
structure ValueRange where
  /-- The position of the branch in the netlist. -/
  branch : ℕ
  /-- The least value. -/
  lo : ℚ
  /-- The greatest value. -/
  hi : ℚ

instance : Inhabited ValueRange := ⟨⟨0, 0, 0⟩⟩

namespace Netlist

variable (c : Netlist) (rs : List ValueRange)

/-- The value of the resistor, capacitor or inductor on branch `b`, and `0` for other elements. -/
@[expose] def value (b : ℕ) : ℚ := (c.branch b).elem.value?.getD 0

/-- The sparse row of the quantity that the value of branch `b` multiplies: the branch voltage for a
capacitor (`C v'`), the branch current for a resistor (`R i`) and an inductor (`L i'`). -/
@[expose] def valueRow (b : ℕ) : List (ℕ × ℚ) :=
  match (c.branch b).elem with
  | .capacitor _ => vSparse c.nodes (c.branch b).pos (c.branch b).neg
  | _ => [(c.nodes + b, 1)]

/-- The sparse rows of the input matrix with one column per range: column `k` enters the equation of
the branch of range `k`. -/
@[expose] def valueInputs : List (List (ℕ × ℚ)) :=
  List.replicate c.nodes [] ++ (List.range c.branches.length).map fun b =>
    if b ∈ rs.map (·.branch) then [((rs.map (·.branch)).idxOf b, 1)] else []

/-- The sparse rows of the quantities that the varying values multiply, one per range. -/
@[expose] def valueOutputs : List (List (ℕ × ℚ)) := rs.map fun r => c.valueRow r.branch

/-- The ranges of the gains: the gain of range `r` is the value of its branch in `c` minus the
varying value, so it lies in `[value - r.hi, value - r.lo]`. -/
@[expose] def gainRanges : List GainRange :=
  rs.map fun r => ⟨(c.branch r.branch).elem.isReactive, c.value r.branch - r.hi,
    c.value r.branch - r.lo⟩

/-- **`c'` is `c` with the values `v b` on the branches `b` of `rs`** and nothing else changed. That
the values lie in the ranges is not part of it. -/
structure VariesTo (c : Netlist) (rs : List ValueRange) (v : ℕ → ℚ) (c' : Netlist) : Prop where
  /-- The input ports are the same. -/
  inputs : c'.inputs = c.inputs
  /-- The nodes are the same. -/
  nodes : c'.nodes = c.nodes
  /-- The number of branches is the same. -/
  length : c'.branches.length = c.branches.length
  /-- Only the listed values differ. -/
  branch : ∀ b < c.branches.length, c'.branch b =
    if b ∈ rs.map (·.branch) then { c.branch b with elem := (c.branch b).elem.withValue (v b) }
    else c.branch b

variable {c rs}

/-- The modified nodal equations of `c` for `N` unknowns, without sources and with the inputs
`valueInputs`. `N` is `c.size`, or the size of a netlist that varies from `c`, which is equal but
not definitionally so. -/
@[expose] noncomputable def valueSystem (c : Netlist) (rs : List ValueRange) (N : ℕ) :
    DescriptorSystem (Fin N) (Fin rs.length) where
  E := realOfSparse N N c.eSparse
  F := realOfSparse N N c.fSparse
  G := realOfSparse N rs.length (c.valueInputs rs)
  b := 0

private theorem getD_valueInputs (hn : (rs.map (·.branch)).Nodup) {r k : ℕ} (hr : r < c.size)
    (hk : k < rs.length) : sparseGet ((c.valueInputs rs).getD r []) k =
      if c.nodes ≤ r ∧ (rs.getD k default).branch = r - c.nodes then 1 else 0 := by
  rw [valueInputs]
  by_cases hrn : r < c.nodes
  · rw [List.getD_append _ _ _ _ (by simpa using hrn)]
    simp [List.getD_eq_getElem?_getD, hrn]
  · obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 hrn)
    have hb : b < c.branches.length := by simp only [size] at hr; omega
    rw [List.getD_append_right _ _ _ _ (by simp)]
    have hkb : (rs.getD k default).branch = (rs.map (·.branch))[k]'(by simpa using hk) := by
      simp [List.getD_eq_getElem?_getD, hk]
    simp only [List.length_replicate, Nat.add_sub_cancel_left, List.getD_eq_getElem?_getD,
      List.getElem?_map, List.getElem?_range hb, Option.map_some, Option.getD_some,
      Nat.le_add_right, true_and]
    rw [← List.getD_eq_getElem?_getD, hkb]
    split_ifs with h₁ h₂ h₂
    · rw [sparseGet_cons, sparseGet_nil]
      simp only [← h₂, hn.idxOf_getElem, ↓reduceIte, add_zero]
    · rw [sparseGet_cons, sparseGet_nil, add_zero, ite_eq_right]
      rintro rfl
      exact h₂ (List.getElem_idxOf _)
    · exact absurd (h₂ ▸ List.getElem_mem _) h₁
    · rfl

/-- The entries of `valueRow`. -/
private theorem sparseGet_valueRow (b j : ℕ) : sparseGet (c.valueRow b) j =
    if (c.branch b).elem matches .capacitor _ then vrow c.nodes (c.branch b).pos (c.branch b).neg j
    else crow c.nodes b j := by
  rw [valueRow]
  cases (c.branch b).elem <;> simp [sparseGet_vSparse, sparseGet_cons, crow, eq_comm]

/-- The stamps of an element with a value. -/
private theorem entry_withValue {c' : Netlist} {v : ℚ} {b : ℕ} (hn : c'.nodes = c.nodes)
    (hb : c'.branch b = { c.branch b with elem := (c.branch b).elem.withValue v })
    (hv : (c.branch b).elem.value?.isSome) (j : ℕ) :
    (c'.eEntry (c.nodes + b) j = if (c.branch b).elem.isReactive then v * sparseGet (c.valueRow b) j
      else 0) ∧
    (c.eEntry (c.nodes + b) j = if (c.branch b).elem.isReactive then
      c.value b * sparseGet (c.valueRow b) j else 0) ∧
    c'.fEntry (c.nodes + b) j = c.fEntry (c.nodes + b) j +
      if (c.branch b).elem.isReactive then 0 else (c.value b - v) * sparseGet (c.valueRow b) j := by
  simp only [sparseGet_valueRow, eEntry, fEntry, hn, value, hb, Nat.add_sub_cancel_left,
    Nat.not_lt.2 (Nat.le_add_right _ _), ↓reduceIte]
  cases h : (c.branch b).elem <;>
    simp_all [Element.withValue, Element.stamp, Element.isReactive, Element.value?]; ring

private theorem mul_diagonal_mul_apply (hn : (rs.map (·.branch)).Nodup) {N : ℕ} (hN : N = c.size)
    (f : Fin rs.length → ℝ) (i j : Fin N) :
    ((c.valueSystem rs N).G * diagonal f * realOfSparse rs.length N (c.valueOutputs rs)) i j =
      ∑ k : Fin rs.length, if c.nodes ≤ i ∧ (rs.getD k default).branch = i - c.nodes then
        f k * ((sparseGet (c.valueRow (i - c.nodes)) j : ℚ) : ℝ) else 0 := by
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hG : (c.valueSystem rs N).G i k =
      if c.nodes ≤ i ∧ (rs.getD k default).branch = i - c.nodes then 1 else 0 := by
    simp only [valueSystem, map_apply, ofSparse_apply,
      getD_valueInputs hn (i.is_lt.trans_eq hN) k.is_lt]
    split_ifs <;> simp
  rw [mul_diagonal, hG]
  split_ifs with h
  · rw [one_mul]
    congr 1
    simp only [map_apply, ofSparse_apply, valueOutputs]
    congr 2
    rw [← h.2]
    simp [List.getD_eq_getElem?_getD]
  · simp

/-- A sum over the listed values, of which at most one is at a given branch. -/
private theorem sum_branch (hn : (rs.map (·.branch)).Nodup) {k₀ : Fin rs.length} {i : ℕ}
    (hi : c.nodes ≤ i) (hk : (rs.getD k₀ default).branch = i - c.nodes) (g : Fin rs.length → ℝ) :
    ∑ k : Fin rs.length, (if c.nodes ≤ i ∧ (rs.getD k default).branch = i - c.nodes then g k
      else 0) = g k₀ := by
  rw [Finset.sum_eq_single_of_mem k₀ (Finset.mem_univ _), ite_eq_left ⟨hi, hk⟩]
  refine fun k _ hne => ite_eq_right fun h => hne ?_
  have he : (rs.map (·.branch))[(k : ℕ)]'(by simp) = (rs.map (·.branch))[(k₀ : ℕ)]'(by simp) := by
    simpa [List.getD_eq_getElem?_getD] using h.2.trans hk.symm
  exact Fin.ext ((List.Nodup.getElem_inj_iff hn).1 he)

private theorem branch_getD_mem (k : Fin rs.length) :
    (rs.getD k default).branch ∈ rs.map (·.branch) :=
  List.mem_map.2 ⟨_, by simp [List.getD_eq_getElem?_getD], rfl⟩

/-- **An instance is the centre with gains around it.** If `c'` is `c` with other nonzero values,
its modified nodal equations are those of `c` with the gain `value - v` in each varying branch. -/
theorem VariesTo.isPerturbation {v : ℕ → ℚ} {c' : Netlist} (h : c.VariesTo rs v c')
    (hn : (rs.map (·.branch)).Nodup)
    (hrs : ∀ b ∈ rs.map (·.branch), b < c.branches.length ∧ (c.branch b).elem.value?.isSome ∧
      v b ≠ 0) :
    IsPerturbation (c.valueSystem rs c'.size) (realOfSparse rs.length c'.size (c.valueOutputs rs))
      (fun k => (c.branch (rs.getD k default).branch).elem.isReactive)
      (fun k => ((c.value (rs.getD k default).branch - v (rs.getD k default).branch : ℚ) : ℝ))
      c'.mna := by
  have hN : c'.size = c.size := by simp only [size, h.nodes, h.length]
  have hE : ∀ i j : Fin c'.size, (c.valueSystem rs c'.size).E i j = (c.eEntry i j : ℝ) :=
    fun i j => by
      simp only [valueSystem, map_apply, ofSparse_apply, sparseGet_eSparse (i.is_lt.trans_eq hN)]
  have hF : ∀ i j : Fin c'.size, (c.valueSystem rs c'.size).F i j = (c.fEntry i j : ℝ) :=
    fun i j => by
      have := congrFun (congrFun (mna_F_eq (c := c)) ⟨i, i.is_lt.trans_eq hN⟩)
        ⟨j, j.is_lt.trans_eq hN⟩
      rw [F_apply] at this
      exact this.symm
  -- rows of the nodes, of the varying branches and of the other branches
  have hrow : ∀ (i : Fin c'.size), (i < c.nodes) ∨
      (∃ k₀ : Fin rs.length, c.nodes ≤ i ∧ (rs.getD k₀ default).branch = i - c.nodes) ∨
      (c.nodes ≤ i ∧ i - c.nodes < c.branches.length ∧ i - c.nodes ∉ rs.map (·.branch)) := by
    intro i
    rcases Nat.lt_or_ge i c.nodes with hi | hi
    · exact .inl hi
    by_cases hm : (i : ℕ) - c.nodes ∈ rs.map (·.branch)
    · obtain ⟨k, hk, he⟩ := List.getElem_of_mem hm
      exact .inr (.inl ⟨⟨k, by simpa using hk⟩, hi, by
        simpa [List.getD_eq_getElem?_getD, show k < rs.length by simpa using hk] using he⟩)
    · have := i.is_lt.trans_eq hN
      simp only [size] at this
      exact .inr (.inr ⟨hi, by omega, hm⟩)
  have hzero : ∀ (i : Fin c'.size) (g : Fin rs.length → ℝ),
      (i < c.nodes ∨ (i : ℕ) - c.nodes ∉ rs.map (·.branch)) →
      ∑ k : Fin rs.length, (if c.nodes ≤ i ∧ (rs.getD k default).branch = i - c.nodes then g k
        else 0) = 0 := fun i g hi => Finset.sum_eq_zero fun k _ => ite_eq_right fun hk => by
    rcases hi with hi | hi
    · omega
    · exact hi (hk.2 ▸ branch_getD_mem k)
  have hentry : ∀ k : Fin rs.length, _ := fun k =>
    entry_withValue (c := c) (c' := c') (v := v (rs.getD k default).branch)
      (b := (rs.getD k default).branch) h.nodes
      ((h.branch _ (hrs _ (branch_getD_mem k)).1).trans (ite_eq_left (branch_getD_mem k)))
      (hrs _ (branch_getD_mem k)).2.1
  refine ⟨?_, ?_, fun k hk => ?_⟩
  · ext i j
    rw [Matrix.sub_apply, mul_diagonal_mul_apply hn hN, hE, E_apply]
    rcases hrow i with hi | ⟨k₀, hi, hk₀⟩ | ⟨hi, hl, hm⟩
    · rw [hzero i _ (.inl hi), eEntry, eEntry, ite_eq_left hi, ite_eq_left (by rwa [h.nodes])]
      simp
    · rw [sum_branch hn hi hk₀]
      obtain ⟨h₁, h₂, -⟩ := hentry k₀ j
      rw [hk₀, Nat.add_sub_cancel' hi] at h₁ h₂
      rw [h₁, h₂, hk₀]
      split_ifs <;> push_cast <;> ring
    · rw [hzero i _ (.inr hm), sub_zero, eEntry, eEntry, h.nodes, h.branch _ hl, ite_eq_right hm]
  · ext i j
    rw [Matrix.add_apply, mul_diagonal_mul_apply hn hN, hF, F_apply]
    rcases hrow i with hi | ⟨k₀, hi, hk₀⟩ | ⟨hi, hl, hm⟩
    · rw [hzero i _ (.inl hi), add_zero, fEntry, fEntry, ite_eq_left hi,
        ite_eq_left (by rwa [h.nodes]), h.nodes]
      have hj := j.is_lt.trans_eq hN
      simp only [size] at hj
      by_cases hjn : c.nodes ≤ j
      · rw [ite_eq_left hjn, ite_eq_left hjn, h.branch _ (by omega)]
        split_ifs <;> rfl
      · rw [ite_eq_right hjn, ite_eq_right hjn]
    · rw [sum_branch hn hi hk₀]
      obtain ⟨-, -, h₃⟩ := hentry k₀ j
      rw [hk₀, Nat.add_sub_cancel' hi] at h₃
      rw [h₃, hk₀]
      split_ifs <;> push_cast <;> ring
    · rw [hzero i _ (.inr hm), add_zero, fEntry, fEntry, h.nodes, h.branch _ hl, ite_eq_right hm,
        ite_eq_right (not_lt.2 hi), ite_eq_right (not_lt.2 hi)]
  · obtain ⟨hl, -, hv⟩ := hrs _ (branch_getD_mem k)
    refine ⟨Pi.single ⟨c.nodes + (rs.getD k default).branch, by rw [hN]; simp only [size]; omega⟩
      ((v (rs.getD k default).branch : ℝ)⁻¹), ?_⟩
    ext j
    rw [single_vecMul, Pi.smul_apply, Matrix.row_apply, E_apply, (hentry k j).1,
      ite_eq_left hk, smul_eq_mul, Rat.cast_mul, inv_mul_cancel_left₀ (by exact_mod_cast hv)]
    simp [valueOutputs, ofSparse_apply, List.getD_eq_getElem?_getD]

/-- A netlist that varies from a well-formed one in positive values is well formed. -/
private theorem VariesTo.check {v : ℕ → ℚ} {c' : Netlist} (h : c.VariesTo rs v c')
    (hc : c.check = true) (hv : ∀ b ∈ rs.map (·.branch), 0 < v b) : c'.check = true := by
  simp only [Netlist.check, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hc ⊢
  intro br hbr
  obtain ⟨b, hb, rfl⟩ := List.getElem_of_mem hbr
  have hb' : b < c.branches.length := h.length ▸ hb
  have hbr' : c'.branches[b] = c'.branch b := by
    rw [Netlist.branch, List.getD_eq_getElem _ _ hb]
  have h₀ := hc _ (List.getElem_mem hb')
  have hbc : c.branches[b] = c.branch b := by rw [Netlist.branch,
    List.getD_eq_getElem _ _ hb']
  rw [hbc] at h₀
  rw [hbr', h.branch b hb', h.nodes, h.inputs]
  split_ifs with hm
  · have hv0 := hv b hm
    generalize c.branch b = br at h₀ ⊢
    obtain ⟨p, q, e⟩ := br
    cases e <;> simp_all [Element.withValue, Element.check]
  · exact h₀

end Netlist

/-- The rows of `m` rows of `n` entries of the matrix with sparse rows `X`. -/
@[expose] def denseRows (m n : ℕ) (X : List (List (ℕ × ℚ))) : List (List ℚ) :=
  rowsOf m n fun i j => sparseGet (X.getD i []) j

private theorem ofLists_denseRows (m n : ℕ) (X : List (List (ℕ × ℚ))) :
    ofLists m n (denseRows m n X) = ofSparse m n X := by
  ext i j
  simp [denseRows, rowsOf, ofLists_apply, ofList_apply, ofSparse_apply,
    List.getD_eq_getElem?_getD]

/-- **A certificate for the values of a netlist in ranges**, untrusted: a reduction of the netlist
itself, the centre, and certificates for the reduced system. -/
structure ValueRangeCert where
  /-- The structured decoupling of the modified nodal equations of the centre. -/
  dec : SparseDecouplingCert
  /-- The input data of the realization for the inputs `Netlist.valueInputs`. -/
  real : SparseRealizationCert
  /-- The certificates for the reduced system, on a subdivision of the box of gains; `.leaf c` for a
  single one. Coordinate `k` is the gain of range `k`. -/
  lyap : BoxTree BoxLyapunovCert

namespace ValueRangeCert

variable (cert : ValueRangeCert) (c : Netlist) (rs : List ValueRange)

/-- The reduced system `ẋ = A x + B w`, `v = C x + D w` of the centre, from the inputs of the
varying branches to the quantities that the values multiply. -/
@[expose] def system : RatLTI cert.dec.k rs.length rs.length where
  A := cert.dec.A
  B := denseRows cert.dec.k rs.length cert.real.B
  C := denseRows rs.length cert.dec.k
    (SparseRealizationCert.outputRows cert.dec (c.valueOutputs rs))
  D := denseRows rs.length rs.length (cert.real.feedthroughRows cert.dec (c.valueOutputs rs))

/-- The part of the check that does not involve `lyap`: the centre is well formed, the ranges are on
distinct branches with a resistor, capacitor or inductor and have positive lower ends, the
decoupling and the realization are accepted, and the quantities under a derivative do not depend
directly on the inputs. -/
@[expose] def checkReduction : Bool :=
  c.check && decide (rs.map (·.branch)).Nodup &&
    (rs.all fun r => decide (r.branch < c.branches.length) &&
      (c.branch r.branch).elem.value?.isSome && decide (0 < r.lo)) &&
    cert.dec.check c.size c.eSparse c.fSparse &&
    cert.real.check cert.dec c.size c.eSparse c.fSparse (c.valueInputs rs) &&
    (List.finRange rs.length).all fun k =>
      !((c.gainRanges rs).getD k default).rate || (List.finRange rs.length).all fun j =>
        RatLTI.entry (cert.system c rs).D k j == 0

/-- **The checker**: the reduction is accepted, and every leaf certificate is accepted for the
reduced system on its part of the box of gains. -/
@[expose] def check : Bool :=
  cert.checkReduction c rs && cert.lyap.check
    (fun d a b => d.check (cert.system c rs) (BoxLyapunovCert.boxRanges
      (fun k : Fin rs.length => ((c.gainRanges rs).getD k default).rate) a b))
    (fun k => ((c.gainRanges rs).getD k default).lo) fun k => ((c.gainRanges rs).getD k default).hi

variable {cert c rs}

private theorem gainRanges_getD (k : Fin rs.length) : (c.gainRanges rs).getD k default =
    ⟨(c.branch (rs.getD k default).branch).elem.isReactive,
      c.value (rs.getD k default).branch - (rs.getD k default).hi,
      c.value (rs.getD k default).branch - (rs.getD k default).lo⟩ := by
  simp [Netlist.gainRanges, List.getD_eq_getElem?_getD]

/-- Constants for the leaves of a tree give constants for the box. -/
private theorem exists_uniform {α : Type} {cell : α → (ℕ → ℚ) → (ℕ → ℚ) → Bool}
    {Q : ℝ → ℝ → (ℕ → ℝ) → Prop}
    (hmono : ∀ {M M' β β' x}, 0 ≤ M' → M ≤ M' → β' ≤ β → Q M β x → Q M' β' x)
    (hleaf : ∀ d a b, cell d a b = true → ∃ M β : ℝ, 0 < β ∧
      ∀ x : ℕ → ℝ, (∀ i, (a i : ℝ) ≤ x i ∧ x i ≤ b i) → Q M β x) (t : BoxTree α)
    {lo hi : ℕ → ℚ} (h : t.check cell lo hi = true) : ∃ M β : ℝ, 0 < β ∧
      ∀ x : ℕ → ℝ, (∀ i, (lo i : ℝ) ≤ x i ∧ x i ≤ hi i) → Q M β x := by
  induction t generalizing lo hi with
  | leaf d => exact hleaf d lo hi h
  | split i c l r ihl ihr =>
    simp only [BoxTree.check, Bool.and_eq_true] at h
    obtain ⟨M₁, β₁, hβ₁, h₁⟩ := ihl h.1
    obtain ⟨M₂, β₂, hβ₂, h₂⟩ := ihr h.2
    refine ⟨max (max M₁ M₂) 0, min β₁ β₂, lt_min hβ₁ hβ₂, fun x hx => ?_⟩
    by_cases hc : x i ≤ c
    · refine hmono (le_max_right _ _) ((le_max_left _ _).trans (le_max_left _ _))
        (min_le_left _ _) (h₁ x fun k => ⟨(hx k).1, ?_⟩)
      by_cases hk : k = i
      · subst hk; simpa using hc
      · simpa only [hk, ↓reduceIte] using (hx k).2
    · refine hmono (le_max_right _ _) ((le_max_right _ _).trans (le_max_left _ _))
        (min_le_right _ _) (h₂ x fun k => ⟨?_, (hx k).2⟩)
      by_cases hk : k = i
      · subst hk; simpa using (not_le.1 hc).le
      · simpa only [hk, ↓reduceIte] using (hx k).1

/-- **Stability for all real values in the ranges.** If the check accepts, there are `M` and `α > 0`
such that for all real values `v k` in the ranges the modified nodal equations `T` with these values
have an equilibrium `z₀`, a solution from every differential state, and
`‖z t - z₀‖ ≤ M exp (-α t) ‖z 0 - z₀‖` for every solution on `[0, ∞)` with zero input. Here `T` is
any descriptor system that differs from the equations of `c` in the listed values
(`IsPerturbation`, with the gains `value - v k`); netlists have rational values, so for them see
`exists_stable_of_check`. -/
theorem exists_stable_of_check_real (h : cert.check c rs = true) :
    ∃ M α : ℝ, 0 < α ∧ ∀ v : Fin rs.length → ℝ,
      (∀ k : Fin rs.length, ((rs.getD k default).lo : ℝ) ≤ v k ∧ v k ≤ (rs.getD k default).hi) →
      ∀ T : DescriptorSystem (Fin c.size) (Fin c.inputs),
        IsPerturbation (c.valueSystem rs c.size) (realOfSparse rs.length c.size (c.valueOutputs rs))
          (fun k => (c.branch (rs.getD k default).branch).elem.isReactive)
          (fun k => (c.value (rs.getD k default).branch : ℝ) - v k) T →
        ∃ z₀, T.IsEquilibrium z₀ ∧
          (∀ x₀ : Fin cert.dec.k → ℝ, ∃ z, T.IsSolutionOn 0 z (Ici 0) ∧
            realOfSparse cert.dec.k c.size cert.dec.Uᵢ *ᵥ (z 0 - z₀) = x₀) ∧
          ∀ z, T.IsSolutionOn 0 z (Ici 0) → ∀ t ≥ 0, ‖WithLp.toLp 2 (z t - z₀)‖ ≤
            M * Real.exp (-(α * t)) * ‖WithLp.toLp 2 (z 0 - z₀)‖ := by
  rw [check, Bool.and_eq_true] at h
  obtain ⟨h, hl⟩ := h
  simp only [checkReduction, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨-, hd⟩, he⟩, hD⟩ := h
  set rate : Fin rs.length → Bool := fun k => (c.branch (rs.getD k default).branch).elem.isReactive
  have hrate : (fun k : Fin rs.length => ((c.gainRanges rs).getD k default).rate) = rate :=
    funext fun k => by rw [gainRanges_getD]
  set S₀ := c.valueSystem rs c.size
  set D := SparseDecouplingCert.toDecoupling (S := S₀) (N := c.size) rfl rfl hd
  have hQ : D.Q₁' = realOfSparse cert.dec.k c.size cert.dec.Uᵢ :=
    SparseDecouplingCert.Q₁'_toDecoupling (S := S₀) rfl rfl hd
  set H := realOfSparse rs.length c.size (c.valueOutputs rs)
  have hloop : loop D H rate = { (cert.system c rs).toSystem with rate } := by
    rw [loop, SparseRealizationCert.realization_toDecoupling (S := S₀) rfl rfl rfl hd he
      rs.length (c.valueOutputs rs)]
    simp only [RatLTI.toSystem, system, ofLists_denseRows]
  have hD' : ∀ k, rate k = true → (loop D H rate).D k = 0 := fun k hk => by
    have := hD k (List.mem_finRange k)
    rw [gainRanges_getD] at this
    rw [hloop]
    ext j
    simp only [show (c.branch (rs.getD k default).branch).elem.isReactive = true from hk,
      Bool.not_true, Bool.false_or, List.all_eq_true, beq_iff_eq] at this
    have hj := this j (List.mem_finRange j)
    simpa [RatLTI.toSystem, ofLists_apply, ofList_apply, RatLTI.entry] using hj
  -- one pair of constants for the box
  obtain ⟨M, α, hα, hstab⟩ := exists_uniform
    (Q := fun M α x => ∀ T : DescriptorSystem (Fin c.size) (Fin c.inputs),
      IsPerturbation S₀ H rate (fun k => x k) T → ∃ z₀, T.IsEquilibrium z₀ ∧
        (∀ x₀ : Fin cert.dec.k → ℝ, ∃ z, T.IsSolutionOn 0 z (Ici 0) ∧
          D.Q₁' *ᵥ (z 0 - z₀) = x₀) ∧
        ∀ z, T.IsSolutionOn 0 z (Ici 0) → ∀ t ≥ 0, ‖WithLp.toLp 2 (z t - z₀)‖ ≤
          M * Real.exp (-(α * t)) * ‖WithLp.toLp 2 (z 0 - z₀)‖)
    (fun {M M' β β' x} hM' hM hβ hQ T hT => by
      obtain ⟨z₀, h₁, h₂, h₃⟩ := hQ T hT
      refine ⟨z₀, h₁, h₂, fun z hz t ht => (h₃ z hz t ht).trans ?_⟩
      gcongr)
    (fun d a b hd' => by
      have hly := d.isLyapunov_of_check hd'
      rw [RatLTI.parametricLoop_boxRanges, hrate, ← hloop] at hly
      simp only [BoxLyapunovCert.boxRanges_getD] at hly
      obtain ⟨M, α, hα, hstab⟩ := Cslib.ForMathlib.DescriptorSystem.exists_stable_of_isLyapunov
        (q := Fin c.inputs) hly hD'
      exact ⟨M, α, hα, fun x hx T hT => hstab _ ⟨fun k => (hx k).1, fun k => (hx k).2⟩ T hT⟩)
    cert.lyap hl
  refine ⟨M, α, hα, fun v hv T hT => ?_⟩
  have := hstab (fun i => if hi : i < rs.length then
    (c.value (rs.getD i default).branch : ℝ) - v ⟨i, hi⟩ else 0) (fun i => by
      by_cases hi : i < rs.length
      · have h₁ := hv ⟨i, hi⟩
        simp only [hi, ↓reduceDIte, gainRanges_getD ⟨i, hi⟩]
        push_cast
        exact ⟨by linarith [h₁.2], by linarith [h₁.1]⟩
      · have : (c.gainRanges rs).getD i default = default := by
          simp [Netlist.gainRanges, List.getD_eq_getElem?_getD, not_lt.1 hi]
        simp only [hi, ↓reduceDIte, this]
        simp [default]) T (by simpa only [Fin.is_lt, ↓reduceDIte] using hT)
  rwa [hQ] at this

/-- **Stability for all values in the ranges.** If the check accepts, there are `M` and `α > 0` such
that every netlist `c'` that varies from `c` with values in the ranges has a vector `z₀` of node
potentials and branch currents with

1. `z₀` is a constant trajectory with zero input (the operating point of `c'`);
2. every differential state `x₀`, relative to `z₀` and read by the first `cert.dec.k` rows of
   `cert.dec.Uᵢ`, starts a trajectory of `c'` on `[0, ∞)` with zero input;
3. every trajectory of `c'` on `[0, ∞)` with zero input satisfies
   `‖(φ t, i t) - z₀‖ ≤ M exp (-α t) ‖(φ 0, i 0) - z₀‖` in the Euclidean norm. -/
theorem exists_stable_of_check (h : cert.check c rs = true) :
    ∃ M α : ℝ, 0 < α ∧ ∀ v c', c.VariesTo rs v c' →
      (∀ r ∈ rs, r.lo ≤ v r.branch ∧ v r.branch ≤ r.hi) → ∃ z₀ : Fin c'.size → ℝ,
        c'.IsTrajectoryOn 0 (fun _ j => z₀ (Fin.castAdd _ j)) (fun _ b => z₀ (Fin.natAdd _ b))
          (Ici 0) ∧
        (∀ x₀ : Fin cert.dec.k → ℝ, ∃ φ i, c'.IsTrajectoryOn 0 φ i (Ici 0) ∧
          realOfSparse cert.dec.k c'.size cert.dec.Uᵢ *ᵥ (Fin.append (φ 0) (i 0) - z₀) = x₀) ∧
        ∀ φ i, c'.IsTrajectoryOn 0 φ i (Ici 0) → ∀ t ≥ 0,
          ‖WithLp.toLp 2 (Fin.append (φ t) (i t) - z₀)‖ ≤
            M * Real.exp (-(α * t)) * ‖WithLp.toLp 2 (Fin.append (φ 0) (i 0) - z₀)‖ := by
  obtain ⟨M, α, hα, hstab⟩ := exists_stable_of_check_real h
  rw [check, checkReduction] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hc, hn⟩, hrs⟩, -⟩, -⟩, -⟩, -⟩ := h
  refine ⟨M, α, hα, fun v c' hv hmem => ?_⟩
  have hmem' : ∀ k : Fin rs.length, rs.getD k default ∈ rs := fun k => by
    simp [List.getD_eq_getElem?_getD]
  have hrs' : ∀ b ∈ rs.map (·.branch), b < c.branches.length ∧
      (c.branch b).elem.value?.isSome ∧ 0 < v b := fun b hb => by
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hb
    obtain ⟨⟨h₁, h₂⟩, h₃⟩ := hrs r hr
    exact ⟨h₁, h₂, h₃.trans_le (hmem r hr).1⟩
  have hc' := hv.check hc fun b hb => (hrs' b hb).2.2
  have hpert := hv.isPerturbation hn fun b hb =>
    ⟨(hrs' b hb).1, (hrs' b hb).2.1, (hrs' b hb).2.2.ne'⟩
  -- the instance has the size of the centre
  have key : ∀ (N q : ℕ) (hN : N = c.size) (hq : q = c.inputs)
      (T : DescriptorSystem (Fin N) (Fin q)),
      IsPerturbation (c.valueSystem rs N) (realOfSparse rs.length N (c.valueOutputs rs))
        (fun k => (c.branch (rs.getD k default).branch).elem.isReactive)
        (fun k => ((c.value (rs.getD k default).branch - v (rs.getD k default).branch : ℚ) : ℝ))
        T →
      ∃ z₀, T.IsEquilibrium z₀ ∧
        (∀ x₀ : Fin cert.dec.k → ℝ, ∃ z, T.IsSolutionOn 0 z (Ici 0) ∧
          realOfSparse cert.dec.k N cert.dec.Uᵢ *ᵥ (z 0 - z₀) = x₀) ∧
        ∀ z, T.IsSolutionOn 0 z (Ici 0) → ∀ t ≥ 0,
          ‖WithLp.toLp 2 (z t - z₀)‖ ≤ M * Real.exp (-(α * t)) * ‖WithLp.toLp 2 (z 0 - z₀)‖ := by
    rintro _ _ rfl rfl T hT
    exact hstab (fun k => (v (rs.getD k default).branch : ℝ))
      (fun k => by exact_mod_cast hmem _ (hmem' k)) T (by simpa only [Rat.cast_sub] using hT)
  obtain ⟨z₀, hz₀, hex, hdec⟩ := key c'.size c'.inputs
    (by simp only [Netlist.size, hv.nodes, hv.length]) hv.inputs c'.mna hpert
  have hs := uniqueDiffOn_Ici (0 : ℝ)
  refine ⟨z₀, (Netlist.isTrajectoryOn_iff hc' hs).2
    (by simpa only [Fin.append_castAdd_natAdd] using hz₀.isSolutionOn (Ici 0)), fun x₀ => ?_,
    fun φ i h t ht => hdec _ ((Netlist.isTrajectoryOn_iff hc' hs).1 h) t ht⟩
  obtain ⟨z, hz, h0⟩ := hex x₀
  exact ⟨fun t j => z t (Fin.castAdd _ j), fun t b => z t (Fin.natAdd _ b),
    (Netlist.isTrajectoryOn_iff hc' hs).2 (by simpa only [Fin.append_castAdd_natAdd] using hz),
    by simpa only [Fin.append_castAdd_natAdd] using h0⟩

end ValueRangeCert

namespace Text

namespace ToleranceDecl

variable (D : ToleranceDecl) (P : ParsedNetlist)

/-- The ranges of the branches of `P` that `D` sets: for coefficient `k` and range `[lo, hi]`, the
values between `k lo` and `k hi`. -/
@[expose] def valueRanges : List ValueRange :=
  (List.range P.netlist.branches.length).filterMap fun b =>
    match P.branchNames[b]?.bind (D.valueOf (D.map (·.lo))),
        P.branchNames[b]?.bind (D.valueOf (D.map (·.hi))) with
    | some x, some y => some ⟨b, min x y, max x y⟩
    | _, _ => none

variable {D P}

/-- A name that the declaration gives no value at the lower ends has no value anywhere. -/
private theorem valueOf_eq_none_of_lo {n : List Char} (h : D.valueOf (D.map (·.lo)) n = none)
    (θ : List ℚ) : D.valueOf θ n = none := by
  induction D generalizing θ with
  | nil => cases θ <;> rfl
  | cons t D ih =>
    simp only [List.map_cons, valueOf] at h
    cases θ with
    | nil => rfl
    | cons x θ =>
      cases hl : t.elems.lookup n with
      | some k => simp [hl] at h
      | none =>
        simp only [hl] at h
        simpa only [valueOf, hl] using ih h θ

/-- The value of a declared name lies between its values at the ends of the ranges. -/
private theorem valueOf_mem {θ : List ℚ} (hθ : D.Admits θ) {n : List Char} {x : ℚ}
    (h : D.valueOf (D.map (·.lo)) n = some x) :
    ∃ v y, D.valueOf θ n = some v ∧ D.valueOf (D.map (·.hi)) n = some y ∧
      min x y ≤ v ∧ v ≤ max x y := by
  induction hθ with
  | nil => simp [valueOf] at h
  | @cons t z D θ htz _ ih =>
    simp only [List.map_cons, valueOf] at h ⊢
    cases hl : t.elems.lookup n with
    | none =>
      simp only [hl] at h ⊢
      exact ih h
    | some k =>
      simp only [hl, Option.some.injEq] at h
      subst h
      refine ⟨_, _, rfl, rfl, ?_⟩
      rcases le_total 0 k with hk | hk
      · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_left htz.1 hk),
          (mul_le_mul_of_nonneg_left htz.2 hk).trans (le_max_right _ _)⟩
      · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_left htz.2 hk),
          (mul_le_mul_of_nonpos_left htz.1 hk).trans (le_max_left _ _)⟩

private theorem branch_substitute (θ : List ℚ) {b : ℕ} (hb : b < P.netlist.branches.length) :
    (D.substitute θ P).netlist.branch b = (P.branchNames[b]?.bind (D.valueOf θ)).elim
      (P.netlist.branch b) fun v =>
        { P.netlist.branch b with elem := (P.netlist.branch b).elem.withValue v } := by
  simp [Netlist.branch, substitute, List.getD_eq_getElem?_getD, hb]

private theorem mem_valueRanges {r : ValueRange} : r ∈ D.valueRanges P ↔
    r.branch < P.netlist.branches.length ∧
      ∃ x y, P.branchNames[r.branch]?.bind (D.valueOf (D.map (·.lo))) = some x ∧
        P.branchNames[r.branch]?.bind (D.valueOf (D.map (·.hi))) = some y ∧
        r.lo = min x y ∧ r.hi = max x y := by
  simp only [valueRanges, List.mem_filterMap, List.mem_range]
  constructor
  · rintro ⟨b, hb, h⟩
    split at h
    · rename_i x y hx hy
      cases h
      exact ⟨hb, x, y, hx, hy, rfl, rfl⟩
    · cases h
  · rintro ⟨hb, x, y, hx, hy, h₁, h₂⟩
    refine ⟨r.branch, hb, ?_⟩
    simp only [hx, hy, ← h₁, ← h₂]

/-- Two instances of a declaration vary from each other in the declared branches, with values in the
ranges if the second one is admitted. -/
private theorem variesTo_substitute (θ₀ : List ℚ) {θ : List ℚ} (hθ : D.Admits θ) :
    (D.substitute θ₀ P).netlist.VariesTo (D.valueRanges P)
        (fun b => (P.branchNames[b]?.bind (D.valueOf θ)).getD 0) (D.substitute θ P).netlist ∧
      ∀ r ∈ D.valueRanges P, r.lo ≤ (P.branchNames[r.branch]?.bind (D.valueOf θ)).getD 0 ∧
        (P.branchNames[r.branch]?.bind (D.valueOf θ)).getD 0 ≤ r.hi := by
  have hlen : ∀ θ, (D.substitute θ P).netlist.branches.length = P.netlist.branches.length :=
    fun θ => (substitute_probes D θ P).2.2.2.2.2
  refine ⟨⟨rfl, rfl, by rw [hlen, hlen], fun b hb => ?_⟩, fun r hr => ?_⟩
  · rw [hlen] at hb
    rw [branch_substitute θ hb, branch_substitute θ₀ hb]
    by_cases hm : b ∈ (D.valueRanges P).map (·.branch)
    · rw [ite_eq_left hm]
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hm
      obtain ⟨-, x, y, hx, -⟩ := mem_valueRanges.1 hr
      obtain ⟨n, hn, hx⟩ := Option.bind_eq_some_iff.1 hx
      obtain ⟨v, -, hv, -⟩ := valueOf_mem hθ hx
      simp only [hn, Option.bind_some, hv, Option.elim, Option.getD_some]
      cases D.valueOf θ₀ n with
      | none => rfl
      | some v₀ => cases (P.netlist.branch r.branch).elem <;> rfl
    · rw [ite_eq_right hm]
      have hnone : ∀ θ, P.branchNames[b]?.bind (D.valueOf θ) = none := by
        cases hn : P.branchNames[b]? with
        | none => exact fun _ => rfl
        | some n =>
          refine fun θ => valueOf_eq_none_of_lo ?_ θ
          by_contra h
          obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 h
          obtain ⟨-, y, -, hy, -⟩ := valueOf_mem hθ hx
          exact hm (List.mem_map.2 ⟨⟨b, min x y, max x y⟩,
            mem_valueRanges.2 ⟨hb, x, y, by simp [hn, hx], by simp [hn, hy], rfl, rfl⟩, rfl⟩)
      rw [hnone, hnone]
  · obtain ⟨-, x, y, hx, hy, h₁, h₂⟩ := mem_valueRanges.1 hr
    obtain ⟨n, hn, hx⟩ := Option.bind_eq_some_iff.1 hx
    obtain ⟨v, y', hv, hy', hle⟩ := valueOf_mem hθ hx
    simp only [hn, Option.bind_some] at hy ⊢
    obtain rfl : y' = y := Option.some.inj (hy'.symm.trans hy)
    rw [hv, h₁, h₂]
    exact hle

end ToleranceDecl

/-- **A certificate of stability for a parsed netlist with a tolerance declaration**, untrusted: the
parameter values of the centre, and a certificate for the ranges around it. -/
structure NetlistBoxCert extends ValueRangeCert where
  /-- The parameter values of the instance that is reduced. They need not be admitted, but a
  certificate exists only if that instance has a decoupling. -/
  centre : List ℚ

/-- The checker: `ValueRangeCert.check` for the centre and the ranges of the declared branches. -/
@[expose] def NetlistBoxCert.check (cert : NetlistBoxCert) (D : ToleranceDecl)
    (P : ParsedNetlist) : Bool :=
  cert.toValueRangeCert.check (D.substitute cert.centre P).netlist (D.valueRanges P)

/-- **Stability of every instance.** If `cert` is accepted for the netlist `P` and the declaration
`D`, there are `M` and `α > 0` such that for **every** admitted `θ` the circuit of
`D.substitute θ P` has a vector `z₀` of node potentials and branch currents with

1. `z₀` is a constant trajectory with zero input (the operating point of the instance);
2. every differential state, relative to `z₀`, starts a trajectory on `[0, ∞)` with zero input: the
   equations are solvable at every `θ`, and the next statement is not vacuous;
3. every trajectory on `[0, ∞)` with zero input converges to `z₀` exponentially,
   `‖(φ t, i t) - z₀‖ ≤ M exp (-α t) ‖(φ 0, i 0) - z₀‖` in the Euclidean norm of all node potentials
   and branch currents. -/
theorem NetlistBoxCert.exists_stable_of_check {cert : NetlistBoxCert} {D : ToleranceDecl}
    {P : ParsedNetlist} (h : cert.check D P = true) :
    ∃ M α : ℝ, 0 < α ∧ ∀ θ, D.Admits θ → ∃ z₀ : Fin (D.substitute θ P).netlist.size → ℝ,
      (D.substitute θ P).netlist.IsTrajectoryOn 0 (fun _ j => z₀ (Fin.castAdd _ j))
        (fun _ b => z₀ (Fin.natAdd _ b)) (Ici 0) ∧
      (∀ x₀ : Fin cert.dec.k → ℝ, ∃ φ i,
        (D.substitute θ P).netlist.IsTrajectoryOn 0 φ i (Ici 0) ∧
          realOfSparse cert.dec.k (D.substitute θ P).netlist.size cert.dec.Uᵢ *ᵥ
            (Fin.append (φ 0) (i 0) - z₀) = x₀) ∧
      ∀ φ i, (D.substitute θ P).netlist.IsTrajectoryOn 0 φ i (Ici 0) → ∀ t ≥ 0,
        ‖WithLp.toLp 2 (Fin.append (φ t) (i t) - z₀)‖ ≤
          M * Real.exp (-(α * t)) * ‖WithLp.toLp 2 (Fin.append (φ 0) (i 0) - z₀)‖ := by
  obtain ⟨M, α, hα, H⟩ := ValueRangeCert.exists_stable_of_check h
  refine ⟨M, α, hα, fun θ hθ => ?_⟩
  obtain ⟨hv, hmem⟩ := ToleranceDecl.variesTo_substitute (P := P) cert.centre hθ
  exact H _ _ hv hmem

/-- **An unstable instance rules out every certificate.** If an admitted instance has an accepted
instability certificate with a nonnegative rate, no certificate is accepted for the declaration,
subdivided or not. -/
theorem NetlistBoxCert.check_eq_false_of_instability {D : ToleranceDecl} {P : ParsedNetlist}
    {θ : List ℚ} (hθ : D.Admits θ) {unst : NetlistInstabilityCert}
    (h : unst.check (D.substitute θ P).netlist = true) (hr : 0 ≤ unst.inst.rate)
    (cert : NetlistBoxCert) : cert.check D P = false := by
  by_contra hc
  rw [Bool.not_eq_false] at hc
  obtain ⟨M, α, hα, hs⟩ := cert.exists_stable_of_check hc
  obtain ⟨z₀, -, -, hdec⟩ := hs θ hθ
  have hg := NetlistInstabilityCert.guarantee_of_check h
  have hlim : ∀ φ i, (D.substitute θ P).netlist.IsTrajectoryOn 0 φ i (Ici 0) →
      Filter.Tendsto (fun t => Fin.append (φ t) (i t)) Filter.atTop (nhds z₀) := fun φ i hφ => by
    have hb : Filter.Tendsto (fun t : ℝ => M * Real.exp (-(α * t)) *
        ‖WithLp.toLp 2 (Fin.append (φ 0) (i 0) - z₀)‖) Filter.atTop (nhds 0) := by
      simpa using ((Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (Filter.tendsto_id.const_mul_atTop hα)).const_mul M).mul_const
          ‖WithLp.toLp 2 (Fin.append (φ 0) (i 0) - z₀)‖
    have hn := squeeze_zero' (.of_forall fun _ => norm_nonneg _)
      ((Filter.eventually_ge_atTop 0).mono fun t ht => hdec φ i hφ t ht) hb
    simp only [WithLp.toLp_sub] at hn
    simpa [Function.comp_def] using ((PiLp.continuous_ofLp 2 _).tendsto _).comp
      (tendsto_iff_norm_sub_tendsto_zero.2 hn)
  obtain ⟨φ, i, hφ, hnot⟩ := hg.exists_not_tendsto hr
  have hz := hlim _ _ hg.1
  simp only [Fin.append_castAdd_natAdd] at hz
  rw [tendsto_nhds_unique tendsto_const_nhds hz] at hnot
  exact hnot (hlim φ i hφ)

end Text

end Cslib.Electrical
