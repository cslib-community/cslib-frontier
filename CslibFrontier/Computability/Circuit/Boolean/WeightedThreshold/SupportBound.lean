/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.Cut
public import Mathlib.Analysis.Real.Sqrt
import CslibFrontier.Computability.Circuit.Frontier.IncidenceComponents
import CslibFrontier.Foundations.Combinatorics.HypergraphCut
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-!
# Threshold lower bounds from bounded direct input support

The bounds in this module restrict the number of original input coordinates read by each
gate. Internal predecessor fan-in, circuit depth, and real coefficient magnitudes remain
unrestricted. High-incidence input coordinates can be fixed before applying a random cut.

If both Boolean fibers are `K`-rectangle-free with `K ≤ 2 ^ k`, a program with `q`
input-reading gates and at most `d` original inputs per gate satisfies, for every natural `T`,
`n ≤ (2 * (1 - 2⁻ᵈ) + d / (T + 1)) * q + 2 * k + (T + 1) * √(2 * n)`.
For support at most three, an incidence-graph layout sharpens this to
`2 * n < (3 + 6 / (T + 1)) * q + max 3 T * Nat.log 2 (n + q) + 6 * k + 1`.
The support restriction concerns aggregated coefficients, so repeated wires and cancellation
are handled by the existing native circuit semantics.

## Main definitions

* `Cslib.Circuits.Boolean.WeightedThreshold.inputDegree`: the number of input-reading gates
  that have a nonzero effective coefficient on a given original input.

## Main results

* `Cslib.Circuits.Boolean.WeightedThreshold.sum_inputDegree`: incidence double counting.
* `Cslib.Circuits.Boolean.WeightedThreshold.exists_fixed_inputs_of_inputSupport_card_le`:
  fixing coordinates of degree above `T` costs at most `d * q / (T + 1)` coordinates.
* `Cslib.Circuits.Boolean.WeightedThreshold.le_inputGates_of_blocks`:
  the finite block-partition bound retaining collisions among each gate's residual inputs.
* `Cslib.Circuits.Boolean.WeightedThreshold.le_inputGates_of_bounded_incidence`:
  the finite lower bound after fixing an arbitrary set of high-incidence inputs.
* `Cslib.Circuits.Boolean.WeightedThreshold.le_inputGates_of_inputSupport_card_le`,
  `Cslib.Circuits.Boolean.WeightedThreshold.circuit_le_of_inputSupport_card_le`:
  the finite support bound for programs and circuits.
* `Cslib.Circuits.Boolean.WeightedThreshold.two_mul_lt_inputGates_of_inputSupport_card_le_three`,
  `Cslib.Circuits.Boolean.WeightedThreshold.circuit_two_mul_lt_of_inputSupport_card_le_three`:
  the stronger finite incidence bound when each gate reads at most three original inputs.

## References

The lower-bound refinement combines the existing fixed-coordinate rectangle
lemma from [S. Schlesinger, *Algebraic circuit formalizations in Complexitylib*]
[Schlesinger2026Algebraic] with a random partition of the direct input supports.
The support-three refinement uses the existing cycle-rank layout bound on the incidence graph
and the hereditary obstruction to two disjoint coordinate sets with large deficits.
-/

@[expose] public section

namespace Cslib.Circuits.Boolean.WeightedThreshold

open Finset

variable {n g : ℕ}

/-- The number of gates reading an original input with nonzero effective coefficient. -/
noncomputable def inputDegree (p : Program signature n g) (i : Fin n) : ℕ :=
  open scoped Classical in
  (univ.filter fun gate : inputGates p => i ∈ inputSupport p gate.val).card

/-- Counting direct input incidences either by input or by gate gives the same total. -/
theorem sum_inputDegree (p : Program signature n g) :
    ∑ i, inputDegree p i = ∑ gate : inputGates p, (inputSupport p gate.val).card := by
  classical
  simpa only [inputDegree, bipartiteAbove, bipartiteBelow, filter_mem_eq_inter, univ_inter] using
    sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (s := univ) (t := univ) (fun i (gate : inputGates p) => i ∈ inputSupport p gate.val)

/-- Fixing high-incidence coordinates leaves degree at most `T`; their number times `T + 1`
is at most the total direct input incidence bound. -/
theorem exists_fixed_inputs_of_inputSupport_card_le (p : Program signature n g)
    {d : ℕ} (hd : ∀ gate, (inputSupport p gate).card ≤ d) (T : ℕ) :
    ∃ F : Finset (Fin n), (∀ i, i ∉ F → inputDegree p i ≤ T) ∧
      (T + 1) * F.card ≤ d * (inputGates p).card := by
  classical
  let F := univ.filter fun i => T < inputDegree p i
  refine ⟨F, fun i hi => by simpa [F] using hi, ?_⟩
  simpa only [card_univ, Fintype.card_coe, Nat.mul_comm] using
    (card_mul_le_card_mul (s := F) (t := univ) (m := T + 1) (n := d)
      (fun i (gate : inputGates p) => i ∈ inputSupport p gate.val)
      (fun i hi => (mem_filter.mp hi).2)
      (fun gate _ => (card_le_card fun _ hi => (mem_filter.mp hi).2).trans (hd gate.val)))

private noncomputable def residualSupport (p : Program signature n g)
    (F : Finset (Fin n)) (gate : Fin g) : Finset ↥Fᶜ :=
  open scoped Classical in
  (inputSupport p gate).subtype (fun i => i ∈ Fᶜ)

private theorem mem_residualSupport (p : Program signature n g) (F : Finset (Fin n))
    (gate : Fin g) (i : ↥Fᶜ) :
    i ∈ residualSupport p F gate ↔ i.val ∈ inputSupport p gate := by
  classical
  simp [residualSupport]

private theorem card_residualSupport_le (p : Program signature n g) (F : Finset (Fin n))
    (gate : Fin g) :
    (residualSupport p F gate).card ≤ (inputSupport p gate).card :=
  open scoped Classical in (card_subtype _ _).trans_le (card_filter_le _ _)

private theorem card_filter_inputGates (p : Program signature n g) (P : Fin g → Prop)
    [DecidablePred P] (hP : ∀ gate, P gate → gate ∈ inputGates p) :
    (univ.filter fun gate : inputGates p => P gate.val).card = (univ.filter P).card := by
  classical
  rw [← card_image_of_injective _ Subtype.val_injective]
  refine congrArg card (ext fun gate => ?_)
  simp only [mem_image, mem_filter, mem_univ, true_and]
  exact ⟨fun ⟨_, hj, h⟩ => h ▸ hj, fun hg => ⟨⟨gate, hP gate hg⟩, hg, rfl⟩⟩

private theorem cut_deficit_lt_of_rectangleFree (p : Program signature n g)
    (readout : (Fin g → Bool) → Bool) {f : Cslib.BooleanFunction n} {K k : ℕ}
    (hreadout : ∀ x, readout (p.eval interpretation x) = f x)
    (hf : ∀ b : Bool, Frontier.RectangleFree {x | f x = b} K) (hK : K ≤ 2 ^ k)
    (U A B : Finset (Fin n)) :
    U.card - A.card < (univ.filter fun j => ¬ inputSupport p j ∩ U ⊆ A).card + k ∨
      Uᶜ.card - B.card < (univ.filter fun j => ¬ inputSupport p j ∩ Uᶜ ⊆ B).card + k := by
  classical
  by_contra h
  push Not at h
  obtain ⟨P, Q, v, hv, hP, hQ⟩ := exists_rectangle_of_cut_with_fixed p U A B
  have hPK := le_card_of_pow_le hP h.1 hK
  have hQK := le_card_of_pow_le hQ h.2 hK
  have hmono : ∀ x ∈ P, ∀ y ∈ Q, f (glue U x y) = readout v := fun x hx y hy => by
    rw [← hreadout, hv x hx y hy]
  rcases card_lt_or_card_lt_of_rectangleFree hf U P Q (readout v) hmono with h | h <;> omega

private theorem disjoint_deficit_lt (p : Program signature n g)
    (readout : (Fin g → Bool) → Bool) {f : Cslib.BooleanFunction n} {K k : ℕ}
    (hreadout : ∀ x, readout (p.eval interpretation x) = f x)
    (hf : ∀ b : Bool, Frontier.RectangleFree {x | f x = b} K) (hK : K ≤ 2 ^ k)
    (U V : Finset (Fin n)) (hUV : Disjoint U V) :
    U.card < (univ.filter fun j => ¬ Disjoint (inputSupport p j) U).card + k ∨
      V.card < (univ.filter fun j => ¬ Disjoint (inputSupport p j) V).card + k := by
  classical
  have hV : V ⊆ Uᶜ := subset_compl_iff_disjoint_right.mpr hUV.symm
  have hcard : Uᶜ.card - (Uᶜ \ V).card = V.card :=
    card_sdiff_of_subset hV ▸ Nat.sub_sub_self (card_le_card hV)
  have hleft (j : Fin g) :
      inputSupport p j ∩ U ⊆ ∅ ↔ Disjoint (inputSupport p j) U :=
    subset_empty.trans disjoint_iff_inter_eq_empty.symm
  have hright (j : Fin g) :
      inputSupport p j ∩ Uᶜ ⊆ Uᶜ \ V ↔ Disjoint (inputSupport p j) V :=
    ⟨fun h => disjoint_left.mpr fun _ hi hiV =>
        (mem_sdiff.mp (h (mem_inter.mpr ⟨hi, hV hiV⟩))).2 hiV,
      fun h _ hi => mem_sdiff.mpr ⟨(mem_inter.mp hi).2, disjoint_left.mp h (mem_inter.mp hi).1⟩⟩
  have h := cut_deficit_lt_of_rectangleFree p readout hreadout hf hK U ∅ (Uᶜ \ V)
  simpa only [card_empty, Nat.sub_zero, hcard, hleft, hright] using h

private theorem residual_disjoint_deficit_lt (p : Program signature n g)
    (readout : (Fin g → Bool) → Bool) {f : Cslib.BooleanFunction n} {K k : ℕ}
    (hreadout : ∀ x, readout (p.eval interpretation x) = f x)
    (hf : ∀ b : Bool, Frontier.RectangleFree {x | f x = b} K) (hK : K ≤ 2 ^ k)
    (F : Finset (Fin n)) (U V : Finset ↥Fᶜ) (hUV : Disjoint U V) :
    U.card < (univ.filter fun gate : inputGates p =>
      ¬ Disjoint (residualSupport p F gate.val) U).card + k ∨
      V.card < (univ.filter fun gate : inputGates p =>
        ¬ Disjoint (residualSupport p F gate.val) V).card + k := by
  classical
  have himage : Disjoint (U.image Subtype.val) (V.image Subtype.val) :=
    (disjoint_image Subtype.val_injective).mpr hUV
  have htouch (W : Finset ↥Fᶜ) :
      (univ.filter fun j => ¬ Disjoint (inputSupport p j) (W.image Subtype.val)).card =
        (univ.filter fun gate : inputGates p =>
          ¬ Disjoint (residualSupport p F gate.val) W).card := by
    have heq (j : Fin g) :
        ¬ Disjoint (inputSupport p j) (W.image Subtype.val) ↔
          ¬ Disjoint (residualSupport p F j) W := by
      simp only [not_disjoint_iff, mem_image, mem_residualSupport]
      exact ⟨fun ⟨_, hi, w, hw, h⟩ => ⟨w, by rwa [h], hw⟩,
        fun ⟨w, hw, hwW⟩ => ⟨w, hw, w, hwW, rfl⟩⟩
    simp_rw [heq]
    apply (card_filter_inputGates p _ ?_).symm
    intro j hj
    obtain ⟨i, hi, _⟩ := not_disjoint_iff.mp hj
    exact (mem_inputGates_iff_inputSupport_nonempty p j).mpr
      ⟨i.val, (mem_residualSupport p F j i).mp hi⟩
  have h := disjoint_deficit_lt p readout hreadout hf hK
    (U.image Subtype.val) (V.image Subtype.val) himage
  simpa only [card_image_of_injective _ Subtype.val_injective, htouch] using h

private theorem card_compl_coe_add_card (F : Finset (Fin n)) :
    Fintype.card ↥Fᶜ + F.card = n := by
  simpa only [Fintype.card_coe, Fintype.card_fin] using card_compl_add_card F

/-- Original block-partition cut bound. Partition the inputs outside `F` into blocks via `label`;
each input-reading gate pays `1 - 2 ^ (-s)` for the `s` distinct blocks its residual support meets,
so coordinates from the same gate that collide in a block reduce the per-gate cost. A four-element
support meeting only three blocks costs `7 / 8` in the sum instead of `15 / 16`. -/
theorem le_inputGates_of_blocks {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : Program signature n g) (readout : (Fin g → Bool) → Bool)
    {f : Cslib.BooleanFunction n} {K k : ℕ}
    (hreadout : ∀ x, readout (p.eval interpretation x) = f x)
    (hf : ∀ b : Bool, Frontier.RectangleFree {x | f x = b} K) (hK : K ≤ 2 ^ k)
    (F : Finset (Fin n)) (label : Fin n → ι) :
    (n : ℝ) ≤ F.card + 2 * ((∑ j ∈ inputGates p,
        (1 - (1 / 2 : ℝ) ^ ((inputSupport p j \ F).image label).card)) + k +
      Real.sqrt ((∑ i : ι,
        (max ((Fᶜ.filter fun x => label x = i).card : ℝ)
          (((univ.filter fun j : Fin g =>
                i ∈ (inputSupport p j \ F).image label).card : ℝ) -
            (Fᶜ.filter fun x => label x = i).card)) ^ 2) / 2)) := by
  classical
  let B (i : ι) := Fᶜ.filter fun x => label x = i
  let lift (U : Finset ι) := Fᶜ.filter fun x => label x ∈ U
  have hsize (U : Finset ι) : (lift U).card = ∑ i ∈ U, (B i).card := by
    rw [card_eq_sum_card_fiberwise (s := lift U) (f := label) (t := U)
      (fun x hx => (mem_filter.mp hx).2)]
    refine sum_congr rfl fun i hi => congrArg Finset.card (ext fun x => ?_)
    simp only [lift, B, mem_filter]
    exact ⟨fun ⟨⟨hx, _⟩, he⟩ => ⟨hx, he⟩, fun ⟨hx, he⟩ => ⟨⟨hx, he.symm ▸ hi⟩, he⟩⟩
  let S (j : inputGates p) : Finset ι := (inputSupport p j.val \ F).image label
  have htouch (U : Finset ι) :
      (univ.filter fun j => ¬ Disjoint (inputSupport p j) (lift U)).card =
        (univ.filter fun j : inputGates p => ¬ Disjoint (S j) U).card := by
    rw [← card_filter_inputGates p (fun j => ¬ Disjoint (inputSupport p j) (lift U)) (by
      intro j hj
      obtain ⟨x, hx, _⟩ := not_disjoint_iff.mp hj
      exact (mem_inputGates_iff_inputSupport_nonempty p j).mpr ⟨x, hx⟩)]
    refine congrArg card (ext fun j => ?_)
    simp only [mem_filter, mem_univ, true_and, not_disjoint_iff, lift, S, mem_image, mem_sdiff,
      mem_compl]
    exact ⟨fun ⟨x, hx, hF, hU⟩ => ⟨label x, ⟨x, ⟨hx, hF⟩, rfl⟩, hU⟩,
      fun ⟨_, ⟨x, ⟨hx, hF⟩, rfl⟩, hU⟩ => ⟨x, hx, hF, hU⟩⟩
  have h := Cslib.HypergraphCut.sum_le_of_deficit (fun i => ((B i).card : ℝ)) S (k := k) (by
    intro U
    have hd : Disjoint (lift U) (lift Uᶜ) := disjoint_left.mpr fun _ hx hy =>
      mem_compl.mp (mem_filter.mp hy).2 (mem_filter.mp hx).2
    have hcut := disjoint_deficit_lt p readout hreadout hf hK _ _ hd
    rw [hsize, hsize, htouch, htouch] at hcut
    rcases hcut with h | h
    · left; cast_linarith
    · right; cast_linarith)
  have hdeg (i : ι) : (univ.filter fun j : inputGates p => i ∈ S j).card =
      (univ.filter fun j : Fin g => i ∈ (inputSupport p j \ F).image label).card :=
    card_filter_inputGates p (fun j => i ∈ (inputSupport p j \ F).image label) fun j hj => by
      obtain ⟨x, hx, _⟩ := mem_image.mp hj
      exact (mem_inputGates_iff_inputSupport_nonempty p j).mpr ⟨x, (mem_sdiff.mp hx).1⟩
  have hsum : (∑ j : inputGates p, (1 - (1 / 2 : ℝ) ^ (S j).card)) =
      ∑ j ∈ inputGates p, (1 - (1 / 2 : ℝ) ^ ((inputSupport p j \ F).image label).card) :=
    sum_coe_sort (inputGates p) fun j => 1 - (1 / 2 : ℝ) ^ ((inputSupport p j \ F).image label).card
  simp_rw [hdeg] at h
  rw [hsum] at h
  have ht := hsize univ
  simp only [lift, mem_univ, filter_true] at ht
  have hc := card_compl_add_card F
  rw [Fintype.card_fin] at hc
  cast_linarith

/-- After fixing `F`, bounded incidence gives a support-sensitive lower bound. Only effective
coefficients on original input coordinates are counted. -/
theorem le_inputGates_of_bounded_incidence (p : Program signature n g)
    (readout : (Fin g → Bool) → Bool) {f : Cslib.BooleanFunction n} {K k : ℕ}
    (hreadout : ∀ x, readout (p.eval interpretation x) = f x)
    (hf : ∀ b : Bool, Frontier.RectangleFree {x | f x = b} K)
    {d : ℕ} (hd : ∀ gate, (inputSupport p gate).card ≤ d)
    (F : Finset (Fin n)) (D : ℕ)
    (hD : ∀ i, i ∉ F → inputDegree p i ≤ D) (hK : K ≤ 2 ^ k) :
    (n : ℝ) ≤ 2 * (1 - (1 / 2 : ℝ) ^ d) * (inputGates p).card + F.card +
      2 * k + (D + 1 : ℝ) * Real.sqrt (2 * n) := by
  classical
  have h := le_inputGates_of_blocks p readout hreadout hf hK F id
  simp only [image_id, id_eq] at h
  have hsupp : (∑ j ∈ inputGates p, (1 - (1 / 2 : ℝ) ^ (inputSupport p j \ F).card)) ≤
      (1 - (1 / 2 : ℝ) ^ d) * (inputGates p).card := by
    calc
      _ ≤ ∑ _j ∈ inputGates p, (1 - (1 / 2 : ℝ) ^ d) :=
        sum_le_sum fun j _ => sub_le_sub_left
          (pow_le_pow_of_le_one (by norm_num) (by norm_num)
            ((card_le_card sdiff_subset).trans (hd j))) 1
      _ = _ := by simp only [sum_const, nsmul_eq_mul]; ring
  let V : ℝ := ∑ i : Fin n,
    (max ((Fᶜ.filter fun x => x = i).card : ℝ)
      (((univ.filter fun j : Fin g => i ∈ inputSupport p j \ F).card : ℝ) -
        (Fᶜ.filter fun x => x = i).card)) ^ 2
  have hsum : V ≤ (D + 1 : ℝ) ^ 2 * n := by
    calc
      V ≤ ∑ _i : Fin n, (D + 1 : ℝ) ^ 2 := sum_le_sum fun i _ => by
        let wi := (Fᶜ.filter fun x => x = i).card
        let di := (univ.filter fun j : Fin g => i ∈ inputSupport p j \ F).card
        have hw : wi ≤ 1 :=
          (card_le_card (t := {i}) fun x hx => mem_singleton.mpr (mem_filter.mp hx).2).trans
            (by simp)
        have hdi : di ≤ D := by
          by_cases hi : i ∈ F
          · simp [di, hi]
          · have heq : di = inputDegree p i := by
              rw [inputDegree, card_filter_inputGates p (fun j => i ∈ inputSupport p j)
                (fun j hj => (mem_inputGates_iff_inputSupport_nonempty p j).mpr ⟨i, hj⟩)]
              exact congrArg card (ext fun j => by simp [hi])
            exact heq ▸ hD i hi
        have hlo : 0 ≤ max (wi : ℝ) ((di : ℝ) - wi) :=
          le_trans (Nat.cast_nonneg _) (le_max_left _ _)
        have hhi : max (wi : ℝ) ((di : ℝ) - wi) ≤ D + 1 :=
          max_le (by cast_linarith) (by cast_linarith)
        change (max (wi : ℝ) ((di : ℝ) - wi)) ^ 2 ≤ _
        nlinarith
      _ = _ := by simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hV0 : 0 ≤ V := sum_nonneg fun _ _ => sq_nonneg _
  have hvar : 2 * Real.sqrt (V / 2) ≤ (D + 1 : ℝ) * Real.sqrt (2 * n) := by
    have h1 := Real.sq_sqrt (by linarith : 0 ≤ V / 2)
    have h2 := Real.sq_sqrt (by positivity : 0 ≤ 2 * (n : ℝ))
    have h3 : 0 ≤ (D + 1 : ℝ) * Real.sqrt (2 * n) := by positivity
    nlinarith [Real.sqrt_nonneg (V / 2)]
  change (n : ℝ) ≤ F.card + 2 * ((∑ j ∈ inputGates p,
    (1 - (1 / 2 : ℝ) ^ (inputSupport p j \ F).card)) + k + Real.sqrt (V / 2)) at h
  linarith

/-- A weighted threshold program whose gates each read at most `d` original inputs satisfies
`n ≤ (2 (1 - 2⁻ᵈ) + d / (T + 1)) q + 2 k + (T + 1) √(2 n)` for every `T`, where `q` is
the number of input-reading gates and both output fibers are `K`-rectangle-free with `K ≤ 2^k`.
There is no restriction on internal predecessor fan-in or real coefficient magnitudes. -/
theorem le_inputGates_of_inputSupport_card_le (p : Program signature n g)
    (readout : (Fin g → Bool) → Bool) {f : Cslib.BooleanFunction n} {K k : ℕ}
    (hreadout : ∀ x, readout (p.eval interpretation x) = f x)
    (hf : ∀ b : Bool, Frontier.RectangleFree {x | f x = b} K)
    {d : ℕ} (hd : ∀ gate, (inputSupport p gate).card ≤ d)
    (T : ℕ) (hK : K ≤ 2 ^ k) :
    (n : ℝ) ≤ (2 * (1 - (1 / 2 : ℝ) ^ d) + (d : ℝ) / (T + 1)) *
      (inputGates p).card + 2 * k + (T + 1 : ℝ) * Real.sqrt (2 * n) := by
  classical
  obtain ⟨F, hdegree, hF⟩ := exists_fixed_inputs_of_inputSupport_card_le p hd T
  have h := le_inputGates_of_bounded_incidence p readout hreadout hf hd F T hdegree hK
  have hFR : (F.card : ℝ) ≤ (d : ℝ) / (T + 1) * (inputGates p).card := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : (0 : ℝ) < T + 1)]
    cast_nlinarith
  nlinarith

/-- The support-sensitive bound for a native single-output threshold circuit whose output
selects a gate. -/
theorem circuit_le_of_inputSupport_card_le (c : Circuit signature n 1)
    (houtput : ∃ gate, c.outputs 0 = .gate gate) {f : Cslib.BooleanFunction n} {K k : ℕ}
    (hcomputes : ∀ x, c.eval interpretation x 0 = f x)
    (hf : ∀ b : Bool, Frontier.RectangleFree {x | f x = b} K)
    {d : ℕ} (hd : ∀ gate, (inputSupport c.program gate).card ≤ d)
    (T : ℕ) (hK : K ≤ 2 ^ k) :
    (n : ℝ) ≤ (2 * (1 - (1 / 2 : ℝ) ^ d) + (d : ℝ) / (T + 1)) *
      (inputGates c.program).card + 2 * k + (T + 1 : ℝ) * Real.sqrt (2 * n) := by
  obtain ⟨gate, hgate⟩ := houtput
  apply le_inputGates_of_inputSupport_card_le c.program (fun z => z gate) ?_ hf hd T hK
  simpa only [Circuit.eval_of_output_eq_gate hgate] using hcomputes

/-- If every gate reads at most three original inputs, the incidence layout gives
`2 n < (3 + 6 / (T + 1)) q + max 3 T * log₂(n + q) + 6 k + 1` for every natural `T`.
Here `log₂` is `Nat.log 2`, `q` counts input-reading gates, and both fibers are
`K`-rectangle-free with `K ≤ 2 ^ k`. Internal predecessor fan-in and depth are unrestricted. -/
theorem two_mul_lt_inputGates_of_inputSupport_card_le_three (p : Program signature n g)
    (readout : (Fin g → Bool) → Bool) {f : Cslib.BooleanFunction n} {K k : ℕ}
    (hreadout : ∀ x, readout (p.eval interpretation x) = f x)
    (hf : ∀ b : Bool, Frontier.RectangleFree {x | f x = b} K)
    (hsupport : ∀ gate, (inputSupport p gate).card ≤ 3)
    (T : ℕ) (hK : K ≤ 2 ^ k) :
    (2 * n : ℝ) < (3 + 6 / (T + 1 : ℝ)) * (inputGates p).card +
      (max 3 T : ℕ) * (Nat.log 2 (n + (inputGates p).card) : ℝ) + 6 * k + 1 := by
  classical
  obtain ⟨F, hdegree, hF⟩ := exists_fixed_inputs_of_inputSupport_card_le p hsupport T
  have h := Frontier.Incidence.two_mul_card_lt_of_disjoint
    (fun gate : inputGates p => residualSupport p F gate.val)
    (fun gate => (card_residualSupport_le p F gate.val).trans (hsupport gate.val))
    (fun i => by
      simpa only [mem_residualSupport, inputDegree] using
        hdegree i.val (mem_compl.mp i.property))
    (residual_disjoint_deficit_lt p readout hreadout hf hK F)
  have hcard := card_compl_coe_add_card F
  have hle : Fintype.card ↥Fᶜ ≤ n := by omega
  rw [Fintype.card_coe (inputGates p)] at h
  have hlog := Nat.mul_le_mul_left (max 3 T)
    (Nat.log_mono_right (b := 2) (Nat.add_le_add_right hle (inputGates p).card))
  have hnat : 2 * Fintype.card ↥Fᶜ < 3 * (inputGates p).card +
      max 3 T * Nat.log 2 (n + (inputGates p).card) + 6 * k + 1 := by omega
  have hFR : (F.card : ℝ) ≤ (3 : ℝ) / (T + 1) * (inputGates p).card := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : (0 : ℝ) < T + 1)]
    cast_nlinarith
  rw [div_eq_mul_inv] at hFR ⊢
  cast_linarith

/-- The incidence lower bound for a native single-output threshold circuit whose output
selects a gate, assuming each gate reads at most three original inputs. -/
theorem circuit_two_mul_lt_of_inputSupport_card_le_three (c : Circuit signature n 1)
    (houtput : ∃ gate, c.outputs 0 = .gate gate) {f : Cslib.BooleanFunction n} {K k : ℕ}
    (hcomputes : ∀ x, c.eval interpretation x 0 = f x)
    (hf : ∀ b : Bool, Frontier.RectangleFree {x | f x = b} K)
    (hsupport : ∀ gate, (inputSupport c.program gate).card ≤ 3)
    (T : ℕ) (hK : K ≤ 2 ^ k) :
    (2 * n : ℝ) < (3 + 6 / (T + 1 : ℝ)) * (inputGates c.program).card +
      (max 3 T : ℕ) * (Nat.log 2 (n + (inputGates c.program).card) : ℝ) + 6 * k + 1 :=
  let ⟨gate, hgate⟩ := houtput
  two_mul_lt_inputGates_of_inputSupport_card_le_three c.program (· gate)
    (by simpa only [Circuit.eval_of_output_eq_gate hgate] using hcomputes) hf hsupport T hK

end Cslib.Circuits.Boolean.WeightedThreshold
