/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold
public import CslibFrontier.Computability.DecisionTree.Separable
import CslibFrontier.Computability.DecisionTree.Observations
import Mathlib.Algebra.BigOperators.Fin

/-!
# Gate activity, attainable threshold transcripts, transcript trees, and native scalar stages

The number of attainable input-reading transcripts is bounded by a Hamming ball at the worst-case
input-reading activity (or worst-case Hamming distance from any fixed baseline activation pattern),
with matching bounds across all gates.

In addition, every native weighted threshold program admits a decision tree of native input-only
threshold queries (and, across any coordinate split, a separable comparison tree) of depth at most
`|inputGates p|` and leaf count at most `#(attainableTranscripts p)`. Conversely,
`ScalarStage.append` emits a native adaptive scalar stage with indicator helpers and one scalar
query.

## Main definitions

* `Cslib.Circuits.Boolean.WeightedThreshold.attainableTranscripts`,
  `Cslib.Circuits.Boolean.WeightedThreshold.inputActivity`,
  `Cslib.Circuits.Boolean.WeightedThreshold.gateActivity`,
  `Cslib.Circuits.Boolean.WeightedThreshold.inputActivityFrom`,
  `Cslib.Circuits.Boolean.WeightedThreshold.gateActivityFrom`: realized transcripts and activities.
* `Cslib.Circuits.Boolean.WeightedThreshold.gateQuery`,
  `Cslib.Circuits.Boolean.WeightedThreshold.inputOfSplit`,
  `Cslib.Circuits.Boolean.WeightedThreshold.lineComparison`,
  `Cslib.Circuits.Boolean.WeightedThreshold.gateComparison`: native queries and separable
  comparisons.
* `Cslib.Circuits.Boolean.WeightedThreshold.ScalarStage.prefixLine`, `.prefixBank`, `.queryLine`,
  `.append`: native prefix indicators, their bank, scalar query, and adaptive stage.

## Main results

* `Cslib.Circuits.Boolean.WeightedThreshold.card_attainableTranscripts_le_sum_choose`,
  `Cslib.Circuits.Boolean.WeightedThreshold.card_attainableTranscripts_le_sum_choose_gateActivity`,
  `WeightedThreshold.card_attainableTranscripts_le_sum_choose_inputActivityFrom`,
  `WeightedThreshold.card_attainableTranscripts_le_sum_choose_gateActivityFrom`:
  exact Hamming-ball bounds for attainable transcripts.
* `Cslib.Circuits.Boolean.WeightedThreshold.gateComparison_eval_eq`,
  `Cslib.Circuits.Boolean.WeightedThreshold.gateQuery_eval_eq`,
  `Cslib.Circuits.Boolean.WeightedThreshold.exists_linear_transcript_tree`,
  `Cslib.Circuits.Boolean.WeightedThreshold.exists_transcript_tree`,
  `Cslib.Circuits.Boolean.WeightedThreshold.exists_gate_readout_tree`,
  `Cslib.Circuits.Boolean.WeightedThreshold.exists_circuit_tree`: transcript decision trees.
* `Cslib.Circuits.Boolean.WeightedThreshold.ScalarStage.prefixLine_eval`, `.eval_append_last`,
  `.eval_append_of_match`, `.eval_append_of_no_match`, `.eval_append_readout`,
  `.eval_append_castSucc`, `.inputWeight_append_castSucc`, `.inputWeight_append_flag`,
  `.inputWeight_append_last`, `.card_inputGates_append`: native scalar-stage semantics and cost.

## References

* [*Threshold Circuits as Decision Trees and Finite-State Programs*, Lemma 3.1, Theorem 3.2,
  Section 3.1, and the stage construction in Theorem 4.1][ThresholdCircuitRepresentations2026]
-/

/-! ## Activity and attainable threshold transcripts -/

@[expose] public section

namespace Cslib.Circuits.Boolean.WeightedThreshold

open Finset BitString

variable {n g : ℕ}

/-- The restricted activation transcripts realized by Boolean inputs. -/
noncomputable def attainableTranscripts (p : Program signature n g) :
    Finset (inputGates p → Bool) :=
  univ.image (transcript p)

/-- The maximum number of active input-reading gates on one input. -/
noncomputable def inputActivity (p : Program signature n g) : ℕ :=
  univ.sup fun x => weight (transcript p x)

/-- The maximum number of active gates on one input, including gates without direct inputs. -/
noncomputable def gateActivity (p : Program signature n g) : ℕ :=
  univ.sup fun x => weight (p.eval interpretation x)

/-- The maximum Hamming distance of the restricted activation transcript from a fixed baseline
pattern `v`. -/
noncomputable def inputActivityFrom (p : Program signature n g)
    (v : inputGates p → Bool) : ℕ :=
  univ.sup fun x => hammingDist (transcript p x) v

/-- The maximum Hamming distance of the full gate valuation from a fixed baseline pattern `v`. -/
noncomputable def gateActivityFrom (p : Program signature n g) (v : Fin g → Bool) : ℕ :=
  univ.sup fun x => hammingDist (p.eval interpretation x) v

/-- A pattern belongs to `attainableTranscripts p` if and only if it is the restricted transcript
of some input `x`. -/
@[simp]
theorem mem_attainableTranscripts (p : Program signature n g) (z : inputGates p → Bool) :
    z ∈ attainableTranscripts p ↔ ∃ x, transcript p x = z := by
  classical
  simp [attainableTranscripts]

/-- An activity bound is exactly a uniform bound on the weight of the restricted transcripts. -/
theorem inputActivity_le_iff (p : Program signature n g) {e : ℕ} :
    inputActivity p ≤ e ↔ ∀ x, weight (transcript p x) ≤ e := by
  simp [inputActivity, Finset.sup_le_iff]

/-- A bound on total activity is exactly a uniform bound on complete gate valuations. -/
theorem gateActivity_le_iff (p : Program signature n g) {e : ℕ} :
    gateActivity p ≤ e ↔ ∀ x, weight (p.eval interpretation x) ≤ e := by
  simp [gateActivity, Finset.sup_le_iff]

/-- A shifted-baseline input-reading activity bound is a uniform Hamming-distance bound on
restricted transcripts. -/
theorem inputActivityFrom_le_iff (p : Program signature n g) (v : inputGates p → Bool) {e : ℕ} :
    inputActivityFrom p v ≤ e ↔ ∀ x, hammingDist (transcript p x) v ≤ e := by
  simp [inputActivityFrom, Finset.sup_le_iff]

/-- A shifted-baseline total activity bound is a uniform Hamming-distance bound on complete gate
valuations. -/
theorem gateActivityFrom_le_iff (p : Program signature n g) (v : Fin g → Bool) {e : ℕ} :
    gateActivityFrom p v ≤ e ↔ ∀ x, hammingDist (p.eval interpretation x) v ≤ e := by
  simp [gateActivityFrom, Finset.sup_le_iff]

/-- At the all-false baseline, shifted-baseline input-reading activity equals `inputActivity`. -/
@[simp]
theorem inputActivityFrom_zero (p : Program signature n g) :
    inputActivityFrom p 0 = inputActivity p := by
  simp only [inputActivityFrom, inputActivity, hammingDist_eq_weight_add, add_zero]

/-- At the all-false baseline, shifted-baseline total activity equals `gateActivity`. -/
@[simp]
theorem gateActivityFrom_zero (p : Program signature n g) :
    gateActivityFrom p 0 = gateActivity p := by
  simp only [gateActivityFrom, gateActivity, hammingDist_eq_weight_add, add_zero]

/-- Total gate activity never exceeds the number of gates. -/
theorem gateActivity_le (p : Program signature n g) : gateActivity p ≤ g :=
  (gateActivity_le_iff p).mpr fun x => weight_le_length (p.eval interpretation x)

/-- Restricting to the input-reading gates cannot increase activity. -/
theorem inputActivity_le_gateActivity (p : Program signature n g) :
    inputActivity p ≤ gateActivity p :=
  (inputActivity_le_iff p).mpr fun x =>
    (weight_comp_le (p.eval interpretation x)
      (f := fun i : inputGates p => i.val) Subtype.val_injective).trans
      ((gateActivity_le_iff p).mp le_rfl x)

/-- Input-reading activity never exceeds the number of input-reading gates. -/
theorem inputActivity_le_card (p : Program signature n g) :
    inputActivity p ≤ (inputGates p).card :=
  (inputActivity_le_iff p).mpr fun x => by
    simpa only [Fintype.card_coe] using weight_le (transcript p x)

/-- Shared Hamming-ball bound: if `transcript p` factors through `x ↦ f x + v` and `f x` stays
within Hamming distance `e` of `v`, then `attainableTranscripts p` has at most `∑_{j ≤ e} C(|ι|, j)`
elements. -/
private theorem card_attainableTranscripts_le_of_hammingDist {ι : Type*} [Fintype ι]
    (p : Program signature n g) (f : BitString n → ι → Bool) (v : ι → Bool)
    (π : (ι → Bool) → inputGates p → Bool) (hπ : ∀ x, π (f x + v) = transcript p x)
    {e : ℕ} (he : ∀ x, hammingDist (f x) v ≤ e) :
    (attainableTranscripts p).card ≤ ∑ j ∈ range (e + 1), (Fintype.card ι).choose j := by
  classical
  have hshift : attainableTranscripts p = (univ.image fun x => f x + v).image π := by
    rw [attainableTranscripts, image_image]
    exact image_congr fun x _ => (hπ x).symm
  calc (attainableTranscripts p).card
      = ((univ.image fun x => f x + v).image π).card := congrArg card hshift
    _ ≤ (univ.image fun x => f x + v).card := card_image_le
    _ ≤ ∑ j ∈ range (e + 1), (Fintype.card ι).choose j :=
        card_image_le_sum_choose univ (fun x => f x + v) fun x _ => by
          rw [← hammingDist_eq_weight_add]; exact he x

/-- Every realized transcript lies in the Hamming ball of radius `e` around any fixed baseline `v`
whenever `inputActivityFrom p v ≤ e`. -/
theorem card_attainableTranscripts_le_sum_choose_of_inputActivityFrom_le
    (p : Program signature n g) (v : inputGates p → Bool) {e : ℕ}
    (he : inputActivityFrom p v ≤ e) :
    (attainableTranscripts p).card ≤
      ∑ j ∈ range (e + 1), (inputGates p).card.choose j := by
  simpa only [Fintype.card_coe] using
    card_attainableTranscripts_le_of_hammingDist p (transcript p) v (· + v)
      (fun x => funext fun i => by
        simp only [Pi.add_apply]; cases transcript p x i <;> cases v i <;> rfl)
      ((inputActivityFrom_le_iff p v).mp he)

/-- Every realized transcript lies in the Hamming ball specified by any uniform activity bound.
The bound also permits a radius larger than the number of input-reading gates. -/
theorem card_attainableTranscripts_le_sum_choose_of_le (p : Program signature n g) {e : ℕ}
    (he : inputActivity p ≤ e) :
    (attainableTranscripts p).card ≤
      ∑ j ∈ range (e + 1), (inputGates p).card.choose j :=
  card_attainableTranscripts_le_sum_choose_of_inputActivityFrom_le p 0
    (by simpa only [inputActivityFrom_zero] using he)

/-- Attainable patterns are bounded by the exact binomial sum at worst-case activity. -/
theorem card_attainableTranscripts_le_sum_choose (p : Program signature n g) :
    (attainableTranscripts p).card ≤
      ∑ j ∈ range (inputActivity p + 1), (inputGates p).card.choose j :=
  card_attainableTranscripts_le_sum_choose_of_le p le_rfl

/-- Attainable patterns are bounded by the exact binomial sum at the worst-case distance from any
fixed baseline on input-reading gates. -/
theorem card_attainableTranscripts_le_sum_choose_inputActivityFrom
    (p : Program signature n g) (v : inputGates p → Bool) :
    (attainableTranscripts p).card ≤
      ∑ j ∈ range (inputActivityFrom p v + 1), (inputGates p).card.choose j :=
  card_attainableTranscripts_le_sum_choose_of_inputActivityFrom_le p v le_rfl

/-- Projecting shifted gate valuations bounds attainable patterns by the binomial sum at the
worst-case distance from any fixed baseline across all gates. -/
theorem card_attainableTranscripts_le_sum_choose_gateActivityFrom
    (p : Program signature n g) (v : Fin g → Bool) :
    (attainableTranscripts p).card ≤
      ∑ j ∈ range (gateActivityFrom p v + 1), g.choose j := by
  simpa only [Fintype.card_fin] using
    card_attainableTranscripts_le_of_hammingDist p (p.eval interpretation) v
      (fun z (i : inputGates p) => z i + v i)
      (fun x => funext fun i => by
        change (p.eval interpretation x i.val + v i.val) + v i.val = p.eval interpretation x i.val
        cases p.eval interpretation x i.val <;> cases v i.val <;> rfl)
      ((gateActivityFrom_le_iff p v).mp le_rfl)

/-- Projecting full gate valuations cannot create additional restricted transcripts, so total
gate activity gives a Hamming-ball bound using the total number of gates. -/
theorem card_attainableTranscripts_le_sum_choose_gateActivity (p : Program signature n g) :
    (attainableTranscripts p).card ≤ ∑ j ∈ range (gateActivity p + 1), g.choose j := by
  simpa only [gateActivityFrom_zero] using
    card_attainableTranscripts_le_sum_choose_gateActivityFrom p 0

end Cslib.Circuits.Boolean.WeightedThreshold

end

/-! ## Threshold transcript trees and native scalar stages -/

@[expose] public section

namespace Cslib.Circuits.Boolean.WeightedThreshold

open Finset

variable {n g : ℕ} {β : Type*}

/-- With preceding gate values fixed, a gate is a native threshold line on original inputs.
Its coefficients are aggregated by actual input wire, so cancelled slots contribute zero. -/
def gateQuery (p : Program signature n g) (gate : Fin g) (previous : Fin g → Bool) :
    Line signature n 0 :=
  ⟨⟨n, inputWeight p gate,
    (p.lines gate).op.threshold - ∑ j, gateWeight p gate j * (previous j).toNat⟩, Wire.input⟩

/-- Earlier gate values suffice to evaluate the input-only query; current and later values
do not affect it because their coefficients vanish. -/
theorem gateQuery_eval_eq (p : Program signature n g) (gate : Fin g)
    (previous : Fin g → Bool) (x : Fin n → Bool)
    (hprevious : ∀ j < gate, previous j = p.eval interpretation x j) :
    (gateQuery p gate previous).eval interpretation x Fin.elim0 =
      p.eval interpretation x gate := by
  rw [eval_gate_eq_of_forall_lt p x gate fun j hj => (hprevious j hj).symm]
  change decide ((p.lines gate).op.threshold - ∑ j, gateWeight p gate j * (previous j).toNat ≤
    ∑ i, inputWeight p gate i * (x i).toNat) = _
  rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff, sub_le_iff_le_add]

private theorem exists_varying_query (p : Program signature n g)
    (S : Finset (Fin n → Bool)) (hS : S.Nonempty)
    (hne : ∃ x ∈ S, ∃ y ∈ S, transcript p x ≠ transcript p y) :
    ∃ (q : Line signature n 0) (i : inputGates p),
      (∀ x ∈ S, q.eval interpretation x Fin.elim0 = transcript p x i) ∧
      ∀ b : Bool, (S.filter fun x => transcript p x i = b).Nonempty := by
  classical
  let varying : Finset (inputGates p) := univ.filter fun i =>
    ∃ x ∈ S, ∃ y ∈ S, transcript p x i ≠ transcript p y i
  have hv : varying.Nonempty := by
    obtain ⟨x, hx, y, hy, hxy⟩ := hne
    obtain ⟨i, hi⟩ := not_forall.mp (fun h => hxy (funext h))
    exact ⟨i, mem_filter.mpr ⟨mem_univ _, x, hx, y, hy, hi⟩⟩
  let i := varying.min' hv
  have hi : i ∈ varying := min'_mem _ _
  obtain ⟨x₀, hx₀⟩ := hS
  have hprevious (x) (hx : x ∈ S) : ∀ j : Fin g, j < i.val →
      p.eval interpretation x₀ j = p.eval interpretation x j :=
    eval_eq_of_forall_mem_inputGates_lt p i.val fun j hj hjlt => by_contra fun hne =>
      not_le_of_gt hjlt
        (varying.min'_le ⟨j, hj⟩ (mem_filter.mpr ⟨mem_univ _, x₀, hx₀, x, hx, hne⟩))
  refine ⟨gateQuery p i.val (p.eval interpretation x₀), i,
    fun x hx => gateQuery_eval_eq p i.val _ x (hprevious x hx), fun b => ?_⟩
  obtain ⟨x, hx, y, hy, hxy⟩ := (mem_filter.mp hi).2
  by_cases hxb : transcript p x i = b
  · exact ⟨x, mem_filter.mpr ⟨hx, hxb⟩⟩
  · exact ⟨y, mem_filter.mpr ⟨hy, by
      cases hxi : transcript p x i <;> cases hyi : transcript p y i <;> cases b <;> simp_all⟩⟩

/-- Any output determined by the restricted transcript has a native linear-query tree.
The tree is independent of coordinate splits; its leaves count only attainable transcripts. -/
theorem exists_linear_transcript_tree (p : Program signature n g)
    (output : (Fin n → Bool) → β)
    (hout : ∀ x y, transcript p x = transcript p y → output x = output y) :
    ∃ t : DecisionTree (Line signature n 0) β,
      (∀ x, t.eval (fun q => q.eval interpretation x Fin.elim0) = output x) ∧
      t.depth ≤ (inputGates p).card ∧ t.leafCount ≤ (univ.image (transcript p)).card := by
  classical
  obtain ⟨t, ht, hd, hl⟩ := DecisionTree.exists_of_observations
    (univ : Finset (Fin n → Bool)) univ_nonempty (transcript p)
    (fun (q : Line signature n 0) x => q.eval interpretation x Fin.elim0) output
    (fun _ _ _ _ h => hout _ _ h)
    (fun S _ hS hne => exists_varying_query p S hS hne)
  exact ⟨t, fun x => ht x (mem_univ _), by simpa only [Fintype.card_coe] using hd, hl⟩

variable {L R : Type*} [Fintype L] [Fintype R]

/-- Assemble the left and right input coordinates using their partition equivalence. -/
def inputOfSplit (split : Fin n ≃ L ⊕ R) (x : L → Bool) (y : R → Bool) : Fin n → Bool :=
  Sum.elim x y ∘ split

/-- A native input-only threshold line is separable across every coordinate split.
Repeated argument slots are aggregated by actual input wire. -/
def lineComparison (q : Line signature n 0) (split : Fin n ≃ L ⊕ R) :
    SeparableComparison (L → Bool) (R → Bool) where
  left x := ∑ i, lineWeight q (.input (split.symm (.inl i))) * (x i).toNat
  right y := ∑ i, lineWeight q (.input (split.symm (.inr i))) * (y i).toNat
  threshold := q.op.threshold

/-- Splitting a native input-only line preserves its answer, including threshold equality. -/
theorem lineComparison_eval (q : Line signature n 0) (split : Fin n ≃ L ⊕ R)
    (x : L → Bool) (y : R → Bool) :
    (lineComparison q split).eval x y =
      q.eval interpretation (inputOfSplit split x y) Fin.elim0 := by
  simp only [line_eval_eq, Fintype.sum_empty, add_zero]
  rw [← split.symm.sum_comp (fun i =>
    lineWeight q (.input i) * ((inputOfSplit split x y i).toNat : ℝ)), Fintype.sum_sum_type]
  simp only [SeparableComparison.eval, lineComparison, inputOfSplit, Function.comp_apply,
    Equiv.apply_symm_apply, Sum.elim_inl, Sum.elim_inr]
  rfl

/-- With preceding gate values fixed, the remaining gate equation is a separable comparison
of its direct input contributions. -/
def gateComparison (p : Program signature n g) (split : Fin n ≃ L ⊕ R) (gate : Fin g)
    (previous : Fin g → Bool) : SeparableComparison (L → Bool) (R → Bool) :=
  lineComparison (gateQuery p gate previous) split

/-- Earlier gate values suffice to evaluate the comparison; current and later values do not
affect it because their coefficients vanish. -/
theorem gateComparison_eval_eq (p : Program signature n g) (split : Fin n ≃ L ⊕ R)
    (gate : Fin g) (previous : Fin g → Bool) (x : L → Bool) (y : R → Bool)
    (hprevious : ∀ j < gate,
      previous j = p.eval interpretation (inputOfSplit split x y) j) :
    (gateComparison p split gate previous).eval x y =
      p.eval interpretation (inputOfSplit split x y) gate :=
  (lineComparison_eval _ split x y).trans (gateQuery_eval_eq p gate previous _ hprevious)

omit [Fintype L] [Fintype R] in
/-- Any output determined by the restricted transcript has a separable comparison tree of
depth at most the input-reading count and with at most one leaf per attainable transcript. -/
theorem exists_transcript_tree (p : Program signature n g) (split : Fin n ≃ L ⊕ R)
    (output : (Fin n → Bool) → β)
    (hout : ∀ x y, transcript p x = transcript p y → output x = output y) :
    ∃ t : DecisionTree (SeparableComparison (L → Bool) (R → Bool)) β,
      (∀ x y, t.eval (fun q => q.eval x y) = output (inputOfSplit split x y)) ∧
      t.depth ≤ (inputGates p).card ∧ t.leafCount ≤ (univ.image (transcript p)).card := by
  classical
  let : Fintype (L ⊕ R) := Fintype.ofEquiv (Fin n) split
  let : Fintype L := Fintype.ofInjective (Sum.inl : L → L ⊕ R) Sum.inl_injective
  let : Fintype R := Fintype.ofInjective (Sum.inr : R → L ⊕ R) Sum.inr_injective
  obtain ⟨t, ht, hd, hl⟩ := exists_linear_transcript_tree p output hout
  refine ⟨t.mapQueries (lineComparison · split), fun x y => ?_,
    (DecisionTree.depth_mapQueries _ _).trans_le hd,
    (DecisionTree.leafCount_mapQueries _ _).trans_le hl⟩
  simpa only [DecisionTree.eval_mapQueries, Function.comp_def, lineComparison_eval] using
    ht (inputOfSplit split x y)

omit [Fintype L] [Fintype R] in
/-- A fixed readout of all native gate values satisfies the transcript-tree bounds. -/
theorem exists_gate_readout_tree (p : Program signature n g) (split : Fin n ≃ L ⊕ R)
    (readout : (Fin g → Bool) → β) :
    ∃ t : DecisionTree (SeparableComparison (L → Bool) (R → Bool)) β,
      (∀ x y, t.eval (fun q => q.eval x y) =
        readout (p.eval interpretation (inputOfSplit split x y))) ∧
      t.depth ≤ (inputGates p).card ∧ t.leafCount ≤ (univ.image (transcript p)).card :=
  exists_transcript_tree p split (fun x => readout (p.eval interpretation x))
    (fun _ _ h => congrArg readout (eval_eq_of_transcript_eq p h))

omit [Fintype L] [Fintype R] in
/-- A circuit whose outputs select gates has a comparison tree computing all designated
outputs simultaneously, under the same depth and attainable-transcript leaf bounds. -/
theorem exists_circuit_tree {m : ℕ} (c : Circuit signature n m) (split : Fin n ≃ L ⊕ R)
    (houtputs : ∀ output, ∃ gate, c.outputs output = .gate gate) :
    ∃ t : DecisionTree (SeparableComparison (L → Bool) (R → Bool)) (Fin m → Bool),
      (∀ x y, t.eval (fun q => q.eval x y) = c.eval interpretation (inputOfSplit split x y)) ∧
      t.depth ≤ (inputGates c.program).card ∧
      t.leafCount ≤ (univ.image (transcript c.program)).card :=
  exists_transcript_tree c.program split (c.eval interpretation)
    (fun _ _ h => circuit_eval_eq_of_transcript_eq c houtputs h)

/-! ### Native scalar stages selected by transcript prefixes -/

namespace ScalarStage

variable {d m : ℕ}

/-- A single input-free gate testing whether selected earlier gates match a Boolean pattern.
The selection may repeat wires; an inconsistent pattern then evaluates to `false`. -/
def prefixLine (reads : Fin d → Fin g) (pattern : Fin d → Bool) : Line signature n g :=
  ⟨⟨d, fun j => if pattern j then 1 else -1, ∑ j, ((pattern j).toNat : ℝ)⟩,
    fun j => .gate (reads j)⟩

private theorem prefixScore_iff (pattern values : Fin d → Bool) :
    (∑ j, ((pattern j).toNat : ℝ)) ≤
        ∑ j, (if pattern j then (1 : ℝ) else -1) * (values j).toNat ↔ values = pattern := by
  refine ⟨fun hsum => funext fun j => by_contra fun hne => not_lt_of_ge hsum ?_, fun h => ?_⟩
  · exact sum_lt_sum (fun i _ => by cases pattern i <;> cases values i <;> norm_num)
      ⟨j, mem_univ j, by cases hp : pattern j <;> cases hv : values j <;> simp_all⟩
  · subst values
    exact (sum_congr rfl fun j _ => by cases pattern j <;> norm_num).ge

/-- The prefix gate tests equality of the selected history with the pattern. -/
theorem prefixLine_eval (reads : Fin d → Fin g) (pattern : Fin d → Bool)
    (x : Fin n → Bool) (z : Fin g → Bool) :
    (prefixLine reads pattern).eval interpretation x z =
      decide ((fun j => z (reads j)) = pattern) := by
  change decide ((∑ j, ((pattern j).toNat : ℝ)) ≤
    ∑ j, (if pattern j then (1 : ℝ) else -1) * (z (reads j)).toNat) = _
  rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
  exact prefixScore_iff pattern _

/-- Prefix indicators have no coefficient on any original input. -/
theorem prefixLine_inputWeight (reads : Fin d → Fin g) (pattern : Fin d → Bool)
    (i : Fin n) : lineWeight (prefixLine reads pattern) (.input i) = 0 := by
  simp [lineWeight, prefixLine]

/-- Append a bank of prefix indicators, all reading the original program's selected gates.
The program index charges exactly one new gate per supplied pattern. -/
def prefixBank (p : Program signature n g) (reads : Fin d → Fin g) :
    (m : ℕ) → (Fin m → Fin d → Bool) → Program signature n (g + m)
  | 0, _ => p
  | m + 1, patterns =>
      (prefixBank p reads m (fun i => patterns i.castSucc)).gate
        (prefixLine (fun j => (reads j).castAdd m) (patterns (Fin.last m)))

/-- Extending a program by a prefix bank preserves its earlier gate values. -/
theorem prefixBank_eval_castAdd (p : Program signature n g) (reads : Fin d → Fin g)
    (patterns : Fin m → Fin d → Bool) (x : Fin n → Bool) (j : Fin g) :
    (prefixBank p reads m patterns).eval interpretation x (j.castAdd m) =
      p.eval interpretation x j := by
  induction m with
  | zero => rfl
  | succ m ih => exact (Program.eval_gate_castSucc _ _ _ _ (j.castAdd m)).trans (ih _)

/-- Each newly appended bank gate computes its own pattern indicator. -/
theorem prefixBank_eval_natAdd (p : Program signature n g) (reads : Fin d → Fin g)
    (patterns : Fin m → Fin d → Bool) (x : Fin n → Bool) : ∀ i : Fin m,
    (prefixBank p reads m patterns).eval interpretation x (Fin.natAdd g i) =
      decide ((fun j => p.eval interpretation x (reads j)) = patterns i) := by
  induction m with
  | zero => intro i; exact i.elim0
  | succ m ih =>
    refine Fin.lastCases ?_ fun i =>
      (Program.eval_gate_castSucc _ _ _ _ (Fin.natAdd g i)).trans (ih _ i)
    change ((prefixBank p reads m _).gate _).eval interpretation x (Fin.last (g + m)) = _
    simp [Program.eval_gate_last, prefixLine_eval, prefixBank_eval_castAdd]

private theorem lineWeight_castSucc_input (line : Line signature n g) (i : Fin n) :
    lineWeight (line.mapWires Wire.Renaming.castSucc) (.input i) =
      lineWeight line (.input i) := by
  have hw (wire : Wire n g) : wire.castSucc = .input i ↔ wire = .input i := by
    cases wire <;> simp
  simp only [lineWeight, Line.mapWires_op, Line.mapWires_wires,
    Wire.Renaming.castSucc_apply, hw]
  rfl

private theorem inputWeight_gate_castSucc (p : Program signature n g)
    (line : Line signature n g) (j : Fin g) (i : Fin n) :
    inputWeight (p.gate line) j.castSucc i = inputWeight p j i := by
  simp only [inputWeight, Program.lines_gate_castSucc, lineWeight_castSucc_input]

private theorem inputWeight_gate_last (p : Program signature n g)
    (line : Line signature n g) (i : Fin n) :
    inputWeight (p.gate line) (Fin.last g) i = lineWeight line (.input i) := by
  simp only [inputWeight, Program.lines_gate_last, lineWeight_castSucc_input]

open scoped Classical in
private theorem card_inputGates_gate (p : Program signature n g) (line : Line signature n g) :
    (inputGates (p.gate line)).card = (inputGates p).card +
      if ∃ i, lineWeight line (.input i) ≠ 0 then 1 else 0 := by
  classical
  simp only [inputGates, card_filter, Fin.sum_univ_castSucc, inputWeight_gate_castSucc,
    inputWeight_gate_last]

/-- A prefix bank preserves the effective input coefficients of every earlier gate. -/
theorem prefixBank_inputWeight_castAdd (p : Program signature n g) (reads : Fin d → Fin g)
    (patterns : Fin m → Fin d → Bool) (j : Fin g) (i : Fin n) :
    inputWeight (prefixBank p reads m patterns) (j.castAdd m) i = inputWeight p j i := by
  induction m with
  | zero => rfl
  | succ m ih => exact (inputWeight_gate_castSucc _ _ (j.castAdd m) i).trans (ih _)

/-- Every new bank gate has zero direct input vector, including with repeated history wires. -/
theorem prefixBank_inputWeight_natAdd (p : Program signature n g) (reads : Fin d → Fin g)
    (patterns : Fin m → Fin d → Bool) (i : Fin n) : ∀ j : Fin m,
    inputWeight (prefixBank p reads m patterns) (Fin.natAdd g j) i = 0 := by
  induction m with
  | zero => exact fun j => j.elim0
  | succ m ih =>
    refine Fin.lastCases ((inputWeight_gate_last _ _ i).trans (prefixLine_inputWeight _ _ i))
      fun j => (inputWeight_gate_castSucc _ _ (Fin.natAdd g j) i).trans (ih _ j)

/-- Appending any prefix bank adds no input-reading gates. -/
theorem card_inputGates_prefixBank (p : Program signature n g) (reads : Fin d → Fin g)
    (patterns : Fin m → Fin d → Bool) :
    (inputGates (prefixBank p reads m patterns)).card = (inputGates p).card := by
  induction m with
  | zero => rfl
  | succ m ih => simp [prefixBank, card_inputGates_gate, prefixLine_inputWeight, ih]

/-- A native scalar query with direct input vector `w`, plus a weighted sum of earlier flags. -/
def queryLine (w : Fin n → ℝ) (flags : Fin m → Fin g) (adjust : Fin m → ℝ)
    (baseline : ℝ) : Line signature n g :=
  ⟨⟨n + m, Fin.addCases w adjust, baseline⟩,
    Fin.addCases Wire.input (fun j => .gate (flags j))⟩

open scoped Classical in
/-- The query line evaluates the direct input score plus its flag adjustments. -/
theorem queryLine_eval (w : Fin n → ℝ) (flags : Fin m → Fin g) (adjust : Fin m → ℝ)
    (baseline : ℝ) (x : Fin n → Bool) (z : Fin g → Bool) :
    (queryLine w flags adjust baseline).eval interpretation x z =
      decide (baseline ≤ (∑ i, w i * (x i).toNat) +
        ∑ j, adjust j * (z (flags j)).toNat) := by
  change decide (baseline ≤ ∑ a : Fin (n + m), (Fin.addCases w adjust a : ℝ) *
    ((Wire.elim x z (Fin.addCases (Wire.input : Fin n → Wire n g)
      (fun j : Fin m => Wire.gate (flags j)) a)).toNat : ℝ)) = _
  simp [Fin.sum_univ_add]

/-- The effective coefficient on an original input is exactly the supplied coefficient. -/
theorem queryLine_inputWeight (w : Fin n → ℝ) (flags : Fin m → Fin g)
    (adjust : Fin m → ℝ) (baseline : ℝ) (i : Fin n) :
    lineWeight (queryLine w flags adjust baseline) (.input i) = w i := by
  change (∑ a : Fin (n + m) with
    (Fin.addCases (Wire.input : Fin n → Wire n g)
      (fun j : Fin m => Wire.gate (flags j)) a : Wire n g) = Wire.input i,
      (Fin.addCases w adjust a : ℝ)) = w i
  simp [sum_filter, Fin.sum_univ_add]

/-- Append one adaptive scalar stage: a bank of `m` prefix indicators and one query.
A matching pattern contributes `baseline - threshold`, so a unique match selects that threshold.
No match leaves the baseline unchanged. The output gate is `Fin.last (g + m)`. -/
def append (p : Program signature n g) (reads : Fin d → Fin g)
    (patterns : Fin m → Fin d → Bool) (w : Fin n → ℝ)
    (thresholds : Fin m → ℝ) (baseline : ℝ) : Program signature n (g + m + 1) :=
  (prefixBank p reads m patterns).gate
    (queryLine w (Fin.natAdd g) (fun i => baseline - thresholds i) baseline)

/-- Appending a scalar stage preserves every earlier gate value. -/
theorem eval_append_castSucc (p : Program signature n g) (reads : Fin d → Fin g)
    (patterns : Fin m → Fin d → Bool) (w : Fin n → ℝ)
    (thresholds : Fin m → ℝ) (baseline : ℝ) (x : Fin n → Bool) (j : Fin g) :
    (append p reads patterns w thresholds baseline).eval interpretation x
        (j.castAdd m).castSucc = p.eval interpretation x j := by
  rw [append, Program.eval_gate_castSucc, prefixBank_eval_castAdd]

open scoped Classical in
/-- Exact semantics of the emitted query, without assuming distinct or reachable patterns. -/
theorem eval_append_last (p : Program signature n g) (reads : Fin d → Fin g)
    (patterns : Fin m → Fin d → Bool) (w : Fin n → ℝ)
    (thresholds : Fin m → ℝ) (baseline : ℝ) (x : Fin n → Bool) :
    (append p reads patterns w thresholds baseline).eval interpretation x (Fin.last (g + m)) =
      decide (baseline ≤ (∑ i, w i * (x i).toNat) +
        ∑ a, (baseline - thresholds a) *
          (decide ((fun j => p.eval interpretation x (reads j)) = patterns a)).toNat) := by
  simp only [append, Program.eval_gate_last, queryLine_eval, prefixBank_eval_natAdd]

open scoped Classical in
/-- A unique matching prefix selects its threshold, with equality returning `true`. -/
theorem eval_append_of_match (p : Program signature n g) (reads : Fin d → Fin g)
    (patterns : Fin m → Fin d → Bool) (w : Fin n → ℝ)
    (thresholds : Fin m → ℝ) (baseline : ℝ) (x : Fin n → Bool) (a : Fin m)
    (hinj : Function.Injective patterns)
    (hmatch : (fun j => p.eval interpretation x (reads j)) = patterns a) :
    (append p reads patterns w thresholds baseline).eval interpretation x (Fin.last (g + m)) =
      decide (thresholds a ≤ ∑ i, w i * (x i).toNat) := by
  have hsum : (∑ b, (baseline - thresholds b) *
      (decide ((fun j => p.eval interpretation x (reads j)) = patterns b)).toNat) =
      baseline - thresholds a :=
    (sum_eq_single a (fun b _ hba => by simp [hmatch.trans_ne (hinj.ne hba.symm)])
      (fun h => (h (mem_univ a)).elim)).trans (by simp [hmatch])
  rw [eval_append_last, hsum, Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
  constructor <;> intro <;> linarith

/-- No matching live prefix pads the transcript with `false` when the score is below baseline. -/
theorem eval_append_of_no_match (p : Program signature n g) (reads : Fin d → Fin g)
    (patterns : Fin m → Fin d → Bool) (w : Fin n → ℝ)
    (thresholds : Fin m → ℝ) (baseline : ℝ) (x : Fin n → Bool)
    (hmiss : ∀ a, (fun j => p.eval interpretation x (reads j)) ≠ patterns a)
    (hscore : (∑ i, w i * (x i).toNat) < baseline) :
    (append p reads patterns w thresholds baseline).eval interpretation x (Fin.last (g + m)) =
      false := by
  rw [eval_append_last]
  simp [hmiss, not_le.mpr hscore]

open scoped Classical in
/-- With zero direct vector and selected thresholds, baseline one computes the OR of the
pattern indicators. This input-free readout uses the same stage constructor and permits
repeated patterns as well as an empty accepting bank. -/
theorem eval_append_readout (p : Program signature n g) (reads : Fin d → Fin g)
    (patterns : Fin m → Fin d → Bool) (x : Fin n → Bool) :
    (append p reads patterns (fun _ => 0) (fun _ => 0) 1).eval interpretation x
        (Fin.last (g + m)) =
      decide (∃ a, (fun j => p.eval interpretation x (reads j)) = patterns a) := by
  classical
  rw [eval_append_last, Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
  simp only [zero_mul, sum_const_zero, zero_add, sub_zero, one_mul]
  refine ⟨fun hs => by_contra fun hn => ?_, fun ⟨a, ha⟩ => ?_⟩
  · push Not at hn
    norm_num [hn] at hs
  · simpa [ha] using single_le_sum (f := fun b : Fin m =>
      ((decide ((fun j => p.eval interpretation x (reads j)) = patterns b)).toNat : ℝ))
      (fun _ _ => Nat.cast_nonneg _) (mem_univ a)

/-- The scalar stage preserves all prior direct input coefficients. -/
theorem inputWeight_append_castSucc (p : Program signature n g) (reads : Fin d → Fin g)
    (patterns : Fin m → Fin d → Bool) (w : Fin n → ℝ)
    (thresholds : Fin m → ℝ) (baseline : ℝ) (j : Fin g) (i : Fin n) :
    inputWeight (append p reads patterns w thresholds baseline) (j.castAdd m).castSucc i =
      inputWeight p j i := by
  rw [append, inputWeight_gate_castSucc, prefixBank_inputWeight_castAdd]

/-- The helper gates of a scalar stage have zero direct input coefficients. -/
theorem inputWeight_append_flag (p : Program signature n g) (reads : Fin d → Fin g)
    (patterns : Fin m → Fin d → Bool) (w : Fin n → ℝ)
    (thresholds : Fin m → ℝ) (baseline : ℝ) (j : Fin m) (i : Fin n) :
    inputWeight (append p reads patterns w thresholds baseline) (Fin.natAdd g j).castSucc i =
      0 := by
  rw [append, inputWeight_gate_castSucc, prefixBank_inputWeight_natAdd]

/-- The new query's direct input vector is exactly `w`. -/
theorem inputWeight_append_last (p : Program signature n g) (reads : Fin d → Fin g)
    (patterns : Fin m → Fin d → Bool) (w : Fin n → ℝ)
    (thresholds : Fin m → ℝ) (baseline : ℝ) (i : Fin n) :
    inputWeight (append p reads patterns w thresholds baseline) (Fin.last (g + m)) i = w i := by
  rw [append, inputWeight_gate_last, queryLine_inputWeight]

open scoped Classical in
/-- A scalar stage adds exactly one input-reading gate when `w ≠ 0`, and none when `w = 0`.
Its program index counts `m + 1` new gates; the `m` prefix helpers are input-free. -/
theorem card_inputGates_append (p : Program signature n g) (reads : Fin d → Fin g)
    (patterns : Fin m → Fin d → Bool) (w : Fin n → ℝ)
    (thresholds : Fin m → ℝ) (baseline : ℝ) :
    (inputGates (append p reads patterns w thresholds baseline)).card =
      (inputGates p).card + if w = 0 then 0 else 1 := by
  classical
  rw [append, card_inputGates_gate, card_inputGates_prefixBank]
  simp only [queryLine_inputWeight]
  by_cases h : w = 0 <;> simp [h, ← Function.ne_iff, ← Pi.zero_def]

end ScalarStage

end Cslib.Circuits.Boolean.WeightedThreshold

end
