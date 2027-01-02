/-
Copyright (c) 2027 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.Disclosure.Cost
import CslibFrontier.Probability.PMF.DensityBounds
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.StatisticalDistance.Zero

/-!
# Computing a simulation factor by two backward passes

The first pass finds the largest demand at one public history and transcript.
The second sums these demands along a worst plan. The result is the least
pointwise multiplicative simulation factor when finite. Factor at most one
decides perfect privacy.

## Main results

* `factor_le_iff` computes the optimal multiplicative bound on discrete laws.
* `factorCount_eq` and `private_iff_count` certify an executable finite implementation.
* `private_of_counts` checks proposed error bounds in total variation.

## References

For constant release and one finite round the factor is the exponential of
maximal leakage with full input support. See Issa, Kamath and Wagner,
[An Operational Measure of Information Leakage](https://sudeepkamath.github.io/files/maximal_leakage_IKW.pdf).
The release-dependent sequential calculation here is an independent derivation.
-/

public section

namespace Cslib.Crypto.Disclosure

open Cslib.Probability Cslib.Probability.PMF
open scoped ENNReal NNReal

universe u u' v w

variable {X R V : Type u} {Y T W : Type u'} {H : Type v} {J : Type w}
  {P : Disclosure X R V H} {Q : Disclosure Y T W J}

/-- Largest probability of a given transcript among plans with the specified
public history along that path. Zero at histories no plan can produce. -/
@[expose] noncomputable def demand (P : Disclosure X R V H) (μ : PMF R)
    (h : H) (v : V) : ℝ≥0∞ :=
  ⨆ x, ⨆ _ : P.release x v = h, (μ.map (P.view x)) v

/-- Least scale at which a single ideal strategy can dominate every real law,
with infinity denoting the absence of a finite bound. -/
@[expose] noncomputable def factor (P : Disclosure X R V H) (μ : PMF R) : ℝ≥0∞ :=
  P.cost fun h v _ => P.demand μ h v

variable {μ : PMF R}

/-- Exact even on infinite alphabets and for arbitrary source distributions.
The strategy may depend on the source but must work on every input. -/
theorem factor_le_iff [TraceComplete P] {b : ℝ≥0∞} (hb : b ≠ ⊤) :
    P.factor μ ≤ b ↔
      ∃ s : P.Strategy, ∀ x v, (μ.map (P.view x)) v ≤ b * P.ideal s x v := by
  constructor
  · intro h
    obtain ⟨s, hs⟩ := TraceComplete.cover (P := P) (P.demand μ)
    exact ⟨s, fun x v => le_trans
      (le_iSup₂ (f := fun y (_ : P.release y v = P.release x v) => (μ.map (P.view y)) v) x rfl)
      (hs b hb h x v)⟩
  · rintro ⟨s, hs⟩
    refine iSup_le fun x => ?_
    have he : ∑' v, b * P.ideal s x v = b := by rw [ENNReal.tsum_mul_left, PMF.tsum_coe, mul_one]
    exact (tsum_le_tsum fun v => iSup_le fun y => iSup_le fun e =>
      (hs y v).trans_eq (congrArg (b * ·) (TraceComplete.mass_eq s y x v e))).trans_eq he

/-- Perfect privacy is precisely the unit threshold for the simulation factor. -/
theorem private_iff_factor [TraceComplete P] : P.Private μ 0 ↔ P.factor μ ≤ 1 := by
  rw [factor_le_iff ENNReal.one_ne_top]
  simp only [Private, ENNReal.coe_zero, closeTo_zero_iff, one_mul]
  exact ⟨fun ⟨s, hs⟩ => ⟨s, fun x v => (congrArg (fun p : PMF V => p v) (hs x)).le⟩,
    fun ⟨s, hs⟩ => ⟨s, fun x => eq_of_le (hs x)⟩⟩

/-- An indicator continuation computes demand without a separate traversal of plans. -/
theorem cost_point [DecidableEq H] [DecidableEq V] (h : H) (v : V) :
    P.cost (fun j w A => if j = h ∧ w = v then μ.toOuterMeasure A else 0) = P.demand μ h v := by
  refine iSup_congr fun x => ?_
  rw [tsum_eq_single v]
  · have e : μ.toOuterMeasure {r | P.view x r = v} = (μ.map (P.view x)) v :=
      (PMF.toOuterMeasure_map_apply _ _ {v}).symm.trans (PMF.toOuterMeasure_apply_singleton _ v)
    by_cases he : P.release x v = h <;> simp [e, he]
  · intro w hw
    simp [hw]

/-- Executable interpretation. A continuation receives the public data, transcript
and a decidable predicate on coins. The proof relates integer counts to their
semantic costs with a common scaling factor, e.g. the size of a sample space. -/
class Evaluator (P : Disclosure X R V H) where
  /-- Worst sum of terminal counts over a plan. -/
  run : (H → V → (R → Bool) → ℕ) → ℕ
  /-- The finite fold computes the same value as the semantic supremum. -/
  correct (k : H → V → (R → Bool) → ℕ) (c : H → V → Set R → ℝ≥0∞) (n : ℝ≥0∞)
    (hk : ∀ h v f, (k h v f : ℝ≥0∞) = c h v {r | f r = true} * n) :
    (run k : ℝ≥0∞) = P.cost c * n

namespace Evaluator

private theorem cast_sup [Fintype X] (f : X → ℕ) :
    (↑(Finset.univ.sup f) : ℝ≥0∞) = ⨆ x, (f x : ℝ≥0∞) := by
  cases isEmpty_or_nonempty X with
  | inl h => simp
  | inr h =>
    obtain ⟨x, _, e⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty f
    refine le_antisymm ?_ (iSup_le fun i => Nat.cast_le.mpr (Finset.le_sup (Finset.mem_univ i)))
    rw [e]
    exact le_iSup (fun i => (f i : ℝ≥0∞)) x

instance [Fintype X] [Fintype V] [DecidableEq V] (l : X → H) (f : X → R → V) :
    Evaluator (round l f) where
  run k := Finset.univ.sup fun x => ∑ v, k (l x) v (fun r => decide (f x r = v))
  correct k c n hk := by
    rw [cast_sup, cost, ENNReal.iSup_mul]
    refine iSup_congr fun x => ?_
    simp only [Nat.cast_sum, tsum_fintype, Finset.sum_mul, hk, decide_eq_true_eq, round]

-- Inline before code generation so the noncomputable protocol index is erased.
@[macro_inline] instance [Evaluator P] [Evaluator Q] : Evaluator (P.seq Q) where
  run k := run (P := P) fun h v a =>
    run (P := Q) fun j w b => k (h, j) (v, w) (fun r => a r.1 && b r.2)
  correct k c n hk := by
    rw [cost_seq]
    refine correct (P := P) _ _ _ fun h v a => ?_
    refine correct (P := Q) _ _ _ fun j w b => ?_
    rw [hk]
    simp only [Bool.and_eq_true]
    rfl

end Evaluator

variable {Ω : Type*} [Fintype Ω]

/-- Supply a sampler by wiring a uniform seed to the coins of every round. The
return value is the optimal multiplicative factor times the number of seeds.
Computes by ordinary finite sums, maxima and counting, even when `seq` itself
has a noncomputable ideal semantics. -/
@[expose, macro_inline] def factorCount (P : Disclosure X R V H) [Evaluator P]
    [DecidableEq H] [DecidableEq V] (wire : Ω → R) : ℕ :=
  Evaluator.run (P := P) fun h v _ =>
    Evaluator.run (P := P) fun j w a =>
      if j = h ∧ w = v then (Finset.univ.filter fun i => a (wire i) = true).card else 0

section Certificates

variable [Evaluator P] [Nonempty Ω]

private theorem count_event (wire : Ω → R) (b : R → Bool) :
    (↑(Finset.univ.filter fun i => b (wire i) = true).card : ℝ≥0∞) =
      ((PMF.uniformOfFintype Ω).map wire).toOuterMeasure {r | b r = true} * Fintype.card Ω := by
  rw [PMF.toOuterMeasure_map_apply]
  classical
  rw [toOuterMeasure_uniformOfFintype, mul_assoc,
    ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      (ENNReal.natCast_ne_top _), mul_one]
  simp

/-- Check an integer allocation of mass on public histories and transcripts.
The two premises are executable. A larger uniform sample space permits finer
allocations. No optimality assumption on the proposed table is required. -/
theorem private_of_counts [TraceComplete P] (wire : Ω → R) (a : H → V → ℕ) (e : ℕ)
    (budget : Evaluator.run (P := P) (fun h v _ => a h v) ≤ Fintype.card Ω)
    (loss : Evaluator.run (P := P) (fun h v b =>
      (Finset.univ.filter fun i => b (wire i) = true).card - a h v) ≤ e) :
    P.Private ((PMF.uniformOfFintype Ω).map wire) (e / (Fintype.card Ω : ℝ≥0)) := by
  let n : ℝ≥0∞ := Fintype.card Ω
  have hn : n ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have ht : n ≠ ⊤ := ENNReal.natCast_ne_top _
  have div (i : ℕ) : (i : ℝ≥0∞) / n * n = i := ENNReal.div_mul_cancel hn ht
  refine private_iff_cost.mpr ⟨fun h v => a h v / n, ?_, ?_⟩
  · apply (ENNReal.mul_le_mul_iff_left hn ht).mp
    rw [one_mul, ← Evaluator.correct (P := P) (fun h v _ => a h v) _ n
      (fun h v _ => (div (a h v)).symm)]
    exact Nat.cast_le.mpr budget
  · apply (ENNReal.mul_le_mul_iff_left hn ht).mp
    rw [ENNReal.coe_div (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), ENNReal.coe_natCast,
      ENNReal.coe_natCast, div]
    refine le_trans (le_of_eq ?_) ((Nat.cast_le (α := ℝ≥0∞)).mpr loss)
    symm
    refine Evaluator.correct (P := P) _ _ _ fun h v b => ?_
    dsimp only
    rw [mul_comm _ n, ENNReal.mul_sub (fun _ _ => ht), mul_comm n, mul_comm n,
      div, ← count_event]
    rw [← ENNReal.coe_natCast, ← ENNReal.coe_natCast, ← ENNReal.coe_natCast,
      Nat.cast_tsub, ENNReal.coe_sub]

end Certificates

variable [Evaluator P] [DecidableEq H] [DecidableEq V] [Nonempty Ω]

/-- Exact integer evaluation for any finite uniform sampler, including wiring
that repeats or ignores some of its seed. -/
theorem factorCount_eq (wire : Ω → R) :
    (P.factorCount wire : ℝ≥0∞) =
      P.factor ((PMF.uniformOfFintype Ω).map wire) * Fintype.card Ω := by
  refine Evaluator.correct (P := P) _ _ _ fun h v a => ?_
  rw [← cost_point]
  refine Evaluator.correct (P := P) _ _ _ fun j w b => ?_
  split
  · exact count_event wire b
  · simp

/-- A decision procedure for perfect privacy. It enumerates the actions at
each node, never functions from transcripts to future inputs. -/
theorem private_iff_count [TraceComplete P] (wire : Ω → R) :
    P.Private ((PMF.uniformOfFintype Ω).map wire) 0 ↔ P.factorCount wire ≤ Fintype.card Ω := by
  rw [private_iff_factor, ← Nat.cast_le (α := ℝ≥0∞), factorCount_eq,
    ← ENNReal.mul_le_mul_iff_left (c := (Fintype.card Ω : ℝ≥0∞))
      (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      (ENNReal.natCast_ne_top _)]
  rw [one_mul]

end Cslib.Crypto.Disclosure
