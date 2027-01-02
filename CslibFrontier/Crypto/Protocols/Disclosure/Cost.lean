/-
Copyright (c) 2027 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.Disclosure
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.StatisticalDistance.Zero

/-!
# Backward evaluation of transcript costs

A terminal cost sees a public history, one transcript and the event on the random
source producing it. Each round maximizes over inputs and sums over replies.

## Main results

* `cost_seq` computes a cost compositionally, without enumerating adaptive plans.
* `private_iff_cost` reduces total variation simulation to two cost inequalities.
* `private_zero_iff` eliminates the remaining table at error zero.

## References

The finite strategy comparison has a precedent in Gutoski and Watrous,
[Toward a general theory of quantum games, Theorem 9](https://arxiv.org/pdf/quant-ph/0611234#page=14).
Here the calculation uses ordinary discrete probabilities, arbitrary alphabets and
public histories. The proofs are independent. See the statistical simulation workflow.
-/

public section

namespace Cslib.Crypto.Disclosure

open Cslib.Probability Cslib.Probability.PMF
open scoped ENNReal NNReal

universe u u' v w

variable {X R V : Type u} {Y T W : Type u'} {H : Type v} {J : Type w}
  {P : Disclosure X R V H} {Q : Disclosure Y T W J}

/-- Worst total cost over client plans. The last argument of the continuation is
the set of coins consistent with the chosen transcript, before choosing a source. -/
@[expose] noncomputable def cost (P : Disclosure X R V H) (k : H → V → Set R → ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ x, ∑' v, k (P.release x v) v {r | P.view x r = v}

private theorem sum_choices [Nonempty Y] (f : V → Y → ℝ≥0∞) (s : Finset V) :
    (∑ v ∈ s, ⨆ y, f v y) = ⨆ g : V → Y, ∑ v ∈ s, f v (g v) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert v s hv ih =>
    refine le_antisymm ?_ (iSup_le fun g => Finset.sum_le_sum fun i _ => le_iSup (f i) (g i))
    rw [Finset.sum_insert hv, ih, ENNReal.iSup_add]
    refine iSup_le fun y => ?_
    rw [ENNReal.add_iSup]
    refine iSup_le fun g => le_iSup_of_le (Function.update g v y) ?_
    rw [Finset.sum_insert hv, Function.update_self]
    apply le_of_eq
    congr 1
    exact Finset.sum_congr rfl fun i hi => by
      rw [Function.update_of_ne (show i ≠ v from fun h => hv (h ▸ hi))]

private theorem tsum_choices (f : V → Y → ℝ≥0∞) :
    (⨆ g : V → Y, ∑' v, f v (g v)) = ∑' v, ⨆ y, f v y := by
  refine le_antisymm (iSup_le fun g => tsum_le_tsum fun i => le_iSup (f i) (g i)) ?_
  cases isEmpty_or_nonempty Y with
  | inl h => simp
  | inr h =>
    simp only [tsum_eq_iSup_sum, sum_choices f]
    rw [iSup_comm]

/-- Along a fixed reply path, the event producing the transcript is a rectangle. -/
theorem seq_fiber (x : X) (g : V → Y) (v : V) (w : W) :
    {r | (P.seq Q).view (x, g) r = (v, w)} =
      {r | P.view x r = v} ×ˢ {t | Q.view (g v) t = w} := by
  ext ⟨r, t⟩
  simp only [Set.mem_ofPred, Set.mem_prod, seq, Prod.mk.injEq]
  exact and_congr_right fun e => by rw [e]

/-- An adaptive continuation may choose a new input independently on every branch.
The continuation sees a rectangle of coin events, even for correlated sources. -/
theorem cost_seq (k : H × J → V × W → Set (R × T) → ℝ≥0∞) :
    (P.seq Q).cost k = P.cost fun h v A =>
      Q.cost fun j w B => k (h, j) (v, w) (A ×ˢ B) := by
  simp only [cost, iSup_prod, tsum_prod', seq_fiber]
  exact iSup_congr fun x => tsum_choices fun v y =>
    ∑' w, k (P.release x v, Q.release y w) (v, w)
      ({r | P.view x r = v} ×ˢ {t | Q.view y t = w})

/-- The probability of a simulated reply depends only on the releases along that
reply. Conversely the simulator can meet any table of lower bounds whenever every
client plan has total demand at most one. A finite scale allows recursive allocation
of a fraction of the probability mass to each continuation. -/
class TraceComplete (P : Disclosure X R V H) : Prop where
  /-- The simulator cannot rely on what would have been released on a different run. -/
  mass_eq (s : P.Strategy) (x y : X) (v : V) :
    P.release x v = P.release y v → P.ideal s x v = P.ideal s y v
  /-- A single online strategy meets the bounds at every sufficient finite scale. -/
  cover (a : H → V → ℝ≥0∞) : ∃ s : P.Strategy, ∀ b : ℝ≥0∞, b ≠ ⊤ →
    P.cost (fun h v _ => a h v) ≤ b → ∀ x v, a (P.release x v) v ≤ b * P.ideal s x v

private theorem scale_row [Nonempty V] (f : V → ℝ≥0∞) :
    ∃ p : PMF V, ∀ b : ℝ≥0∞, b ≠ ⊤ → (∑' v, f v) ≤ b → ∀ v, f v ≤ b * p v := by
  by_cases h : (∑' v, f v) = 0
  · exact ⟨PMF.pure (Classical.arbitrary V), fun _ _ _ v =>
      (le_tsum f v).trans (h.trans_le bot_le)⟩
  by_cases ht : (∑' v, f v) = ⊤
  · exact ⟨PMF.pure (Classical.arbitrary V), fun b hb hle =>
      (hb (top_unique (ht.symm.trans_le hle))).elim⟩
  refine ⟨PMF.normalize f h ht, fun b _ hle v => ?_⟩
  refine le_trans ?_ (mul_le_mul' hle le_rfl)
  rw [PMF.normalize_apply, mul_comm (f v), ENNReal.mul_inv_cancel_left h ht]

instance [Nonempty V] (l : X → H) (f : X → R → V) : TraceComplete (round l f) where
  mass_eq s x y v h := by
    change l x = l y at h
    change s (l x) v = s (l y) v
    rw [h]
  cover a := by
    choose p hp using fun h => scale_row (a h)
    exact ⟨p, fun b hb hle x => hp (l x) b hb (iSup_le_iff.mp hle x)⟩

instance [TraceComplete P] [TraceComplete Q] : TraceComplete (P.seq Q) where
  mass_eq s x y v h := by
    obtain ⟨v, w⟩ := v
    have e : P.release x.1 v = P.release y.1 v := congrArg Prod.fst h
    have d : Q.release (x.2 v) w = Q.release (y.2 v) w := congrArg Prod.snd h
    simp only [seq, bind_map_prodMk_apply, TraceComplete.mass_eq s.1 _ _ _ e, e,
      TraceComplete.mass_eq (s.2 (P.release y.1 v) v) _ _ _ d]
  cover a := by
    let row h v j w := a (h, j) (v, w)
    let c h v := Q.cost fun j w _ => row h v j w
    obtain ⟨s, hs⟩ := TraceComplete.cover (P := P) c
    choose t ht using fun h v => TraceComplete.cover (P := Q) (row h v)
    refine ⟨(s, t), fun b hb hle ⟨x, g⟩ ⟨v, w⟩ => ?_⟩
    rw [cost_seq] at hle
    have h := hs b hb hle x v
    have hc := ne_top_of_le_ne_top (ENNReal.mul_ne_top hb (PMF.apply_ne_top _ _)) h
    simp only [seq, bind_map_prodMk_apply, ← mul_assoc]
    exact (ht (P.release x v) v _ hc le_rfl (g v) w).trans (mul_le_mul' h le_rfl)

variable {μ : PMF R} {ε : ℝ≥0}

private theorem map_mass (μ : PMF R) (f : R → V) (v : V) :
    μ.toOuterMeasure {r | f r = v} = (μ.map f) v :=
  (PMF.toOuterMeasure_map_apply f μ {v}).symm.trans (PMF.toOuterMeasure_apply_singleton _ v)

private theorem tabulate (d : X → PMF V) (he : ∀ x y v,
    P.release x v = P.release y v → d x v = d y v) :
    ∃ a : H → V → ℝ≥0∞, ∀ x v, a (P.release x v) v = d x v := by
  refine ⟨fun h v => ⨆ x, ⨆ _ : P.release x v = h, d x v, fun x v => ?_⟩
  exact le_antisymm (iSup_le fun y => iSup_le fun e => (he y x v e).le)
    (le_iSup₂ (f := fun y (_ : P.release y v = P.release x v) => d y v) x rfl)

/-- Exact resource condition at any error tolerance. A nonnegative table indexed
by *released history and transcript* must fit in one unit of mass along every
adaptive plan and leave at most ε of the real mass uncovered. Neither constraint
quantifies over simulator strategies. Rewrite both with `cost_seq`. -/
theorem private_iff_cost [TraceComplete P] :
    P.Private μ ε ↔ ∃ a : H → V → ℝ≥0∞,
      P.cost (fun h v _ => a h v) ≤ 1 ∧
      P.cost (fun h v A => μ.toOuterMeasure A - a h v) ≤ ε := by
  constructor
  · rintro ⟨s, hs⟩
    obtain ⟨a, ha⟩ := tabulate (P := P) (P.ideal s) (TraceComplete.mass_eq s)
    refine ⟨a, iSup_le fun x => ?_, iSup_le fun x => ?_⟩
    · simp only [ha, PMF.tsum_coe, le_refl]
    · simp only [map_mass, ha]
      exact closeTo_iff_tsum_tsub_le.mp (hs x)
  · rintro ⟨a, ha, he⟩
    obtain ⟨s, hs⟩ := TraceComplete.cover (P := P) a
    refine ⟨s, fun x => closeTo_iff_tsum_tsub_le.mpr ?_⟩
    refine le_trans (tsum_le_tsum fun v => ?_) (iSup_le_iff.mp he x)
    rw [← map_mass]
    exact tsub_le_tsub_left (by simpa using hs 1 ENNReal.one_ne_top ha x v) _

/-- At zero error even the table disappears. Compare the probabilities of a
single transcript under two plans only when its releases agree along that path. -/
theorem private_zero_iff [TraceComplete P] :
    P.Private μ 0 ↔ ∀ x y v, P.release x v = P.release y v →
      (μ.map (P.view x)) v = (μ.map (P.view y)) v := by
  constructor
  · rintro ⟨s, hs⟩ x y v h
    simp only [ENNReal.coe_zero, closeTo_zero_iff] at hs
    rw [hs, hs, TraceComplete.mass_eq s x y v h]
  · intro h
    obtain ⟨a, ha⟩ := tabulate (P := P) (fun x => μ.map (P.view x)) h
    refine private_iff_cost.mpr ⟨a, iSup_le fun x => ?_, iSup_le fun x => ?_⟩
    · simp only [ha, PMF.tsum_coe, le_refl]
    · simp only [ha, map_mass, tsub_self, tsum_zero, zero_le]

end Cslib.Crypto.Disclosure
