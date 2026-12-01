/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Mechanism.Myerson
import CslibFrontier.GameTheory.Mechanism.CriticalValue

/-!
# Critical bids

For a monotone *0-1* allocation rule, a bidder's allocation curve `xᵢ(·, b₋ᵢ)` is `0` up to a
breakpoint and `1` after it. Myerson's payment is then the *critical bid*, the lowest bid with
which the bidder would still win ([Roughgarden2013CS364A], Lecture 4, §1.3). We define the critical
bid as an infimum, prove directly that charging winners their critical bid is DSIC, individually
rational and normalized, and deduce from Myerson's uniqueness theorem that it equals Myerson's
integral payment.

## Main definitions

* `SingleParameter.IsBinary`: on nonnegative bid profiles every allocation is `0` or `1`.
* `SingleParameter.criticalBid`: `inf {z ≥ 0 | xᵢ(z, b₋ᵢ) = 1}`.
* `SingleParameter.criticalBidMechanism`: winners pay their critical bid, losers pay nothing.

## Main results

* `SingleParameter.criticalBidMechanism_isDSIC`, `SingleParameter.criticalBidMechanism_isIR`,
  `SingleParameter.criticalBidMechanism_isNormalized`: the critical-bid mechanism of a monotone
  0-1 rule is DSIC, individually rational and normalized.
* `SingleParameter.criticalBid_mul_eq_myersonPayment`: the critical-bid payment is Myerson's
  payment ([Roughgarden2013CS364A], Lecture 4, (2) and §1.3).
* `SingleParameter.criticalBid_eq_of_threshold`, `SingleParameter.isMonotone_of_threshold`: a
  0-1 rule that awards bidder `i` above a threshold `t ≥ 0` and only at bids `≥ t` is monotone with
  critical bid `t`.
* `SingleParameter.Mechanism.IsDSIC.congr`, `SingleParameter.Mechanism.IsIR.congr`: the properties
  only depend on the rules on nonnegative bid profiles.

## References

* [T. Roughgarden, *CS364A: Algorithmic Game Theory*, lecture notes][Roughgarden2013CS364A]
* [T. Roughgarden, *Twenty Lectures on Algorithmic Game Theory*][Roughgarden2016]
-/

public section

namespace Cslib.GameTheory.SingleParameter

variable {ι : Type*}

/-- A *0-1* allocation rule: on nonnegative bid profiles every bidder either wins (`1`) or loses
(`0`). -/
@[expose] def IsBinary (x : (ι → ℝ) → ι → ℝ) : Prop :=
  ∀ b, 0 ≤ b → ∀ i, x b i = 0 ∨ x b i = 1

/-- DSIC depends only on the rules on nonnegative bid profiles. -/
theorem Mechanism.IsDSIC.congr [DecidableEq ι] {M N : Mechanism ι} (hM : M.IsDSIC)
    (h : ∀ b, 0 ≤ b → M.allocation b = N.allocation b ∧ M.payment b = N.payment b) :
    N.IsDSIC := by
  intro i b v hb hv
  have := hM i b v hb hv
  simp only [Mechanism.utility] at this ⊢
  rwa [(h b hb).1, (h b hb).2, (h _ (update_nonneg hb i hv)).1,
    (h _ (update_nonneg hb i hv)).2] at this

/-- Individual rationality depends only on the rules on nonnegative bid profiles. -/
theorem Mechanism.IsIR.congr {M N : Mechanism ι} (hM : M.IsIR)
    (h : ∀ b, 0 ≤ b → M.allocation b = N.allocation b ∧ M.payment b = N.payment b) :
    N.IsIR := by
  intro i b hb
  have := hM i b hb
  simp only [Mechanism.utility] at this ⊢
  rwa [(h b hb).1, (h b hb).2] at this

variable [DecidableEq ι]

/-- The *critical bid* of bidder `i` against the bids `b₋ᵢ` of the others: the infimum of the
nonnegative bids with which `i` wins. It is `0` if `i` never wins; then `i` is never charged it. -/
@[expose] noncomputable def criticalBid (x : (ι → ℝ) → ι → ℝ) (b : ι → ℝ) (i : ι) : ℝ :=
  sInf {z : ℝ | 0 ≤ z ∧ x (Function.update b i z) i = 1}

/-- The critical-bid mechanism: a bidder pays its critical bid if it wins and nothing otherwise
([Roughgarden2013CS364A], Lecture 4, §1.3). -/
@[expose] noncomputable def criticalBidMechanism (x : (ι → ℝ) → ι → ℝ) : Mechanism ι :=
  ⟨x, fun b i => criticalBid x b i * x b i⟩

/-- The critical bid of `i` does not depend on `i`'s own bid. -/
@[simp]
theorem criticalBid_update (x : (ι → ℝ) → ι → ℝ) (b : ι → ℝ) (i : ι) (z : ℝ) :
    criticalBid x (Function.update b i z) i = criticalBid x b i := by
  simp only [criticalBid, Function.update_idem]

private abbrev servedAt (x : (ι → ℝ) → ι → ℝ) (b : ι → ℝ) (i : ι) : Unit → ℝ → Prop :=
  fun _ z => x (Function.update b i z) i = 1

private theorem isMonotone_servedAt {x : (ι → ℝ) → ι → ℝ} (hx : IsMonotone x)
    (hbin : IsBinary x) {b : ι → ℝ} (hb : 0 ≤ b) (i : ι) :
    CriticalValue.IsMonotone (servedAt x b i) := by
  intro _ _ v₁ v₂ hv₁ _ hlt hwin
  have hv₂ : 0 ≤ v₂ := hv₁.trans hlt.le
  have hmono : x (Function.update b i v₁) i ≤ x (Function.update b i v₂) i :=
    hx i b hb hv₁ hv₂ hlt.le
  refine (hbin _ (update_nonneg hb i hv₂) i).resolve_left fun h0 => ?_
  rw [hwin, h0] at hmono
  exact not_le_of_gt zero_lt_one hmono

private theorem utility_critBidMechanism_eq {x : (ι → ℝ) → ι → ℝ} (hbin : IsBinary x)
    {b : ι → ℝ} (hb : 0 ≤ b) (i : ι) {v z : ℝ} (hz : 0 ≤ z) :
    (criticalBidMechanism x).utility i v (Function.update b i z) =
      CriticalValue.utility (servedAt x b i) (CriticalValue.criticalPay (servedAt x b i))
        () v () z := by
  simp only [Mechanism.utility, criticalBidMechanism, criticalBid_update,
    CriticalValue.utility, CriticalValue.criticalPay, servedAt, le_refl, and_true]
  rcases hbin _ (update_nonneg hb i hz) i with h0 | h1
  · simp [h0]
  · simp [h1]; rfl

theorem criticalBid_nonneg (x : (ι → ℝ) → ι → ℝ) (b : ι → ℝ) (i : ι) :
    0 ≤ criticalBid x b i :=
  CriticalValue.criticalVal_nonneg (servedAt x b i) ()

/-- A winning nonnegative bid is at least the critical bid. -/
theorem criticalBid_le {x : (ι → ℝ) → ι → ℝ} {b : ι → ℝ} {i : ι} {z : ℝ} (hz : 0 ≤ z)
    (h : x (Function.update b i z) i = 1) : criticalBid x b i ≤ z :=
  CriticalValue.criticalVal_le (served := servedAt x b i) (q := ()) hz h

/-- For a monotone 0-1 rule under which `i` can win at all, every bid above the critical bid
wins. -/
theorem eq_one_of_criticalBid_lt {x : (ι → ℝ) → ι → ℝ} (hx : IsMonotone x) (hbin : IsBinary x)
    {b : ι → ℝ} (hb : 0 ≤ b) {i : ι} {w z : ℝ} (hw : 0 ≤ w)
    (hwin : x (Function.update b i w) i = 1) (_hz : 0 ≤ z) (hlt : criticalBid x b i < z) :
    x (Function.update b i z) i = 1 :=
  CriticalValue.served_of_criticalVal_lt (isMonotone_servedAt hx hbin hb i) (q := ()) hw hwin hlt

/-- The critical-bid mechanism of a monotone 0-1 allocation rule is DSIC. A bidder who wins by
bidding truthfully pays at most its value; a bidder who loses has value at most its critical bid,
so winning by overbidding would cost at least its value. -/
theorem criticalBidMechanism_isDSIC {x : (ι → ℝ) → ι → ℝ} (hx : IsMonotone x)
    (hbin : IsBinary x) : (criticalBidMechanism x).IsDSIC := fun i b v hb hv => by
  have hds := CriticalValue.isDSIC_criticalPay (isMonotone_servedAt hx hbin hb i)
    () () hv (hb i) le_rfl
  rwa [← utility_critBidMechanism_eq hbin hb i (hb i), Function.update_eq_self,
    ← utility_critBidMechanism_eq hbin hb i hv] at hds

/-- The critical-bid mechanism of a 0-1 allocation rule is individually rational. -/
theorem criticalBidMechanism_isIR {x : (ι → ℝ) → ι → ℝ} (hbin : IsBinary x) :
    (criticalBidMechanism x).IsIR := fun i b hb => by
  have hir := CriticalValue.isIR_criticalPay (servedAt x b i) () (hb i)
  rwa [← utility_critBidMechanism_eq hbin hb i (hb i), Function.update_eq_self] at hir

/-- In the critical-bid mechanism a zero bid pays zero. -/
theorem criticalBidMechanism_isNormalized {x : (ι → ℝ) → ι → ℝ} (hbin : IsBinary x) :
    (criticalBidMechanism x).IsNormalized := fun i b hb => by
  have hz := CriticalValue.criticalPay_zero (servedAt x b i) ()
  simp only [criticalBidMechanism, criticalBid_update]
  simp only [CriticalValue.criticalPay, servedAt] at hz
  rcases hbin _ (update_nonneg hb i le_rfl) i with h0 | h1
  · simp [h0]
  · rw [h1, mul_one]; simp only [h1, ↓reduceIte] at hz; exact hz

/-- For a monotone 0-1 allocation rule, Myerson's payment is the critical bid of a winner and `0`
for a loser ([Roughgarden2013CS364A], Lecture 4, §1.3), by uniqueness in Myerson's Lemma. -/
theorem criticalBid_mul_eq_myersonPayment {x : (ι → ℝ) → ι → ℝ} (hx : IsMonotone x)
    (hbin : IsBinary x) {b : ι → ℝ} (hb : 0 ≤ b) (i : ι) :
    criticalBid x b i * x b i = myersonPayment x b i :=
  (criticalBidMechanism_isDSIC hx hbin).payment_eq_myersonPayment
    (criticalBidMechanism_isNormalized hbin) i hb

/-- If bidder `i` wins at every bid above `t ≥ 0` and only at bids at least `t`, then `t` is its
critical bid. -/
theorem criticalBid_eq_of_threshold {x : (ι → ℝ) → ι → ℝ} {b : ι → ℝ} {i : ι} {t : ℝ}
    (ht : 0 ≤ t) (hlt : ∀ z, t < z → x (Function.update b i z) i = 1)
    (hle : ∀ z, 0 ≤ z → x (Function.update b i z) i = 1 → t ≤ z) :
    criticalBid x b i = t :=
  CriticalValue.criticalVal_eq_of_threshold (served := servedAt x b i) (q := ()) ht hlt hle

/-- A 0-1 rule given by thresholds is monotone. -/
theorem isMonotone_of_threshold {x : (ι → ℝ) → ι → ℝ} (hbin : IsBinary x)
    (h : ∀ i b, 0 ≤ b → ∃ t, (∀ z, t < z → x (Function.update b i z) i = 1) ∧
      ∀ z, 0 ≤ z → x (Function.update b i z) i = 1 → t ≤ z) : IsMonotone x := by
  intro i b hb z hz z' hz' hzz'
  obtain ⟨t, hlt, hle⟩ := h i b hb
  change x (Function.update b i z) i ≤ x (Function.update b i z') i
  rcases hbin _ (update_nonneg hb i hz) i with h0 | h1
  · rcases hbin _ (update_nonneg hb i hz') i with h0' | h1' <;> simp [*]
  · rcases hzz'.lt_or_eq with hlt' | rfl
    · rw [h1, hlt z' ((hle z hz h1).trans_lt hlt')]
    · exact le_rfl

end Cslib.GameTheory.SingleParameter
