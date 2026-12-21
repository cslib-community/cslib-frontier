/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.StableMatching.DeferredAcceptance
import CslibFrontier.Algorithms.Lean.StableMatching.Incomplete.Incentives

/-!
# The blocking lemma for deferred acceptance

If some proposers strictly prefer a matching `μ` to the proposer-proposing deferred-acceptance
matching, then `μ` is blocked by a pair `(x, μ q)` in which `q` strictly prefers `μ` while `x` does
not. This is the blocking lemma, which [GaleSotomayor1985] credit to J. S. Hwang (see also
[GusfieldIrving1989]). The proof delegates to the incomplete-list blocking lemma
`IncompleteInstance.exists_isBlockingPair_of_lt` via `Instance.toIncompleteInstance`.

Consequences in this file:

* weak Pareto optimality of deferred acceptance for the proposers ([Roth1982], Theorem 6, locator
  not verified): no matching makes every proposer strictly better off;
* coalitional strategy-proofness of deferred acceptance for the proposers [DubinsFreedman1981]:
  no nonempty coalition of proposers can misreport so that, in some stable matching of the
  reported instance, every member gets a partner it truly prefers to its deferred-acceptance
  partner; in particular no single proposer gains by misreporting ([Roth1982], Theorem 5, locator
  not verified).

The misreported instances are built with `Instance.updatePropPref` from `Basic`.

## Main results

* `Instance.exists_isBlockingPair_of_lt`: the blocking lemma.
* `Instance.not_forall_propRank_lt_deferredAcceptance`: weak Pareto optimality.
* `Instance.not_forall_mem_propRank_lt_of_isStable`: coalitional strategy-proofness.
* `Instance.propRank_deferredAcceptance_le_updatePropPref`: individual strategy-proofness.

## References

* [DubinsFreedman1981]
* [GaleSotomayor1985]
* [GusfieldIrving1989]
* [Roth1982] (internal theorem locators not verified against primary PDF)
-/

public section

namespace Cslib.Algorithms.Lean.StableMatching.Instance

variable {n : ℕ} (I : Instance n)

/-! ### The blocking lemma -/

/-- A receiver that turned `q` down in deferred acceptance prefers its final partner to `q`. -/
theorem recvRank_deferredAcceptance_lt {q r : Fin n}
    (h : I.propRank q r < I.propRank q (I.deferredAcceptance q)) :
    I.recvRank r (I.deferredAcceptance.symm r) < I.recvRank r q := by
  have hk : (I.propRank q r).val < I.finalState q := by
    rw [← propRank_deferredAcceptance]; exact h
  obtain ⟨y, hy, hyq⟩ := I.inv_finalState.rejected q _ hk
  rw [propPref_propRank] at hy hyq
  obtain rfl : I.deferredAcceptance y = r := hy
  rwa [Equiv.symm_apply_apply]

/-- The blocking lemma (Hwang; [GaleSotomayor1985]): if some proposer strictly prefers a matching
`μ` to its deferred-acceptance partner, then `μ` is blocked by a pair `(x, μ q)` where `q`
strictly prefers `μ` and `x` weakly prefers its deferred-acceptance partner to `μ x`. -/
theorem exists_isBlockingPair_of_lt {μ : Matching n} {q₀ : Fin n}
    (hq₀ : I.propRank q₀ (μ q₀) < I.propRank q₀ (I.deferredAcceptance q₀)) :
    ∃ x q, I.propRank q (μ q) < I.propRank q (I.deferredAcceptance q) ∧
      I.propRank x (I.deferredAcceptance x) ≤ I.propRank x (μ x) ∧
      I.IsBlockingPair μ x (μ q) := by
  obtain ⟨x, q, r, hr, hq, hx, hblock⟩ :=
    I.toIncompleteInstance.exists_isBlockingPair_of_lt (μ := μ.toPEquiv)
      (fun p r _ => I.mem_toIncompleteInstance_recvPref r p)
      (by simpa only [deferredAcceptance_toIncompleteInstance, Equiv.toPEquiv_apply,
        toIncompleteInstance_propRank_some, Fin.lt_def] using hq₀)
  obtain rfl : μ q = r := Option.some.inj hr
  simp only [deferredAcceptance_toIncompleteInstance, IncompleteInstance.IsBlockingPair,
    ← Equiv.toPEquiv_symm, Equiv.toPEquiv_apply, toIncompleteInstance_propRank_some,
    toIncompleteInstance_recvRank_some, ← Fin.lt_def, ← Fin.le_def] at hq hx hblock
  exact ⟨x, q, hq, hx, hblock⟩

/-! ### Consequences -/

/-- Weak Pareto optimality of deferred acceptance for the proposers ([Roth1982], Theorem 6,
locator not verified): when there is at least one proposer, no matching gives every proposer a
partner it strictly prefers to its deferred-acceptance partner. -/
theorem not_forall_propRank_lt_deferredAcceptance [NeZero n] (μ : Matching n) :
    ¬ ∀ p, I.propRank p (μ p) < I.propRank p (I.deferredAcceptance p) := by
  intro h
  obtain ⟨x, -, -, hx, -⟩ := I.exists_isBlockingPair_of_lt (h 0)
  exact absurd (h x) (not_lt_of_ge hx)

/-- Coalitional strategy-proofness of deferred acceptance for the proposers
([DubinsFreedman1981]). Let `J` be obtained from `I` by letting the proposers in a nonempty
coalition `C` misreport their preference lists. Then no matching that is stable for the reported
instance `J` gives every member of `C` a partner it truly prefers to its partner in the
deferred-acceptance matching of the true instance `I`. Applied to `μ = J.deferredAcceptance` this
says that no coalition of proposers can all strictly gain by misreporting. -/
theorem not_forall_mem_propRank_lt_of_isStable {J : Instance n} {C : Set (Fin n)}
    (hrecv : J.recvPref = I.recvPref) (hprop : ∀ p ∉ C, J.propPref p = I.propPref p)
    (hC : C.Nonempty) {μ : Matching n} (hμ : J.IsStable μ) :
    ¬ ∀ p ∈ C, I.propRank p (μ p) < I.propRank p (I.deferredAcceptance p) := by
  intro h
  obtain ⟨p₀, hp₀⟩ := hC
  obtain ⟨x, q, -, hx, hblock⟩ := I.exists_isBlockingPair_of_lt (h p₀ hp₀)
  have hxC : x ∉ C := fun hxC => absurd (h x hxC) (not_lt_of_ge hx)
  refine hμ x (μ q) ⟨?_, ?_⟩
  · simpa only [PropPrefers, propRank, hprop x hxC] using hblock.1
  · simpa only [RecvPrefers, recvRank, hrecv] using hblock.2

/-- Individual strategy-proofness of deferred acceptance for the proposers ([DubinsFreedman1981],
[Roth1982]): if proposer `p` reports the list `π` instead of its true list, then in every matching
that is stable for the reported instance, `p` gets a partner it does not truly prefer to its
deferred-acceptance partner under truthful reporting. -/
theorem propRank_deferredAcceptance_le_of_isStable_updatePropPref (p : Fin n)
    (π : Equiv.Perm (Fin n)) {μ : Matching n} (hμ : (I.updatePropPref p π).IsStable μ) :
    I.propRank p (I.deferredAcceptance p) ≤ I.propRank p (μ p) := by
  refine le_of_not_gt fun h => I.not_forall_mem_propRank_lt_of_isStable (J := I.updatePropPref p π)
    (C := {p}) rfl (fun q hq => Function.update_of_ne hq _ _) ⟨p, rfl⟩ hμ fun _ hq => hq ▸ h

/-- Truthful reporting is a dominant strategy for each proposer under deferred acceptance
([DubinsFreedman1981]; [Roth1982], Theorem 5, locator not verified). -/
theorem propRank_deferredAcceptance_le_updatePropPref (p : Fin n) (π : Equiv.Perm (Fin n)) :
    I.propRank p (I.deferredAcceptance p) ≤
      I.propRank p ((I.updatePropPref p π).deferredAcceptance p) :=
  I.propRank_deferredAcceptance_le_of_isStable_updatePropPref p π (isStable_deferredAcceptance _)

end Cslib.Algorithms.Lean.StableMatching.Instance
