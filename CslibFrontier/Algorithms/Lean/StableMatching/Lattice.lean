/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.StableMatching.DeferredAcceptance
public import Mathlib.Order.Lattice
public import Mathlib.Order.BoundedOrder.Basic
public import Mathlib.Order.OrderDual
import CslibFrontier.Algorithms.Lean.StableMatching.Incomplete.Lattice
import Mathlib.Order.Basic

/-!
# The lattice of stable matchings

For two stable matchings `μ` and `ν`, letting every proposer take the better of its two partners
gives a stable matching `propJoin`, in which every receiver gets the worse of its two partners;
letting every proposer take the worse partner gives a stable matching `propMeet`. This is the
lattice theorem that [Knuth1976] attributes to J. H. Conway (see also [GusfieldIrving1989]).
We package it as a `DistribLattice` on the type `Instance.Stable I` of stable
matchings, ordered so that `μ ≤ ν` when every proposer weakly prefers `ν`, with `⊤` the
proposer-proposing and `⊥` the receiver-proposing deferred-acceptance matching. The proof uses
the corresponding join of partial matchings in the associated complete-list market.

## Main definitions

* `Instance.propJoin`, `Instance.propMeet`: proposer-wise best and worst of two stable matchings.
* `Instance.Stable`: the stable matchings of `I`, with `DistribLattice` and `BoundedOrder`
  instances.

## Main results

* `Instance.isStable_propJoin`, `Instance.propRank_propJoin`, `Instance.recvRank_propJoin`:
  `propJoin` is stable; proposers get the better and receivers the worse partner.
* `Instance.isStable_propMeet`, `Instance.propRank_propMeet`, `Instance.recvRank_propMeet`: the
  same for `propMeet`, with the roles reversed.
* `Instance.Stable.le_iff`, `Instance.Stable.coe_top`, `Instance.Stable.coe_bot`.

## References

* [Knuth1976]
* [GusfieldIrving1989]
-/

public section

namespace Cslib.Algorithms.Lean.StableMatching

namespace Instance

variable {n : ℕ} (I : Instance n)

/-- Each proposer takes the better of its partners in `μ` and `ν` (as a function; it is a
matching when `μ` and `ν` are stable, see `propJoin`). -/
@[expose] def propBest (μ ν : Matching n) (p : Fin n) : Fin n :=
  if I.propRank p (μ p) ≤ I.propRank p (ν p) then μ p else ν p

theorem propRank_propBest (μ ν : Matching n) (p : Fin n) :
    I.propRank p (I.propBest μ ν p) = min (I.propRank p (μ p)) (I.propRank p (ν p)) := by
  unfold propBest
  split_ifs with h
  · exact (min_eq_left h).symm
  · exact (min_eq_right (le_of_not_ge h)).symm

theorem propBest_mem (μ ν : Matching n) (p : Fin n) :
    I.propBest μ ν p = μ p ∨ I.propBest μ ν p = ν p := by
  unfold propBest
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem some_propBest (μ ν : Matching n) (p : Fin n) :
    some (I.propBest μ ν p) = I.toIncompleteInstance.propBest μ.toPEquiv ν.toPEquiv p := by
  simp only [propBest, IncompleteInstance.propBest, Equiv.toPEquiv_apply,
    toIncompleteInstance_propRank_some, ← Fin.le_def]
  split_ifs <;> rfl

/-- The proposer-wise best of two stable matchings is injective. -/
theorem propBest_injective {μ ν : Matching n} (hμ : I.IsStable μ) (hν : I.IsStable ν) :
    Function.Injective (I.propBest μ ν) := by
  intro p q h
  exact I.toIncompleteInstance.propBest_injOn
    ((I.isStable_toIncompleteInstance_iff μ).2 hμ)
    ((I.isStable_toIncompleteInstance_iff ν).2 hν) p q (I.propBest μ ν q)
    ((I.some_propBest μ ν p).symm.trans (congrArg some h))
    (I.some_propBest μ ν q).symm

/-- The proposer-wise best of two stable matchings: each proposer takes the partner it prefers. -/
@[expose] def propJoin {μ ν : Matching n} (hμ : I.IsStable μ) (hν : I.IsStable ν) : Matching n :=
  permOfInjective (I.propBest μ ν) (I.propBest_injective hμ hν)

variable {I}

/-- In `propJoin`, every proposer gets the better of its two partners. -/
theorem propRank_propJoin {μ ν : Matching n} (hμ : I.IsStable μ) (hν : I.IsStable ν)
    (p : Fin n) :
    I.propRank p (I.propJoin hμ hν p) = min (I.propRank p (μ p)) (I.propRank p (ν p)) :=
  I.propRank_propBest μ ν p

private theorem propJoin_toPEquiv {μ ν : Matching n} (hμ : I.IsStable μ) (hν : I.IsStable ν) :
    (I.propJoin hμ hν).toPEquiv =
      I.toIncompleteInstance.propJoin ((I.isStable_toIncompleteInstance_iff μ).2 hμ)
        ((I.isStable_toIncompleteInstance_iff ν).2 hν) :=
  PEquiv.ext (I.some_propBest μ ν)

/-- The proposer-wise best of two stable matchings is stable. -/
theorem isStable_propJoin {μ ν : Matching n} (hμ : I.IsStable μ) (hν : I.IsStable ν) :
    I.IsStable (I.propJoin hμ hν) := by
  apply (I.isStable_toIncompleteInstance_iff _).1
  rw [propJoin_toPEquiv]
  exact IncompleteInstance.isStable_propJoin _ _

/-- In `propJoin`, every receiver gets the worse of its two partners. -/
theorem recvRank_propJoin {μ ν : Matching n} (hμ : I.IsStable μ) (hν : I.IsStable ν)
    (r : Fin n) :
    I.recvRank r ((I.propJoin hμ hν).symm r) =
      max (I.recvRank r (μ.symm r)) (I.recvRank r (ν.symm r)) := by
  apply Fin.ext
  have h := IncompleteInstance.recvRank_propJoin
    ((I.isStable_toIncompleteInstance_iff μ).2 hμ)
    ((I.isStable_toIncompleteInstance_iff ν).2 hν) r
  rw [← propJoin_toPEquiv hμ hν] at h
  simpa only [← Equiv.toPEquiv_symm, Equiv.toPEquiv_apply,
    toIncompleteInstance_recvRank_some, Fin.val_max] using h

variable (I) in
/-- The proposer-wise worst of two stable matchings: the receiver-wise best, computed in the
swapped market. -/
@[expose] def propMeet {μ ν : Matching n} (hμ : I.IsStable μ) (hν : I.IsStable ν) : Matching n :=
  (I.swap.propJoin ((I.isStable_swap_iff μ).2 hμ) ((I.isStable_swap_iff ν).2 hν)).symm

/-- The proposer-wise worst of two stable matchings is stable. -/
theorem isStable_propMeet {μ ν : Matching n} (hμ : I.IsStable μ) (hν : I.IsStable ν) :
    I.IsStable (I.propMeet hμ hν) :=
  (I.isStable_swap_iff (I.propMeet hμ hν)).1
    (isStable_propJoin ((I.isStable_swap_iff μ).2 hμ) ((I.isStable_swap_iff ν).2 hν))

/-- In `propMeet`, every proposer gets the worse of its two partners. -/
theorem propRank_propMeet {μ ν : Matching n} (hμ : I.IsStable μ) (hν : I.IsStable ν)
    (p : Fin n) :
    I.propRank p (I.propMeet hμ hν p) = max (I.propRank p (μ p)) (I.propRank p (ν p)) := by
  simpa only [propMeet, swap_recvRank, Equiv.symm_symm] using
    recvRank_propJoin ((I.isStable_swap_iff μ).2 hμ) ((I.isStable_swap_iff ν).2 hν) p

/-- In `propMeet`, every receiver gets the better of its two partners. -/
theorem recvRank_propMeet {μ ν : Matching n} (hμ : I.IsStable μ) (hν : I.IsStable ν)
    (r : Fin n) :
    I.recvRank r ((I.propMeet hμ hν).symm r) =
      min (I.recvRank r (μ.symm r)) (I.recvRank r (ν.symm r)) := by
  simpa only [propMeet, swap_propRank, Equiv.symm_symm] using
    propRank_propJoin ((I.isStable_swap_iff μ).2 hμ) ((I.isStable_swap_iff ν).2 hν) r


variable (I) in
/-- The stable matchings of `I`. They form a finite distributive lattice, ordered so that `μ ≤ ν`
when every proposer weakly prefers its partner in `ν` (`Stable.le_iff`). -/
@[expose] def Stable : Type := {μ : Matching n // I.IsStable μ}

namespace Stable

instance : Fintype I.Stable := inferInstanceAs (Fintype {μ : Matching n // I.IsStable μ})

instance : DecidableEq I.Stable := inferInstanceAs (DecidableEq {μ : Matching n // I.IsStable μ})

/-- The proposers' ranks of their partners, in the order dual to `Fin n` (so that a better partner
is larger). The order on `I.Stable` is pulled back along this injective map. -/
@[expose] def propRanks (μ : I.Stable) : Fin n → (Fin n)ᵒᵈ :=
  fun p => OrderDual.toDual (I.propRank p (μ.val p))

theorem propRanks_injective : Function.Injective (propRanks (I := I)) := by
  intro μ ν h
  refine Subtype.ext (Equiv.ext fun p => ?_)
  exact I.propRank_injective p (OrderDual.toDual.injective (congrFun h p))

instance : LE I.Stable := ⟨fun μ ν => μ.propRanks ≤ ν.propRanks⟩

instance : LT I.Stable := ⟨fun μ ν => μ.propRanks < ν.propRanks⟩

instance : Max I.Stable :=
  ⟨fun μ ν => ⟨I.propJoin μ.property ν.property, isStable_propJoin μ.property ν.property⟩⟩

instance : Min I.Stable :=
  ⟨fun μ ν => ⟨I.propMeet μ.property ν.property, isStable_propMeet μ.property ν.property⟩⟩

@[simp] theorem coe_sup (μ ν : I.Stable) : (μ ⊔ ν).val = I.propJoin μ.property ν.property := rfl

@[simp] theorem coe_inf (μ ν : I.Stable) : (μ ⊓ ν).val = I.propMeet μ.property ν.property := rfl

/-- `μ ≤ ν` exactly when every proposer weakly prefers its partner in `ν`. -/
theorem le_iff {μ ν : I.Stable} :
    μ ≤ ν ↔ ∀ p, I.propRank p (ν.val p) ≤ I.propRank p (μ.val p) :=
  Pi.le_def

/-- The lattice of stable matchings is distributive (Conway, reported in [Knuth1976]). -/
instance : DistribLattice I.Stable :=
  Function.Injective.distribLattice propRanks propRanks_injective Iff.rfl Iff.rfl
    (fun μ ν => funext fun p => by
      simp only [propRanks, coe_sup, propRank_propJoin]
      rfl)
    (fun μ ν => funext fun p => by
      simp only [propRanks, coe_inf, propRank_propMeet]
      rfl)

instance : BoundedOrder I.Stable where
  top := ⟨I.deferredAcceptance, I.isStable_deferredAcceptance⟩
  le_top μ := le_iff.2 fun p => I.propRank_deferredAcceptance_le μ.property p
  bot := ⟨I.receiverDeferredAcceptance, I.isStable_receiverDeferredAcceptance⟩
  bot_le μ := le_iff.2 fun p => I.isProposerPessimal_receiverDeferredAcceptance.2 μ.val μ.property p

/-- The top stable matching is proposer-proposing deferred acceptance. -/
@[simp] theorem coe_top : (⊤ : I.Stable).val = I.deferredAcceptance := rfl

/-- The bottom stable matching is receiver-proposing deferred acceptance. -/
@[simp] theorem coe_bot : (⊥ : I.Stable).val = I.receiverDeferredAcceptance := rfl

end Stable

end Instance

end Cslib.Algorithms.Lean.StableMatching
