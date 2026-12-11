/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Languages.Probabilistic.Sharing
public import Mathlib.Algebra.CharP.Two
public import Mathlib.Algebra.Field.Defs

/-!
# Zero-sum pads and their punctured projections

The pads of STOC submission 886, Section 5, properties (P1) and (P2), PDF p. 10.
An index is an actual vector of `n` field elements for `n + 1` parties. The last
pad is minus their sum, equal to their sum in characteristic two. Deleting any
one party gives a bijection, rather than an assumed pad property.
-/

public section

namespace Cslib.Crypto.Protocols.SecretSharing.ImperfectRandomness.AllOutOfR

open Finset

variable {V : Type*} {n : ℕ}

/-- Dealer indices for `n + 1` parties. -/
abbrev Index (V : Type*) (n : ℕ) := Fin n → V

/-- The first `n` pads are the index coordinates; the last makes their sum zero. -/
@[expose] def pad [AddCommGroup V] (u : Index V n) : Fin (n + 1) → V :=
  ProbComp.completeShares (n + 1) 0 u

/-- Every pad vector has sum zero (property P1). -/
theorem sum_pad [AddCommGroup V] (u : Index V n) : ∑ j, pad u j = 0 := by
  exact ProbComp.sum_completeShares (n + 1) 0 u

/-- In characteristic two the last pad is the sum, as in the manuscript. -/
theorem pad_last [Field V] [CharP V 2] (u : Index V n) :
    pad u (Fin.last n) = ∑ i, u i := by
  change ProbComp.completeShares (n + 1) 0 u (⊤ : Fin (n + 1)) = _
  rw [ProbComp.completeShares_top, zero_sub, CharTwo.neg_eq]
  rfl

/-- Party indices visible when party `j` is omitted. -/
abbrev Others (j : Fin (n + 1)) := {i : Fin (n + 1) // i ≠ j}

/-- The pads jointly visible to all parties except `j`. -/
@[expose] def padProjection [AddCommGroup V] (j : Fin (n + 1)) (u : Index V n) :
    Others j → V := fun i => pad u i

/-- Omitting any one party preserves all index information. -/
theorem padProjection_injective [AddCommGroup V] (j : Fin (n + 1)) :
    Function.Injective (padProjection (V := V) j) := by
  intro u v h
  have he : (univ.erase j).restrict (pad u) = (univ.erase j).restrict (pad v) :=
    funext fun i => congrFun h ⟨i.val, (mem_erase.mp i.property).1⟩
  have hp : pad u = pad v := by
    calc
      pad u = ProbComp.completeSharesErase j 0 ((univ.erase j).restrict (pad u)) :=
        (ProbComp.completeSharesErase_restrict_erase j (sum_pad u)).symm
      _ = pad v := by rw [he, ProbComp.completeSharesErase_restrict_erase j (sum_pad v)]
  simpa only [pad, ProbComp.initOfShares_completeShares] using
    congrArg (ProbComp.initOfShares (n + 1)) hp

/-- Exactly `n` parties remain after omitting one. -/
theorem card_others (j : Fin (n + 1)) : Fintype.card (Others j) = n := by
  classical
  simp [Others]

/-- Every punctured pad projection is bijective (property P2). -/
theorem padProjection_bijective [AddCommGroup V] [Finite V] (j : Fin (n + 1)) :
    Function.Bijective (padProjection (V := V) j) := by
  classical
  let := Fintype.ofFinite V
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  exact ⟨padProjection_injective j, by simp [Others]⟩

end Cslib.Crypto.Protocols.SecretSharing.ImperfectRandomness.AllOutOfR
