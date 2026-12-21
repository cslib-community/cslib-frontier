/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.Nondeterminism
public import CslibFrontier.Foundations.Data.BitString.Sign
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
import CslibFrontier.Computability.Circuit.Boolean.WitnessProjection.Quotient
import CslibFrontier.Computability.Circuit.Boolean.WitnessProjection.Synthesis
import CslibFrontier.Foundations.Data.BitString.ZModTwo

/-!
# Projecting a verifier with a computed offset

A verifier may compute a vector `g x` of ordinary signals and add a fixed linear image
of its witness bits before running a product program. After quotienting by the witness
directions, the circuit computes `g` once and applies a linear map to its outputs.

## Main results

* `Cslib.Circuits.Boolean.WitnessProjection.complexity_affineVector_le` bounds the complexity of
  a vector of affine forms by the sum of their individual bounds.
* `Cslib.Circuits.Boolean.WitnessProjection.complexity_existsGuess_of_offset_le` transfers a
  complexity bound for normalized projections to this verifier, charging the offset circuit
  and the quotient coordinates separately.
-/

public section

namespace Cslib.Circuits.Boolean.WitnessProjection

open BitString

local notation "F" => ZMod 2

/-- A vector of `D` affine forms on `n` input bits costs at most `D * ((n + 1) * 7)` gates. -/
theorem complexity_affineVector_le {n D : ℕ} (a : Fin D → ((Fin n → F) →ᵃ[F] F)) :
    complexity interpretation (fun x : Fin n → Bool =>
      fun i => decide (a i (fun j => bitVal F (x j)) = 1)) ≤ D * ((n + 1) * 7) := by
  refine (complexity_pi_le (I := interpretation)
    fun i x => decide (a i (fun j => bitVal F (x j)) = 1)).trans ?_
  exact (Finset.sum_le_card_nsmul _ _ ((n + 1) * 7)
    fun i _ => complexity_affine_le (a i)).trans_eq (by simp)

/-- If normalized projections cost at most `c`, computing the original existential projection
costs at most `c` plus the complexity of the ordinary offset `g` and at most `N` affine forms
on its `N` outputs. The linear witness map may have a kernel. -/
theorem complexity_existsGuess_of_offset_le {n m N c : ℕ} (f : BooleanFunction (n + m))
    (g : (Fin n → Bool) → Fin N → Bool) (V : (Fin N → F) → F)
    (M : (Fin m → F) →ₗ[F] (Fin N → F))
    (hf : ∀ x y, f (Fin.append x y) =
      decide (V ((fun i => bitVal F (g x i)) + M (fun j => bitVal F (y j))) = 1))
    (h : ∀ r D, r + D = N → ∀ a : (Fin D → F) × (Fin r → F) →ₗ[F] (Fin N → F),
      complexity interpretation (single fun x : Fin D → Bool =>
        decide (∃ v, V (a ((fun i => bitVal F (x i)), v)) = 1)) ≤ c) :
    complexity interpretation (single (existsGuess (p := m) f)) ≤
      complexity interpretation g + (N * ((N + 1) * 7) + c) := by
  obtain ⟨r, D, hN, q, a, ha⟩ := exists_normalization M
  let Q (z : Fin N → Bool) (i : Fin D) := bitEquiv (q (fun j => bitVal F (z j)) i)
  let R (w : Fin D → Bool) := decide (∃ v, V (a ((fun i => bitVal F (w i)), v)) = 1)
  have hQ : complexity interpretation Q ≤ N * ((N + 1) * 7) :=
    (complexity_affineVector_le (fun i : Fin D => ((LinearMap.proj i).comp q).toAffineMap)).trans
      (Nat.mul_le_mul_right _ (by omega))
  have ha' (x) : (∃ y, V (x + M y) = 1) ↔ ∃ v, V (a (q x, v)) = 1 :=
    ⟨fun ⟨y, hy⟩ => let ⟨v, hv⟩ := (ha x _).mp ⟨y, rfl⟩; ⟨v, hv.symm ▸ hy⟩,
     fun ⟨v, hv⟩ => let ⟨y, hy⟩ := (ha x _).mpr ⟨v, rfl⟩; ⟨y, hy.symm ▸ hv⟩⟩
  have he : single (existsGuess (p := m) f) = (single R ∘ Q) ∘ g := by
    funext x i
    apply Bool.eq_iff_iff.mpr
    have hq : (fun i => bitVal F (Q (g x) i)) = q (fun j => bitVal F (g x j)) := by
      funext j
      rw [← bitEquiv_symm_apply]
      exact bitEquiv.symm_apply_apply _
    simp only [single, existsGuess, Function.comp_apply, R, decide_eq_true_eq, hf, hq]
    rw [← ha', (bitVal_zmod_two_surjective.comp_left (α := Fin m)).exists]
    rfl
  rw [he]
  refine (complexity_comp_le (I := interpretation) g (single R ∘ Q)).trans ?_
  exact Nat.add_le_add le_rfl ((complexity_comp_le (I := interpretation) Q (single R)).trans
    (Nat.add_le_add hQ (h r D hN a)))

end Cslib.Circuits.Boolean.WitnessProjection
