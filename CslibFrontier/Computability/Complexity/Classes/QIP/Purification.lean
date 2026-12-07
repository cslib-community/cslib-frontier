/-
Copyright (c) 2026 Karn Seth, Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Johannes Bausch
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.QIP.Basic
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Polar

/-!
# Purification of QIP Provers and Bounded Workspace Reduction

This module proves that general completely-positive trace-preserving (`CPTP`) prover strategies in
an `m`-message quantum interactive proof (`QIP`) protocol can be purified to unitary provers with
identical acceptance probability, and that the prover's private workspace can be compressed to an
explicit finite dimension depending only on the verifier ([KitaevWatrous2000], [Watrous2008],
[Watrous2018], [Naimark1940]).

## Main definitions

* `Cslib.Quantum.boundedProverDim`: explicit upper bound on the prover private register dimension
  needed to simulate any unitary prover interacting with a fixed verifier `V`.

## Main results

* `Cslib.Quantum.CPTPChannel.krausCount_pos`: every CPTP channel on a nonempty space has at least
  one Kraus operator.
* `Cslib.Quantum.stinespring_dilation`: every CPTP channel admits a unitary Stinespring dilation
  with an ancilla of size `Φ.krausCount` initialized in `|0⟩`.
* `Cslib.Quantum.exists_unitaryProver_of_channelProver`: every CPTP-channel prover is simulated
  with exact acceptance probability by a finite-dimensional unitary prover.
* `Cslib.Quantum.exists_bounded_unitaryProver`: every unitary prover is simulated with exact
  acceptance probability by a unitary prover on `Fin (boundedProverDim V + 1)`.
* `Cslib.Quantum.channelAcceptProbs_eq_unitaryAcceptProbs`,
  `Cslib.Quantum.unitaryAcceptProbs_eq_bounded`,
  `Cslib.Quantum.qipValue_channel_eq_unitary`,
  `Cslib.Quantum.qipValue_channel_eq_unitary_bounded`: equality of achievable acceptance sets and
  optimal `QIP` values across general CPTP, arbitrary unitary, and bounded-workspace unitary
  provers.

## References

* [A. Kitaev, J. Watrous, *Parallelization, Amplification, and Exponential Time Simulation of
  Quantum Interactive Proof Systems*][KitaevWatrous2000]
* [J. Watrous, *Quantum Computational Complexity*][Watrous2008]
* [J. Watrous, *The Theory of Quantum Information*][Watrous2018]
* [M. A. Naimark, *Spectral functions of a symmetric operator*][Naimark1940]
-/

public section

namespace Cslib.Quantum

open Finset Matrix
open scoped Kronecker InnerProductSpace ComplexOrder MatrixOrder

/-! ### Stinespring dilation of CPTP channels -/

section Stinespring

variable {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]

namespace CPTPChannel

/-- Every CPTP channel on a nonempty input space has at least one Kraus operator. -/
theorem krausCount_pos [Nonempty ι₁] (Φ : CPTPChannel ι₁ ι₂) : 0 < Φ.krausCount := by
  by_contra h
  have h0 : Φ.krausCount = 0 := Nat.eq_zero_of_not_pos h
  obtain ⟨i⟩ := ‹Nonempty ι₁›
  have htp := congrFun (congrFun Φ.isTracePreserving i) i
  have hempty : IsEmpty (Fin Φ.krausCount) := by rw [h0]; infer_instance
  simp only [Matrix.sum_apply, Finset.univ_eq_empty, Finset.sum_empty, Matrix.one_apply_eq] at htp
  exact zero_ne_one htp

end CPTPChannel

/-- Construction of a Stinespring unitary extending the Kraus isometry
`W (i, j) i' = Φ.kraus j i i'` at ancilla index `0`. -/
private theorem exists_stinespring_unitary [Nonempty ι₁] (Φ : CPTPChannel ι₁ ι₁) :
    ∃ U : unitaryGroup (ι₁ × Fin Φ.krausCount) ℂ,
      ∀ (p : ι₁ × Fin Φ.krausCount) (i' : ι₁),
        (U : Matrix (ι₁ × Fin Φ.krausCount) (ι₁ × Fin Φ.krausCount) ℂ)
          p (i', (⟨0, Φ.krausCount_pos⟩ : Fin Φ.krausCount)) = Φ.kraus p.snd p.fst i' := by
  let W : Matrix (ι₁ × Fin Φ.krausCount) ι₁ ℂ := fun p i' => Φ.kraus p.snd p.fst i'
  have hW : Wᴴ * W = 1 := by
    ext i₁' i₂'
    have htp := congrFun (congrFun Φ.isTracePreserving i₁') i₂'
    simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply] at htp ⊢
    rw [Fintype.sum_prod_type, Finset.sum_comm, ← htp]
  let j₀ : Fin Φ.krausCount := ⟨0, Φ.krausCount_pos⟩
  have hemb : Function.Injective (fun i : ι₁ => (i, j₀)) := fun _ _ h => congrArg Prod.fst h
  obtain ⟨U, hU, hUcol⟩ := Matrix.exists_unitary_extension W hW hemb
  exact ⟨⟨U, hU⟩, hUcol⟩

/-- **Stinespring dilation** ([Watrous2018], [Naimark1940]): every CPTP channel
`Φ` on a nonempty finite-dimensional space `ℂ^ι₁` is realized by tensoring with a fixed ancilla
state `|0⟩`, applying a unitary `U` on `ℂ^{ι₁ × Fin Φ.krausCount}`, and tracing out the
ancilla. -/
theorem stinespring_dilation [Nonempty ι₁] (Φ : CPTPChannel ι₁ ι₁) :
    ∃ U : unitaryGroup (ι₁ × Fin Φ.krausCount) ℂ,
      ∀ ρ : Matrix ι₁ ι₁ ℂ,
        partialTraceRight
          ((U : Matrix (ι₁ × Fin Φ.krausCount) (ι₁ × Fin Φ.krausCount) ℂ) *
            (ρ ⊗ₖ pureState (ket (⟨0, Φ.krausCount_pos⟩ : Fin Φ.krausCount))) *
            (U : Matrix (ι₁ × Fin Φ.krausCount) (ι₁ × Fin Φ.krausCount) ℂ)ᴴ) = Φ.apply ρ := by
  let j₀ : Fin Φ.krausCount := ⟨0, Φ.krausCount_pos⟩
  obtain ⟨U, hUcol⟩ := exists_stinespring_unitary Φ
  refine ⟨U, fun ρ => ?_⟩
  ext i₁' i₂'
  simp only [partialTraceRight_apply, CPTPChannel.apply, Matrix.sum_apply]
  refine sum_congr rfl fun j _ => ?_
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, pureState_apply,
    ket_apply, conjTranspose_apply]
  calc ∑ y : ι₁, ∑ b : Fin Φ.krausCount,
        (∑ x : ι₁, ∑ a : Fin Φ.krausCount,
          (U : Matrix _ _ ℂ) (i₁', j) (x, a) *
            (ρ x y * ((if a = j₀ then (1 : ℂ) else 0) * star (if b = j₀ then (1 : ℂ) else 0)))) *
        star ((U : Matrix _ _ ℂ) (i₂', j) (y, b))
      = ∑ y : ι₁,
          (∑ x : ι₁, (U : Matrix _ _ ℂ) (i₁', j) (x, j₀) * ρ x y) *
            star ((U : Matrix _ _ ℂ) (i₂', j) (y, j₀)) := by
        refine sum_congr rfl fun y _ => ?_
        rw [Finset.sum_eq_single j₀]
        · simp only [↓reduceIte, star_one, mul_one]
          congr 1
          refine sum_congr rfl fun x _ => ?_
          rw [Finset.sum_eq_single j₀]
          · simp only [↓reduceIte, mul_one]
          · intro a _ ha
            simp only [ha, ↓reduceIte, mul_zero]
          · intro hj; exact absurd (mem_univ j₀) hj
        · intro b _ hb
          simp only [hb, ↓reduceIte, star_zero, mul_zero, sum_const_zero, zero_mul]
        · intro hj; exact absurd (mem_univ j₀) hj
    _ = ∑ y : ι₁, (∑ x : ι₁, Φ.kraus j i₁' x * ρ x y) * star (Φ.kraus j i₂' y) := by
        refine sum_congr rfl fun y _ => ?_
        rw [hUcol (i₂', j) y]
        congr 1
        refine sum_congr rfl fun x _ => ?_
        rw [hUcol (i₁', j) x]

end Stinespring

/-! ### Purification of density matrices and CPTP-channel provers -/

section PurifyChannelProver

variable {m : ℕ} {VReg MReg PReg : Type*}
  [Fintype VReg] [DecidableEq VReg] [Fintype MReg] [DecidableEq MReg]
  [Fintype PReg] [DecidableEq PReg]

/-- Canonical purification of a density matrix `ρ` on `ℂ^ι` into a unit vector on `ℂ^{ι × ι}`
whose right partial trace recovers `ρ`, built from the positive square root `√ρ`. -/
private theorem exists_purification {ι : Type*} [Fintype ι]
    {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) :
    ∃ ψ : EuclideanSpace ℂ (ι × ι), ‖ψ‖ = 1 ∧ partialTraceRight (pureState ψ) = ρ := by
  classical
  let S : Matrix ι ι ℂ := CFC.sqrt ρ
  have hS_mul : S * S = ρ :=
    CFC.sqrt_mul_sqrt_self ρ (Matrix.nonneg_iff_posSemidef.mpr hρ.posSemidef)
  have hS_herm : Sᴴ = S := (CFC.sqrt_nonneg ρ).isSelfAdjoint.star_eq
  let ψ : EuclideanSpace ℂ (ι × ι) := WithLp.toLp 2 fun p => S p.fst p.snd
  have hptr : partialTraceRight (pureState ψ) = ρ := by
    ext i j
    simp only [partialTraceRight_apply, pureState_apply, ψ]
    calc ∑ k : ι, S i k * star (S j k)
        = ∑ k : ι, S i k * Sᴴ k j := rfl
      _ = (S * Sᴴ) i j := by rw [Matrix.mul_apply]
      _ = (S * S) i j := by rw [hS_herm]
      _ = ρ i j := by rw [hS_mul]
  have hnorm_sq : ‖ψ‖ ^ 2 = 1 := by
    have htr : ((‖ψ‖ ^ 2 : ℝ) : ℂ) = 1 := by
      rw [← trace_pureState, ← trace_partialTraceRight, hptr, hρ.trace_eq_one]
    exact_mod_cast htr
  have hnorm : ‖ψ‖ = 1 := by
    have h1 : ‖ψ‖ ^ 2 = (1 : ℝ) ^ 2 := by simpa only [one_pow] using hnorm_sq
    exact (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).mp h1
  exact ⟨ψ, hnorm, hptr⟩

/-- Reduced density matrix on `(VReg × MReg) × PReg` obtained by tracing out an environment
register `Env` from a pure state on `(VReg × MReg) × (PReg × Env)`. -/
private noncomputable def reducedSystemDensity {Env : Type*} [Fintype Env]
    (ψ : EuclideanSpace ℂ ((VReg × MReg) × (PReg × Env))) :
    Matrix ((VReg × MReg) × PReg) ((VReg × MReg) × PReg) ℂ :=
  partialTraceRight (pureState (reindexVec (Equiv.prodAssoc (VReg × MReg) PReg Env).symm ψ))

omit [DecidableEq VReg] [DecidableEq MReg] [DecidableEq PReg] in
private theorem reducedSystemDensity_apply {Env : Type*} [Fintype Env]
    (ψ : EuclideanSpace ℂ ((VReg × MReg) × (PReg × Env)))
    (x y : (VReg × MReg) × PReg) :
    reducedSystemDensity ψ x y =
      ∑ env : Env, ψ.ofLp (x.fst, (x.snd, env)) * star (ψ.ofLp (y.fst, (y.snd, env))) := by
  simp only [reducedSystemDensity, partialTraceRight_apply, pureState_apply, reindexVec_apply,
    Equiv.symm_symm, Equiv.prodAssoc_apply]

private theorem acceptProbVec_eq_acceptProbDensity_reduced {Env : Type*} [Fintype Env]
    (acc : Finset VReg)
    (ψ : EuclideanSpace ℂ ((VReg × MReg) × (PReg × Env))) :
    acceptProbVec acc ψ = acceptProbDensity acc (reducedSystemDensity ψ) := by
  classical
  have hptr : partialTraceRight (reducedSystemDensity ψ) = partialTraceRight (pureState ψ) := by
    ext vm₁ vm₂
    simp only [partialTraceRight_apply, reducedSystemDensity_apply, pureState_apply,
      Fintype.sum_prod_type]
  have h1 : acceptProbDensity acc (reducedSystemDensity ψ) =
      acceptProbDensity acc (pureState ψ) := by
    rw [acceptProbDensity_eq_partialTrace, acceptProbDensity_eq_partialTrace, hptr]
  rw [h1, acceptProbDensity_pureState]

private theorem reducedSystemDensity_unitaryLeft {Env : Type*} [Fintype Env] [DecidableEq Env]
    (U : unitaryGroup (VReg × MReg) ℂ)
    (ψ : EuclideanSpace ℂ ((VReg × MReg) × (PReg × Env))) :
    reducedSystemDensity (unitaryEquiv (unitaryLeft (τ := PReg × Env) U) ψ) =
      (unitaryLeft (τ := PReg) U : Matrix _ _ ℂ) * reducedSystemDensity ψ *
        (unitaryLeft (τ := PReg) U : Matrix _ _ ℂ)ᴴ := by
  have hU_apply (vm : VReg × MReg) (p : PReg) (env : Env) :
      (unitaryEquiv (unitaryLeft (τ := PReg × Env) U) ψ).ofLp (vm, (p, env)) =
        ∑ vm' : VReg × MReg, (U : Matrix _ _ ℂ) vm vm' * ψ.ofLp (vm', (p, env)) := by
    simp only [unitaryEquiv_apply, unitaryLeft, kronUnitary_coe, OneMemClass.coe_one,
      Matrix.mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply,
      mul_ite, mul_one, mul_zero, ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]
  have hmul_rhs (vm₁ vm₂ : VReg × MReg) (p₁ p₂ : PReg) :
      ((unitaryLeft (τ := PReg) U : Matrix ((VReg × MReg) × PReg) ((VReg × MReg) × PReg) ℂ) *
        reducedSystemDensity ψ *
        (unitaryLeft (τ := PReg) U : Matrix ((VReg × MReg) × PReg) ((VReg × MReg) × PReg) ℂ)ᴴ)
          (vm₁, p₁) (vm₂, p₂) =
      ∑ vm₂' : VReg × MReg,
        (∑ vm₁' : VReg × MReg,
          (U : Matrix _ _ ℂ) vm₁ vm₁' * reducedSystemDensity ψ (vm₁', p₁) (vm₂', p₂)) *
        star ((U : Matrix _ _ ℂ) vm₂ vm₂') := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    refine sum_congr rfl fun vm₂' _ => ?_
    rw [Finset.sum_eq_single p₂]
    · simp only [unitaryLeft, kronUnitary_coe, OneMemClass.coe_one, kroneckerMap_apply,
        Matrix.one_apply_eq, conjTranspose_apply, mul_one]
      congr 1
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      refine sum_congr rfl fun vm₁' _ => ?_
      rw [Finset.sum_eq_single p₁]
      · simp only [kroneckerMap_apply, Matrix.one_apply_eq, mul_one]
      · intro p' _ hp'
        simp only [kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hp'), mul_zero, zero_mul]
      · intro h; exact absurd (mem_univ p₁) h
    · intro p' _ hp'
      simp only [unitaryLeft, kronUnitary_coe, OneMemClass.coe_one, conjTranspose_apply,
        kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hp'), mul_zero, star_zero]
    · intro h; exact absurd (mem_univ p₂) h
  ext ⟨vm₁, p₁⟩ ⟨vm₂, p₂⟩
  rw [reducedSystemDensity_apply, hmul_rhs]
  simp_rw [hU_apply, reducedSystemDensity_apply]
  calc ∑ env : Env,
        (∑ vm₁' : VReg × MReg, (U : Matrix _ _ ℂ) vm₁ vm₁' * ψ.ofLp (vm₁', (p₁, env))) *
        star (∑ vm₂' : VReg × MReg, (U : Matrix _ _ ℂ) vm₂ vm₂' * ψ.ofLp (vm₂', (p₂, env)))
      = ∑ env : Env, ∑ vm₂' : VReg × MReg, ∑ vm₁' : VReg × MReg,
          (U : Matrix _ _ ℂ) vm₁ vm₁' *
            (ψ.ofLp (vm₁', (p₁, env)) * star (ψ.ofLp (vm₂', (p₂, env)))) *
            star ((U : Matrix _ _ ℂ) vm₂ vm₂') := by
        refine sum_congr rfl fun env _ => ?_
        simp only [star_sum, star_mul', sum_mul, mul_sum]
        refine sum_congr rfl fun vm₂' _ => sum_congr rfl fun vm₁' _ => by ring
    _ = ∑ vm₂' : VReg × MReg, ∑ vm₁' : VReg × MReg, ∑ env : Env,
          (U : Matrix _ _ ℂ) vm₁ vm₁' *
            (ψ.ofLp (vm₁', (p₁, env)) * star (ψ.ofLp (vm₂', (p₂, env)))) *
            star ((U : Matrix _ _ ℂ) vm₂ vm₂') := by
        rw [Finset.sum_comm]
        exact sum_congr rfl fun vm₂' _ => Finset.sum_comm
    _ = ∑ vm₂' : VReg × MReg,
          (∑ vm₁' : VReg × MReg,
            (U : Matrix _ _ ℂ) vm₁ vm₁' *
              ∑ env : Env, ψ.ofLp (vm₁', (p₁, env)) * star (ψ.ofLp (vm₂', (p₂, env)))) *
            star ((U : Matrix _ _ ℂ) vm₂ vm₂') := by
        refine sum_congr rfl fun vm₂' _ => ?_
        rw [Finset.sum_mul]
        refine sum_congr rfl fun vm₁' _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]

/-- Split a dependent tuple `g : (s : α) → β s` into its value at `t` and its restriction to
`{s // s ≠ t}`. -/
private def piSplitEquiv {α : Type*} [DecidableEq α] (β : α → Type*) (t : α) :
    β t × ((s : {s : α // s ≠ t}) → β s.val) ≃ ((s : α) → β s) where
  toFun p s := if hs : s = t then hs ▸ p.fst else p.snd ⟨s, hs⟩
  invFun g := (g t, fun s => g s.val)
  left_inv p := by
    rcases p with ⟨a, rest⟩
    apply Prod.ext
    · simp only [↓reduceDIte]
    · funext s
      simp only [s.property, ↓reduceDIte]
  right_inv g := by
    funext s
    by_cases hs : s = t
    · subst hs
      simp only [↓reduceDIte]
    · simp only [hs, ↓reduceDIte]

/-- Ancilla tuple storing the Stinespring environment register for every prover turn. -/
private abbrev PurifyTurnAnc {V : QIPVerifier m VReg MReg} (P : ChannelProver V PReg) : Type :=
  (t : Fin (m / 2)) → Fin (P.turn t).krausCount

/-- Combined purification environment: initial-state purification ancilla paired with turn
ancillas. -/
private abbrev PurifyEnv (V : QIPVerifier m VReg MReg) (P : ChannelProver V PReg) :=
  (MReg × PReg) × PurifyTurnAnc P

/-- All-zero reference state of the turn ancilla registers. -/
private def purifyTurnZero {V : QIPVerifier m VReg MReg} (P : ChannelProver V PReg) :
    PurifyTurnAnc P :=
  have : Nonempty (MReg × PReg) := ⟨(V.m0, P.p0)⟩
  fun t => ⟨0, (P.turn t).krausCount_pos⟩

/-- Equivalence isolating `(MReg × PReg) × Fin (P.turn t).krausCount` inside
`MReg × (PReg × PurifyEnv V P)`. -/
private def purifyTurnEquiv {V : QIPVerifier m VReg MReg} (P : ChannelProver V PReg)
    (t : Fin (m / 2)) :
    (((MReg × PReg) × Fin (P.turn t).krausCount) ×
      ((MReg × PReg) × ((s : {s : Fin (m / 2) // s ≠ t}) → Fin (P.turn s.val).krausCount))) ≃
    (MReg × (PReg × PurifyEnv V P)) where
  toFun x :=
    (x.fst.fst.fst, (x.fst.fst.snd, (x.snd.fst,
      piSplitEquiv (fun s : Fin (m / 2) => Fin (P.turn s).krausCount) t
        (x.fst.snd, x.snd.snd))))
  invFun y :=
    (((y.fst, y.snd.fst), y.snd.snd.snd t),
      (y.snd.snd.fst, fun s => y.snd.snd.snd s.val))
  left_inv x := by
    rcases x with ⟨⟨⟨m₁, p⟩, a⟩, ⟨eInit, rest⟩⟩
    refine Prod.ext (Prod.ext rfl ?_) (Prod.ext rfl ?_)
    · simp only [piSplitEquiv, Equiv.coe_fn_mk, ↓reduceDIte]
    · funext s
      simp only [piSplitEquiv, Equiv.coe_fn_mk, s.property, ↓reduceDIte]
  right_inv y := by
    rcases y with ⟨m₁, p, eInit, g⟩
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_))
    exact (piSplitEquiv (fun s : Fin (m / 2) => Fin (P.turn s).krausCount) t).right_inv g

/-- Fresh-ancilla support condition: turn ancillas `s ≥ k` are still in `|0⟩`. -/
private def FreshAnc {V : QIPVerifier m VReg MReg} (P : ChannelProver V PReg) (k : ℕ)
    (ψ : EuclideanSpace ℂ ((VReg × MReg) × (PReg × PurifyEnv V P))) : Prop :=
  ∀ (vm : VReg × MReg) (p : PReg) (eInit : MReg × PReg) (g : PurifyTurnAnc P),
    (∃ s : Fin (m / 2), k ≤ s.val ∧ g s ≠ purifyTurnZero P s) →
      ψ.ofLp (vm, (p, (eInit, g))) = 0

private theorem freshAnc_unitaryLeft {V : QIPVerifier m VReg MReg} (P : ChannelProver V PReg)
    (k : ℕ) (U : unitaryGroup (VReg × MReg) ℂ)
    {ψ : EuclideanSpace ℂ ((VReg × MReg) × (PReg × PurifyEnv V P))}
    (hF : FreshAnc P k ψ) :
    FreshAnc P k (unitaryEquiv (unitaryLeft (τ := PReg × PurifyEnv V P) U) ψ) := by
  intro vm p eInit g hne
  simp only [unitaryEquiv_apply, unitaryLeft, kronUnitary_coe, OneMemClass.coe_one,
    Matrix.mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply,
    mul_ite, mul_one, mul_zero, ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]
  exact Finset.sum_eq_zero fun v' _ => Finset.sum_eq_zero fun m' _ => by
    rw [hF (v', m') p eInit g hne, mul_zero]

/-- Initial purified prover state embedding `ψInit` with fresh turn ancillas. -/
private noncomputable def purifyInitState {V : QIPVerifier m VReg MReg} (P : ChannelProver V PReg)
    (ψInit : EuclideanSpace ℂ ((MReg × PReg) × (MReg × PReg))) :
    EuclideanSpace ℂ (MReg × (PReg × PurifyEnv V P)) :=
  WithLp.toLp 2 fun x =>
    if x.snd.snd.snd = purifyTurnZero P then ψInit.ofLp ((x.fst, x.snd.fst), x.snd.snd.fst) else 0

private theorem norm_purifyInitState {V : QIPVerifier m VReg MReg} (P : ChannelProver V PReg)
    {ψInit : EuclideanSpace ℂ ((MReg × PReg) × (MReg × PReg))} (hnorm : ‖ψInit‖ = 1) :
    ‖purifyInitState P ψInit‖ = 1 := by
  have hsq : ‖purifyInitState P ψInit‖ ^ 2 = ‖ψInit‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    calc (∑ x : MReg × (PReg × PurifyEnv V P), ‖(purifyInitState P ψInit).ofLp x‖ ^ 2)
        = ∑ m₁ : MReg, ∑ p : PReg, ∑ eInit : MReg × PReg, ∑ g : PurifyTurnAnc P,
            ‖if g = purifyTurnZero P then ψInit.ofLp ((m₁, p), eInit) else 0‖ ^ 2 := by
          rw [Fintype.sum_prod_type]
          refine sum_congr rfl fun m₁ _ => ?_
          rw [Fintype.sum_prod_type]
          refine sum_congr rfl fun p _ => Fintype.sum_prod_type _
      _ = ∑ m₁ : MReg, ∑ p : PReg, ∑ eInit : MReg × PReg, ‖ψInit.ofLp ((m₁, p), eInit)‖ ^ 2 := by
          refine sum_congr rfl fun m₁ _ => sum_congr rfl fun p _ =>
            sum_congr rfl fun eInit _ => ?_
          rw [Finset.sum_eq_single (purifyTurnZero P)]
          · simp only [↓reduceIte]
          · intro g _ hg
            simp only [hg, ↓reduceIte, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
              zero_pow]
          · exact fun h => absurd (mem_univ _) h
      _ = ∑ x : (MReg × PReg) × (MReg × PReg), ‖ψInit.ofLp x‖ ^ 2 := by
          rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  rw [hnorm, one_pow] at hsq
  exact (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).mp
    (by simpa only [one_pow] using hsq)

/-- Explicit coordinate formula for a Stinespring-dilated prover turn acting on a `FreshAnc P t`
state. -/
private theorem stinespringTurn_apply {V : QIPVerifier m VReg MReg} (P : ChannelProver V PReg)
    (t : Fin (m / 2))
    (U : unitaryGroup ((MReg × PReg) × Fin (P.turn t).krausCount) ℂ)
    (hU : ∀ (p : (MReg × PReg) × Fin (P.turn t).krausCount) (x : MReg × PReg),
      (U : Matrix _ _ ℂ) p (x, purifyTurnZero P t) = (P.turn t).kraus p.snd p.fst x)
    {ψ : EuclideanSpace ℂ ((VReg × MReg) × (PReg × PurifyEnv V P))} (hF : FreshAnc P t.val ψ)
    (v : VReg) (m₁ : MReg) (p : PReg) (eInit : MReg × PReg) (g : PurifyTurnAnc P) :
    (unitaryEquiv
        (unitaryRight (ι := VReg) (reindexUnitary (purifyTurnEquiv P t) (kronUnitary U 1))) ψ).ofLp
        ((v, m₁), (p, (eInit, g))) =
      ∑ m' : MReg, ∑ p' : PReg,
        (P.turn t).kraus (g t) (m₁, p) (m', p') *
          ψ.ofLp ((v, m'), (p', (eInit,
            piSplitEquiv (fun s : Fin (m / 2) => Fin (P.turn s).krausCount) t
              (purifyTurnZero P t, fun s => g s.val)))) := by
  let eSplit := piSplitEquiv (fun s : Fin (m / 2) => Fin (P.turn s).krausCount) t
  let rest : (s : {s : Fin (m / 2) // s ≠ t}) → Fin (P.turn s.val).krausCount := fun s => g s.val
  have hstep0 :
      (unitaryEquiv
        (unitaryRight (ι := VReg) (reindexUnitary (purifyTurnEquiv P t) (kronUnitary U 1))) ψ).ofLp
          ((v, m₁), (p, (eInit, g))) =
      ∑ m' : MReg, ∑ p' : PReg, ∑ eInit' : MReg × PReg, ∑ g' : PurifyTurnAnc P,
        ((U : Matrix _ _ ℂ) ((m₁, p), g t) ((m', p'), g' t) *
          if (eInit, rest) = (eInit', fun (s : {s : Fin (m / 2) // s ≠ t}) => g' s.val)
            then (1 : ℂ) else 0) *
        ψ.ofLp ((v, m'), (p', (eInit', g'))) := by
    conv_lhs =>
      simp only [unitaryEquiv_apply, unitaryRight, reindexUnitary_coe, kronUnitary_coe,
        OneMemClass.coe_one, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, submatrix_apply,
        kroneckerMap_apply, Matrix.one_apply, Equiv.symm_symm, Equiv.prodAssoc_apply,
        purifyTurnEquiv, Equiv.coe_fn_symm_mk, ite_mul, one_mul, zero_mul, sum_ite_irrel,
        sum_const_zero, sum_ite_eq, mem_univ, ite_true]
    refine sum_congr rfl fun m' _ => sum_congr rfl fun p' _ => ?_
    conv_rhs => rw [Fintype.sum_prod_type]
  rw [hstep0]
  refine sum_congr rfl fun m' _ => sum_congr rfl fun p' _ => ?_
  rw [Finset.sum_eq_single eInit]
  · rw [← eSplit.sum_comp, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single (purifyTurnZero P t)]
    · rw [Finset.sum_eq_single rest]
      · have ha : eSplit (purifyTurnZero P t, rest) t = purifyTurnZero P t :=
          congrArg Prod.fst (eSplit.left_inv _)
        have hrest : (fun s : {s : Fin (m / 2) // s ≠ t} =>
            eSplit (purifyTurnZero P t, rest) s.val) = rest :=
          congrArg Prod.snd (eSplit.left_inv _)
        rw [ha, hrest, hU ((m₁, p), g t) (m', p')]
        simp only [↓reduceIte, mul_one]
        rfl
      · intro rest' _ hrest'
        have hrest : (fun s : {s : Fin (m / 2) // s ≠ t} =>
            eSplit (purifyTurnZero P t, rest') s.val) = rest' :=
          congrArg Prod.snd (eSplit.left_inv _)
        have hne : (eInit, rest) ≠ (eInit, rest') := fun h => hrest' (congrArg Prod.snd h).symm
        rw [hrest]
        simp only [hne, ↓reduceIte, mul_zero, zero_mul]
      · exact fun h => absurd (mem_univ _) h
    · intro a _ ha
      refine Finset.sum_eq_zero fun rest' _ => ?_
      have hzero : ψ.ofLp ((v, m'), (p', (eInit, eSplit (a, rest')))) = 0 := by
        apply hF (v, m') p' eInit (eSplit (a, rest'))
        refine ⟨t, le_rfl, ?_⟩
        simpa only [eSplit, piSplitEquiv, Equiv.coe_fn_mk, ↓reduceDIte] using ha
      rw [hzero, mul_zero]
    · exact fun h => absurd (mem_univ _) h
  · intro eInit' _ heInit'
    refine Finset.sum_eq_zero fun g' _ => ?_
    have hne : (eInit, rest) ≠ (eInit', fun (s : {s : Fin (m / 2) // s ≠ t}) => g' s.val) :=
      fun h => heInit' (congrArg Prod.fst h).symm
    simp only [hne, ↓reduceIte, mul_zero, zero_mul]
  · exact fun h => absurd (mem_univ _) h

/-- Initial purified state has fresh ancillas and reproduces `P.initMatrix` after tracing out the
environment. -/
private theorem freshAnc_and_reduced_purifyInit {V : QIPVerifier m VReg MReg}
    (P : ChannelProver V PReg)
    {ψInit : EuclideanSpace ℂ ((MReg × PReg) × (MReg × PReg))}
    (hψInit_norm : ‖ψInit‖ = 1) (hψInit_ptr : partialTraceRight (pureState ψInit) = P.initDensity)
    (turnU : Fin (m / 2) → unitaryGroup (MReg × (PReg × PurifyEnv V P)) ℂ) :
    let P_pur : UnitaryProver V (PReg × PurifyEnv V P) :=
      { p0 := (P.p0, ((V.m0, P.p0), purifyTurnZero P))
        initState := purifyInitState P ψInit
        norm_initState := norm_purifyInitState P hψInit_norm
        turn := turnU }
    FreshAnc P 0 P_pur.initVec ∧ reducedSystemDensity P_pur.initVec = P.initMatrix := by
  intro P_pur
  constructor
  · intro ⟨v, m₁⟩ p eInit g ⟨s, _, hs⟩
    unfold UnitaryProver.initVec
    split_ifs
    · simp only [reindexVec_apply, prodState_apply, Equiv.symm_symm, Equiv.prodAssoc_apply,
        P_pur, purifyInitState]
      have hgne : g ≠ purifyTurnZero P := fun h => hs (congrFun h s)
      simp only [hgne, ↓reduceIte, mul_zero]
    · simp only [ket_apply, P_pur]
      have hne : ((v, m₁), (p, (eInit, g))) ≠
          ((V.v0, V.m0), (P.p0, ((V.m0, P.p0), purifyTurnZero P))) :=
        fun h => hs (congrFun (congrArg (fun x => x.snd.snd.snd) h) s)
      simp only [hne, ↓reduceIte]
  · ext ⟨⟨v₁, m₁⟩, p₁⟩ ⟨⟨v₂, m₂⟩, p₂⟩
    rw [reducedSystemDensity_apply]
    unfold UnitaryProver.initVec ChannelProver.initMatrix
    split_ifs
    · simp only [reindexVec_apply, prodState_apply, Equiv.symm_symm, Equiv.prodAssoc_apply,
        P_pur, purifyInitState, submatrix_apply, kroneckerMap_apply, pureState_apply]
      change (∑ env : PurifyEnv V P,
        (ket V.v0).ofLp v₁ *
          (if env.snd = purifyTurnZero P then ψInit.ofLp ((m₁, p₁), env.fst) else 0) *
        star ((ket V.v0).ofLp v₂ *
          (if env.snd = purifyTurnZero P then ψInit.ofLp ((m₂, p₂), env.fst) else 0))) = _
      rw [Fintype.sum_prod_type]
      have hsum :
          (∑ eInit : MReg × PReg, ∑ g : PurifyTurnAnc P,
            (ket V.v0).ofLp v₁ *
              (if g = purifyTurnZero P then ψInit.ofLp ((m₁, p₁), eInit) else 0) *
            star ((ket V.v0).ofLp v₂ *
              (if g = purifyTurnZero P then ψInit.ofLp ((m₂, p₂), eInit) else 0))) =
          (ket V.v0).ofLp v₁ * star ((ket V.v0).ofLp v₂) *
            ∑ eInit : MReg × PReg,
              ψInit.ofLp ((m₁, p₁), eInit) * star (ψInit.ofLp ((m₂, p₂), eInit)) := by
        rw [Finset.mul_sum]
        refine sum_congr rfl fun eInit _ => ?_
        rw [Finset.sum_eq_single (purifyTurnZero P)]
        · simp only [↓reduceIte, star_mul']
          ring
        · intro g _ hg
          simp only [hg, ↓reduceIte, mul_zero, zero_mul]
        · exact fun h => absurd (mem_univ _) h
      rw [hsum]
      have hptr_ij := congrFun (congrFun hψInit_ptr (m₁, p₁)) (m₂, p₂)
      simp only [partialTraceRight_apply, pureState_apply] at hptr_ij
      rw [hptr_ij]
    · simp only [ket_apply, pureState_apply, P_pur]
      rw [Finset.sum_eq_single ((V.m0, P.p0), purifyTurnZero P)]
      · have hiff (v : VReg) (m₁ : MReg) (p : PReg) :
            (((v, m₁), (p, ((V.m0, P.p0), purifyTurnZero P))) =
              ((V.v0, V.m0), (P.p0, ((V.m0, P.p0), purifyTurnZero P)))) ↔
            (((v, m₁), p) = ((V.v0, V.m0), P.p0)) := by
          simp only [Prod.mk.injEq, and_true]
        simp only [hiff]
      · intro env _ henv
        have hne : ((v₁, m₁), (p₁, env)) ≠
            ((V.v0, V.m0), (P.p0, ((V.m0, P.p0), purifyTurnZero P))) :=
          fun h => henv (congrArg (fun x => x.snd.snd) h)
        simp only [hne, ↓reduceIte, zero_mul]
      · exact fun h => absurd (mem_univ _) h

/-- Rearrangement of the environment sum for one Kraus operator acting on a purified pure state. -/
private theorem sum_kraus_env_rearrange {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (K₁ K₂ : α → ℂ) (a₁ a₂ : α → β → γ → ℂ) :
    (∑ e : β, ∑ r : γ, (∑ x : α, K₁ x * a₁ x e r) * star (∑ y : α, K₂ y * a₂ y e r)) =
      ∑ y : α, (∑ x : α, K₁ x * (∑ e : β, ∑ r : γ, a₁ x e r * star (a₂ y e r))) * star (K₂ y) := by
  let term (y x : α) (er : β × γ) : ℂ :=
    K₁ x * a₁ x er.fst er.snd * (star (a₂ y er.fst er.snd) * star (K₂ y))
  have hlhs :
      (∑ e : β, ∑ r : γ, (∑ x : α, K₁ x * a₁ x e r) * star (∑ y : α, K₂ y * a₂ y e r)) =
      ∑ er : β × γ, ∑ xy : α × α, term xy.fst xy.snd er := by
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun e _ => sum_congr rfl fun r _ => ?_
    rw [Fintype.sum_prod_type]
    simp only [star_sum, star_mul', sum_mul, mul_sum]
    refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => by
      simp only [term]
      ring
  have hrhs :
      (∑ y : α, (∑ x : α, K₁ x * (∑ e : β, ∑ r : γ, a₁ x e r * star (a₂ y e r))) * star (K₂ y)) =
      ∑ xy : α × α, ∑ er : β × γ, term xy.fst xy.snd er := by
    symm
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun y _ => ?_
    rw [Finset.sum_mul]
    refine sum_congr rfl fun x _ => ?_
    rw [Fintype.sum_prod_type, Finset.mul_sum, Finset.sum_mul]
    refine sum_congr rfl fun e _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine sum_congr rfl fun r _ => by
      simp only [term]
      ring
  rw [hlhs, hrhs, Finset.sum_comm]

/-- A Stinespring-dilated prover turn advances `FreshAnc` from `t` to `t + 1` and induces the
lifted CPTP channel `P.turn t` on the reduced density matrix. -/
private theorem reducedSystemDensity_stinespringTurn {V : QIPVerifier m VReg MReg}
    (P : ChannelProver V PReg) (t : Fin (m / 2))
    (U : unitaryGroup ((MReg × PReg) × Fin (P.turn t).krausCount) ℂ)
    (hU : ∀ (p : (MReg × PReg) × Fin (P.turn t).krausCount) (x : MReg × PReg),
      (U : Matrix _ _ ℂ) p (x, purifyTurnZero P t) = (P.turn t).kraus p.snd p.fst x)
    {ψ : EuclideanSpace ℂ ((VReg × MReg) × (PReg × PurifyEnv V P))} (hF : FreshAnc P t.val ψ) :
    let ψ' := unitaryEquiv
      (unitaryRight (ι := VReg) (reindexUnitary (purifyTurnEquiv P t) (kronUnitary U 1))) ψ
    FreshAnc P (t.val + 1) ψ' ∧
      reducedSystemDensity ψ' =
        (CPTPChannel.liftRight VReg MReg PReg (P.turn t)).apply (reducedSystemDensity ψ) := by
  intro ψ'
  let eSplit := piSplitEquiv (fun s : Fin (m / 2) => Fin (P.turn s).krausCount) t
  let Rest := (s : {s : Fin (m / 2) // s ≠ t}) → Fin (P.turn s.val).krausCount
  constructor
  · intro ⟨v, m₁⟩ p eInit g ⟨s, hs_ge, hs_ne⟩
    rw [stinespringTurn_apply P t U hU hF v m₁ p eInit g]
    refine Finset.sum_eq_zero fun m' _ => Finset.sum_eq_zero fun p' _ => ?_
    have hst : s ≠ t := fun h => by
      have hv : s.val = t.val := congrArg Fin.val h
      omega
    have hzero : ψ.ofLp ((v, m'), (p', (eInit, eSplit (purifyTurnZero P t, fun s' => g s'.val)))) =
        0 := by
      apply hF (v, m') p' eInit _
      refine ⟨s, Nat.le_of_succ_le hs_ge, ?_⟩
      simpa only [eSplit, piSplitEquiv, Equiv.coe_fn_mk, hst, ↓reduceDIte] using hs_ne
    rw [hzero, mul_zero]
  · ext ⟨⟨v₁, m₁⟩, p₁⟩ ⟨⟨v₂, m₂⟩, p₂⟩
    rw [reducedSystemDensity_apply]
    change (∑ env : PurifyEnv V P,
      ψ'.ofLp ((v₁, m₁), (p₁, env)) * star (ψ'.ofLp ((v₂, m₂), (p₂, env)))) = _
    rw [Fintype.sum_prod_type]
    have hinner_eq (mp₁ mp₂ : MReg × PReg) :
        (∑ eInit : MReg × PReg, ∑ rest : Rest,
          ψ.ofLp ((v₁, mp₁.fst), (mp₁.snd, (eInit, eSplit (purifyTurnZero P t, rest)))) *
            star (ψ.ofLp ((v₂, mp₂.fst), (mp₂.snd, (eInit, eSplit (purifyTurnZero P t, rest)))))) =
        reducedSystemDensity ψ ((v₁, mp₁.fst), mp₁.snd) ((v₂, mp₂.fst), mp₂.snd) := by
      rw [reducedSystemDensity_apply]
      change _ = ∑ env : PurifyEnv V P,
        ψ.ofLp ((v₁, mp₁.fst), (mp₁.snd, env)) * star (ψ.ofLp ((v₂, mp₂.fst), (mp₂.snd, env)))
      conv_rhs => rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun eInit _ => ?_
      rw [← eSplit.sum_comp, Fintype.sum_prod_type]
      symm
      rw [Finset.sum_eq_single (purifyTurnZero P t)]
      · intro j' _ hj'
        refine Finset.sum_eq_zero fun rest _ => ?_
        have hzero : ψ.ofLp ((v₁, mp₁.fst), (mp₁.snd, (eInit, eSplit (j', rest)))) = 0 := by
          apply hF (v₁, mp₁.fst) mp₁.snd eInit (eSplit (j', rest))
          refine ⟨t, le_rfl, ?_⟩
          simpa only [eSplit, piSplitEquiv, Equiv.coe_fn_mk, ↓reduceDIte] using hj'
        rw [hzero, zero_mul]
      · exact fun h => absurd (mem_univ _) h
    have hlhs :
        (∑ eInit : MReg × PReg, ∑ g : PurifyTurnAnc P,
          ψ'.ofLp ((v₁, m₁), (p₁, (eInit, g))) * star (ψ'.ofLp ((v₂, m₂), (p₂, (eInit, g))))) =
        ∑ j : Fin (P.turn t).krausCount, ∑ mp₂ : MReg × PReg,
          (∑ mp₁ : MReg × PReg, (P.turn t).kraus j (m₁, p₁) mp₁ *
            reducedSystemDensity ψ ((v₁, mp₁.fst), mp₁.snd) ((v₂, mp₂.fst), mp₂.snd)) *
          star ((P.turn t).kraus j (m₂, p₂) mp₂) := by
      have hre :
          (∑ eInit : MReg × PReg, ∑ g : PurifyTurnAnc P,
            ψ'.ofLp ((v₁, m₁), (p₁, (eInit, g))) * star (ψ'.ofLp ((v₂, m₂), (p₂, (eInit, g))))) =
          ∑ j : Fin (P.turn t).krausCount, ∑ eInit : MReg × PReg, ∑ rest : Rest,
            (∑ mp₁ : MReg × PReg, (P.turn t).kraus j (m₁, p₁) mp₁ *
              ψ.ofLp ((v₁, mp₁.fst), (mp₁.snd, (eInit, eSplit (purifyTurnZero P t, rest))))) *
            star (∑ mp₂ : MReg × PReg, (P.turn t).kraus j (m₂, p₂) mp₂ *
              ψ.ofLp ((v₂, mp₂.fst), (mp₂.snd, (eInit, eSplit (purifyTurnZero P t, rest))))) := by
        calc _ = ∑ eInit : MReg × PReg, ∑ j : Fin (P.turn t).krausCount, ∑ rest : Rest,
              (∑ mp₁ : MReg × PReg, (P.turn t).kraus j (m₁, p₁) mp₁ *
                ψ.ofLp ((v₁, mp₁.fst), (mp₁.snd, (eInit, eSplit (purifyTurnZero P t, rest))))) *
              star (∑ mp₂ : MReg × PReg, (P.turn t).kraus j (m₂, p₂) mp₂ *
                ψ.ofLp ((v₂, mp₂.fst), (mp₂.snd, (eInit, eSplit (purifyTurnZero P t, rest))))) := by
              refine sum_congr rfl fun eInit _ => ?_
              rw [← eSplit.sum_comp, Fintype.sum_prod_type]
              refine sum_congr rfl fun j _ => sum_congr rfl fun rest _ => ?_
              rw [stinespringTurn_apply P t U hU hF v₁ m₁ p₁ eInit (eSplit (j, rest)),
                stinespringTurn_apply P t U hU hF v₂ m₂ p₂ eInit (eSplit (j, rest))]
              have hgt : eSplit (j, rest) t = j := congrArg Prod.fst (eSplit.left_inv (j, rest))
              have hrest : (fun s : {s : Fin (m / 2) // s ≠ t} => eSplit (j, rest) s.val) = rest :=
                congrArg Prod.snd (eSplit.left_inv (j, rest))
              rw [hgt, hrest]
              conv_rhs => rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
          _ = _ := Finset.sum_comm
      rw [hre]
      refine sum_congr rfl fun j _ => ?_
      rw [sum_kraus_env_rearrange]
      refine sum_congr rfl fun mp₂ _ => ?_
      congr 1
      refine sum_congr rfl fun mp₁ _ => by rw [hinner_eq mp₁ mp₂]
    rw [hlhs]
    conv_rhs =>
      simp only [CPTPChannel.apply, CPTPChannel.liftRight, CPTPChannel.reindex,
        CPTPChannel.tensorIdLeft, Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_prod_type,
        submatrix_apply, Equiv.symm_symm, Equiv.prodAssoc_apply, kroneckerMap_apply,
        Matrix.one_apply, conjTranspose_apply, ite_mul, one_mul, zero_mul, apply_ite star,
        star_zero, mul_ite, mul_zero, sum_ite_irrel, sum_const_zero, sum_ite_eq, mem_univ,
        ite_true]
    refine sum_congr rfl fun j _ => ?_
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun m₂' _ => sum_congr rfl fun p₂' _ => ?_
    congr 1
    rw [Fintype.sum_prod_type]

/-- **Purification of CPTP-channel provers** ([KitaevWatrous2000], [Watrous2008]): every
general CPTP-channel prover `P` interacting with `V` is simulated with identical acceptance
probability by a finite-dimensional unitary prover `P'`. -/
theorem exists_unitaryProver_of_channelProver
    (V : QIPVerifier m VReg MReg) (P : ChannelProver V PReg) :
    ∃ (PReg' : Type) (_ : Fintype PReg') (_ : DecidableEq PReg') (_ : Nonempty PReg')
      (P' : UnitaryProver V PReg'), P'.acceptProb = P.acceptProb := by
  classical
  have hNonemptyMP : Nonempty (MReg × PReg) := ⟨(V.m0, P.p0)⟩
  obtain ⟨ψInit, hψInit_norm, hψInit_ptr⟩ := exists_purification P.isDensity_init
  have hStine : ∀ t : Fin (m / 2),
      ∃ U : unitaryGroup ((MReg × PReg) × Fin (P.turn t).krausCount) ℂ,
        ∀ (p : (MReg × PReg) × Fin (P.turn t).krausCount) (x : MReg × PReg),
          (U : Matrix _ _ ℂ) p (x, purifyTurnZero P t) = (P.turn t).kraus p.snd p.fst x :=
    fun t => exists_stinespring_unitary (P.turn t)
  choose Uturn hUturn using hStine
  let turnU (t : Fin (m / 2)) : unitaryGroup (MReg × (PReg × PurifyEnv V P)) ℂ :=
    reindexUnitary (purifyTurnEquiv P t) (kronUnitary (Uturn t) 1)
  let P_pur : UnitaryProver V (PReg × PurifyEnv V P) :=
    { p0 := (P.p0, ((V.m0, P.p0), purifyTurnZero P))
      initState := purifyInitState P ψInit
      norm_initState := norm_purifyInitState P hψInit_norm
      turn := turnU }
  have hInv : ∀ (k : ℕ) (hk : k ≤ m / 2),
      FreshAnc P k (P_pur.stateAfter k hk) ∧
        reducedSystemDensity (P_pur.stateAfter k hk) = P.densityAfter k hk := by
    intro k
    induction k with
    | zero =>
      intro hk
      obtain ⟨hFresh0, hRed0⟩ := freshAnc_and_reduced_purifyInit P hψInit_norm hψInit_ptr turnU
      refine ⟨freshAnc_unitaryLeft P 0 _ hFresh0, ?_⟩
      rw [UnitaryProver.stateAfter, ChannelProver.densityAfter, reducedSystemDensity_unitaryLeft,
        hRed0]
    | succ t ih =>
      intro ht
      obtain ⟨hFt, hRedt⟩ := ih (Nat.le_of_succ_le ht)
      let tFin : Fin (m / 2) := ⟨t, ht⟩
      obtain ⟨hFt', hRedt'⟩ := reducedSystemDensity_stinespringTurn P tFin (Uturn tFin)
        (hUturn tFin) hFt
      refine ⟨freshAnc_unitaryLeft P (t + 1) _ hFt', ?_⟩
      rw [UnitaryProver.stateAfter, ChannelProver.densityAfter, reducedSystemDensity_unitaryLeft]
      change (unitaryLeft (τ := PReg) (V.step ⟨t + 1, Nat.lt_succ_of_le ht⟩) : Matrix _ _ ℂ) *
          reducedSystemDensity (unitaryEquiv (unitaryRight (ι := VReg) (turnU tFin))
            (P_pur.stateAfter t (Nat.le_of_succ_le ht))) *
          (unitaryLeft (τ := PReg) (V.step ⟨t + 1, Nat.lt_succ_of_le ht⟩) : Matrix _ _ ℂ)ᴴ = _
      rw [hRedt', hRedt]
  have hFinal : P_pur.acceptProb = P.acceptProb := by
    unfold UnitaryProver.acceptProb UnitaryProver.finalState
      ChannelProver.acceptProb ChannelProver.finalDensity
    rw [acceptProbVec_eq_acceptProbDensity_reduced, (hInv (m / 2) le_rfl).right]
  let e : (PReg × PurifyEnv V P) ≃ Fin (Fintype.card (PReg × PurifyEnv V P)) :=
    Fintype.equivFin (PReg × PurifyEnv V P)
  have hNonemptyFin : Nonempty (Fin (Fintype.card (PReg × PurifyEnv V P))) :=
    ⟨e (P.p0, ((V.m0, P.p0), purifyTurnZero P))⟩
  exact ⟨Fin (Fintype.card (PReg × PurifyEnv V P)), inferInstance, inferInstance, hNonemptyFin,
    P_pur.reindex e, (P_pur.acceptProb_reindex e).trans hFinal⟩

end PurifyChannelProver

/-! ### Dimension bound on unitary prover private registers -/

section BoundedWorkspace

variable {m : ℕ} {VReg MReg PReg : Type*}
  [Fintype VReg] [DecidableEq VReg] [Fintype MReg] [DecidableEq MReg]
  [Fintype PReg] [DecidableEq PReg]

/-- Explicit upper bound on the prover private register dimension needed to simulate any unitary
prover interacting with `V`: one dimension for `|p0⟩` plus one slice per verifier-message basis
state across the initial state and every intermediate verifier/prover step. -/
@[expose] def boundedProverDim (_V : QIPVerifier m VReg MReg) : ℕ :=
  2 * (m / 2 + 1) * Fintype.card VReg * Fintype.card MReg + 1

/-- Prover-register slice of a joint state `ψ` on `(VReg × MReg) × PReg` at verifier-message
basis index `vm`. -/
private noncomputable def proverSlice (ψ : EuclideanSpace ℂ ((VReg × MReg) × PReg))
    (vm : VReg × MReg) : EuclideanSpace ℂ PReg :=
  WithLp.toLp 2 fun p => ψ.ofLp (vm, p)

private theorem proverSlice_unitaryLeft (U : unitaryGroup (VReg × MReg) ℂ)
    (ψ : EuclideanSpace ℂ ((VReg × MReg) × PReg)) (vm : VReg × MReg) :
    proverSlice (unitaryEquiv (unitaryLeft (τ := PReg) U) ψ) vm =
      ∑ vm' : VReg × MReg, (U : Matrix _ _ ℂ) vm vm' • proverSlice ψ vm' := by
  ext p
  simp only [proverSlice, unitaryEquiv_apply, unitaryLeft, kronUnitary_coe, OneMemClass.coe_one,
    Matrix.mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply,
    mul_ite, mul_one, mul_zero, ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true,
    WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

omit [DecidableEq MReg] in
private theorem sum_filter_acc_eq {α : Type*} [Fintype α]
    (acc : Finset VReg) (φ : EuclideanSpace ℂ ((VReg × MReg) × α)) :
    (∑ x ∈ univ.filter (fun x : (VReg × MReg) × α => x.fst.fst ∈ acc), ‖φ.ofLp x‖ ^ 2) =
      ∑ v ∈ acc, ∑ m₁ : MReg, ∑ a : α, ‖φ.ofLp ((v, m₁), a)‖ ^ 2 := by
  rw [Finset.sum_filter, Fintype.sum_prod_type, Fintype.sum_prod_type]
  have hstep :
      (∑ v : VReg, ∑ m₁ : MReg, ∑ a : α, if v ∈ acc then ‖φ.ofLp ((v, m₁), a)‖ ^ 2 else 0) =
      ∑ v : VReg, if v ∈ acc then ∑ m₁ : MReg, ∑ a : α, ‖φ.ofLp ((v, m₁), a)‖ ^ 2 else 0 := by
    refine sum_congr rfl fun v _ => ?_
    by_cases hv : v ∈ acc
    · simp only [hv, ↓reduceIte]
    · simp only [hv, ↓reduceIte, Finset.sum_const_zero]
  rw [hstep, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext v
  simp only [mem_filter, mem_univ, true_and]

omit [DecidableEq PReg] in
/-- Any submodule `S ⊆ ℂ^PReg` of dimension `≤ D + 1` containing a unit vector `v0` admits a
linear isometry `J : S →ₗᵢ[ℂ] ℂ^{Fin (D + 1)}` mapping `v0` to `|0⟩`. -/
private theorem exists_isometry_mapping_unit_to_ket0
    (S : Submodule ℂ (EuclideanSpace ℂ PReg)) {D : ℕ}
    (hdS : Module.finrank ℂ S ≤ D + 1)
    {v0 : EuclideanSpace ℂ PReg} (hv0_mem : v0 ∈ S) (hv0_norm : ‖v0‖ = 1) :
    ∃ J : S →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (D + 1)),
      J ⟨v0, hv0_mem⟩ = ket (0 : Fin (D + 1)) ∧
      (∀ u v : S,
        ⟪J u, J v⟫_ℂ = ⟪(u : EuclideanSpace ℂ PReg), (v : EuclideanSpace ℂ PReg)⟫_ℂ) := by
  classical
  let QReg := Fin (D + 1)
  let dS : ℕ := Module.finrank ℂ S
  let b := stdOrthonormalBasis ℂ S
  let J0_fun : S → EuclideanSpace ℂ QReg := fun v =>
    WithLp.toLp 2 fun k : QReg =>
      if hk : k.val < dS then (b.repr v).ofLp ⟨k.val, hk⟩ else 0
  have hJ0_inner : ∀ u v : S,
      ⟪J0_fun u, J0_fun v⟫_ℂ = ⟪(u : EuclideanSpace ℂ PReg), (v : EuclideanSpace ℂ PReg)⟫_ℂ := by
    intro u v
    let emb : Fin dS → QReg := fun k => ⟨k.val, lt_of_lt_of_le k.isLt hdS⟩
    have hemb_inj : Function.Injective emb := fun a b hab =>
      Fin.ext (congrArg (Fin.val : QReg → ℕ) hab)
    have hsum : ⟪J0_fun u, J0_fun v⟫_ℂ = ⟪b.repr u, b.repr v⟫_ℂ := by
      rw [PiLp.inner_apply, PiLp.inner_apply]
      simp only [J0_fun]
      have hsub :
          (∑ k : QReg,
            ⟪if hk : k.val < dS then (b.repr u).ofLp ⟨k.val, hk⟩ else 0,
              if hk : k.val < dS then (b.repr v).ofLp ⟨k.val, hk⟩ else 0⟫_ℂ) =
          ∑ k ∈ Finset.univ.image emb,
            ⟪if hk : k.val < dS then (b.repr u).ofLp ⟨k.val, hk⟩ else 0,
              if hk : k.val < dS then (b.repr v).ofLp ⟨k.val, hk⟩ else 0⟫_ℂ := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk => ?_
        have hnot : ¬ k.val < dS := fun hlt => hk (Finset.mem_image.mpr ⟨⟨k.val, hlt⟩,
          Finset.mem_univ _, Fin.ext rfl⟩)
        simp only [hnot, ↓reduceDIte, inner_zero_right]
      rw [hsub, Finset.sum_image (fun a _ b _ h => hemb_inj h)]
      refine sum_congr rfl fun k _ => ?_
      simp only [emb, k.isLt, ↓reduceDIte, Fin.eta]
    rw [hsum, b.repr.inner_map_map]
    rfl
  have hJ0_norm : ∀ v : S, ‖J0_fun v‖ = ‖v‖ := by
    intro v
    have hsq : ‖J0_fun v‖ ^ 2 = ‖(v : EuclideanSpace ℂ PReg)‖ ^ 2 := by
      have hin := hJ0_inner v v
      rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at hin
      exact_mod_cast hin
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp hsq
  let J0 : S →ₗᵢ[ℂ] EuclideanSpace ℂ QReg :=
    { toFun := J0_fun
      map_add' := fun u v => by
        ext k
        simp only [J0_fun, PiLp.add_apply, map_add]
        split_ifs <;> simp
      map_smul' := fun c v => by
        ext k
        simp only [J0_fun, PiLp.smul_apply, map_smul, RingHom.id_apply]
        split_ifs <;> simp
      norm_map' := hJ0_norm }
  let w0 : EuclideanSpace ℂ QReg := J0 ⟨v0, hv0_mem⟩
  have hinner_w0 : ∀ _ _ : Unit, ⟪w0, w0⟫_ℂ = ⟪ket (0 : QReg), ket (0 : QReg)⟫_ℂ := by
    intro _ _
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K]
    have hw0_norm : ‖w0‖ = 1 := by
      change ‖J0 ⟨v0, hv0_mem⟩‖ = 1
      rw [J0.norm_map]
      exact hv0_norm
    rw [hw0_norm, norm_ket]
  obtain ⟨U0, hU0⟩ := exists_unitary_of_inner_eq (fun _ : Unit => w0)
    (fun _ : Unit => ket (0 : QReg)) hinner_w0
  refine ⟨(unitaryEquiv U0).toLinearIsometry.comp J0, hU0 (), fun u v => ?_⟩
  change ⟪unitaryEquiv U0 (J0 u), unitaryEquiv U0 (J0 v)⟫_ℂ = _
  rw [(unitaryEquiv U0).inner_map_map]
  exact hJ0_inner u v

/-- Compress a joint state on `(VReg × MReg) × PReg` whose prover slices lie in `S` via a linear
isometry `J : S →ₗᵢ[ℂ] ℂ^QReg`. -/
private noncomputable def compressState {QReg : Type*} [Fintype QReg]
    {S : Submodule ℂ (EuclideanSpace ℂ PReg)} (J : S →ₗᵢ[ℂ] EuclideanSpace ℂ QReg)
    (ψ : EuclideanSpace ℂ ((VReg × MReg) × PReg)) (hψ : ∀ vm : VReg × MReg, proverSlice ψ vm ∈ S) :
    EuclideanSpace ℂ ((VReg × MReg) × QReg) :=
  WithLp.toLp 2 fun x => (J ⟨proverSlice ψ x.fst, hψ x.fst⟩).ofLp x.snd

private theorem compressState_unitaryLeft {QReg : Type*} [Fintype QReg] [DecidableEq QReg]
    {S : Submodule ℂ (EuclideanSpace ℂ PReg)} (J : S →ₗᵢ[ℂ] EuclideanSpace ℂ QReg)
    (U : unitaryGroup (VReg × MReg) ℂ) (ψ : EuclideanSpace ℂ ((VReg × MReg) × PReg))
    (hψ : ∀ vm : VReg × MReg, proverSlice ψ vm ∈ S)
    (hUψ : ∀ vm : VReg × MReg,
      proverSlice (unitaryEquiv (unitaryLeft (τ := PReg) U) ψ) vm ∈ S) :
    compressState J (unitaryEquiv (unitaryLeft (τ := PReg) U) ψ) hUψ =
      unitaryEquiv (unitaryLeft (τ := QReg) U) (compressState J ψ hψ) := by
  ext ⟨vm, q⟩
  have hsub : (⟨proverSlice (unitaryEquiv (unitaryLeft (τ := PReg) U) ψ) vm, hUψ vm⟩ : S) =
      ∑ vm' : VReg × MReg, (U : Matrix _ _ ℂ) vm vm' • (⟨proverSlice ψ vm', hψ vm'⟩ : S) := by
    apply Subtype.ext
    simpa only [Submodule.coe_sum, SetLike.val_smul] using proverSlice_unitaryLeft U ψ vm
  change (J ⟨proverSlice (unitaryEquiv (unitaryLeft (τ := PReg) U) ψ) vm, hUψ vm⟩).ofLp q = _
  rw [hsub, map_sum]
  simp only [map_smul, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, unitaryEquiv_apply, unitaryLeft, kronUnitary_coe, OneMemClass.coe_one,
    Matrix.mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply,
    mul_ite, mul_one, mul_zero, ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true, compressState]

omit [Fintype VReg] [DecidableEq VReg] [DecidableEq MReg] [DecidableEq PReg] in
private theorem inner_compressSlice {QReg : Type*} [Fintype QReg]
    {S : Submodule ℂ (EuclideanSpace ℂ PReg)} (J : S →ₗᵢ[ℂ] EuclideanSpace ℂ QReg)
    (hJ_inner : ∀ u v : S,
      ⟪J u, J v⟫_ℂ = ⟪(u : EuclideanSpace ℂ PReg), (v : EuclideanSpace ℂ PReg)⟫_ℂ)
    (ψ : EuclideanSpace ℂ ((VReg × MReg) × PReg)) (hψ : ∀ vm : VReg × MReg, proverSlice ψ vm ∈ S)
    (v₁ v₂ : VReg) :
    ⟪(WithLp.toLp 2 fun mq : MReg × QReg =>
        (compressState J ψ hψ).ofLp ((v₁, mq.fst), mq.snd)),
      (WithLp.toLp 2 fun mq : MReg × QReg =>
        (compressState J ψ hψ).ofLp ((v₂, mq.fst), mq.snd))⟫_ℂ =
    ⟪(WithLp.toLp 2 fun mp : MReg × PReg => ψ.ofLp ((v₁, mp.fst), mp.snd)),
      (WithLp.toLp 2 fun mp : MReg × PReg => ψ.ofLp ((v₂, mp.fst), mp.snd))⟫_ℂ := by
  simp only [PiLp.inner_apply, Fintype.sum_prod_type, compressState]
  refine sum_congr rfl fun m₁ _ => ?_
  have hJ_in :
      (∑ q : QReg, ⟪(J ⟨proverSlice ψ (v₁, m₁), hψ (v₁, m₁)⟩).ofLp q,
          (J ⟨proverSlice ψ (v₂, m₁), hψ (v₂, m₁)⟩).ofLp q⟫_ℂ) =
      ⟪J ⟨proverSlice ψ (v₁, m₁), hψ (v₁, m₁)⟩, J ⟨proverSlice ψ (v₂, m₁), hψ (v₂, m₁)⟩⟫_ℂ :=
    (PiLp.inner_apply _ _).symm
  rw [hJ_in, hJ_inner]
  exact PiLp.inner_apply _ _

/-- A prover turn `U_P` between states with prover slices in `S` lifts to a unitary turn on the
compressed workspace `QReg`. -/
private theorem exists_compressed_turn {QReg : Type*} [Fintype QReg] [DecidableEq QReg]
    {S : Submodule ℂ (EuclideanSpace ℂ PReg)} (J : S →ₗᵢ[ℂ] EuclideanSpace ℂ QReg)
    (hJ_inner : ∀ u v : S,
      ⟪J u, J v⟫_ℂ = ⟪(u : EuclideanSpace ℂ PReg), (v : EuclideanSpace ℂ PReg)⟫_ℂ)
    (U_P : unitaryGroup (MReg × PReg) ℂ)
    (ψ : EuclideanSpace ℂ ((VReg × MReg) × PReg))
    (hψ : ∀ vm : VReg × MReg, proverSlice ψ vm ∈ S)
    (hφ : ∀ vm : VReg × MReg,
      proverSlice (unitaryEquiv (unitaryRight (ι := VReg) U_P) ψ) vm ∈ S) :
    ∃ U : unitaryGroup (MReg × QReg) ℂ,
      unitaryEquiv (unitaryRight (ι := VReg) U) (compressState J ψ hψ) =
        compressState J (unitaryEquiv (unitaryRight (ι := VReg) U_P) ψ) hφ := by
  let φ := unitaryEquiv (unitaryRight (ι := VReg) U_P) ψ
  let uP (v : VReg) : EuclideanSpace ℂ (MReg × PReg) :=
    WithLp.toLp 2 fun mp => ψ.ofLp ((v, mp.fst), mp.snd)
  let wP (v : VReg) : EuclideanSpace ℂ (MReg × PReg) :=
    WithLp.toLp 2 fun mp => φ.ofLp ((v, mp.fst), mp.snd)
  let uQ (v : VReg) : EuclideanSpace ℂ (MReg × QReg) :=
    WithLp.toLp 2 fun mq => (compressState J ψ hψ).ofLp ((v, mq.fst), mq.snd)
  let wQ (v : VReg) : EuclideanSpace ℂ (MReg × QReg) :=
    WithLp.toLp 2 fun mq => (compressState J φ hφ).ofLp ((v, mq.fst), mq.snd)
  have hwP_eq (v : VReg) : wP v = unitaryEquiv U_P (uP v) := by
    ext ⟨m₁, p⟩
    simp only [wP, φ, uP, unitaryEquiv_apply, unitaryRight, reindexUnitary_coe, kronUnitary_coe,
      OneMemClass.coe_one, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, submatrix_apply,
      kroneckerMap_apply, Matrix.one_apply, Equiv.symm_symm, Equiv.prodAssoc_apply, ite_mul,
      one_mul, zero_mul, sum_ite_irrel, sum_const_zero, sum_ite_eq, mem_univ, ite_true]
  have hinner_Q (v₁ v₂ : VReg) : ⟪uQ v₁, uQ v₂⟫_ℂ = ⟪wQ v₁, wQ v₂⟫_ℂ := by
    rw [inner_compressSlice J hJ_inner ψ hψ, inner_compressSlice J hJ_inner φ hφ]
    change ⟪uP v₁, uP v₂⟫_ℂ = ⟪wP v₁, wP v₂⟫_ℂ
    rw [hwP_eq v₁, hwP_eq v₂, LinearIsometryEquiv.inner_map_map]
  obtain ⟨U, hU⟩ := exists_unitary_of_inner_eq uQ wQ hinner_Q
  refine ⟨U, ?_⟩
  ext ⟨⟨v, m₁⟩, q⟩
  have hv := congrArg (fun x : EuclideanSpace ℂ (MReg × QReg) => x.ofLp (m₁, q)) (hU v)
  simp only [unitaryEquiv_apply, unitaryRight, reindexUnitary_coe, kronUnitary_coe,
    OneMemClass.coe_one, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, submatrix_apply,
    kroneckerMap_apply, Matrix.one_apply, Equiv.symm_symm, Equiv.prodAssoc_apply,
    ite_mul, one_mul, zero_mul, sum_ite_irrel, sum_const_zero, sum_ite_eq, mem_univ, ite_true,
    uQ, wQ] at hv ⊢
  exact hv

omit [DecidableEq MReg] [DecidableEq PReg] in
private theorem acceptProbVec_compressState {QReg : Type*} [Fintype QReg]
    {S : Submodule ℂ (EuclideanSpace ℂ PReg)} (J : S →ₗᵢ[ℂ] EuclideanSpace ℂ QReg)
    (acc : Finset VReg) (ψ : EuclideanSpace ℂ ((VReg × MReg) × PReg))
    (hψ : ∀ vm : VReg × MReg, proverSlice ψ vm ∈ S) :
    acceptProbVec acc (compressState J ψ hψ) = acceptProbVec acc ψ := by
  unfold acceptProbVec measureProb
  rw [sum_filter_acc_eq acc (compressState J ψ hψ), sum_filter_acc_eq acc ψ]
  refine sum_congr rfl fun v _ => sum_congr rfl fun m₁ _ => ?_
  have h1 : (∑ q : QReg, ‖(compressState J ψ hψ).ofLp ((v, m₁), q)‖ ^ 2) =
      ‖J ⟨proverSlice ψ (v, m₁), hψ (v, m₁)⟩‖ ^ 2 :=
    (EuclideanSpace.norm_sq_eq (J ⟨proverSlice ψ (v, m₁), hψ (v, m₁)⟩)).symm
  have h2 : (∑ p : PReg, ‖ψ.ofLp ((v, m₁), p)‖ ^ 2) = ‖proverSlice ψ (v, m₁)‖ ^ 2 :=
    (EuclideanSpace.norm_sq_eq (proverSlice ψ (v, m₁))).symm
  rw [h1, h2, J.norm_map]
  rfl

/-- Compressed initial prover state for a bounded-workspace simulation. -/
private noncomputable def compressInitState {V : QIPVerifier m VReg MReg}
    (P : UnitaryProver V PReg) {D : ℕ}
    {S : Submodule ℂ (EuclideanSpace ℂ PReg)} (J : S →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (D + 1)))
    (hinit_mem : ∀ vm : VReg × MReg, proverSlice P.initVec vm ∈ S) :
    EuclideanSpace ℂ (MReg × Fin (D + 1)) :=
  if m % 2 = 1 then
    WithLp.toLp 2 fun x =>
      (J ⟨proverSlice P.initVec (V.v0, x.fst), hinit_mem (V.v0, x.fst)⟩).ofLp x.snd
  else
    ket (V.m0, (0 : Fin (D + 1)))

private theorem norm_compressInitState {V : QIPVerifier m VReg MReg}
    (P : UnitaryProver V PReg) {D : ℕ}
    {S : Submodule ℂ (EuclideanSpace ℂ PReg)} (J : S →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (D + 1)))
    (hinit_mem : ∀ vm : VReg × MReg, proverSlice P.initVec vm ∈ S) :
    ‖compressInitState P J hinit_mem‖ = 1 := by
  unfold compressInitState
  split_ifs with hm
  · have hsq : ‖(WithLp.toLp 2 fun x : MReg × Fin (D + 1) =>
        (J ⟨proverSlice P.initVec (V.v0, x.fst), hinit_mem (V.v0, x.fst)⟩).ofLp x.snd)‖ ^ 2 =
        ‖P.initState‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type,
        Fintype.sum_prod_type]
      refine sum_congr rfl fun m₁ _ => ?_
      have hJ_sq :
          (∑ q : Fin (D + 1),
            ‖(J ⟨proverSlice P.initVec (V.v0, m₁), hinit_mem (V.v0, m₁)⟩).ofLp q‖ ^ 2) =
          ∑ p : PReg, ‖(proverSlice P.initVec (V.v0, m₁)).ofLp p‖ ^ 2 := by
        rw [← EuclideanSpace.norm_sq_eq, ← EuclideanSpace.norm_sq_eq, J.norm_map]
        rfl
      rw [hJ_sq]
      refine sum_congr rfl fun p _ => ?_
      simp only [proverSlice, WithLp.ofLp_toLp, UnitaryProver.initVec, hm, ↓reduceIte,
        reindexVec_apply, prodState_apply, Equiv.symm_symm, Equiv.prodAssoc_apply, ket_apply,
        one_mul]
    rw [P.norm_initState, one_pow] at hsq
    exact (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).mp
      (by simpa only [one_pow] using hsq)
  · exact norm_ket _

private theorem initVec_compressProver {V : QIPVerifier m VReg MReg}
    (P : UnitaryProver V PReg) {D : ℕ}
    {S : Submodule ℂ (EuclideanSpace ℂ PReg)} (J : S →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (D + 1)))
    {hp0_mem : ket P.p0 ∈ S} (hJp0 : J ⟨ket P.p0, hp0_mem⟩ = ket (0 : Fin (D + 1)))
    (hinit_mem : ∀ vm : VReg × MReg, proverSlice P.initVec vm ∈ S)
    (turnQ : Fin (m / 2) → unitaryGroup (MReg × Fin (D + 1)) ℂ) :
    let P' : UnitaryProver V (Fin (D + 1)) :=
      { p0 := (0 : Fin (D + 1))
        initState := compressInitState P J hinit_mem
        norm_initState := norm_compressInitState P J hinit_mem
        turn := turnQ }
    P'.initVec = compressState J P.initVec hinit_mem := by
  intro P'
  ext ⟨⟨v, m₁⟩, q⟩
  change P'.initVec.ofLp ((v, m₁), q) =
    (J ⟨proverSlice P.initVec (v, m₁), hinit_mem (v, m₁)⟩).ofLp q
  by_cases hm : m % 2 = 1
  · have hlhs : P'.initVec.ofLp ((v, m₁), q) =
        (if v = V.v0 then (1 : ℂ) else 0) *
          (J ⟨proverSlice P.initVec (V.v0, m₁), hinit_mem (V.v0, m₁)⟩).ofLp q := by
      simp only [UnitaryProver.initVec, hm, ↓reduceIte, reindexVec_apply, prodState_apply,
        Equiv.symm_symm, Equiv.prodAssoc_apply, P', compressInitState, ket_apply]
    rw [hlhs]
    by_cases hv : v = V.v0
    · subst hv
      simp only [↓reduceIte, one_mul]
    · simp only [hv, ↓reduceIte, zero_mul]
      have hslice0 : (⟨proverSlice P.initVec (v, m₁), hinit_mem (v, m₁)⟩ : S) = 0 := by
        apply Subtype.ext
        ext p
        simp only [proverSlice, UnitaryProver.initVec, hm, ↓reduceIte, reindexVec_apply,
          prodState_apply, Equiv.symm_symm, Equiv.prodAssoc_apply, ket_apply, hv, zero_mul,
          ZeroMemClass.coe_zero, PiLp.zero_apply]
      rw [hslice0, map_zero, PiLp.zero_apply]
  · have hlhs : P'.initVec.ofLp ((v, m₁), q) =
        if ((v, m₁), q) = ((V.v0, V.m0), (0 : Fin (D + 1))) then 1 else 0 := by
      simp only [UnitaryProver.initVec, hm, ↓reduceIte, P', ket_apply]
    rw [hlhs]
    by_cases hvm : (v, m₁) = (V.v0, V.m0)
    · have hslice : (⟨proverSlice P.initVec (v, m₁), hinit_mem (v, m₁)⟩ : S) =
          ⟨ket P.p0, hp0_mem⟩ := by
        apply Subtype.ext
        ext p
        simp only [proverSlice, UnitaryProver.initVec, hm, ↓reduceIte, ket_apply, hvm,
          Prod.mk.injEq, true_and]
      rw [hslice, hJp0, ket_apply, hvm]
      simp only [Prod.mk.injEq, true_and]
    · have hslice0 : (⟨proverSlice P.initVec (v, m₁), hinit_mem (v, m₁)⟩ : S) = 0 := by
        apply Subtype.ext
        ext p
        have hne : ((v, m₁), p) ≠ ((V.v0, V.m0), P.p0) := fun h => hvm (congrArg Prod.fst h)
        simp only [proverSlice, UnitaryProver.initVec, hm, ↓reduceIte, ket_apply, hne,
          ZeroMemClass.coe_zero, PiLp.zero_apply]
      have hne : ((v, m₁), q) ≠ ((V.v0, V.m0), (0 : Fin (D + 1))) :=
        fun h => hvm (congrArg Prod.fst h)
      rw [hslice0, map_zero, PiLp.zero_apply]
      simp only [hne, ↓reduceIte]

/-- **Bounded prover workspace** ([KitaevWatrous2000], [Watrous2008]): every unitary prover
interacting with `V` on an arbitrary finite private register `PReg` is simulated with identical
acceptance probability by a unitary prover on `Fin (boundedProverDim V + 1)`. -/
theorem exists_bounded_unitaryProver
    (V : QIPVerifier m VReg MReg) (P : UnitaryProver V PReg) :
    ∃ P' : UnitaryProver V (Fin (boundedProverDim V + 1)), P'.acceptProb = P.acceptProb := by
  classical
  let D : ℕ := boundedProverDim V
  let QReg := Fin (D + 1)
  let afterTurn (t : Fin (m / 2)) : EuclideanSpace ℂ ((VReg × MReg) × PReg) :=
    unitaryEquiv (unitaryRight (ι := VReg) (P.turn t)) (P.stateAfter t.val (Nat.le_of_lt t.isLt))
  let Idx := Unit ⊕ (VReg × MReg) ⊕ (Fin (m / 2 + 1) × (VReg × MReg)) ⊕
    (Fin (m / 2) × (VReg × MReg))
  let gen : Idx → EuclideanSpace ℂ PReg
    | Sum.inl () => ket P.p0
    | Sum.inr (Sum.inl vm) => proverSlice P.initVec vm
    | Sum.inr (Sum.inr (Sum.inl (t, vm))) =>
        proverSlice (P.stateAfter t.val (Nat.le_of_lt_succ t.isLt)) vm
    | Sum.inr (Sum.inr (Sum.inr (t, vm))) => proverSlice (afterTurn t) vm
  let S : Submodule ℂ (EuclideanSpace ℂ PReg) := Submodule.span ℂ (Set.range gen)
  have hgen_mem : ∀ idx : Idx, gen idx ∈ S := fun idx =>
    Submodule.subset_span (Set.mem_range_self idx)
  have hp0_mem : ket P.p0 ∈ S := hgen_mem (Sum.inl ())
  have hinit_mem : ∀ vm : VReg × MReg, proverSlice P.initVec vm ∈ S :=
    fun vm => hgen_mem (Sum.inr (Sum.inl vm))
  have hstate_mem : ∀ (t : ℕ) (ht : t ≤ m / 2) (vm : VReg × MReg),
      proverSlice (P.stateAfter t ht) vm ∈ S :=
    fun t ht vm => hgen_mem (Sum.inr (Sum.inr (Sum.inl (⟨t, Nat.lt_succ_of_le ht⟩, vm))))
  have hafter_mem : ∀ (t : Fin (m / 2)) (vm : VReg × MReg),
      proverSlice (afterTurn t) vm ∈ S :=
    fun t vm => hgen_mem (Sum.inr (Sum.inr (Sum.inr (t, vm))))
  have hcard_Idx : Fintype.card Idx = D := by
    simp only [Idx, D, boundedProverDim, Fintype.card_sum, Fintype.card_unit, Fintype.card_prod,
      Fintype.card_fin]
    ring
  have hdS_le : Module.finrank ℂ S ≤ D + 1 := by
    have hfin : Module.finrank ℂ S ≤ (Finset.univ.image gen).card := by
      have h1 := finrank_span_le_card (R := ℂ) (M := EuclideanSpace ℂ PReg) (s := Set.range gen)
      rwa [Set.toFinset_range] at h1
    have h2 : (Finset.univ.image gen).card ≤ Fintype.card Idx := Finset.card_image_le
    omega
  obtain ⟨J, hJp0, hJ_inner⟩ :=
    exists_isometry_mapping_unit_to_ket0 S hdS_le hp0_mem (norm_ket P.p0)
  have hTurnQ (t : Fin (m / 2)) := exists_compressed_turn J hJ_inner (P.turn t)
    (P.stateAfter t.val (Nat.le_of_lt t.isLt)) (hstate_mem t.val (Nat.le_of_lt t.isLt))
    (hafter_mem t)
  choose turnQ hturnQ using hTurnQ
  let P' : UnitaryProver V QReg :=
    { p0 := (0 : QReg)
      initState := compressInitState P J hinit_mem
      norm_initState := norm_compressInitState P J hinit_mem
      turn := turnQ }
  have hinit_eq : P'.initVec = compressState J P.initVec hinit_mem :=
    initVec_compressProver P J hJp0 hinit_mem turnQ
  have hstate_eq : ∀ (t : ℕ) (ht : t ≤ m / 2),
      P'.stateAfter t ht = compressState J (P.stateAfter t ht) (hstate_mem t ht) := by
    intro t
    induction t with
    | zero =>
      intro ht
      rw [UnitaryProver.stateAfter, hinit_eq,
        ← compressState_unitaryLeft J _ _ hinit_mem (hstate_mem 0 ht)]
      rfl
    | succ t ih =>
      intro ht
      rw [UnitaryProver.stateAfter, ih (Nat.le_of_succ_le ht)]
      change unitaryEquiv (unitaryLeft (τ := QReg) (V.step ⟨t + 1, Nat.lt_succ_of_le ht⟩))
          (unitaryEquiv (unitaryRight (ι := VReg) (turnQ ⟨t, ht⟩))
            (compressState J (P.stateAfter t (Nat.le_of_succ_le ht))
              (hstate_mem t (Nat.le_of_succ_le ht)))) = _
      rw [hturnQ ⟨t, ht⟩,
        ← compressState_unitaryLeft J _ _ (hafter_mem ⟨t, ht⟩) (hstate_mem (t + 1) ht)]
      rfl
  refine ⟨P', ?_⟩
  unfold UnitaryProver.acceptProb UnitaryProver.finalState
  rw [hstate_eq (m / 2) le_rfl, acceptProbVec_compressState]

end BoundedWorkspace

/-! ### Equality of CPTP, unitary, and bounded-workspace QIP values -/

section ValueEquivalence

variable {m : ℕ} {VReg MReg : Type*}
  [Fintype VReg] [DecidableEq VReg] [Fintype MReg] [DecidableEq MReg]

/-- The set of acceptance probabilities achievable by general CPTP-channel provers coincides with
the set achievable by unitary provers ([KitaevWatrous2000], [Watrous2008]). -/
theorem channelAcceptProbs_eq_unitaryAcceptProbs (V : QIPVerifier m VReg MReg) :
    channelAcceptProbs V = unitaryAcceptProbs V := by
  refine Set.Subset.antisymm ?_ (unitaryAcceptProbs_subset_channelAcceptProbs V)
  rintro p ⟨d, P, rfl⟩
  obtain ⟨PReg', _, _, _, P', hP'⟩ := exists_unitaryProver_of_channelProver V P
  rw [← hP']
  exact acceptProb_mem_unitaryAcceptProbs V P'

/-- The set of acceptance probabilities achievable by arbitrary finite-dimensional unitary provers
coincides with the set achievable using private register `Fin (boundedProverDim V + 1)`. -/
theorem unitaryAcceptProbs_eq_bounded (V : QIPVerifier m VReg MReg) :
    unitaryAcceptProbs V = unitaryAcceptProbsBounded V (boundedProverDim V) := by
  refine Set.Subset.antisymm ?_ (unitaryAcceptProbsBounded_subset V (boundedProverDim V))
  rintro p ⟨d, P, rfl⟩
  exact exists_bounded_unitaryProver V P

/-- Optimal `QIP` acceptance value over general CPTP-channel provers equals the optimal value over
unitary provers ([KitaevWatrous2000], [Watrous2008]). -/
theorem qipValue_channel_eq_unitary (V : QIPVerifier m VReg MReg) :
    qipChannelValue V = qipUnitaryValue V := by
  unfold qipChannelValue qipUnitaryValue
  rw [channelAcceptProbs_eq_unitaryAcceptProbs]

/-- Optimal `QIP` acceptance value over general CPTP-channel provers equals the optimal value over
unitary provers with bounded private register `Fin (boundedProverDim V + 1)`
([KitaevWatrous2000], [Watrous2008]). -/
theorem qipValue_channel_eq_unitary_bounded (V : QIPVerifier m VReg MReg) :
    qipChannelValue V = qipUnitaryValueBounded V (boundedProverDim V) := by
  unfold qipChannelValue qipUnitaryValueBounded
  rw [channelAcceptProbs_eq_unitaryAcceptProbs, unitaryAcceptProbs_eq_bounded]

end ValueEquivalence

end Cslib.Quantum
