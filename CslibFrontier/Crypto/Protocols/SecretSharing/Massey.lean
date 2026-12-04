/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.SpanProgram.Composition
public import CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.Linear
public import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Field
import Mathlib.LinearAlgebra.Span.Basic
import CslibFrontier.Probability.PMF.Uniform

/-!
# Massey Linear-Code Secret Sharing Step and Span Program Composition Bridges

This module develops an intermediate algebraic step after Massey (1993), Karchmer and Wigderson
(1993), and [BonehShoup2023] (Section 22.5.2, pp. 978–982) toward #5684, pending primary-source
verification and `CslibFrontierResults/` registration rather than claiming finished cited
endpoints. Pure monotone span program combinators (`singleton`, `or`, `and`) live in
`CslibFrontier.Computability.Circuit.SpanProgram.Composition`; this module connects linear-code
generator matrices and composed monotone span programs to
`Cslib.Crypto.Protocols.SecretSharing.linearAccessScheme` and `linearUniformAccessScheme`
(`CslibFrontier/Crypto/Protocols/SecretSharing/AccessStructure/Linear.lean`):

1. **Massey's code-based LSSS:** given a generator matrix `G : Matrix (Fin k) (Fin (n + 1)) F` over
   a field `F`, column `0` represents the secret coordinate and columns `1, …, n` (`i.succ` for
   `i : Fin n`) represent the `n` parties.
   - `masseyAccessStructure G` characterizes authorized coalitions `A : Finset (Fin n)` by
     `masseyTargetCol G ∈ span {masseyPartyCol G i | i ∈ A}`.
   - `massey_codeword_reconstruct`: linear dependencies `∑ i : A, w i • masseyPartyCol G i.val =
     masseyTargetCol G` reconstruct `(u ᵥ* G) 0` from `{(u ᵥ* G) i.val.succ}_{i ∈ A}` for every
     codeword `u ᵥ* G`.
   - `massey_authorized_iff_exists_dualCodeword` and
     `isMinimalAuthorized_iff_existsUnique_minimalDualCodeword`: coalition `A` is authorized iff
     there exists a normalized dual codeword `c ∈ ker G` (`c 0 = 1`) supported in `A`, and minimal
     authorized sets correspond bijectively to minimal-support normalized dual codewords.
   - `masseyMSP` embeds any non-degenerate generator matrix (`masseyTargetCol G ≠ 0`) as a
     `MonotoneSpanProgram F (Fin n)` with `(masseyMSP G h).accessStructure =
     masseyAccessStructure G` whose `linearShare` map realizes exact codewords of `G`
     (`masseyCodeword_of_linearShare`, `linearShare_of_masseyCodeword`).
   - Over finite fields `[Fintype F] [DecidableEq F]`, `shareDist_masseyMSP_eq_masseyShareDist` and
     `viewDist_masseyMSP_eq_masseyViewDist` prove exact distributional equality between
     `linearUniformAccessScheme (masseyMSP G h)` and uniform sampling over the affine message fiber
     `MasseyMessageFiber G secret` (`masseyShareDist`, `masseyViewDist`), yielding exact `PMF`
     perfect privacy (`masseyViewDist_eq_of_not_authorized`), joint uniformity with a uniform secret
     (`joint_masseyShareDist_eq_uniform`), and exact uniform codeword sampling over
     `MasseyCodewordFiber G secret` when `G` has linearly independent rows
     (`masseyCodewordDist_eq_uniform_of_linearIndependent`).

2. **`AccessStructure` and `linearShare` bridges for span-program composition:**
   - `or_accessStructure` and `and_accessStructure`: `(P₁.or P₂).accessStructure =
     P₁.accessStructure.union P₂.accessStructure` and `(P₁.and P₂).accessStructure =
     P₁.accessStructure.inter P₂.accessStructure`.
   - `linearShare_or_inl`, `linearShare_or_inr`, `linearShare_and_inl`, `linearShare_and_inr`:
     block share-splitting identities under `linearShare` (distributional `PMF` composition and
     `PosFormula` compilation live in
     `CslibFrontier/Crypto/Protocols/SecretSharing/AccessStructure/LinearComposition.lean`).

## Scope

* Correctness and privacy of the induced schemes follow directly from `linearAccessScheme` and
  `linearUniformAccessScheme`
  (`CslibFrontier/Crypto/Protocols/SecretSharing/AccessStructure/Linear.lean`).
  There, `linearReconstruct` selects row weights via `Classical.choose` and carries no efficiency
  certificate (#5293), and when `F` is infinite and `P.tailDim ≥ 1`,
  `SourceClass.translationInvariant (LinearKey P) = ∅` so `linearAccessScheme P` has vacuous
  privacy (while correctness still holds; use `linearUniformAccessScheme` over finite fields).
* No primary-source theorem, section, or page locators in Massey (1993) or Karchmer and Wigderson
  (1993) are claimed here, and no endpoint is registered in `CslibFrontierResults/`.

## Main definitions

* `Cslib.Crypto.Protocols.SecretSharing.masseyTargetCol`,
  `Cslib.Crypto.Protocols.SecretSharing.masseyPartyCol`,
  `Cslib.Crypto.Protocols.SecretSharing.masseyDualSupport`: code columns and dual support.
* `Cslib.Crypto.Protocols.SecretSharing.IsMasseyDualCodeword`,
  `Cslib.Crypto.Protocols.SecretSharing.IsMinimalDualCodeword`: dual codewords normalized at `0`.
* `Cslib.Crypto.Protocols.SecretSharing.masseyAccessStructure`,
  `Cslib.Crypto.Protocols.SecretSharing.masseyMSPMatrix`,
  `Cslib.Crypto.Protocols.SecretSharing.masseyMSP`: linear-code access structure and MSP embedding.
* `Cslib.Crypto.Protocols.SecretSharing.MasseyMessageFiber`,
  `Cslib.Crypto.Protocols.SecretSharing.MasseyCodewordFiber`,
  `Cslib.Crypto.Protocols.SecretSharing.masseyShareDist`,
  `Cslib.Crypto.Protocols.SecretSharing.masseyViewDist`: finite-field Massey fibers and uniform
  codeword-based share/view distributions.

## Main results

* `Cslib.Crypto.Protocols.SecretSharing.masseyAccessStructure_authorized_iff_exists_weights`,
  `Cslib.Crypto.Protocols.SecretSharing.massey_codeword_reconstruct`: spanning-weight
  characterization and codeword reconstruction.
* `Cslib.Crypto.Protocols.SecretSharing.massey_authorized_iff_exists_dualCodeword`: dual-code
  characterization of authorized coalitions (after Massey, 1993).
* `Cslib.Crypto.Protocols.SecretSharing.isMinimalAuthorized_iff_existsUnique_minimalDualCodeword`:
  minimal-authorized-set bijection with minimal-support dual codewords (after Massey, 1993).
* `Cslib.Crypto.Protocols.SecretSharing.masseyMSP_accepts_iff`,
  `Cslib.Crypto.Protocols.SecretSharing.masseyMSP_accessStructure`,
  `Cslib.Crypto.Protocols.SecretSharing.masseyCodeword_of_linearShare`,
  `Cslib.Crypto.Protocols.SecretSharing.linearShare_of_masseyCodeword`: codeword correspondence
  between Massey's linear-code LSSS and `masseyMSP G h`.
* `Cslib.Crypto.Protocols.SecretSharing.shareDist_masseyMSP_eq_masseyShareDist`,
  `Cslib.Crypto.Protocols.SecretSharing.viewDist_masseyMSP_eq_masseyViewDist`,
  `Cslib.Crypto.Protocols.SecretSharing.masseyViewDist_eq_of_not_authorized`,
  `Cslib.Crypto.Protocols.SecretSharing.joint_masseyShareDist_eq_uniform`,
  `Cslib.Crypto.Protocols.SecretSharing.masseyCodewordDist_eq_uniform_of_linearIndependent`:
  distributional uniformity and exact `PMF` perfect privacy of Massey's codeword sampler.
* `Cslib.Crypto.Protocols.SecretSharing.or_accessStructure`,
  `Cslib.Crypto.Protocols.SecretSharing.and_accessStructure`,
  `Cslib.Crypto.Protocols.SecretSharing.linearShare_or_inl`,
  `Cslib.Crypto.Protocols.SecretSharing.linearShare_or_inr`,
  `Cslib.Crypto.Protocols.SecretSharing.linearShare_and_inl`,
  `Cslib.Crypto.Protocols.SecretSharing.linearShare_and_inr`: access-structure and share-splitting
  bridges for `MonotoneSpanProgram.or` and `MonotoneSpanProgram.and`.

## References

* J. L. Massey, *Minimal Codewords and Secret Sharing*, Proceedings of the 6th Joint Swedish-Russian
  International Workshop on Information Theory, pp. 276–279, 1993.
* M. Karchmer and A. Wigderson, *On Span Programs*, Proceedings of Structure in Complexity Theory,
  pp. 102–111, 1993.
* [BonehShoup2023] Dan Boneh and Victor Shoup, *A Graduate Course in Applied Cryptography*, v0.6,
  Section 22.5.2, Construction 22.2, pp. 978–982.
-/

public section

open scoped Matrix

namespace Cslib.Crypto.Protocols.SecretSharing

open Cslib.Circuits

section Massey

variable {F : Type*} [Field F] {k n : ℕ}

/-- Target (secret) column `0` of generator matrix `G`. -/
@[expose] def masseyTargetCol (G : Matrix (Fin k) (Fin (n + 1)) F) : Fin k → F :=
  fun r => G r 0

/-- Column `i.succ` assigned to party `i : Fin n` in generator matrix `G`. -/
@[expose] def masseyPartyCol (G : Matrix (Fin k) (Fin (n + 1)) F) (i : Fin n) : Fin k → F :=
  fun r => G r i.succ

/-- Party coordinates `{i : Fin n | c i.succ ≠ 0}` in the support of a dual vector `c`. -/
@[expose] def masseyDualSupport [DecidableEq F] (c : Fin (n + 1) → F) : Finset (Fin n) :=
  Finset.univ.filter fun i => c i.succ ≠ 0

@[simp]
theorem mem_masseyDualSupport [DecidableEq F] {c : Fin (n + 1) → F} {i : Fin n} :
    i ∈ masseyDualSupport c ↔ c i.succ ≠ 0 := by
  simp [masseyDualSupport]

/-- Dual-code parity vector normalized so coordinate `0` equals `1`: `G *ᵥ c = 0 ∧ c 0 = 1`. -/
@[expose] def IsMasseyDualCodeword (G : Matrix (Fin k) (Fin (n + 1)) F)
    (c : Fin (n + 1) → F) : Prop :=
  G *ᵥ c = 0 ∧ c 0 = 1

/-- A normalized dual codeword whose party support is inclusion-minimal among all `c'` with
`G *ᵥ c' = 0` and `c' 0 = 1`. -/
@[expose] def IsMinimalDualCodeword [DecidableEq F] (G : Matrix (Fin k) (Fin (n + 1)) F)
    (c : Fin (n + 1) → F) : Prop :=
  IsMasseyDualCodeword G c ∧
    ∀ c', IsMasseyDualCodeword G c' →
      masseyDualSupport c' ⊆ masseyDualSupport c →
        masseyDualSupport c' = masseyDualSupport c

/-- Monotone access structure induced by linear code generator matrix `G`: coalition `A` is
authorized iff `masseyTargetCol G` lies in the span of `{masseyPartyCol G i | i ∈ A}`. -/
@[expose] def masseyAccessStructure (G : Matrix (Fin k) (Fin (n + 1)) F) :
    AccessStructure (Fin n) where
  authorized A :=
    masseyTargetCol G ∈ Submodule.span F (Set.range fun i : A => masseyPartyCol G i.val)
  mono A B hAB hA := by
    refine Submodule.span_mono ?_ hA
    rintro v ⟨i, rfl⟩
    exact ⟨⟨i.val, hAB i.property⟩, rfl⟩

/-- Authorized coalitions correspond to linear combinations of party columns summing to column `0`.
-/
theorem masseyAccessStructure_authorized_iff_exists_weights
    (G : Matrix (Fin k) (Fin (n + 1)) F) (A : Finset (Fin n)) :
    (masseyAccessStructure G).authorized A ↔
      ∃ w : A → F, ∑ i : A, w i • masseyPartyCol G i.val = masseyTargetCol G :=
  Submodule.mem_span_range_iff_exists_fun F

/-- Any linear combination `∑ i : A, w i • masseyPartyCol G i.val = masseyTargetCol G` reconstructs
coordinate `0` of every codeword `u ᵥ* G` from party coordinates `{i.val.succ | i ∈ A}`. -/
theorem massey_codeword_reconstruct (G : Matrix (Fin k) (Fin (n + 1)) F) {A : Finset (Fin n)}
    (w : A → F) (hw : ∑ i : A, w i • masseyPartyCol G i.val = masseyTargetCol G)
    (u : Fin k → F) :
    ∑ i : A, w i * (u ᵥ* G) i.val.succ = (u ᵥ* G) 0 := by
  calc
    ∑ i : A, w i * (u ᵥ* G) i.val.succ
      = ∑ i : A, w i * dotProduct u (masseyPartyCol G i.val) := by
          refine Finset.sum_congr rfl fun i _ => rfl
    _ = dotProduct u (∑ i : A, w i • masseyPartyCol G i.val) := by
          simp only [dotProduct_sum, dotProduct_smul, smul_eq_mul]
    _ = dotProduct u (masseyTargetCol G) := by rw [hw]
    _ = (u ᵥ* G) 0 := rfl

private theorem mulVec_eq_target_add_partyCols (G : Matrix (Fin k) (Fin (n + 1)) F)
    (c : Fin (n + 1) → F) :
    G *ᵥ c = c 0 • masseyTargetCol G + ∑ i : Fin n, c i.succ • masseyPartyCol G i := by
  ext r
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Pi.add_apply, Pi.smul_apply,
    Finset.sum_apply, smul_eq_mul, masseyTargetCol, masseyPartyCol]
  simp_rw [mul_comm (G r _) (c _)]

private theorem sum_partyCols_eq_support [DecidableEq F]
    (G : Matrix (Fin k) (Fin (n + 1)) F) (c : Fin (n + 1) → F) :
    ∑ i : Fin n, c i.succ • masseyPartyCol G i =
      ∑ i ∈ masseyDualSupport c, c i.succ • masseyPartyCol G i := by
  refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_).symm
  have h0 : c i.succ = 0 := by
    by_contra hne
    exact hi (mem_masseyDualSupport.mpr hne)
  simp [h0]

private theorem masseyAuthorized_masseyDualSupport_of_mulVec_eq_zero [DecidableEq F]
    (G : Matrix (Fin k) (Fin (n + 1)) F) {c : Fin (n + 1) → F}
    (hc : G *ᵥ c = 0) (hc0 : c 0 ≠ 0) :
    (masseyAccessStructure G).authorized (masseyDualSupport c) := by
  rw [masseyAccessStructure_authorized_iff_exists_weights]
  refine ⟨fun i => -(c 0)⁻¹ * c i.val.succ, ?_⟩
  have hmul : c 0 • masseyTargetCol G + ∑ i : Fin n, c i.succ • masseyPartyCol G i = 0 := by
    rw [← mulVec_eq_target_add_partyCols, hc]
  have htarget :
      masseyTargetCol G = -(c 0)⁻¹ • ∑ i : Fin n, c i.succ • masseyPartyCol G i := by
    have hneg : c 0 • masseyTargetCol G = -∑ i : Fin n, c i.succ • masseyPartyCol G i :=
      eq_neg_of_add_eq_zero_left hmul
    calc
      masseyTargetCol G = (c 0)⁻¹ • (c 0 • masseyTargetCol G) := by
        rw [smul_smul, inv_mul_cancel₀ hc0, one_smul]
      _ = (c 0)⁻¹ • (-∑ i : Fin n, c i.succ • masseyPartyCol G i) := by rw [hneg]
      _ = -(c 0)⁻¹ • ∑ i : Fin n, c i.succ • masseyPartyCol G i := by
        simp [neg_smul, smul_neg]
  rw [htarget, sum_partyCols_eq_support, Finset.smul_sum]
  simp_rw [smul_smul]
  exact Finset.sum_coe_sort (masseyDualSupport c)
    fun i => (-(c 0)⁻¹ * c i.succ) • masseyPartyCol G i

/-- Dual-code characterization for `masseyAccessStructure` (after Massey, 1993): coalition `A` is
authorized iff there exists a normalized dual codeword `c ∈ ker G` (`c 0 = 1`) whose party
support is contained in `A`. -/
theorem massey_authorized_iff_exists_dualCodeword [DecidableEq F]
    (G : Matrix (Fin k) (Fin (n + 1)) F) (A : Finset (Fin n)) :
    (masseyAccessStructure G).authorized A ↔
      ∃ c : Fin (n + 1) → F, IsMasseyDualCodeword G c ∧ masseyDualSupport c ⊆ A := by
  classical
  constructor
  · intro hA
    obtain ⟨w, hw⟩ := (masseyAccessStructure_authorized_iff_exists_weights G A).mp hA
    let t : Fin n → F := fun i => if h : i ∈ A then -w ⟨i, h⟩ else 0
    refine ⟨Fin.cons (α := fun _ => F) 1 t, ⟨?_, rfl⟩, ?_⟩
    · rw [mulVec_eq_target_add_partyCols, Fin.cons_zero, one_smul]
      have hsum :
          ∑ i : Fin n, (Fin.cons (α := fun _ => F) 1 t) i.succ • masseyPartyCol G i =
            -masseyTargetCol G := by
        calc
          ∑ i : Fin n, (Fin.cons (α := fun _ => F) 1 t) i.succ • masseyPartyCol G i
            = ∑ i : Fin n, t i • masseyPartyCol G i := by
                refine Finset.sum_congr rfl fun i _ => by simp
          _ = ∑ i ∈ A, t i • masseyPartyCol G i := by
                refine (Finset.sum_subset (Finset.subset_univ A) fun i _ hi => ?_).symm
                simp [t, hi]
          _ = ∑ i : A, (-w i) • masseyPartyCol G i.val := by
                rw [← Finset.sum_coe_sort A fun i => t i • masseyPartyCol G i]
                refine Finset.sum_congr rfl fun i _ => by simp [t, i.property]
          _ = -∑ i : A, w i • masseyPartyCol G i.val := by
                simp [neg_smul, Finset.sum_neg_distrib]
          _ = -masseyTargetCol G := by rw [hw]
      rw [hsum, add_neg_cancel]
    · intro i hi
      rw [mem_masseyDualSupport, Fin.cons_succ] at hi
      by_contra hnot
      exact hi (by simp [t, hnot])
  · rintro ⟨c, ⟨hc, hc0⟩, hsub⟩
    exact (masseyAccessStructure G).mono hsub
      (masseyAuthorized_masseyDualSupport_of_mulVec_eq_zero G hc (by simp [hc0]))

private theorem isMinimalAuthorized_masseyDualSupport_of_isMinimalDualCodeword [DecidableEq F]
    (G : Matrix (Fin k) (Fin (n + 1)) F) {c : Fin (n + 1) → F}
    (hc : IsMinimalDualCodeword G c) :
    (masseyAccessStructure G).IsMinimalAuthorized (masseyDualSupport c) := by
  rcases hc with ⟨⟨hc_mul, hc0⟩, hmin⟩
  refine ⟨masseyAuthorized_masseyDualSupport_of_mulVec_eq_zero G hc_mul (by simp [hc0]),
    fun B hBsub hBauth => ?_⟩
  obtain ⟨c', hc', hc'sub⟩ := (massey_authorized_iff_exists_dualCodeword G B).mp hBauth
  have hle : masseyDualSupport c' ⊆ masseyDualSupport c := hc'sub.trans hBsub.subset
  have heq := hmin c' hc' hle
  rw [← heq] at hBsub
  exact not_lt_of_ge hc'sub hBsub

private theorem eq_of_isMasseyDualCodeword_of_isMinimalAuthorized [DecidableEq F]
    (G : Matrix (Fin k) (Fin (n + 1)) F) {A : Finset (Fin n)}
    (hmin : (masseyAccessStructure G).IsMinimalAuthorized A)
    {c₁ c₂ : Fin (n + 1) → F} (hc₁ : IsMasseyDualCodeword G c₁) (hc₂ : IsMasseyDualCodeword G c₂)
    (hsub₁ : masseyDualSupport c₁ ⊆ A) (hsub₂ : masseyDualSupport c₂ ⊆ A) :
    c₁ = c₂ := by
  by_contra hne
  have hex : ∃ j : Fin (n + 1), c₁ j ≠ c₂ j := by
    by_contra h
    push Not at h
    exact hne (funext h)
  obtain ⟨j, hj⟩ := hex
  have hex_succ : ∃ i : Fin n, c₁ i.succ ≠ c₂ i.succ := by
    induction j using Fin.cases with
    | zero => exact absurd hj (by simp [hc₁.right, hc₂.right])
    | succ i => exact ⟨i, hj⟩
  obtain ⟨i₀, hi₀⟩ := hex_succ
  have hi₀_sub : c₁ i₀.succ - c₂ i₀.succ ≠ 0 := sub_ne_zero.mpr hi₀
  have hi₀A : i₀ ∈ A := by
    by_contra hnot
    have h1 : c₁ i₀.succ = 0 := by
      by_contra hnz
      exact hnot (hsub₁ (mem_masseyDualSupport.mpr hnz))
    have h2 : c₂ i₀.succ = 0 := by
      by_contra hnz
      exact hnot (hsub₂ (mem_masseyDualSupport.mpr hnz))
    exact hi₀ (h1.trans h2.symm)
  let α : F := c₁ i₀.succ * (c₁ i₀.succ - c₂ i₀.succ)⁻¹
  let c₃ : Fin (n + 1) → F := c₁ - α • (c₁ - c₂)
  have hc₃ : IsMasseyDualCodeword G c₃ := by
    refine ⟨?_, ?_⟩
    · simp only [c₃, Matrix.mulVec_sub, Matrix.mulVec_smul, hc₁.left, hc₂.left, sub_zero, smul_zero]
    · simp [c₃, hc₁.right, hc₂.right]
  have hc₃_i₀ : c₃ i₀.succ = 0 := by
    simp only [c₃, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, α]
    rw [mul_assoc, inv_mul_cancel₀ hi₀_sub, mul_one, sub_self]
  have hc₃_sub : masseyDualSupport c₃ ⊆ A.erase i₀ := by
    intro i hi
    rw [mem_masseyDualSupport] at hi
    refine Finset.mem_erase.mpr ⟨?_, ?_⟩
    · rintro rfl
      exact hi hc₃_i₀
    · by_contra hnot
      have h1 : c₁ i.succ = 0 := by
        by_contra hnz
        exact hnot (hsub₁ (mem_masseyDualSupport.mpr hnz))
      have h2 : c₂ i.succ = 0 := by
        by_contra hnz
        exact hnot (hsub₂ (mem_masseyDualSupport.mpr hnz))
      exact hi (by simp [c₃, h1, h2])
  have hauth_erase : (masseyAccessStructure G).authorized (A.erase i₀) :=
    (masseyAccessStructure G).mono hc₃_sub
      (masseyAuthorized_masseyDualSupport_of_mulVec_eq_zero G hc₃.left (by simp [hc₃.right]))
  exact hmin.right (A.erase i₀) (Finset.erase_ssubset hi₀A) hauth_erase

private theorem masseyDualSupport_eq_of_isMinimalAuthorized [DecidableEq F]
    (G : Matrix (Fin k) (Fin (n + 1)) F) {A : Finset (Fin n)}
    (hmin : (masseyAccessStructure G).IsMinimalAuthorized A)
    {c : Fin (n + 1) → F} (hc : IsMasseyDualCodeword G c) (hsub : masseyDualSupport c ⊆ A) :
    masseyDualSupport c = A := by
  by_contra hne
  have hss : masseyDualSupport c ⊂ A := ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩
  exact hmin.right _ hss
    (masseyAuthorized_masseyDualSupport_of_mulVec_eq_zero G hc.left (by simp [hc.right]))

/-- Minimal-authorized-set bijection for `masseyAccessStructure` (after Massey, 1993): minimal
authorized coalitions of `masseyAccessStructure G` correspond bijectively to minimal-support
normalized dual codewords `c ∈ ker G` with `c 0 = 1`. -/
theorem isMinimalAuthorized_iff_existsUnique_minimalDualCodeword [DecidableEq F]
    (G : Matrix (Fin k) (Fin (n + 1)) F) (A : Finset (Fin n)) :
    (masseyAccessStructure G).IsMinimalAuthorized A ↔
      ∃! c : Fin (n + 1) → F, IsMinimalDualCodeword G c ∧ masseyDualSupport c = A := by
  constructor
  · intro hmin
    obtain ⟨c, hc, hsub⟩ := (massey_authorized_iff_exists_dualCodeword G A).mp hmin.left
    have hsupp : masseyDualSupport c = A :=
      masseyDualSupport_eq_of_isMinimalAuthorized G hmin hc hsub
    have hcmin : IsMinimalDualCodeword G c := by
      refine ⟨hc, fun c' hc' hle => ?_⟩
      exact (masseyDualSupport_eq_of_isMinimalAuthorized G hmin hc'
        (hle.trans hsub)).trans hsupp.symm
    refine ⟨c, ⟨hcmin, hsupp⟩, fun c' hc' => ?_⟩
    rcases hc' with ⟨⟨hc'_dual, _⟩, hc'_supp⟩
    exact eq_of_isMasseyDualCodeword_of_isMinimalAuthorized G hmin hc'_dual hc
      (hc'_supp ▸ Finset.Subset.rfl) hsub
  · rintro ⟨c, ⟨hcmin, rfl⟩, _⟩
    exact isMinimalAuthorized_masseyDualSupport_of_isMinimalDualCodeword G hcmin

section MasseyToMSP

private def masseyTargetEquiv [NeZero k] (v₀ : Fin k → F) (r₀ : Fin k) (hv₀ : v₀ r₀ ≠ 0) :
    (Fin k → F) ≃ₗ[F] (Fin k → F) where
  toFun x j :=
    let σ := Equiv.swap (0 : Fin k) r₀
    if j = 0 then (v₀ r₀)⁻¹ * x r₀ else x (σ j) - (v₀ r₀)⁻¹ * x r₀ * v₀ (σ j)
  invFun y r :=
    let σ := Equiv.swap (0 : Fin k) r₀
    if σ r = 0 then y 0 * v₀ r₀ else y (σ r) + y 0 * v₀ r
  map_add' x₁ x₂ := by
    ext j
    dsimp only
    by_cases hj : j = 0 <;> simp only [hj, ↓reduceIte, Pi.add_apply] <;> ring
  map_smul' a x := by
    ext j
    dsimp only
    by_cases hj : j = 0 <;>
      simp only [hj, ↓reduceIte, Pi.smul_apply, smul_eq_mul, RingHom.id_apply] <;> ring
  left_inv x := by
    ext r
    dsimp only
    by_cases hr : Equiv.swap (0 : Fin k) r₀ r = 0
    · have hrr₀ : r = r₀ := by simpa using congrArg (Equiv.swap (0 : Fin k) r₀) hr
      subst hrr₀
      simp only [Equiv.swap_apply_right, ↓reduceIte]
      rw [mul_right_comm, inv_mul_cancel₀ hv₀, one_mul]
    · have hss : Equiv.swap (0 : Fin k) r₀ (Equiv.swap (0 : Fin k) r₀ r) = r :=
        Equiv.swap_apply_self _ _ _
      simp only [hr, ↓reduceIte, hss]
      ring
  right_inv y := by
    ext j
    dsimp only
    by_cases hj : j = 0
    · subst hj
      simp only [Equiv.swap_apply_right, ↓reduceIte]
      rw [mul_comm (y 0) (v₀ r₀), ← mul_assoc, inv_mul_cancel₀ hv₀, one_mul]
    · have hσj : Equiv.swap (0 : Fin k) r₀ (Equiv.swap (0 : Fin k) r₀ j) = j :=
        Equiv.swap_apply_self _ _ _
      simp only [hj, ↓reduceIte, Equiv.swap_apply_right, hσj]
      rw [mul_comm (y 0) (v₀ r₀), ← mul_assoc, inv_mul_cancel₀ hv₀, one_mul]
      ring

private theorem masseyTargetEquiv_apply_self [NeZero k] (v₀ : Fin k → F) (r₀ : Fin k)
    (hv₀ : v₀ r₀ ≠ 0) :
    masseyTargetEquiv v₀ r₀ hv₀ v₀ = Pi.single 0 1 := by
  ext j
  dsimp only [masseyTargetEquiv]
  by_cases hj : j = 0
  · subst hj
    simp [hv₀]
  · simp [hj, inv_mul_cancel₀ hv₀]

private noncomputable def masseyPivot (v₀ : Fin k → F) (hv₀ : v₀ ≠ 0) :
    {r₀ : Fin k // v₀ r₀ ≠ 0} :=
  open Classical in
  let r₀ := Classical.choose (Function.ne_iff.mp hv₀)
  ⟨r₀, Classical.choose_spec (Function.ne_iff.mp hv₀)⟩

private theorem massey_k_pos {v₀ : Fin k → F} (hv₀ : v₀ ≠ 0) : 0 < k :=
  Fin.pos (masseyPivot v₀ hv₀).val

private noncomputable def masseyFinCongr (v₀ : Fin k → F) (hv₀ : v₀ ≠ 0) :
    Fin ((k - 1) + 1) ≃ Fin k :=
  finCongr (Nat.sub_add_cancel (Nat.succ_le_of_lt (massey_k_pos hv₀)))

/-- Non-exposed matrix construction underlying `masseyMSP`. -/
noncomputable def masseyMSPMatrix (G : Matrix (Fin k) (Fin (n + 1)) F)
    (htarget : masseyTargetCol G ≠ 0) (i : Fin n) :
    Matrix (Fin 1) (Fin ((k - 1) + 1)) F :=
  fun _ j =>
    let _ : NeZero k := ⟨(massey_k_pos htarget).ne'⟩
    let p := masseyPivot (masseyTargetCol G) htarget
    masseyTargetEquiv (masseyTargetCol G) p.val p.property (masseyPartyCol G i)
      (masseyFinCongr (masseyTargetCol G) htarget j)

/-- Embed a generator matrix `G` with `masseyTargetCol G ≠ 0` into a `MonotoneSpanProgram` over
`Fin n` with `1` row per party and `tailDim = k - 1`. -/
@[expose] noncomputable def masseyMSP (G : Matrix (Fin k) (Fin (n + 1)) F)
    (htarget : masseyTargetCol G ≠ 0) : MonotoneSpanProgram F (Fin n) where
  tailDim := k - 1
  rowDim _ := 1
  matrix := masseyMSPMatrix G htarget

private noncomputable def masseyCoordEquiv (G : Matrix (Fin k) (Fin (n + 1)) F)
    (htarget : masseyTargetCol G ≠ 0) :
    (Fin k → F) ≃ₗ[F] (Fin ((masseyMSP G htarget).tailDim + 1) → F) :=
  let _ : NeZero k := ⟨(massey_k_pos htarget).ne'⟩
  let p := masseyPivot (masseyTargetCol G) htarget
  (masseyTargetEquiv (masseyTargetCol G) p.val p.property).trans
    (LinearEquiv.funCongrLeft F F (masseyFinCongr (masseyTargetCol G) htarget))

private theorem masseyCoordEquiv_target (G : Matrix (Fin k) (Fin (n + 1)) F)
    (htarget : masseyTargetCol G ≠ 0) :
    masseyCoordEquiv G htarget (masseyTargetCol G) = (masseyMSP G htarget).target := by
  have hk : NeZero k := ⟨(massey_k_pos htarget).ne'⟩
  ext j
  simp only [masseyCoordEquiv, LinearEquiv.trans_apply]
  let p := masseyPivot (masseyTargetCol G) htarget
  change (masseyTargetEquiv (masseyTargetCol G) p.val p.property (masseyTargetCol G))
      (masseyFinCongr (masseyTargetCol G) htarget j) =
    (masseyMSP G htarget).target j
  rw [masseyTargetEquiv_apply_self]
  by_cases hj : j = 0
  · subst hj
    dsimp only [MonotoneSpanProgram.target]
    have h0 : masseyFinCongr (masseyTargetCol G) htarget 0 = 0 := Fin.ext rfl
    change Pi.single (M := fun _ => F) 0 1 (masseyFinCongr (masseyTargetCol G) htarget 0) =
      Pi.single (M := fun _ => F) 0 1 (0 : Fin (k - 1 + 1))
    rw [h0, Pi.single_eq_same, Pi.single_eq_same]
  · dsimp only [MonotoneSpanProgram.target]
    have hne : masseyFinCongr (masseyTargetCol G) htarget j ≠ 0 :=
      fun h => hj (Fin.ext (congrArg (Fin.val : Fin k → ℕ) h))
    rw [Pi.single_eq_of_ne hne]
    have hj' : (j : Fin (k - 1 + 1)) ≠ 0 := fun h => hj (Fin.ext (congrArg Fin.val h))
    change 0 = Pi.single (M := fun _ => F) 0 1 (j : Fin (k - 1 + 1))
    rw [Pi.single_eq_of_ne hj']

private theorem masseyCoordEquiv_partyCol (G : Matrix (Fin k) (Fin (n + 1)) F)
    (htarget : masseyTargetCol G ≠ 0) (i : Fin n) :
    masseyCoordEquiv G htarget (masseyPartyCol G i) =
      (masseyMSP G htarget).matrix i ⟨0, Nat.zero_lt_one⟩ :=
  rfl

/-- Acceptance of `masseyMSP G htarget` coincides with `masseyAccessStructure G`. -/
@[simp]
theorem masseyMSP_accepts_iff (G : Matrix (Fin k) (Fin (n + 1)) F)
    (htarget : masseyTargetCol G ≠ 0) (A : Finset (Fin n)) :
    (masseyMSP G htarget).Accepts A ↔ (masseyAccessStructure G).authorized A := by
  let e := masseyCoordEquiv G htarget
  rw [MonotoneSpanProgram.accepts_iff_exists_vecMul,
    masseyAccessStructure_authorized_iff_exists_weights]
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨fun i => w i ⟨0, Nat.zero_lt_one⟩, ?_⟩
    apply e.injective
    rw [map_sum, masseyCoordEquiv_target, ← hw]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.vecMul_eq_sum]
    have hsum :
        ∑ r, w i r • (masseyMSP G htarget).matrix i.val r =
          w i ⟨0, Nat.zero_lt_one⟩ • (masseyMSP G htarget).matrix i.val ⟨0, Nat.zero_lt_one⟩ :=
      Fin.sum_univ_one _
    rw [hsum, map_smul]
    exact congrArg (fun x => w i ⟨0, Nat.zero_lt_one⟩ • x)
      (masseyCoordEquiv_partyCol G htarget i.val).symm
  · rintro ⟨w, hw⟩
    refine ⟨fun i _ => w i, ?_⟩
    rw [← masseyCoordEquiv_target G htarget, ← hw, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.vecMul_eq_sum]
    have hsum :
        ∑ r : Fin ((masseyMSP G htarget).rowDim i.val),
            (fun _ => w i) r • (masseyMSP G htarget).matrix i.val r =
          w i • (masseyMSP G htarget).matrix i.val ⟨0, Nat.zero_lt_one⟩ :=
      Fin.sum_univ_one _
    rw [hsum, map_smul]
    exact congrArg (fun x => w i • x) (masseyCoordEquiv_partyCol G htarget i.val)

/-- The access structure of `masseyMSP G htarget` is equal to `masseyAccessStructure G`. -/
theorem masseyMSP_accessStructure (G : Matrix (Fin k) (Fin (n + 1)) F)
    (htarget : masseyTargetCol G ≠ 0) :
    (masseyMSP G htarget).accessStructure = masseyAccessStructure G := by
  ext A
  exact masseyMSP_accepts_iff G htarget A

private noncomputable def masseyMessageEquiv (G : Matrix (Fin k) (Fin (n + 1)) F)
    (htarget : masseyTargetCol G ≠ 0) :
    (F × LinearKey (masseyMSP G htarget)) ≃ (Fin k → F) :=
  let e := masseyCoordEquiv G htarget
  { toFun := fun ⟨secret, ρ⟩ r =>
      dotProduct (Fin.cons (α := fun _ => F) secret ρ) (e (Pi.single r 1))
    invFun := fun u =>
      let v : Fin ((masseyMSP G htarget).tailDim + 1) → F :=
        fun j => dotProduct (e.symm (Pi.single j 1)) u
      (v 0, Fin.tail v)
    left_inv := fun ⟨secret, ρ⟩ => by
      let v := Fin.cons (α := fun _ => F) secret ρ
      have hcoord : ∀ j,
          dotProduct (e.symm (Pi.single j 1)) (fun r => dotProduct v (e (Pi.single r 1))) =
            v j := by
        intro j
        calc
          dotProduct (e.symm (Pi.single j 1)) (fun r => dotProduct v (e (Pi.single r 1)))
            = dotProduct v (∑ r : Fin k, (e.symm (Pi.single j 1) r) • e (Pi.single r 1)) := by
                simp only [dotProduct_sum, dotProduct_smul, smul_eq_mul]; rfl
          _ = dotProduct v (e (∑ r : Fin k, (e.symm (Pi.single j 1) r) • Pi.single r 1)) := by
                simp only [map_sum, map_smul]
          _ = dotProduct (Pi.single j 1) v := by
                rw [← pi_eq_sum_univ' (e.symm (Pi.single j 1)), LinearEquiv.apply_symm_apply,
                  dotProduct_comm]
          _ = v j := single_one_dotProduct j v
      exact Prod.ext (hcoord 0) (funext fun j => hcoord j.succ)
    right_inv := fun u => by
      funext r
      dsimp only
      have hv_cons :
          Fin.cons (α := fun _ => F)
              (dotProduct (e.symm (Pi.single 0 1)) u)
              (Fin.tail fun j => dotProduct (e.symm (Pi.single j 1)) u) =
            fun j => dotProduct (e.symm (Pi.single j 1)) u :=
        Fin.cons_self_tail (fun j => dotProduct (e.symm (Pi.single j 1)) u)
      rw [hv_cons, dotProduct_comm]
      calc
        dotProduct (e (Pi.single r 1)) (fun j => dotProduct (e.symm (Pi.single j 1)) u)
          = dotProduct (∑ j, e (Pi.single r 1) j • e.symm (Pi.single j 1)) u := by
              simp only [sum_dotProduct, smul_dotProduct, smul_eq_mul]; rfl
        _ = dotProduct (e.symm (∑ j, e (Pi.single r 1) j • Pi.single j 1)) u := by
              simp only [map_sum, map_smul]
        _ = dotProduct (Pi.single r 1) u := by
              rw [← pi_eq_sum_univ' (e (Pi.single r 1)), LinearEquiv.symm_apply_apply]
        _ = u r := single_one_dotProduct r u }

private theorem masseyMessageEquiv_dotProduct (G : Matrix (Fin k) (Fin (n + 1)) F)
    (htarget : masseyTargetCol G ≠ 0) (secret : F) (ρ : LinearKey (masseyMSP G htarget))
    (x : Fin k → F) :
    dotProduct (masseyMessageEquiv G htarget (secret, ρ)) x =
      dotProduct (masseyCoordEquiv G htarget x) (Fin.cons (α := fun _ => F) secret ρ) := by
  let e := masseyCoordEquiv G htarget
  let v := Fin.cons (α := fun _ => F) secret ρ
  calc
    dotProduct (masseyMessageEquiv G htarget (secret, ρ)) x
      = ∑ r : Fin k, x r * dotProduct v (e (Pi.single r 1)) := by
          refine Finset.sum_congr rfl fun r _ => mul_comm _ _
    _ = dotProduct v (∑ r : Fin k, x r • e (Pi.single r 1)) := by
          simp only [dotProduct_sum, dotProduct_smul, smul_eq_mul]
    _ = dotProduct v (e (∑ r : Fin k, x r • Pi.single r 1)) := by
          simp only [map_sum, map_smul]
    _ = dotProduct (e x) v := by
          rw [← pi_eq_sum_univ' x, dotProduct_comm]

private theorem masseyMessageEquiv_zero (G : Matrix (Fin k) (Fin (n + 1)) F)
    (htarget : masseyTargetCol G ≠ 0) (secret : F) (ρ : LinearKey (masseyMSP G htarget)) :
    (masseyMessageEquiv G htarget (secret, ρ) ᵥ* G) 0 = secret := by
  change dotProduct (masseyMessageEquiv G htarget (secret, ρ)) (masseyTargetCol G) = secret
  rw [masseyMessageEquiv_dotProduct, masseyCoordEquiv_target, MonotoneSpanProgram.target,
    single_one_dotProduct]
  rfl

private theorem masseyMessageEquiv_succ (G : Matrix (Fin k) (Fin (n + 1)) F)
    (htarget : masseyTargetCol G ≠ 0) (secret : F) (ρ : LinearKey (masseyMSP G htarget))
    (i : Fin n) :
    (masseyMessageEquiv G htarget (secret, ρ) ᵥ* G) i.succ =
      linearShare (masseyMSP G htarget) ρ secret i ⟨0, Nat.zero_lt_one⟩ := by
  change dotProduct (masseyMessageEquiv G htarget (secret, ρ)) (masseyPartyCol G i) =
    dotProduct ((masseyMSP G htarget).matrix i ⟨0, Nat.zero_lt_one⟩)
      (Fin.cons (α := fun _ => F) secret ρ)
  rw [masseyMessageEquiv_dotProduct, masseyCoordEquiv_partyCol]

/-- Every `linearShare (masseyMSP G htarget) ρ secret` realizes an actual codeword `u ᵥ* G` of
`G` with `(u ᵥ* G) 0 = secret` and `(u ᵥ* G) i.succ = linearShare ... i ⟨0, Nat.zero_lt_one⟩`. -/
theorem masseyCodeword_of_linearShare (G : Matrix (Fin k) (Fin (n + 1)) F)
    (htarget : masseyTargetCol G ≠ 0) (ρ : LinearKey (masseyMSP G htarget)) (secret : F) :
    ∃ u : Fin k → F,
      (u ᵥ* G) 0 = secret ∧
        ∀ i : Fin n,
          (u ᵥ* G) i.succ =
            linearShare (masseyMSP G htarget) ρ secret i ⟨0, Nat.zero_lt_one⟩ :=
  ⟨masseyMessageEquiv G htarget (secret, ρ), masseyMessageEquiv_zero G htarget secret ρ,
    masseyMessageEquiv_succ G htarget secret ρ⟩

/-- Conversely, every codeword `u ᵥ* G` of `G` arises from a `(secret, ρ)` pair of
`masseyMSP G htarget`. -/
theorem linearShare_of_masseyCodeword (G : Matrix (Fin k) (Fin (n + 1)) F)
    (htarget : masseyTargetCol G ≠ 0) (u : Fin k → F) :
    ∃ (secret : F) (ρ : LinearKey (masseyMSP G htarget)),
      (u ᵥ* G) 0 = secret ∧
        ∀ i : Fin n,
          linearShare (masseyMSP G htarget) ρ secret i ⟨0, Nat.zero_lt_one⟩ =
            (u ᵥ* G) i.succ := by
  let p := (masseyMessageEquiv G htarget).symm u
  have hp : masseyMessageEquiv G htarget (p.fst, p.snd) = u :=
    (masseyMessageEquiv G htarget).apply_symm_apply u
  refine ⟨p.fst, p.snd, ?_, fun i => ?_⟩
  · rw [← hp]
    exact masseyMessageEquiv_zero G htarget p.fst p.snd
  · rw [← hp]
    exact (masseyMessageEquiv_succ G htarget p.fst p.snd i).symm

end MasseyToMSP

section MasseyDistribution

open Cslib.Probability Cslib.Probability.PMF

/-- Affine message fiber `{u : Fin k → F // (u ᵥ* G) 0 = secret}` of generator matrix `G` for a
fixed `secret : F`. -/
abbrev MasseyMessageFiber (G : Matrix (Fin k) (Fin (n + 1)) F) (secret : F) : Type _ :=
  {u : Fin k → F // (u ᵥ* G) 0 = secret}

/-- Affine codeword fiber `{c : Fin (n + 1) → F // (∃ u, u ᵥ* G = c) ∧ c 0 = secret}` of generator
matrix `G` for a fixed `secret : F`. -/
abbrev MasseyCodewordFiber (G : Matrix (Fin k) (Fin (n + 1)) F) (secret : F) : Type _ :=
  {c : Fin (n + 1) → F // (∃ u : Fin k → F, u ᵥ* G = c) ∧ c 0 = secret}

private noncomputable def masseyFiberEquiv (G : Matrix (Fin k) (Fin (n + 1)) F)
    (htarget : masseyTargetCol G ≠ 0) (secret : F) :
    LinearKey (masseyMSP G htarget) ≃ MasseyMessageFiber G secret where
  toFun ρ := ⟨masseyMessageEquiv G htarget (secret, ρ), masseyMessageEquiv_zero G htarget secret ρ⟩
  invFun u := ((masseyMessageEquiv G htarget).symm u.val).snd
  left_inv ρ := by simp
  right_inv u := by
    apply Subtype.ext
    have h0 : ((masseyMessageEquiv G htarget).symm u.val).fst = secret := by
      have hu := masseyMessageEquiv_zero G htarget
        ((masseyMessageEquiv G htarget).symm u.val).fst
        ((masseyMessageEquiv G htarget).symm u.val).snd
      rw [Prod.mk.eta, Equiv.apply_symm_apply] at hu
      exact hu.symm.trans u.property
    conv_rhs => rw [← (masseyMessageEquiv G htarget).apply_symm_apply u.val]
    exact congrArg (masseyMessageEquiv G htarget) (Prod.ext h0.symm rfl)

/-- Every secret admits at least one message vector in `MasseyMessageFiber G secret` when
`masseyTargetCol G ≠ 0`. -/
theorem nonempty_masseyMessageFiber (G : Matrix (Fin k) (Fin (n + 1)) F)
    (htarget : masseyTargetCol G ≠ 0) (secret : F) :
    Nonempty (MasseyMessageFiber G secret) :=
  ⟨masseyFiberEquiv G htarget secret 0⟩

/-- Every secret admits at least one codeword in `MasseyCodewordFiber G secret` when
`masseyTargetCol G ≠ 0`. -/
theorem nonempty_masseyCodewordFiber (G : Matrix (Fin k) (Fin (n + 1)) F)
    (htarget : masseyTargetCol G ≠ 0) (secret : F) :
    Nonempty (MasseyCodewordFiber G secret) := by
  obtain ⟨u, hu0, _⟩ := masseyCodeword_of_linearShare G htarget 0 secret
  exact ⟨⟨u ᵥ* G, ⟨u, rfl⟩, hu0⟩⟩

/-- Canonical finite-field Massey share distribution: draw `u` uniformly from
`MasseyMessageFiber G secret` (`(u ᵥ* G) 0 = secret`) and assign `(u ᵥ* G) i.succ` to party `i`. -/
@[expose] noncomputable def masseyShareDist [Fintype F] [DecidableEq F]
    (G : Matrix (Fin k) (Fin (n + 1)) F) (htarget : masseyTargetCol G ≠ 0) (secret : F) :
    PMF (Fin n → F) :=
  letI : Nonempty (MasseyMessageFiber G secret) := nonempty_masseyMessageFiber G htarget secret
  (uniformOfFintype (MasseyMessageFiber G secret)).map fun u i => (u.val ᵥ* G) i.succ

/-- Coalition view distribution induced by `masseyShareDist` on `A : Finset (Fin n)`. -/
@[expose] noncomputable def masseyViewDist [Fintype F] [DecidableEq F]
    (G : Matrix (Fin k) (Fin (n + 1)) F) (htarget : masseyTargetCol G ≠ 0)
    (A : Finset (Fin n)) (secret : F) : PMF ((i : A) → F) :=
  (masseyShareDist G htarget secret).map fun sh i => sh i.val

/-- Distributional equivalence between `linearUniformAccessScheme (masseyMSP G htarget)` and
Massey's uniform message-fiber sampler `masseyShareDist G htarget secret`. -/
theorem shareDist_masseyMSP_eq_masseyShareDist [Fintype F] [DecidableEq F]
    (G : Matrix (Fin k) (Fin (n + 1)) F) (htarget : masseyTargetCol G ≠ 0) (secret : F) :
    ((linearUniformAccessScheme (masseyMSP G htarget)).shareDist
        (uniformOfFintype (LinearKey (masseyMSP G htarget))) secret).map
        (fun sh i => sh i ⟨0, Nat.zero_lt_one⟩) =
      masseyShareDist G htarget secret := by
  let _ : Nonempty (MasseyMessageFiber G secret) := nonempty_masseyMessageFiber G htarget secret
  unfold masseyShareDist AccessScheme.shareDist
  rw [← uniformOfFintype_map_equiv (masseyFiberEquiv G htarget secret), PMF.map_comp, PMF.map_comp]
  congr 1
  funext ρ i
  exact (masseyMessageEquiv_succ G htarget secret ρ i).symm

/-- Coalition-view distributional equivalence between
`linearUniformAccessScheme (masseyMSP G htarget)` and `masseyViewDist G htarget A secret`. -/
theorem viewDist_masseyMSP_eq_masseyViewDist [Fintype F] [DecidableEq F]
    (G : Matrix (Fin k) (Fin (n + 1)) F) (htarget : masseyTargetCol G ≠ 0)
    (A : Finset (Fin n)) (secret : F) :
    ((linearUniformAccessScheme (masseyMSP G htarget)).viewDist
        (uniformOfFintype (LinearKey (masseyMSP G htarget))) A secret).map
        (fun v i => v i ⟨0, Nat.zero_lt_one⟩) =
      masseyViewDist G htarget A secret := by
  rw [masseyViewDist, ← shareDist_masseyMSP_eq_masseyShareDist G htarget secret, PMF.map_comp]
  simp only [AccessScheme.viewDist, AccessStructure.viewDistOf, AccessScheme.shareDist,
    PMF.map_comp]
  rfl

/-- Exact `PMF` perfect privacy of Massey's uniform codeword-fiber sampler: unauthorized coalitions
of `masseyAccessStructure G` receive secret-independent view distributions. -/
theorem masseyViewDist_eq_of_not_authorized [Fintype F] [DecidableEq F]
    (G : Matrix (Fin k) (Fin (n + 1)) F) (htarget : masseyTargetCol G ≠ 0)
    {A : Finset (Fin n)} (hA : ¬ (masseyAccessStructure G).authorized A) (secret₀ secret₁ : F) :
    masseyViewDist G htarget A secret₀ = masseyViewDist G htarget A secret₁ := by
  rw [← viewDist_masseyMSP_eq_masseyViewDist G htarget A secret₀,
    ← viewDist_masseyMSP_eq_masseyViewDist G htarget A secret₁]
  have hnot : ¬ (linearUniformAccessScheme (masseyMSP G htarget)).access.authorized A := by
    simpa [masseyMSP_accessStructure] using hA
  rw [(linearUniformAccessScheme (masseyMSP G htarget)).viewDist_eq_of_not_authorized
    (Set.mem_singleton _) hnot secret₀ secret₁]

/-- Joint uniformity: drawing `secret` uniformly in `F` and sharing via `masseyShareDist` induces
the exact distribution of `(u ᵥ* G) 0` paired with `(u ᵥ* G) i.succ` for uniform
`u : Fin k → F`. -/
theorem joint_masseyShareDist_eq_uniform [Fintype F] [DecidableEq F]
    (G : Matrix (Fin k) (Fin (n + 1)) F) (htarget : masseyTargetCol G ≠ 0) :
    ((uniformOfFintype F).bind fun secret =>
        (masseyShareDist G htarget secret).map fun sh => (secret, sh)) =
      (uniformOfFintype (Fin k → F)).map fun u =>
        ((u ᵥ* G) 0, fun i : Fin n => (u ᵥ* G) i.succ) := by
  have hstep : ∀ secret : F,
      (masseyShareDist G htarget secret).map (fun sh => (secret, sh)) =
        (uniformOfFintype (LinearKey (masseyMSP G htarget))).map fun ρ =>
          ((masseyMessageEquiv G htarget (secret, ρ) ᵥ* G) 0,
            fun i : Fin n => (masseyMessageEquiv G htarget (secret, ρ) ᵥ* G) i.succ) := by
    intro secret
    rw [← shareDist_masseyMSP_eq_masseyShareDist G htarget secret, AccessScheme.shareDist,
      PMF.map_comp, PMF.map_comp]
    congr 1
    funext ρ
    exact Prod.ext (masseyMessageEquiv_zero G htarget secret ρ).symm
      (funext fun i => (masseyMessageEquiv_succ G htarget secret ρ i).symm)
  simp_rw [hstep]
  rw [uniformOfFintype_bind_map, ← uniformOfFintype_map_equiv (masseyMessageEquiv G htarget),
    PMF.map_comp]
  rfl

/-- Full-rank codeword uniformity: when the rows of `G` are linearly independent, prepending
`secret` to `masseyShareDist G htarget secret` gives the exact uniform distribution over all
codewords in `MasseyCodewordFiber G secret`. -/
theorem masseyCodewordDist_eq_uniform_of_linearIndependent [Fintype F] [DecidableEq F]
    (G : Matrix (Fin k) (Fin (n + 1)) F) (htarget : masseyTargetCol G ≠ 0)
    (hlin : LinearIndependent F G) (secret : F) :
    letI : Nonempty (MasseyCodewordFiber G secret) :=
      nonempty_masseyCodewordFiber G htarget secret
    (masseyShareDist G htarget secret).map (Fin.cons (α := fun _ => F) secret) =
      (uniformOfFintype (MasseyCodewordFiber G secret)).map Subtype.val := by
  let _ : Nonempty (MasseyMessageFiber G secret) := nonempty_masseyMessageFiber G htarget secret
  let _ : Nonempty (MasseyCodewordFiber G secret) := nonempty_masseyCodewordFiber G htarget secret
  let toCW : MasseyMessageFiber G secret → MasseyCodewordFiber G secret :=
    fun u => ⟨u.val ᵥ* G, ⟨u.val, rfl⟩, u.property⟩
  have hbij : Function.Bijective toCW := by
    refine ⟨fun u₁ u₂ h => ?_, fun ⟨c, ⟨u, hu⟩, hc0⟩ => ⟨⟨u, hu.symm ▸ hc0⟩, Subtype.ext hu⟩⟩
    apply Subtype.ext
    have hdiff : (u₁.val - u₂.val) ᵥ* G = 0 := by
      rw [Matrix.sub_vecMul, sub_eq_zero]
      exact congrArg Subtype.val h
    have hzero : u₁.val - u₂.val = 0 := by
      funext r
      have hsum : ∑ j : Fin k, (u₁.val - u₂.val) j • G j = 0 := by
        simpa only [Matrix.vecMul_eq_sum] using hdiff
      exact linearIndependent_iff'.mp hlin Finset.univ (u₁.val - u₂.val) hsum r (Finset.mem_univ r)
    exact sub_eq_zero.mp hzero
  rw [masseyShareDist, PMF.map_comp,
    ← uniformOfFintype_map_equiv (Equiv.ofBijective toCW hbij), PMF.map_comp]
  congr 1
  funext ⟨u, hu⟩
  change Fin.cons (α := fun _ => F) secret (Fin.tail (u ᵥ* G)) = u ᵥ* G
  exact hu ▸ Fin.cons_self_tail (u ᵥ* G)

end MasseyDistribution

end Massey

section MSPAccessComposition

variable {F Party : Type*} [Field F]

/-- `P₁.or P₂` recognizes the union access structure `P₁.accessStructure.union P₂.accessStructure`.
-/
theorem or_accessStructure (P₁ P₂ : MonotoneSpanProgram F Party) :
    (P₁.or P₂).accessStructure = P₁.accessStructure.union P₂.accessStructure := by
  ext s
  exact MonotoneSpanProgram.or_accepts_iff P₁ P₂ s

/-- `P₁.and P₂` recognizes the intersection access structure
`P₁.accessStructure.inter P₂.accessStructure`. -/
theorem and_accessStructure (P₁ P₂ : MonotoneSpanProgram F Party) :
    (P₁.and P₂).accessStructure = P₁.accessStructure.inter P₂.accessStructure := by
  ext s
  exact MonotoneSpanProgram.and_accepts_iff P₁ P₂ s

/-- Left share block of `P₁.or P₂` equals `linearShare P₁ k₁ secret`. -/
theorem linearShare_or_inl (P₁ P₂ : MonotoneSpanProgram F Party)
    (k₁ : LinearKey P₁) (k₂ : LinearKey P₂) (secret : F) (i : Party) (r₁ : Fin (P₁.rowDim i)) :
    linearShare (P₁.or P₂) (Fin.append k₁ k₂) secret i (finSumFinEquiv (Sum.inl r₁)) =
      linearShare P₁ k₁ secret i r₁ :=
  MonotoneSpanProgram.or_mulVec_inl P₁ P₂ i secret k₁ k₂ r₁

/-- Right share block of `P₁.or P₂` equals `linearShare P₂ k₂ secret`. -/
theorem linearShare_or_inr (P₁ P₂ : MonotoneSpanProgram F Party)
    (k₁ : LinearKey P₁) (k₂ : LinearKey P₂) (secret : F) (i : Party) (r₂ : Fin (P₂.rowDim i)) :
    linearShare (P₁.or P₂) (Fin.append k₁ k₂) secret i (finSumFinEquiv (Sum.inr r₂)) =
      linearShare P₂ k₂ secret i r₂ :=
  MonotoneSpanProgram.or_mulVec_inr P₁ P₂ i secret k₁ k₂ r₂

/-- Left share block of `P₁.and P₂` shares `secret - rSplit` under `P₁`. -/
theorem linearShare_and_inl (P₁ P₂ : MonotoneSpanProgram F Party)
    (rSplit : F) (k₁ : LinearKey P₁) (k₂ : LinearKey P₂) (secret : F)
    (i : Party) (r₁ : Fin (P₁.rowDim i)) :
    linearShare (P₁.and P₂) (Fin.cons (α := fun _ => F) rSplit (Fin.append k₁ k₂)) secret i
        (finSumFinEquiv (Sum.inl r₁)) =
      linearShare P₁ k₁ (secret - rSplit) i r₁ :=
  MonotoneSpanProgram.and_mulVec_inl P₁ P₂ i secret rSplit k₁ k₂ r₁

/-- Right share block of `P₁.and P₂` shares `rSplit` under `P₂`. -/
theorem linearShare_and_inr (P₁ P₂ : MonotoneSpanProgram F Party)
    (rSplit : F) (k₁ : LinearKey P₁) (k₂ : LinearKey P₂) (secret : F)
    (i : Party) (r₂ : Fin (P₂.rowDim i)) :
    linearShare (P₁.and P₂) (Fin.cons (α := fun _ => F) rSplit (Fin.append k₁ k₂)) secret i
        (finSumFinEquiv (Sum.inr r₂)) =
      linearShare P₂ k₂ rSplit i r₂ :=
  MonotoneSpanProgram.and_mulVec_inr P₁ P₂ i secret rSplit k₁ k₂ r₂

end MSPAccessComposition

end Cslib.Crypto.Protocols.SecretSharing
