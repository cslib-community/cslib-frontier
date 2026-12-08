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
public import CslibFrontier.Crypto.Protocols.SecretSharing.BenalohLeichter
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.Symmetry
public import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Field
import Mathlib.LinearAlgebra.Span.Basic

/-!
# Massey Linear-Code Secret Sharing Step and Span Program Composition Bridges

This module develops an intermediate algebraic step after Massey (1993), Karchmer and Wigderson
(1993), and [BonehShoup2023] (Section 22.5.2, pp. 978–982) toward #5684, pending primary-source
verification and `CslibFrontierResults/` registration rather than claiming finished cited
endpoints. Pure monotone span program combinators (`singleton`, `or`, `and`) live in
`CslibFrontier.Computability.Circuit.SpanProgram.Composition`; this module connects linear-code
generator matrices and composed monotone span programs to
`Cslib.Crypto.Protocols.SecretSharing.linearAccessScheme` and `linearUniformAccessScheme`
(`CslibFrontier/Crypto/Protocols/SecretSharing/AccessStructure/Linear.lean`), and positive
formulas to `Cslib.Crypto.Protocols.SecretSharing.BenalohLeichter`:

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
     masseyAccessStructure G` whose `linearShare` map realizes the codewords of `G`
     (`masseyCodeword_of_linearShare`, `linearShare_of_masseyCodeword`). The secret-sharing scheme
     of the code is `linearUniformAccessScheme (masseyMSP G h)`.
   - Over a finite field, the encoding vectors of a secret form an affine fiber of cardinality
     `|F| ^ (k - 1)` (`card_masseySecretVectorFinset`), and
     `shareDist_masseyMSP_eq_masseyCodewordDist` says that sharing with a uniform key under
     `masseyMSP` equals `masseyCodewordDist`, the pushforward of a uniform encoding vector `u` to
     party coordinates, which yields the exact uniform distribution over codewords in
     `MasseyCodewordFiber G secret` regardless of row rank (`masseyCodewordDist_eq_uniform`) and
     joint uniformity with a uniform secret (`joint_masseyShareDist_eq_uniform`).

2. **`AccessStructure` and `linearShare` bridges for span-program composition:**
   - `or_accessStructure` and `and_accessStructure`: `(P₁.or P₂).accessStructure =
     P₁.accessStructure.union P₂.accessStructure` and `(P₁.and P₂).accessStructure =
     P₁.accessStructure.inter P₂.accessStructure`.
   - `linearShare_or_inl`, `linearShare_or_inr`, `linearShare_and_inl`, `linearShare_and_inr`:
     block share-splitting identities under `linearShare`.
   - `shareDist_linearUniformAccessScheme_or` and `shareDist_linearUniformAccessScheme_and`: with
     a uniform key, sharing under `P₁.or P₂` is two independent sharings whose blocks are
     concatenated with `Fin.append`, and sharing under `P₁.and P₂` first splits the secret with a
     uniform mask.

3. **Positive formulas:** `posFormulaMSP F φ` is the span program of a positive formula
   `φ : PosFormula n`, after Karchmer and Wigderson, over any field `F`. It has
   `tailDim = φ.numAnd`, `rowDim p = φ.partyLeafCount p` and access structure `φ.accessStructure`,
   and over a finite field its uniform share distribution is that of
   `BenalohLeichter.uniformScheme φ F` up to the relabeling `posFormulaShareEquiv`
   (`shareDist_linearUniformAccessScheme_posFormula`).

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
* `Cslib.Crypto.Protocols.SecretSharing.masseySecretVectorFinset`,
  `Cslib.Crypto.Protocols.SecretSharing.MasseyCodewordFiber`,
  `Cslib.Crypto.Protocols.SecretSharing.masseyCodewordDist`: encoding vectors and codeword fibers
  of a secret, and the codeword-encoding share distribution.
* `Cslib.Crypto.Protocols.SecretSharing.posFormulaMSP`,
  `Cslib.Crypto.Protocols.SecretSharing.posFormulaPartyShareEquiv`,
  `Cslib.Crypto.Protocols.SecretSharing.posFormulaShareEquiv`: the span program of a positive
  formula and the per-party and full-profile relabelings of Benaloh–Leichter shares.

## Main results

* `Cslib.Crypto.Protocols.SecretSharing.massey_weight_sum_eq`: explicit-weight secret
  reconstruction for `masseyMSP G h` from spanning party columns without `Classical.choose`.
* `Cslib.Crypto.Protocols.SecretSharing.masseyAccessStructure_authorized_iff_exists_weights`,
  `Cslib.Crypto.Protocols.SecretSharing.massey_codeword_reconstruct`,
  `Cslib.Crypto.Protocols.SecretSharing.massey_authorized_iff_exists_dualCodeword`,
  `Cslib.Crypto.Protocols.SecretSharing.isMinimalAuthorized_iff_existsUnique_minimalDualCodeword`:
  spanning and dual-code characterizations, after Massey (1993).
* `Cslib.Crypto.Protocols.SecretSharing.masseyMSP_accepts_iff`,
  `Cslib.Crypto.Protocols.SecretSharing.masseyMSP_accessStructure`,
  `Cslib.Crypto.Protocols.SecretSharing.masseyCodeword_of_linearShare`,
  `Cslib.Crypto.Protocols.SecretSharing.linearShare_of_masseyCodeword`: codeword / `linearShare`
  correspondence.
* `Cslib.Crypto.Protocols.SecretSharing.card_masseySecretVectorFinset`,
  `Cslib.Crypto.Protocols.SecretSharing.nonempty_masseyCodewordFiber`,
  `Cslib.Crypto.Protocols.SecretSharing.shareDist_masseyMSP_eq_masseyCodewordDist`,
  `Cslib.Crypto.Protocols.SecretSharing.joint_masseyShareDist_eq_uniform`,
  `Cslib.Crypto.Protocols.SecretSharing.masseyCodewordDist_eq_uniform`: the number
  `|F| ^ (k - 1)` of encoding vectors of a secret, share-distribution agreement, joint uniformity,
  and rank-independent codeword uniformity for `masseyCodewordDist`.
* `Cslib.Crypto.Protocols.SecretSharing.or_accessStructure`,
  `Cslib.Crypto.Protocols.SecretSharing.and_accessStructure`,
  `Cslib.Crypto.Protocols.SecretSharing.shareDist_linearUniformAccessScheme_or`,
  `Cslib.Crypto.Protocols.SecretSharing.shareDist_linearUniformAccessScheme_and`: access
  structures and share distributions of span-program `or` and `and`.
* `Cslib.Crypto.Protocols.SecretSharing.posFormulaMSP_tailDim`,
  `Cslib.Crypto.Protocols.SecretSharing.posFormulaMSP_rowDim`,
  `Cslib.Crypto.Protocols.SecretSharing.posFormulaMSP_accessStructure`,
  `Cslib.Crypto.Protocols.SecretSharing.shareDist_linearUniformAccessScheme_posFormula`:
  parameters, access structure and share distribution of `posFormulaMSP`.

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
open Cslib.Probability.PMF (uniformOfFintype uniformOfFinset)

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

/-- The coordinate change on encoding vectors dual to `masseyCoordEquiv`: `u ↦ u ᵥ* M'`, where
`M'` is the matrix of the inverse of `masseyCoordEquiv`. It sends an encoding vector `u` of `G` to
the vector `(secret, ρ)` whose `masseyMSP` shares are the party coordinates of `u ᵥ* G`. -/
private noncomputable def masseyAdjointEquiv (G : Matrix (Fin k) (Fin (n + 1)) F)
    (htarget : masseyTargetCol G ≠ 0) :
    (Fin k → F) ≃ₗ[F] (Fin ((masseyMSP G htarget).tailDim + 1) → F) :=
  Matrix.toLinearEquivRight'OfInv
    (M := LinearMap.toMatrix' (masseyCoordEquiv G htarget).toLinearMap)
    (M' := LinearMap.toMatrix' (masseyCoordEquiv G htarget).symm.toLinearMap)
    (by rw [← LinearMap.toMatrix'_comp, LinearEquiv.comp_symm, LinearMap.toMatrix'_id])
    (by rw [← LinearMap.toMatrix'_comp, LinearEquiv.symm_comp, LinearMap.toMatrix'_id])

/-- `masseyAdjointEquiv` is the transpose of the inverse of `masseyCoordEquiv`: together they
preserve the dot product. -/
private theorem masseyCoordEquiv_dotProduct_masseyAdjointEquiv
    (G : Matrix (Fin k) (Fin (n + 1)) F) (htarget : masseyTargetCol G ≠ 0) (x u : Fin k → F) :
    dotProduct (masseyCoordEquiv G htarget x) (masseyAdjointEquiv G htarget u) =
      dotProduct x u := by
  have hx : masseyCoordEquiv G htarget x =
      LinearMap.toMatrix' (masseyCoordEquiv G htarget).toLinearMap *ᵥ x :=
    (LinearMap.toMatrix'_mulVec _ x).symm
  change dotProduct _ (u ᵥ* LinearMap.toMatrix' (masseyCoordEquiv G htarget).symm.toLinearMap) = _
  rw [hx, dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
    ← LinearMap.toMatrix'_comp, LinearEquiv.symm_comp, LinearMap.toMatrix'_id, Matrix.vecMul_one,
    dotProduct_comm]

private theorem masseyAdjointEquiv_apply_zero (G : Matrix (Fin k) (Fin (n + 1)) F)
    (htarget : masseyTargetCol G ≠ 0) (u : Fin k → F) :
    masseyAdjointEquiv G htarget u 0 = (u ᵥ* G) 0 := by
  have h := masseyCoordEquiv_dotProduct_masseyAdjointEquiv G htarget (masseyTargetCol G) u
  rw [masseyCoordEquiv_target, MonotoneSpanProgram.target, single_one_dotProduct] at h
  exact h.trans (dotProduct_comm _ _)

private theorem masseyAdjointEquiv_party (G : Matrix (Fin k) (Fin (n + 1)) F)
    (htarget : masseyTargetCol G ≠ 0) (u : Fin k → F) (i : Fin n) :
    dotProduct ((masseyMSP G htarget).matrix i ⟨0, Nat.zero_lt_one⟩)
        (masseyAdjointEquiv G htarget u) = (u ᵥ* G) i.succ :=
  (masseyCoordEquiv_dotProduct_masseyAdjointEquiv G htarget (masseyPartyCol G i) u).trans
    (dotProduct_comm _ _)

/-- Every `linearShare (masseyMSP G htarget) ρ secret` realizes an actual codeword `u ᵥ* G` of
`G` with `(u ᵥ* G) 0 = secret` and `(u ᵥ* G) i.succ = linearShare ... i ⟨0, Nat.zero_lt_one⟩`. -/
theorem masseyCodeword_of_linearShare (G : Matrix (Fin k) (Fin (n + 1)) F)
    (htarget : masseyTargetCol G ≠ 0) (ρ : LinearKey (masseyMSP G htarget)) (secret : F) :
    ∃ u : Fin k → F,
      (u ᵥ* G) 0 = secret ∧
        ∀ i : Fin n,
          (u ᵥ* G) i.succ =
            linearShare (masseyMSP G htarget) ρ secret i ⟨0, Nat.zero_lt_one⟩ := by
  refine ⟨(masseyAdjointEquiv G htarget).symm (Fin.cons secret ρ), ?_, fun i => ?_⟩
  · rw [← masseyAdjointEquiv_apply_zero G htarget, LinearEquiv.apply_symm_apply, Fin.cons_zero]
  · rw [← masseyAdjointEquiv_party G htarget, LinearEquiv.apply_symm_apply]
    rfl

/-- Conversely, every codeword `u ᵥ* G` of `G` arises from a `(secret, ρ)` pair of
`masseyMSP G htarget`. -/
theorem linearShare_of_masseyCodeword (G : Matrix (Fin k) (Fin (n + 1)) F)
    (htarget : masseyTargetCol G ≠ 0) (u : Fin k → F) :
    ∃ (secret : F) (ρ : LinearKey (masseyMSP G htarget)),
      (u ᵥ* G) 0 = secret ∧
        ∀ i : Fin n,
          linearShare (masseyMSP G htarget) ρ secret i ⟨0, Nat.zero_lt_one⟩ =
            (u ᵥ* G) i.succ := by
  refine ⟨masseyAdjointEquiv G htarget u 0, Fin.tail (masseyAdjointEquiv G htarget u),
    (masseyAdjointEquiv_apply_zero G htarget u).symm, fun i => ?_⟩
  rw [← masseyAdjointEquiv_party G htarget u i]
  change dotProduct _ (Fin.cons (α := fun _ => F) (masseyAdjointEquiv G htarget u 0)
    (Fin.tail (masseyAdjointEquiv G htarget u))) = _
  rw [Fin.cons_self_tail]

end MasseyToMSP

section MasseyDistributional

/-- Finset of encoding row vectors `u : Fin k → F` whose codeword encodes `secret` at coordinate
`0`. -/
@[expose] noncomputable def masseySecretVectorFinset (G : Matrix (Fin k) (Fin (n + 1)) F)
    [Fintype F] [DecidableEq F] (secret : F) : Finset (Fin k → F) :=
  Finset.univ.filter fun u : Fin k → F => (u ᵥ* G) 0 = secret

@[simp]
theorem mem_masseySecretVectorFinset (G : Matrix (Fin k) (Fin (n + 1)) F)
    [Fintype F] [DecidableEq F] (u : Fin k → F) (secret : F) :
    u ∈ masseySecretVectorFinset G secret ↔ (u ᵥ* G) 0 = secret := by
  simp [masseySecretVectorFinset]

private noncomputable def equivLinearKeySecretVectors (G : Matrix (Fin k) (Fin (n + 1)) F)
    (htarget : masseyTargetCol G ≠ 0) [Fintype F] [DecidableEq F] (secret : F) :
    LinearKey (masseyMSP G htarget) ≃ masseySecretVectorFinset G secret where
  toFun ρ := ⟨(masseyAdjointEquiv G htarget).symm (Fin.cons secret ρ), by
    rw [mem_masseySecretVectorFinset, ← masseyAdjointEquiv_apply_zero G htarget,
      LinearEquiv.apply_symm_apply, Fin.cons_zero]⟩
  invFun u := Fin.tail (masseyAdjointEquiv G htarget u.val)
  left_inv ρ := by simp
  right_inv u := Subtype.ext (by
    have h0 : masseyAdjointEquiv G htarget u.val 0 = secret := by
      rw [masseyAdjointEquiv_apply_zero]
      exact (mem_masseySecretVectorFinset G u.val secret).mp u.property
    apply (masseyAdjointEquiv G htarget).injective
    rw [LinearEquiv.apply_symm_apply]
    ext j
    induction j using Fin.cases with
    | zero => exact h0.symm
    | succ j => rfl)

/-- Every secret value admits at least one encoding vector when `masseyTargetCol G ≠ 0`. -/
theorem masseySecretVectorFinset_nonempty (G : Matrix (Fin k) (Fin (n + 1)) F)
    (htarget : masseyTargetCol G ≠ 0) [Fintype F] [DecidableEq F] (secret : F) :
    (masseySecretVectorFinset G secret).Nonempty :=
  let u := equivLinearKeySecretVectors G htarget secret 0
  ⟨u.val, u.property⟩

/-- `|F| ^ (k - 1)` encoding vectors in `Fin k → F` encode any given `secret : F`. -/
theorem card_masseySecretVectorFinset (G : Matrix (Fin k) (Fin (n + 1)) F)
    (htarget : masseyTargetCol G ≠ 0) [Fintype F] [DecidableEq F] (secret : F) :
    (masseySecretVectorFinset G secret).card = Fintype.card F ^ (k - 1) := by
  rw [← Fintype.card_coe, ← Fintype.card_congr (equivLinearKeySecretVectors G htarget secret)]
  dsimp only [LinearKey]
  rw [Fintype.card_fun, Fintype.card_fin]
  rfl

/-- Codeword share distribution of Massey's scheme over a finite field `F`: sample an encoding
vector `u` uniformly from `{u | (u ᵥ* G) 0 = secret}` and output the party shares
`fun i => (u ᵥ* G) i.succ`. -/
@[expose] noncomputable def masseyCodewordDist (G : Matrix (Fin k) (Fin (n + 1)) F)
    (htarget : masseyTargetCol G ≠ 0) [Fintype F] [DecidableEq F] (secret : F) :
    PMF (Fin n → F) :=
  (uniformOfFinset (masseySecretVectorFinset G secret)
      (masseySecretVectorFinset_nonempty G htarget secret)).map
    fun u i => (u ᵥ* G) i.succ

/-- Reparameterize `masseyCodewordDist G htarget secret` as the pushforward of uniform keys
`LinearKey (masseyMSP G htarget)` via `equivLinearKeySecretVectors`. -/
private theorem masseyCodewordDist_eq_map_linearKey (G : Matrix (Fin k) (Fin (n + 1)) F)
    (htarget : masseyTargetCol G ≠ 0) [Fintype F] [DecidableEq F] (secret : F) :
    masseyCodewordDist G htarget secret =
      (uniformOfFintype (LinearKey (masseyMSP G htarget))).map fun ρ i =>
        (((masseyAdjointEquiv G htarget).symm (Fin.cons secret ρ)) ᵥ* G) i.succ := by
  let _ := (masseySecretVectorFinset_nonempty G htarget secret).coe_sort
  rw [masseyCodewordDist, ← Cslib.Probability.PMF.uniformOfFintype_finset_map_val, PMF.map_comp,
    ← Cslib.Probability.PMF.uniformOfFintype_map_equiv
      (equivLinearKeySecretVectors G htarget secret),
    PMF.map_comp]
  rfl

/-- Sharing `secret` with a uniform key under the span program `masseyMSP G htarget` has the
codeword share distribution `masseyCodewordDist G htarget secret`. -/
theorem shareDist_masseyMSP_eq_masseyCodewordDist (G : Matrix (Fin k) (Fin (n + 1)) F)
    (htarget : masseyTargetCol G ≠ 0) [Fintype F] [DecidableEq F] (secret : F) :
    ((linearUniformAccessScheme (masseyMSP G htarget)).shareDist
        (uniformOfFintype (LinearKey (masseyMSP G htarget))) secret).map
      (fun sh i => sh i ⟨0, Nat.zero_lt_one⟩) =
      masseyCodewordDist G htarget secret := by
  rw [masseyCodewordDist_eq_map_linearKey, AccessScheme.shareDist, PMF.map_comp]
  congr 1
  funext ρ i
  let u := (masseyAdjointEquiv G htarget).symm (Fin.cons secret ρ)
  change Matrix.mulVec ((masseyMSP G htarget).matrix i) (Fin.cons secret ρ)
      ⟨0, Nat.zero_lt_one⟩ = (u ᵥ* G) i.succ
  rw [Matrix.mulVec_apply, ← masseyAdjointEquiv_party G htarget u i]
  change dotProduct _ (Fin.cons secret ρ) =
    dotProduct _ (masseyAdjointEquiv G htarget u)
  rw [LinearEquiv.apply_symm_apply]
  rfl

/-- Affine codeword fiber `{c : Fin (n + 1) → F // (∃ u, u ᵥ* G = c) ∧ c 0 = secret}` of generator
matrix `G` for a fixed `secret : F`. -/
abbrev MasseyCodewordFiber (G : Matrix (Fin k) (Fin (n + 1)) F) (secret : F) : Type _ :=
  {c : Fin (n + 1) → F // (∃ u : Fin k → F, u ᵥ* G = c) ∧ c 0 = secret}

/-- Every secret admits at least one codeword in `MasseyCodewordFiber G secret` when
`masseyTargetCol G ≠ 0`. -/
theorem nonempty_masseyCodewordFiber (G : Matrix (Fin k) (Fin (n + 1)) F)
    (htarget : masseyTargetCol G ≠ 0) (secret : F) :
    Nonempty (MasseyCodewordFiber G secret) := by
  obtain ⟨u, hu0, _⟩ := masseyCodeword_of_linearShare G htarget 0 secret
  exact ⟨⟨u ᵥ* G, ⟨u, rfl⟩, hu0⟩⟩

/-- Joint uniformity: drawing `secret` uniformly in `F` and sharing via `masseyCodewordDist`
induces the exact distribution of `(u ᵥ* G) 0` paired with `(u ᵥ* G) i.succ` for uniform
`u : Fin k → F`. -/
theorem joint_masseyShareDist_eq_uniform (G : Matrix (Fin k) (Fin (n + 1)) F)
    (htarget : masseyTargetCol G ≠ 0) [Fintype F] [DecidableEq F] :
    ((uniformOfFintype F).bind fun secret =>
        (masseyCodewordDist G htarget secret).map fun sh => (secret, sh)) =
      (uniformOfFintype (Fin k → F)).map fun u =>
        ((u ᵥ* G) 0, fun i : Fin n => (u ᵥ* G) i.succ) := by
  let eFull : F × LinearKey (masseyMSP G htarget) ≃ (Fin k → F) :=
    (Fin.consEquiv fun _ => F).trans (masseyAdjointEquiv G htarget).symm.toEquiv
  have hstep : ∀ secret : F,
      (masseyCodewordDist G htarget secret).map (fun sh => (secret, sh)) =
        (uniformOfFintype (LinearKey (masseyMSP G htarget))).map fun ρ =>
          ((eFull (secret, ρ) ᵥ* G) 0, fun i : Fin n => (eFull (secret, ρ) ᵥ* G) i.succ) := by
    intro secret
    rw [masseyCodewordDist_eq_map_linearKey, PMF.map_comp]
    congr 1
    funext ρ
    have h0 : (eFull (secret, ρ) ᵥ* G) 0 = secret := by
      change (((masseyAdjointEquiv G htarget).symm (Fin.cons secret ρ)) ᵥ* G) 0 = secret
      rw [← masseyAdjointEquiv_apply_zero G htarget, LinearEquiv.apply_symm_apply, Fin.cons_zero]
    exact Prod.ext h0.symm rfl
  simp_rw [hstep]
  rw [Cslib.Probability.PMF.uniformOfFintype_bind_map,
    ← Cslib.Probability.PMF.uniformOfFintype_map_equiv eFull, PMF.map_comp]
  rfl

open scoped ENNReal in
/-- Rank-independent codeword uniformity: for every generator matrix `G` with
`masseyTargetCol G ≠ 0` (even when rows are linearly dependent), prepending `secret` to
`masseyCodewordDist G htarget secret` gives the uniform distribution over
`MasseyCodewordFiber G secret`. -/
theorem masseyCodewordDist_eq_uniform (G : Matrix (Fin k) (Fin (n + 1)) F)
    (htarget : masseyTargetCol G ≠ 0) [Fintype F] [DecidableEq F] (secret : F) :
    letI : Nonempty (MasseyCodewordFiber G secret) :=
      nonempty_masseyCodewordFiber G htarget secret
    (masseyCodewordDist G htarget secret).map (Fin.cons secret) =
      (uniformOfFintype (MasseyCodewordFiber G secret)).map Subtype.val := by
  let _ : Nonempty (MasseyCodewordFiber G secret) :=
    nonempty_masseyCodewordFiber G htarget secret
  let _ : Nonempty (masseySecretVectorFinset G secret) :=
    Finset.nonempty_coe_sort.mpr (masseySecretVectorFinset_nonempty G htarget secret)
  let toCW : masseySecretVectorFinset G secret → MasseyCodewordFiber G secret :=
    fun u => ⟨u.val ᵥ* G, ⟨u.val, rfl⟩, (mem_masseySecretVectorFinset G u.val secret).mp u.property⟩
  have hfactor : (masseyCodewordDist G htarget secret).map (Fin.cons secret) =
      ((uniformOfFintype (masseySecretVectorFinset G secret)).map toCW).map Subtype.val := by
    rw [masseyCodewordDist, ← Cslib.Probability.PMF.uniformOfFintype_finset_map_val,
      PMF.map_comp, PMF.map_comp, PMF.map_comp]
    congr 1
    funext u
    have h0 : (u.val ᵥ* G) 0 = secret :=
      (mem_masseySecretVectorFinset G u.val secret).mp u.property
    exact (congrArg (fun s => Fin.cons s (Fin.tail (u.val ᵥ* G))) h0.symm).trans
      (Fin.cons_self_tail (u.val ᵥ* G))
  rw [hfactor]
  congr 1
  have hsym : ∀ c₁ ∈ (Finset.univ : Finset (MasseyCodewordFiber G secret)),
      ∀ c₂ ∈ (Finset.univ : Finset (MasseyCodewordFiber G secret)),
        ∃ e : masseySecretVectorFinset G secret ≃ masseySecretVectorFinset G secret,
          ∀ u, toCW (e u) = c₂ ↔ toCW u = c₁ := by
    intro c₁ _ c₂ _
    obtain ⟨u₁, hu₁⟩ := c₁.property.1
    obtain ⟨u₂, hu₂⟩ := c₂.property.1
    have h01 : (u₁ ᵥ* G) 0 = secret := hu₁.symm ▸ c₁.property.2
    have h02 : (u₂ ᵥ* G) 0 = secret := hu₂.symm ▸ c₂.property.2
    let e : masseySecretVectorFinset G secret ≃ masseySecretVectorFinset G secret := {
      toFun := fun u => ⟨u.val + (u₂ - u₁), by
        rw [mem_masseySecretVectorFinset, Matrix.add_vecMul, Matrix.sub_vecMul, Pi.add_apply,
          Pi.sub_apply, (mem_masseySecretVectorFinset G u.val secret).mp u.property, h02, h01,
          sub_self, add_zero]⟩
      invFun := fun u => ⟨u.val - (u₂ - u₁), by
        rw [mem_masseySecretVectorFinset, Matrix.sub_vecMul, Matrix.sub_vecMul, Pi.sub_apply,
          Pi.sub_apply, (mem_masseySecretVectorFinset G u.val secret).mp u.property, h02, h01,
          sub_self, sub_zero]⟩
      left_inv := fun u => Subtype.ext (add_sub_cancel_right u.val (u₂ - u₁))
      right_inv := fun u => Subtype.ext (sub_add_cancel u.val (u₂ - u₁))
    }
    refine ⟨e, fun u => ?_⟩
    rw [Subtype.ext_iff, Subtype.ext_iff]
    change (u.val + (u₂ - u₁)) ᵥ* G = c₂.val ↔ u.val ᵥ* G = c₁.val
    rw [Matrix.add_vecMul, Matrix.sub_vecMul, hu₁, hu₂]
    exact ⟨fun h => (add_sub_cancel_right _ _).symm.trans
      ((congrArg (· - (c₂.val - c₁.val)) h).trans (sub_sub_cancel _ _)),
      fun h => by rw [h, add_sub_cancel]⟩
  have huni := Cslib.Probability.PMF.uniformOfFintype_map_eq_uniformOfFinset_of_equiv
    toCW Finset.univ Finset.univ_nonempty (fun _ => Finset.mem_univ _) hsym
  refine huni.trans ?_
  ext c
  simp [Cslib.Probability.PMF.uniformOfFinset_apply, Cslib.Probability.PMF.uniformOfFintype_apply]

end MasseyDistributional

end Massey

section MasseyWeightReconstruction

variable {F : Type*} [Field F] {k n : ℕ}

/-- Any linear combination `∑ i : A, w i • masseyPartyCol G i.val = masseyTargetCol G`
reconstructs `secret` from `linearShare (masseyMSP G htarget) ρ secret` without invoking
`Classical.choose`. -/
theorem massey_weight_sum_eq (G : Matrix (Fin k) (Fin (n + 1)) F)
    (htarget : masseyTargetCol G ≠ 0) {A : Finset (Fin n)} (w : A → F)
    (hw : ∑ i : A, w i • masseyPartyCol G i.val = masseyTargetCol G)
    (ρ : LinearKey (masseyMSP G htarget)) (secret : F) :
    ∑ i : A, w i * linearShare (masseyMSP G htarget) ρ secret i.val ⟨0, Nat.zero_lt_one⟩ =
      secret := by
  obtain ⟨u, hu0, hui⟩ := masseyCodeword_of_linearShare G htarget ρ secret
  calc
    ∑ i : A, w i * linearShare (masseyMSP G htarget) ρ secret i.val ⟨0, Nat.zero_lt_one⟩
      = ∑ i : A, w i * (u ᵥ* G) i.val.succ := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hui i.val]
    _ = (u ᵥ* G) 0 := massey_codeword_reconstruct G w hw u
    _ = secret := hu0

end MasseyWeightReconstruction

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

section MSPDistributional

variable {F Party : Type*} [Field F]

private theorem linearShare_or_eq_append (P₁ P₂ : MonotoneSpanProgram F Party)
    (k₁ : LinearKey P₁) (k₂ : LinearKey P₂) (secret : F) (i : Party) :
    linearShare (P₁.or P₂) (Fin.append k₁ k₂) secret i =
      Fin.append (linearShare P₁ k₁ secret i) (linearShare P₂ k₂ secret i) :=
  (Fin.append_castAdd_natAdd (m := P₁.rowDim i) (n := P₂.rowDim i)).symm.trans
    (congrArg₂ Fin.append (funext (linearShare_or_inl P₁ P₂ k₁ k₂ secret i))
      (funext (linearShare_or_inr P₁ P₂ k₁ k₂ secret i)))

private theorem linearShare_and_eq_append (P₁ P₂ : MonotoneSpanProgram F Party)
    (rSplit : F) (k₁ : LinearKey P₁) (k₂ : LinearKey P₂) (secret : F) (i : Party) :
    linearShare (P₁.and P₂) (Fin.cons (α := fun _ => F) rSplit (Fin.append k₁ k₂)) secret i =
      Fin.append (linearShare P₁ k₁ (secret - rSplit) i) (linearShare P₂ k₂ rSplit i) :=
  (Fin.append_castAdd_natAdd (m := P₁.rowDim i) (n := P₂.rowDim i)).symm.trans
    (congrArg₂ Fin.append (funext (linearShare_and_inl P₁ P₂ rSplit k₁ k₂ secret i))
      (funext (linearShare_and_inr P₁ P₂ rSplit k₁ k₂ secret i)))

/-- Share distribution of `P₁.or P₂`: sharing `secret` under a uniform key independently shares
`secret` under `P₁` and `P₂` and concatenates each party's blocks. -/
theorem shareDist_linearUniformAccessScheme_or (P₁ P₂ : MonotoneSpanProgram F Party)
    [Fintype F] (secret : F) :
    (linearUniformAccessScheme (P₁.or P₂)).shareDist
        (uniformOfFintype (LinearKey (P₁.or P₂))) secret =
      ((linearUniformAccessScheme P₁).shareDist (uniformOfFintype (LinearKey P₁)) secret).bind
        fun sh₁ =>
          ((linearUniformAccessScheme P₂).shareDist (uniformOfFintype (LinearKey P₂)) secret).map
            fun sh₂ =>
              (fun i => Fin.append (sh₁ i) (sh₂ i) : (i : Party) → LinearShare (P₁.or P₂) i) := by
  let e : LinearKey P₁ × LinearKey P₂ ≃ LinearKey (P₁.or P₂) :=
    Fin.appendEquiv P₁.tailDim P₂.tailDim
  rw [AccessScheme.shareDist, ← Cslib.Probability.PMF.uniformOfFintype_map_equiv e, PMF.map_comp,
    ← Cslib.Probability.PMF.uniformOfFintype_prod, PMF.map_bind]
  simp only [AccessScheme.shareDist, PMF.bind_map, PMF.map_comp, Function.comp_def]
  congr 1
  funext k₁
  congr 1
  funext k₂
  exact funext fun i => linearShare_or_eq_append P₁ P₂ k₁ k₂ secret i

/-- Share distribution of `P₁.and P₂`: sharing `secret` under a uniform key samples a uniform mask
`rSplit : F`, independently shares `secret - rSplit` under `P₁` and `rSplit` under `P₂`, and
concatenates each party's blocks. -/
theorem shareDist_linearUniformAccessScheme_and (P₁ P₂ : MonotoneSpanProgram F Party)
    [Fintype F] (secret : F) :
    (linearUniformAccessScheme (P₁.and P₂)).shareDist
        (uniformOfFintype (LinearKey (P₁.and P₂))) secret =
      (uniformOfFintype F).bind fun rSplit =>
        ((linearUniformAccessScheme P₁).shareDist
            (uniformOfFintype (LinearKey P₁)) (secret - rSplit)).bind fun sh₁ =>
          ((linearUniformAccessScheme P₂).shareDist
              (uniformOfFintype (LinearKey P₂)) rSplit).map
            fun sh₂ =>
              (fun i => Fin.append (sh₁ i) (sh₂ i) : (i : Party) → LinearShare (P₁.and P₂) i) := by
  let e : F × (LinearKey P₁ × LinearKey P₂) ≃ LinearKey (P₁.and P₂) :=
    ((Equiv.refl F).prodCongr (Fin.appendEquiv P₁.tailDim P₂.tailDim)).trans
      (Fin.consEquiv fun _ => F)
  rw [AccessScheme.shareDist, ← Cslib.Probability.PMF.uniformOfFintype_map_equiv e, PMF.map_comp,
    ← Cslib.Probability.PMF.uniformOfFintype_prod, PMF.map_bind]
  congr 1
  funext rSplit
  rw [PMF.map_comp, ← Cslib.Probability.PMF.uniformOfFintype_prod, PMF.map_bind]
  simp only [AccessScheme.shareDist, PMF.bind_map, PMF.map_comp, Function.comp_def]
  congr 1
  funext k₁
  congr 1
  funext k₂
  exact funext fun i => linearShare_and_eq_append P₁ P₂ rSplit k₁ k₂ secret i

end MSPDistributional

section PosFormulaMSP

open Cslib.Circuits.Boolean

variable {n : ℕ}

/-- The monotone span program of a positive formula, after Karchmer and Wigderson (1993): a
variable becomes `singleton`, and `∧` and `∨` become `and` and `or`. The field `F` is arbitrary. -/
@[expose] def posFormulaMSP (F : Type*) [Field F] :
    PosFormula n → MonotoneSpanProgram F (Fin n)
  | .var i => MonotoneSpanProgram.singleton F i
  | .and L R => (posFormulaMSP F L).and (posFormulaMSP F R)
  | .or L R => (posFormulaMSP F L).or (posFormulaMSP F R)

@[simp]
theorem posFormulaMSP_tailDim (F : Type*) [Field F] :
    ∀ φ : PosFormula n, (posFormulaMSP F φ).tailDim = φ.numAnd
  | .var _ => rfl
  | .and L R => by
      simp [posFormulaMSP, MonotoneSpanProgram.and, posFormulaMSP_tailDim F L,
        posFormulaMSP_tailDim F R]
  | .or L R => by
      simp [posFormulaMSP, MonotoneSpanProgram.or, posFormulaMSP_tailDim F L,
        posFormulaMSP_tailDim F R]

@[simp]
theorem posFormulaMSP_rowDim (F : Type*) [Field F] :
    ∀ (φ : PosFormula n) (p : Fin n), (posFormulaMSP F φ).rowDim p = φ.partyLeafCount p
  | .var i, p => by simp [posFormulaMSP, MonotoneSpanProgram.singleton, PosFormula.partyLeafCount,
      eq_comm]
  | .and L R, p => by
      simp [posFormulaMSP, posFormulaMSP_rowDim F L p, posFormulaMSP_rowDim F R p,
        PosFormula.partyLeafCount]
  | .or L R, p => by
      simp [posFormulaMSP, posFormulaMSP_rowDim F L p, posFormulaMSP_rowDim F R p,
        PosFormula.partyLeafCount]

/-- `posFormulaMSP F φ` accepts coalition `s` iff `φ.accessStructure.authorized s`. -/
@[simp]
theorem posFormulaMSP_accepts_iff (F : Type*) [Field F] :
    ∀ (φ : PosFormula n) (s : Finset (Fin n)),
      (posFormulaMSP F φ).Accepts s ↔ φ.accessStructure.authorized s
  | .var i, s => by
      simp [posFormulaMSP, MonotoneSpanProgram.singleton_accepts_iff, PosFormula.accessStructure]
  | .and L R, s => by
      simp [posFormulaMSP, MonotoneSpanProgram.and_accepts_iff, posFormulaMSP_accepts_iff F L s,
        posFormulaMSP_accepts_iff F R s, PosFormula.accessStructure]
  | .or L R, s => by
      simp [posFormulaMSP, MonotoneSpanProgram.or_accepts_iff, posFormulaMSP_accepts_iff F L s,
        posFormulaMSP_accepts_iff F R s, PosFormula.accessStructure]

/-- The access structure realized by `posFormulaMSP F φ` equals `φ.accessStructure`. -/
theorem posFormulaMSP_accessStructure (F : Type*) [Field F] (φ : PosFormula n) :
    (posFormulaMSP F φ).accessStructure = φ.accessStructure := by
  ext s
  exact posFormulaMSP_accepts_iff F φ s

/-- Per-party bijection between Benaloh–Leichter share trees `BenalohLeichter.Share F p φ` and
span-program share vectors `LinearShare (posFormulaMSP F φ) p`: the shares of the two subformulas
are concatenated. -/
@[expose] def posFormulaPartyShareEquiv (F : Type*) [Field F] :
    (φ : PosFormula n) → (p : Fin n) →
      BenalohLeichter.Share F p φ ≃ LinearShare (posFormulaMSP F φ) p
  | .var i, p =>
      if hp : p = i then
        have h1 : (posFormulaMSP F (.var i)).rowDim p = 1 := by
          simp [posFormulaMSP, MonotoneSpanProgram.singleton, hp]
        { toFun := fun sh _ => sh ⟨hp.symm⟩
          invFun := fun g _ => g (Fin.cast h1.symm 0)
          left_inv := fun sh => funext fun h => congrArg sh (Subsingleton.elim h ⟨hp.symm⟩)
          right_inv := fun g => funext fun r =>
            congrArg g (Fin.ext (by
              have hlt : r.val < 1 := h1 ▸ r.isLt
              have h0 : (Fin.cast h1.symm (0 : Fin 1)).val = 0 := rfl
              omega)) }
      else
        { toFun := fun _ r =>
            Fin.elim0 (r.cast (by simp [posFormulaMSP, MonotoneSpanProgram.singleton, hp]))
          invFun := fun _ ⟨h⟩ => absurd h.symm hp
          left_inv := fun _ => funext fun ⟨h⟩ => absurd h.symm hp
          right_inv := fun _ => funext fun r =>
            Fin.elim0 (r.cast (by simp [posFormulaMSP, MonotoneSpanProgram.singleton, hp])) }
  | .and L R, p | .or L R, p =>
      ((posFormulaPartyShareEquiv F L p).prodCongr (posFormulaPartyShareEquiv F R p)).trans
        (Fin.appendEquiv _ _)

/-- Bijection between full share profiles of `BenalohLeichter.uniformScheme φ F` and
`linearUniformAccessScheme (posFormulaMSP F φ)`. -/
@[expose] def posFormulaShareEquiv (F : Type*) [Field F] (φ : PosFormula n) :
    ((p : Fin n) → BenalohLeichter.Share F p φ) ≃
      ((p : Fin n) → LinearShare (posFormulaMSP F φ) p) :=
  Equiv.piCongrRight (posFormulaPartyShareEquiv F φ)

private theorem shareDist_linearUniformAccessScheme_posFormula_var (F : Type*) [Field F]
    [Fintype F] (i : Fin n) (secret : F) :
    (linearUniformAccessScheme (posFormulaMSP F (.var i))).shareDist
        (uniformOfFintype (LinearKey (posFormulaMSP F (.var i)))) secret =
      ((BenalohLeichter.uniformScheme (.var i) F).shareDist
          (uniformOfFintype (BenalohLeichter.Randomness F (.var i))) secret).map
        (posFormulaShareEquiv F (.var i)) := by
  let e : BenalohLeichter.Randomness F (.var i) ≃ LinearKey (posFormulaMSP F (.var i)) :=
    { toFun := fun _ => Fin.elim0
      invFun := fun _ => PUnit.unit
      left_inv := fun _ => rfl
      right_inv := fun k => funext fun j => Fin.elim0 j }
  rw [AccessScheme.shareDist, AccessScheme.shareDist,
    ← Cslib.Probability.PMF.uniformOfFintype_map_equiv e, PMF.map_comp, PMF.map_comp]
  congr 1
  funext r p s
  by_cases hp : p = i
  · have h1 :
        (linearUniformAccessScheme (posFormulaMSP F (.var i))).share (e r) secret p s = secret := by
      dsimp only [linearUniformAccessScheme, linearAccessScheme, AccessScheme.monoSources,
        linearShare]
      rw [Matrix.mulVec_apply, dotProduct, Finset.sum_eq_single 0
        (fun j _ hj => by
          have hz : (posFormulaMSP F (.var i)).tailDim = 0 := rfl
          exact (hj (Fin.ext (by have := j.isLt; omega))).elim)
        (fun h0 => (h0 (Finset.mem_univ 0)).elim), Matrix.row_apply, Fin.cons_zero]
      have hmat : (posFormulaMSP F (.var i)).matrix p s 0 = 1 := rfl
      rw [hmat, one_mul]
    have h2 :
        (posFormulaShareEquiv F (.var i)
            ((BenalohLeichter.uniformScheme (.var i) F).share r secret)) p s = secret := by
      change posFormulaPartyShareEquiv F (.var i) p
          (BenalohLeichter.share (F := .var i) r secret p) s = secret
      rw [posFormulaPartyShareEquiv.eq_1]
      simp only [hp, ↓reduceDIte, BenalohLeichter.share]
      rfl
    exact h1.trans h2.symm
  · exact Fin.elim0 (s.cast (by simp [posFormulaMSP, MonotoneSpanProgram.singleton, hp]))

private theorem posFormulaShareEquiv_and (F : Type*) [Field F] (L R : PosFormula n)
    (rSplit : F) (rL : BenalohLeichter.Randomness F L) (rR : BenalohLeichter.Randomness F R)
    (secret : F) :
    posFormulaShareEquiv F (L.and R)
        (BenalohLeichter.share (F := L.and R) (secret - rSplit, rL, rR) secret) =
      fun p => Fin.append
        (posFormulaShareEquiv F L (BenalohLeichter.share (F := L) rL (secret - rSplit)) p)
        (posFormulaShareEquiv F R (BenalohLeichter.share (F := R) rR rSplit) p) := by
  funext p
  change Fin.append
      (posFormulaPartyShareEquiv F L p (BenalohLeichter.share (F := L) rL (secret - rSplit) p))
      (posFormulaPartyShareEquiv F R p
        (BenalohLeichter.share (F := R) rR (secret - (secret - rSplit)) p)) = _
  rw [sub_sub_cancel]
  rfl

private theorem benalohLeichter_shareDist_or (F : Type*) [Field F] [Fintype F]
    (L R : PosFormula n) (secret : F) :
    ((BenalohLeichter.uniformScheme (L.or R) F).shareDist
        (uniformOfFintype (BenalohLeichter.Randomness F (L.or R))) secret).map
      (posFormulaShareEquiv F (L.or R)) =
      (((BenalohLeichter.uniformScheme L F).shareDist
          (uniformOfFintype (BenalohLeichter.Randomness F L)) secret).map
        (posFormulaShareEquiv F L)).bind fun sh₁ =>
        (((BenalohLeichter.uniformScheme R F).shareDist
            (uniformOfFintype (BenalohLeichter.Randomness F R)) secret).map
          (posFormulaShareEquiv F R)).map
          fun sh₂ =>
            (fun i => Fin.append (sh₁ i) (sh₂ i) :
              (i : Fin n) → LinearShare ((posFormulaMSP F L).or (posFormulaMSP F R)) i) := by
  let e : BenalohLeichter.Randomness F L × BenalohLeichter.Randomness F R ≃
      BenalohLeichter.Randomness F (L.or R) := Equiv.refl _
  rw [AccessScheme.shareDist, ← Cslib.Probability.PMF.uniformOfFintype_map_equiv e, PMF.map_comp,
    PMF.map_comp, ← Cslib.Probability.PMF.uniformOfFintype_prod, PMF.map_bind]
  simp only [AccessScheme.shareDist, PMF.bind_map, PMF.map_comp, Function.comp_def]
  rfl

private theorem benalohLeichter_shareDist_and (F : Type*) [Field F] [Fintype F]
    (L R : PosFormula n) (secret : F) :
    ((BenalohLeichter.uniformScheme (L.and R) F).shareDist
        (uniformOfFintype (BenalohLeichter.Randomness F (L.and R))) secret).map
      (posFormulaShareEquiv F (L.and R)) =
      (uniformOfFintype F).bind fun rSplit =>
        (((BenalohLeichter.uniformScheme L F).shareDist
            (uniformOfFintype (BenalohLeichter.Randomness F L)) (secret - rSplit)).map
          (posFormulaShareEquiv F L)).bind fun sh₁ =>
          (((BenalohLeichter.uniformScheme R F).shareDist
              (uniformOfFintype (BenalohLeichter.Randomness F R)) rSplit).map
            (posFormulaShareEquiv F R)).map
            fun sh₂ =>
              (fun i => Fin.append (sh₁ i) (sh₂ i) :
                (i : Fin n) → LinearShare ((posFormulaMSP F L).and (posFormulaMSP F R)) i) := by
  let e : F × (BenalohLeichter.Randomness F L × BenalohLeichter.Randomness F R) ≃
      BenalohLeichter.Randomness F (L.and R) := Equiv.refl _
  rw [AccessScheme.shareDist, ← Cslib.Probability.PMF.uniformOfFintype_map_equiv e, PMF.map_comp,
    PMF.map_comp, ← Cslib.Probability.PMF.uniformOfFintype_prod, PMF.map_bind,
    ← Cslib.Probability.PMF.uniformOfFintype_bind_equiv (Equiv.subLeft secret)]
  congr 1
  funext rSplit
  rw [PMF.map_comp, ← Cslib.Probability.PMF.uniformOfFintype_prod, PMF.map_bind]
  simp only [AccessScheme.shareDist, PMF.bind_map, PMF.map_comp, Function.comp_def]
  congr 1
  funext rL
  congr 1
  funext rR
  exact posFormulaShareEquiv_and F L R rSplit rL rR secret

/-- Over a finite field `F`, uniform linear secret sharing on the span program `posFormulaMSP F φ`
has the share distribution of `BenalohLeichter.uniformScheme φ F`, relabeled by
`posFormulaShareEquiv F φ`. -/
theorem shareDist_linearUniformAccessScheme_posFormula (F : Type*) [Field F] [Fintype F] :
    ∀ (φ : PosFormula n) (secret : F),
      (linearUniformAccessScheme (posFormulaMSP F φ)).shareDist
          (uniformOfFintype (LinearKey (posFormulaMSP F φ))) secret =
        ((BenalohLeichter.uniformScheme φ F).shareDist
            (uniformOfFintype (BenalohLeichter.Randomness F φ)) secret).map
          (posFormulaShareEquiv F φ)
  | .var i, secret => shareDist_linearUniformAccessScheme_posFormula_var F i secret
  | .or L R, secret => by
      change (linearUniformAccessScheme ((posFormulaMSP F L).or (posFormulaMSP F R))).shareDist
          (uniformOfFintype _) secret = _
      rw [shareDist_linearUniformAccessScheme_or,
        shareDist_linearUniformAccessScheme_posFormula F L secret,
        shareDist_linearUniformAccessScheme_posFormula F R secret]
      exact (benalohLeichter_shareDist_or F L R secret).symm
  | .and L R, secret => by
      change (linearUniformAccessScheme ((posFormulaMSP F L).and (posFormulaMSP F R))).shareDist
          (uniformOfFintype _) secret = _
      rw [shareDist_linearUniformAccessScheme_and]
      refine Eq.trans ?_ (benalohLeichter_shareDist_and F L R secret).symm
      congr 1
      funext rSplit
      rw [shareDist_linearUniformAccessScheme_posFormula F L (secret - rSplit),
        shareDist_linearUniformAccessScheme_posFormula F R rSplit]

end PosFormulaMSP

end Cslib.Crypto.Protocols.SecretSharing
