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
public import CslibFrontier.Probability.PMF.Uniform
public import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Field
import Mathlib.LinearAlgebra.Span.Basic

/-!
# Massey Linear-Code Secret Sharing and Span Program Composition Bridges

This module connects Massey's linear-code secret sharing scheme (Massey, 1993; [BonehShoup2023],
Section 22.5.2, pp. 978–982) and Karchmer–Wigderson monotone span program composition
(`CslibFrontier.Computability.Circuit.SpanProgram.Composition`, after Karchmer and Wigderson,
1993) to `Cslib.Crypto.Protocols.SecretSharing.AccessScheme` and
`Cslib.Crypto.Protocols.SecretSharing.BenalohLeichter`:

1. **Massey's code-based LSSS (algebraic and distributional):** given a generator matrix
   `G : Matrix (Fin k) (Fin (n + 1)) F` over a field `F`, column `0` represents the secret
   coordinate and columns `1, …, n` (`i.succ` for `i : Fin n`) represent the `n` parties.
   - `masseyAccessStructure G` characterizes authorized coalitions `A : Finset (Fin n)` by
     `masseyTargetCol G ∈ span {masseyPartyCol G i | i ∈ A}`.
   - `massey_codeword_reconstruct`, `massey_authorized_iff_exists_dualCodeword`, and
     `isMinimalAuthorized_iff_existsUnique_minimalDualCodeword` prove spanning reconstruction,
     the dual-code authorization criterion, and the minimal-coalition / minimal-dual-codeword
     bijection.
   - `masseyMSP` embeds any non-degenerate generator matrix (`masseyTargetCol G ≠ 0`) as a
     `MonotoneSpanProgram F (Fin n)` with `(masseyMSP G h).accessStructure =
     masseyAccessStructure G` realizing codewords of `G` via `linearShare`.
   - `masseyAccessScheme` and `masseyUniformAccessScheme` give the native code-based
     `AccessScheme` over `MasseyNullKey G := {u : Fin k → F | (u ᵥ* G) 0 = 0}` with universal
     correctness and translation-invariant / uniform perfect privacy; `masseyCodewordDist`
     samples uniformly from `masseySecretVectorFinset G secret` (cardinality `|F| ^ (k - 1)`),
     and `shareDist_masseyUniformAccessScheme_eq_masseyCodewordDist`,
     `shareDist_masseyMSP_eq_masseyCodewordDist`, and `viewDist_masseyMSP_eq_viewDist_masseyUniform`
     show exact `PMF` agreement between native codeword sampling and `masseyMSP`.

2. **Distributional span-program composition and `PosFormula` compilation:**
   - `or_accessStructure`, `and_accessStructure`, `linearShare_or_inl`, `linearShare_or_inr`,
     `linearShare_and_inl`, and `linearShare_and_inr` lift `MonotoneSpanProgram.or` and `.and`
     to `AccessStructure` and `linearShare`.
   - `shareDist_linearUniformAccessScheme_or`, `shareDist_linearUniformAccessScheme_and`,
     `viewDist_linearUniformAccessScheme_or`, and `viewDist_linearUniformAccessScheme_and` give
     exact `PMF` share- and view-splitting laws under `linearUniformAccessScheme`.
   - `posFormulaMSP F φ` compiles any `PosFormula n` over **every** field `F` (including
     `ZMod 2`, without any field-size lower bound) to a `MonotoneSpanProgram F (Fin n)` with
     `tailDim = φ.numAnd`, `rowDim p = φ.partyLeafCount p`, and `accessStructure =
     φ.accessStructure`, and `shareDist_linearUniformAccessScheme_posFormula` proves exact
     distributional equivalence with `BenalohLeichter.uniformScheme φ F`.

## Scope

* No primary-source theorem, section, or page locators in Massey (1993) or Karchmer and Wigderson
  (1993) are claimed here, and no endpoint is registered in `CslibFrontierResults/`.
* `linearReconstruct` and `masseyReconstruct` select reconstruction weights via `Classical.choose`
  and carry no efficiency certificate (#5293). Over infinite fields `F` with `k ≥ 2` (or
  `P.tailDim ≥ 1`), `SourceClass.translationInvariant = ∅`, so `masseyAccessScheme` and
  `linearAccessScheme` only have nontrivial privacy over finite fields (`masseyUniformAccessScheme`,
  `linearUniformAccessScheme`).

## Main definitions

* `Cslib.Crypto.Protocols.SecretSharing.masseyTargetCol`,
  `Cslib.Crypto.Protocols.SecretSharing.masseyPartyCol`,
  `Cslib.Crypto.Protocols.SecretSharing.masseyDualSupport`,
  `Cslib.Crypto.Protocols.SecretSharing.IsMasseyDualCodeword`,
  `Cslib.Crypto.Protocols.SecretSharing.IsMinimalDualCodeword`: code columns and normalized dual
  codewords.
* `Cslib.Crypto.Protocols.SecretSharing.masseyAccessStructure`,
  `Cslib.Crypto.Protocols.SecretSharing.masseyMSPMatrix`,
  `Cslib.Crypto.Protocols.SecretSharing.masseyMSP`: linear-code access structure and MSP embedding.
* `Cslib.Crypto.Protocols.SecretSharing.masseySecretVectors`,
  `Cslib.Crypto.Protocols.SecretSharing.masseySecretVectorFinset`,
  `Cslib.Crypto.Protocols.SecretSharing.MasseyNullKey`,
  `Cslib.Crypto.Protocols.SecretSharing.masseyShare`,
  `Cslib.Crypto.Protocols.SecretSharing.masseyReconstruct`,
  `Cslib.Crypto.Protocols.SecretSharing.masseyAccessScheme`,
  `Cslib.Crypto.Protocols.SecretSharing.masseyUniformAccessScheme`,
  `Cslib.Crypto.Protocols.SecretSharing.masseyCodewordDist`: native code-based `AccessScheme`
  and uniform codeword distribution.
* `Cslib.Crypto.Protocols.SecretSharing.combineMSPShares`,
  `Cslib.Crypto.Protocols.SecretSharing.combineMSPView`,
  `Cslib.Crypto.Protocols.SecretSharing.posFormulaMSP`,
  `Cslib.Crypto.Protocols.SecretSharing.posFormulaShareEquiv`: compositional share combinators
  and positive-formula MSP compiler.

## Main results

* `Cslib.Crypto.Protocols.SecretSharing.masseyAccessStructure_authorized_iff_exists_weights`,
  `Cslib.Crypto.Protocols.SecretSharing.massey_codeword_reconstruct`,
  `Cslib.Crypto.Protocols.SecretSharing.massey_authorized_iff_exists_dualCodeword`,
  `Cslib.Crypto.Protocols.SecretSharing.isMinimalAuthorized_iff_existsUnique_minimalDualCodeword`:
  Massey's spanning and dual-code characterizations.
* `Cslib.Crypto.Protocols.SecretSharing.masseyMSP_accepts_iff`,
  `Cslib.Crypto.Protocols.SecretSharing.masseyMSP_accessStructure`,
  `Cslib.Crypto.Protocols.SecretSharing.masseyCodeword_of_linearShare`,
  `Cslib.Crypto.Protocols.SecretSharing.linearShare_of_masseyCodeword`: codeword / `linearShare`
  correspondence.
* `Cslib.Crypto.Protocols.SecretSharing.card_masseyNullKey`,
  `Cslib.Crypto.Protocols.SecretSharing.card_masseySecretVectorFinset`,
  `Cslib.Crypto.Protocols.SecretSharing.shareDist_masseyUniformAccessScheme_eq_masseyCodewordDist`,
  `Cslib.Crypto.Protocols.SecretSharing.shareDist_masseyMSP_eq_masseyCodewordDist`,
  `Cslib.Crypto.Protocols.SecretSharing.viewDist_masseyMSP_eq_viewDist_masseyUniform`:
  codeword cardinality (`|F| ^ (k - 1)`) and exact `PMF` equivalence between code-based Massey
  sharing and `masseyMSP`.
* `Cslib.Crypto.Protocols.SecretSharing.shareDist_linearUniformAccessScheme_or`,
  `Cslib.Crypto.Protocols.SecretSharing.shareDist_linearUniformAccessScheme_and`,
  `Cslib.Crypto.Protocols.SecretSharing.viewDist_linearUniformAccessScheme_or`,
  `Cslib.Crypto.Protocols.SecretSharing.viewDist_linearUniformAccessScheme_and`: distributional
  share- and view-splitting laws for span-program `or` and `and`.
* `Cslib.Crypto.Protocols.SecretSharing.posFormulaMSP_tailDim`,
  `Cslib.Crypto.Protocols.SecretSharing.posFormulaMSP_rowDim`,
  `Cslib.Crypto.Protocols.SecretSharing.posFormulaMSP_accessStructure`,
  `Cslib.Crypto.Protocols.SecretSharing.shareDist_linearUniformAccessScheme_posFormula`:
  exact parameter matching and distributional equivalence with `BenalohLeichter.uniformScheme`.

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

/-- Every `linearShare (masseyMSP G htarget) ρ secret` realizes an actual codeword `u ᵥ* G` of
`G` with `(u ᵥ* G) 0 = secret` and `(u ᵥ* G) i.succ = linearShare ... i ⟨0, Nat.zero_lt_one⟩`. -/
theorem masseyCodeword_of_linearShare (G : Matrix (Fin k) (Fin (n + 1)) F)
    (htarget : masseyTargetCol G ≠ 0) (ρ : LinearKey (masseyMSP G htarget)) (secret : F) :
    ∃ u : Fin k → F,
      (u ᵥ* G) 0 = secret ∧
        ∀ i : Fin n,
          (u ᵥ* G) i.succ =
            linearShare (masseyMSP G htarget) ρ secret i ⟨0, Nat.zero_lt_one⟩ := by
  let e := masseyCoordEquiv G htarget
  let v : Fin ((masseyMSP G htarget).tailDim + 1) → F := Fin.cons (α := fun _ => F) secret ρ
  let u : Fin k → F := fun r => dotProduct v (e (Pi.single r 1))
  have hdot : ∀ x : Fin k → F, dotProduct u x = dotProduct (e x) v := by
    intro x
    calc
      dotProduct u x
        = ∑ r : Fin k, x r * dotProduct v (e (Pi.single r 1)) := by
            refine Finset.sum_congr rfl fun r _ => mul_comm _ _
      _ = dotProduct v (∑ r : Fin k, x r • e (Pi.single r 1)) := by
            simp only [dotProduct_sum, dotProduct_smul, smul_eq_mul]
      _ = dotProduct v (e (∑ r : Fin k, x r • Pi.single r 1)) := by
            simp only [map_sum, map_smul]
      _ = dotProduct (e x) v := by
            rw [← pi_eq_sum_univ' x, dotProduct_comm]
  refine ⟨u, ?_, fun i => ?_⟩
  · change dotProduct u (masseyTargetCol G) = secret
    rw [hdot, masseyCoordEquiv_target, MonotoneSpanProgram.target, single_one_dotProduct]
    rfl
  · change dotProduct u (masseyPartyCol G i) =
      dotProduct ((masseyMSP G htarget).matrix i ⟨0, Nat.zero_lt_one⟩)
        (Fin.cons (α := fun _ => F) secret ρ)
    rw [hdot, masseyCoordEquiv_partyCol]

/-- Conversely, every codeword `u ᵥ* G` of `G` arises from a `(secret, ρ)` pair of
`masseyMSP G htarget`. -/
theorem linearShare_of_masseyCodeword (G : Matrix (Fin k) (Fin (n + 1)) F)
    (htarget : masseyTargetCol G ≠ 0) (u : Fin k → F) :
    ∃ (secret : F) (ρ : LinearKey (masseyMSP G htarget)),
      (u ᵥ* G) 0 = secret ∧
        ∀ i : Fin n,
          linearShare (masseyMSP G htarget) ρ secret i ⟨0, Nat.zero_lt_one⟩ =
            (u ᵥ* G) i.succ := by
  let e := masseyCoordEquiv G htarget
  let v : Fin ((masseyMSP G htarget).tailDim + 1) → F :=
    fun j => dotProduct (e.symm (Pi.single j 1)) u
  let secret : F := v 0
  let ρ : LinearKey (masseyMSP G htarget) := Fin.tail v
  have hv_cons : Fin.cons (α := fun _ => F) secret ρ = v := Fin.cons_self_tail v
  have hdot : ∀ y : Fin ((masseyMSP G htarget).tailDim + 1) → F,
      dotProduct y v = dotProduct (e.symm y) u := by
    intro y
    calc
      dotProduct y v
        = ∑ j, y j * dotProduct (e.symm (Pi.single j 1)) u := rfl
      _ = dotProduct (∑ j, y j • e.symm (Pi.single j 1)) u := by
            simp only [sum_dotProduct, smul_dotProduct, smul_eq_mul]
      _ = dotProduct (e.symm (∑ j, y j • Pi.single j 1)) u := by
            simp only [map_sum, map_smul]
      _ = dotProduct (e.symm y) u := by rw [← pi_eq_sum_univ' y]
  refine ⟨secret, ρ, ?_, fun i => ?_⟩
  · change dotProduct u (masseyTargetCol G) = v 0
    have h0 : v 0 = dotProduct u (e.symm (masseyMSP G htarget).target) := by
      rw [dotProduct_comm]
      rfl
    rw [h0, ← masseyCoordEquiv_target G htarget, LinearEquiv.symm_apply_apply]
  · change dotProduct ((masseyMSP G htarget).matrix i ⟨0, Nat.zero_lt_one⟩)
        (Fin.cons (α := fun _ => F) secret ρ) =
      dotProduct u (masseyPartyCol G i)
    rw [hv_cons, ← masseyCoordEquiv_partyCol G htarget i, hdot, LinearEquiv.symm_apply_apply,
      dotProduct_comm]

end MasseyToMSP

section MasseyDistributional

/-- Set of encoding row vectors `u : Fin k → F` whose codeword encodes `secret` at coordinate
`0`. -/
@[expose] def masseySecretVectors (G : Matrix (Fin k) (Fin (n + 1)) F) (secret : F) :
    Set (Fin k → F) :=
  { u | (u ᵥ* G) 0 = secret }

@[simp]
theorem mem_masseySecretVectors (G : Matrix (Fin k) (Fin (n + 1)) F) (u : Fin k → F)
    (secret : F) :
    u ∈ masseySecretVectors G secret ↔ (u ᵥ* G) 0 = secret :=
  Iff.rfl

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

/-- Canonical encoding row vector whose codeword satisfies `(u ᵥ* G) 0 = 1`. -/
@[expose] noncomputable def masseyUnitVec (G : Matrix (Fin k) (Fin (n + 1)) F)
    (htarget : masseyTargetCol G ≠ 0) : Fin k → F :=
  let r := Classical.choose (Function.ne_iff.mp htarget)
  Pi.single r (G r 0)⁻¹

/-- The canonical unit encoding vector places `1` in coordinate `0` of its codeword. -/
theorem masseyUnitVec_vecMul_zero (G : Matrix (Fin k) (Fin (n + 1)) F)
    (htarget : masseyTargetCol G ≠ 0) :
    (masseyUnitVec G htarget ᵥ* G) 0 = 1 := by
  classical
  let r := Classical.choose (Function.ne_iff.mp htarget)
  have hr : G r 0 ≠ 0 := Classical.choose_spec (Function.ne_iff.mp htarget)
  change ∑ i : Fin k, Pi.single (M := fun _ => F) r (G r 0)⁻¹ i * G i 0 = 1
  rw [Finset.sum_eq_single r
    (fun i _ hi => by simp [Pi.single_eq_of_ne hi])
    (fun h => (h (Finset.mem_univ r)).elim),
    Pi.single_eq_same, inv_mul_cancel₀ hr]

/-- Submodule of encoding vectors `u : Fin k → F` whose codeword has secret coordinate `0`. -/
@[expose] def masseyNullSubmodule (G : Matrix (Fin k) (Fin (n + 1)) F) :
    Submodule F (Fin k → F) where
  carrier := { u | (u ᵥ* G) 0 = 0 }
  zero_mem' := by simp
  add_mem' {u v} hu hv := by
    change ((u + v) ᵥ* G) 0 = 0
    rw [Matrix.add_vecMul, Pi.add_apply, hu, hv, add_zero]
  smul_mem' c {u} hu := by
    change ((c • u) ᵥ* G) 0 = 0
    rw [Matrix.smul_vecMul, Pi.smul_apply, smul_eq_mul, hu, mul_zero]

/-- Key space for Massey's code-based secret sharing: row vectors encoding a `0` secret. -/
abbrev MasseyNullKey (G : Matrix (Fin k) (Fin (n + 1)) F) : Type _ :=
  ↥(masseyNullSubmodule G)

@[simp]
theorem mem_masseyNullSubmodule (G : Matrix (Fin k) (Fin (n + 1)) F) (u : Fin k → F) :
    u ∈ masseyNullSubmodule G ↔ (u ᵥ* G) 0 = 0 :=
  Iff.rfl

instance (G : Matrix (Fin k) (Fin (n + 1)) F) [DecidableEq F] :
    DecidablePred (· ∈ masseyNullSubmodule G) := fun u =>
  decidable_of_iff ((u ᵥ* G) 0 = 0) (mem_masseyNullSubmodule G u).symm

private noncomputable def masseyAdjointEquiv (G : Matrix (Fin k) (Fin (n + 1)) F)
    (htarget : masseyTargetCol G ≠ 0) :
    (Fin k → F) ≃ₗ[F] (Fin ((masseyMSP G htarget).tailDim + 1) → F) where
  toFun u j := dotProduct ((masseyCoordEquiv G htarget).symm (Pi.single j 1)) u
  invFun v r := dotProduct v (masseyCoordEquiv G htarget (Pi.single r 1))
  map_add' u₁ u₂ := by ext j; simp [dotProduct_add]
  map_smul' c u := by ext j; simp [dotProduct_smul]
  left_inv u := by
    let e := masseyCoordEquiv G htarget
    let v : Fin ((masseyMSP G htarget).tailDim + 1) → F :=
      fun j => dotProduct (e.symm (Pi.single j 1)) u
    have hdot : ∀ y : Fin ((masseyMSP G htarget).tailDim + 1) → F,
        dotProduct y v = dotProduct (e.symm y) u := fun y => by
      calc dotProduct y v = ∑ j, y j * dotProduct (e.symm (Pi.single j 1)) u := rfl
        _ = dotProduct (∑ j, y j • e.symm (Pi.single j 1)) u := by
              simp only [sum_dotProduct, smul_dotProduct, smul_eq_mul]
        _ = dotProduct (e.symm (∑ j, y j • Pi.single j 1)) u := by simp only [map_sum, map_smul]
        _ = dotProduct (e.symm y) u := by rw [← pi_eq_sum_univ' y]
    ext r
    change dotProduct v (e (Pi.single r 1)) = u r
    rw [dotProduct_comm, hdot, LinearEquiv.symm_apply_apply, single_one_dotProduct]
  right_inv v := by
    let e := masseyCoordEquiv G htarget
    let u : Fin k → F := fun r => dotProduct v (e (Pi.single r 1))
    have hdot : ∀ x : Fin k → F, dotProduct u x = dotProduct (e x) v := fun x => by
      calc dotProduct u x = ∑ r, x r * dotProduct v (e (Pi.single r 1)) :=
            Finset.sum_congr rfl fun r _ => mul_comm _ _
        _ = dotProduct v (∑ r, x r • e (Pi.single r 1)) := by
              simp only [dotProduct_sum, dotProduct_smul, smul_eq_mul]
        _ = dotProduct v (e (∑ r, x r • Pi.single r 1)) := by simp only [map_sum, map_smul]
        _ = dotProduct (e x) v := by rw [← pi_eq_sum_univ' x, dotProduct_comm]
    ext j
    change dotProduct (e.symm (Pi.single j 1)) u = v j
    rw [dotProduct_comm, hdot, LinearEquiv.apply_symm_apply, single_one_dotProduct]

private theorem masseyAdjointEquiv_apply_zero (G : Matrix (Fin k) (Fin (n + 1)) F)
    (htarget : masseyTargetCol G ≠ 0) (u : Fin k → F) :
    masseyAdjointEquiv G htarget u 0 = (u ᵥ* G) 0 := by
  have hsingle : (Pi.single (0 : Fin ((masseyMSP G htarget).tailDim + 1)) (1 : F)) =
      (masseyMSP G htarget).target := rfl
  change dotProduct ((masseyCoordEquiv G htarget).symm (Pi.single 0 1)) u =
    dotProduct u (masseyTargetCol G)
  rw [hsingle, ← masseyCoordEquiv_target G htarget, LinearEquiv.symm_apply_apply, dotProduct_comm]

private theorem masseyAdjointEquiv_party (G : Matrix (Fin k) (Fin (n + 1)) F)
    (htarget : masseyTargetCol G ≠ 0) (u : Fin k → F) (i : Fin n) :
    dotProduct ((masseyMSP G htarget).matrix i ⟨0, Nat.zero_lt_one⟩)
        (masseyAdjointEquiv G htarget u) = (u ᵥ* G) i.succ := by
  let e := masseyCoordEquiv G htarget
  have hdot : ∀ y : Fin ((masseyMSP G htarget).tailDim + 1) → F,
      dotProduct y (masseyAdjointEquiv G htarget u) = dotProduct (e.symm y) u := fun y => by
    calc dotProduct y (masseyAdjointEquiv G htarget u)
        = ∑ j, y j * dotProduct (e.symm (Pi.single j 1)) u := rfl
      _ = dotProduct (∑ j, y j • e.symm (Pi.single j 1)) u := by
            simp only [sum_dotProduct, smul_dotProduct, smul_eq_mul]
      _ = dotProduct (e.symm (∑ j, y j • Pi.single j 1)) u := by simp only [map_sum, map_smul]
      _ = dotProduct (e.symm y) u := by rw [← pi_eq_sum_univ' y]
  rw [hdot, ← masseyCoordEquiv_partyCol G htarget i, LinearEquiv.symm_apply_apply, dotProduct_comm]
  rfl

private noncomputable def masseyNullKeyEquivLinearKey (G : Matrix (Fin k) (Fin (n + 1)) F)
    (htarget : masseyTargetCol G ≠ 0) :
    MasseyNullKey G ≃ₗ[F] LinearKey (masseyMSP G htarget) where
  toFun u := Fin.tail (masseyAdjointEquiv G htarget u.val)
  invFun ρ := ⟨(masseyAdjointEquiv G htarget).symm (Fin.cons 0 ρ), by
    rw [mem_masseyNullSubmodule, ← masseyAdjointEquiv_apply_zero G htarget,
      LinearEquiv.apply_symm_apply, Fin.cons_zero]⟩
  map_add' u₁ u₂ := by ext j; simp [Fin.tail]
  map_smul' c u := by ext j; simp [Fin.tail]
  left_inv u := Subtype.ext (by
    have h0 : masseyAdjointEquiv G htarget u.val 0 = 0 := by
      rw [masseyAdjointEquiv_apply_zero]
      exact u.property
    apply (masseyAdjointEquiv G htarget).injective
    rw [LinearEquiv.apply_symm_apply, ← h0, Fin.cons_self_tail])
  right_inv ρ := by simp

/-- The null-key subspace `MasseyNullKey G` has cardinality `|F| ^ (k - 1)` when `masseyTargetCol G
≠ 0`. -/
theorem card_masseyNullKey (G : Matrix (Fin k) (Fin (n + 1)) F)
    (htarget : masseyTargetCol G ≠ 0) [Fintype F] [DecidableEq F] :
    Fintype.card (MasseyNullKey G) = Fintype.card F ^ (k - 1) := by
  rw [Fintype.card_congr (masseyNullKeyEquivLinearKey G htarget).toEquiv, Fintype.card_fun,
    Fintype.card_fin]
  rfl

/-- Bijection between `MasseyNullKey G` and `masseySecretVectorFinset G secret` given by adding
`secret • masseyUnitVec G htarget`. -/
noncomputable def masseyNullKeyEquivSecretVectors (G : Matrix (Fin k) (Fin (n + 1)) F)
    (htarget : masseyTargetCol G ≠ 0) [Fintype F] [DecidableEq F] (secret : F) :
    MasseyNullKey G ≃ masseySecretVectorFinset G secret where
  toFun r := ⟨r.val + secret • masseyUnitVec G htarget, by
    rw [mem_masseySecretVectorFinset, Matrix.add_vecMul, Matrix.smul_vecMul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, r.property, masseyUnitVec_vecMul_zero, mul_one, zero_add]⟩
  invFun u := ⟨u.val - secret • masseyUnitVec G htarget, by
    rw [mem_masseyNullSubmodule, Matrix.sub_vecMul, Matrix.smul_vecMul, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, (mem_masseySecretVectorFinset G u.val secret).mp u.property,
      masseyUnitVec_vecMul_zero, mul_one, sub_self]⟩
  left_inv r := Subtype.ext (add_sub_cancel_right r.val _)
  right_inv u := Subtype.ext (sub_add_cancel u.val _)

/-- Every secret value admits at least one encoding vector when `masseyTargetCol G ≠ 0`. -/
theorem masseySecretVectorFinset_nonempty (G : Matrix (Fin k) (Fin (n + 1)) F)
    (htarget : masseyTargetCol G ≠ 0) [Fintype F] [DecidableEq F] (secret : F) :
    (masseySecretVectorFinset G secret).Nonempty :=
  ⟨secret • masseyUnitVec G htarget, by
    rw [mem_masseySecretVectorFinset, Matrix.smul_vecMul, Pi.smul_apply, smul_eq_mul,
      masseyUnitVec_vecMul_zero, mul_one]⟩

/-- Exactly `|F| ^ (k - 1)` encoding vectors in `Fin k → F` encode any given `secret : F`. -/
theorem card_masseySecretVectorFinset (G : Matrix (Fin k) (Fin (n + 1)) F)
    (htarget : masseyTargetCol G ≠ 0) [Fintype F] [DecidableEq F] (secret : F) :
    (masseySecretVectorFinset G secret).card = Fintype.card F ^ (k - 1) := by
  rw [← Fintype.card_coe, ← Fintype.card_congr (masseyNullKeyEquivSecretVectors G htarget secret),
    card_masseyNullKey G htarget]

/-- Native Massey code-based secret-sharing function: adds `secret • masseyUnitVec G htarget` to a
null-secret key `r : MasseyNullKey G` and reads columns `1, …, n` of the codeword. -/
@[expose] noncomputable def masseyShare (G : Matrix (Fin k) (Fin (n + 1)) F)
    (htarget : masseyTargetCol G ≠ 0) (r : MasseyNullKey G) (secret : F) (i : Fin n) : F :=
  ((r.val + secret • masseyUnitVec G htarget) ᵥ* G) i.succ

/-- Native Massey codeword reconstruction from spanning-column weights chosen via
`Classical.choose`. -/
@[expose] noncomputable def masseyReconstruct (G : Matrix (Fin k) (Fin (n + 1)) F)
    (s : Finset (Fin n)) (v : (i : s) → F) : F :=
  open scoped Classical in
  if h : (masseyAccessStructure G).authorized s then
    let w := Classical.choose ((masseyAccessStructure_authorized_iff_exists_weights G s).mp h)
    ∑ i : s, w i * v i
  else 0

theorem masseyReconstruct_masseyShare (G : Matrix (Fin k) (Fin (n + 1)) F)
    (htarget : masseyTargetCol G ≠ 0) (r : MasseyNullKey G) (secret : F) {s : Finset (Fin n)}
    (hs : (masseyAccessStructure G).authorized s) :
    masseyReconstruct G s (fun i => masseyShare G htarget r secret i.val) = secret := by
  classical
  simp only [masseyReconstruct, hs, ↓reduceDIte]
  let w := Classical.choose ((masseyAccessStructure_authorized_iff_exists_weights G s).mp hs)
  have hw : ∑ i : s, w i • masseyPartyCol G i.val = masseyTargetCol G :=
    Classical.choose_spec ((masseyAccessStructure_authorized_iff_exists_weights G s).mp hs)
  have h0 : ((r.val + secret • masseyUnitVec G htarget) ᵥ* G) 0 = secret := by
    rw [Matrix.add_vecMul, Matrix.smul_vecMul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      r.property, masseyUnitVec_vecMul_zero, mul_one, zero_add]
  change ∑ i : s, w i * ((r.val + secret • masseyUnitVec G htarget) ᵥ* G) i.val.succ = secret
  rw [massey_codeword_reconstruct G w hw, h0]

/-- Unauthorized coalitions have identically distributed views under any translation-invariant key
source on `MasseyNullKey G`. -/
theorem masseyView_eq_of_not_authorized (G : Matrix (Fin k) (Fin (n + 1)) F)
    (htarget : masseyTargetCol G ≠ 0) {P : PMF (MasseyNullKey G)}
    (hP : P ∈ SourceClass.translationInvariant (MasseyNullKey G))
    {s : Finset (Fin n)} (hs : ¬ (masseyAccessStructure G).authorized s) (m₀ m₁ : F) :
    AccessStructure.viewDistOf P (masseyShare G htarget) s m₀ =
      AccessStructure.viewDistOf P (masseyShare G htarget) s m₁ := by
  have hs' : ¬ (masseyMSP G htarget).Accepts s := by
    simpa [masseyMSP_accepts_iff] using hs
  obtain ⟨v, hv0, hv_null⟩ := (masseyMSP G htarget).exists_nullVector_of_not_accepts hs'
  let u₀ : Fin k → F := (masseyAdjointEquiv G htarget).symm v
  have hu₀0 : (u₀ ᵥ* G) 0 = 1 := by
    rw [← masseyAdjointEquiv_apply_zero G htarget, LinearEquiv.apply_symm_apply, hv0]
  have hu₀_s : ∀ i ∈ s, (u₀ ᵥ* G) i.succ = 0 := fun i hi => by
    rw [← masseyAdjointEquiv_party G htarget u₀ i, LinearEquiv.apply_symm_apply]
    exact congrFun (hv_null i hi) ⟨0, Nat.zero_lt_one⟩
  let δ : MasseyNullKey G := ⟨(m₀ - m₁) • (masseyUnitVec G htarget - u₀), by
    rw [mem_masseyNullSubmodule, Matrix.smul_vecMul, Pi.smul_apply, smul_eq_mul,
      Matrix.sub_vecMul, Pi.sub_apply, masseyUnitVec_vecMul_zero, hu₀0, sub_self, mul_zero]⟩
  refine AccessStructure.viewDistOf_eq_of_map_add_eq (hP δ) fun r => funext fun i => ?_
  have hvec : (r + δ).val + m₁ • masseyUnitVec G htarget =
      (r.val + m₀ • masseyUnitVec G htarget) - (m₀ - m₁) • u₀ := by
    change r.val + (m₀ - m₁) • (masseyUnitVec G htarget - u₀) + m₁ • masseyUnitVec G htarget = _
    module
  simp only [masseyShare, hvec, Matrix.sub_vecMul, Matrix.smul_vecMul, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, hu₀_s i.val i.property, mul_zero, sub_zero]

/-- Massey's native code-based `AccessScheme` over `MasseyNullKey G`, universally correct and
perfectly private for every translation-invariant key distribution on `MasseyNullKey G`. -/
@[expose] noncomputable def masseyAccessScheme (G : Matrix (Fin k) (Fin (n + 1)) F)
    (htarget : masseyTargetCol G ≠ 0) :
    AccessScheme F (MasseyNullKey G) (Fin n) (fun _ => F) where
  access := masseyAccessStructure G
  sources := SourceClass.translationInvariant (MasseyNullKey G)
  share := masseyShare G htarget
  reconstruct := masseyReconstruct G
  correct r secret _ hs := masseyReconstruct_masseyShare G htarget r secret hs
  view_indist _ hP _ hs := masseyView_eq_of_not_authorized G htarget hP hs

/-- Massey's canonical finite-field code-based `AccessScheme` with uniform key sampling from
`MasseyNullKey G`. -/
@[expose] noncomputable def masseyUniformAccessScheme (G : Matrix (Fin k) (Fin (n + 1)) F)
    (htarget : masseyTargetCol G ≠ 0) [Fintype F] [DecidableEq F] :
    AccessScheme F (MasseyNullKey G) (Fin n) (fun _ => F) :=
  (masseyAccessScheme G htarget).monoSources
    (Set.singleton_subset_iff.mpr (SourceClass.uniformOfFintype_mem_translationInvariant _))

/-- Canonical pivot-free codeword share distribution for Massey's scheme over a finite field `F`:
sample an encoding vector `u` uniformly from `{u | (u ᵥ* G) 0 = secret}` and output party
shares `fun i => (u ᵥ* G) i.succ`. -/
@[expose] noncomputable def masseyCodewordDist (G : Matrix (Fin k) (Fin (n + 1)) F)
    (htarget : masseyTargetCol G ≠ 0) [Fintype F] [DecidableEq F] (secret : F) :
    PMF (Fin n → F) :=
  (uniformOfFinset (masseySecretVectorFinset G secret)
      (masseySecretVectorFinset_nonempty G htarget secret)).map
    fun u i => (u ᵥ* G) i.succ

/-- Uniform null-key sharing in `masseyUniformAccessScheme G htarget` produces the canonical uniform
codeword distribution `masseyCodewordDist G htarget secret`. -/
theorem shareDist_masseyUniformAccessScheme_eq_masseyCodewordDist
    (G : Matrix (Fin k) (Fin (n + 1)) F) (htarget : masseyTargetCol G ≠ 0)
    [Fintype F] [DecidableEq F] (secret : F) :
    (masseyUniformAccessScheme G htarget).shareDist
        (uniformOfFintype (MasseyNullKey G)) secret =
      masseyCodewordDist G htarget secret := by
  let := masseySecretVectorFinset_nonempty G htarget secret |>.coe_sort
  rw [masseyCodewordDist, ← Cslib.Probability.PMF.uniformOfFintype_finset_map_val, PMF.map_comp,
    ← Cslib.Probability.PMF.uniformOfFintype_map_equiv
      (masseyNullKeyEquivSecretVectors G htarget secret),
    PMF.map_comp]
  rfl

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

/-- Uniform sharing via the pivot-dependent span program `masseyMSP G htarget` yields the exact
same canonical codeword share distribution `masseyCodewordDist G htarget secret`. -/
theorem shareDist_masseyMSP_eq_masseyCodewordDist (G : Matrix (Fin k) (Fin (n + 1)) F)
    (htarget : masseyTargetCol G ≠ 0) [Fintype F] [DecidableEq F] (secret : F) :
    ((linearUniformAccessScheme (masseyMSP G htarget)).shareDist
        (uniformOfFintype (LinearKey (masseyMSP G htarget))) secret).map
      (fun sh i => sh i ⟨0, Nat.zero_lt_one⟩) =
      masseyCodewordDist G htarget secret := by
  let := masseySecretVectorFinset_nonempty G htarget secret |>.coe_sort
  let e := equivLinearKeySecretVectors G htarget secret
  rw [masseyCodewordDist, ← Cslib.Probability.PMF.uniformOfFintype_finset_map_val, PMF.map_comp,
    ← Cslib.Probability.PMF.uniformOfFintype_map_equiv e, PMF.map_comp, AccessScheme.shareDist,
    PMF.map_comp]
  congr 1
  funext ρ i
  change Matrix.mulVec ((masseyMSP G htarget).matrix i) (Fin.cons secret ρ)
      ⟨0, Nat.zero_lt_one⟩ = ((e ρ).val ᵥ* G) i.succ
  rw [Matrix.mulVec_apply, ← masseyAdjointEquiv_party G htarget (e ρ).val i]
  change dotProduct _ (Fin.cons secret ρ) =
    dotProduct _ (masseyAdjointEquiv G htarget ((masseyAdjointEquiv G htarget).symm
      (Fin.cons secret ρ)))
  rw [LinearEquiv.apply_symm_apply]
  rfl

/-- Coalition view distributions under `linearUniformAccessScheme (masseyMSP G htarget)` and native
`masseyUniformAccessScheme G htarget` coincide identically. -/
theorem viewDist_masseyMSP_eq_viewDist_masseyUniform (G : Matrix (Fin k) (Fin (n + 1)) F)
    (htarget : masseyTargetCol G ≠ 0) [Fintype F] [DecidableEq F] (s : Finset (Fin n))
    (secret : F) :
    ((linearUniformAccessScheme (masseyMSP G htarget)).viewDist
        (uniformOfFintype (LinearKey (masseyMSP G htarget))) s secret).map
      (fun v i => v i ⟨0, Nat.zero_lt_one⟩) =
      (masseyUniformAccessScheme G htarget).viewDist
        (uniformOfFintype (MasseyNullKey G)) s secret := by
  have hL :
      ((linearUniformAccessScheme (masseyMSP G htarget)).viewDist
          (uniformOfFintype (LinearKey (masseyMSP G htarget))) s secret).map
        (fun v i => v i ⟨0, Nat.zero_lt_one⟩) =
        (masseyCodewordDist G htarget secret).map s.restrict := by
    rw [← shareDist_masseyMSP_eq_masseyCodewordDist G htarget secret]
    simp only [AccessScheme.viewDist, AccessStructure.viewDistOf, AccessScheme.shareDist,
      PMF.map_comp]
    rfl
  have hR :
      (masseyUniformAccessScheme G htarget).viewDist
          (uniformOfFintype (MasseyNullKey G)) s secret =
        (masseyCodewordDist G htarget secret).map s.restrict := by
    rw [← shareDist_masseyUniformAccessScheme_eq_masseyCodewordDist G htarget secret,
      AccessScheme.viewDist, AccessStructure.viewDistOf, AccessScheme.shareDist, PMF.map_comp]
    rfl
  exact hL.trans hR.symm

end MasseyDistributional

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

section MSPDistributional

variable {F Party : Type*} [Field F]

/-- Concatenates per-party share vectors from `P₁` and `P₂` into a share profile for `P₁.or P₂`
or `P₁.and P₂`. -/
@[expose] def combineMSPShares (P₁ P₂ : MonotoneSpanProgram F Party)
    (sh₁ : (i : Party) → LinearShare P₁ i) (sh₂ : (i : Party) → LinearShare P₂ i) :
    (i : Party) → Fin (P₁.rowDim i + P₂.rowDim i) → F :=
  fun i r =>
    match finSumFinEquiv.symm r with
    | Sum.inl r₁ => sh₁ i r₁
    | Sum.inr r₂ => sh₂ i r₂

/-- Concatenates coalition views from `P₁` and `P₂` into a coalition view for `P₁.or P₂` or
`P₁.and P₂`. -/
@[expose] def combineMSPView (P₁ P₂ : MonotoneSpanProgram F Party) (s : Finset Party)
    (v₁ : (i : s) → LinearShare P₁ i.val) (v₂ : (i : s) → LinearShare P₂ i.val) :
    (i : s) → Fin (P₁.rowDim i.val + P₂.rowDim i.val) → F :=
  fun i r =>
    match finSumFinEquiv.symm r with
    | Sum.inl r₁ => v₁ i r₁
    | Sum.inr r₂ => v₂ i r₂

private theorem linearShare_or_eq_combine (P₁ P₂ : MonotoneSpanProgram F Party)
    (k₁ : LinearKey P₁) (k₂ : LinearKey P₂) (secret : F) :
    linearShare (P₁.or P₂) (Fin.append k₁ k₂) secret =
      combineMSPShares P₁ P₂ (linearShare P₁ k₁ secret) (linearShare P₂ k₂ secret) := by
  funext i r
  rcases finSumFinEquiv.surjective r with ⟨r₁ | r₂, hr⟩
  · simpa [combineMSPShares, ← hr] using linearShare_or_inl P₁ P₂ k₁ k₂ secret i r₁
  · simpa [combineMSPShares, ← hr] using linearShare_or_inr P₁ P₂ k₁ k₂ secret i r₂

private theorem linearShare_and_eq_combine (P₁ P₂ : MonotoneSpanProgram F Party)
    (rSplit : F) (k₁ : LinearKey P₁) (k₂ : LinearKey P₂) (secret : F) :
    linearShare (P₁.and P₂) (Fin.cons (α := fun _ => F) rSplit (Fin.append k₁ k₂)) secret =
      combineMSPShares P₁ P₂
        (linearShare P₁ k₁ (secret - rSplit)) (linearShare P₂ k₂ rSplit) := by
  funext i r
  rcases finSumFinEquiv.surjective r with ⟨r₁ | r₂, hr⟩
  · simpa [combineMSPShares, ← hr] using linearShare_and_inl P₁ P₂ rSplit k₁ k₂ secret i r₁
  · simpa [combineMSPShares, ← hr] using linearShare_and_inr P₁ P₂ rSplit k₁ k₂ secret i r₂

private def linearKeyAppendEquiv (m₁ m₂ : ℕ) :
    (Fin m₁ → F) × (Fin m₂ → F) ≃ (Fin (m₁ + m₂) → F) where
  toFun p := Fin.append p.fst p.snd
  invFun k := (fun j₁ => k (Fin.castAdd m₂ j₁), fun j₂ => k (Fin.natAdd m₁ j₂))
  left_inv p := by
    refine Prod.ext (funext fun j₁ => ?_) (funext fun j₂ => ?_) <;> simp
  right_inv k := by
    ext j
    refine Fin.addCases (fun _ => by simp) (fun _ => by simp) j

private def linearKeyConsAppendEquiv (m₁ m₂ : ℕ) :
    F × ((Fin m₁ → F) × (Fin m₂ → F)) ≃ (Fin ((m₁ + m₂) + 1) → F) where
  toFun p := Fin.cons (α := fun _ => F) p.fst (Fin.append p.snd.fst p.snd.snd)
  invFun k := (k 0, (linearKeyAppendEquiv m₁ m₂).symm (Fin.tail k))
  left_inv p :=
    Prod.ext rfl ((linearKeyAppendEquiv m₁ m₂).symm_apply_eq.mpr rfl)
  right_inv k := by
    change Fin.cons (k 0) (linearKeyAppendEquiv m₁ m₂ ((linearKeyAppendEquiv m₁ m₂).symm
      (Fin.tail k))) = k
    rw [(linearKeyAppendEquiv m₁ m₂).apply_symm_apply, Fin.cons_self_tail]

/-- Distributional share-splitting law for `P₁.or P₂`: sharing `secret` under a uniform key
independently shares `secret` under `P₁` and `P₂` and concatenates each party's blocks. -/
theorem shareDist_linearUniformAccessScheme_or (P₁ P₂ : MonotoneSpanProgram F Party)
    [Fintype F] (secret : F) :
    (linearUniformAccessScheme (P₁.or P₂)).shareDist
        (uniformOfFintype (LinearKey (P₁.or P₂))) secret =
      ((linearUniformAccessScheme P₁).shareDist (uniformOfFintype (LinearKey P₁)) secret).bind
        fun sh₁ =>
          ((linearUniformAccessScheme P₂).shareDist (uniformOfFintype (LinearKey P₂)) secret).map
            fun sh₂ =>
              (combineMSPShares P₁ P₂ sh₁ sh₂ : (i : Party) → LinearShare (P₁.or P₂) i) := by
  let e : LinearKey P₁ × LinearKey P₂ ≃ LinearKey (P₁.or P₂) :=
    linearKeyAppendEquiv P₁.tailDim P₂.tailDim
  rw [AccessScheme.shareDist, ← Cslib.Probability.PMF.uniformOfFintype_map_equiv e, PMF.map_comp,
    ← Cslib.Probability.PMF.uniformOfFintype_prod, PMF.map_bind]
  simp only [AccessScheme.shareDist, PMF.bind_map, PMF.map_comp, Function.comp_def]
  congr 1
  funext k₁
  congr 1
  funext k₂
  exact linearShare_or_eq_combine P₁ P₂ k₁ k₂ secret

/-- Distributional share-splitting law for `P₁.and P₂`: sharing `secret` under a uniform key samples
a uniform mask `rSplit : F`, independently shares `secret - rSplit` under `P₁` and `rSplit` under
`P₂`, and concatenates each party's blocks. -/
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
              (combineMSPShares P₁ P₂ sh₁ sh₂ : (i : Party) → LinearShare (P₁.and P₂) i) := by
  let e : F × (LinearKey P₁ × LinearKey P₂) ≃ LinearKey (P₁.and P₂) :=
    linearKeyConsAppendEquiv P₁.tailDim P₂.tailDim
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
  exact linearShare_and_eq_combine P₁ P₂ rSplit k₁ k₂ secret

/-- Coalition view distribution decomposition for `P₁.or P₂`. -/
theorem viewDist_linearUniformAccessScheme_or (P₁ P₂ : MonotoneSpanProgram F Party)
    [Fintype F] (s : Finset Party) (secret : F) :
    (linearUniformAccessScheme (P₁.or P₂)).viewDist
        (uniformOfFintype (LinearKey (P₁.or P₂))) s secret =
      ((linearUniformAccessScheme P₁).viewDist
          (uniformOfFintype (LinearKey P₁)) s secret).bind fun v₁ =>
        ((linearUniformAccessScheme P₂).viewDist
            (uniformOfFintype (LinearKey P₂)) s secret).map
          fun v₂ =>
            (combineMSPView P₁ P₂ s v₁ v₂ : (i : s) → LinearShare (P₁.or P₂) i.val) := by
  have hview : ∀ (P : MonotoneSpanProgram F Party),
      (linearUniformAccessScheme P).viewDist (uniformOfFintype (LinearKey P)) s secret =
        ((linearUniformAccessScheme P).shareDist
            (uniformOfFintype (LinearKey P)) secret).map s.restrict := fun P => by
    rw [AccessScheme.viewDist, AccessStructure.viewDistOf, AccessScheme.shareDist, PMF.map_comp]
    rfl
  rw [hview, shareDist_linearUniformAccessScheme_or, hview P₁, hview P₂]
  change PMF.map (Finset.restrict (π := fun i => Fin (P₁.rowDim i + P₂.rowDim i) → F) s) _ = _
  rw [PMF.map_bind, PMF.bind_map]
  congr 1
  funext sh₁
  simp only [Function.comp_apply, PMF.map_comp]
  congr 1
  funext sh₂ i r
  dsimp only [Function.comp_apply, Finset.restrict, combineMSPShares, combineMSPView]
  cases finSumFinEquiv.symm r <;> rfl

/-- Coalition view distribution decomposition for `P₁.and P₂`. -/
theorem viewDist_linearUniformAccessScheme_and (P₁ P₂ : MonotoneSpanProgram F Party)
    [Fintype F] (s : Finset Party) (secret : F) :
    (linearUniformAccessScheme (P₁.and P₂)).viewDist
        (uniformOfFintype (LinearKey (P₁.and P₂))) s secret =
      (uniformOfFintype F).bind fun rSplit =>
        ((linearUniformAccessScheme P₁).viewDist
            (uniformOfFintype (LinearKey P₁)) s (secret - rSplit)).bind fun v₁ =>
          ((linearUniformAccessScheme P₂).viewDist
              (uniformOfFintype (LinearKey P₂)) s rSplit).map
            fun v₂ =>
              (combineMSPView P₁ P₂ s v₁ v₂ : (i : s) → LinearShare (P₁.and P₂) i.val) := by
  have hview : ∀ (P : MonotoneSpanProgram F Party) (m : F),
      (linearUniformAccessScheme P).viewDist (uniformOfFintype (LinearKey P)) s m =
        ((linearUniformAccessScheme P).shareDist
            (uniformOfFintype (LinearKey P)) m).map s.restrict := fun P m => by
    rw [AccessScheme.viewDist, AccessStructure.viewDistOf, AccessScheme.shareDist, PMF.map_comp]
    rfl
  rw [hview, shareDist_linearUniformAccessScheme_and]
  change PMF.map (Finset.restrict (π := fun i => Fin (P₁.rowDim i + P₂.rowDim i) → F) s) _ = _
  rw [PMF.map_bind]
  congr 1
  funext rSplit
  rw [hview P₁, hview P₂, PMF.map_bind, PMF.bind_map]
  congr 1
  funext sh₁
  simp only [Function.comp_apply, PMF.map_comp]
  congr 1
  funext sh₂ i r
  dsimp only [Function.comp_apply, Finset.restrict, combineMSPShares, combineMSPView]
  cases finSumFinEquiv.symm r <;> rfl

end MSPDistributional

section PosFormulaMSP

open Cslib.Circuits.Boolean

variable {n : ℕ}

/-- Karchmer–Wigderson monotone span program compiler `PosFormula n → MonotoneSpanProgram F (Fin n)`
over an arbitrary field `F` (including `ZMod 2`), built from `singleton`, `or`, and `and`. -/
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

/-- Total number of rows in `posFormulaMSP F φ` across all parties equals `φ.leafSize`. -/
theorem sum_posFormulaMSP_rowDim (F : Type*) [Field F] (φ : PosFormula n) :
    ∑ p : Fin n, (posFormulaMSP F φ).rowDim p = φ.leafSize := by
  simp [posFormulaMSP_rowDim, PosFormula.sum_partyLeafCount]

/-- `posFormulaMSP F φ` accepts coalition `s` iff `φ.accessStructure.authorized s`, over every
field `F`. -/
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

/-- Equivalence identifying a pair of finite-domain functions `(Fin m₁ → C) × (Fin m₂ → C)` with a
single function on the disjoint sum `Fin (m₁ + m₂) → C`. -/
@[expose] def prodArrowFinSumEquiv {A B C : Type*} {m₁ m₂ : ℕ}
    (e₁ : A ≃ (Fin m₁ → C)) (e₂ : B ≃ (Fin m₂ → C)) :
    (A × B) ≃ (Fin (m₁ + m₂) → C) where
  toFun ab r :=
    match finSumFinEquiv.symm r with
    | Sum.inl r₁ => e₁ ab.fst r₁
    | Sum.inr r₂ => e₂ ab.snd r₂
  invFun f :=
    (e₁.symm fun r₁ => f (finSumFinEquiv (Sum.inl r₁)),
     e₂.symm fun r₂ => f (finSumFinEquiv (Sum.inr r₂)))
  left_inv ab := by
    refine Prod.ext (e₁.symm_apply_eq.mpr (funext fun r₁ => ?_))
      (e₂.symm_apply_eq.mpr (funext fun r₂ => ?_)) <;> simp
  right_inv f := by
    funext r
    rcases finSumFinEquiv.surjective r with ⟨r₁ | r₂, hr⟩ <;> simp [← hr]

@[simp]
theorem prodArrowFinSumEquiv_apply {A B C : Type*} {m₁ m₂ : ℕ}
    (e₁ : A ≃ (Fin m₁ → C)) (e₂ : B ≃ (Fin m₂ → C)) (a : A) (b : B) (r : Fin (m₁ + m₂)) :
    prodArrowFinSumEquiv e₁ e₂ (a, b) r =
      match finSumFinEquiv.symm r with
      | Sum.inl r₁ => e₁ a r₁
      | Sum.inr r₂ => e₂ b r₂ :=
  rfl

/-- Canonical per-party bijection between Benaloh–Leichter share trees `BenalohLeichter.Share F p φ`
and linear span-program share vectors `LinearShare (posFormulaMSP F φ) p`. -/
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
  | .and L R, p =>
      prodArrowFinSumEquiv (posFormulaPartyShareEquiv F L p) (posFormulaPartyShareEquiv F R p)
  | .or L R, p =>
      prodArrowFinSumEquiv (posFormulaPartyShareEquiv F L p) (posFormulaPartyShareEquiv F R p)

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
      rw [Matrix.mulVec_apply, dotProduct, Finset.sum_eq_single 0]
      · rw [Matrix.row_apply, Fin.cons_zero]
        have hmat : (posFormulaMSP F (.var i)).matrix p s 0 = 1 := rfl
        rw [hmat, one_mul]
      · intro j _ hj
        have hlt : j.val < (posFormulaMSP F (.var i)).tailDim + 1 := j.isLt
        have hz : (posFormulaMSP F (.var i)).tailDim = 0 := rfl
        exact False.elim (hj (Fin.ext (by omega)))
      · intro h0
        exact False.elim (h0 (Finset.mem_univ 0))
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

private theorem prodArrowFinSumEquiv_combine (F : Type*) [Field F] (L R : PosFormula n)
    (shL : (p : Fin n) → BenalohLeichter.Share F p L)
    (shR : (p : Fin n) → BenalohLeichter.Share F p R) (p : Fin n)
    (r : Fin ((posFormulaMSP F L).rowDim p + (posFormulaMSP F R).rowDim p)) :
    prodArrowFinSumEquiv (posFormulaPartyShareEquiv F L p) (posFormulaPartyShareEquiv F R p)
        (shL p, shR p) r =
      combineMSPShares (posFormulaMSP F L) (posFormulaMSP F R)
        (posFormulaShareEquiv F L shL) (posFormulaShareEquiv F R shR) p r := by
  rw [prodArrowFinSumEquiv_apply, combineMSPShares]
  generalize finSumFinEquiv.symm r = x
  cases x <;> rfl

private theorem posFormulaShareEquiv_or (F : Type*) [Field F] (L R : PosFormula n)
    (rL : BenalohLeichter.Randomness F L) (rR : BenalohLeichter.Randomness F R) (secret : F) :
    posFormulaShareEquiv F (L.or R)
        (BenalohLeichter.share (F := L.or R) (rL, rR) secret) =
      combineMSPShares (posFormulaMSP F L) (posFormulaMSP F R)
        (posFormulaShareEquiv F L (BenalohLeichter.share (F := L) rL secret))
        (posFormulaShareEquiv F R (BenalohLeichter.share (F := R) rR secret)) := by
  funext p r
  exact prodArrowFinSumEquiv_combine F L R
    (BenalohLeichter.share (F := L) rL secret) (BenalohLeichter.share (F := R) rR secret) p r

private theorem posFormulaShareEquiv_and (F : Type*) [Field F] (L R : PosFormula n)
    (rSplit : F) (rL : BenalohLeichter.Randomness F L) (rR : BenalohLeichter.Randomness F R)
    (secret : F) :
    posFormulaShareEquiv F (L.and R)
        (BenalohLeichter.share (F := L.and R) (secret - rSplit, rL, rR) secret) =
      combineMSPShares (posFormulaMSP F L) (posFormulaMSP F R)
        (posFormulaShareEquiv F L (BenalohLeichter.share (F := L) rL (secret - rSplit)))
        (posFormulaShareEquiv F R (BenalohLeichter.share (F := R) rR rSplit)) := by
  funext p r
  change prodArrowFinSumEquiv (posFormulaPartyShareEquiv F L p) (posFormulaPartyShareEquiv F R p)
      (BenalohLeichter.share (F := L) rL (secret - rSplit) p,
        BenalohLeichter.share (F := R) rR (secret - (secret - rSplit)) p) r = _
  rw [sub_sub_cancel]
  exact prodArrowFinSumEquiv_combine F L R
    (BenalohLeichter.share (F := L) rL (secret - rSplit))
    (BenalohLeichter.share (F := R) rR rSplit) p r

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
            (combineMSPShares (posFormulaMSP F L) (posFormulaMSP F R) sh₁ sh₂ :
              (i : Fin n) → LinearShare ((posFormulaMSP F L).or (posFormulaMSP F R)) i) := by
  let e : BenalohLeichter.Randomness F L × BenalohLeichter.Randomness F R ≃
      BenalohLeichter.Randomness F (L.or R) := Equiv.refl _
  rw [AccessScheme.shareDist, ← Cslib.Probability.PMF.uniformOfFintype_map_equiv e, PMF.map_comp,
    PMF.map_comp, ← Cslib.Probability.PMF.uniformOfFintype_prod, PMF.map_bind]
  simp only [AccessScheme.shareDist, PMF.bind_map, PMF.map_comp, Function.comp_def]
  congr 1
  funext rL
  congr 1
  funext rR
  exact posFormulaShareEquiv_or F L R rL rR secret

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
              (combineMSPShares (posFormulaMSP F L) (posFormulaMSP F R) sh₁ sh₂ :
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

/-- Exact distributional equivalence between uniform linear secret sharing on the Karchmer–Wigderson
span program `posFormulaMSP F φ` and `BenalohLeichter.uniformScheme φ F` over any finite field
`F` (including `ZMod 2`). -/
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
      have hL : ∀ rSplit,
          (linearUniformAccessScheme (posFormulaMSP F L)).shareDist
              (uniformOfFintype (LinearKey (posFormulaMSP F L))) (secret - rSplit) =
            ((BenalohLeichter.uniformScheme L F).shareDist
                (uniformOfFintype (BenalohLeichter.Randomness F L)) (secret - rSplit)).map
              (posFormulaShareEquiv F L) := fun rSplit =>
        shareDist_linearUniformAccessScheme_posFormula F L (secret - rSplit)
      have hR : ∀ rSplit,
          (linearUniformAccessScheme (posFormulaMSP F R)).shareDist
              (uniformOfFintype (LinearKey (posFormulaMSP F R))) rSplit =
            ((BenalohLeichter.uniformScheme R F).shareDist
                (uniformOfFintype (BenalohLeichter.Randomness F R)) rSplit).map
              (posFormulaShareEquiv F R) := fun rSplit =>
        shareDist_linearUniformAccessScheme_posFormula F R rSplit
      simp_rw [hL, hR]
      exact (benalohLeichter_shareDist_and F L R secret).symm

end PosFormulaMSP

end Cslib.Crypto.Protocols.SecretSharing
