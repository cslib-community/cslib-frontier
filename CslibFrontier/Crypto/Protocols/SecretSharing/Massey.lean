/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.Linear
public import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Field
import Mathlib.LinearAlgebra.Span.Basic

/-!
# Massey Linear-Code Secret Sharing and Monotone Span Program Composition

This module connects linear codes, monotone span programs (`MonotoneSpanProgram`), and linear
secret-sharing schemes (`Cslib.Crypto.Protocols.SecretSharing.linearAccessScheme`):

1. **Massey's code-based LSSS (Massey, 1993):** given a generator matrix
   `G : Matrix (Fin k) (Fin (n + 1)) F` over a field `F`, column `0` represents the secret
   coordinate and columns `1, …, n` (`i.succ` for `i : Fin n`) represent the `n` parties.
   - `masseyAccessStructure G` characterizes authorized coalitions `A : Finset (Fin n)` by
     `masseyTargetCol G ∈ span {masseyPartyCol G i | i ∈ A}`.
   - `massey_codeword_reconstruct`: linear dependencies `∑ i : A, w i • masseyPartyCol G i.val =
     masseyTargetCol G` reconstruct `(u ᵥ* G) 0` from `{(u ᵥ* G) i.val.succ}_{i ∈ A}` for every
     codeword `u ᵥ* G`.
   - `massey_authorized_iff_exists_dualCodeword` and
     `isMinimalAuthorized_iff_existsUnique_minimalDualCodeword`: coalition `A` is authorized iff
     there exists a dual codeword `c ∈ ker G` with `c 0 = 1` and party support contained in `A`,
     and minimal authorized sets correspond bijectively to minimal-support dual codewords
     `c ∈ ker G` with `c 0 = 1`.
   - `masseyMSP` embeds any non-degenerate generator matrix (`masseyTargetCol G ≠ 0`) as a
     `MonotoneSpanProgram F (Fin n)` with `(masseyMSP G h).accessStructure =
     masseyAccessStructure G` whose `linearShare` realizes exact codewords of `G`
     (`masseyCodeword_of_linearShare`, `linearShare_of_masseyCodeword`), inheriting `AccessScheme`
     correctness and privacy directly from `AccessStructure.Linear`.

2. **Karchmer–Wigderson (1993) Monotone Span Program composition:**
   - `Cslib.Circuits.MonotoneSpanProgram.singleton`: `1`-row atomic span program accepting `p ∈ s`.
   - `Cslib.Circuits.MonotoneSpanProgram.or`: OR-composition `P₁.or P₂` with exact row-count sum
     `P₁.rowDim i + P₂.rowDim i` and `(P₁.or P₂).accessStructure = P₁.accessStructure.union
     P₂.accessStructure`.
   - `Cslib.Circuits.MonotoneSpanProgram.and`: AND-composition `P₁.and P₂` with exact row-count sum
     `P₁.rowDim i + P₂.rowDim i` and `(P₁.and P₂).accessStructure = P₁.accessStructure.inter
     P₂.accessStructure`.
   - Share decomposition identities (`linearShare_or_inl`, `linearShare_or_inr`,
     `linearShare_and_inl`, `linearShare_and_inr`) and scheme-level correctness and privacy
     preservation via `linearAccessScheme` and `linearUniformAccessScheme`.

## Main definitions

* `Cslib.Crypto.Protocols.SecretSharing.masseyTargetCol`,
  `Cslib.Crypto.Protocols.SecretSharing.masseyPartyCol`,
  `Cslib.Crypto.Protocols.SecretSharing.masseyDualSupport`: code columns and dual support.
* `Cslib.Crypto.Protocols.SecretSharing.IsMasseyDualCodeword`,
  `Cslib.Crypto.Protocols.SecretSharing.IsMinimalDualCodeword`: dual codewords normalized at `0`.
* `Cslib.Crypto.Protocols.SecretSharing.masseyAccessStructure`,
  `Cslib.Crypto.Protocols.SecretSharing.masseyTargetEquiv`,
  `Cslib.Crypto.Protocols.SecretSharing.masseyMSP`.
* `Cslib.Circuits.MonotoneSpanProgram.singleton`,
  `Cslib.Circuits.MonotoneSpanProgram.or`,
  `Cslib.Circuits.MonotoneSpanProgram.and`.

## Main results

* `Cslib.Crypto.Protocols.SecretSharing.massey_codeword_reconstruct`: codeword reconstruction.
* `Cslib.Crypto.Protocols.SecretSharing.massey_authorized_iff_exists_dualCodeword`: dual-code
  characterization of authorized coalitions.
* `Cslib.Crypto.Protocols.SecretSharing.isMinimalAuthorized_iff_existsUnique_minimalDualCodeword`:
  Massey's bijection between minimal authorized sets and minimal-support dual codewords.
* `Cslib.Crypto.Protocols.SecretSharing.masseyMSP_accessStructure`,
  `Cslib.Crypto.Protocols.SecretSharing.masseyCodeword_of_linearShare`,
  `Cslib.Crypto.Protocols.SecretSharing.linearShare_of_masseyCodeword`: equivalence between
  Massey's code-based LSSS and `linearAccessScheme (masseyMSP G h)`.
* `Cslib.Circuits.MonotoneSpanProgram.or_accepts_iff`,
  `Cslib.Circuits.MonotoneSpanProgram.and_accepts_iff`,
  `Cslib.Crypto.Protocols.SecretSharing.or_accessStructure`,
  `Cslib.Crypto.Protocols.SecretSharing.and_accessStructure`: Karchmer–Wigderson closure theorems.

## References

* J. L. Massey, *Minimal Codewords and Secret Sharing*, Proceedings of the 6th Joint Swedish-Russian
  International Workshop on Information Theory, pp. 276–279, 1993.
* M. Karchmer and A. Wigderson, *On Span Programs*, Proceedings of Structure in Complexity Theory,
  pp. 102–111, 1993.
* [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023],
  Section 22.5.2, Construction 22.2, pp. 978–982.
-/

public section

open scoped Matrix

namespace Cslib.Crypto.Protocols.SecretSharing

open Cslib.Circuits Cslib.Probability Cslib.Probability.PMF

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

theorem masseyAccessStructure_authorized_iff (G : Matrix (Fin k) (Fin (n + 1)) F)
    (A : Finset (Fin n)) :
    (masseyAccessStructure G).authorized A ↔
      masseyTargetCol G ∈ Submodule.span F (Set.range fun i : A => masseyPartyCol G i.val) :=
  Iff.rfl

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

/-- `G *ᵥ c = 0` characterizes dual codewords orthogonal to every codeword `u ᵥ* G`. -/
theorem mulVec_eq_zero_iff_orthogonal_codewords (G : Matrix (Fin k) (Fin (n + 1)) F)
    (c : Fin (n + 1) → F) :
    G *ᵥ c = 0 ↔ ∀ u : Fin k → F, dotProduct (u ᵥ* G) c = 0 := by
  constructor
  · intro hc u
    rw [← Matrix.dotProduct_mulVec, hc, dotProduct_zero]
  · intro h
    ext r
    have h0 := h (Pi.single r 1)
    rw [← Matrix.dotProduct_mulVec, single_one_dotProduct] at h0
    exact h0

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

/-- If `c` is a dual codeword with `c 0 ≠ 0`, then `masseyDualSupport c` is authorized. -/
theorem masseyAuthorized_masseyDualSupport_of_mulVec_eq_zero [DecidableEq F]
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

/-- **Massey's Dual-Code Characterization**: `A` is authorized iff there exists a normalized dual
codeword `c ∈ ker G` (`c 0 = 1`) whose party support is contained in `A`. -/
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

/-- Unnormalized dual-code characterization: `A` is authorized iff there exists `c ∈ ker G` with
`c 0 ≠ 0` and `masseyDualSupport c ⊆ A`. -/
theorem massey_authorized_iff_exists_dualCodeword_ne_zero [DecidableEq F]
    (G : Matrix (Fin k) (Fin (n + 1)) F) (A : Finset (Fin n)) :
    (masseyAccessStructure G).authorized A ↔
      ∃ c : Fin (n + 1) → F, G *ᵥ c = 0 ∧ c 0 ≠ 0 ∧ masseyDualSupport c ⊆ A := by
  constructor
  · intro hA
    obtain ⟨c, ⟨hc, hc0⟩, hsub⟩ := (massey_authorized_iff_exists_dualCodeword G A).mp hA
    exact ⟨c, hc, by simp [hc0], hsub⟩
  · rintro ⟨c, hc, hc0, hsub⟩
    exact (masseyAccessStructure G).mono hsub
      (masseyAuthorized_masseyDualSupport_of_mulVec_eq_zero G hc hc0)

/-- The party support of any minimal-support normalized dual codeword is a minimal authorized set.
-/
theorem isMinimalAuthorized_masseyDualSupport_of_isMinimalDualCodeword [DecidableEq F]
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

/-- For any minimal authorized set `A`, any two normalized dual codewords supported in `A` coincide.
-/
theorem eq_of_isMasseyDualCodeword_of_isMinimalAuthorized [DecidableEq F]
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

/-- Support of any normalized dual codeword contained in a minimal authorized set `A` equals `A`. -/
theorem masseyDualSupport_eq_of_isMinimalAuthorized [DecidableEq F]
    (G : Matrix (Fin k) (Fin (n + 1)) F) {A : Finset (Fin n)}
    (hmin : (masseyAccessStructure G).IsMinimalAuthorized A)
    {c : Fin (n + 1) → F} (hc : IsMasseyDualCodeword G c) (hsub : masseyDualSupport c ⊆ A) :
    masseyDualSupport c = A := by
  by_contra hne
  have hss : masseyDualSupport c ⊂ A := ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩
  exact hmin.right _ hss
    (masseyAuthorized_masseyDualSupport_of_mulVec_eq_zero G hc.left (by simp [hc.right]))

/-- **Massey's Minimal-Access-Set Theorem (1993)**: minimal authorized coalitions of
`masseyAccessStructure G` correspond bijectively to minimal-support normalized dual codewords
`c ∈ ker G` with `c 0 = 1`. -/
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

/-- Explicit linear automorphism of `Fin k → F` sending a nonzero target vector `v₀` (with
`v₀ r₀ ≠ 0`) to `Pi.single 0 1`. -/
@[expose] def masseyTargetEquiv [NeZero k] (v₀ : Fin k → F) (r₀ : Fin k) (hv₀ : v₀ r₀ ≠ 0) :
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

theorem masseyTargetEquiv_apply_self [NeZero k] (v₀ : Fin k → F) (r₀ : Fin k) (hv₀ : v₀ r₀ ≠ 0) :
    masseyTargetEquiv v₀ r₀ hv₀ v₀ = Pi.single 0 1 := by
  ext j
  dsimp only [masseyTargetEquiv]
  by_cases hj : j = 0
  · subst hj
    simp [hv₀]
  · simp [hj, inv_mul_cancel₀ hv₀]

/-- Witness coordinate `r₀` where `v₀ r₀ ≠ 0`. -/
@[expose] noncomputable def masseyPivot (v₀ : Fin k → F) (hv₀ : v₀ ≠ 0) :
    {r₀ : Fin k // v₀ r₀ ≠ 0} :=
  open Classical in
  let r₀ := Classical.choose (Function.ne_iff.mp hv₀)
  ⟨r₀, Classical.choose_spec (Function.ne_iff.mp hv₀)⟩

theorem massey_k_pos {v₀ : Fin k → F} (hv₀ : v₀ ≠ 0) : 0 < k :=
  Fin.pos (masseyPivot v₀ hv₀).val

/-- Index equivalence between `Fin ((k - 1) + 1)` and `Fin k` when `v₀ ≠ 0`. -/
@[expose] noncomputable def masseyFinCongr (v₀ : Fin k → F) (hv₀ : v₀ ≠ 0) :
    Fin ((k - 1) + 1) ≃ Fin k :=
  finCongr (Nat.sub_add_cancel (Nat.succ_le_of_lt (massey_k_pos hv₀)))

/-- Embed a generator matrix `G` with `masseyTargetCol G ≠ 0` into a `MonotoneSpanProgram` over
`Fin n` with `1` row per party and `tailDim = k - 1`. -/
@[expose] noncomputable def masseyMSP (G : Matrix (Fin k) (Fin (n + 1)) F)
    (htarget : masseyTargetCol G ≠ 0) : MonotoneSpanProgram F (Fin n) where
  tailDim := k - 1
  rowDim _ := 1
  matrix i _ j :=
    let _ : NeZero k := ⟨(massey_k_pos htarget).ne'⟩
    let p := masseyPivot (masseyTargetCol G) htarget
    masseyTargetEquiv (masseyTargetCol G) p.val p.property (masseyPartyCol G i)
      (masseyFinCongr (masseyTargetCol G) htarget j)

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

private theorem massey_sum_univ_one {M : Type*} [AddCommMonoid M]
    (G : Matrix (Fin k) (Fin (n + 1)) F) (htarget : masseyTargetCol G ≠ 0) (i : Fin n)
    (f : Fin ((masseyMSP G htarget).rowDim i) → M) :
    ∑ r, f r = f ⟨0, Nat.zero_lt_one⟩ := by
  refine Finset.sum_eq_single (Fin.mk 0 Nat.zero_lt_one) (fun r _ hr => ?_) (fun hnot => ?_)
  · exact absurd (Fin.ext (by
      have hlt : r.val < 1 := r.isLt
      omega)) hr
  · exact absurd (Finset.mem_univ _) hnot

/-- Acceptance of `masseyMSP G htarget` coincides with `masseyAccessStructure G`. -/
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
    rw [Matrix.vecMul_eq_sum, massey_sum_univ_one]
    rw [map_smul]
    exact congrArg (fun x => w i ⟨0, Nat.zero_lt_one⟩ • x)
      (masseyCoordEquiv_partyCol G htarget i.val).symm
  · rintro ⟨w, hw⟩
    refine ⟨fun i _ => w i, ?_⟩
    rw [← masseyCoordEquiv_target G htarget, ← hw, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.vecMul_eq_sum, massey_sum_univ_one, map_smul]
    exact congrArg (fun x => w i • x) (masseyCoordEquiv_partyCol G htarget i.val)

/-- The access structure of `masseyMSP G htarget` is equal to `masseyAccessStructure G`. -/
theorem masseyMSP_accessStructure (G : Matrix (Fin k) (Fin (n + 1)) F)
    (htarget : masseyTargetCol G ≠ 0) :
    (masseyMSP G htarget).accessStructure = masseyAccessStructure G := by
  ext A
  exact masseyMSP_accepts_iff G htarget A

private theorem pi_eq_sum_single {m : ℕ} (y : Fin m → F) :
    y = ∑ j : Fin m, y j • Pi.single j (1 : F) := by
  ext t
  simp [Finset.sum_apply, Pi.single_apply]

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
            rw [← pi_eq_sum_single x, dotProduct_comm]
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
      _ = dotProduct (e.symm y) u := by rw [← pi_eq_sum_single y]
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

/-- Reconstruction for `masseyAccessStructure G` via `linearAccessScheme (masseyMSP G htarget)`. -/
theorem massey_linearReconstruct (G : Matrix (Fin k) (Fin (n + 1)) F)
    (htarget : masseyTargetCol G ≠ 0) (ρ : LinearKey (masseyMSP G htarget)) (secret : F)
    {A : Finset (Fin n)} (hA : (masseyAccessStructure G).authorized A) :
    linearReconstruct (masseyMSP G htarget) A
        (fun i => linearShare (masseyMSP G htarget) ρ secret i.val) =
      secret :=
  (linearAccessScheme (masseyMSP G htarget)).correct ρ secret A
    ((masseyMSP_accepts_iff G htarget A).mpr hA)

/-- Secret-independent view distribution for any unauthorized coalition under
`masseyAccessStructure G` via `linearAccessScheme (masseyMSP G htarget)`. -/
theorem massey_viewDist_eq_of_not_authorized (G : Matrix (Fin k) (Fin (n + 1)) F)
    (htarget : masseyTargetCol G ≠ 0) {Q : PMF (LinearKey (masseyMSP G htarget))}
    (hQ : Q ∈ SourceClass.translationInvariant (LinearKey (masseyMSP G htarget)))
    {A : Finset (Fin n)} (hA : ¬ (masseyAccessStructure G).authorized A)
    (secret₀ secret₁ : F) :
    AccessStructure.viewDistOf Q (linearShare (masseyMSP G htarget)) A secret₀ =
      AccessStructure.viewDistOf Q (linearShare (masseyMSP G htarget)) A secret₁ :=
  (linearAccessScheme (masseyMSP G htarget)).view_indist Q hQ A
    (mt (masseyMSP_accepts_iff G htarget A).mp hA) secret₀ secret₁

end MasseyToMSP

end Massey

end Cslib.Crypto.Protocols.SecretSharing

namespace Cslib.Circuits.MonotoneSpanProgram

section Composition

variable {F Party : Type*}

/-- Atomic `1`-row monotone span program accepting coalitions containing `p`. -/
@[expose] def singleton (F : Type*) [One F] {Party : Type*} [DecidableEq Party] (p : Party) :
    MonotoneSpanProgram F Party where
  tailDim := 0
  rowDim i := if i = p then 1 else 0
  matrix _ _ _ := 1

@[simp]
theorem singleton_rowDim_self [One F] [DecidableEq Party] (p : Party) :
    (singleton F p).rowDim p = 1 := by
  simp [singleton]

@[simp]
theorem singleton_rowDim_of_ne [One F] [DecidableEq Party] {p i : Party} (h : i ≠ p) :
    (singleton F p).rowDim i = 0 := by
  simp [singleton, h]

theorem singleton_accepts_iff [Field F] [DecidableEq Party] (p : Party) (s : Finset Party) :
    (singleton F p).Accepts s ↔ p ∈ s := by
  rw [accepts_iff_exists_vecMul]
  constructor
  · rintro ⟨w, hw⟩
    by_contra hp
    have hzero : ∑ i : s, w i ᵥ* (singleton F p).matrix i.val = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      have hne : i.val ≠ p := fun h => hp (h ▸ i.property)
      have hdim : (singleton F p).rowDim i.val = 0 := singleton_rowDim_of_ne hne
      ext j
      simp only [Matrix.vecMul_eq_sum, Finset.sum_apply]
      exact Finset.sum_eq_zero fun (r : Fin ((singleton F p).rowDim i.val)) _ =>
        False.elim (Nat.not_lt_zero r.val (hdim ▸ r.isLt))
    rw [hzero] at hw
    exact (singleton F p).target_ne_zero hw.symm
  · intro hp
    refine ⟨fun _ _ => 1, ?_⟩
    have hcoe := Finset.sum_coe_sort s fun i =>
      (fun _ : Fin ((singleton F p).rowDim i) => (1 : F)) ᵥ* (singleton F p).matrix i
    rw [hcoe]
    rw [Finset.sum_eq_single p]
    · have hdim : (singleton F p).rowDim p = 1 := singleton_rowDim_self p
      ext j
      fin_cases j
      simp only [Matrix.vecMul_eq_sum, Finset.sum_apply]
      rw [Finset.sum_eq_single ⟨0, by rw [hdim]; exact Nat.zero_lt_one⟩]
      · dsimp only [singleton]
        change (1 : F) * 1 = Pi.single (M := fun _ => F) 0 1 (0 : Fin 1)
        simp only [one_mul, Pi.single_eq_same]
      · intro (r : Fin ((singleton F p).rowDim p)) _ hr
        exact absurd (Fin.ext (by
          have hlt : r.val < 1 := hdim ▸ r.isLt
          omega)) hr
      · intro hnot
        exact absurd (Finset.mem_univ _) hnot
    · intro i _ hne
      have hdim : (singleton F p).rowDim i = 0 := singleton_rowDim_of_ne hne
      ext j
      simp only [Matrix.vecMul_eq_sum, Finset.sum_apply]
      exact Finset.sum_eq_zero fun (r : Fin ((singleton F p).rowDim i)) _ =>
        False.elim (Nat.not_lt_zero r.val (hdim ▸ r.isLt))
    · intro hnot
      exact absurd hp hnot

section BinaryOps

variable [Field F]

/-- OR-composition `P₁.or P₂` of two monotone span programs (Karchmer–Wigderson, 1993):
party `i` receives `P₁.rowDim i + P₂.rowDim i` rows, sharing target coordinate `0` and using
disjoint auxiliary columns `Fin (P₁.tailDim + P₂.tailDim)`. -/
@[expose] def or (P₁ P₂ : MonotoneSpanProgram F Party) : MonotoneSpanProgram F Party where
  tailDim := P₁.tailDim + P₂.tailDim
  rowDim i := P₁.rowDim i + P₂.rowDim i
  matrix i r :=
    match finSumFinEquiv.symm r with
    | Sum.inl r₁ =>
        Fin.cons (α := fun _ => F) (P₁.matrix i r₁ 0)
          (Fin.append (Fin.tail (P₁.matrix i r₁)) 0)
    | Sum.inr r₂ =>
        Fin.cons (α := fun _ => F) (P₂.matrix i r₂ 0)
          (Fin.append 0 (Fin.tail (P₂.matrix i r₂)))

@[simp]
theorem or_rowDim (P₁ P₂ : MonotoneSpanProgram F Party) (i : Party) :
    (P₁.or P₂).rowDim i = P₁.rowDim i + P₂.rowDim i :=
  rfl

theorem or_matrix_inl (P₁ P₂ : MonotoneSpanProgram F Party) (i : Party) (r₁ : Fin (P₁.rowDim i)) :
    (P₁.or P₂).matrix i (finSumFinEquiv (Sum.inl r₁)) =
      Fin.cons (α := fun _ => F) (P₁.matrix i r₁ 0) (Fin.append (Fin.tail (P₁.matrix i r₁)) 0) := by
  simp [or]

theorem or_matrix_inr (P₁ P₂ : MonotoneSpanProgram F Party) (i : Party) (r₂ : Fin (P₂.rowDim i)) :
    (P₁.or P₂).matrix i (finSumFinEquiv (Sum.inr r₂)) =
      Fin.cons (α := fun _ => F) (P₂.matrix i r₂ 0) (Fin.append 0 (Fin.tail (P₂.matrix i r₂))) := by
  simp [or]

section BinaryFields

private theorem sum_or_rowDim {M : Type*} [AddCommMonoid M]
    (P₁ P₂ : MonotoneSpanProgram F Party) (i : Party)
    (f : Fin ((P₁.or P₂).rowDim i) → M) :
    (∑ r, f r) =
      (∑ r₁ : Fin (P₁.rowDim i), f (finSumFinEquiv (Sum.inl r₁))) +
        (∑ r₂ : Fin (P₂.rowDim i), f (finSumFinEquiv (Sum.inr r₂))) := by
  let e : Fin (P₁.rowDim i) ⊕ Fin (P₂.rowDim i) ≃ Fin ((P₁.or P₂).rowDim i) := finSumFinEquiv
  rw [← e.sum_comp, Fintype.sum_sum_type]
  rfl

private theorem vecMul_or_zero (P₁ P₂ : MonotoneSpanProgram F Party) (i : Party)
    (w : Fin ((P₁.or P₂).rowDim i) → F) :
    (w ᵥ* (P₁.or P₂).matrix i) 0 =
      ((fun r₁ => w (finSumFinEquiv (Sum.inl r₁))) ᵥ* P₁.matrix i) 0 +
        ((fun r₂ => w (finSumFinEquiv (Sum.inr r₂))) ᵥ* P₂.matrix i) 0 := by
  rw [Matrix.vecMul_eq_sum, Finset.sum_apply, sum_or_rowDim]
  simp only [or_matrix_inl, or_matrix_inr]
  let lhs :=
    ∑ x : Fin (P₁.rowDim i),
      (w (finSumFinEquiv (Sum.inl x)) • Fin.cons (α := fun _ => F) (P₁.matrix i x 0)
        (Fin.append (Fin.tail (P₁.matrix i x)) 0)) (0 : Fin ((P₁.tailDim + P₂.tailDim) + 1)) +
    ∑ x : Fin (P₂.rowDim i),
      (w (finSumFinEquiv (Sum.inr x)) • Fin.cons (α := fun _ => F) (P₂.matrix i x 0)
        (Fin.append 0 (Fin.tail (P₂.matrix i x)))) (0 : Fin ((P₁.tailDim + P₂.tailDim) + 1))
  change lhs = _
  simp only [lhs, Pi.smul_apply, smul_eq_mul, Fin.cons_zero, Matrix.vecMul_eq_sum,
    Finset.sum_apply]

private theorem vecMul_or_left (P₁ P₂ : MonotoneSpanProgram F Party) (i : Party)
    (w : Fin ((P₁.or P₂).rowDim i) → F) (j₁ : Fin P₁.tailDim) :
    (w ᵥ* (P₁.or P₂).matrix i) (Fin.castAdd P₂.tailDim j₁).succ =
      ((fun r₁ => w (finSumFinEquiv (Sum.inl r₁))) ᵥ* P₁.matrix i) j₁.succ := by
  let idx : Fin ((P₁.or P₂).tailDim + 1) := (Fin.castAdd P₂.tailDim j₁).succ
  change (w ᵥ* (P₁.or P₂).matrix i) idx = _
  rw [Matrix.vecMul_eq_sum, Finset.sum_apply, sum_or_rowDim]
  simp only [or_matrix_inl, or_matrix_inr]
  let lhs :=
    ∑ x : Fin (P₁.rowDim i),
      (w (finSumFinEquiv (Sum.inl x)) • Fin.cons (α := fun _ => F) (P₁.matrix i x 0)
        (Fin.append (Fin.tail (P₁.matrix i x)) 0)) (Fin.castAdd P₂.tailDim j₁).succ +
    ∑ x : Fin (P₂.rowDim i),
      (w (finSumFinEquiv (Sum.inr x)) • Fin.cons (α := fun _ => F) (P₂.matrix i x 0)
        (Fin.append 0 (Fin.tail (P₂.matrix i x)))) (Fin.castAdd P₂.tailDim j₁).succ
  change lhs = _
  simp only [lhs, Pi.smul_apply, smul_eq_mul, Fin.cons_succ, Fin.append_left, Fin.tail,
    Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero, Matrix.vecMul_eq_sum,
    Finset.sum_apply]

private theorem vecMul_or_right (P₁ P₂ : MonotoneSpanProgram F Party) (i : Party)
    (w : Fin ((P₁.or P₂).rowDim i) → F) (j₂ : Fin P₂.tailDim) :
    (w ᵥ* (P₁.or P₂).matrix i) (Fin.natAdd P₁.tailDim j₂).succ =
      ((fun r₂ => w (finSumFinEquiv (Sum.inr r₂))) ᵥ* P₂.matrix i) j₂.succ := by
  let idx : Fin ((P₁.or P₂).tailDim + 1) := (Fin.natAdd P₁.tailDim j₂).succ
  change (w ᵥ* (P₁.or P₂).matrix i) idx = _
  rw [Matrix.vecMul_eq_sum, Finset.sum_apply, sum_or_rowDim]
  simp only [or_matrix_inl, or_matrix_inr]
  let lhs :=
    ∑ x : Fin (P₁.rowDim i),
      (w (finSumFinEquiv (Sum.inl x)) • Fin.cons (α := fun _ => F) (P₁.matrix i x 0)
        (Fin.append (Fin.tail (P₁.matrix i x)) 0)) (Fin.natAdd P₁.tailDim j₂).succ +
    ∑ x : Fin (P₂.rowDim i),
      (w (finSumFinEquiv (Sum.inr x)) • Fin.cons (α := fun _ => F) (P₂.matrix i x 0)
        (Fin.append 0 (Fin.tail (P₂.matrix i x)))) (Fin.natAdd P₁.tailDim j₂).succ
  change lhs = _
  simp only [lhs, Pi.smul_apply, smul_eq_mul, Fin.cons_succ, Fin.append_right, Fin.tail,
    Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add, Matrix.vecMul_eq_sum,
    Finset.sum_apply]

/-- **Karchmer–Wigderson OR-Closure**: `P₁.or P₂` accepts coalition `s` iff `P₁` or `P₂` accepts
`s`. -/
theorem or_accepts_iff (P₁ P₂ : MonotoneSpanProgram F Party) (s : Finset Party) :
    (P₁.or P₂).Accepts s ↔ P₁.Accepts s ∨ P₂.Accepts s := by
  rw [accepts_iff_exists_vecMul, accepts_iff_exists_vecMul, accepts_iff_exists_vecMul]
  constructor
  · rintro ⟨w, hw⟩
    let w₁ : (i : s) → Fin (P₁.rowDim i.val) → F :=
      fun i r₁ => w i (finSumFinEquiv (Sum.inl r₁))
    let w₂ : (i : s) → Fin (P₂.rowDim i.val) → F :=
      fun i r₂ => w i (finSumFinEquiv (Sum.inr r₂))
    have h0 :
        ∑ i : s, (w₁ i ᵥ* P₁.matrix i.val) 0 + ∑ i : s, (w₂ i ᵥ* P₂.matrix i.val) 0 = 1 := by
      have h := congrFun hw 0
      simp only [Finset.sum_apply, vecMul_or_zero, target, Pi.single_eq_same] at h
      simpa [w₁, w₂, Finset.sum_add_distrib] using h
    have hne :
        (∑ i : s, (w₁ i ᵥ* P₁.matrix i.val) 0) ≠ 0 ∨
          (∑ i : s, (w₂ i ᵥ* P₂.matrix i.val) 0) ≠ 0 := by
      by_contra hboth
      push Not at hboth
      rw [hboth.left, hboth.right, zero_add] at h0
      exact zero_ne_one h0
    rcases hne with ha | hb
    · left
      let a := ∑ i : s, (w₁ i ᵥ* P₁.matrix i.val) 0
      refine ⟨fun i => a⁻¹ • w₁ i, ?_⟩
      simp_rw [Matrix.smul_vecMul]
      rw [← Finset.smul_sum]
      ext j
      induction j using Fin.cases with
      | zero =>
        simp only [Pi.smul_apply, smul_eq_mul, target, Pi.single_eq_same, Finset.sum_apply]
        exact inv_mul_cancel₀ ha
      | succ j₁ =>
        let idx : Fin ((P₁.or P₂).tailDim + 1) := (Fin.castAdd P₂.tailDim j₁).succ
        have hk := congrFun hw idx
        rw [Finset.sum_apply] at hk
        change (∑ i : s, (w i ᵥ* (P₁.or P₂).matrix i.val) (Fin.castAdd P₂.tailDim j₁).succ) =
          (P₁.or P₂).target idx at hk
        simp only [vecMul_or_left, target] at hk
        have hneIdx : idx ≠ 0 := Fin.ne_of_val_ne (Nat.succ_ne_zero _)
        rw [Pi.single_eq_of_ne hneIdx] at hk
        have hzero : (∑ i : s, (w₁ i ᵥ* P₁.matrix i.val) j₁.succ) = 0 := hk
        simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply, target]
        rw [hzero, mul_zero, Pi.single_eq_of_ne (Fin.succ_ne_zero j₁)]
    · right
      let b := ∑ i : s, (w₂ i ᵥ* P₂.matrix i.val) 0
      refine ⟨fun i => b⁻¹ • w₂ i, ?_⟩
      simp_rw [Matrix.smul_vecMul]
      rw [← Finset.smul_sum]
      ext j
      induction j using Fin.cases with
      | zero =>
        simp only [Pi.smul_apply, smul_eq_mul, target, Pi.single_eq_same, Finset.sum_apply]
        exact inv_mul_cancel₀ hb
      | succ j₂ =>
        let idx : Fin ((P₁.or P₂).tailDim + 1) := (Fin.natAdd P₁.tailDim j₂).succ
        have hk := congrFun hw idx
        rw [Finset.sum_apply] at hk
        change (∑ i : s, (w i ᵥ* (P₁.or P₂).matrix i.val) (Fin.natAdd P₁.tailDim j₂).succ) =
          (P₁.or P₂).target idx at hk
        simp only [vecMul_or_right, target] at hk
        have hneIdx : idx ≠ 0 := Fin.ne_of_val_ne (Nat.succ_ne_zero _)
        rw [Pi.single_eq_of_ne hneIdx] at hk
        have hzero : (∑ i : s, (w₂ i ᵥ* P₂.matrix i.val) j₂.succ) = 0 := hk
        simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply, target]
        rw [hzero, mul_zero, Pi.single_eq_of_ne (Fin.succ_ne_zero j₂)]
  · rintro (⟨w₁, hw₁⟩ | ⟨w₂, hw₂⟩)
    · let w : (i : s) → Fin ((P₁.or P₂).rowDim i.val) → F := fun i r =>
        match finSumFinEquiv.symm r with
        | Sum.inl r₁ => w₁ i r₁
        | Sum.inr _ => 0
      have hwL : ∀ i : s, (fun r₁ => w i (finSumFinEquiv (Sum.inl r₁))) = w₁ i := fun i => by
        ext r₁
        dsimp only [w]
        change (match (finSumFinEquiv : Fin (P₁.rowDim i.val) ⊕ Fin (P₂.rowDim i.val) ≃
            Fin (P₁.rowDim i.val + P₂.rowDim i.val)).symm (finSumFinEquiv (Sum.inl r₁)) with
          | Sum.inl r₁ => w₁ i r₁
          | Sum.inr _ => 0) = w₁ i r₁
        rw [Equiv.symm_apply_apply]
      have hwR : ∀ i : s, (fun r₂ => w i (finSumFinEquiv (Sum.inr r₂))) = 0 := fun i => by
        ext r₂
        dsimp only [w]
        change (match (finSumFinEquiv : Fin (P₁.rowDim i.val) ⊕ Fin (P₂.rowDim i.val) ≃
            Fin (P₁.rowDim i.val + P₂.rowDim i.val)).symm (finSumFinEquiv (Sum.inr r₂)) with
          | Sum.inl r₁ => w₁ i r₁
          | Sum.inr _ => 0) = 0
        rw [Equiv.symm_apply_apply]
      refine ⟨w, ?_⟩
      ext j
      induction j using Fin.cases with
      | zero =>
        simp only [Finset.sum_apply, vecMul_or_zero, hwL, hwR, Matrix.zero_vecMul, Pi.zero_apply,
          add_zero, target, Pi.single_eq_same]
        simpa [target] using congrFun hw₁ 0
      | succ k =>
        dsimp only [or] at k
        refine Fin.addCases (fun j₁ => ?_) (fun j₂ => ?_) k
        · let idx : Fin ((P₁.or P₂).tailDim + 1) := (Fin.castAdd P₂.tailDim j₁).succ
          change (∑ i : s, w i ᵥ* (P₁.or P₂).matrix i.val) idx = (P₁.or P₂).target idx
          rw [Finset.sum_apply]
          change (∑ i : s, (w i ᵥ* (P₁.or P₂).matrix i.val)
              (Fin.castAdd P₂.tailDim j₁).succ) =
            (P₁.or P₂).target idx
          simp_rw [vecMul_or_left, hwL]
          have h1 := congrFun hw₁ j₁.succ
          simp only [Finset.sum_apply, target, Pi.single_eq_of_ne (Fin.succ_ne_zero j₁)] at h1
          rw [h1, target, Pi.single_eq_of_ne (Fin.ne_of_val_ne (Nat.succ_ne_zero _))]
        · let idx : Fin ((P₁.or P₂).tailDim + 1) := (Fin.natAdd P₁.tailDim j₂).succ
          change (∑ i : s, w i ᵥ* (P₁.or P₂).matrix i.val) idx = (P₁.or P₂).target idx
          rw [Finset.sum_apply]
          change (∑ i : s, (w i ᵥ* (P₁.or P₂).matrix i.val)
              (Fin.natAdd P₁.tailDim j₂).succ) =
            (P₁.or P₂).target idx
          simp_rw [vecMul_or_right, hwR, Matrix.zero_vecMul, Pi.zero_apply, Finset.sum_const_zero]
          rw [target, Pi.single_eq_of_ne (Fin.ne_of_val_ne (Nat.succ_ne_zero _))]
    · let w : (i : s) → Fin ((P₁.or P₂).rowDim i.val) → F := fun i r =>
        match finSumFinEquiv.symm r with
        | Sum.inl _ => 0
        | Sum.inr r₂ => w₂ i r₂
      have hwL : ∀ i : s, (fun r₁ => w i (finSumFinEquiv (Sum.inl r₁))) = 0 := fun i => by
        ext r₁
        dsimp only [w]
        change (match (finSumFinEquiv : Fin (P₁.rowDim i.val) ⊕ Fin (P₂.rowDim i.val) ≃
            Fin (P₁.rowDim i.val + P₂.rowDim i.val)).symm (finSumFinEquiv (Sum.inl r₁)) with
          | Sum.inl _ => 0
          | Sum.inr r₂ => w₂ i r₂) = 0
        rw [Equiv.symm_apply_apply]
      have hwR : ∀ i : s, (fun r₂ => w i (finSumFinEquiv (Sum.inr r₂))) = w₂ i := fun i => by
        ext r₂
        dsimp only [w]
        change (match (finSumFinEquiv : Fin (P₁.rowDim i.val) ⊕ Fin (P₂.rowDim i.val) ≃
            Fin (P₁.rowDim i.val + P₂.rowDim i.val)).symm (finSumFinEquiv (Sum.inr r₂)) with
          | Sum.inl _ => 0
          | Sum.inr r₂ => w₂ i r₂) = w₂ i r₂
        rw [Equiv.symm_apply_apply]
      refine ⟨w, ?_⟩
      ext j
      induction j using Fin.cases with
      | zero =>
        simp only [Finset.sum_apply, vecMul_or_zero, hwL, hwR, Matrix.zero_vecMul, Pi.zero_apply,
          zero_add, target, Pi.single_eq_same]
        simpa [target] using congrFun hw₂ 0
      | succ k =>
        dsimp only [or] at k
        refine Fin.addCases (fun j₁ => ?_) (fun j₂ => ?_) k
        · let idx : Fin ((P₁.or P₂).tailDim + 1) := (Fin.castAdd P₂.tailDim j₁).succ
          change (∑ i : s, w i ᵥ* (P₁.or P₂).matrix i.val) idx = (P₁.or P₂).target idx
          rw [Finset.sum_apply]
          change (∑ i : s, (w i ᵥ* (P₁.or P₂).matrix i.val)
              (Fin.castAdd P₂.tailDim j₁).succ) =
            (P₁.or P₂).target idx
          simp_rw [vecMul_or_left, hwL, Matrix.zero_vecMul, Pi.zero_apply, Finset.sum_const_zero]
          rw [target, Pi.single_eq_of_ne (Fin.ne_of_val_ne (Nat.succ_ne_zero _))]
        · let idx : Fin ((P₁.or P₂).tailDim + 1) := (Fin.natAdd P₁.tailDim j₂).succ
          change (∑ i : s, w i ᵥ* (P₁.or P₂).matrix i.val) idx = (P₁.or P₂).target idx
          rw [Finset.sum_apply]
          change (∑ i : s, (w i ᵥ* (P₁.or P₂).matrix i.val)
              (Fin.natAdd P₁.tailDim j₂).succ) =
            (P₁.or P₂).target idx
          simp_rw [vecMul_or_right, hwR]
          have h2 := congrFun hw₂ j₂.succ
          simp only [Finset.sum_apply, target, Pi.single_eq_of_ne (Fin.succ_ne_zero j₂)] at h2
          rw [h2, target, Pi.single_eq_of_ne (Fin.ne_of_val_ne (Nat.succ_ne_zero _))]

/-- AND-composition `P₁.and P₂` of two monotone span programs (Karchmer–Wigderson, 1993):
party `i` receives `P₁.rowDim i + P₂.rowDim i` rows, introducing one shared splitting column `1`
together with disjoint auxiliary columns `Fin (P₁.tailDim + P₂.tailDim)`. -/
@[expose] def and (P₁ P₂ : MonotoneSpanProgram F Party) : MonotoneSpanProgram F Party where
  tailDim := (P₁.tailDim + P₂.tailDim) + 1
  rowDim i := P₁.rowDim i + P₂.rowDim i
  matrix i r :=
    match finSumFinEquiv.symm r with
    | Sum.inl r₁ =>
        Fin.cons (α := fun _ => F) (P₁.matrix i r₁ 0)
          (Fin.cons (α := fun _ => F) (-P₁.matrix i r₁ 0)
            (Fin.append (Fin.tail (P₁.matrix i r₁)) 0))
    | Sum.inr r₂ =>
        Fin.cons (α := fun _ => F) 0
          (Fin.cons (α := fun _ => F) (P₂.matrix i r₂ 0)
            (Fin.append 0 (Fin.tail (P₂.matrix i r₂))))

@[simp]
theorem and_rowDim (P₁ P₂ : MonotoneSpanProgram F Party) (i : Party) :
    (P₁.and P₂).rowDim i = P₁.rowDim i + P₂.rowDim i :=
  rfl

theorem and_matrix_inl (P₁ P₂ : MonotoneSpanProgram F Party) (i : Party)
    (r₁ : Fin (P₁.rowDim i)) :
    (P₁.and P₂).matrix i (finSumFinEquiv (Sum.inl r₁)) =
      Fin.cons (α := fun _ => F) (P₁.matrix i r₁ 0)
        (Fin.cons (α := fun _ => F) (-P₁.matrix i r₁ 0)
          (Fin.append (Fin.tail (P₁.matrix i r₁)) 0)) := by
  simp [and]

theorem and_matrix_inr (P₁ P₂ : MonotoneSpanProgram F Party) (i : Party)
    (r₂ : Fin (P₂.rowDim i)) :
    (P₁.and P₂).matrix i (finSumFinEquiv (Sum.inr r₂)) =
      Fin.cons (α := fun _ => F) 0
        (Fin.cons (α := fun _ => F) (P₂.matrix i r₂ 0)
          (Fin.append 0 (Fin.tail (P₂.matrix i r₂)))) := by
  simp [and]

private theorem sum_and_rowDim {M : Type*} [AddCommMonoid M]
    (P₁ P₂ : MonotoneSpanProgram F Party) (i : Party)
    (f : Fin ((P₁.and P₂).rowDim i) → M) :
    (∑ r, f r) =
      (∑ r₁ : Fin (P₁.rowDim i), f (finSumFinEquiv (Sum.inl r₁))) +
        (∑ r₂ : Fin (P₂.rowDim i), f (finSumFinEquiv (Sum.inr r₂))) := by
  let e : Fin (P₁.rowDim i) ⊕ Fin (P₂.rowDim i) ≃ Fin ((P₁.and P₂).rowDim i) := finSumFinEquiv
  rw [← e.sum_comp, Fintype.sum_sum_type]
  rfl

private theorem vecMul_and_zero (P₁ P₂ : MonotoneSpanProgram F Party) (i : Party)
    (w : Fin ((P₁.and P₂).rowDim i) → F) :
    (w ᵥ* (P₁.and P₂).matrix i) 0 =
      ((fun r₁ => w (finSumFinEquiv (Sum.inl r₁))) ᵥ* P₁.matrix i) 0 := by
  rw [Matrix.vecMul_eq_sum, Finset.sum_apply, sum_and_rowDim]
  simp only [and_matrix_inl, and_matrix_inr]
  let lhs :=
    ∑ x : Fin (P₁.rowDim i),
      (w (finSumFinEquiv (Sum.inl x)) • Fin.cons (α := fun _ => F) (P₁.matrix i x 0)
        (Fin.cons (α := fun _ => F) (-P₁.matrix i x 0)
          (Fin.append (Fin.tail (P₁.matrix i x)) 0)))
        (0 : Fin (((P₁.tailDim + P₂.tailDim) + 1) + 1)) +
    ∑ x : Fin (P₂.rowDim i),
      (w (finSumFinEquiv (Sum.inr x)) • Fin.cons (α := fun _ => F) 0
        (Fin.cons (α := fun _ => F) (P₂.matrix i x 0)
          (Fin.append 0 (Fin.tail (P₂.matrix i x)))))
        (0 : Fin (((P₁.tailDim + P₂.tailDim) + 1) + 1))
  change lhs = _
  simp only [lhs, Pi.smul_apply, smul_eq_mul, Fin.cons_zero, mul_zero, Finset.sum_const_zero,
    add_zero, Matrix.vecMul_eq_sum, Finset.sum_apply]

private theorem vecMul_and_one (P₁ P₂ : MonotoneSpanProgram F Party) (i : Party)
    (w : Fin ((P₁.and P₂).rowDim i) → F) :
    (w ᵥ* (P₁.and P₂).matrix i) (1 : Fin ((P₁.and P₂).tailDim + 1)) =
      -((fun r₁ => w (finSumFinEquiv (Sum.inl r₁))) ᵥ* P₁.matrix i) 0 +
        ((fun r₂ => w (finSumFinEquiv (Sum.inr r₂))) ᵥ* P₂.matrix i) 0 := by
  rw [Matrix.vecMul_eq_sum, Finset.sum_apply, sum_and_rowDim]
  simp only [and_matrix_inl, and_matrix_inr]
  let lhs :=
    ∑ x : Fin (P₁.rowDim i),
      (w (finSumFinEquiv (Sum.inl x)) • Fin.cons (α := fun _ => F) (P₁.matrix i x 0)
        (Fin.cons (α := fun _ => F) (-P₁.matrix i x 0)
          (Fin.append (Fin.tail (P₁.matrix i x)) 0)))
        (0 : Fin ((P₁.tailDim + P₂.tailDim) + 1)).succ +
    ∑ x : Fin (P₂.rowDim i),
      (w (finSumFinEquiv (Sum.inr x)) • Fin.cons (α := fun _ => F) 0
        (Fin.cons (α := fun _ => F) (P₂.matrix i x 0)
          (Fin.append 0 (Fin.tail (P₂.matrix i x)))))
        (0 : Fin ((P₁.tailDim + P₂.tailDim) + 1)).succ
  change lhs = _
  simp only [lhs, Pi.smul_apply, smul_eq_mul, Fin.cons_succ, Fin.cons_zero, mul_neg,
    Finset.sum_neg_distrib, Matrix.vecMul_eq_sum, Finset.sum_apply]

private theorem vecMul_and_left (P₁ P₂ : MonotoneSpanProgram F Party) (i : Party)
    (w : Fin ((P₁.and P₂).rowDim i) → F) (j₁ : Fin P₁.tailDim) :
    (w ᵥ* (P₁.and P₂).matrix i) (Fin.castAdd P₂.tailDim j₁).succ.succ =
      ((fun r₁ => w (finSumFinEquiv (Sum.inl r₁))) ᵥ* P₁.matrix i) j₁.succ := by
  let idx : Fin ((P₁.and P₂).tailDim + 1) := (Fin.castAdd P₂.tailDim j₁).succ.succ
  change (w ᵥ* (P₁.and P₂).matrix i) idx = _
  rw [Matrix.vecMul_eq_sum, Finset.sum_apply, sum_and_rowDim]
  simp only [and_matrix_inl, and_matrix_inr]
  let lhs :=
    ∑ x : Fin (P₁.rowDim i),
      (w (finSumFinEquiv (Sum.inl x)) • Fin.cons (α := fun _ => F) (P₁.matrix i x 0)
        (Fin.cons (α := fun _ => F) (-P₁.matrix i x 0)
          (Fin.append (Fin.tail (P₁.matrix i x)) 0)))
        (Fin.castAdd P₂.tailDim j₁).succ.succ +
    ∑ x : Fin (P₂.rowDim i),
      (w (finSumFinEquiv (Sum.inr x)) • Fin.cons (α := fun _ => F) 0
        (Fin.cons (α := fun _ => F) (P₂.matrix i x 0)
          (Fin.append 0 (Fin.tail (P₂.matrix i x)))))
        (Fin.castAdd P₂.tailDim j₁).succ.succ
  change lhs = _
  simp only [lhs, Pi.smul_apply, smul_eq_mul, Fin.cons_succ, Fin.append_left, Fin.tail,
    Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero, Matrix.vecMul_eq_sum,
    Finset.sum_apply]

private theorem vecMul_and_right (P₁ P₂ : MonotoneSpanProgram F Party) (i : Party)
    (w : Fin ((P₁.and P₂).rowDim i) → F) (j₂ : Fin P₂.tailDim) :
    (w ᵥ* (P₁.and P₂).matrix i) (Fin.natAdd P₁.tailDim j₂).succ.succ =
      ((fun r₂ => w (finSumFinEquiv (Sum.inr r₂))) ᵥ* P₂.matrix i) j₂.succ := by
  let idx : Fin ((P₁.and P₂).tailDim + 1) := (Fin.natAdd P₁.tailDim j₂).succ.succ
  change (w ᵥ* (P₁.and P₂).matrix i) idx = _
  rw [Matrix.vecMul_eq_sum, Finset.sum_apply, sum_and_rowDim]
  simp only [and_matrix_inl, and_matrix_inr]
  let lhs :=
    ∑ x : Fin (P₁.rowDim i),
      (w (finSumFinEquiv (Sum.inl x)) • Fin.cons (α := fun _ => F) (P₁.matrix i x 0)
        (Fin.cons (α := fun _ => F) (-P₁.matrix i x 0)
          (Fin.append (Fin.tail (P₁.matrix i x)) 0)))
        (Fin.natAdd P₁.tailDim j₂).succ.succ +
    ∑ x : Fin (P₂.rowDim i),
      (w (finSumFinEquiv (Sum.inr x)) • Fin.cons (α := fun _ => F) 0
        (Fin.cons (α := fun _ => F) (P₂.matrix i x 0)
          (Fin.append 0 (Fin.tail (P₂.matrix i x)))))
        (Fin.natAdd P₁.tailDim j₂).succ.succ
  change lhs = _
  simp only [lhs, Pi.smul_apply, smul_eq_mul, Fin.cons_succ, Fin.append_right, Fin.tail,
    Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add, Matrix.vecMul_eq_sum,
    Finset.sum_apply]

/-- **Karchmer–Wigderson AND-Closure**: `P₁.and P₂` accepts coalition `s` iff both `P₁` and `P₂`
accept `s`. -/
theorem and_accepts_iff (P₁ P₂ : MonotoneSpanProgram F Party) (s : Finset Party) :
    (P₁.and P₂).Accepts s ↔ P₁.Accepts s ∧ P₂.Accepts s := by
  rw [accepts_iff_exists_vecMul, accepts_iff_exists_vecMul, accepts_iff_exists_vecMul]
  constructor
  · rintro ⟨w, hw⟩
    let w₁ : (i : s) → Fin (P₁.rowDim i.val) → F :=
      fun i r₁ => w i (finSumFinEquiv (Sum.inl r₁))
    let w₂ : (i : s) → Fin (P₂.rowDim i.val) → F :=
      fun i r₂ => w i (finSumFinEquiv (Sum.inr r₂))
    have h10 : ∑ i : s, (w₁ i ᵥ* P₁.matrix i.val) 0 = 1 := by
      have h := congrFun hw 0
      simp only [Finset.sum_apply, vecMul_and_zero, target, Pi.single_eq_same] at h
      exact h
    have h20 : ∑ i : s, (w₂ i ᵥ* P₂.matrix i.val) 0 = 1 := by
      have h := congrFun hw (1 : Fin ((P₁.and P₂).tailDim + 1))
      simp only [Finset.sum_apply, vecMul_and_one, Finset.sum_add_distrib, Finset.sum_neg_distrib,
        target] at h
      have hne10 : (1 : Fin ((P₁.and P₂).tailDim + 1)) ≠ 0 := by
        refine Fin.ne_of_val_ne ?_
        change (1 : Fin ((P₁.tailDim + P₂.tailDim + 1) + 1)).val ≠ 0
        rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
        exact one_ne_zero
      rw [Pi.single_eq_of_ne hne10] at h
      have h' : -((1 : F)) + ∑ i : s, (w₂ i ᵥ* P₂.matrix i.val) 0 = 0 := by rwa [h10] at h
      exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg, add_comm] using h')
    refine ⟨⟨w₁, ?_⟩, ⟨w₂, ?_⟩⟩
    · ext j
      induction j using Fin.cases with
      | zero =>
        simp only [Finset.sum_apply, target, Pi.single_eq_same]
        exact h10
      | succ j₁ =>
        let idx : Fin ((P₁.and P₂).tailDim + 1) := (Fin.castAdd P₂.tailDim j₁).succ.succ
        have hk := congrFun hw idx
        rw [Finset.sum_apply] at hk
        change (∑ i : s, (w i ᵥ* (P₁.and P₂).matrix i.val)
            (Fin.castAdd P₂.tailDim j₁).succ.succ) = (P₁.and P₂).target idx at hk
        simp only [vecMul_and_left, target] at hk
        have hneIdx : idx ≠ 0 := Fin.ne_of_val_ne (Nat.succ_ne_zero _)
        rw [Pi.single_eq_of_ne hneIdx] at hk
        simpa [w₁, target, Pi.single_eq_of_ne (Fin.succ_ne_zero j₁)] using hk
    · ext j
      induction j using Fin.cases with
      | zero =>
        simp only [Finset.sum_apply, target, Pi.single_eq_same]
        exact h20
      | succ j₂ =>
        let idx : Fin ((P₁.and P₂).tailDim + 1) := (Fin.natAdd P₁.tailDim j₂).succ.succ
        have hk := congrFun hw idx
        rw [Finset.sum_apply] at hk
        change (∑ i : s, (w i ᵥ* (P₁.and P₂).matrix i.val)
            (Fin.natAdd P₁.tailDim j₂).succ.succ) = (P₁.and P₂).target idx at hk
        simp only [vecMul_and_right, target] at hk
        have hneIdx : idx ≠ 0 := Fin.ne_of_val_ne (Nat.succ_ne_zero _)
        rw [Pi.single_eq_of_ne hneIdx] at hk
        simpa [w₂, target, Pi.single_eq_of_ne (Fin.succ_ne_zero j₂)] using hk
  · rintro ⟨⟨w₁, hw₁⟩, ⟨w₂, hw₂⟩⟩
    let w : (i : s) → Fin ((P₁.and P₂).rowDim i.val) → F := fun i r =>
      match finSumFinEquiv.symm r with
      | Sum.inl r₁ => w₁ i r₁
      | Sum.inr r₂ => w₂ i r₂
    have hwL : ∀ i : s, (fun r₁ => w i (finSumFinEquiv (Sum.inl r₁))) = w₁ i := fun i => by
      ext r₁
      dsimp only [w]
      change (match (finSumFinEquiv : Fin (P₁.rowDim i.val) ⊕ Fin (P₂.rowDim i.val) ≃
          Fin (P₁.rowDim i.val + P₂.rowDim i.val)).symm (finSumFinEquiv (Sum.inl r₁)) with
        | Sum.inl r₁ => w₁ i r₁
        | Sum.inr r₂ => w₂ i r₂) = w₁ i r₁
      rw [Equiv.symm_apply_apply]
    have hwR : ∀ i : s, (fun r₂ => w i (finSumFinEquiv (Sum.inr r₂))) = w₂ i := fun i => by
      ext r₂
      dsimp only [w]
      change (match (finSumFinEquiv : Fin (P₁.rowDim i.val) ⊕ Fin (P₂.rowDim i.val) ≃
          Fin (P₁.rowDim i.val + P₂.rowDim i.val)).symm (finSumFinEquiv (Sum.inr r₂)) with
        | Sum.inl r₁ => w₁ i r₁
        | Sum.inr r₂ => w₂ i r₂) = w₂ i r₂
      rw [Equiv.symm_apply_apply]
    refine ⟨w, ?_⟩
    have h10 : ∑ i : s, (w₁ i ᵥ* P₁.matrix i.val) 0 = 1 := by
      simpa [target] using congrFun hw₁ 0
    have h20 : ∑ i : s, (w₂ i ᵥ* P₂.matrix i.val) 0 = 1 := by
      simpa [target] using congrFun hw₂ 0
    ext j
    induction j using Fin.cases with
    | zero =>
      simp only [Finset.sum_apply, vecMul_and_zero, hwL, target, Pi.single_eq_same]
      exact h10
    | succ k =>
      dsimp only [and] at k
      induction k using Fin.cases with
      | zero =>
        change (∑ i : s, w i ᵥ* (P₁.and P₂).matrix i.val) (1 : Fin ((P₁.and P₂).tailDim + 1)) =
          (P₁.and P₂).target (1 : Fin ((P₁.and P₂).tailDim + 1))
        rw [Finset.sum_apply]
        simp only [vecMul_and_one, hwL, hwR, Finset.sum_add_distrib, Finset.sum_neg_distrib, target]
        have hne10 : (1 : Fin ((P₁.and P₂).tailDim + 1)) ≠ 0 := by
          refine Fin.ne_of_val_ne ?_
          change (1 : Fin ((P₁.tailDim + P₂.tailDim + 1) + 1)).val ≠ 0
          rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
          exact one_ne_zero
        rw [Pi.single_eq_of_ne hne10, h10, h20]
        ring
      | succ m =>
        refine Fin.addCases (fun j₁ => ?_) (fun j₂ => ?_) m
        · let idx : Fin ((P₁.and P₂).tailDim + 1) := (Fin.castAdd P₂.tailDim j₁).succ.succ
          change (∑ i : s, w i ᵥ* (P₁.and P₂).matrix i.val) idx = (P₁.and P₂).target idx
          rw [Finset.sum_apply]
          change ∑ i : s, (w i ᵥ* (P₁.and P₂).matrix i.val) (Fin.castAdd P₂.tailDim j₁).succ.succ =
            (P₁.and P₂).target idx
          simp_rw [vecMul_and_left, hwL]
          have hj := congrFun hw₁ j₁.succ
          simp only [Finset.sum_apply, target, Pi.single_eq_of_ne (Fin.succ_ne_zero j₁)] at hj
          rw [hj, target, Pi.single_eq_of_ne (Fin.ne_of_val_ne (Nat.succ_ne_zero _))]
        · let idx : Fin ((P₁.and P₂).tailDim + 1) := (Fin.natAdd P₁.tailDim j₂).succ.succ
          change (∑ i : s, w i ᵥ* (P₁.and P₂).matrix i.val) idx = (P₁.and P₂).target idx
          rw [Finset.sum_apply]
          change ∑ i : s, (w i ᵥ* (P₁.and P₂).matrix i.val) (Fin.natAdd P₁.tailDim j₂).succ.succ =
            (P₁.and P₂).target idx
          simp_rw [vecMul_and_right, hwR]
          have hj := congrFun hw₂ j₂.succ
          simp only [Finset.sum_apply, target, Pi.single_eq_of_ne (Fin.succ_ne_zero j₂)] at hj
          rw [hj, target, Pi.single_eq_of_ne (Fin.ne_of_val_ne (Nat.succ_ne_zero _))]

end BinaryFields

end BinaryOps

end Composition

end Cslib.Circuits.MonotoneSpanProgram

namespace Cslib.Crypto.Protocols.SecretSharing

open Cslib.Circuits Cslib.Probability Cslib.Probability.PMF

section MSPAccessComposition

variable {F Party : Type*} [Field F]

/-- Access structure of `MonotoneSpanProgram.singleton F p` authorizes coalitions containing `p`.
-/
theorem singleton_accessStructure_authorized_iff [DecidableEq Party] (p : Party)
    (s : Finset Party) :
    (MonotoneSpanProgram.singleton F p).accessStructure.authorized s ↔ p ∈ s :=
  MonotoneSpanProgram.singleton_accepts_iff p s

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
      linearShare P₁ k₁ secret i r₁ := by
  simp only [linearShare, Matrix.mulVec, dotProduct, MonotoneSpanProgram.or_matrix_inl]
  change (∑ j : Fin ((P₁.tailDim + P₂.tailDim) + 1),
      Fin.cons (α := fun _ => F) (P₁.matrix i r₁ 0)
          (Fin.append (Fin.tail (P₁.matrix i r₁)) 0) j *
        Fin.cons (α := fun _ => F) secret (Fin.append k₁ k₂) j) = _
  rw [Fin.sum_univ_succ, Fin.sum_univ_add]
  simp only [Fin.cons_zero, Fin.cons_succ, Fin.append_left, Fin.append_right, Fin.tail,
    Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]

/-- Right share block of `P₁.or P₂` equals `linearShare P₂ k₂ secret`. -/
theorem linearShare_or_inr (P₁ P₂ : MonotoneSpanProgram F Party)
    (k₁ : LinearKey P₁) (k₂ : LinearKey P₂) (secret : F) (i : Party) (r₂ : Fin (P₂.rowDim i)) :
    linearShare (P₁.or P₂) (Fin.append k₁ k₂) secret i (finSumFinEquiv (Sum.inr r₂)) =
      linearShare P₂ k₂ secret i r₂ := by
  simp only [linearShare, Matrix.mulVec, dotProduct, MonotoneSpanProgram.or_matrix_inr]
  change (∑ j : Fin ((P₁.tailDim + P₂.tailDim) + 1),
      Fin.cons (α := fun _ => F) (P₂.matrix i r₂ 0)
          (Fin.append 0 (Fin.tail (P₂.matrix i r₂))) j *
        Fin.cons (α := fun _ => F) secret (Fin.append k₁ k₂) j) = _
  rw [Fin.sum_univ_succ, Fin.sum_univ_add]
  simp only [Fin.cons_zero, Fin.cons_succ, Fin.append_left, Fin.append_right, Fin.tail,
    Pi.zero_apply, zero_mul, Finset.sum_const_zero]
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, zero_add]

/-- Left share block of `P₁.and P₂` shares `secret - rSplit` under `P₁`. -/
theorem linearShare_and_inl (P₁ P₂ : MonotoneSpanProgram F Party)
    (rSplit : F) (k₁ : LinearKey P₁) (k₂ : LinearKey P₂) (secret : F)
    (i : Party) (r₁ : Fin (P₁.rowDim i)) :
    linearShare (P₁.and P₂) (Fin.cons (α := fun _ => F) rSplit (Fin.append k₁ k₂)) secret i
        (finSumFinEquiv (Sum.inl r₁)) =
      linearShare P₁ k₁ (secret - rSplit) i r₁ := by
  simp only [linearShare, Matrix.mulVec, dotProduct, MonotoneSpanProgram.and_matrix_inl]
  change (∑ j : Fin (((P₁.tailDim + P₂.tailDim) + 1) + 1),
      Fin.cons (α := fun _ => F) (P₁.matrix i r₁ 0)
          (Fin.cons (α := fun _ => F) (-P₁.matrix i r₁ 0)
            (Fin.append (Fin.tail (P₁.matrix i r₁)) 0)) j *
        Fin.cons (α := fun _ => F) secret
          (Fin.cons (α := fun _ => F) rSplit (Fin.append k₁ k₂)) j) = _
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_add]
  simp only [Fin.cons_zero, Fin.cons_succ, Fin.append_left, Fin.append_right, Fin.tail,
    Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  ring

/-- Right share block of `P₁.and P₂` shares `rSplit` under `P₂`. -/
theorem linearShare_and_inr (P₁ P₂ : MonotoneSpanProgram F Party)
    (rSplit : F) (k₁ : LinearKey P₁) (k₂ : LinearKey P₂) (secret : F)
    (i : Party) (r₂ : Fin (P₂.rowDim i)) :
    linearShare (P₁.and P₂) (Fin.cons (α := fun _ => F) rSplit (Fin.append k₁ k₂)) secret i
        (finSumFinEquiv (Sum.inr r₂)) =
      linearShare P₂ k₂ rSplit i r₂ := by
  simp only [linearShare, Matrix.mulVec, dotProduct, MonotoneSpanProgram.and_matrix_inr]
  change (∑ j : Fin (((P₁.tailDim + P₂.tailDim) + 1) + 1),
      Fin.cons (α := fun _ => F) 0
          (Fin.cons (α := fun _ => F) (P₂.matrix i r₂ 0)
            (Fin.append 0 (Fin.tail (P₂.matrix i r₂)))) j *
        Fin.cons (α := fun _ => F) secret
          (Fin.cons (α := fun _ => F) rSplit (Fin.append k₁ k₂)) j) = _
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_add]
  simp only [Fin.cons_zero, Fin.cons_succ, Fin.append_left, Fin.append_right, Fin.tail,
    Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add]
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]

/-- Correctness of `linearAccessScheme (P₁.or P₂)` for any coalition accepted by `P₁` or `P₂`. -/
theorem linearReconstruct_or_eq (P₁ P₂ : MonotoneSpanProgram F Party)
    (k : LinearKey (P₁.or P₂)) (secret : F) {s : Finset Party}
    (hs : P₁.Accepts s ∨ P₂.Accepts s) :
    linearReconstruct (P₁.or P₂) s (fun i => linearShare (P₁.or P₂) k secret i.val) =
      secret :=
  linearReconstruct_linearShare (P₁.or P₂) k secret
    ((MonotoneSpanProgram.or_accepts_iff P₁ P₂ s).mpr hs)

/-- Privacy preservation under OR-composition: any coalition rejected by both `P₁` and `P₂` has
secret-independent view distribution in `linearAccessScheme (P₁.or P₂)`. -/
theorem linearView_or_eq_of_not_accepts (P₁ P₂ : MonotoneSpanProgram F Party)
    {Q : PMF (LinearKey (P₁.or P₂))}
    (hQ : Q ∈ SourceClass.translationInvariant (LinearKey (P₁.or P₂)))
    {s : Finset Party} (hs₁ : ¬ P₁.Accepts s) (hs₂ : ¬ P₂.Accepts s) (secret₀ secret₁ : F) :
    AccessStructure.viewDistOf Q (linearShare (P₁.or P₂)) s secret₀ =
      AccessStructure.viewDistOf Q (linearShare (P₁.or P₂)) s secret₁ :=
  linearView_eq_of_not_accepts (P₁.or P₂) hQ
    (mt (MonotoneSpanProgram.or_accepts_iff P₁ P₂ s).mp (not_or.mpr ⟨hs₁, hs₂⟩)) secret₀ secret₁

/-- Correctness of `linearAccessScheme (P₁.and P₂)` for any coalition accepted by both `P₁` and
`P₂`. -/
theorem linearReconstruct_and_eq (P₁ P₂ : MonotoneSpanProgram F Party)
    (k : LinearKey (P₁.and P₂)) (secret : F) {s : Finset Party}
    (hs₁ : P₁.Accepts s) (hs₂ : P₂.Accepts s) :
    linearReconstruct (P₁.and P₂) s (fun i => linearShare (P₁.and P₂) k secret i.val) =
      secret :=
  linearReconstruct_linearShare (P₁.and P₂) k secret
    ((MonotoneSpanProgram.and_accepts_iff P₁ P₂ s).mpr ⟨hs₁, hs₂⟩)

/-- Privacy preservation under AND-composition: any coalition rejected by either `P₁` or `P₂` has
secret-independent view distribution in `linearAccessScheme (P₁.and P₂)`. -/
theorem linearView_and_eq_of_not_accepts (P₁ P₂ : MonotoneSpanProgram F Party)
    {Q : PMF (LinearKey (P₁.and P₂))}
    (hQ : Q ∈ SourceClass.translationInvariant (LinearKey (P₁.and P₂)))
    {s : Finset Party} (hs : ¬ P₁.Accepts s ∨ ¬ P₂.Accepts s) (secret₀ secret₁ : F) :
    AccessStructure.viewDistOf Q (linearShare (P₁.and P₂)) s secret₀ =
      AccessStructure.viewDistOf Q (linearShare (P₁.and P₂)) s secret₁ :=
  linearView_eq_of_not_accepts (P₁.and P₂) hQ
    (mt (MonotoneSpanProgram.and_accepts_iff P₁ P₂ s).mp
      (by rintro ⟨h1, h2⟩; exact hs.elim (fun hn => hn h1) (fun hn => hn h2)))
    secret₀ secret₁

end MSPAccessComposition

end Cslib.Crypto.Protocols.SecretSharing
