/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.Basic
public import CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.Privacy
public import CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.Recognition
public import CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.Sources
public import CslibFrontier.Crypto.Protocols.SecretSharing.Shamir.Linear
public import CslibFrontier.Languages.Probabilistic.Sharing

/-!
# Conjunctive and Disjunctive Compartment Secret Sharing

This module formalizes Simmons (1990) and Brickell (1989) conjunctive and disjunctive compartment
secret sharing over a field `F`, reusing `Cslib.Crypto.Protocols.SecretSharing.Shamir`,
`Cslib.ProbComp.completeShares`, and `Cslib.Crypto.Protocols.SecretSharing.AccessScheme`.

Parties are partitioned into `m` disjoint compartments indexed by `j : Fin m`, where compartment
`j` has `n j` members (`Member n`) and Shamir parameters `comp j : Shamir.Params F (Fin (n j))`
with threshold `t j = (comp j).threshold` (`t j < n j`) and nonzero distinct evaluation points.

1. **Conjunctive compartment sharing (`AND` of thresholds, `[NeZero m]`):**
   The secret `s : F` is additively split across the `m` compartments via
   `Cslib.ProbComp.completeShares m s k.outer`, and compartment `j`'s sub-secret is independently
   shared with Shamir parameters `comp j`. A coalition `S` is authorized iff every compartment `j`
   contributes at least `t j + 1` members (`conjAccess n comp`). Even if an unauthorized coalition
   holds all shares in every other compartment `j ≠ j₀`, having at most `t j₀` shares in a single
   compartment `j₀` leaves its joint view distribution strictly independent of the secret
   (`conjView_eq_of_le`, `conjUniform_shareDist_restrict_eq`).
2. **Disjunctive compartment sharing (`OR` of thresholds):**
   The same secret `s : F` is independently Shamir-shared across every compartment `j` using
   parameters `comp j`. A coalition `S` is authorized iff at least one compartment `j` contributes
   `t j + 1` members (`disjAccess n comp`), reconstructing from that compartment alone
   (`disjReconstruct_of_compartment`). Any coalition holding at most `t j` shares in every
   compartment simultaneously receives a uniform (hence secret-independent) joint view
   (`disjUniform_viewDist_eq`).

## Scope

This module models information-theoretic correctness, view indistinguishability, uniform marginal
views, and zero mutual information over any field `F` (`[Fintype F]` for uniform distributions).
General Brickell vector-space / monotone span programs beyond disjoint Shamir compartments,
computational hardness reductions, and verifiable / proactive compartment extensions are out of
scope.

## Main definitions

* `Cslib.Crypto.Protocols.SecretSharing.Compartment.Member`: party `(comp, idx)` in one of `m`
  disjoint compartments of sizes `n : Fin m → ℕ`.
* `Cslib.Crypto.Protocols.SecretSharing.Compartment.compSlice`: restriction of a coalition to
  compartment `j`.
* `Cslib.Crypto.Protocols.SecretSharing.Compartment.ConjKey`: key pair `(outer, inner)` for
  conjunctive compartment sharing.
* `Cslib.Crypto.Protocols.SecretSharing.Compartment.conjAccess`,
  `Cslib.Crypto.Protocols.SecretSharing.Compartment.conjShare`,
  `Cslib.Crypto.Protocols.SecretSharing.Compartment.conjReconstruct`,
  `Cslib.Crypto.Protocols.SecretSharing.Compartment.conjAccessScheme`,
  `Cslib.Crypto.Protocols.SecretSharing.Compartment.conjUniformAccessScheme`: conjunctive
  compartment secret sharing.
* `Cslib.Crypto.Protocols.SecretSharing.Compartment.DisjKey`,
  `Cslib.Crypto.Protocols.SecretSharing.Compartment.disjAccess`,
  `Cslib.Crypto.Protocols.SecretSharing.Compartment.disjShare`,
  `Cslib.Crypto.Protocols.SecretSharing.Compartment.disjReconstruct`,
  `Cslib.Crypto.Protocols.SecretSharing.Compartment.disjAccessScheme`,
  `Cslib.Crypto.Protocols.SecretSharing.Compartment.disjUniformAccessScheme`: disjunctive
  compartment secret sharing.

## Main results

* `Cslib.Crypto.Protocols.SecretSharing.Compartment.conjReconstruct_conjShare`: conjunctive
  reconstruction for every coalition satisfying all compartment thresholds (`[NeZero m]`).
* `Cslib.Crypto.Protocols.SecretSharing.Compartment.conjView_eq_of_le`,
  `Cslib.Crypto.Protocols.SecretSharing.Compartment.conjUniform_viewDist_eq_of_le`,
  `Cslib.Crypto.Protocols.SecretSharing.Compartment.conjUniform_shareDist_restrict_eq`,
  `Cslib.Crypto.Protocols.SecretSharing.Compartment.conjUniform_mutualInfo_eq_zero`: exact
  unconditional conjunctive privacy even under full leakage of all other compartments.
* `Cslib.Crypto.Protocols.SecretSharing.Compartment.disjReconstruct_disjShare`,
  `Cslib.Crypto.Protocols.SecretSharing.Compartment.disjReconstruct_of_compartment`: disjunctive
  reconstruction from any authorized compartment alone.
* `Cslib.Crypto.Protocols.SecretSharing.Compartment.disjUniform_viewDist_eq`,
  `Cslib.Crypto.Protocols.SecretSharing.Compartment.disjUniform_shareDist_restrict_eq`,
  `Cslib.Crypto.Protocols.SecretSharing.Compartment.disjUniform_mutualInfo_eq_zero`: exact
  joint marginal uniformity across all compartments for disjunctive unauthorized coalitions.
* `Cslib.Crypto.Protocols.SecretSharing.Compartment.conjAccess_le_disjAccess`,
  `Cslib.Crypto.Protocols.SecretSharing.Compartment.not_perfectlyCorrect_conjAccess_zero`:
  structural comparison and `m = 0` empty-compartment impossibility.

## References

* G. J. Simmons, *How to (Really) Share a Secret*, CRYPTO 1988 / J. Cryptology 1990.
* E. F. Brickell, *Some Ideal Secret Sharing Schemes*, EUROCRYPT 1989 / J. Combin. Math. Combin.
  Comput. 1989.
-/

public section

namespace Cslib.Crypto.Protocols.SecretSharing.Compartment

open Cslib.Crypto.Protocols.SecretSharing
open Cslib.Probability Cslib.Probability.PMF

/-! ### 1. Parties and compartment slices -/

section Parties

/-- A party belonging to one of `m` disjoint compartments, with compartment `comp : Fin m` and
within-compartment index `idx : Fin (n comp)`. -/
@[ext]
structure Member {m : ℕ} (n : Fin m → ℕ) where
  /-- Compartment index. -/
  comp : Fin m
  /-- Member index within compartment `comp`. -/
  idx : Fin (n comp)

instance {m : ℕ} (n : Fin m → ℕ) : DecidableEq (Member n)
  | ⟨j₁, i₁⟩, ⟨j₂, i₂⟩ =>
    if hj : j₁ = j₂ then
      if hi : (hj ▸ i₁) = i₂ then
        isTrue (by subst hj; subst hi; rfl)
      else
        isFalse (by rintro ⟨⟩; exact hi rfl)
    else
      isFalse (by rintro ⟨⟩; exact hj rfl)

/-- Equivalence between `Member n` and the dependent sum `Σ j : Fin m, Fin (n j)`. -/
@[expose] def memberEquivSigma {m : ℕ} (n : Fin m → ℕ) :
    Member n ≃ Σ j : Fin m, Fin (n j) where
  toFun p := ⟨p.comp, p.idx⟩
  invFun := fun ⟨j, i⟩ => ⟨j, i⟩
  left_inv := fun ⟨_, _⟩ => rfl
  right_inv := fun ⟨_, _⟩ => rfl

instance {m : ℕ} (n : Fin m → ℕ) : Fintype (Member n) :=
  Fintype.ofEquiv (Σ j : Fin m, Fin (n j)) (memberEquivSigma n).symm

/-- Total number of members across all compartments is `∑ j : Fin m, n j`. -/
theorem card_member {m : ℕ} (n : Fin m → ℕ) :
    Fintype.card (Member n) = ∑ j : Fin m, n j := by
  rw [Fintype.card_congr (memberEquivSigma n), Fintype.card_sigma]
  simp

/-- The subset of members of compartment `j` present in coalition `s`. -/
@[expose] def compSlice {m : ℕ} {n : Fin m → ℕ} (s : Finset (Member n)) (j : Fin m) :
    Finset (Fin (n j)) :=
  Finset.univ.filter fun i => (⟨j, i⟩ : Member n) ∈ s

@[simp]
theorem mem_compSlice {m : ℕ} {n : Fin m → ℕ} (s : Finset (Member n)) (j : Fin m)
    (i : Fin (n j)) :
    i ∈ compSlice s j ↔ (⟨j, i⟩ : Member n) ∈ s := by
  simp [compSlice]

theorem compSlice_mono {m : ℕ} {n : Fin m → ℕ} {s t : Finset (Member n)} (hst : s ⊆ t)
    (j : Fin m) :
    compSlice s j ⊆ compSlice t j := by
  intro i hi
  exact (mem_compSlice t j i).mpr (hst ((mem_compSlice s j i).mp hi))

@[simp]
theorem compSlice_empty {m : ℕ} {n : Fin m → ℕ} (j : Fin m) :
    compSlice (∅ : Finset (Member n)) j = ∅ := by
  ext i
  simp

@[simp]
theorem compSlice_univ {m : ℕ} {n : Fin m → ℕ} (j : Fin m) :
    compSlice (Finset.univ : Finset (Member n)) j = Finset.univ := by
  ext i
  simp

private theorem viewDistOf_eq_map_restrict {Secret Key Party : Type*} {Share : Party → Type*}
    (P : PMF Key) (share : Key → Secret → (i : Party) → Share i)
    (s : Finset Party) (secret : Secret) :
    AccessStructure.viewDistOf P share s secret =
      (P.map fun k => share k secret).map s.restrict := by
  rw [AccessStructure.viewDistOf, PMF.map_comp]
  rfl

end Parties

/-! ### 2. Conjunctive compartment secret sharing (`AND`) -/

section Conjunctive

/-- Key material for conjunctive compartment sharing: outer additive pads across the first `m - 1`
compartments, paired with inner Shamir tail coefficients for each compartment. -/
@[ext]
structure ConjKey (F : Type*) {m : ℕ} (n : Fin m → ℕ) [Field F]
    (comp : ∀ j : Fin m, Shamir.Params F (Fin (n j))) where
  /-- Outer additive pads across the first `m - 1` compartments. -/
  outer : Fin (m - 1) → F
  /-- Inner Shamir tail coefficients for each compartment. -/
  inner : ∀ j : Fin m, Shamir.Randomness (comp j)

/-- Equivalence between `ConjKey F n comp` and its underlying pair of outer and inner vectors. -/
@[expose] def conjKeyEquiv {F : Type*} {m : ℕ} {n : Fin m → ℕ} [Field F]
    (comp : ∀ j : Fin m, Shamir.Params F (Fin (n j))) :
    ConjKey F n comp ≃ (Fin (m - 1) → F) × (∀ j : Fin m, Shamir.Randomness (comp j)) where
  toFun k := (k.outer, k.inner)
  invFun := fun ⟨o, i⟩ => ⟨o, i⟩
  left_inv := fun ⟨_, _⟩ => rfl
  right_inv := fun ⟨_, _⟩ => rfl

instance {F : Type*} {m : ℕ} {n : Fin m → ℕ} [Field F] [Fintype F]
    (comp : ∀ j : Fin m, Shamir.Params F (Fin (n j))) :
    Fintype (ConjKey F n comp) :=
  Fintype.ofEquiv _ (conjKeyEquiv comp).symm

instance {F : Type*} {m : ℕ} {n : Fin m → ℕ} [Field F]
    (comp : ∀ j : Fin m, Shamir.Params F (Fin (n j))) :
    Nonempty (ConjKey F n comp) :=
  ⟨⟨0, 0⟩⟩

instance {F : Type*} {m : ℕ} {n : Fin m → ℕ} [Field F]
    (comp : ∀ j : Fin m, Shamir.Params F (Fin (n j))) :
    Zero (ConjKey F n comp) :=
  ⟨⟨0, 0⟩⟩

instance {F : Type*} {m : ℕ} {n : Fin m → ℕ} [Field F]
    (comp : ∀ j : Fin m, Shamir.Params F (Fin (n j))) :
    Add (ConjKey F n comp) :=
  ⟨fun a b => ⟨a.outer + b.outer, a.inner + b.inner⟩⟩

instance {F : Type*} {m : ℕ} {n : Fin m → ℕ} [Field F]
    (comp : ∀ j : Fin m, Shamir.Params F (Fin (n j))) :
    Neg (ConjKey F n comp) :=
  ⟨fun a => ⟨-a.outer, -a.inner⟩⟩

instance {F : Type*} {m : ℕ} {n : Fin m → ℕ} [Field F]
    (comp : ∀ j : Fin m, Shamir.Params F (Fin (n j))) :
    Sub (ConjKey F n comp) :=
  ⟨fun a b => ⟨a.outer - b.outer, a.inner - b.inner⟩⟩

instance {F : Type*} {m : ℕ} {n : Fin m → ℕ} [Field F]
    (comp : ∀ j : Fin m, Shamir.Params F (Fin (n j))) :
    AddCommGroup (ConjKey F n comp) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc _ _ _ := by ext <;> exact add_assoc _ _ _
  zero_add _ := by ext <;> exact zero_add _
  add_zero _ := by ext <;> exact add_zero _
  neg_add_cancel _ := by ext <;> exact neg_add_cancel _
  add_comm _ _ := by ext <;> exact add_comm _ _
  sub_eq_add_neg _ _ := by ext <;> exact sub_eq_add_neg _ _
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  zsmul_zero' _ := rfl
  zsmul_succ' _ _ := rfl
  zsmul_neg' _ _ := rfl

@[simp]
theorem conjKey_add_outer {F : Type*} {m : ℕ} {n : Fin m → ℕ} [Field F]
    (comp : ∀ j : Fin m, Shamir.Params F (Fin (n j))) (k₁ k₂ : ConjKey F n comp) :
    (k₁ + k₂).outer = k₁.outer + k₂.outer :=
  rfl

@[simp]
theorem conjKey_add_inner {F : Type*} {m : ℕ} {n : Fin m → ℕ} [Field F]
    (comp : ∀ j : Fin m, Shamir.Params F (Fin (n j))) (k₁ k₂ : ConjKey F n comp) :
    (k₁ + k₂).inner = k₁.inner + k₂.inner :=
  rfl

/-- Conjunctive compartment access structure: a coalition is authorized iff every compartment `j`
contributes at least `(comp j).threshold + 1` members. -/
@[expose] def conjAccess {F : Type*} {m : ℕ} (n : Fin m → ℕ) [Field F]
    (comp : ∀ j : Fin m, Shamir.Params F (Fin (n j))) : AccessStructure (Member n) where
  authorized s := ∀ j : Fin m, (comp j).threshold + 1 ≤ (compSlice s j).card
  mono _ _ hst hs j := le_trans (hs j) (Finset.card_le_card (compSlice_mono hst j))

instance {F : Type*} {m : ℕ} (n : Fin m → ℕ) [Field F]
    (comp : ∀ j : Fin m, Shamir.Params F (Fin (n j))) (s : Finset (Member n)) :
    Decidable ((conjAccess n comp).authorized s) :=
  Fintype.decidableForallFintype

@[simp]
theorem conjAccess_authorized_iff {F : Type*} {m : ℕ} (n : Fin m → ℕ) [Field F]
    (comp : ∀ j : Fin m, Shamir.Params F (Fin (n j))) (s : Finset (Member n)) :
    (conjAccess n comp).authorized s ↔
      ∀ j : Fin m, Shamir.authorized (comp j) (compSlice s j) :=
  Iff.rfl

/-- When there is at least one compartment (`[NeZero m]`), `conjAccess` is nontrivial: `∅` is
unauthorized and `Finset.univ` is authorized. -/
theorem conjAccess_isNontrivial {F : Type*} {m : ℕ} [NeZero m] {n : Fin m → ℕ} [Field F]
    (comp : ∀ j : Fin m, Shamir.Params F (Fin (n j))) :
    (conjAccess n comp).IsNontrivial := by
  refine ⟨fun h => ?_, fun j => ?_⟩
  · have h0 := h 0
    simp only [compSlice_empty, Finset.card_empty] at h0
    omega
  · simpa [compSlice_univ] using Nat.succ_le_of_lt (comp j).threshold_lt_card

/-- When `m = 0`, the empty coalition is vacuously authorized under `conjAccess`. -/
theorem conjAccess_authorized_empty_of_zero {F : Type*} {n : Fin 0 → ℕ} [Field F]
    (comp : ∀ j : Fin 0, Shamir.Params F (Fin (n j))) :
    (conjAccess n comp).authorized ∅ :=
  fun j => j.elim0

/-- When `m = 0`, no sharing and reconstruction maps over a field `F` can be `PerfectlyCorrect`
for `conjAccess`. -/
theorem not_perfectlyCorrect_conjAccess_zero {F Key : Type*} [Field F] [Nonempty Key]
    {n : Fin 0 → ℕ} (comp : ∀ j : Fin 0, Shamir.Params F (Fin (n j)))
    (share : Key → F → Member n → F)
    (reconstruct : (s : Finset (Member n)) → ((p : s) → F) → F) :
    ¬ PerfectlyCorrect (conjAccess n comp) share reconstruct :=
  not_perfectlyCorrect_of_authorized_empty (conjAccess_authorized_empty_of_zero comp)
    share reconstruct

/-- Conjunctive compartment sharing: split `secret` additively across the `m` compartments via
`Cslib.ProbComp.completeShares m secret k.outer` and Shamir-share each compartment's sub-secret. -/
@[expose] noncomputable def conjShare {F : Type*} {m : ℕ} {n : Fin m → ℕ} [Field F]
    (comp : ∀ j : Fin m, Shamir.Params F (Fin (n j)))
    (k : ConjKey F n comp) (secret : F) (p : Member n) : F :=
  Shamir.share (comp p.comp) (k.inner p.comp)
    (Cslib.ProbComp.completeShares m secret k.outer p.comp) p.idx

/-- Conjunctive compartment reconstruction: reconstruct each compartment's additive sub-secret
from its coalition slice and sum across all compartments. -/
@[expose] noncomputable def conjReconstruct {F : Type*} {m : ℕ} {n : Fin m → ℕ} [Field F]
    (comp : ∀ j : Fin m, Shamir.Params F (Fin (n j)))
    (s : Finset (Member n)) (v : (p : s) → F) : F :=
  ∑ j : Fin m,
    Shamir.reconstruct (comp j) (compSlice s j)
      (fun i => v ⟨⟨j, i.val⟩, (mem_compSlice s j i.val).mp i.property⟩)

/-- Every coalition authorized under `conjAccess` recovers `secret` when `[NeZero m]`. -/
theorem conjReconstruct_conjShare {F : Type*} {m : ℕ} [NeZero m] {n : Fin m → ℕ} [Field F]
    (comp : ∀ j : Fin m, Shamir.Params F (Fin (n j))) (k : ConjKey F n comp) (secret : F)
    {s : Finset (Member n)} (hs : (conjAccess n comp).authorized s) :
    conjReconstruct comp s (fun p => conjShare comp k secret p.val) = secret := by
  have hcomp (j : Fin m) :
      Shamir.reconstruct (comp j) (compSlice s j)
          (fun i => conjShare comp k secret ⟨j, i.val⟩) =
        Cslib.ProbComp.completeShares m secret k.outer j :=
    Shamir.reconstruct_share_eq_secret (comp j) (k.inner j)
      (Cslib.ProbComp.completeShares m secret k.outer j) (hs j)
  rw [conjReconstruct, Finset.sum_congr rfl fun j _ => hcomp j]
  exact Cslib.ProbComp.sum_completeShares m secret k.outer

private theorem completeShares_outerUnit_eq_single {F : Type*} {m : ℕ} [NeZero m]
    [AddCommGroup F] (j₀ : Fin m) (δval : F) :
    Cslib.ProbComp.completeShares m δval
        (if hj : j₀.val < m - 1 then Pi.single ⟨j₀.val, hj⟩ δval else 0) =
      Pi.single j₀ δval := by
  ext j
  by_cases hj₀ : j₀.val < m - 1
  · simp only [hj₀, ↓reduceDIte, Cslib.ProbComp.completeShares]
    by_cases hj : j.val < m - 1
    · simp only [hj, ↓reduceDIte, Pi.single_apply, Fin.ext_iff]
    · simp only [hj, ↓reduceDIte]
      have hne : j ≠ j₀ := fun h => hj (h ▸ hj₀)
      simp [hne]
  · simp only [hj₀, ↓reduceDIte, Cslib.ProbComp.completeShares]
    have hm0 : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
    by_cases hj : j.val < m - 1
    · have hne : j ≠ j₀ := fun h => hj₀ (h ▸ hj)
      simp [hj, hne]
    · have heq : j = j₀ := Fin.ext (by omega)
      subst heq
      simp [hj₀]

/-- Under any translation-invariant key distribution on `ConjKey`, if at least one compartment `j₀`
satisfies `(compSlice s j₀).card ≤ (comp j₀).threshold`, then coalition `s`'s view distribution is
identical for any two secrets `m₀` and `m₁` (even if `s` contains all shares of every `j ≠ j₀`). -/
theorem conjView_eq_of_le {F : Type*} {m : ℕ} [NeZero m] {n : Fin m → ℕ} [Field F]
    (comp : ∀ j : Fin m, Shamir.Params F (Fin (n j))) {P : PMF (ConjKey F n comp)}
    (hP : P ∈ SourceClass.translationInvariant (ConjKey F n comp))
    {s : Finset (Member n)} {j₀ : Fin m} (hle : (compSlice s j₀).card ≤ (comp j₀).threshold)
    (m₀ m₁ : F) :
    AccessStructure.viewDistOf P (conjShare comp) s m₀ =
      AccessStructure.viewDistOf P (conjShare comp) s m₁ := by
  let δ : ConjKey F n comp :=
    { outer := if hj : j₀.val < m - 1 then Pi.single ⟨j₀.val, hj⟩ (m₁ - m₀) else 0
      inner := Pi.single j₀ (Shamir.interpCoeffs (comp j₀) (compSlice s j₀) hle (m₁ - m₀) 0) }
  have hshift : ∀ k : ConjKey F n comp,
      (fun p : s => conjShare comp k m₀ p.val) =
        fun p : s => conjShare comp (k + δ) m₁ p.val := by
    intro k
    ext ⟨⟨j, i⟩, hi⟩
    have hm₁ : m₁ = m₀ + (m₁ - m₀) := (add_sub_cancel m₀ m₁).symm
    have hcs :
        Cslib.ProbComp.completeShares m m₁ (k.outer + δ.outer) j =
          Cslib.ProbComp.completeShares m m₀ k.outer j +
            Pi.single (M := fun _ => F) j₀ (m₁ - m₀) j := by
      conv_lhs => rw [hm₁, Cslib.ProbComp.completeShares_add]
      rw [completeShares_outerUnit_eq_single j₀ (m₁ - m₀)]
      rfl
    simp only [conjShare, conjKey_add_outer, conjKey_add_inner, Pi.add_apply, hcs]
    by_cases hj : j = j₀
    · subst hj
      simp only [δ, Pi.single_eq_same]
      rw [Shamir.share_add,
        Shamir.share_interpCoeffs (comp j) (compSlice s j) hle (m₁ - m₀) 0
          ⟨i, (mem_compSlice s j i).mpr hi⟩,
        Pi.zero_apply, add_zero]
    · simp [δ, hj]
  exact AccessStructure.viewDistOf_eq_of_map_add_eq (hP δ) hshift

/-- Conjunctive compartment secret sharing over `SourceClass.translationInvariant` keys. -/
@[expose] noncomputable def conjAccessScheme {F : Type*} {m : ℕ} [NeZero m] {n : Fin m → ℕ}
    [Field F] (comp : ∀ j : Fin m, Shamir.Params F (Fin (n j))) :
    AccessScheme F (ConjKey F n comp) (Member n) (fun _ => F) where
  access := conjAccess n comp
  sources := SourceClass.translationInvariant (ConjKey F n comp)
  share := conjShare comp
  reconstruct := conjReconstruct comp
  correct k secret _ hs := conjReconstruct_conjShare comp k secret hs
  view_indist _ hP s hs := by
    have hex : ∃ j₀ : Fin m, (compSlice s j₀).card ≤ (comp j₀).threshold := by
      rw [conjAccess_authorized_iff] at hs
      push Not at hs
      obtain ⟨j₀, hj₀⟩ := hs
      exact ⟨j₀, Nat.lt_succ_iff.mp (Nat.not_le.mp hj₀)⟩
    obtain ⟨j₀, hle⟩ := hex
    exact conjView_eq_of_le comp hP hle

@[simp]
theorem conjAccessScheme_access {F : Type*} {m : ℕ} [NeZero m] {n : Fin m → ℕ} [Field F]
    (comp : ∀ j : Fin m, Shamir.Params F (Fin (n j))) :
    (conjAccessScheme comp).access = conjAccess n comp :=
  rfl

/-- Canonical finite-field conjunctive compartment secret sharing over uniform keys. -/
@[expose] noncomputable def conjUniformAccessScheme {F : Type*} {m : ℕ} [NeZero m]
    {n : Fin m → ℕ} [Field F] [Fintype F] (comp : ∀ j : Fin m, Shamir.Params F (Fin (n j))) :
    AccessScheme F (ConjKey F n comp) (Member n) (fun _ => F) :=
  (conjAccessScheme comp).monoSources
    (Set.singleton_subset_iff.mpr (SourceClass.uniformOfFintype_mem_translationInvariant _))

@[simp]
theorem conjUniformAccessScheme_access {F : Type*} {m : ℕ} [NeZero m] {n : Fin m → ℕ}
    [Field F] [Fintype F] (comp : ∀ j : Fin m, Shamir.Params F (Fin (n j))) :
    (conjUniformAccessScheme comp).access = conjAccess n comp :=
  rfl

/-- Under uniform conjunctive randomness, any coalition with `(compSlice U j₀).card ≤ t j₀` in a
single compartment `j₀` receives a secret-independent view distribution (even if `U` holds all
shares of every other compartment `j ≠ j₀`). -/
theorem conjUniform_viewDist_eq_of_le {F : Type*} {m : ℕ} [NeZero m] {n : Fin m → ℕ}
    [Field F] [Fintype F] (comp : ∀ j : Fin m, Shamir.Params F (Fin (n j)))
    {U : Finset (Member n)} {j₀ : Fin m} (hle : (compSlice U j₀).card ≤ (comp j₀).threshold)
    (s₀ s₁ : F) :
    (conjUniformAccessScheme comp).viewDist (uniformOfFintype (ConjKey F n comp)) U s₀ =
      (conjUniformAccessScheme comp).viewDist (uniformOfFintype (ConjKey F n comp)) U s₁ :=
  conjView_eq_of_le comp (SourceClass.uniformOfFintype_mem_translationInvariant _) hle s₀ s₁

/-- Restricting the full uniform conjunctive share distribution `shareDist` to any unauthorized
coalition `U` produces the same joint distribution for all secrets `s₀, s₁ : F`. -/
theorem conjUniform_shareDist_restrict_eq {F : Type*} {m : ℕ} [NeZero m] {n : Fin m → ℕ}
    [Field F] [Fintype F] (comp : ∀ j : Fin m, Shamir.Params F (Fin (n j)))
    {U : Finset (Member n)} (hU : ¬ (conjAccess n comp).authorized U) (s₀ s₁ : F) :
    ((conjUniformAccessScheme comp).shareDist (uniformOfFintype (ConjKey F n comp)) s₀).map
        U.restrict =
      ((conjUniformAccessScheme comp).shareDist (uniformOfFintype (ConjKey F n comp)) s₁).map
        U.restrict := by
  simp only [AccessScheme.shareDist, ← viewDistOf_eq_map_restrict]
  exact (conjUniformAccessScheme comp).viewDist_eq_of_not_authorized (Set.mem_singleton _) hU s₀ s₁

/-- Unauthorized coalitions have zero mutual information with the secret under uniform conjunctive
compartment sharing. -/
theorem conjUniform_mutualInfo_eq_zero {F : Type*} {m : ℕ} [NeZero m] {n : Fin m → ℕ}
    [Field F] [Fintype F] (comp : ∀ j : Fin m, Shamir.Params F (Fin (n j)))
    {U : Finset (Member n)} (hU : ¬ (conjAccess n comp).authorized U) (secretDist : PMF F) :
    mutualInfo (jointSecretView (uniformOfFintype (ConjKey F n comp))
      (conjUniformAccessScheme comp).share U secretDist) = 0 :=
  (conjUniformAccessScheme comp).mutualInfo_view_eq_zero (Set.mem_singleton _) hU secretDist

end Conjunctive

/-! ### 3. Disjunctive compartment secret sharing (`OR`) -/

section Disjunctive

/-- Key material for disjunctive compartment sharing: an independent vector of Shamir tail
coefficients for each compartment `j : Fin m`. -/
abbrev DisjKey (F : Type*) {m : ℕ} (n : Fin m → ℕ) [Field F]
    (comp : ∀ j : Fin m, Shamir.Params F (Fin (n j))) : Type _ :=
  ∀ j : Fin m, Shamir.Randomness (comp j)

/-- Disjunctive compartment access structure: a coalition is authorized iff at least one
compartment `j` contributes at least `(comp j).threshold + 1` members. -/
@[expose] def disjAccess {F : Type*} {m : ℕ} (n : Fin m → ℕ) [Field F]
    (comp : ∀ j : Fin m, Shamir.Params F (Fin (n j))) : AccessStructure (Member n) where
  authorized s := ∃ j : Fin m, (comp j).threshold + 1 ≤ (compSlice s j).card
  mono _ _ hst := fun ⟨j, hj⟩ => ⟨j, le_trans hj (Finset.card_le_card (compSlice_mono hst j))⟩

instance {F : Type*} {m : ℕ} (n : Fin m → ℕ) [Field F]
    (comp : ∀ j : Fin m, Shamir.Params F (Fin (n j))) (s : Finset (Member n)) :
    Decidable ((disjAccess n comp).authorized s) :=
  Fintype.decidableExistsFintype

@[simp]
theorem disjAccess_authorized_iff {F : Type*} {m : ℕ} (n : Fin m → ℕ) [Field F]
    (comp : ∀ j : Fin m, Shamir.Params F (Fin (n j))) (s : Finset (Member n)) :
    (disjAccess n comp).authorized s ↔
      ∃ j : Fin m, Shamir.authorized (comp j) (compSlice s j) :=
  Iff.rfl

/-- When there is at least one compartment (`[NeZero m]`), `disjAccess` is nontrivial. -/
theorem disjAccess_isNontrivial {F : Type*} {m : ℕ} [NeZero m] {n : Fin m → ℕ} [Field F]
    (comp : ∀ j : Fin m, Shamir.Params F (Fin (n j))) :
    (disjAccess n comp).IsNontrivial := by
  refine ⟨fun ⟨j, hj⟩ => ?_, ⟨0, ?_⟩⟩
  · simp only [compSlice_empty, Finset.card_empty] at hj
    omega
  · simpa [compSlice_univ] using Nat.succ_le_of_lt (comp 0).threshold_lt_card

/-- When `m = 0`, no coalition is authorized under `disjAccess`. -/
theorem disjAccess_not_authorized_of_zero {F : Type*} {n : Fin 0 → ℕ} [Field F]
    (comp : ∀ j : Fin 0, Shamir.Params F (Fin (n j))) (s : Finset (Member n)) :
    ¬ (disjAccess n comp).authorized s :=
  fun ⟨j, _⟩ => j.elim0

/-- Every coalition authorized under `conjAccess` is also authorized under `disjAccess` when
`[NeZero m]`. -/
theorem conjAccess_le_disjAccess {F : Type*} {m : ℕ} [NeZero m] {n : Fin m → ℕ} [Field F]
    (comp : ∀ j : Fin m, Shamir.Params F (Fin (n j))) {s : Finset (Member n)}
    (hs : (conjAccess n comp).authorized s) :
    (disjAccess n comp).authorized s :=
  ⟨0, hs 0⟩

/-- Disjunctive compartment sharing: independently Shamir-share the same `secret : F` across every
compartment `j` using parameters `comp j`. -/
@[expose] noncomputable def disjShare {F : Type*} {m : ℕ} {n : Fin m → ℕ} [Field F]
    (comp : ∀ j : Fin m, Shamir.Params F (Fin (n j)))
    (k : DisjKey F n comp) (secret : F) (p : Member n) : F :=
  Shamir.share (comp p.comp) (k p.comp) secret p.idx

/-- Disjunctive compartment reconstruction: pick an authorized compartment and run Shamir
reconstruction on its slice (returning `0` if none exists). -/
@[expose] noncomputable def disjReconstruct {F : Type*} {m : ℕ} {n : Fin m → ℕ} [Field F]
    (comp : ∀ j : Fin m, Shamir.Params F (Fin (n j)))
    (s : Finset (Member n)) (v : (p : s) → F) : F :=
  open scoped Classical in
  if h : ∃ j : Fin m, (comp j).threshold + 1 ≤ (compSlice s j).card then
    Shamir.reconstruct (comp (Classical.choose h)) (compSlice s (Classical.choose h))
      (fun i => v ⟨⟨Classical.choose h, i.val⟩,
        (mem_compSlice s (Classical.choose h) i.val).mp i.property⟩)
  else 0

/-- Every coalition authorized under `disjAccess` recovers `secret`. -/
theorem disjReconstruct_disjShare {F : Type*} {m : ℕ} {n : Fin m → ℕ} [Field F]
    (comp : ∀ j : Fin m, Shamir.Params F (Fin (n j))) (k : DisjKey F n comp) (secret : F)
    {s : Finset (Member n)} (hs : (disjAccess n comp).authorized s) :
    disjReconstruct comp s (fun p => disjShare comp k secret p.val) = secret := by
  classical
  have hhex : ∃ j : Fin m, (comp j).threshold + 1 ≤ (compSlice s j).card := hs
  simp only [disjReconstruct, hhex, ↓reduceDIte]
  exact Shamir.reconstruct_share_eq_secret (comp hhex.choose) (k hhex.choose) secret
    hhex.choose_spec

/-- Any single compartment `j` satisfying `(comp j).threshold + 1 ≤ (compSlice s j).card`
suffices to reconstruct `secret` under `disjReconstruct`. -/
theorem disjReconstruct_of_compartment {F : Type*} {m : ℕ} {n : Fin m → ℕ} [Field F]
    (comp : ∀ j : Fin m, Shamir.Params F (Fin (n j))) (k : DisjKey F n comp) (secret : F)
    {s : Finset (Member n)} (j : Fin m) (hj : (comp j).threshold + 1 ≤ (compSlice s j).card) :
    disjReconstruct comp s (fun p => disjShare comp k secret p.val) = secret :=
  disjReconstruct_disjShare comp k secret ⟨j, hj⟩

/-- Disjunctive compartment secret sharing over `SourceClass.translationInvariant` keys. -/
@[expose] noncomputable def disjAccessScheme {F : Type*} {m : ℕ} {n : Fin m → ℕ} [Field F]
    (comp : ∀ j : Fin m, Shamir.Params F (Fin (n j))) :
    AccessScheme F (DisjKey F n comp) (Member n) (fun _ => F) where
  access := disjAccess n comp
  sources := SourceClass.translationInvariant (DisjKey F n comp)
  share := disjShare comp
  reconstruct := disjReconstruct comp
  correct k secret _ hs := disjReconstruct_disjShare comp k secret hs
  view_indist P hP s hs m₀ m₁ := by
    have hle : ∀ j : Fin m, (compSlice s j).card ≤ (comp j).threshold := by
      rw [disjAccess_authorized_iff] at hs
      push Not at hs
      exact fun j => Nat.lt_succ_iff.mp (Nat.not_le.mp (hs j))
    let δ : DisjKey F n comp := fun j =>
      Shamir.interpCoeffs (comp j) (compSlice s j) (hle j) (m₁ - m₀) 0
    refine AccessStructure.viewDistOf_eq_of_map_add_eq (hP δ) fun k => ?_
    ext ⟨⟨j, i⟩, hi⟩
    have hm₁ : m₁ = m₀ + (m₁ - m₀) := (add_sub_cancel m₀ m₁).symm
    simp only [disjShare, Pi.add_apply]
    conv_rhs => rw [hm₁]
    rw [Shamir.share_add,
      Shamir.share_interpCoeffs (comp j) (compSlice s j) (hle j) (m₁ - m₀) 0
        ⟨i, (mem_compSlice s j i).mpr hi⟩,
      Pi.zero_apply, add_zero]

@[simp]
theorem disjAccessScheme_access {F : Type*} {m : ℕ} {n : Fin m → ℕ} [Field F]
    (comp : ∀ j : Fin m, Shamir.Params F (Fin (n j))) :
    (disjAccessScheme comp).access = disjAccess n comp :=
  rfl

/-- Canonical finite-field disjunctive compartment secret sharing over uniform keys. -/
@[expose] noncomputable def disjUniformAccessScheme {F : Type*} {m : ℕ} {n : Fin m → ℕ}
    [Field F] [Fintype F] (comp : ∀ j : Fin m, Shamir.Params F (Fin (n j))) :
    AccessScheme F (DisjKey F n comp) (Member n) (fun _ => F) :=
  (disjAccessScheme comp).monoSources
    (Set.singleton_subset_iff.mpr (SourceClass.uniformOfFintype_mem_translationInvariant _))

@[simp]
theorem disjUniformAccessScheme_access {F : Type*} {m : ℕ} {n : Fin m → ℕ} [Field F]
    [Fintype F] (comp : ∀ j : Fin m, Shamir.Params F (Fin (n j))) :
    (disjUniformAccessScheme comp).access = disjAccess n comp :=
  rfl

private noncomputable def disjZeroRestrictHom {F : Type*} {m : ℕ} {n : Fin m → ℕ} [Field F]
    (comp : ∀ j : Fin m, Shamir.Params F (Fin (n j))) (U : Finset (Member n)) :
    DisjKey F n comp →+ (U → F) where
  toFun k p := disjShare comp k 0 p.val
  map_zero' := by
    ext p
    exact Shamir.share_zero (comp p.val.comp) p.val.idx
  map_add' k₁ k₂ := by
    ext p
    simpa [disjShare] using Shamir.share_add (comp p.val.comp) (k₁ p.val.comp)
      (k₂ p.val.comp) 0 0 p.val.idx

/-- Under uniform disjunctive randomness, any coalition `U` with `(compSlice U j).card ≤ t j` in
every compartment `j` has a uniformly distributed joint view on `U → F`. -/
theorem disjUniform_viewDist_eq {F : Type*} {m : ℕ} {n : Fin m → ℕ} [Field F] [Fintype F]
    (comp : ∀ j : Fin m, Shamir.Params F (Fin (n j))) {U : Finset (Member n)}
    (hU : ¬ (disjAccess n comp).authorized U) (secret : F) :
    (disjUniformAccessScheme comp).viewDist (uniformOfFintype (DisjKey F n comp)) U secret =
      uniformOfFintype (U → F) := by
  have hle : ∀ j : Fin m, (compSlice U j).card ≤ (comp j).threshold := by
    rw [disjAccess_authorized_iff] at hU
    push Not at hU
    exact fun j => Nat.lt_succ_iff.mp (Nat.not_le.mp (hU j))
  have hsurj : Function.Surjective (disjZeroRestrictHom comp U) := by
    intro v
    refine ⟨fun j => Shamir.interpCoeffs (comp j) (compSlice U j) (hle j) 0
        (fun i => v ⟨⟨j, i.val⟩, (mem_compSlice U j i.val).mp i.property⟩), ?_⟩
    ext ⟨⟨j, i⟩, hi⟩
    exact Shamir.share_interpCoeffs (comp j) (compSlice U j) (hle j) 0 _
      ⟨i, (mem_compSlice U j i).mpr hi⟩
  have hshift :
      (fun k (p : U) => disjShare comp k secret p.val) =
        (Equiv.addLeft (fun _ : U => secret)) ∘ disjZeroRestrictHom comp U := by
    ext k ⟨⟨j, i⟩, _⟩
    have hadd := Shamir.share_add (comp j) 0 (k j) secret 0 i
    rw [zero_add, add_zero, Shamir.share_zero_randomness] at hadd
    exact hadd
  change (uniformOfFintype (DisjKey F n comp)).map
      (fun k (p : U) => disjShare comp k secret p.val) = uniformOfFintype (U → F)
  rw [hshift, ← PMF.map_comp, uniformOfFintype_map_addHom (disjZeroRestrictHom comp U) hsurj,
    PMF.uniformOfFintype_map_equiv]

/-- Restricting the full uniform disjunctive share distribution `shareDist` to any unauthorized
coalition `U` produces the uniform distribution on `U → F`, independent of `secret`. -/
theorem disjUniform_shareDist_restrict_eq {F : Type*} {m : ℕ} {n : Fin m → ℕ} [Field F]
    [Fintype F] (comp : ∀ j : Fin m, Shamir.Params F (Fin (n j))) {U : Finset (Member n)}
    (hU : ¬ (disjAccess n comp).authorized U) (secret : F) :
    ((disjUniformAccessScheme comp).shareDist (uniformOfFintype (DisjKey F n comp)) secret).map
        U.restrict =
      uniformOfFintype (U → F) := by
  rw [AccessScheme.shareDist, ← viewDistOf_eq_map_restrict]
  exact disjUniform_viewDist_eq comp hU secret

/-- Unauthorized coalitions have zero mutual information with the secret under uniform disjunctive
compartment sharing. -/
theorem disjUniform_mutualInfo_eq_zero {F : Type*} {m : ℕ} {n : Fin m → ℕ} [Field F] [Fintype F]
    (comp : ∀ j : Fin m, Shamir.Params F (Fin (n j))) {U : Finset (Member n)}
    (hU : ¬ (disjAccess n comp).authorized U) (secretDist : PMF F) :
    mutualInfo (jointSecretView (uniformOfFintype (DisjKey F n comp))
      (disjUniformAccessScheme comp).share U secretDist) = 0 :=
  (disjUniformAccessScheme comp).mutualInfo_view_eq_zero (Set.mem_singleton _) hU secretDist

end Disjunctive

end Cslib.Crypto.Protocols.SecretSharing.Compartment
