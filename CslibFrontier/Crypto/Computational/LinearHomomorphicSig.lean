/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Algebra.Module.BigOperators

/-!
# Linearly homomorphic signatures for network coding

Formalizes the algebraic core of the Boneh–Freeman–Katz–Waters linearly homomorphic signature
scheme for `ZMod q`-subspaces in network coding over additive `ZMod q`-modules `G₁`, `G₂`, `GT`
equipped with a `ZMod q`-bilinear pairing `pair : G₁ →ₗ[ZMod q] G₂ →ₗ[ZMod q] GT` and an explicit
per-subspace basis-tag map `H : Id → Fin m → G₁`.

Each signed packet is represented as an augmented `TaggedVec q d m` pairing a `d`-coordinate
payload `data : Fin d → ZMod q` with an `m`-coordinate basis-coefficient tag `coeff : Fin m →
ZMod q`. Intermediate nodes combine previously verified signatures via `combine` without knowing
the signing key `sk`, producing the exact signature of the combined vector (`verify_combine`,
`combine_signBasis_eq`), while cross-subspace mixing (`verify_cross_id_sub`,
`not_verify_cross_id`) and out-of-span tampering (`extract_tag_diff_of_forgery`,
`extract_tag_diff_ne_zero_of_not_mem_span`, `ne_combine_of_not_mem_span`) fail algebraically.

## Main definitions

* `Cslib.Crypto.LinearHomomorphicSig.Params`,
  `Cslib.Crypto.LinearHomomorphicSig.TaggedVec`: scheme parameters and augmented payload/tag
  vectors with computable equality.
* `Cslib.Crypto.LinearHomomorphicSig.TaggedVec.add`,
  `Cslib.Crypto.LinearHomomorphicSig.TaggedVec.smul`,
  `Cslib.Crypto.LinearHomomorphicSig.TaggedVec.linComb`: linear operations on `TaggedVec`.
* `Cslib.Crypto.LinearHomomorphicSig.pkGen`, `Cslib.Crypto.LinearHomomorphicSig.hashVec`,
  `Cslib.Crypto.LinearHomomorphicSig.sign`, `Cslib.Crypto.LinearHomomorphicSig.signBasis`,
  `Cslib.Crypto.LinearHomomorphicSig.combine`,
  `Cslib.Crypto.LinearHomomorphicSig.combineVec`,
  `Cslib.Crypto.LinearHomomorphicSig.Verify`,
  `Cslib.Crypto.LinearHomomorphicSig.verifyBool`: key generation, vector hashing, signing, basis
  signing, signature/vector linear combination, and verification.

## Main results

* `Cslib.Crypto.LinearHomomorphicSig.verifyBool_eq_true_iff`: equivalence between `verifyBool`
  and `Verify`.
* `Cslib.Crypto.LinearHomomorphicSig.hashVec_add`,
  `Cslib.Crypto.LinearHomomorphicSig.hashVec_smul`,
  `Cslib.Crypto.LinearHomomorphicSig.hashVec_combineVec`,
  `Cslib.Crypto.LinearHomomorphicSig.sign_combineVec`: linearity of vector hashing and signing.
* `Cslib.Crypto.LinearHomomorphicSig.verify_sign`,
  `Cslib.Crypto.LinearHomomorphicSig.verify_add`,
  `Cslib.Crypto.LinearHomomorphicSig.verify_smul`,
  `Cslib.Crypto.LinearHomomorphicSig.verify_combine`: signing correctness and homomorphic closure
  under arbitrary linear combinations.
* `Cslib.Crypto.LinearHomomorphicSig.combineVec_basis`,
  `Cslib.Crypto.LinearHomomorphicSig.combine_signBasis_eq`,
  `Cslib.Crypto.LinearHomomorphicSig.verify_combine_signBasis`,
  `Cslib.Crypto.LinearHomomorphicSig.data_mem_span_of_combine_basis`: basis-signing
  specialization, path-independent signature uniqueness (history-hiding), and span membership.
* `Cslib.Crypto.LinearHomomorphicSig.eq_sign_of_verify`: signature uniqueness under
  left-nondegenerate pairings.
* `Cslib.Crypto.LinearHomomorphicSig.verify_cross_id_sub`,
  `Cslib.Crypto.LinearHomomorphicSig.not_verify_cross_id`: cross-subspace signature discrepancy
  and rejection across distinct file identifiers.
* `Cslib.Crypto.LinearHomomorphicSig.extract_tag_diff_of_forgery`,
  `Cslib.Crypto.LinearHomomorphicSig.extract_tag_diff_ne_zero_of_not_mem_span`,
  `Cslib.Crypto.LinearHomomorphicSig.ne_combine_of_not_mem_span`: out-of-span discrepancy
  extraction and separation from combined basis signatures.

## Scope

Purely algebraic formalization of the BFKW09 `ZMod q`-subspace linearly homomorphic signature
scheme over additive `ZMod q`-modules with a bilinear pairing and explicit subspace-tag map `H`.
Computational CDH/co-CDH unforgeability, random-oracle security reductions, and PPT word
encodings are out of scope. In `extract_tag_diff_ne_zero_of_not_mem_span` and
`ne_combine_of_not_mem_span`, the `LinearIndependent` hypotheses model free-module generator
independence (`dim G₁ ≥ d`, resp. `≥ d + m`); in a 1-dimensional cyclic pairing group, BFKW09
relies on computational discrete-log/CDH hardness instead.

## References

* D. Boneh, D. Freeman, J. Katz, and B. Waters, *Signing a Linear Subspace: Signature Schemes for
  Network Coding*, PKC 2009.
-/

public section

namespace Cslib.Crypto.LinearHomomorphicSig

section Types

/-- Public parameters of the BFKW09 linearly homomorphic signature scheme for `d`-dimensional data
packets in an `m`-dimensional subspace over `ZMod q`. -/
structure Params (G₁ G₂ GT : Type*) (q d m : ℕ) (Id : Type*)
    [AddCommGroup G₁] [Module (ZMod q) G₁]
    [AddCommGroup G₂] [Module (ZMod q) G₂]
    [AddCommGroup GT] [Module (ZMod q) GT] where
  /-- Data-coordinate generators in `G₁`. -/
  g : Fin d → G₁
  /-- Base generator in `G₂`. -/
  g₂ : G₂
  /-- `ZMod q`-bilinear pairing map `G₁ × G₂ → GT`. -/
  pair : G₁ →ₗ[ZMod q] G₂ →ₗ[ZMod q] GT
  /-- Per-subspace identifier tag map representing augmented basis labels. -/
  H : Id → Fin m → G₁

/-- Augmented network-coding vector `(data, coeff)` carrying `d` payload coordinates and `m` basis
tag coordinates over `ZMod q`. -/
structure TaggedVec (q d m : ℕ) where
  /-- Payload data vector in `(ZMod q)^d`. -/
  data : Fin d → ZMod q
  /-- Augmented subspace basis coefficients in `(ZMod q)^m`. -/
  coeff : Fin m → ZMod q

/-- Extensionality for `TaggedVec`. -/
@[ext] theorem TaggedVec.ext {q d m : ℕ} {u v : TaggedVec q d m}
    (hdata : u.data = v.data) (hcoeff : u.coeff = v.coeff) : u = v := by
  cases u
  cases v
  simp only at hdata hcoeff
  rw [hdata, hcoeff]

/-- Handwritten decidable equality for `TaggedVec` so `decide` reduces cleanly. -/
instance instDecidableEqTaggedVec {q d m : ℕ} : DecidableEq (TaggedVec q d m) :=
  fun u v =>
    if hdata : u.data = v.data then
      if hcoeff : u.coeff = v.coeff then isTrue (TaggedVec.ext hdata hcoeff)
      else isFalse fun h => hcoeff (by cases h; rfl)
    else isFalse fun h => hdata (by cases h; rfl)

namespace TaggedVec

/-- Componentwise addition of tagged vectors. -/
@[expose] def add {q d m : ℕ} (u v : TaggedVec q d m) : TaggedVec q d m :=
  ⟨fun i => u.data i + v.data i, fun j => u.coeff j + v.coeff j⟩

/-- Componentwise scalar multiplication of a tagged vector. -/
@[expose] def smul {q d m : ℕ} (a : ZMod q) (u : TaggedVec q d m) : TaggedVec q d m :=
  ⟨fun i => a * u.data i, fun j => a * u.coeff j⟩

/-- Linear combination of `k` tagged vectors with scalar weights `α : Fin k → ZMod q`. -/
@[expose] def linComb {q d m k : ℕ} (α : Fin k → ZMod q) (vecs : Fin k → TaggedVec q d m) :
    TaggedVec q d m :=
  ⟨fun i => ∑ j : Fin k, α j * (vecs j).data i,
    fun r => ∑ j : Fin k, α j * (vecs j).coeff r⟩

end TaggedVec

/-- Combine `k` `G₁`-signatures with scalar weights `α : Fin k → ZMod q`. -/
@[expose] def combine {q k : ℕ} {G₁ : Type*} [AddCommGroup G₁] [Module (ZMod q) G₁]
    (α : Fin k → ZMod q) (sigs : Fin k → G₁) : G₁ :=
  ∑ j : Fin k, α j • sigs j

/-- Combine `k` tagged vectors with scalar weights `α : Fin k → ZMod q`. -/
@[expose] def combineVec {q d m k : ℕ} (α : Fin k → ZMod q)
    (vecs : Fin k → TaggedVec q d m) : TaggedVec q d m :=
  TaggedVec.linComb α vecs

end Types

section Operations

variable {G₁ G₂ GT : Type*} {q d m : ℕ} {Id : Type*}
  [AddCommGroup G₁] [Module (ZMod q) G₁]
  [AddCommGroup G₂] [Module (ZMod q) G₂]
  [AddCommGroup GT] [Module (ZMod q) GT]

/-- Public verification key `sk • P.g₂` associated with secret scalar `sk`. -/
@[expose] def pkGen (P : Params G₁ G₂ GT q d m Id) (sk : ZMod q) : G₂ :=
  sk • P.g₂

/-- Augmented vector hash in `G₁` under subspace identifier `id`:
`(∑ i, tv.data i • P.g i) + (∑ j, tv.coeff j • P.H id j)`. -/
@[expose] def hashVec (P : Params G₁ G₂ GT q d m Id) (id : Id) (tv : TaggedVec q d m) : G₁ :=
  (∑ i : Fin d, tv.data i • P.g i) + ∑ j : Fin m, tv.coeff j • P.H id j

/-- Sign an augmented vector `tv` under subspace identifier `id` using secret key `sk`. -/
@[expose] def sign (P : Params G₁ G₂ GT q d m Id) (sk : ZMod q) (id : Id)
    (tv : TaggedVec q d m) : G₁ :=
  sk • hashVec P id tv

/-- Sign the `j`-th augmented subspace basis vector `⟨basis j, Pi.single j 1⟩`. -/
@[expose] def signBasis (P : Params G₁ G₂ GT q d m Id) (sk : ZMod q) (id : Id)
    (basis : Fin m → Fin d → ZMod q) (j : Fin m) : G₁ :=
  sign P sk id ⟨basis j, Pi.single j 1⟩

/-- Verification predicate: `P.pair σ P.g₂ = P.pair (hashVec P id tv) pk`. -/
@[expose] def Verify (P : Params G₁ G₂ GT q d m Id) (pk : G₂) (id : Id)
    (tv : TaggedVec q d m) (σ : G₁) : Prop :=
  P.pair σ P.g₂ = P.pair (hashVec P id tv) pk

/-- Computable `Decidable` instance for `Verify`. -/
instance instDecidableVerify [DecidableEq GT] (P : Params G₁ G₂ GT q d m Id) (pk : G₂)
    (id : Id) (tv : TaggedVec q d m) (σ : G₁) : Decidable (Verify P pk id tv σ) :=
  inferInstanceAs (Decidable (P.pair σ P.g₂ = P.pair (hashVec P id tv) pk))

/-- Computable Boolean verifier matching `Verify`. -/
@[expose] def verifyBool [DecidableEq GT] (P : Params G₁ G₂ GT q d m Id) (pk : G₂)
    (id : Id) (tv : TaggedVec q d m) (σ : G₁) : Bool :=
  decide (P.pair σ P.g₂ = P.pair (hashVec P id tv) pk)

/-- `verifyBool` returns `true` if and only if `Verify` holds. -/
theorem verifyBool_eq_true_iff [DecidableEq GT] (P : Params G₁ G₂ GT q d m Id) (pk : G₂)
    (id : Id) (tv : TaggedVec q d m) (σ : G₁) :
    verifyBool P pk id tv σ = true ↔ Verify P pk id tv σ := by
  simp only [verifyBool, Verify, decide_eq_true_eq]

end Operations

section Algebra

variable {G₁ G₂ GT : Type*} {q d m : ℕ} {Id : Type*}
  [AddCommGroup G₁] [Module (ZMod q) G₁]
  [AddCommGroup G₂] [Module (ZMod q) G₂]
  [AddCommGroup GT] [Module (ZMod q) GT]

/-- Vector hashing respects tagged-vector addition. -/
theorem hashVec_add (P : Params G₁ G₂ GT q d m Id) (id : Id) (u v : TaggedVec q d m) :
    hashVec P id (TaggedVec.add u v) = hashVec P id u + hashVec P id v := by
  simp only [hashVec, TaggedVec.add, add_smul, Finset.sum_add_distrib]
  exact add_add_add_comm _ _ _ _

/-- Vector hashing respects scalar multiplication. -/
theorem hashVec_smul (P : Params G₁ G₂ GT q d m Id) (id : Id) (a : ZMod q)
    (u : TaggedVec q d m) :
    hashVec P id (TaggedVec.smul a u) = a • hashVec P id u := by
  simp only [hashVec, TaggedVec.smul, mul_smul, ← Finset.smul_sum, smul_add]

/-- Vector hashing respects arbitrary linear combinations of tagged vectors. -/
theorem hashVec_combineVec {k : ℕ} (P : Params G₁ G₂ GT q d m Id) (id : Id)
    (α : Fin k → ZMod q) (vecs : Fin k → TaggedVec q d m) :
    hashVec P id (combineVec α vecs) = ∑ j : Fin k, α j • hashVec P id (vecs j) := by
  simp only [hashVec, combineVec, TaggedVec.linComb, Finset.sum_smul, mul_smul]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun i j => α j • (vecs j).data i • P.g i),
    Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun r j => α j • (vecs j).coeff r • P.H id r)]
  simp only [← Finset.smul_sum, ← Finset.sum_add_distrib, ← smul_add]

/-- Signing respects arbitrary linear combinations of tagged vectors. -/
theorem sign_combineVec {k : ℕ} (P : Params G₁ G₂ GT q d m Id) (sk : ZMod q) (id : Id)
    (α : Fin k → ZMod q) (vecs : Fin k → TaggedVec q d m) :
    sign P sk id (combineVec α vecs) = combine α (fun j => sign P sk id (vecs j)) := by
  simp only [sign, combine, hashVec_combineVec, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_comm]

/-- Honest signatures always pass verification under `pkGen P sk`. -/
theorem verify_sign (P : Params G₁ G₂ GT q d m Id) (sk : ZMod q) (id : Id)
    (tv : TaggedVec q d m) :
    Verify P (pkGen P sk) id tv (sign P sk id tv) := by
  simp only [Verify, pkGen, sign, map_smul, LinearMap.smul_apply]

/-- Verification is closed under vector and signature addition. -/
theorem verify_add {P : Params G₁ G₂ GT q d m Id} {pk : G₂} {id : Id}
    {u v : TaggedVec q d m} {σ₁ σ₂ : G₁}
    (h₁ : Verify P pk id u σ₁) (h₂ : Verify P pk id v σ₂) :
    Verify P pk id (TaggedVec.add u v) (σ₁ + σ₂) := by
  rw [Verify] at h₁ h₂ ⊢
  rw [map_add, LinearMap.add_apply, h₁, h₂, hashVec_add, map_add, LinearMap.add_apply]

/-- Verification is closed under scalar multiplication. -/
theorem verify_smul {P : Params G₁ G₂ GT q d m Id} {pk : G₂} {id : Id}
    {u : TaggedVec q d m} {σ : G₁} (a : ZMod q) (h : Verify P pk id u σ) :
    Verify P pk id (TaggedVec.smul a u) (a • σ) := by
  rw [Verify] at h ⊢
  rw [map_smul, LinearMap.smul_apply, h, hashVec_smul, map_smul, LinearMap.smul_apply]

/-- Homomorphic closure: any linear combination of valid `(vecs j, sigs j)` pairs verifies
under `pk` for the combined tagged vector `combineVec α vecs`. -/
theorem verify_combine {k : ℕ} {P : Params G₁ G₂ GT q d m Id} {pk : G₂} {id : Id}
    (α : Fin k → ZMod q) (vecs : Fin k → TaggedVec q d m) (sigs : Fin k → G₁)
    (h : ∀ j : Fin k, Verify P pk id (vecs j) (sigs j)) :
    Verify P pk id (combineVec α vecs) (combine α sigs) := by
  simp only [Verify, combine, map_sum, LinearMap.sum_apply, LinearMap.smul_apply, map_smul,
    hashVec_combineVec]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [h j]

/-- Combining the `m` unit-tagged basis vectors recovers `⟨∑ j, α j * basis j _, α⟩`. -/
theorem combineVec_basis (α : Fin m → ZMod q) (basis : Fin m → Fin d → ZMod q) :
    combineVec α (fun j : Fin m => ⟨basis j, Pi.single j 1⟩) =
      ⟨fun i => ∑ j : Fin m, α j * basis j i, α⟩ := by
  ext i
  · rfl
  · simp only [combineVec, TaggedVec.linComb, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- History-hiding / signature uniqueness on basis combinations: combining basis signatures with
weights `α` equals directly signing the spanned tagged vector `⟨∑ j, α j * basis j _, α⟩`. -/
theorem combine_signBasis_eq (P : Params G₁ G₂ GT q d m Id) (sk : ZMod q) (id : Id)
    (basis : Fin m → Fin d → ZMod q) (α : Fin m → ZMod q) :
    combine α (fun j : Fin m => signBasis P sk id basis j) =
      sign P sk id ⟨fun i => ∑ j : Fin m, α j * basis j i, α⟩ := by
  rw [← combineVec_basis α basis, sign_combineVec]
  rfl

/-- Combined basis signatures verify against the spanned tagged vector under `pkGen P sk`. -/
theorem verify_combine_signBasis (P : Params G₁ G₂ GT q d m Id) (sk : ZMod q) (id : Id)
    (basis : Fin m → Fin d → ZMod q) (α : Fin m → ZMod q) :
    Verify P (pkGen P sk) id ⟨fun i => ∑ j : Fin m, α j * basis j i, α⟩
      (combine α (fun j : Fin m => signBasis P sk id basis j)) := by
  rw [combine_signBasis_eq]
  exact verify_sign P sk id _

/-- The payload vector of `combineVec α` applied to basis vectors lies in the `ZMod q`-span of
`basis`. -/
theorem data_mem_span_of_combine_basis (α : Fin m → ZMod q) (basis : Fin m → Fin d → ZMod q) :
    (combineVec α (fun j : Fin m => ⟨basis j, Pi.single j 1⟩)).data ∈
      Submodule.span (ZMod q) (Set.range basis) := by
  have hdata : (combineVec α (fun j : Fin m => ⟨basis j, Pi.single j 1⟩)).data =
      ∑ j : Fin m, α j • basis j := by
    ext i
    simp only [combineVec, TaggedVec.linComb, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [hdata]
  exact Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ (α j) (Submodule.subset_span ⟨j, rfl⟩)

/-- Signature uniqueness under left-nondegeneracy: when `P.pair · P.g₂` is injective (zero kernel),
`Verify P (pkGen P sk) id tv σ` holds if and only if `σ = sign P sk id tv`. -/
theorem eq_sign_of_verify {P : Params G₁ G₂ GT q d m Id}
    (hnd : ∀ a : G₁, P.pair a P.g₂ = 0 → a = 0)
    {sk : ZMod q} {id : Id} {tv : TaggedVec q d m} {σ : G₁} :
    Verify P (pkGen P sk) id tv σ ↔ σ = sign P sk id tv := by
  refine ⟨fun hσ => ?_, fun hσ => by rw [hσ]; exact verify_sign P sk id tv⟩
  have hdiff : P.pair (σ - sign P sk id tv) P.g₂ = 0 := by
    rw [map_sub, LinearMap.sub_apply, hσ, verify_sign P sk id tv, sub_self]
  exact sub_eq_zero.mp (hnd _ hdiff)

/-- Cross-subspace discrepancy: the difference between valid signatures `σ₂` (under `id₂`) and
`σ₁` (under `id₁`) for the same `tv` equals `sk • ∑ j, tv.coeff j • (P.H id₂ j - P.H id₁ j)`. -/
theorem verify_cross_id_sub {P : Params G₁ G₂ GT q d m Id}
    (hnd : ∀ a : G₁, P.pair a P.g₂ = 0 → a = 0)
    {sk : ZMod q} {id₁ id₂ : Id} {tv : TaggedVec q d m} {σ₁ σ₂ : G₁}
    (h₁ : Verify P (pkGen P sk) id₁ tv σ₁) (h₂ : Verify P (pkGen P sk) id₂ tv σ₂) :
    σ₂ - σ₁ = sk • ∑ j : Fin m, tv.coeff j • (P.H id₂ j - P.H id₁ j) := by
  rw [(eq_sign_of_verify hnd).mp h₁, (eq_sign_of_verify hnd).mp h₂, sign, sign, ← smul_sub]
  congr 1
  simp only [hashVec, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, ← smul_sub]

/-- Cross-subspace mixing rejection over prime order `q`: if `σ` verifies under `id₂` for `tv`,
`sk ≠ 0`, and the weighted tag difference `∑ j, tv.coeff j • (P.H id₂ j - P.H id₁ j)` pairs
nontrivially with `P.g₂`, then `σ` does not verify under `id₁`. -/
theorem not_verify_cross_id [Fact q.Prime] {P : Params G₁ G₂ GT q d m Id}
    {sk : ZMod q} {id₁ id₂ : Id} {tv : TaggedVec q d m} {σ : G₁}
    (h₂ : Verify P (pkGen P sk) id₂ tv σ) (hsk : sk ≠ 0)
    (hpair : P.pair (∑ j : Fin m, tv.coeff j • (P.H id₂ j - P.H id₁ j)) P.g₂ ≠ 0) :
    ¬ Verify P (pkGen P sk) id₁ tv σ := by
  intro h₁
  have hzero : sk • P.pair (∑ j : Fin m, tv.coeff j • (P.H id₂ j - P.H id₁ j)) P.g₂ = 0 := by
    have hdiff : ∑ j : Fin m, tv.coeff j • (P.H id₂ j - P.H id₁ j) =
        hashVec P id₂ tv - hashVec P id₁ tv := by
      simp only [hashVec, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, ← smul_sub]
    rw [hdiff, map_sub, LinearMap.sub_apply, smul_sub,
      ← LinearMap.map_smul (P.pair (hashVec P id₂ tv)) sk P.g₂,
      ← LinearMap.map_smul (P.pair (hashVec P id₁ tv)) sk P.g₂]
    change P.pair (hashVec P id₂ tv) (pkGen P sk) -
      P.pair (hashVec P id₁ tv) (pkGen P sk) = 0
    rw [← h₂, ← h₁, sub_self]
  exact hpair (by
    calc P.pair (∑ j : Fin m, tv.coeff j • (P.H id₂ j - P.H id₁ j)) P.g₂
        = sk⁻¹ • (sk • P.pair (∑ j : Fin m, tv.coeff j • (P.H id₂ j - P.H id₁ j)) P.g₂) := by
            rw [smul_smul, inv_mul_cancel₀ hsk, one_smul]
      _ = 0 := by rw [hzero, smul_zero])

/-- Out-of-span forgery discrepancy: given a valid signature `σStar` on `⟨w, α⟩` and valid basis
signatures `sigs` under a left-nondegenerate pairing, subtracting `combine α sigs` from `σStar`
cancels all `P.H id` tag terms and isolates `sk • ∑ i, (w i - ∑ j, α j * basis j i) • P.g i`. -/
theorem extract_tag_diff_of_forgery {P : Params G₁ G₂ GT q d m Id}
    (hnd : ∀ a : G₁, P.pair a P.g₂ = 0 → a = 0)
    {sk : ZMod q} {id : Id} {basis : Fin m → Fin d → ZMod q}
    {w : Fin d → ZMod q} {α : Fin m → ZMod q} {σStar : G₁} {sigs : Fin m → G₁}
    (hσ : Verify P (pkGen P sk) id ⟨w, α⟩ σStar)
    (hsigs : ∀ j : Fin m, Verify P (pkGen P sk) id ⟨basis j, Pi.single j 1⟩ (sigs j)) :
    σStar - combine α sigs =
      sk • ∑ i : Fin d, (w i - ∑ j : Fin m, α j * basis j i) • P.g i := by
  have hsigs_eq : sigs = fun j => signBasis P sk id basis j := by
    funext j
    exact (eq_sign_of_verify hnd).mp (hsigs j)
  rw [(eq_sign_of_verify hnd).mp hσ, hsigs_eq, combine_signBasis_eq, sign, sign, ← smul_sub]
  congr 1
  simp only [hashVec, add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib, ← sub_smul]

/-- Out-of-span separation over prime order `q` when `P.g` is linearly independent: any valid
signature `σStar` on `⟨w, α⟩` with `w ∉ span basis` differs from `combine α sigs`. -/
theorem extract_tag_diff_ne_zero_of_not_mem_span [Fact q.Prime] {P : Params G₁ G₂ GT q d m Id}
    (hnd : ∀ a : G₁, P.pair a P.g₂ = 0 → a = 0)
    (hg : LinearIndependent (ZMod q) P.g)
    {sk : ZMod q} (hsk : sk ≠ 0) {id : Id} {basis : Fin m → Fin d → ZMod q}
    {w : Fin d → ZMod q} (hw : w ∉ Submodule.span (ZMod q) (Set.range basis))
    {α : Fin m → ZMod q} {σStar : G₁} {sigs : Fin m → G₁}
    (hσ : Verify P (pkGen P sk) id ⟨w, α⟩ σStar)
    (hsigs : ∀ j : Fin m, Verify P (pkGen P sk) id ⟨basis j, Pi.single j 1⟩ (sigs j)) :
    σStar - combine α sigs ≠ 0 := by
  rw [extract_tag_diff_of_forgery hnd hσ hsigs]
  intro hzero
  have hsum : ∑ i : Fin d, (w i - ∑ j : Fin m, α j * basis j i) • P.g i = 0 := by
    calc ∑ i : Fin d, (w i - ∑ j : Fin m, α j * basis j i) • P.g i
        = sk⁻¹ • (sk • ∑ i : Fin d, (w i - ∑ j : Fin m, α j * basis j i) • P.g i) := by
            rw [smul_smul, inv_mul_cancel₀ hsk, one_smul]
      _ = 0 := by rw [hzero, smul_zero]
  have hcoeff : ∀ i : Fin d, w i - ∑ j : Fin m, α j * basis j i = 0 := fun i =>
    (linearIndependent_iff'.mp hg) Finset.univ
      (fun r => w r - ∑ j : Fin m, α j * basis j r) hsum i (Finset.mem_univ i)
  have hw_eq : w = ∑ j : Fin m, α j • basis j := by
    ext i
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul]
    exact sub_eq_zero.mp (hcoeff i)
  exact hw (hw_eq ▸ Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ (α j) (Submodule.subset_span ⟨j, rfl⟩))

/-- Full `(g, H id)` separation: if `Sum.elim P.g (P.H id)` is linearly independent, any valid
signature `σStar` on `⟨w, α'⟩` with `w ∉ span basis` is distinct from `combine α sigs` even when
`α' ≠ α`. -/
theorem ne_combine_of_not_mem_span [Fact q.Prime] {P : Params G₁ G₂ GT q d m Id}
    (hnd : ∀ a : G₁, P.pair a P.g₂ = 0 → a = 0)
    {id : Id} (hgh : LinearIndependent (ZMod q) (Sum.elim P.g (P.H id)))
    {sk : ZMod q} (hsk : sk ≠ 0) {basis : Fin m → Fin d → ZMod q}
    {w : Fin d → ZMod q} (hw : w ∉ Submodule.span (ZMod q) (Set.range basis))
    {α' α : Fin m → ZMod q} {σStar : G₁} {sigs : Fin m → G₁}
    (hσ : Verify P (pkGen P sk) id ⟨w, α'⟩ σStar)
    (hsigs : ∀ j : Fin m, Verify P (pkGen P sk) id ⟨basis j, Pi.single j 1⟩ (sigs j)) :
    σStar ≠ combine α sigs := by
  intro heq
  have hsigs_eq : sigs = fun j => signBasis P sk id basis j := by
    funext j
    exact (eq_sign_of_verify hnd).mp (hsigs j)
  have hhash : hashVec P id ⟨w, α'⟩ =
      hashVec P id ⟨fun i => ∑ j : Fin m, α j * basis j i, α⟩ := by
    have hsmul : sk • hashVec P id ⟨w, α'⟩ =
        sk • hashVec P id ⟨fun i => ∑ j : Fin m, α j * basis j i, α⟩ := by
      rw [← sign, ← (eq_sign_of_verify hnd).mp hσ, heq, hsigs_eq, combine_signBasis_eq, sign]
    calc hashVec P id ⟨w, α'⟩
        = sk⁻¹ • (sk • hashVec P id ⟨w, α'⟩) := by rw [smul_smul, inv_mul_cancel₀ hsk, one_smul]
      _ = sk⁻¹ • (sk • hashVec P id ⟨fun i => ∑ j : Fin m, α j * basis j i, α⟩) := by
            rw [hsmul]
      _ = hashVec P id ⟨fun i => ∑ j : Fin m, α j * basis j i, α⟩ := by
            rw [smul_smul, inv_mul_cancel₀ hsk, one_smul]
  have hsum : ∑ x : Fin d ⊕ Fin m,
      Sum.elim (fun i => w i - ∑ j : Fin m, α j * basis j i)
        (fun r => α' r - α r) x • Sum.elim P.g (P.H id) x = 0 := by
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, sub_smul, Finset.sum_sub_distrib]
    have hdiff : (∑ i : Fin d, w i • P.g i -
          ∑ i : Fin d, (∑ j : Fin m, α j * basis j i) • P.g i) +
        (∑ r : Fin m, α' r • P.H id r - ∑ r : Fin m, α r • P.H id r) =
        hashVec P id ⟨w, α'⟩ -
          hashVec P id ⟨fun i => ∑ j : Fin m, α j * basis j i, α⟩ := by
      simp only [hashVec]
      rw [eq_sub_iff_add_eq, add_add_add_comm, sub_add_cancel, sub_add_cancel]
    rw [hdiff, hhash, sub_self]
  have hcoeff : ∀ i : Fin d, w i - ∑ j : Fin m, α j * basis j i = 0 := fun i =>
    (linearIndependent_iff'.mp hgh) Finset.univ _ hsum (Sum.inl i)
      (Finset.mem_univ (Sum.inl i))
  have hw_eq : w = ∑ j : Fin m, α j • basis j := by
    ext i
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul]
    exact sub_eq_zero.mp (hcoeff i)
  exact hw (hw_eq ▸ Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ (α j) (Submodule.subset_span ⟨j, rfl⟩))

end Algebra

end Cslib.Crypto.LinearHomomorphicSig
