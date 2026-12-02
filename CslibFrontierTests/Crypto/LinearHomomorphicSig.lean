/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Computational.LinearHomomorphicSig
public import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic.NormNum.Prime

/-!
# Tests for linearly homomorphic signatures in network coding

Exercises `Cslib.Crypto.LinearHomomorphicSig` over `ZMod 7`, `Fin 3 ⊕ Fin 2 → ZMod 7`, and
composite `ZMod 6`: basis signing, 2-hop router re-encoding and exact history-hiding equality,
`eq_sign_of_verify` uniqueness, `not_verify_cross_id`, out-of-span separation via
`extract_tag_diff_ne_zero_of_not_mem_span` and `ne_combine_of_not_mem_span`, and negative
boundaries (out-of-span data, tampered `coeff`, cross-`id` mixing, zero pairing, and composite
`ZMod 6` zero divisors).
-/

public section

namespace CslibFrontierTests.Crypto.LinearHomomorphicSig

open Cslib.Crypto.LinearHomomorphicSig

/-- Proof that `7` is prime. -/
theorem prime7 : Nat.Prime 7 := by norm_num

/-- Proof that `3 ≠ 0` in `ZMod 7`. -/
private theorem three_ne_zero_zmod7 : (3 : ZMod 7) ≠ 0 := by decide

/-- Proof that `5 ≠ 0` in `ZMod 7`. -/
private theorem five_ne_zero_zmod7 : (5 : ZMod 7) ≠ 0 := by decide

/-- Public parameters over `ZMod 7` (`d = 3, m = 2`). -/
@[expose] def params7 : Params (ZMod 7) (ZMod 7) (ZMod 7) 7 3 2 ℕ where
  g := ![1, 3, 5]
  g₂ := 2
  pair := LinearMap.lsmul (ZMod 7) (ZMod 7)
  H id := if id = 1 then ![2, 6] else ![4, 5]

/-- Two basis vectors in `(ZMod 7)^3`. -/
@[expose] def basis7 : Fin 2 → Fin 3 → ZMod 7 :=
  ![![1, 2, 0], ![0, 1, 3]]

/-- Secret key over `ZMod 7`. -/
@[expose] def sk7 : ZMod 7 := 5

/-- Basis signatures for subspace `1` over `ZMod 7`. -/
@[expose] def sigs7 : Fin 2 → ZMod 7 :=
  fun j => signBasis params7 sk7 1 basis7 j

/-- First router hop packet over `ZMod 7` with weights `[2, 1]`. -/
@[expose] def hop1A7 : TaggedVec 7 3 2 :=
  combineVec ![2, 1] (fun j => ⟨basis7 j, Pi.single j 1⟩)

/-- Second router hop packet over `ZMod 7` with weights `[1, 4]`. -/
@[expose] def hop1B7 : TaggedVec 7 3 2 :=
  combineVec ![1, 4] (fun j => ⟨basis7 j, Pi.single j 1⟩)

/-- Combined 2-hop router packet over `ZMod 7` with weights `[3, 2]`. -/
@[expose] def hop2Vec7 : TaggedVec 7 3 2 :=
  combineVec ![3, 2] ![hop1A7, hop1B7]

/-- Combined 2-hop signature over `ZMod 7`. -/
@[expose] def hop2Sig7 : ZMod 7 :=
  combine (![3, 2] : Fin 2 → ZMod 7)
    ![combine (![2, 1] : Fin 2 → ZMod 7) sigs7, combine (![1, 4] : Fin 2 → ZMod 7) sigs7]

/-- Out-of-span payload vector over `ZMod 7` sharing tag `[1, 4]`. -/
@[expose] def outVec7 : TaggedVec 7 3 2 :=
  ⟨![1, 6, 6], ![1, 4]⟩

/-- Tampered-coefficient vector over `ZMod 7`. -/
@[expose] def badCoeffVec7 : TaggedVec 7 3 2 :=
  ⟨![1, 6, 5], ![1, 5]⟩

/-- Executable `decide` tests over `ZMod 7`: basis signing, 2-hop router re-encoding, exact
history-hiding equality, and negative witnesses (out-of-span `data`, tampered `coeff`, and
cross-`id` mixing). -/
example :
    Verify params7 (pkGen params7 sk7) 1 ⟨basis7 0, Pi.single 0 1⟩ (sigs7 0) ∧
      Verify params7 (pkGen params7 sk7) 1 ⟨basis7 1, Pi.single 1 1⟩ (sigs7 1) ∧
      Verify params7 (pkGen params7 sk7) 1 hop2Vec7 hop2Sig7 ∧
      hop2Sig7 = combine (![1, 4] : Fin 2 → ZMod 7) sigs7 ∧
      hop2Sig7 = sign params7 sk7 1 ⟨![1, 6, 5], ![1, 4]⟩ ∧
      ¬ Verify params7 (pkGen params7 sk7) 1 outVec7 hop2Sig7 ∧
      sign params7 sk7 1 outVec7 - hop2Sig7 ≠ 0 ∧
      ¬ Verify params7 (pkGen params7 sk7) 1 badCoeffVec7 hop2Sig7 ∧
      ¬ Verify params7 (pkGen params7 sk7) 2 hop1A7
        (combine (![2, 1] : Fin 2 → ZMod 7) sigs7) := by
  decide

/-- Signature uniqueness over `ZMod 7` via `eq_sign_of_verify`. -/
theorem unique_sig_zmod7 (σ : ZMod 7) :
    Verify params7 (pkGen params7 sk7) 1 ⟨![1, 6, 5], ![1, 4]⟩ σ ↔
      σ = sign params7 sk7 1 ⟨![1, 6, 5], ![1, 4]⟩ := by
  have hnd : ∀ a : ZMod 7, params7.pair a params7.g₂ = 0 → a = 0 := by decide
  exact eq_sign_of_verify hnd

/-- Cross-subspace mixing rejection over `ZMod 7` via `not_verify_cross_id`. -/
theorem cross_id_rejected_zmod7 :
    ¬ Verify params7 (pkGen params7 sk7) 2 hop1A7
        (combine (![2, 1] : Fin 2 → ZMod 7) sigs7) := by
  have h1 : Verify params7 (pkGen params7 sk7) 1 hop1A7
      (combine (![2, 1] : Fin 2 → ZMod 7) sigs7) := by
    decide
  have hsk : sk7 ≠ 0 := by decide
  have hpair : params7.pair (∑ j : Fin 2, hop1A7.coeff j • (params7.H 1 j - params7.H 2 j))
      params7.g₂ ≠ 0 := by decide
  have hf : Fact (Nat.Prime 7) := ⟨prime7⟩
  exact not_verify_cross_id h1 hsk hpair

/-- Vector-valued `G₁ = Fin 3 ⊕ Fin 2 → ZMod 7` parameters with linearly independent `(g, H 1)`
generators. -/
@[expose] def paramsVec7 :
    Params (Fin 3 ⊕ Fin 2 → ZMod 7) (ZMod 7) (Fin 3 ⊕ Fin 2 → ZMod 7) 7 3 2 ℕ where
  g i := Pi.single (.inl i) 1
  g₂ := 3
  pair := (LinearMap.lsmul (ZMod 7) (Fin 3 ⊕ Fin 2 → ZMod 7)).flip
  H _ j := Pi.single (.inr j) 1

/-- Out-of-span witness `![1, 6, 6] ∉ span basis7`. -/
theorem outVec7_not_mem_span :
    (![1, 6, 6] : Fin 3 → ZMod 7) ∉ Submodule.span (ZMod 7) (Set.range basis7) := by
  intro hmem
  have hinv : ∀ v ∈ Submodule.span (ZMod 7) (Set.range basis7),
      3 * v 1 = 6 * v 0 + v 2 := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem x hx =>
        rcases hx with ⟨j, rfl⟩
        fin_cases j <;> decide
    | zero => decide
    | add x y _ _ hx hy =>
        simp only [Pi.add_apply, mul_add]
        rw [hx, hy]
        ring
    | smul a x _ hx =>
        simp only [Pi.smul_apply, smul_eq_mul]
        calc 3 * (a * x 1) = a * (3 * x 1) := by ring
          _ = a * (6 * x 0 + x 2) := by rw [hx]
          _ = 6 * (a * x 0) + a * x 2 := by ring
  have hbad := hinv _ hmem
  revert hbad
  decide

/-- Instantiation of `extract_tag_diff_ne_zero_of_not_mem_span` and `ne_combine_of_not_mem_span`
for `Fin 3 ⊕ Fin 2 → ZMod 7`. -/
theorem out_of_span_separation_vec7 (α' : Fin 2 → ZMod 7) (σStar : Fin 3 ⊕ Fin 2 → ZMod 7)
    (hStar : Verify paramsVec7 (pkGen paramsVec7 5) 1 ⟨![1, 6, 6], α'⟩ σStar)
    (σSame : Fin 3 ⊕ Fin 2 → ZMod 7)
    (hSame : Verify paramsVec7 (pkGen paramsVec7 5) 1 ⟨![1, 6, 6], ![1, 4]⟩ σSame) :
    σSame - combine (![1, 4] : Fin 2 → ZMod 7) (fun j => signBasis paramsVec7 5 1 basis7 j) ≠ 0 ∧
      σStar ≠ combine (![1, 4] : Fin 2 → ZMod 7) (fun j => signBasis paramsVec7 5 1 basis7 j) := by
  have hf : Fact (Nat.Prime 7) := ⟨prime7⟩
  have hnd : ∀ a : Fin 3 ⊕ Fin 2 → ZMod 7, paramsVec7.pair a paramsVec7.g₂ = 0 → a = 0 := by
    intro a ha
    ext x
    have hx : (3 : ZMod 7) * a x = 0 := by
      simpa only [paramsVec7, LinearMap.flip_apply, LinearMap.lsmul_apply, Pi.zero_apply,
        Pi.smul_apply, smul_eq_mul] using congrFun ha x
    exact (mul_eq_zero.mp hx).resolve_left three_ne_zero_zmod7
  have hgh : LinearIndependent (ZMod 7) (Sum.elim paramsVec7.g (paramsVec7.H 1)) := by
    have heq : Sum.elim paramsVec7.g (paramsVec7.H 1) =
        (Pi.basisFun (ZMod 7) (Fin 3 ⊕ Fin 2) : (Fin 3 ⊕ Fin 2) → _) := by
      ext x y
      simp only [Pi.basisFun_apply]
      cases x <;> rfl
    rw [heq]
    exact (Pi.basisFun (ZMod 7) (Fin 3 ⊕ Fin 2)).linearIndependent
  have hg : LinearIndependent (ZMod 7) paramsVec7.g :=
    hgh.comp Sum.inl Sum.inl_injective
  have hsigs : ∀ j : Fin 2, Verify paramsVec7 (pkGen paramsVec7 5) 1
      ⟨basis7 j, Pi.single j 1⟩ (signBasis paramsVec7 5 1 basis7 j) :=
    fun j => verify_sign paramsVec7 5 1 _
  exact ⟨extract_tag_diff_ne_zero_of_not_mem_span hnd hg five_ne_zero_zmod7 outVec7_not_mem_span
      hSame hsigs,
    ne_combine_of_not_mem_span hnd hgh five_ne_zero_zmod7 outVec7_not_mem_span hStar hsigs⟩

/-- Zero-pairing parameters over `ZMod 7` demonstrating failure of signature uniqueness. -/
@[expose] def paramsZeroPair7 : Params (ZMod 7) (ZMod 7) (ZMod 7) 7 3 2 ℕ where
  g := params7.g
  g₂ := params7.g₂
  pair := 0
  H := params7.H

/-- Degenerate zero-pairing boundary over `ZMod 7`: `0 ≠ sign ...` both verify. -/
example :
    Verify paramsZeroPair7 (pkGen paramsZeroPair7 sk7) 1 ⟨basis7 0, Pi.single 0 1⟩ 0 ∧
      Verify paramsZeroPair7 (pkGen paramsZeroPair7 sk7) 1 ⟨basis7 0, Pi.single 0 1⟩
        (sign paramsZeroPair7 sk7 1 ⟨basis7 0, Pi.single 0 1⟩) ∧
      (0 : ZMod 7) ≠ sign paramsZeroPair7 sk7 1 ⟨basis7 0, Pi.single 0 1⟩ := by
  decide

/-- Composite `ZMod 6` parameters (`d = 3, m = 2`) where zero divisor `sk = 2` annihilates
a nontrivial `H 2 - H 1` pairing discrepancy `3`. -/
@[expose] def params6 : Params (ZMod 6) (ZMod 6) (ZMod 6) 6 3 2 ℕ where
  g := ![1, 2, 3]
  g₂ := 1
  pair := LinearMap.lsmul (ZMod 6) (ZMod 6)
  H id := if id = 1 then ![0, 1] else ![3, 1]

/-- Composite `ZMod 6` boundary: `sk = 2 ≠ 0` and `(H 2 - H 1)` pairs to `3 ≠ 0`, yet
cross-`id` signature verifies under both `id = 1` and `id = 2` since `2 * 3 = 0`. -/
example :
    (2 : ZMod 6) ≠ 0 ∧
      params6.pair (∑ j : Fin 2, (⟨![1, 1, 1], ![1, 0]⟩ : TaggedVec 6 3 2).coeff j •
        (params6.H 2 j - params6.H 1 j)) params6.g₂ ≠ 0 ∧
      Verify params6 (pkGen params6 2) 2 ⟨![1, 1, 1], ![1, 0]⟩
        (sign params6 2 2 ⟨![1, 1, 1], ![1, 0]⟩) ∧
      Verify params6 (pkGen params6 2) 1 ⟨![1, 1, 1], ![1, 0]⟩
        (sign params6 2 2 ⟨![1, 1, 1], ![1, 0]⟩) := by
  decide

end CslibFrontierTests.Crypto.LinearHomomorphicSig
