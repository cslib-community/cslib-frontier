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

Exercises `Cslib.Crypto.LinearHomomorphicSig` over `ZMod 7`, `ZMod 11`,
`Fin 3 ⊕ Fin 2 → ZMod 7`, and composite `ZMod 6`: basis signing, 2-hop router re-encoding and
exact history-hiding equality, `eq_sign_of_verify` uniqueness, `not_verify_cross_id`, out-of-span
separation via `extract_tag_diff_ne_zero_of_not_mem_span` and `ne_combine_of_not_mem_span`, and
negative boundaries (out-of-span data, tampered `coeff`, cross-`id` mixing, zero pairing, and
composite `ZMod 6` zero divisors).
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

/-- Computable multiplication bilinear pairing on `ZMod q`. -/
@[expose] def mulPair (q : ℕ) : ZMod q →ₗ[ZMod q] ZMod q →ₗ[ZMod q] ZMod q where
  toFun a :=
    { toFun := fun b => a * b
      map_add' := fun x y => mul_add a x y
      map_smul' := fun c x => by dsimp; ring }
  map_add' a₁ a₂ := LinearMap.ext fun b => add_mul a₁ a₂ b
  map_smul' c a := LinearMap.ext fun b => by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, smul_eq_mul,
      RingHom.id_apply, mul_assoc]

/-- Computable zero bilinear pairing on `ZMod q` for degeneracy boundary tests. -/
@[expose] def zeroPair (q : ℕ) : ZMod q →ₗ[ZMod q] ZMod q →ₗ[ZMod q] ZMod q where
  toFun _ :=
    { toFun := fun _ => 0
      map_add' := fun _ _ => (add_zero 0).symm
      map_smul' := fun c _ => (smul_zero c).symm }
  map_add' _ _ := LinearMap.ext fun _ => (add_zero 0).symm
  map_smul' c _ := LinearMap.ext fun _ => (smul_zero c).symm

/-- Bilinear scalar-multiplication pairing `(V, ZMod q) → V`. -/
@[expose] def smulPair (q : ℕ) (V : Type*) [AddCommGroup V] [Module (ZMod q) V] :
    V →ₗ[ZMod q] ZMod q →ₗ[ZMod q] V where
  toFun v :=
    { toFun := fun b => b • v
      map_add' := fun b₁ b₂ => add_smul b₁ b₂ v
      map_smul' := fun c b => by dsimp; exact mul_smul c b v }
  map_add' v₁ v₂ := LinearMap.ext fun b => smul_add b v₁ v₂
  map_smul' c v := LinearMap.ext fun b => by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply]
    exact smul_comm b c v

/-- Public parameters over `ZMod 7` (`d = 3, m = 2`). -/
@[expose] def params7 : Params (ZMod 7) (ZMod 7) (ZMod 7) 7 3 2 ℕ where
  g := ![1, 3, 5]
  g₂ := 2
  pair := mulPair 7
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
    verifyBool params7 (pkGen params7 sk7) 1 ⟨basis7 0, Pi.single 0 1⟩ (sigs7 0) = true ∧
      verifyBool params7 (pkGen params7 sk7) 1 ⟨basis7 1, Pi.single 1 1⟩ (sigs7 1) = true ∧
      verifyBool params7 (pkGen params7 sk7) 1 hop2Vec7 hop2Sig7 = true ∧
      hop2Sig7 = combine (![1, 4] : Fin 2 → ZMod 7) sigs7 ∧
      hop2Sig7 = sign params7 sk7 1 ⟨![1, 6, 5], ![1, 4]⟩ ∧
      verifyBool params7 (pkGen params7 sk7) 1 outVec7 hop2Sig7 = false ∧
      sign params7 sk7 1 outVec7 - hop2Sig7 ≠ 0 ∧
      verifyBool params7 (pkGen params7 sk7) 1 badCoeffVec7 hop2Sig7 = false ∧
      verifyBool params7 (pkGen params7 sk7) 2 hop1A7
        (combine (![2, 1] : Fin 2 → ZMod 7) sigs7) = false := by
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
    rw [← verifyBool_eq_true_iff]
    decide
  have hsk : sk7 ≠ 0 := by decide
  have hpair : params7.pair (∑ j : Fin 2, hop1A7.coeff j • (params7.H 1 j - params7.H 2 j))
      params7.g₂ ≠ 0 := by decide
  have hf : Fact (Nat.Prime 7) := ⟨prime7⟩
  exact not_verify_cross_id h1 hsk hpair

/-- Public parameters over `ZMod 11` (`d = 3, m = 2`). -/
@[expose] def params11 : Params (ZMod 11) (ZMod 11) (ZMod 11) 11 3 2 ℕ where
  g := ![2, 5, 8]
  g₂ := 3
  pair := mulPair 11
  H id := if id = 1 then ![1, 4] else ![7, 9]

/-- Two basis vectors in `(ZMod 11)^3`. -/
@[expose] def basis11 : Fin 2 → Fin 3 → ZMod 11 :=
  ![![1, 0, 2], ![0, 3, 1]]

/-- Secret key over `ZMod 11`. -/
@[expose] def sk11 : ZMod 11 := 4

/-- Basis signatures over `ZMod 11`. -/
@[expose] def sigs11 : Fin 2 → ZMod 11 :=
  fun j => signBasis params11 sk11 1 basis11 j

/-- First router hop packet over `ZMod 11`. -/
@[expose] def hop1A11 : TaggedVec 11 3 2 :=
  combineVec ![1, 2] (fun j => ⟨basis11 j, Pi.single j 1⟩)

/-- Second router hop packet over `ZMod 11`. -/
@[expose] def hop1B11 : TaggedVec 11 3 2 :=
  combineVec ![3, 1] (fun j => ⟨basis11 j, Pi.single j 1⟩)

/-- Combined 2-hop router packet over `ZMod 11`. -/
@[expose] def hop2Vec11 : TaggedVec 11 3 2 :=
  combineVec ![2, 5] ![hop1A11, hop1B11]

/-- Combined 2-hop signature over `ZMod 11`. -/
@[expose] def hop2Sig11 : ZMod 11 :=
  combine (![2, 5] : Fin 2 → ZMod 11)
    ![combine (![1, 2] : Fin 2 → ZMod 11) sigs11, combine (![3, 1] : Fin 2 → ZMod 11) sigs11]

/-- Executable `decide` tests over `ZMod 11`: 2-hop combination, history-hiding equality, and
out-of-span / cross-`id` rejection. -/
example :
    verifyBool params11 (pkGen params11 sk11) 1 hop2Vec11 hop2Sig11 = true ∧
      hop2Sig11 = combine (![6, 9] : Fin 2 → ZMod 11) sigs11 ∧
      hop2Sig11 = sign params11 sk11 1 ⟨![6, 5, 10], ![6, 9]⟩ ∧
      verifyBool params11 (pkGen params11 sk11) 1 ⟨![6, 5, 0], ![6, 9]⟩ hop2Sig11 = false ∧
      verifyBool params11 (pkGen params11 sk11) 1 ⟨![6, 5, 10], ![6, 8]⟩ hop2Sig11 = false ∧
      verifyBool params11 (pkGen params11 sk11) 2 hop1A11
        (combine (![1, 2] : Fin 2 → ZMod 11) sigs11) = false := by
  decide

/-- Vector-valued `G₁ = Fin 3 ⊕ Fin 2 → ZMod 7` parameters with linearly independent `(g, H 1)`
generators. -/
@[expose] def paramsVec7 :
    Params (Fin 3 ⊕ Fin 2 → ZMod 7) (ZMod 7) (Fin 3 ⊕ Fin 2 → ZMod 7) 7 3 2 ℕ where
  g i := Pi.single (.inl i) 1
  g₂ := 3
  pair := smulPair 7 (Fin 3 ⊕ Fin 2 → ZMod 7)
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
      simpa only [paramsVec7, smulPair, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply,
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
  pair := zeroPair 7
  H := params7.H

/-- Degenerate zero-pairing boundary over `ZMod 7`: `0 ≠ sign ...` both verify. -/
example :
    verifyBool paramsZeroPair7 (pkGen paramsZeroPair7 sk7) 1 ⟨basis7 0, Pi.single 0 1⟩ 0 = true ∧
      verifyBool paramsZeroPair7 (pkGen paramsZeroPair7 sk7) 1 ⟨basis7 0, Pi.single 0 1⟩
        (sign paramsZeroPair7 sk7 1 ⟨basis7 0, Pi.single 0 1⟩) = true ∧
      (0 : ZMod 7) ≠ sign paramsZeroPair7 sk7 1 ⟨basis7 0, Pi.single 0 1⟩ := by
  decide

/-- Composite `ZMod 6` parameters (`d = 3, m = 2`) where zero divisor `sk = 2` annihilates
a nontrivial `H 2 - H 1` pairing discrepancy `3`. -/
@[expose] def params6 : Params (ZMod 6) (ZMod 6) (ZMod 6) 6 3 2 ℕ where
  g := ![1, 2, 3]
  g₂ := 1
  pair := mulPair 6
  H id := if id = 1 then ![0, 1] else ![3, 1]

/-- Composite `ZMod 6` boundary: `sk = 2 ≠ 0` and `(H 2 - H 1)` pairs to `3 ≠ 0`, yet
cross-`id` signature verifies under both `id = 1` and `id = 2` since `2 * 3 = 0`. -/
example :
    (2 : ZMod 6) ≠ 0 ∧
      params6.pair (∑ j : Fin 2, (⟨![1, 1, 1], ![1, 0]⟩ : TaggedVec 6 3 2).coeff j •
        (params6.H 2 j - params6.H 1 j)) params6.g₂ ≠ 0 ∧
      verifyBool params6 (pkGen params6 2) 2 ⟨![1, 1, 1], ![1, 0]⟩
        (sign params6 2 2 ⟨![1, 1, 1], ![1, 0]⟩) = true ∧
      verifyBool params6 (pkGen params6 2) 1 ⟨![1, 1, 1], ![1, 0]⟩
        (sign params6 2 2 ⟨![1, 1, 1], ![1, 0]⟩) = true := by
  decide

end CslibFrontierTests.Crypto.LinearHomomorphicSig
