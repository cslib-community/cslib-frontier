/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.VOLE.Basic
public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Probability.HashFamily
public import CslibFrontier.Probability.HashFamily.Polynomial
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# FAEST v2.0 Universal Hashing (`VOLEHash`, `ZKHash`, and `LeafHash`)

Formalizes the three universal hash families of FAEST v2.0 (`VOLEHash`, `ZKHash`, and `LeafHash`),
matching the two-branch polynomial construction over `GF(2^λ)` and `GF(2^64)` with `B`-bit tail
truncation and explicit compressed bit-width bound `lHat ≤ 2^13` (`8192`).

## Main definitions

* `Cslib.Crypto.FAEST.ceilDiv`, `Cslib.Crypto.FAEST.maxVoleHashBits`: block-count helper and
  explicit `2 ^ 13 = 8192` compressed bit-width cap.
* `Cslib.Crypto.FAEST.VoleHashParams`, `Cslib.Crypto.FAEST.VoleHashParams.Valid`: parameter record
  and validity predicate enforcing `1 ≤ lHat ≤ 8192`, `128 ≤ λ`, `subFieldBits = 64`, and `B ≤ 50`.
* `Cslib.Crypto.FAEST.splitBlocks`: zero-padded bit-string partitioning into fixed-width blocks.
* `Cslib.Crypto.FAEST.VoleHashKey`, `Cslib.Crypto.FAEST.voleHashCore`,
  `Cslib.Crypto.FAEST.voleHash`:
  two-branch universal hash `(r₀·h₀ + r₁·emb(h₁), trunc(r₂·h₀ + r₃·emb(h₁))) + x₁`.
* `Cslib.Crypto.FAEST.zkHashEval`, `Cslib.Crypto.FAEST.leafHash`: streaming `ZKHash` accumulator and
  single-input `LeafHash` over an extension field `GF(2^{3λ})`.

## Main results

* `Cslib.Crypto.FAEST.splitBlocks_injective`, `Cslib.Crypto.FAEST.voleHashCore_add`: injectivity of
  zero-padded block splitting and `GF(2)`-linearity of `voleHashCore`.
* `Cslib.Crypto.FAEST.voleHash_preserves_voleCorrelation`: `VOLEHash` preserves the binary
  `VOLECorrelation.Valid` invariant.
* `Cslib.Crypto.FAEST.voleHashCore_isDeltaUniversalHash_exact`: exact AXU collision bound
  `((m₁ - 1) * (m₂ - 1)) / (|F₁| * |F₂|) + (|F₁| * |G_B|)⁻¹`.
* `Cslib.Crypto.FAEST.voleHashCore_isDeltaUniversalHash_singleBlock`: exact `(2 ^ (λ + B))⁻¹` AXU
  bound whenever `lHat ≤ λ`.
* `Cslib.Crypto.FAEST.voleHashCore_isDeltaUniversalHash_scaled`: for `1 ≤ lHat ≤ 2 ^ 13`,
  `128 ≤ λ`, and `B ≤ 50`, `voleHashCore` is `⌈lHat / λ⌉ * 2 ^ (-(λ + B))`-AXU and satisfies
  the FAEST spec bound `2 ^ (-(λ + B)) + 2 ^ (-(λ + 51))`.
* `Cslib.Crypto.FAEST.voleHash_isUniversalHash_scaled`,
  `Cslib.Crypto.FAEST.voleHash_tauPairwise_consistency_le`: full-input universality and
  `C(τ, 2) · ε_v` multi-repetition consistency union bound.
* `Cslib.Crypto.FAEST.leafHash_isUniversalHash`, `Cslib.Crypto.FAEST.zkHashEval_eq_coeffPolyHash`:
  universality of `LeafHash` and Horner equivalence of `ZKHash`.
* `Cslib.Crypto.FAEST.faest128sVoleHashParams_valid`,
  `Cslib.Crypto.FAEST.faest256sVoleHashParams_valid`,
  `Cslib.Crypto.FAEST.sha256_exceeds_voleHash_cap`: parameter checks (finite witnesses and
  concrete `BinaryField 128` / `BinaryField 64` instantiation live in
  `CslibFrontier/Crypto/Protocols/FAEST/VoleHashExt.lean`).

## References

* [C. Baum et al., *FAEST v2: Algorithm Specifications*][BaumEtAl2025FAEST] (locator not verified).
* D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6 (universal and
  Δ-universal hash families; locator not verified).
* `CslibFrontier/Probability/HashFamily/Polynomial.lean` and
  `CslibFrontier/Crypto/Protocols/VOLE/Basic.lean`.
-/

public section

namespace Cslib.Crypto.FAEST

open Finset Cslib Cslib.Probability Cslib.Crypto.Protocols.VOLE
open scoped ENNReal

/-! ### 1. Compressed Bit-Width Cap and Block Partitioning -/

/-- Ceiling division `⌈a / b⌉` for natural numbers. -/
@[expose] def ceilDiv (a b : ℕ) : ℕ := (a + b - 1) / b

/-- Compressed bit-width cap `2 ^ 13 = 8192` required by the FAEST v2.0 `VOLEHash` AXU lemma. -/
@[expose] def maxVoleHashBits : ℕ := 2 ^ 13

/-- Parameter record for `VOLEHash`. -/
structure VoleHashParams where
  /-- Primary field bit-width `secBits ∈ {128, 192, 256}`. -/
  lambdaBits : ℕ
  /-- Extension tail bit-width `B` (`16` for FAEST's `UNIVERSAL_HASH_B = 2` bytes). -/
  tailBitsB : ℕ
  /-- Secondary polynomial-hash subfield bit-width (`64` in FAEST v2.0). -/
  subFieldBits : ℕ := 64
  /-- Compressed witness/VOLE bit-width `lHat`. -/
  lHat : ℕ
  deriving DecidableEq, Repr

/-- Validity predicate enforcing `1 ≤ lHat ≤ 2 ^ 13`, `128 ≤ λ`, `subFieldBits = 64`, `B ≤ 50`. -/
@[expose] def VoleHashParams.Valid (p : VoleHashParams) : Prop :=
  128 ≤ p.lambdaBits ∧ p.subFieldBits = 64 ∧ p.tailBitsB ≤ 50 ∧
    1 ≤ p.lHat ∧ p.lHat ≤ maxVoleHashBits

/-- Concrete `VOLEHash` parameters for FAEST-128s (`ell = 1280`, `lHat = 1680 ≤ 8192`). -/
@[expose] def faest128sVoleHashParams : VoleHashParams :=
  { lambdaBits := 128, tailBitsB := 16, subFieldBits := 64, lHat := 1680 }

/-- Concrete `VOLEHash` parameters for FAEST-256s (`ell = 3104`, `lHat = 3888 ≤ 8192`). -/
@[expose] def faest256sVoleHashParams : VoleHashParams :=
  { lambdaBits := 256, tailBitsB := 16, subFieldBits := 64, lHat := 3888 }

/-- FAEST-128s `VOLEHash` parameters satisfy `VoleHashParams.Valid`. -/
theorem faest128sVoleHashParams_valid : faest128sVoleHashParams.Valid := by
  dsimp only [VoleHashParams.Valid, faest128sVoleHashParams, maxVoleHashBits]; omega

/-- FAEST-256s `VOLEHash` parameters satisfy `VoleHashParams.Valid`. -/
theorem faest256sVoleHashParams_valid : faest256sVoleHashParams.Valid := by
  dsimp only [VoleHashParams.Valid, faest256sVoleHashParams, maxVoleHashBits]; omega

/-- Negative check: an `lHat = 22573` input exceeds `maxVoleHashBits = 8192` and is rejected. -/
theorem sha256_exceeds_voleHash_cap :
    ¬ ({ lambdaBits := 128, tailBitsB := 16, subFieldBits := 64, lHat := 22573 } :
      VoleHashParams).Valid := by
  dsimp only [VoleHashParams.Valid, maxVoleHashBits]; omega

/-- When `1 ≤ a ≤ b`, ceiling division `ceilDiv a b` equals `1`. -/
theorem ceilDiv_eq_one_of_le {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) : ceilDiv a b = 1 := by
  unfold ceilDiv
  have hge : 1 ≤ (a + b - 1) / b := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hlt : (a + b - 1) / b < 2 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
  omega

/-- Ceiling division is positive whenever `1 ≤ a` and `0 < b`. -/
theorem ceilDiv_pos {a b : ℕ} (ha : 1 ≤ a) (hb : 0 < b) : 1 ≤ ceilDiv a b :=
  (Nat.le_div_iff_mul_le hb).mpr (by omega)

/-- Upper bound `ceilDiv a b ≤ k` whenever `a ≤ k * b` and `0 < b`. -/
theorem ceilDiv_le_of_le_mul {a b k : ℕ} (hb : 0 < b) (h : a ≤ k * b) : ceilDiv a b ≤ k := by
  unfold ceilDiv
  by_cases ha : a = 0
  · subst ha
    rw [Nat.zero_add, Nat.div_eq_of_lt (Nat.sub_lt hb (by omega))]
    exact Nat.zero_le k
  · have hdiv : (a + b - 1) / b < k + 1 :=
      (Nat.div_lt_iff_lt_mul hb).mpr (by
        rw [Nat.succ_mul]
        omega)
    omega

/-- Splitting a `BitString lHat` into `ceilDiv lHat w` blocks of width `w`, zero-padding the tail.
-/
@[expose] def splitBlocks (lHat w : ℕ) (x : BitString lHat) :
    Fin (ceilDiv lHat w) → BitString w :=
  fun i j => if h : i.val * w + j.val < lHat then x ⟨i.val * w + j.val, h⟩ else false

/-- `splitBlocks` maps the zero bit-string to the zero block vector. -/
theorem splitBlocks_zero (lHat w : ℕ) : splitBlocks lHat w 0 = 0 := by
  funext i j; dsimp only [splitBlocks]; split_ifs <;> rfl

/-- `splitBlocks` is additive (preserves bitwise XOR). -/
theorem splitBlocks_add (lHat w : ℕ) (x y : BitString lHat) :
    splitBlocks lHat w (x + y) = splitBlocks lHat w x + splitBlocks lHat w y := by
  funext i j; dsimp only [splitBlocks, Pi.add_apply]; split_ifs with h <;> rfl

/-- `splitBlocks` commutes with `Bool`-scalar multiplication. -/
theorem splitBlocks_smul_bool (lHat w : ℕ) (b : Bool) (x : BitString lHat) :
    splitBlocks lHat w (fun k => b * x k) = fun i j => b * splitBlocks lHat w x i j := by
  funext i j; dsimp only [splitBlocks]; split_ifs with h
  · rfl
  · cases b <;> rfl

/-- `splitBlocks` is injective whenever the block width `w` is positive. -/
theorem splitBlocks_injective {lHat w : ℕ} (hw : 0 < w) :
    Function.Injective (splitBlocks lHat w) := by
  intro x y hxy
  funext k
  have hmod : (k.val / w) * w + k.val % w = k.val := by
    rw [Nat.mul_comm]
    exact Nat.div_add_mod k.val w
  have hquot : k.val / w < ceilDiv lHat w := by
    unfold ceilDiv
    have hk := k.isLt
    have hdiv : k.val / w + 1 ≤ (lHat + w - 1) / w :=
      (Nat.le_div_iff_mul_le hw).mpr (by
        rw [Nat.succ_mul]
        omega)
    omega
  have heq := congrFun (congrFun hxy ⟨k.val / w, hquot⟩) ⟨k.val % w, Nat.mod_lt k.val hw⟩
  have hlt : (k.val / w) * w + k.val % w < lHat := by
    rw [hmod]
    exact k.isLt
  simp only [splitBlocks, hlt, ↓reduceDIte] at heq
  simpa only [show (⟨(k.val / w) * w + k.val % w, hlt⟩ : Fin lHat) = k from Fin.ext hmod] using heq

/-! ### 2. Two-Branch `VOLEHash` Definition and Algebraic Linearity -/

/-- Six-component key `(r₀, r₁, r₂, r₃, s, t)` of FAEST v2.0 `VOLEHash`. -/
@[ext]
structure VoleHashKey (F₁ F₂ : Type) where
  /-- Multiplier `r₀` on primary polynomial hash `h₀` for the `λ`-bit output branch. -/
  r0 : F₁
  /-- Multiplier `r₁` on secondary polynomial hash `h₁` for the `λ`-bit output branch. -/
  r1 : F₁
  /-- Multiplier `r₂` on primary polynomial hash `h₀` for the `B`-bit tail branch. -/
  r2 : F₁
  /-- Multiplier `r₃` on secondary polynomial hash `h₁` for the `B`-bit tail branch. -/
  r3 : F₁
  /-- Primary Horner evaluation point `s ∈ F₁`. -/
  s : F₁
  /-- Secondary Horner evaluation point `t ∈ F₂`. -/
  t : F₂
  deriving DecidableEq

/-- Canonical equivalence between `VoleHashKey F₁ F₂` and a nested 6-tuple. -/
@[expose] def voleHashKeyEquiv (F₁ F₂ : Type) :
    VoleHashKey F₁ F₂ ≃ ((F₁ × F₁) × (F₁ × F₁)) × (F₁ × F₂) where
  toFun k := (((k.r0, k.r1), (k.r2, k.r3)), (k.s, k.t))
  invFun
    | (((r0, r1), (r2, r3)), (s, t)) => ⟨r0, r1, r2, r3, s, t⟩
  left_inv k := by cases k; rfl
  right_inv p := by rcases p with ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, ⟨_, _⟩⟩; rfl

/-- Canonical `Fintype` instance on `VoleHashKey F₁ F₂`. -/
noncomputable instance instFintypeVoleHashKey (F₁ F₂ : Type) [Fintype F₁] [Fintype F₂] :
    Fintype (VoleHashKey F₁ F₂) :=
  Fintype.ofEquiv (((F₁ × F₁) × (F₁ × F₁)) × (F₁ × F₂)) (voleHashKeyEquiv F₁ F₂).symm

/-- Canonical `Nonempty` instance on `VoleHashKey F₁ F₂`. -/
instance instNonemptyVoleHashKey (F₁ F₂ : Type) [Nonempty F₁] [Nonempty F₂] :
    Nonempty (VoleHashKey F₁ F₂) :=
  ⟨⟨Classical.arbitrary F₁, Classical.arbitrary F₁, Classical.arbitrary F₁,
    Classical.arbitrary F₁, Classical.arbitrary F₁, Classical.arbitrary F₂⟩⟩

/-- Cardinality of `VoleHashKey F₁ F₂` equals `|F₁| ^ 5 * |F₂|`. -/
theorem card_voleHashKey (F₁ F₂ : Type) [Fintype F₁] [Fintype F₂] :
    Fintype.card (VoleHashKey F₁ F₂) = Fintype.card F₁ ^ 5 * Fintype.card F₂ := by
  rw [Fintype.card_congr (voleHashKeyEquiv F₁ F₂)]
  simp only [Fintype.card_prod]
  ring

/-- Core unmasked FAEST v2.0 `VOLEHash` mapping `x₀ : BitString lHat` to `(h₂, trunc(h₃))`. -/
@[expose] def voleHashCore {F₁ F₂ G_B : Type} [Field F₁] [Field F₂] [AddCommGroup G_B]
    {lHat w₁ w₂ : ℕ}
    (enc₁ : BitString w₁ ≃+ F₁) (enc₂ : BitString w₂ ≃+ F₂)
    (emb : F₂ →+ F₁) (trunc : F₁ →+ G_B)
    (key : VoleHashKey F₁ F₂) (x₀ : BitString lHat) : F₁ × G_B :=
  (key.r0 * coeffPolyHash key.s (fun i => enc₁ (splitBlocks lHat w₁ x₀ i)) +
      key.r1 * emb (coeffPolyHash key.t (fun j => enc₂ (splitBlocks lHat w₂ x₀ j))),
   trunc (key.r2 * coeffPolyHash key.s (fun i => enc₁ (splitBlocks lHat w₁ x₀ i)) +
      key.r3 * emb (coeffPolyHash key.t (fun j => enc₂ (splitBlocks lHat w₂ x₀ j)))))

/-- Full FAEST v2.0 `VOLEHash` including the `(λ + B)`-bit blinding tail `x₁`. -/
@[expose] def voleHash {F₁ F₂ G_B : Type} [Field F₁] [Field F₂] [AddCommGroup G_B]
    {lHat w₁ w₂ : ℕ}
    (enc₁ : BitString w₁ ≃+ F₁) (enc₂ : BitString w₂ ≃+ F₂)
    (emb : F₂ →+ F₁) (trunc : F₁ →+ G_B)
    (key : VoleHashKey F₁ F₂) (x : BitString lHat × (F₁ × G_B)) : F₁ × G_B :=
  voleHashCore enc₁ enc₂ emb trunc key x.1 + x.2

/-- `voleHashCore` maps the zero bit-string to `(0, 0)`. -/
theorem voleHashCore_zero {F₁ F₂ G_B : Type} [Field F₁] [Field F₂] [AddCommGroup G_B]
    {lHat w₁ w₂ : ℕ}
    (enc₁ : BitString w₁ ≃+ F₁) (enc₂ : BitString w₂ ≃+ F₂)
    (emb : F₂ →+ F₁) (trunc : F₁ →+ G_B) (key : VoleHashKey F₁ F₂) :
    voleHashCore (lHat := lHat) enc₁ enc₂ emb trunc key (0 : BitString lHat) = 0 := by
  have hz1 : (fun i => enc₁ (splitBlocks lHat w₁ 0 i)) = (0 : Fin (ceilDiv lHat w₁) → F₁) :=
    funext fun i => by
      rw [splitBlocks_zero]
      exact map_zero enc₁
  have hz2 : (fun j => enc₂ (splitBlocks lHat w₂ 0 j)) = (0 : Fin (ceilDiv lHat w₂) → F₂) :=
    funext fun j => by
      rw [splitBlocks_zero]
      exact map_zero enc₂
  unfold voleHashCore
  rw [hz1, hz2, coeffPolyHash_zero, coeffPolyHash_zero]
  simp only [map_zero, mul_zero, add_zero]
  rfl

/-- `voleHashCore` is an additive homomorphism (`GF(2)`-linear) in the input bit-string `x₀`. -/
theorem voleHashCore_add {F₁ F₂ G_B : Type} [Field F₁] [Field F₂] [AddCommGroup G_B]
    {lHat w₁ w₂ : ℕ}
    (enc₁ : BitString w₁ ≃+ F₁) (enc₂ : BitString w₂ ≃+ F₂)
    (emb : F₂ →+ F₁) (trunc : F₁ →+ G_B)
    (key : VoleHashKey F₁ F₂) (x y : BitString lHat) :
    voleHashCore enc₁ enc₂ emb trunc key (x + y) =
      voleHashCore enc₁ enc₂ emb trunc key x + voleHashCore enc₁ enc₂ emb trunc key y := by
  have ha1 : (fun i => enc₁ (splitBlocks lHat w₁ (x + y) i)) =
      (fun i => enc₁ (splitBlocks lHat w₁ x i)) + (fun i => enc₁ (splitBlocks lHat w₁ y i)) :=
    funext fun i => by
      rw [splitBlocks_add]
      exact map_add enc₁ _ _
  have ha2 : (fun j => enc₂ (splitBlocks lHat w₂ (x + y) j)) =
      (fun j => enc₂ (splitBlocks lHat w₂ x j)) + (fun j => enc₂ (splitBlocks lHat w₂ y j)) :=
    funext fun j => by
      rw [splitBlocks_add]
      exact map_add enc₂ _ _
  unfold voleHashCore
  rw [ha1, ha2, coeffPolyHash_add, coeffPolyHash_add, map_add]
  apply Prod.ext
  · dsimp only [Prod.fst_add]
    ring
  · dsimp only [Prod.snd_add]
    rw [← map_add trunc]
    congr 1
    ring

/-- `voleHashCore` preserves subtraction (which coincides with XOR in characteristic `2`). -/
theorem voleHashCore_sub {F₁ F₂ G_B : Type} [Field F₁] [Field F₂] [AddCommGroup G_B]
    {lHat w₁ w₂ : ℕ}
    (enc₁ : BitString w₁ ≃+ F₁) (enc₂ : BitString w₂ ≃+ F₂)
    (emb : F₂ →+ F₁) (trunc : F₁ →+ G_B)
    (key : VoleHashKey F₁ F₂) (x y : BitString lHat) :
    voleHashCore enc₁ enc₂ emb trunc key (x - y) =
      voleHashCore enc₁ enc₂ emb trunc key x - voleHashCore enc₁ enc₂ emb trunc key y := by
  have h := voleHashCore_add enc₁ enc₂ emb trunc key (x - y) y
  rw [sub_add_cancel] at h; exact eq_sub_of_add_eq h.symm

/-- `voleHash` is an additive homomorphism on `(x₀, x₁)`. -/
theorem voleHash_add {F₁ F₂ G_B : Type} [Field F₁] [Field F₂] [AddCommGroup G_B]
    {lHat w₁ w₂ : ℕ}
    (enc₁ : BitString w₁ ≃+ F₁) (enc₂ : BitString w₂ ≃+ F₂)
    (emb : F₂ →+ F₁) (trunc : F₁ →+ G_B)
    (key : VoleHashKey F₁ F₂) (x y : BitString lHat × (F₁ × G_B)) :
    voleHash enc₁ enc₂ emb trunc key (x + y) =
      voleHash enc₁ enc₂ emb trunc key x + voleHash enc₁ enc₂ emb trunc key y := by
  unfold voleHash
  dsimp only [Prod.fst_add, Prod.snd_add]
  rw [voleHashCore_add]
  abel

/-- **VOLE correlation preservation through `VOLEHash`**: applying `voleHashCore` to a valid binary
`VOLECorrelation Bool lHat` preserves the linear IT-MAC check
`H(w) = (if delta then H(u) else 0) + H(v)`. -/
theorem voleHash_preserves_voleCorrelation
    {F₁ F₂ G_B : Type} [Field F₁] [Field F₂] [AddCommGroup G_B]
    {lHat w₁ w₂ : ℕ}
    (enc₁ : BitString w₁ ≃+ F₁) (enc₂ : BitString w₂ ≃+ F₂)
    (emb : F₂ →+ F₁) (trunc : F₁ →+ G_B)
    (key : VoleHashKey F₁ F₂) (c : VOLECorrelation Bool lHat) (hc : c.Valid) :
    voleHashCore enc₁ enc₂ emb trunc key c.w =
      (if c.delta then voleHashCore enc₁ enc₂ emb trunc key c.u else 0) +
        voleHashCore enc₁ enc₂ emb trunc key c.v := by
  cases hd : c.delta
  · have hw : c.w = c.v := funext fun i => by
      have hi := hc i
      rw [hd] at hi
      cases hu : c.u i <;> cases hv : c.v i <;> rw [hu, hv] at hi <;> exact hi
    rw [hw]
    simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
  · have hw : c.w = c.u + c.v := funext fun i => by
      have hi := hc i
      rw [hd] at hi
      simp only [Pi.add_apply]
      cases hu : c.u i <;> cases hv : c.v i <;> rw [hu, hv] at hi <;> exact hi
    rw [hw]
    simp only [↓reduceIte, voleHashCore_add]

/-! ### 3. Counting Lemmas and Exact Two-Branch AXU Bound -/

private theorem card_filter_mul_add_eq_one {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {a : F} (ha : a ≠ 0) (c d : F) :
    (Finset.univ.filter fun r : F => r * a + c = d).card = 1 := by
  have hset : (Finset.univ.filter fun r : F => r * a + c = d) = {(d - c) * a⁻¹} := by
    ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    refine ⟨fun h => ?_, fun h => by
      rw [h, mul_assoc, inv_mul_cancel₀ ha, mul_one, sub_add_cancel]⟩
    have h2 := congrArg (· * a⁻¹) (eq_sub_of_add_eq h)
    simpa only [mul_assoc, mul_inv_cancel₀ ha, mul_one] using h2
  rw [hset, Finset.card_singleton]

private theorem card_filter_trunc_eq_ker {F G_B : Type} [AddCommGroup F] [AddCommGroup G_B]
    [Fintype F] [DecidableEq G_B]
    (trunc : F →+ G_B) (hsurj : Function.Surjective trunc) (d : G_B) :
    (Finset.univ.filter fun x : F => trunc x = d).card =
      (Finset.univ.filter fun x : F => trunc x = 0).card := by
  obtain ⟨y, hy⟩ := hsurj d
  refine Finset.card_bij (fun x _ => x - y) ?_ (fun _ _ _ _ h => sub_left_injective h) ?_
  · intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    rw [map_sub, hx, hy, sub_self]
  · intro z hz; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
    exact ⟨z + y, by simp only [Finset.mem_filter, Finset.mem_univ, true_and, map_add, hz, hy,
      zero_add], add_sub_cancel_right z y⟩

private theorem card_filter_trunc_ker_mul {F G_B : Type} [AddCommGroup F] [AddCommGroup G_B]
    [Fintype F] [Fintype G_B] [DecidableEq G_B]
    (trunc : F →+ G_B) (hsurj : Function.Surjective trunc) :
    (Finset.univ.filter fun x : F => trunc x = 0).card * Fintype.card G_B = Fintype.card F := by
  have hpart := Finset.sum_card_fiberwise_eq_card_filter
    (s := (Finset.univ : Finset F)) (t := (Finset.univ : Finset G_B)) (g := fun x => trunc x)
  rw [Finset.filter_true_of_mem (fun _ _ => Finset.mem_univ _), Finset.card_univ] at hpart
  have hconst : ∑ g : G_B, (Finset.univ.filter fun x : F => trunc x = g).card =
      ∑ _g : G_B, (Finset.univ.filter fun x : F => trunc x = 0).card :=
    Finset.sum_congr rfl fun g _ => card_filter_trunc_eq_ker trunc hsurj g
  rw [hconst, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm] at hpart
  exact hpart

private theorem card_filter_trunc_mul_add_eq {F G_B : Type} [Field F] [AddCommGroup G_B]
    [Fintype F] [Fintype G_B] [DecidableEq G_B]
    (trunc : F →+ G_B) (hsurj : Function.Surjective trunc)
    {a : F} (ha : a ≠ 0) (c : F) (d : G_B) :
    (Finset.univ.filter fun r : F => trunc (r * a + c) = d).card * Fintype.card G_B =
      Fintype.card F := by
  have hbij : (Finset.univ.filter fun r : F => trunc (r * a + c) = d).card =
      (Finset.univ.filter fun x : F => trunc x = d).card := by
    refine Finset.card_bij (fun r _ => r * a + c)
      (fun r hr => by simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hr)
      (fun _ _ _ _ h => mul_right_cancel₀ ha (add_right_cancel h)) fun x hx => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    refine ⟨(x - c) * a⁻¹, ?_, by rw [mul_assoc, inv_mul_cancel₀ ha, mul_one, sub_add_cancel]⟩
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and, mul_assoc, inv_mul_cancel₀ ha,
      mul_one, sub_add_cancel] using hx
  rw [hbij, card_filter_trunc_eq_ker trunc hsurj d, card_filter_trunc_ker_mul trunc hsurj]

private theorem card_filter_linear_pair_left {F G_B : Type} [Field F] [AddCommGroup G_B]
    [Fintype F] [Fintype G_B] [DecidableEq F] [DecidableEq G_B]
    (trunc : F →+ G_B) (hsurj : Function.Surjective trunc)
    {a b : F} (ha : a ≠ 0) (d : F × G_B) :
    (Finset.univ.filter fun q : (F × F) × (F × F) =>
        let (p1, p2) := q
        p1.1 * a + p1.2 * b = d.1 ∧ trunc (p2.1 * a + p2.2 * b) = d.2).card *
        Fintype.card G_B =
      Fintype.card F ^ 3 := by
  have hprod :
      (Finset.univ.filter fun q : (F × F) × (F × F) =>
          let (p1, p2) := q
          p1.1 * a + p1.2 * b = d.1 ∧ trunc (p2.1 * a + p2.2 * b) = d.2) =
        (Finset.univ.filter fun p : F × F => p.1 * a + p.2 * b = d.1) ×ˢ
        (Finset.univ.filter fun p : F × F => trunc (p.1 * a + p.2 * b) = d.2) := by
    ext ⟨p1, p2⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product]
  have h1 : (Finset.univ.filter fun p : F × F => p.1 * a + p.2 * b = d.1).card =
      Fintype.card F := by
    rw [Finset.card_filter, Fintype.sum_prod_type_right]
    have hc := Finset.sum_congr (s₁ := (Finset.univ : Finset F)) rfl fun r1 _ =>
      (Finset.card_filter (s := Finset.univ) (p := fun r0 : F => r0 * a + r1 * b = d.1)).symm.trans
        (card_filter_mul_add_eq_one ha (r1 * b) d.1)
    rw [hc, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
  have h2 : (Finset.univ.filter fun p : F × F => trunc (p.1 * a + p.2 * b) = d.2).card *
        Fintype.card G_B = Fintype.card F ^ 2 := by
    rw [Finset.card_filter, Fintype.sum_prod_type_right, Finset.sum_mul]
    have hc := Finset.sum_congr (s₁ := (Finset.univ : Finset F)) rfl fun r3 _ =>
      (congrArg (· * Fintype.card G_B)
        (Finset.card_filter (s := Finset.univ)
          (p := fun r2 : F => trunc (r2 * a + r3 * b) = d.2)).symm).trans
        (card_filter_trunc_mul_add_eq trunc hsurj ha (r3 * b) d.2)
    rw [hc, Finset.sum_const, Finset.card_univ, smul_eq_mul, sq]
  rw [hprod, Finset.card_product, h1, mul_assoc, h2]; ring

private theorem card_filter_linear_pair_right {F G_B : Type} [Field F] [AddCommGroup G_B]
    [Fintype F] [Fintype G_B] [DecidableEq F] [DecidableEq G_B]
    (trunc : F →+ G_B) (hsurj : Function.Surjective trunc)
    {a b : F} (hb : b ≠ 0) (d : F × G_B) :
    (Finset.univ.filter fun q : (F × F) × (F × F) =>
        let (p1, p2) := q
        p1.1 * a + p1.2 * b = d.1 ∧ trunc (p2.1 * a + p2.2 * b) = d.2).card *
        Fintype.card G_B =
      Fintype.card F ^ 3 := by
  let swap : ((F × F) × (F × F)) ≃ ((F × F) × (F × F)) :=
    Equiv.prodCongr (Equiv.prodComm F F) (Equiv.prodComm F F)
  have hcard :
      (Finset.univ.filter fun q : (F × F) × (F × F) =>
          let (p1, p2) := q
          p1.1 * a + p1.2 * b = d.1 ∧ trunc (p2.1 * a + p2.2 * b) = d.2).card =
        (Finset.univ.filter fun q : (F × F) × (F × F) =>
          let (p1, p2) := q
          p1.1 * b + p1.2 * a = d.1 ∧ trunc (p2.1 * b + p2.2 * a) = d.2).card := by
    refine Finset.card_bij (fun q _ => swap q) ?_ (fun _ _ _ _ h => swap.injective h) ?_
    · intro ⟨⟨r0, r1⟩, ⟨r2, r3⟩⟩ hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, swap, Equiv.prodCongr_apply,
        Prod.map_apply, Equiv.prodComm_apply, Prod.swap_prod_mk] at hq ⊢
      exact ⟨(add_comm _ _).trans hq.1, by
        rw [add_comm]
        exact hq.2⟩
    · intro ⟨⟨r0, r1⟩, ⟨r2, r3⟩⟩ hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
      refine ⟨((r1, r0), (r3, r2)), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨(add_comm _ _).trans hq.1, by
        rw [add_comm]
        exact hq.2⟩
  rw [hcard]
  exact card_filter_linear_pair_left trunc hsurj hb d

private theorem card_roots_coeffPolyHash_le {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {n : ℕ} {v : Fin n → F} (hv : v ≠ 0) :
    (Finset.univ.filter fun s : F => coeffPolyHash s v = 0).card ≤ n - 1 := by
  have hu := isUniversalHash_coeffPolyHash (F := F) n v 0 hv
  have hcard_pos : (0 : ℝ≥0∞) < Fintype.card F := Nat.cast_pos.mpr Fintype.card_pos
  have hne_top : (Fintype.card F : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hset : {s : F | coeffPolyHash s v = coeffPolyHash s (0 : Fin n → F)} =
      {s : F | coeffPolyHash s v = 0} := by
    ext s
    simp only [Set.mem_ofPred_eq, coeffPolyHash_zero]
  have hmeas :
      (PMF.uniformOfFintype F).toOuterMeasure {s : F | coeffPolyHash s v = 0} =
        ((Finset.univ.filter fun s : F => coeffPolyHash s v = 0).card : ℝ≥0∞) /
          Fintype.card F := by
    rw [PMF.toOuterMeasure_uniformOfFintype, div_eq_mul_inv]
    rfl
  rw [hset, hmeas] at hu
  have hmul :
      ((Finset.univ.filter fun s : F => coeffPolyHash s v = 0).card : ℝ≥0∞) ≤
        ((n - 1 : ℕ) : ℝ≥0∞) := by
    have h1 := mul_le_mul_of_nonneg_right hu (by positivity : (0 : ℝ≥0∞) ≤ Fintype.card F)
    rw [ENNReal.div_mul_cancel hcard_pos.ne' hne_top,
      ENNReal.div_mul_cancel hcard_pos.ne' hne_top] at h1
    exact h1
  exact Nat.cast_le.mp hmul

private theorem card_filter_voleHashCore_eq_sum
    {F₁ F₂ G_B : Type} [Field F₁] [Field F₂] [AddCommGroup G_B]
    [Fintype F₁] [Fintype F₂] [DecidableEq F₁] [DecidableEq G_B]
    {lHat w₁ w₂ : ℕ}
    (enc₁ : BitString w₁ ≃+ F₁) (enc₂ : BitString w₂ ≃+ F₂)
    (emb : F₂ →+ F₁) (trunc : F₁ →+ G_B)
    (x y : BitString lHat) (d : F₁ × G_B) :
    let v1 : Fin (ceilDiv lHat w₁) → F₁ := fun i => enc₁ (splitBlocks lHat w₁ (x - y) i)
    let v2 : Fin (ceilDiv lHat w₂) → F₂ := fun j => enc₂ (splitBlocks lHat w₂ (x - y) j)
    (Finset.univ.filter fun k : VoleHashKey F₁ F₂ =>
        voleHashCore enc₁ enc₂ emb trunc k x - voleHashCore enc₁ enc₂ emb trunc k y = d).card =
      ∑ st : F₁ × F₂,
        (Finset.univ.filter fun q : (F₁ × F₁) × (F₁ × F₁) =>
          let (p1, p2) := q
          p1.1 * coeffPolyHash st.1 v1 + p1.2 * emb (coeffPolyHash st.2 v2) = d.1 ∧
          trunc (p2.1 * coeffPolyHash st.1 v1 + p2.2 * emb (coeffPolyHash st.2 v2)) =
            d.2).card := by
  intro v1 v2
  have hbij :
      (Finset.univ.filter fun k : VoleHashKey F₁ F₂ =>
          voleHashCore enc₁ enc₂ emb trunc k x - voleHashCore enc₁ enc₂ emb trunc k y = d).card =
        (Finset.univ.filter fun p : ((F₁ × F₁) × (F₁ × F₁)) × (F₁ × F₂) =>
          let ((p1, p2), st) := p
          p1.1 * coeffPolyHash st.1 v1 + p1.2 * emb (coeffPolyHash st.2 v2) = d.1 ∧
          trunc (p2.1 * coeffPolyHash st.1 v1 + p2.2 * emb (coeffPolyHash st.2 v2)) =
            d.2).card := by
    refine Finset.card_bij (fun k _ => voleHashKeyEquiv F₁ F₂ k) ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      rw [← voleHashCore_sub] at hk
      exact ⟨congrArg Prod.fst hk, congrArg Prod.snd hk⟩
    · intro k₁ _ k₂ _ h
      exact (voleHashKeyEquiv F₁ F₂).injective h
    · intro ⟨⟨⟨r0, r1⟩, ⟨r2, r3⟩⟩, ⟨s, t⟩⟩ hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      refine ⟨⟨r0, r1, r2, r3, s, t⟩, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← voleHashCore_sub]
      exact Prod.ext hp.1 hp.2
  rw [hbij, Finset.card_filter, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun st _ => ?_
  rw [Finset.card_filter]

private theorem card_filter_voleHashCore_fiber_le
    {F₁ F₂ G_B : Type} [Field F₁] [Field F₂] [AddCommGroup G_B]
    [Fintype F₁] [Fintype G_B] [DecidableEq F₁] [DecidableEq F₂] [DecidableEq G_B]
    (emb : F₂ →+ F₁) (hemb : Function.Injective emb)
    (trunc : F₁ →+ G_B) (hsurj : Function.Surjective trunc)
    (a : F₁) (b : F₂) (d : F₁ × G_B) :
    (Finset.univ.filter fun q : (F₁ × F₁) × (F₁ × F₁) =>
        let (p1, p2) := q
        p1.1 * a + p1.2 * emb b = d.1 ∧ trunc (p2.1 * a + p2.2 * emb b) = d.2).card *
        Fintype.card G_B ≤
      (if a = 0 ∧ b = 0 then Fintype.card F₁ ^ 4 * Fintype.card G_B else 0) +
        Fintype.card F₁ ^ 3 := by
  by_cases h0 : a = 0
  · by_cases h1 : b = 0
    · simp only [h0, h1, and_self, ↓reduceIte]
      have hle : (Finset.univ.filter fun q : (F₁ × F₁) × (F₁ × F₁) =>
          let (p1, p2) := q
          p1.1 * 0 + p1.2 * emb 0 = d.1 ∧ trunc (p2.1 * 0 + p2.2 * emb 0) = d.2).card ≤
          Fintype.card F₁ ^ 4 :=
        (Finset.card_filter_le _ _).trans
          (by simp only [Finset.card_univ, Fintype.card_prod]; exact le_of_eq (by ring))
      exact (Nat.mul_le_mul_right (Fintype.card G_B) hle).trans (Nat.le_add_right _ _)
    · simp only [h1, and_false, ↓reduceIte, zero_add]
      have hemb_ne : emb b ≠ 0 := fun hz => h1 (hemb (hz.trans (map_zero emb).symm))
      exact le_of_eq (card_filter_linear_pair_right trunc hsurj hemb_ne d)
  · simp only [h0, false_and, ↓reduceIte, zero_add]
    exact le_of_eq (card_filter_linear_pair_left trunc hsurj h0 d)

private theorem card_filter_voleHashCore_diff_mul_le
    {F₁ F₂ G_B : Type} [Field F₁] [Field F₂] [AddCommGroup G_B]
    [Fintype F₁] [Fintype F₂] [Fintype G_B] [DecidableEq F₁] [DecidableEq G_B]
    {lHat w₁ w₂ : ℕ} (hw₁ : 0 < w₁) (hw₂ : 0 < w₂)
    (enc₁ : BitString w₁ ≃+ F₁) (enc₂ : BitString w₂ ≃+ F₂)
    (emb : F₂ →+ F₁) (hemb : Function.Injective emb)
    (trunc : F₁ →+ G_B) (hsurj : Function.Surjective trunc)
    {x y : BitString lHat} (hxy : x ≠ y) (d : F₁ × G_B) :
    (Finset.univ.filter fun k : VoleHashKey F₁ F₂ =>
        voleHashCore enc₁ enc₂ emb trunc k x - voleHashCore enc₁ enc₂ emb trunc k y = d).card *
        Fintype.card G_B ≤
      (ceilDiv lHat w₁ - 1) * (ceilDiv lHat w₂ - 1) * (Fintype.card F₁ ^ 4 * Fintype.card G_B) +
        Fintype.card F₁ ^ 4 * Fintype.card F₂ := by
  classical
  let v1 : Fin (ceilDiv lHat w₁) → F₁ := fun i => enc₁ (splitBlocks lHat w₁ (x - y) i)
  let v2 : Fin (ceilDiv lHat w₂) → F₂ := fun j => enc₂ (splitBlocks lHat w₂ (x - y) j)
  have hΔ : x - y ≠ 0 := sub_ne_zero.mpr hxy
  have hv1 : v1 ≠ 0 := fun h0 => hΔ <| splitBlocks_injective hw₁ <| by
    rw [splitBlocks_zero]
    funext i
    exact enc₁.injective (by simpa only [v1, Pi.zero_apply, map_zero] using congrFun h0 i)
  have hv2 : v2 ≠ 0 := fun h0 => hΔ <| splitBlocks_injective hw₂ <| by
    rw [splitBlocks_zero]
    funext j
    exact enc₂.injective (by simpa only [v2, Pi.zero_apply, map_zero] using congrFun h0 j)
  rw [card_filter_voleHashCore_eq_sum enc₁ enc₂ emb trunc x y d, Finset.sum_mul]
  calc
    _ ≤ ∑ st : F₁ × F₂,
          ((if coeffPolyHash st.1 v1 = 0 ∧ coeffPolyHash st.2 v2 = 0 then
              Fintype.card F₁ ^ 4 * Fintype.card G_B else 0) + Fintype.card F₁ ^ 3) :=
      Finset.sum_le_sum fun st _ =>
        card_filter_voleHashCore_fiber_le emb hemb trunc hsurj
          (coeffPolyHash st.1 v1) (coeffPolyHash st.2 v2) d
    _ = (Finset.univ.filter fun st : F₁ × F₂ =>
          coeffPolyHash st.1 v1 = 0 ∧ coeffPolyHash st.2 v2 = 0).card *
            (Fintype.card F₁ ^ 4 * Fintype.card G_B) +
          Fintype.card F₁ ^ 4 * Fintype.card F₂ := by
      rw [Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
        Finset.sum_const, smul_eq_mul, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
        smul_eq_mul]
      congr 1
      ring
    _ ≤ _ := by
      have hprod :
          (Finset.univ.filter fun st : F₁ × F₂ =>
              coeffPolyHash st.1 v1 = 0 ∧ coeffPolyHash st.2 v2 = 0) =
            (Finset.univ.filter fun s : F₁ => coeffPolyHash s v1 = 0) ×ˢ
            (Finset.univ.filter fun t : F₂ => coeffPolyHash t v2 = 0) := by
        ext ⟨s, t⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product]
      have hbad :
          (Finset.univ.filter fun st : F₁ × F₂ =>
              coeffPolyHash st.1 v1 = 0 ∧ coeffPolyHash st.2 v2 = 0).card ≤
            (ceilDiv lHat w₁ - 1) * (ceilDiv lHat w₂ - 1) := by
        rw [hprod, Finset.card_product]
        exact Nat.mul_le_mul (card_roots_coeffPolyHash_le hv1) (card_roots_coeffPolyHash_le hv2)
      exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hbad) _

/-- **Exact two-branch AXU theorem for `voleHashCore`**:
for any finite fields `F₁, F₂`, additive group `G_B`, injective `emb : F₂ →+ F₁`, and surjective
`trunc : F₁ →+ G_B`, `voleHashCore` is
`((m₁ - 1) * (m₂ - 1)) / (|F₁| * |F₂|) + (|F₁| * |G_B|)⁻¹`-almost-Δ-universal (`AXU`). -/
theorem voleHashCore_isDeltaUniversalHash_exact
    {F₁ F₂ G_B : Type} [Field F₁] [Field F₂] [AddCommGroup G_B]
    [Fintype F₁] [Fintype F₂] [Fintype G_B]
    {lHat w₁ w₂ : ℕ} (hw₁ : 0 < w₁) (hw₂ : 0 < w₂)
    (enc₁ : BitString w₁ ≃+ F₁) (enc₂ : BitString w₂ ≃+ F₂)
    (emb : F₂ →+ F₁) (hemb : Function.Injective emb)
    (trunc : F₁ →+ G_B) (hsurj : Function.Surjective trunc) :
    IsDeltaUniversalHash (PMF.uniformOfFintype (VoleHashKey F₁ F₂))
      (voleHashCore (lHat := lHat) enc₁ enc₂ emb trunc)
      ((((ceilDiv lHat w₁ - 1) * (ceilDiv lHat w₂ - 1) : ℕ) : ℝ≥0∞) /
          ((Fintype.card F₁ : ℝ≥0∞) * (Fintype.card F₂ : ℝ≥0∞)) +
        ((Fintype.card F₁ : ℝ≥0∞) * (Fintype.card G_B : ℝ≥0∞))⁻¹) := by
  classical
  intro x y hxy d
  have hGpos : (0 : ℝ≥0∞) < Fintype.card G_B := Nat.cast_pos.mpr Fintype.card_pos
  have hF1pos : (0 : ℝ≥0∞) < Fintype.card F₁ := Nat.cast_pos.mpr Fintype.card_pos
  have hF2pos : (0 : ℝ≥0∞) < Fintype.card F₂ := Nat.cast_pos.mpr Fintype.card_pos
  have hGne : (Fintype.card G_B : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hF1ne : (Fintype.card F₁ : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hcnt := card_filter_voleHashCore_diff_mul_le hw₁ hw₂ enc₁ enc₂ emb hemb trunc hsurj hxy d
  have hcnt_e :
      ((Finset.univ.filter fun k : VoleHashKey F₁ F₂ =>
          voleHashCore enc₁ enc₂ emb trunc k x - voleHashCore enc₁ enc₂ emb trunc k y = d).card :
          ℝ≥0∞) * (Fintype.card G_B : ℝ≥0∞) ≤
        ((((ceilDiv lHat w₁ - 1) * (ceilDiv lHat w₂ - 1) : ℕ) : ℝ≥0∞) *
            ((Fintype.card F₁ : ℝ≥0∞) ^ 4 * (Fintype.card G_B : ℝ≥0∞))) +
          (Fintype.card F₁ : ℝ≥0∞) ^ 4 * (Fintype.card F₂ : ℝ≥0∞) := by
    exact_mod_cast hcnt
  rw [PMF.toOuterMeasure_uniformOfFintype, ← div_eq_mul_inv]
  refine (ENNReal.div_le_iff_le_mul (Or.inl (Nat.cast_pos.mpr Fintype.card_pos).ne')
    (Or.inl (ENNReal.natCast_ne_top _))).mpr ?_
  have hmulG :
      ((Finset.univ.filter fun k : VoleHashKey F₁ F₂ =>
          voleHashCore enc₁ enc₂ emb trunc k x - voleHashCore enc₁ enc₂ emb trunc k y = d).card :
          ℝ≥0∞) * (Fintype.card G_B : ℝ≥0∞) ≤
        ((((ceilDiv lHat w₁ - 1) * (ceilDiv lHat w₂ - 1) : ℕ) : ℝ≥0∞) /
            ((Fintype.card F₁ : ℝ≥0∞) * (Fintype.card F₂ : ℝ≥0∞)) +
          ((Fintype.card F₁ : ℝ≥0∞) * (Fintype.card G_B : ℝ≥0∞))⁻¹) *
          (Fintype.card (VoleHashKey F₁ F₂) : ℝ≥0∞) * (Fintype.card G_B : ℝ≥0∞) := by
    refine hcnt_e.trans_eq ?_
    have hkc : (Fintype.card (VoleHashKey F₁ F₂) : ℝ≥0∞) =
        (Fintype.card F₁ : ℝ≥0∞) ^ 5 * (Fintype.card F₂ : ℝ≥0∞) := by
      rw [card_voleHashKey]; push_cast; rfl
    rw [hkc, add_mul, add_mul]
    congr 1
    · have h1 : (Fintype.card F₁ : ℝ≥0∞) ^ 5 * (Fintype.card F₂ : ℝ≥0∞) =
          ((Fintype.card F₁ : ℝ≥0∞) * (Fintype.card F₂ : ℝ≥0∞)) *
            (Fintype.card F₁ : ℝ≥0∞) ^ 4 := by ring
      rw [h1, ← mul_assoc, ← mul_assoc, ENNReal.div_mul_cancel
        (ENNReal.mul_pos hF1pos.ne' hF2pos.ne').ne'
        (ENNReal.mul_ne_top hF1ne (ENNReal.natCast_ne_top _))]
    · have h2 : (Fintype.card F₁ : ℝ≥0∞) ^ 5 * (Fintype.card F₂ : ℝ≥0∞) *
          (Fintype.card G_B : ℝ≥0∞) =
          ((Fintype.card F₁ : ℝ≥0∞) * (Fintype.card G_B : ℝ≥0∞)) *
            ((Fintype.card F₁ : ℝ≥0∞) ^ 4 * (Fintype.card F₂ : ℝ≥0∞)) := by ring
      rw [mul_assoc, h2, ← mul_assoc, ENNReal.inv_mul_cancel
        (ENNReal.mul_pos hF1pos.ne' hGpos.ne').ne' (ENNReal.mul_ne_top hF1ne hGne), one_mul]
  have hfin := mul_le_mul_of_nonneg_right hmulG
    (by positivity : (0 : ℝ≥0∞) ≤ (Fintype.card G_B : ℝ≥0∞)⁻¹)
  rw [mul_assoc, ENNReal.mul_inv_cancel hGpos.ne' hGne, mul_one,
    mul_assoc, ENNReal.mul_inv_cancel hGpos.ne' hGne, mul_one] at hfin
  exact hfin

/-- **Single-block exact AXU bound**: when `1 ≤ lHat ≤ secBits` (so `ceilDiv lHat secBits = 1`),
the polynomial root-collision term vanishes completely and `voleHashCore` achieves the exact
additive AXU bound `(2 ^ (secBits + tailB))⁻¹`. -/
theorem voleHashCore_isDeltaUniversalHash_singleBlock
    {F₁ F₂ G_B : Type} [Field F₁] [Field F₂] [AddCommGroup G_B]
    [Fintype F₁] [Fintype F₂] [Fintype G_B]
    {secBits tailB lHat w₂ : ℕ} (h1 : 1 ≤ lHat) (hle : lHat ≤ secBits) (hw₂ : 0 < w₂)
    (hcard₁ : Fintype.card F₁ = 2 ^ secBits) (hcardB : Fintype.card G_B = 2 ^ tailB)
    (enc₁ : BitString secBits ≃+ F₁) (enc₂ : BitString w₂ ≃+ F₂)
    (emb : F₂ →+ F₁) (hemb : Function.Injective emb)
    (trunc : F₁ →+ G_B) (hsurj : Function.Surjective trunc) :
    IsDeltaUniversalHash (PMF.uniformOfFintype (VoleHashKey F₁ F₂))
      (voleHashCore (lHat := lHat) enc₁ enc₂ emb trunc)
      (((2 : ℝ≥0∞) ^ (secBits + tailB))⁻¹) := by
  have hpos : 0 < secBits := lt_of_lt_of_le (by omega) hle
  have hbase := voleHashCore_isDeltaUniversalHash_exact (lHat := lHat) hpos hw₂
    enc₁ enc₂ emb hemb trunc hsurj
  have hceil : ceilDiv lHat secBits = 1 := ceilDiv_eq_one_of_le h1 hle
  rw [hceil, Nat.sub_self, zero_mul, Nat.cast_zero, ENNReal.zero_div, zero_add,
    hcard₁, hcardB, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, ← pow_add] at hbase
  exact hbase

private theorem voleHash_rootTerm_le_two_pow_sub51 {p : VoleHashParams} (hp : p.Valid) :
    ((((ceilDiv p.lHat p.lambdaBits - 1) * (ceilDiv p.lHat p.subFieldBits - 1) : ℕ) : ℝ≥0∞) /
        (((2 : ℝ≥0∞) ^ p.lambdaBits) * ((2 : ℝ≥0∞) ^ p.subFieldBits))) ≤
      ((2 : ℝ≥0∞) ^ (p.lambdaBits + 51))⁻¹ := by
  rcases hp with ⟨hsec, h64, _, _, hlmax⟩
  have hsecpos : 0 < p.lambdaBits := by omega
  have h2pos : 0 < p.subFieldBits := by omega
  have hm1_le : ceilDiv p.lHat p.lambdaBits ≤ 64 :=
    ceilDiv_le_of_le_mul hsecpos <|
      (show p.lHat ≤ 64 * 128 by
        unfold maxVoleHashBits at hlmax
        omega).trans (Nat.mul_le_mul_left 64 hsec)
  have hm2_le : ceilDiv p.lHat p.subFieldBits ≤ 128 :=
    ceilDiv_le_of_le_mul h2pos (by
      rw [h64]
      unfold maxVoleHashBits at hlmax
      omega)
  have hprod_le : (ceilDiv p.lHat p.lambdaBits - 1) * (ceilDiv p.lHat p.subFieldBits - 1) ≤
      2 ^ 13 := by
    have h1 : ceilDiv p.lHat p.lambdaBits - 1 ≤ 63 := by omega
    have h2 : ceilDiv p.lHat p.subFieldBits - 1 ≤ 127 := by omega
    have h3 := Nat.mul_le_mul h1 h2
    omega
  rw [h64, ← pow_add]
  have hnum :
      (((ceilDiv p.lHat p.lambdaBits - 1) * (ceilDiv p.lHat 64 - 1) : ℕ) : ℝ≥0∞) ≤
        (2 : ℝ≥0∞) ^ 13 := by
    rw [← h64]
    exact_mod_cast hprod_le
  refine (ENNReal.div_le_div_right hnum _).trans ?_
  have hpow : (2 : ℝ≥0∞) ^ (p.lambdaBits + 64) =
      (2 : ℝ≥0∞) ^ 13 * (2 : ℝ≥0∞) ^ (p.lambdaBits + 51) := by
    rw [← pow_add]
    congr 1
    omega
  have htop : (2 : ℝ≥0∞) ^ 13 ≠ ⊤ := by
    simp only [ne_eq, ENNReal.pow_eq_top_iff, ENNReal.ofNat_ne_top, false_and, not_false_eq_true]
  rw [hpow, div_eq_mul_inv, ENNReal.mul_inv (Or.inl (by positivity)) (Or.inl htop),
    ← mul_assoc, ENNReal.mul_inv_cancel (by positivity) htop, one_mul]

/-- **FAEST v2.0 bounded-width AXU theorem (`lHat ≤ 2 ^ 13`)**:
under `p.Valid` (`1 ≤ lHat ≤ 8192`, `128 ≤ λ`, `subFieldBits = 64`, `B ≤ 50`),
`voleHashCore` satisfies BOTH:
1. the FAEST v2.0 spec bound `(2 ^ (λ + B))⁻¹ + (2 ^ (λ + 51))⁻¹`;
2. the scaled AXU bound `⌈lHat / λ⌉ * (2 ^ (λ + B))⁻¹`. -/
theorem voleHashCore_isDeltaUniversalHash_scaled
    {F₁ F₂ G_B : Type} [Field F₁] [Field F₂] [AddCommGroup G_B]
    [Fintype F₁] [Fintype F₂] [Fintype G_B]
    {p : VoleHashParams} (hp : p.Valid)
    (hcard₁ : Fintype.card F₁ = 2 ^ p.lambdaBits)
    (hcard₂ : Fintype.card F₂ = 2 ^ p.subFieldBits)
    (hcardB : Fintype.card G_B = 2 ^ p.tailBitsB)
    (enc₁ : BitString p.lambdaBits ≃+ F₁) (enc₂ : BitString p.subFieldBits ≃+ F₂)
    (emb : F₂ →+ F₁) (hemb : Function.Injective emb)
    (trunc : F₁ →+ G_B) (hsurj : Function.Surjective trunc) :
    IsDeltaUniversalHash (PMF.uniformOfFintype (VoleHashKey F₁ F₂))
      (voleHashCore (lHat := p.lHat) enc₁ enc₂ emb trunc)
      (((2 : ℝ≥0∞) ^ (p.lambdaBits + p.tailBitsB))⁻¹ + ((2 : ℝ≥0∞) ^ (p.lambdaBits + 51))⁻¹) ∧
    IsDeltaUniversalHash (PMF.uniformOfFintype (VoleHashKey F₁ F₂))
      (voleHashCore (lHat := p.lHat) enc₁ enc₂ emb trunc)
      ((ceilDiv p.lHat p.lambdaBits : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ (p.lambdaBits + p.tailBitsB))⁻¹) := by
  have hterm := voleHash_rootTerm_le_two_pow_sub51 hp
  rcases hp with ⟨hsec, h64, hB, hl1, _⟩
  have hsecpos : 0 < p.lambdaBits := by omega
  have h2pos : 0 < p.subFieldBits := by omega
  have hbase := voleHashCore_isDeltaUniversalHash_exact (lHat := p.lHat) hsecpos h2pos
    enc₁ enc₂ emb hemb trunc hsurj
  have hspec :
      IsDeltaUniversalHash (PMF.uniformOfFintype (VoleHashKey F₁ F₂))
        (voleHashCore (lHat := p.lHat) enc₁ enc₂ emb trunc)
        (((2 : ℝ≥0∞) ^ (p.lambdaBits + p.tailBitsB))⁻¹ +
          ((2 : ℝ≥0∞) ^ (p.lambdaBits + 51))⁻¹) := by
    intro x y hxy d
    refine (hbase x y hxy d).trans ?_
    rw [hcard₁, hcard₂, hcardB, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat,
      add_comm]
    refine add_le_add ?_ hterm
    rw [← pow_add]
  refine ⟨hspec, ?_⟩
  by_cases hsingle : p.lHat ≤ p.lambdaBits
  · have h1 := voleHashCore_isDeltaUniversalHash_singleBlock hl1 hsingle h2pos hcard₁ hcardB
      enc₁ enc₂ emb hemb trunc hsurj
    rw [ceilDiv_eq_one_of_le hl1 hsingle, Nat.cast_one, one_mul]
    exact h1
  · have hm_ge2 : 2 ≤ ceilDiv p.lHat p.lambdaBits := by
      unfold ceilDiv
      have hgt : p.lambdaBits < p.lHat := Nat.lt_of_not_ge hsingle
      exact (Nat.le_div_iff_mul_le hsecpos).mpr (by omega)
    intro x y hxy d
    refine (hspec x y hxy d).trans ?_
    have hinv_le : ((2 : ℝ≥0∞) ^ (p.lambdaBits + 51))⁻¹ ≤
        ((2 : ℝ≥0∞) ^ (p.lambdaBits + p.tailBitsB))⁻¹ :=
      ENNReal.inv_le_inv.mpr (pow_le_pow_right₀ (by norm_num) (by omega))
    have htwo :
        ((2 : ℝ≥0∞) ^ (p.lambdaBits + p.tailBitsB))⁻¹ +
            ((2 : ℝ≥0∞) ^ (p.lambdaBits + 51))⁻¹ ≤
          (2 : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ (p.lambdaBits + p.tailBitsB))⁻¹ := by
      rw [two_mul]
      exact add_le_add le_rfl hinv_le
    refine htwo.trans ?_
    have hm_cast : (2 : ℝ≥0∞) ≤ (ceilDiv p.lHat p.lambdaBits : ℝ≥0∞) := by exact_mod_cast hm_ge2
    exact mul_le_mul_of_nonneg_right hm_cast zero_le

/-- **Full `voleHash` universality from `voleHashCore` AXU**: adding the `(λ + B)`-bit blinding
tail `x₁` lifts any `ε`-AXU `voleHashCore` to an `ε`-universal hash on
`BitString lHat × (F₁ × G_B)`. -/
theorem voleHash_isUniversalHash_of_axu
    {F₁ F₂ G_B : Type} [Field F₁] [Field F₂] [AddCommGroup G_B]
    [Fintype F₁] [Fintype F₂]
    {lHat w₁ w₂ : ℕ}
    (enc₁ : BitString w₁ ≃+ F₁) (enc₂ : BitString w₂ ≃+ F₂)
    (emb : F₂ →+ F₁) (trunc : F₁ →+ G_B) {ε : ℝ≥0∞}
    (haxu : IsDeltaUniversalHash (PMF.uniformOfFintype (VoleHashKey F₁ F₂))
      (voleHashCore (lHat := lHat) enc₁ enc₂ emb trunc) ε) :
    IsUniversalHash (PMF.uniformOfFintype (VoleHashKey F₁ F₂))
      (voleHash (lHat := lHat) enc₁ enc₂ emb trunc) ε := by
  intro x y hxy
  by_cases hx1 : x.1 = y.1
  · have hx2 : x.2 ≠ y.2 := fun h2 => hxy (Prod.ext hx1 h2)
    have hempty : {k : VoleHashKey F₁ F₂ |
        voleHash enc₁ enc₂ emb trunc k x = voleHash enc₁ enc₂ emb trunc k y} = ∅ := by
      ext k
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, voleHash, hx1]
      exact fun h => hx2 (add_left_cancel h)
    rw [hempty, PMF.toOuterMeasure_apply]
    simp only [Set.indicator_empty, tsum_zero, zero_le]
  · have heq : {k : VoleHashKey F₁ F₂ |
        voleHash enc₁ enc₂ emb trunc k x = voleHash enc₁ enc₂ emb trunc k y} =
        {k : VoleHashKey F₁ F₂ |
          voleHashCore enc₁ enc₂ emb trunc k x.1 - voleHashCore enc₁ enc₂ emb trunc k y.1 =
            y.2 - x.2} := by
      ext k
      simp only [Set.mem_ofPred_eq, voleHash]
      exact ⟨fun h => sub_eq_sub_iff_add_eq_add.mpr (by
          rw [add_comm y.2]
          simpa only [add_comm] using h),
        fun h => by simpa only [add_comm] using sub_eq_sub_iff_add_eq_add.mp h⟩
    rw [heq]
    exact haxu x.1 y.1 hx1 (y.2 - x.2)

/-- **Scaled universality of full `voleHash` under `p.Valid` (`lHat ≤ 2 ^ 13`)**. -/
theorem voleHash_isUniversalHash_scaled
    {F₁ F₂ G_B : Type} [Field F₁] [Field F₂] [AddCommGroup G_B]
    [Fintype F₁] [Fintype F₂] [Fintype G_B]
    {p : VoleHashParams} (hp : p.Valid)
    (hcard₁ : Fintype.card F₁ = 2 ^ p.lambdaBits)
    (hcard₂ : Fintype.card F₂ = 2 ^ p.subFieldBits)
    (hcardB : Fintype.card G_B = 2 ^ p.tailBitsB)
    (enc₁ : BitString p.lambdaBits ≃+ F₁) (enc₂ : BitString p.subFieldBits ≃+ F₂)
    (emb : F₂ →+ F₁) (hemb : Function.Injective emb)
    (trunc : F₁ →+ G_B) (hsurj : Function.Surjective trunc) :
    IsUniversalHash (PMF.uniformOfFintype (VoleHashKey F₁ F₂))
      (voleHash (lHat := p.lHat) enc₁ enc₂ emb trunc)
      ((ceilDiv p.lHat p.lambdaBits : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ (p.lambdaBits + p.tailBitsB))⁻¹) :=
  voleHash_isUniversalHash_of_axu enc₁ enc₂ emb trunc
    (voleHashCore_isDeltaUniversalHash_scaled hp hcard₁ hcard₂ hcardB enc₁ enc₂ emb hemb trunc
      hsurj).2

private theorem card_pairs_lt_fin (τ : ℕ) :
    (Finset.univ.filter fun p : Fin τ × Fin τ => p.1 < p.2).card = τ.choose 2 := by
  have hbij : (Finset.univ.filter fun p : Fin τ × Fin τ => p.1 < p.2).card =
      (Finset.univ.powersetCard 2 : Finset (Finset (Fin τ))).card := by
    refine Finset.card_bij (fun p _ => ({p.1, p.2} : Finset (Fin τ)))
      (fun p hp => Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, Finset.card_pair (ne_of_lt (Finset.mem_filter.mp hp).2)⟩) ?_ ?_
    · intro p₁ hp₁ p₂ hp₂ heq
      have hlt₁ := (Finset.mem_filter.mp hp₁).2; have hlt₂ := (Finset.mem_filter.mp hp₂).2
      have h1 : p₁.1 ∈ ({p₂.1, p₂.2} : Finset (Fin τ)) := heq ▸ Finset.mem_insert_self _ _
      have h2 : p₁.2 ∈ ({p₂.1, p₂.2} : Finset (Fin τ)) :=
        heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
      rcases h1 with h1a | h1b <;> rcases h2 with h2a | h2b
      · exact False.elim (ne_of_lt hlt₁ (h1a.trans h2a.symm))
      · exact Prod.ext h1a h2b
      · exact False.elim (lt_asymm hlt₁ (by rw [h1b, h2a]; exact hlt₂))
      · exact False.elim (ne_of_lt hlt₁ (h1b.trans h2b.symm))
    · intro s hs
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hs).2
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩
      · exact ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, Finset.pair_comm b a⟩
  rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- **Pairwise `τ`-repetition VOLE consistency union bound**:
if `H` is `ε_v`-universal over seed distribution `μ`, then for any `τ` inputs `u : Fin τ → X`,
the probability that *any* distinct pair `(i < j)` with `u i ≠ u j` collides under `H` is at most
`(τ.choose 2) * ε_v`. -/
theorem voleHash_tauPairwise_consistency_le {ι X Y : Type} {μ : PMF ι} {H : ι → X → Y}
    {ε : ℝ≥0∞} (hU : IsUniversalHash μ H ε) {τ : ℕ} (u : Fin τ → X) :
    μ.toOuterMeasure {k | ∃ i j : Fin τ, i < j ∧ u i ≠ u j ∧ H k (u i) = H k (u j)} ≤
      (τ.choose 2 : ℝ≥0∞) * ε := by
  let pairs : Finset (Fin τ × Fin τ) := Finset.univ.filter fun p : Fin τ × Fin τ => p.1 < p.2
  have hcov : {k | ∃ i j : Fin τ, i < j ∧ u i ≠ u j ∧ H k (u i) = H k (u j)} ⊆
      ⋃ p ∈ pairs, {k | u p.1 ≠ u p.2 ∧ H k (u p.1) = H k (u p.2)} := by
    rintro k ⟨i, j, hij, hne, heq⟩
    exact Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ (i, j), hij⟩) ⟨hne, heq⟩
  refine (MeasureTheory.measure_mono hcov).trans
    ((MeasureTheory.measure_biUnion_finset_le pairs _).trans ?_)
  calc
    ∑ p ∈ pairs, μ.toOuterMeasure {k | u p.1 ≠ u p.2 ∧ H k (u p.1) = H k (u p.2)}
        ≤ ∑ _p ∈ pairs, ε := Finset.sum_le_sum fun p _ => by
          by_cases hne : u p.1 = u p.2
          · have hempty : {k : ι | u p.1 ≠ u p.2 ∧ H k (u p.1) = H k (u p.2)} = ∅ := by
              ext k; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, hne, ne_eq,
                not_true_eq_false, false_and]
            rw [hempty, PMF.toOuterMeasure_apply]
            simp only [Set.indicator_empty, tsum_zero, zero_le]
          · exact (MeasureTheory.measure_mono
              (s := {k : ι | u p.1 ≠ u p.2 ∧ H k (u p.1) = H k (u p.2)})
              (t := {k : ι | H k (u p.1) = H k (u p.2)}) (fun _ hk => hk.2)).trans
              (hU (u p.1) (u p.2) hne)
    _ = (τ.choose 2 : ℝ≥0∞) * ε := by rw [Finset.sum_const, card_pairs_lt_fin, nsmul_eq_mul]

/-! ### 4. Streaming `ZKHash` and Extension-Field `LeafHash` -/

/-- Streaming Horner step of FAEST v2.0 `ZKHash`: `(h0, h1) ↦ (h0 * s + v, h1 * emb(t) + v)`. -/
@[expose] def zkHashStep {F₁ F₂ : Type} [Field F₁] (emb : F₂ → F₁) (s : F₁) (t : F₂)
    (acc : F₁ × F₁) (v : F₁) : F₁ × F₁ :=
  (acc.1 * s + v, acc.2 * emb t + v)

/-- Streaming `ZKHash` evaluation over `n` field elements plus finalization `(r0, r1, x1)`. -/
@[expose] def zkHashEval {F₁ F₂ : Type} [Field F₁] (emb : F₂ → F₁)
    (r0 r1 s : F₁) (t : F₂) {n : ℕ} (vs : Fin n → F₁) (x1 : F₁) : F₁ :=
  let acc := Fin.foldl n (fun st i => zkHashStep emb s t st (vs i)) (0, 0)
  r0 * acc.1 + r1 * acc.2 + x1

/-- `zkHashEval` agrees identically with the closed-form two-branch `coeffPolyHash` formula. -/
theorem zkHashEval_eq_coeffPolyHash {F₁ F₂ : Type} [Field F₁] (emb : F₂ → F₁)
    (r0 r1 s : F₁) (t : F₂) {n : ℕ} (vs : Fin n → F₁) (x1 : F₁) :
    zkHashEval emb r0 r1 s t vs x1 =
      r0 * coeffPolyHash s vs + r1 * coeffPolyHash (emb t) vs + x1 := by
  have hfold : ∀ (m : ℕ) (a b : F₁) (w : Fin m → F₁),
      Fin.foldl m (fun st i => zkHashStep emb s t st (w i)) (a, b) =
        (Fin.foldl m (fun x i => x * s + w i) a, Fin.foldl m (fun y i => y * emb t + w i) b) := by
    intro m
    induction m with
    | zero =>
      intro a b w
      rfl
    | succ m ih =>
      intro a b w
      rw [Fin.foldl_succ, Fin.foldl_succ, Fin.foldl_succ]
      exact ih (a * s + w 0) (b * emb t + w 0) (fun i => w i.succ)
  unfold zkHashEval coeffPolyHash
  rw [hfold n 0 0 vs]

/-- FAEST v2.0 `LeafHash`: `u * emb(x0) + x1` over extension field `E` (e.g. `GF(2^{3λ})`). -/
@[expose] def leafHash {F E : Type} [AddCommGroup F] [Field E] (emb : F →+ E)
    (u : E) (x : F × E) : E := u * emb x.1 + x.2

/-- **`LeafHash` is `|E|⁻¹`-universal** (`2 ^ (-3λ)` for `E = GF(2^{3λ})`) for injective `emb`. -/
theorem leafHash_isUniversalHash {F E : Type} [AddCommGroup F] [Field E] [Fintype E]
    (emb : F →+ E) (hemb : Function.Injective emb) :
    IsUniversalHash (PMF.uniformOfFintype E) (leafHash emb) ((Fintype.card E : ℝ≥0∞)⁻¹) := by
  classical
  have hcard : IsUniversalHash (PMF.uniformOfFintype E) (leafHash emb)
      (((1 : ℕ) : ℝ≥0∞) / Fintype.card E) := by
    refine IsUniversalHash.of_card_le fun x y hxy => ?_
    by_cases hx1 : x.1 = y.1
    · have hx2 : x.2 ≠ y.2 := fun h2 => hxy (Prod.ext hx1 h2)
      have hempty : (Finset.univ.filter fun u : E => leafHash emb u x = leafHash emb u y) = ∅ := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, leafHash, hx1]
        exact fun h => hx2 (add_left_cancel h)
      rw [hempty, Finset.card_empty]
      exact Nat.zero_le 1
    · have ha : emb (x.1 - y.1) ≠ 0 := fun h0 =>
        hx1 (sub_eq_zero.mp (hemb (h0.trans (map_zero emb).symm)))
      have hrew : (Finset.univ.filter fun u : E => leafHash emb u x = leafHash emb u y) =
          Finset.univ.filter fun u : E => u * emb (x.1 - y.1) + (x.2 - y.2) = 0 :=
        Finset.filter_congr fun u _ => by
          simp only [leafHash, map_sub]
          constructor <;> intro h <;> linear_combination h
      rw [hrew, card_filter_mul_add_eq_one ha (x.2 - y.2) 0]
  simpa only [Nat.cast_one, one_div] using hcard

end Cslib.Crypto.FAEST
