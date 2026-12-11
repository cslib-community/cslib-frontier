/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.FAEST.VoleHash
public import CslibFrontier.Foundations.FieldTheory.Finite.BinaryField
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Extended `VOLEHash` / `ZKHash` Universality and Concrete `BinaryField 128` Instantiation

Complements `CslibFrontier/Crypto/Protocols/FAEST/VoleHash.lean` with:
1. Full-input `(x₀, x₁)` binary VOLE correlation preservation through `voleHash`.
2. Keyed two-branch universality of `ZKHash` (`((n - 1)^2) / (|F₁| * |F₂|) + |F₁|⁻¹`).
3. Concrete `faest128sVoleHashParams` instantiation over `Cslib.BinaryField 128` (identified with
   `𝔽₂[X] / (X^128 + X^7 + X^2 + X + 1)` in
   `CslibFrontier/Foundations/FieldTheory/Finite/GF2Pow128.lean`) and `Cslib.BinaryField 64`,
   reusing `BinaryField.equivBits` and `BinaryField.card`, backed by inline `private example`
   non-vacuity witnesses (`0 < collisionProb ≤ RHS < 1`).

## Main definitions

* `Cslib.Crypto.FAEST.voleCorrFst`, `Cslib.Crypto.FAEST.voleCorrSnd`: prefix/suffix slices of a
  binary `VOLECorrelation`.
* `Cslib.Crypto.FAEST.ZkHashKey`, `Cslib.Crypto.FAEST.zkHashKeyEquiv`,
  `Cslib.Crypto.FAEST.zkHashCore`, `Cslib.Crypto.FAEST.zkHashEvalKeyed`: keyed two-branch `ZKHash`
  interface.
* `Cslib.Crypto.FAEST.faest128sEnc1`, `Cslib.Crypto.FAEST.faest128sEnc2`,
  `Cslib.Crypto.FAEST.faest128sEmb`, `Cslib.Crypto.FAEST.faest128sTrunc`: concrete
  `BinaryField 128` / `BinaryField 64` / `BitString 16` homomorphisms for `faest128sVoleHashParams`.

## Main results

* `Cslib.Crypto.FAEST.voleHash_full_preserves_voleCorrelation`,
  `Cslib.Crypto.FAEST.voleHash_bitCorrelation_preserves_vole`: full `(x₀, x₁)` correlation
  invariance.
* `Cslib.Crypto.FAEST.zkHashCore_isDeltaUniversalHash_exact`,
  `Cslib.Crypto.FAEST.zkHashEval_isUniversalHash`: exact two-branch `ZKHash` universality bound.
* `Cslib.Crypto.FAEST.faest128s_voleHash_isUniversalHash`,
  `Cslib.Crypto.FAEST.faest128s_zkHash_isUniversalHash`: concrete FAEST-128s `VOLEHash`
  (`14 * 2 ^ (-144)`) and `ZKHash` (`(n - 1)^2 / 2^192 + 2^(-128)`) universality theorems over
  `BinaryField 128` and `BinaryField 64`.

## References

* [C. Baum et al., *FAEST v2: Algorithm Specifications*][BaumEtAl2025FAEST] (locator not verified).
* `CslibFrontier/Crypto/Protocols/FAEST/VoleHash.lean`,
  `CslibFrontier/Foundations/FieldTheory/Finite/BinaryField.lean`, and
  `CslibFrontier/Foundations/FieldTheory/Finite/GF2Pow128.lean`.
-/

public section

namespace Cslib.Crypto.FAEST

open Finset Cslib Cslib.Probability Cslib.Crypto.Protocols.VOLE
open scoped ENNReal

/-! ### 1. Finite Non-Vacuity Witnesses (`ZMod 2`) -/

private def bitStringOneEquivZMod2 : BitString 1 ≃+ ZMod 2 where
  toFun s := if s 0 then 1 else 0
  invFun z _ := decide (z = 1)
  left_inv s := by
    funext i
    have hi : i = 0 := Fin.ext (Nat.lt_one_iff.mp i.isLt)
    subst hi
    dsimp only
    cases s 0 <;> decide
  right_inv z := by fin_cases z <;> rfl
  map_add' s t := by
    change (if (s 0 != t 0) then (1 : ZMod 2) else 0) =
      (if s 0 then 1 else 0) + (if t 0 then 1 else 0)
    cases s 0 <;> cases t 0 <;> decide

-- Non-vacuous finite witness (single-block `lHat = 1 ≤ λ = 1`, `B = 1`): exact bound `1 / 4`.
private example :
    IsDeltaUniversalHash (PMF.uniformOfFintype (VoleHashKey (ZMod 2) (ZMod 2)))
      (voleHashCore (lHat := 1) bitStringOneEquivZMod2 bitStringOneEquivZMod2
        (AddMonoidHom.id (ZMod 2)) (AddMonoidHom.id (ZMod 2)))
      (((2 : ℝ≥0∞) ^ (1 + 1))⁻¹) :=
  voleHashCore_isDeltaUniversalHash_singleBlock (secBits := 1) (tailB := 1) (lHat := 1) (w₂ := 1)
    le_rfl le_rfl (by omega) (by decide) (by decide) bitStringOneEquivZMod2 bitStringOneEquivZMod2
    (AddMonoidHom.id (ZMod 2)) Function.injective_id
    (AddMonoidHom.id (ZMod 2)) Function.surjective_id

-- Non-vacuous finite witness (two-block `lHat = 2`, `λ = 1`, `B = 1`): exact bound `1 / 2` and
-- explicit separation of distinct 2-bit messages.
private example :
    IsDeltaUniversalHash (PMF.uniformOfFintype (VoleHashKey (ZMod 2) (ZMod 2)))
      (voleHashCore (lHat := 2) bitStringOneEquivZMod2 bitStringOneEquivZMod2
        (AddMonoidHom.id (ZMod 2)) (AddMonoidHom.id (ZMod 2)))
      ((ceilDiv 2 1 : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ (1 + 1))⁻¹) ∧
    ∃ x y : BitString 2, x ≠ y ∧ ∃ k : VoleHashKey (ZMod 2) (ZMod 2),
      voleHashCore (lHat := 2) bitStringOneEquivZMod2 bitStringOneEquivZMod2
        (AddMonoidHom.id (ZMod 2)) (AddMonoidHom.id (ZMod 2)) k x ≠
      voleHashCore (lHat := 2) bitStringOneEquivZMod2 bitStringOneEquivZMod2
        (AddMonoidHom.id (ZMod 2)) (AddMonoidHom.id (ZMod 2)) k y := by
  constructor
  · have h := voleHashCore_isDeltaUniversalHash_exact (lHat := 2) (w₁ := 1) (w₂ := 1)
      (by omega) (by omega) bitStringOneEquivZMod2 bitStringOneEquivZMod2
      (AddMonoidHom.id (ZMod 2)) Function.injective_id
      (AddMonoidHom.id (ZMod 2)) Function.surjective_id
    have hcard : Fintype.card (ZMod 2) = 2 := by decide
    have hceil : ceilDiv 2 1 = 2 := by decide
    rw [hcard, hceil] at h
    rw [hceil]
    refine fun x y hxy d => (h x y hxy d).trans_eq ?_
    norm_num
    rw [two_mul]
  · refine ⟨(fun _ => false), (fun _ => true), fun h => Bool.false_ne_true (congrFun h 0),
      ⟨1, 0, 1, 0, 0, 0⟩, fun h => ?_⟩
    have h1 := congrArg Prod.fst h
    simp only [voleHashCore, splitBlocks, ceilDiv, bitStringOneEquivZMod2, coeffPolyHash,
      Fin.foldl_succ, Fin.foldl_zero, AddMonoidHom.id_apply, AddEquiv.coe_mk, Equiv.coe_fn_mk]
      at h1
    revert h1
    decide

/-! ### 2. Full-Input `VOLEHash` Correlation Preservation -/

/-- **Full-input `VOLEHash` correlation preservation**: extending
`voleHash_preserves_voleCorrelation` from `voleHashCore` to full `voleHash` on `(x₀, x₁)`,
when the tail triple `(u₁, v₁, w₁) : (F₁ × G_B)` obeys the same VOLE relation `Δ`. -/
theorem voleHash_full_preserves_voleCorrelation
    {F₁ F₂ G_B : Type} [Field F₁] [Field F₂] [AddCommGroup G_B]
    {lHat w₁ w₂ : ℕ}
    (enc₁ : BitString w₁ ≃+ F₁) (enc₂ : BitString w₂ ≃+ F₂)
    (emb : F₂ →+ F₁) (trunc : F₁ →+ G_B)
    (key : VoleHashKey F₁ F₂) (c₀ : VOLECorrelation Bool lHat) (hc₀ : c₀.Valid)
    (uTail vTail wTail : F₁ × G_B)
    (hwTail : wTail = (if c₀.delta then uTail else 0) + vTail) :
    voleHash enc₁ enc₂ emb trunc key (c₀.w, wTail) =
      (if c₀.delta then voleHash enc₁ enc₂ emb trunc key (c₀.u, uTail) else 0) +
        voleHash enc₁ enc₂ emb trunc key (c₀.v, vTail) := by
  have hcore := voleHash_preserves_voleCorrelation enc₁ enc₂ emb trunc key c₀ hc₀
  unfold voleHash
  rw [hcore, hwTail]
  cases c₀.delta
  · simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
  · simp only [↓reduceIte]
    abel

/-- Extract the prefix `a`-bit binary VOLE correlation from an `(a + b)`-bit correlation. -/
@[expose] def voleCorrFst {a b : ℕ} (c : VOLECorrelation Bool (a + b)) :
    VOLECorrelation Bool a where
  delta := c.delta
  u := BitString.fstBits c.u
  v := BitString.fstBits c.v
  w := BitString.fstBits c.w

/-- Extract the suffix `b`-bit binary VOLE correlation from an `(a + b)`-bit correlation. -/
@[expose] def voleCorrSnd {a b : ℕ} (c : VOLECorrelation Bool (a + b)) :
    VOLECorrelation Bool b where
  delta := c.delta
  u := BitString.sndBits c.u
  v := BitString.sndBits c.v
  w := BitString.sndBits c.w

private theorem vole_snd_linear_pair
    {F₁ G_B : Type} [AddCommGroup F₁] [AddCommGroup G_B] {w₁ wB : ℕ}
    (enc₁ : BitString w₁ ≃+ F₁) (encB : BitString wB ≃+ G_B)
    (c : VOLECorrelation Bool (w₁ + wB)) (hc : c.Valid) :
    (enc₁ (BitString.fstBits c.w), encB (BitString.sndBits c.w)) =
      (if c.delta then (enc₁ (BitString.fstBits c.u), encB (BitString.sndBits c.u)) else 0) +
        (enc₁ (BitString.fstBits c.v), encB (BitString.sndBits c.v)) := by
  have hbit (k : Fin (w₁ + wB)) : c.w k = if c.delta then c.u k + c.v k else c.v k := by
    have hk := hc k
    cases hd : c.delta <;> rw [hd] at hk <;>
      cases hu : c.u k <;> cases hv : c.v k <;> rw [hu, hv] at hk <;> exact hk
  cases hd : c.delta
  · have hwf : BitString.fstBits c.w = BitString.fstBits c.v := funext fun i => by
      simpa only [BitString.fstBits_apply, hd, Bool.false_eq_true, ↓reduceIte] using
        hbit (Fin.castAdd wB i)
    have hws : BitString.sndBits c.w = BitString.sndBits c.v := funext fun j => by
      simpa only [BitString.sndBits_apply, hd, Bool.false_eq_true, ↓reduceIte] using
        hbit (Fin.natAdd w₁ j)
    rw [hwf, hws]
    simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
  · have hwf : BitString.fstBits c.w = BitString.fstBits c.u + BitString.fstBits c.v :=
      funext fun i => by
        simpa only [BitString.fstBits_apply, Pi.add_apply, hd, ↓reduceIte] using
          hbit (Fin.castAdd wB i)
    have hws : BitString.sndBits c.w = BitString.sndBits c.u + BitString.sndBits c.v :=
      funext fun j => by
        simpa only [BitString.sndBits_apply, Pi.add_apply, hd, ↓reduceIte] using
          hbit (Fin.natAdd w₁ j)
    rw [hwf, hws, map_add enc₁, map_add encB]
    simp only [↓reduceIte]
    rfl

/-- **Bit-level `(lHat + w₁ + wB)` `VOLEHash` correlation preservation**: starting from a single
combined binary VOLE correlation `c : VOLECorrelation Bool (lHat + (w₁ + wB))`, splitting `(x₀, x₁)`
via `BitString.fstBits`/`BitString.sndBits` preserves the IT-MAC relation across full `voleHash`.
-/
theorem voleHash_bitCorrelation_preserves_vole
    {F₁ F₂ G_B : Type} [Field F₁] [Field F₂] [AddCommGroup G_B]
    {lHat w₁ w₂ wB : ℕ}
    (enc₁ : BitString w₁ ≃+ F₁) (enc₂ : BitString w₂ ≃+ F₂) (encB : BitString wB ≃+ G_B)
    (emb : F₂ →+ F₁) (trunc : F₁ →+ G_B) (key : VoleHashKey F₁ F₂)
    (c : VOLECorrelation Bool (lHat + (w₁ + wB))) (hc : c.Valid) :
    let tail (x : BitString (lHat + (w₁ + wB))) : F₁ × G_B :=
      (enc₁ (BitString.fstBits (BitString.sndBits x)),
       encB (BitString.sndBits (BitString.sndBits x)))
    voleHash enc₁ enc₂ emb trunc key (BitString.fstBits c.w, tail c.w) =
      (if c.delta then voleHash enc₁ enc₂ emb trunc key (BitString.fstBits c.u, tail c.u) else 0) +
        voleHash enc₁ enc₂ emb trunc key (BitString.fstBits c.v, tail c.v) := by
  have hc₀ : (voleCorrFst c).Valid := fun i => hc (Fin.castAdd (w₁ + wB) i)
  have hc₁ : (voleCorrSnd c).Valid := fun j => hc (Fin.natAdd lHat j)
  exact voleHash_full_preserves_voleCorrelation enc₁ enc₂ emb trunc key (voleCorrFst c) hc₀
    _ _ _ (vole_snd_linear_pair enc₁ encB (voleCorrSnd c) hc₁)

/-! ### 3. Keyed Two-Branch `ZKHash` Universality -/

/-- Four-component key `(r₀, r₁, s, t)` of FAEST v2.0 `ZKHash`. -/
@[ext]
structure ZkHashKey (F₁ F₂ : Type) where
  /-- Multiplier `r₀` on primary polynomial hash branch. -/
  r0 : F₁
  /-- Multiplier `r₁` on secondary polynomial hash branch. -/
  r1 : F₁
  /-- Primary Horner evaluation point `s ∈ F₁`. -/
  s : F₁
  /-- Secondary Horner evaluation point `t ∈ F₂`. -/
  t : F₂
  deriving DecidableEq

/-- Canonical equivalence between `ZkHashKey F₁ F₂` and nested tuples. -/
@[expose] def zkHashKeyEquiv (F₁ F₂ : Type) : ZkHashKey F₁ F₂ ≃ (F₁ × F₁) × (F₁ × F₂) where
  toFun k := ((k.r0, k.r1), (k.s, k.t))
  invFun
    | ((r0, r1), (s, t)) => ⟨r0, r1, s, t⟩
  left_inv k := by cases k; rfl
  right_inv p := by rcases p with ⟨⟨_, _⟩, ⟨_, _⟩⟩; rfl

/-- Canonical `Fintype` instance on `ZkHashKey F₁ F₂`. -/
noncomputable instance instFintypeZkHashKey (F₁ F₂ : Type) [Fintype F₁] [Fintype F₂] :
    Fintype (ZkHashKey F₁ F₂) :=
  Fintype.ofEquiv ((F₁ × F₁) × (F₁ × F₂)) (zkHashKeyEquiv F₁ F₂).symm

/-- Canonical `Nonempty` instance on `ZkHashKey F₁ F₂`. -/
instance instNonemptyZkHashKey (F₁ F₂ : Type) [Nonempty F₁] [Nonempty F₂] :
    Nonempty (ZkHashKey F₁ F₂) :=
  ⟨⟨Classical.arbitrary F₁, Classical.arbitrary F₁,
    Classical.arbitrary F₁, Classical.arbitrary F₂⟩⟩

/-- Cardinality of `ZkHashKey F₁ F₂` equals `|F₁| ^ 3 * |F₂|`. -/
theorem card_zkHashKey (F₁ F₂ : Type) [Fintype F₁] [Fintype F₂] :
    Fintype.card (ZkHashKey F₁ F₂) = Fintype.card F₁ ^ 3 * Fintype.card F₂ := by
  rw [Fintype.card_congr (zkHashKeyEquiv F₁ F₂)]
  simp only [Fintype.card_prod]
  ring

/-- Core unmasked two-branch `ZKHash`: `r₀ * h₀(s, vs) + r₁ * h₁(emb t, vs)`. -/
@[expose] def zkHashCore {F₁ F₂ : Type} [Field F₁] (emb : F₂ → F₁)
    (k : ZkHashKey F₁ F₂) {n : ℕ} (vs : Fin n → F₁) : F₁ :=
  k.r0 * coeffPolyHash k.s vs + k.r1 * coeffPolyHash (emb k.t) vs

/-- Keyed full `ZKHash` wrapper delegating directly to `zkHashEval`. -/
@[expose] def zkHashEvalKeyed {F₁ F₂ : Type} [Field F₁] (emb : F₂ → F₁)
    (k : ZkHashKey F₁ F₂) {n : ℕ} (x : (Fin n → F₁) × F₁) : F₁ :=
  zkHashEval emb k.r0 k.r1 k.s k.t x.1 x.2

private theorem coeffPolyHash_sub {F : Type} [Field F] (s : F) {n : ℕ} (u v : Fin n → F) :
    coeffPolyHash s (u - v) = coeffPolyHash s u - coeffPolyHash s v := by
  have h := coeffPolyHash_add s (u - v) v
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

private theorem zkHashCore_sub {F₁ F₂ : Type} [Field F₁] (emb : F₂ → F₁)
    (k : ZkHashKey F₁ F₂) {n : ℕ} (u v : Fin n → F₁) :
    zkHashCore emb k (u - v) = zkHashCore emb k u - zkHashCore emb k v := by
  unfold zkHashCore
  rw [coeffPolyHash_sub, coeffPolyHash_sub]
  ring

private theorem card_filter_mul_add_eq_one_ext {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {a : F} (ha : a ≠ 0) (c d : F) :
    (Finset.univ.filter fun r : F => r * a + c = d).card = 1 := by
  have hset : (Finset.univ.filter fun r : F => r * a + c = d) = {(d - c) * a⁻¹} := by
    ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    refine ⟨fun h => ?_, fun h => by
      rw [h, mul_assoc, inv_mul_cancel₀ ha, mul_one, sub_add_cancel]⟩
    have h2 := congrArg (· * a⁻¹) (eq_sub_of_add_eq h)
    simpa only [mul_assoc, mul_inv_cancel₀ ha, mul_one] using h2
  rw [hset, Finset.card_singleton]

private theorem card_roots_coeffPolyHash_field_le {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {n : ℕ} {v : Fin n → F} (hv : v ≠ 0) :
    (Finset.univ.filter fun s : F => coeffPolyHash s v = 0).card ≤ n - 1 := by
  have hu := isUniversalHash_coeffPolyHash (F := F) n v 0 hv
  have hpos : (0 : ℝ≥0∞) < Fintype.card F := Nat.cast_pos.mpr Fintype.card_pos
  have hne : (Fintype.card F : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hmeas :
      (PMF.uniformOfFintype F).toOuterMeasure {s : F | coeffPolyHash s v = 0} =
        ((Finset.univ.filter fun s : F => coeffPolyHash s v = 0).card : ℝ≥0∞) /
          Fintype.card F := by
    rw [PMF.toOuterMeasure_uniformOfFintype, div_eq_mul_inv]; rfl
  have hset : {s : F | coeffPolyHash s v = coeffPolyHash s (0 : Fin n → F)} =
      {s : F | coeffPolyHash s v = 0} := by
    ext s; simp only [Set.mem_ofPred_eq, coeffPolyHash_zero]
  rw [hset, hmeas] at hu
  have hmul := mul_le_mul_of_nonneg_right hu (by positivity : (0 : ℝ≥0∞) ≤ Fintype.card F)
  rw [ENNReal.div_mul_cancel hpos.ne' hne, ENNReal.div_mul_cancel hpos.ne' hne] at hmul
  exact Nat.cast_le.mp hmul

private theorem card_roots_coeffPolyHash_emb_le {F₁ F₂ : Type} [Field F₁] [Fintype F₂]
    [Nonempty F₂] [DecidableEq F₁] (emb : F₂ → F₁) (hemb : Function.Injective emb)
    {n : ℕ} {v : Fin n → F₁} (hv : v ≠ 0) :
    (Finset.univ.filter fun t : F₂ => coeffPolyHash (emb t) v = 0).card ≤ n - 1 := by
  classical
  have hu := isUniversalHash_coeffPolyHash_of_embedding (S := F₂) (F := F₁) ⟨emb, hemb⟩ n v 0 hv
  have hpos : (0 : ℝ≥0∞) < Fintype.card F₂ := Nat.cast_pos.mpr Fintype.card_pos
  have hne : (Fintype.card F₂ : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hmeas :
      (PMF.uniformOfFintype F₂).toOuterMeasure {t : F₂ | coeffPolyHash (emb t) v = 0} =
        ((Finset.univ.filter fun t : F₂ => coeffPolyHash (emb t) v = 0).card : ℝ≥0∞) /
          Fintype.card F₂ := by
    rw [PMF.toOuterMeasure_uniformOfFintype, div_eq_mul_inv]; rfl
  have hset : {t : F₂ | coeffPolyHash (emb t) v = coeffPolyHash (emb t) (0 : Fin n → F₁)} =
      {t : F₂ | coeffPolyHash (emb t) v = 0} := by
    ext t; simp only [Set.mem_ofPred_eq, coeffPolyHash_zero]
  change (PMF.uniformOfFintype F₂).toOuterMeasure
      {t : F₂ | coeffPolyHash (emb t) v = coeffPolyHash (emb t) (0 : Fin n → F₁)} ≤ _ at hu
  rw [hset, hmeas] at hu
  have hmul := mul_le_mul_of_nonneg_right hu (by positivity : (0 : ℝ≥0∞) ≤ Fintype.card F₂)
  rw [ENNReal.div_mul_cancel hpos.ne' hne, ENNReal.div_mul_cancel hpos.ne' hne] at hmul
  exact Nat.cast_le.mp hmul

private theorem card_filter_zkHash_fiber_le {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (a b d : F) :
    (Finset.univ.filter fun p : F × F => p.1 * a + p.2 * b = d).card ≤
      (if a = 0 ∧ b = 0 then Fintype.card F ^ 2 else 0) + Fintype.card F := by
  by_cases ha : a = 0
  · by_cases hb : b = 0
    · simp only [ha, hb, and_self, ↓reduceIte]
      have h1 : (Finset.univ.filter fun p : F × F => p.1 * 0 + p.2 * 0 = d).card ≤
          Fintype.card F ^ 2 :=
        (Finset.card_filter_le _ _).trans
          (by simp only [Finset.card_univ, Fintype.card_prod, sq, le_refl])
      exact h1.trans (Nat.le_add_right _ _)
    · simp only [hb, and_false, ↓reduceIte, zero_add]
      have hsum : (Finset.univ.filter fun p : F × F => p.1 * a + p.2 * b = d).card =
          ∑ r0 : F, (Finset.univ.filter fun r1 : F => r1 * b + r0 * a = d).card := by
        rw [Finset.card_filter, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun r0 _ => ?_
        rw [Finset.card_filter]
        refine Finset.sum_congr rfl fun r1 _ => ?_
        rw [add_comm (r0 * a)]
      rw [hsum]
      refine le_of_eq ((Finset.sum_congr rfl fun r0 _ =>
        card_filter_mul_add_eq_one_ext hb (r0 * a) d).trans ?_)
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
  · simp only [ha, false_and, ↓reduceIte, zero_add]
    have hsum : (Finset.univ.filter fun p : F × F => p.1 * a + p.2 * b = d).card =
        ∑ r1 : F, (Finset.univ.filter fun r0 : F => r0 * a + r1 * b = d).card := by
      rw [Finset.card_filter, Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun r1 _ => ?_
      rw [Finset.card_filter]
    rw [hsum]
    refine le_of_eq ((Finset.sum_congr rfl fun r1 _ =>
      card_filter_mul_add_eq_one_ext ha (r1 * b) d).trans ?_)
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]

private theorem card_filter_zkHashCore_diff_le {F₁ F₂ : Type} [Field F₁] [Fintype F₁] [Fintype F₂]
    [Nonempty F₂] [DecidableEq F₁] (emb : F₂ → F₁) (hemb : Function.Injective emb)
    {n : ℕ} {x y : Fin n → F₁} (hxy : x ≠ y) (d : F₁) :
    (Finset.univ.filter fun k : ZkHashKey F₁ F₂ =>
        zkHashCore emb k x - zkHashCore emb k y = d).card ≤
      (n - 1) ^ 2 * Fintype.card F₁ ^ 2 + Fintype.card F₁ ^ 2 * Fintype.card F₂ := by
  classical
  let Δ := x - y
  have hΔ : Δ ≠ 0 := sub_ne_zero.mpr hxy
  have hbij : (Finset.univ.filter fun k : ZkHashKey F₁ F₂ =>
        zkHashCore emb k x - zkHashCore emb k y = d).card =
      ∑ st : F₁ × F₂, (Finset.univ.filter fun p : F₁ × F₁ =>
        p.1 * coeffPolyHash st.1 Δ + p.2 * coeffPolyHash (emb st.2) Δ = d).card := by
    have heq : (Finset.univ.filter fun k : ZkHashKey F₁ F₂ =>
          zkHashCore emb k x - zkHashCore emb k y = d).card =
        (Finset.univ.filter fun q : (F₁ × F₁) × (F₁ × F₂) =>
          match q with
          | ((r0, r1), (s, t)) =>
            r0 * coeffPolyHash s Δ + r1 * coeffPolyHash (emb t) Δ = d).card := by
      refine Finset.card_bij (fun k _ => zkHashKeyEquiv F₁ F₂ k) ?_
        (fun _ _ _ _ h => (zkHashKeyEquiv F₁ F₂).injective h) ?_
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
        rw [← zkHashCore_sub] at hk
        exact hk
      · intro ⟨⟨r0, r1⟩, ⟨s, t⟩⟩ hq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
        refine ⟨⟨r0, r1, s, t⟩, ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [← zkHashCore_sub]
        exact hq
    rw [heq, Finset.card_filter, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun st _ => ?_
    rw [Finset.card_filter]
  rw [hbij]
  calc
    _ ≤ ∑ st : F₁ × F₂, ((if coeffPolyHash st.1 Δ = 0 ∧ coeffPolyHash (emb st.2) Δ = 0 then
          Fintype.card F₁ ^ 2 else 0) + Fintype.card F₁) :=
        Finset.sum_le_sum fun st _ => card_filter_zkHash_fiber_le _ _ d
    _ = (Finset.univ.filter fun st : F₁ × F₂ =>
          coeffPolyHash st.1 Δ = 0 ∧ coeffPolyHash (emb st.2) Δ = 0).card * Fintype.card F₁ ^ 2 +
          Fintype.card F₁ ^ 2 * Fintype.card F₂ := by
        rw [Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
          Finset.sum_const, smul_eq_mul, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
          smul_eq_mul]
        congr 1
        ring
    _ ≤ (n - 1) ^ 2 * Fintype.card F₁ ^ 2 + Fintype.card F₁ ^ 2 * Fintype.card F₂ := by
        have hprod : (Finset.univ.filter fun st : F₁ × F₂ =>
            coeffPolyHash st.1 Δ = 0 ∧ coeffPolyHash (emb st.2) Δ = 0) =
          (Finset.univ.filter fun s : F₁ => coeffPolyHash s Δ = 0) ×ˢ
          (Finset.univ.filter fun t : F₂ => coeffPolyHash (emb t) Δ = 0) := by
          ext ⟨s, t⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product]
        have hbad : (Finset.univ.filter fun st : F₁ × F₂ =>
            coeffPolyHash st.1 Δ = 0 ∧ coeffPolyHash (emb st.2) Δ = 0).card ≤ (n - 1) ^ 2 := by
          rw [hprod, Finset.card_product, sq]
          exact Nat.mul_le_mul (card_roots_coeffPolyHash_field_le hΔ)
            (card_roots_coeffPolyHash_emb_le emb hemb hΔ)
        exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hbad) _

/-- **Exact two-branch AXU theorem for `zkHashCore`**:
for any finite field `F₁`, finite `F₂`, and injective `emb : F₂ → F₁`, `zkHashCore` is
`((n - 1)^2) / (|F₁| * |F₂|) + |F₁|⁻¹`-AXU. -/
theorem zkHashCore_isDeltaUniversalHash_exact {F₁ F₂ : Type} [Field F₁]
    [Fintype F₁] [Fintype F₂] [Nonempty F₂]
    (emb : F₂ → F₁) (hemb : Function.Injective emb) (n : ℕ) :
    IsDeltaUniversalHash (PMF.uniformOfFintype (ZkHashKey F₁ F₂))
      (zkHashCore (n := n) emb)
      ((((n - 1) ^ 2 : ℕ) : ℝ≥0∞) / ((Fintype.card F₁ : ℝ≥0∞) * (Fintype.card F₂ : ℝ≥0∞)) +
        (Fintype.card F₁ : ℝ≥0∞)⁻¹) := by
  classical
  intro x y hxy d
  have hF1pos : (0 : ℝ≥0∞) < Fintype.card F₁ := Nat.cast_pos.mpr Fintype.card_pos
  have hF2pos : (0 : ℝ≥0∞) < Fintype.card F₂ := Nat.cast_pos.mpr Fintype.card_pos
  have hF1ne : (Fintype.card F₁ : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hF2ne : (Fintype.card F₂ : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hcnt_e :
      ((Finset.univ.filter fun k : ZkHashKey F₁ F₂ =>
          zkHashCore emb k x - zkHashCore emb k y = d).card : ℝ≥0∞) ≤
        (((n - 1) ^ 2 : ℕ) : ℝ≥0∞) * (Fintype.card F₁ : ℝ≥0∞) ^ 2 +
          (Fintype.card F₁ : ℝ≥0∞) ^ 2 * (Fintype.card F₂ : ℝ≥0∞) := by
    exact_mod_cast card_filter_zkHashCore_diff_le emb hemb hxy d
  rw [PMF.toOuterMeasure_uniformOfFintype, ← div_eq_mul_inv]
  refine (ENNReal.div_le_iff_le_mul (Or.inl (Nat.cast_pos.mpr Fintype.card_pos).ne')
    (Or.inl (ENNReal.natCast_ne_top _))).mpr ?_
  refine hcnt_e.trans_eq ?_
  have hkc : (Fintype.card (ZkHashKey F₁ F₂) : ℝ≥0∞) =
      (Fintype.card F₁ : ℝ≥0∞) ^ 3 * (Fintype.card F₂ : ℝ≥0∞) := by
    rw [card_zkHashKey]; push_cast; rfl
  rw [hkc, add_mul]
  congr 1
  · have h1 : (Fintype.card F₁ : ℝ≥0∞) ^ 3 * (Fintype.card F₂ : ℝ≥0∞) =
        ((Fintype.card F₁ : ℝ≥0∞) * (Fintype.card F₂ : ℝ≥0∞)) *
          (Fintype.card F₁ : ℝ≥0∞) ^ 2 := by ring
    rw [h1, ← mul_assoc, ENNReal.div_mul_cancel
      (ENNReal.mul_pos hF1pos.ne' hF2pos.ne').ne' (ENNReal.mul_ne_top hF1ne hF2ne)]
  · have h2 : (Fintype.card F₁ : ℝ≥0∞) ^ 3 * (Fintype.card F₂ : ℝ≥0∞) =
        (Fintype.card F₁ : ℝ≥0∞) *
          ((Fintype.card F₁ : ℝ≥0∞) ^ 2 * (Fintype.card F₂ : ℝ≥0∞)) := by ring
    rw [h2, ← mul_assoc, ENNReal.inv_mul_cancel hF1pos.ne' hF1ne, one_mul]

/-- **Two-branch universality of full `zkHashEval` (`ZKHash`)**:
adding the blinding field element `x₁ ∈ F₁` lifts `zkHashCore_isDeltaUniversalHash_exact` to
`IsUniversalHash` on `(Fin n → F₁) × F₁` with bound `((n - 1)^2)/(|F₁|*|F₂|) + |F₁|⁻¹`. -/
theorem zkHashEval_isUniversalHash {F₁ F₂ : Type} [Field F₁]
    [Fintype F₁] [Fintype F₂] [Nonempty F₂]
    (emb : F₂ → F₁) (hemb : Function.Injective emb) (n : ℕ) :
    IsUniversalHash (PMF.uniformOfFintype (ZkHashKey F₁ F₂))
      (zkHashEvalKeyed (n := n) emb)
      ((((n - 1) ^ 2 : ℕ) : ℝ≥0∞) / ((Fintype.card F₁ : ℝ≥0∞) * (Fintype.card F₂ : ℝ≥0∞)) +
        (Fintype.card F₁ : ℝ≥0∞)⁻¹) := by
  classical
  intro x y hxy
  by_cases hx1 : x.1 = y.1
  · have hx2 : x.2 ≠ y.2 := fun h2 => hxy (Prod.ext hx1 h2)
    have hempty : {k : ZkHashKey F₁ F₂ |
        zkHashEvalKeyed emb k x = zkHashEvalKeyed emb k y} = ∅ := by
      ext k
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, zkHashEvalKeyed,
        zkHashEval_eq_coeffPolyHash, hx1]
      exact fun h => hx2 (add_left_cancel h)
    rw [hempty, PMF.toOuterMeasure_apply]
    simp only [Set.indicator_empty, tsum_zero, zero_le]
  · have heq : {k : ZkHashKey F₁ F₂ | zkHashEvalKeyed emb k x = zkHashEvalKeyed emb k y} =
        {k : ZkHashKey F₁ F₂ | zkHashCore emb k x.1 - zkHashCore emb k y.1 = y.2 - x.2} := by
      ext k
      simp only [Set.mem_ofPred_eq, zkHashEvalKeyed, zkHashEval_eq_coeffPolyHash, zkHashCore]
      exact ⟨fun h => sub_eq_sub_iff_add_eq_add.mpr (by
          rw [add_comm y.2]
          exact h),
        fun h => by
          have h' := sub_eq_sub_iff_add_eq_add.mp h
          rw [add_comm y.2] at h'
          exact h'⟩
    rw [heq]
    exact zkHashCore_isDeltaUniversalHash_exact emb hemb n x.1 y.1 hx1 (y.2 - x.2)

/-! ### 4. Concrete `BinaryField 128` / `BinaryField 64` FAEST-128s `VOLEHash` Instantiation -/

/-- Explicit additive equivalence `BitString 128 ≃+ BinaryField 128`. -/
@[expose] noncomputable def faest128sEnc1 : BitString 128 ≃+ BinaryField 128 :=
  (BinaryField.equivBits (w := 128) (by decide)).symm

/-- Explicit additive equivalence `BitString 64 ≃+ BinaryField 64`. -/
@[expose] noncomputable def faest128sEnc2 : BitString 64 ≃+ BinaryField 64 :=
  (BinaryField.equivBits (w := 64) (by decide)).symm

/-- Injective `𝔽₂`-linear zero-extension embedding `BinaryField 64 →+ BinaryField 128` used by
FAEST-128s `VOLEHash`. -/
@[expose] noncomputable def faest128sEmb : BinaryField 64 →+ BinaryField 128 where
  toFun y := faest128sEnc1 (BitString.zeroExtend (d := 64) (d' := 128) (faest128sEnc2.symm y))
  map_zero' := by
    have hz : BitString.zeroExtend (d := 64) (d' := 128) (0 : BitString 64) = 0 := by
      funext i
      dsimp only [BitString.zeroExtend]
      split_ifs <;> rfl
    rw [map_zero, hz, map_zero]
  map_add' y₁ y₂ := by
    have hze : ∀ a b : BitString 64,
        BitString.zeroExtend (d := 64) (d' := 128) (a + b) =
          BitString.zeroExtend (d := 64) (d' := 128) a +
          BitString.zeroExtend (d := 64) (d' := 128) b := by
      intro a b
      funext i
      dsimp only [BitString.zeroExtend, Pi.add_apply]
      split_ifs <;> rfl
    rw [map_add, hze, map_add]

/-- Injectivity of `faest128sEmb`. -/
theorem faest128sEmb_injective : Function.Injective faest128sEmb :=
  faest128sEnc1.injective.comp
    ((BitString.zeroExtend_injective (by omega : 64 ≤ 128)).comp faest128sEnc2.symm.injective)

/-- Surjective `16`-bit tail truncation `BinaryField 128 →+ BitString 16`
(`UNIVERSAL_HASH_B = 2 B`). -/
@[expose] noncomputable def faest128sTrunc : BinaryField 128 →+ BitString 16 where
  toFun x i := faest128sEnc1.symm x (Fin.castLE (by omega) i)
  map_zero' := by
    funext i
    rw [map_zero]
    rfl
  map_add' x y := by
    funext i
    rw [map_add]
    rfl

/-- Surjectivity of `faest128sTrunc`. -/
theorem faest128sTrunc_surjective : Function.Surjective faest128sTrunc := by
  intro g
  refine ⟨faest128sEnc1 (BitString.zeroExtend (d := 16) (d' := 128) g), funext fun i => ?_⟩
  simp only [faest128sTrunc, AddMonoidHom.coe_mk, ZeroHom.coe_mk, AddEquiv.symm_apply_apply]
  dsimp only [BitString.zeroExtend]
  have hlt : (Fin.castLE (by omega : 16 ≤ 128) i).val < 16 := i.isLt
  simp only [hlt, ↓reduceDIte]
  rfl

/-- **Concrete FAEST-128s `VOLEHash` universality theorem**: instantiates
`voleHash_isUniversalHash_scaled` on `faest128sVoleHashParams` (`λ = 128`, `B = 16`, `lHat = 1680`)
over `BinaryField 128` and `BinaryField 64`, achieving bound `14 * 2 ^ (-144)`. -/
theorem faest128s_voleHash_isUniversalHash :
    IsUniversalHash (PMF.uniformOfFintype (VoleHashKey (BinaryField 128) (BinaryField 64)))
      (voleHash (lHat := faest128sVoleHashParams.lHat)
        faest128sEnc1 faest128sEnc2 faest128sEmb faest128sTrunc)
      ((14 : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ (128 + 16))⁻¹) := by
  have hbase := voleHash_isUniversalHash_scaled (F₁ := BinaryField 128) (F₂ := BinaryField 64)
    (G_B := BitString 16) faest128sVoleHashParams_valid
    (BinaryField.card (w := 128) (by decide)) (BinaryField.card (w := 64) (by decide))
    BitString.card faest128sEnc1 faest128sEnc2 faest128sEmb faest128sEmb_injective
    faest128sTrunc faest128sTrunc_surjective
  have hceil : ceilDiv 1680 128 = 14 := by decide
  dsimp only [faest128sVoleHashParams] at hbase
  rw [hceil, Nat.cast_ofNat] at hbase
  exact hbase

-- Non-vacuous concrete FAEST-128s collision witness: `0 < collisionProb ≤ 14 * 2^(-144) < 1`.
private example :
    ∃ x y : BitString faest128sVoleHashParams.lHat × (BinaryField 128 × BitString 16), x ≠ y ∧
      0 < (PMF.uniformOfFintype (VoleHashKey (BinaryField 128) (BinaryField 64))).toOuterMeasure
        {k | voleHash (lHat := faest128sVoleHashParams.lHat)
              faest128sEnc1 faest128sEnc2 faest128sEmb faest128sTrunc k x =
            voleHash (lHat := faest128sVoleHashParams.lHat)
              faest128sEnc1 faest128sEnc2 faest128sEmb faest128sTrunc k y} ∧
      (PMF.uniformOfFintype (VoleHashKey (BinaryField 128) (BinaryField 64))).toOuterMeasure
        {k | voleHash (lHat := faest128sVoleHashParams.lHat)
              faest128sEnc1 faest128sEnc2 faest128sEmb faest128sTrunc k x =
            voleHash (lHat := faest128sVoleHashParams.lHat)
              faest128sEnc1 faest128sEnc2 faest128sEmb faest128sTrunc k y} ≤
        (14 : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ (128 + 16))⁻¹ ∧
      (14 : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ (128 + 16))⁻¹ < 1 := by
  classical
  let x : BitString faest128sVoleHashParams.lHat × (BinaryField 128 × BitString 16) := 0
  let y₀ : BitString faest128sVoleHashParams.lHat := fun _ => true
  let y : BitString faest128sVoleHashParams.lHat × (BinaryField 128 × BitString 16) := (y₀, 0)
  have hxy : x ≠ y := fun h => by
    have h0 := congrFun (congrArg Prod.fst h) ⟨0, by decide⟩
    exact Bool.false_ne_true h0
  let k0 : VoleHashKey (BinaryField 128) (BinaryField 64) := ⟨0, 0, 0, 0, 0, 0⟩
  have hk0 : voleHash (lHat := faest128sVoleHashParams.lHat)
      faest128sEnc1 faest128sEnc2 faest128sEmb faest128sTrunc k0 x =
      voleHash (lHat := faest128sVoleHashParams.lHat)
        faest128sEnc1 faest128sEnc2 faest128sEmb faest128sTrunc k0 y := by
    simp only [voleHash, voleHashCore, k0, zero_mul, add_zero, map_zero]
    rfl
  have hpos :
      0 < (PMF.uniformOfFintype (VoleHashKey (BinaryField 128) (BinaryField 64))).toOuterMeasure
        {k | voleHash (lHat := faest128sVoleHashParams.lHat)
              faest128sEnc1 faest128sEnc2 faest128sEmb faest128sTrunc k x =
            voleHash (lHat := faest128sVoleHashParams.lHat)
              faest128sEnc1 faest128sEnc2 faest128sEmb faest128sTrunc k y} := by
    have hsub : {k0} ⊆ {k : VoleHashKey (BinaryField 128) (BinaryField 64) |
        voleHash (lHat := faest128sVoleHashParams.lHat)
            faest128sEnc1 faest128sEnc2 faest128sEmb faest128sTrunc k x =
          voleHash (lHat := faest128sVoleHashParams.lHat)
            faest128sEnc1 faest128sEnc2 faest128sEmb faest128sTrunc k y} := fun k hk => by
      rw [Set.mem_singleton_iff.mp hk]
      exact hk0
    refine lt_of_lt_of_le ?_ (MeasureTheory.measure_mono hsub)
    rw [PMF.toOuterMeasure_uniformOfFintype]
    simp only [Set.mem_singleton_iff, Finset.filter_eq', Finset.mem_univ, ↓reduceIte,
      Finset.card_singleton, Nat.cast_one, one_mul]
    exact ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _)
  have hlt1 : (14 : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ (128 + 16))⁻¹ < 1 := by
    have hpow_lt : (14 : ℝ≥0∞) < (2 : ℝ≥0∞) ^ (128 + 16) := by norm_num
    have hne0 : ((2 : ℝ≥0∞) ^ (128 + 16))⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr (by
      simp only [ne_eq, ENNReal.pow_eq_top_iff, ENNReal.ofNat_ne_top, false_and,
        not_false_eq_true])
    have hnet : ((2 : ℝ≥0∞) ^ (128 + 16))⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr (by positivity)
    have hmul := ENNReal.mul_lt_mul_right hne0 hnet hpow_lt
    rw [mul_comm _ (14 : ℝ≥0∞), mul_comm _ ((2 : ℝ≥0∞) ^ (128 + 16))] at hmul
    rwa [ENNReal.mul_inv_cancel (by positivity) (by
      simp only [ne_eq, ENNReal.pow_eq_top_iff, ENNReal.ofNat_ne_top, false_and,
        not_false_eq_true])] at hmul
  exact ⟨x, y, hxy, hpos, faest128s_voleHash_isUniversalHash x y hxy, hlt1⟩

/-- **Concrete FAEST-128s `ZKHash` universality theorem**: instantiates
`zkHashEval_isUniversalHash` over `BinaryField 128` and `BinaryField 64` using `faest128sEmb`,
achieving exact bound `(n - 1) ^ 2 / 2 ^ 192 + 2 ^ (-128)`. -/
theorem faest128s_zkHash_isUniversalHash (n : ℕ) :
    IsUniversalHash (PMF.uniformOfFintype (ZkHashKey (BinaryField 128) (BinaryField 64)))
      (zkHashEvalKeyed (n := n) faest128sEmb)
      ((((n - 1) ^ 2 : ℕ) : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ 192) + ((2 : ℝ≥0∞) ^ 128)⁻¹) := by
  have hbase := zkHashEval_isUniversalHash (F₁ := BinaryField 128) (F₂ := BinaryField 64)
    faest128sEmb faest128sEmb_injective n
  have hmul : (Fintype.card (BinaryField 128) : ℝ≥0∞) * (Fintype.card (BinaryField 64) : ℝ≥0∞) =
      (2 : ℝ≥0∞) ^ 192 := by
    rw [BinaryField.card (w := 128) (by decide), BinaryField.card (w := 64) (by decide),
      Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, ← pow_add]
  have h128 : (Fintype.card (BinaryField 128) : ℝ≥0∞) = (2 : ℝ≥0∞) ^ 128 := by
    rw [BinaryField.card (w := 128) (by decide), Nat.cast_pow, Nat.cast_ofNat]
  rw [hmul, h128] at hbase
  exact hbase

-- Non-vacuous concrete FAEST-128s `ZKHash` witness (`n = 321`):
-- `0 < collisionProb ≤ 320^2 / 2^192 + 2^(-128) < 2^(-127) < 1`.
private example :
    ∃ x y : (Fin 321 → BinaryField 128) × BinaryField 128, x ≠ y ∧
      0 < (PMF.uniformOfFintype (ZkHashKey (BinaryField 128) (BinaryField 64))).toOuterMeasure
        {k | zkHashEvalKeyed (n := 321) faest128sEmb k x =
          zkHashEvalKeyed (n := 321) faest128sEmb k y} ∧
      (PMF.uniformOfFintype (ZkHashKey (BinaryField 128) (BinaryField 64))).toOuterMeasure
        {k | zkHashEvalKeyed (n := 321) faest128sEmb k x =
          zkHashEvalKeyed (n := 321) faest128sEmb k y} ≤
        ((((321 - 1) ^ 2 : ℕ) : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ 192) + ((2 : ℝ≥0∞) ^ 128)⁻¹) ∧
      ((((321 - 1) ^ 2 : ℕ) : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ 192) + ((2 : ℝ≥0∞) ^ 128)⁻¹) <
        ((2 : ℝ≥0∞) ^ 127)⁻¹ ∧
      ((2 : ℝ≥0∞) ^ 127)⁻¹ < 1 := by
  classical
  let x : (Fin 321 → BinaryField 128) × BinaryField 128 := 0
  let y : (Fin 321 → BinaryField 128) × BinaryField 128 := (fun _ => 1, 0)
  have hxy : x ≠ y := fun h => zero_ne_one (congrFun (congrArg Prod.fst h) ⟨0, by decide⟩)
  let k0 : ZkHashKey (BinaryField 128) (BinaryField 64) := ⟨0, 0, 0, 0⟩
  have hk0 : zkHashEvalKeyed (n := 321) faest128sEmb k0 x =
      zkHashEvalKeyed (n := 321) faest128sEmb k0 y := by
    simp only [zkHashEvalKeyed, zkHashEval_eq_coeffPolyHash, k0, zero_mul, add_zero]
    rfl
  have hpos :
      0 < (PMF.uniformOfFintype (ZkHashKey (BinaryField 128) (BinaryField 64))).toOuterMeasure
        {k | zkHashEvalKeyed (n := 321) faest128sEmb k x =
          zkHashEvalKeyed (n := 321) faest128sEmb k y} := by
    have hsub : {k0} ⊆ {k : ZkHashKey (BinaryField 128) (BinaryField 64) |
        zkHashEvalKeyed (n := 321) faest128sEmb k x =
          zkHashEvalKeyed (n := 321) faest128sEmb k y} := fun k hk => by
      rw [Set.mem_singleton_iff.mp hk]
      exact hk0
    refine lt_of_lt_of_le ?_ (MeasureTheory.measure_mono hsub)
    rw [PMF.toOuterMeasure_uniformOfFintype]
    simp only [Set.mem_singleton_iff, Finset.filter_eq', Finset.mem_univ, ↓reduceIte,
      Finset.card_singleton, Nat.cast_one, one_mul]
    exact ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _)
  have hlt :
      ((((321 - 1) ^ 2 : ℕ) : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ 192) + ((2 : ℝ≥0∞) ^ 128)⁻¹) <
        ((2 : ℝ≥0∞) ^ 127)⁻¹ := by
    have h2ne0 : (2 : ℝ≥0∞) ≠ 0 := by norm_num
    have h2net : (2 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
    have h192_inv_ne0 : ((2 : ℝ≥0∞) ^ 192)⁻¹ ≠ 0 :=
      ENNReal.inv_ne_zero.mpr (ENNReal.pow_ne_top h2net)
    have h192_inv_net : ((2 : ℝ≥0∞) ^ 192)⁻¹ ≠ ⊤ :=
      ENNReal.inv_ne_top.mpr (pow_ne_zero 192 h2ne0)
    have h128_inv_net : ((2 : ℝ≥0∞) ^ 128)⁻¹ ≠ ⊤ :=
      ENNReal.inv_ne_top.mpr (pow_ne_zero 128 h2ne0)
    have hnum_lt : (((321 - 1) ^ 2 : ℕ) : ℝ≥0∞) < (2 : ℝ≥0∞) ^ 64 := by
      have hcast : (((321 - 1) ^ 2 : ℕ) : ℝ≥0∞) < ((2 ^ 64 : ℕ) : ℝ≥0∞) :=
        Nat.cast_lt.mpr (by decide)
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using hcast
    have hterm1 : (((321 - 1) ^ 2 : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ 192 < ((2 : ℝ≥0∞) ^ 128)⁻¹ := by
      rw [div_eq_mul_inv]
      have hmul := ENNReal.mul_lt_mul_right h192_inv_ne0 h192_inv_net hnum_lt
      have hpow : (2 : ℝ≥0∞) ^ 64 * ((2 : ℝ≥0∞) ^ 192)⁻¹ = ((2 : ℝ≥0∞) ^ 128)⁻¹ := by
        rw [show (2 : ℝ≥0∞) ^ 192 = (2 : ℝ≥0∞) ^ 64 * (2 : ℝ≥0∞) ^ 128 by rw [← pow_add],
          ENNReal.mul_inv (Or.inl (pow_ne_zero 64 h2ne0)) (Or.inl (ENNReal.pow_ne_top h2net)),
          ← mul_assoc, ENNReal.mul_inv_cancel (pow_ne_zero 64 h2ne0) (ENNReal.pow_ne_top h2net),
          one_mul]
      rw [mul_comm _ (((321 - 1) ^ 2 : ℕ) : ℝ≥0∞), mul_comm _ ((2 : ℝ≥0∞) ^ 64)] at hmul
      exact hmul.trans_eq hpow
    have h2eq : ((2 : ℝ≥0∞) ^ 128)⁻¹ + ((2 : ℝ≥0∞) ^ 128)⁻¹ = ((2 : ℝ≥0∞) ^ 127)⁻¹ := by
      rw [← two_mul, show (2 : ℝ≥0∞) ^ 128 = 2 * (2 : ℝ≥0∞) ^ 127 by rw [← pow_succ'],
        ENNReal.mul_inv (Or.inl h2ne0) (Or.inl h2net), ← mul_assoc,
        ENNReal.mul_inv_cancel h2ne0 h2net, one_mul]
    rw [← h2eq]
    exact ENNReal.add_lt_add_right h128_inv_net hterm1
  exact ⟨x, y, hxy, hpos, faest128s_zkHash_isUniversalHash 321 x y hxy, hlt,
    ENNReal.inv_lt_one.mpr (by norm_num)⟩

end Cslib.Crypto.FAEST
