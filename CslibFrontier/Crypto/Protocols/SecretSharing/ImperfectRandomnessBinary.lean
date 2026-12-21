/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.Basic
public import CslibFrontier.Crypto.Protocols.SecretSharing.ImperfectRandomness
public import Mathlib.FieldTheory.Finite.GaloisField
import CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.SingletonView
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.UniformImage

/-!
# Binary-size imperfect-randomness sharing

The Galois fields `GaloisField 2 b` instantiate the source-class separation for every `b ≥ 2`.
Thus the finite-field hypotheses are satisfiable at every message size, rather than an extra
assumption. The message, key, and share alphabets have respectively `2^b`, `2^(b+2)`, and
`2^(b+1)` elements. `binary_string_separation`
transports the actual scheme and source laws through fixed bijections onto literal bit strings,
including every positive extractor output length. The bijections are chosen noncomputably;
no bit-level running-time claim is made.

This proves the statistical component of [Aggarwal2026STOC], Theorem 1.1, Sections 3–3.2.
The constant field-operation bound for the sharing and reconstruction maps of this construction
is proved in `CslibFrontier.Crypto.Protocols.SecretSharing.ImperfectRandomness.FieldOps`.

## Main definitions

* `binaryScheme`: transport of the padded two-party scheme along fixed alphabet bijections.

## Main results

* `binaryScheme_statistical`: statistical guarantees of `binaryScheme` for arbitrary alphabet
  bijections.
* `galoisField_card_and_slope`: cardinality and admissible slope existence for `GaloisField 2 b`.
* `binary_string_separation`: literal bit alphabets, flat support-size bounds, entropy,
  correctness, privacy and nonextractability for every positive output length.

## References

* [D. Aggarwal, *Secret Sharing Despite Non-Extractable Randomness*][Aggarwal2026STOC],
  Theorem 1.1.
-/

public section

open Cslib.Probability
open scoped Cslib.Probability.PMF

namespace Cslib.Crypto.Protocols.SecretSharing.ImperfectRandomness

open Finset in
private noncomputable def paddedScheme {V : Type*} [Field V] [Fintype V] [DecidableEq V]
    {α : V} (hα0 : α ≠ 0) (hα1 : α ≠ 1) :
    AccessScheme V (PaddedKey V) Bool (fun _ => Share V) where
  access := AccessStructure.all Bool
  sources := Set.range (paddedSource (V := V))
  share k m j := if j then paddedSecond α m k else paddedFirst m k
  reconstruct J x := if hJ : J = univ then
    reconstruct α (x ⟨false, hJ.symm ▸ mem_univ false⟩) (x ⟨true, hJ.symm ▸ mem_univ true⟩)
    else 0
  correct k m J hJ := by
    have h := (AccessStructure.all_authorized_iff_eq_univ J).mp hJ
    subst J
    exact reconstruct_paddedShares hα1 m k
  view_indist P hP J hJ m m' := by
    obtain ⟨T, rfl⟩ := hP
    have hne := hJ ∘ (AccessStructure.all_authorized_iff_eq_univ J).mpr
    have hcard : J.card ≤ 1 := by
      have hlt := card_lt_card (ssubset_univ_iff.mpr hne)
      simp only [card_univ, Fintype.card_bool] at hlt
      omega
    apply AccessStructure.viewDistOf_eq_of_card_le_one _ _ J hcard
    intro j _
    cases j
    · exact (padded_perfect_privacy T hα0 m m').1
    · exact (padded_perfect_privacy T hα0 m m').2

/-- Transport the padded two-party scheme onto literal bit-string alphabets along fixed
bijections `em`, `ek`, and `es`. -/
noncomputable def binaryScheme {V : Type*} [Field V] [Fintype V] [DecidableEq V]
    {b : ℕ} {α : V} (hα0 : α ≠ 0) (hα1 : α ≠ 1)
    (em : V ≃ (Fin b → Bool)) (ek : PaddedKey V ≃ (Fin (b + 2) → Bool))
    (es : Share V ≃ (Fin (b + 1) → Bool)) :
    AccessScheme (Fin b → Bool) (Fin (b + 2) → Bool) Bool (fun _ => Fin (b + 1) → Bool) :=
  (((paddedScheme hα0 hα1).comapKey ek.symm
      (Set.range fun T : Finset V => (paddedSource T).map ek) (by
        rintro _ ⟨T, rfl⟩
        exact ⟨T, by
          simp only [PMF.map_comp, show ek.symm ∘ ek = id from funext ek.symm_apply_apply,
            PMF.map_id]⟩)).restrictSecret em.symm em em.apply_symm_apply).mapShare
    fun _ => es

/-- Sharing map of `binaryScheme` in terms of `paddedFirst` and `paddedSecond`. -/
theorem binaryScheme_share {V : Type*} [Field V] [Fintype V] [DecidableEq V]
    {b : ℕ} {α : V} (hα0 : α ≠ 0) (hα1 : α ≠ 1)
    (em : V ≃ (Fin b → Bool)) (ek : PaddedKey V ≃ (Fin (b + 2) → Bool))
    (es : Share V ≃ (Fin (b + 1) → Bool))
    (k : Fin (b + 2) → Bool) (m : Fin b → Bool) (j : Bool) :
    (binaryScheme hα0 hα1 em ek es).share k m j =
      es (if j then paddedSecond α (em.symm m) (ek.symm k)
        else paddedFirst (em.symm m) (ek.symm k)) := by
  rfl

/-- Full-coalition reconstruction map of `binaryScheme` in terms of `reconstruct`. -/
theorem binaryScheme_reconstruct_univ {V : Type*} [Field V] [Fintype V] [DecidableEq V]
    {b : ℕ} {α : V} (hα0 : α ≠ 0) (hα1 : α ≠ 1)
    (em : V ≃ (Fin b → Bool)) (ek : PaddedKey V ≃ (Fin (b + 2) → Bool))
    (es : Share V ≃ (Fin (b + 1) → Bool))
    (x : (i : (Finset.univ : Finset Bool)) → Fin (b + 1) → Bool) :
    (binaryScheme hα0 hα1 em ek es).reconstruct Finset.univ x =
      em (reconstruct α (es.symm (x ⟨false, Finset.mem_univ false⟩))
        (es.symm (x ⟨true, Finset.mem_univ true⟩))) := by
  simp [binaryScheme, paddedScheme, AccessScheme.mapShare, AccessScheme.restrictSecret,
    AccessScheme.comapKey]

/-- Statistical guarantees of `binaryScheme` for any finite field and any fixed alphabet
bijections `em`, `ek`, and `es`. -/
theorem binaryScheme_statistical {V : Type*} [Field V] [Fintype V] [DecidableEq V]
    {b : ℕ} {α : V} (hα0 : α ≠ 0) (hα1 : α ≠ 1)
    (em : V ≃ (Fin b → Bool)) (ek : PaddedKey V ≃ (Fin (b + 2) → Bool))
    (es : Share V ≃ (Fin (b + 1) → Bool)) :
    let sources : Finset V → PMF (Fin (b + 2) → Bool) := fun T => (paddedSource T).map ek
    let scheme := binaryScheme hα0 hα1 em ek es
    scheme.access = AccessStructure.all Bool ∧ scheme.sources = Set.range sources ∧
    (∀ T, ∃ (K : Finset (Fin (b + 2) → Bool)) (hK : K.Nonempty),
      sources T = PMF.uniformOfFinset K hK ∧ 2 ^ b ≤ K.card ∧ K.card ≤ 2 ^ (b + 1)) ∧
    (∀ T, (b : ℝ) ≤ PMF.minEntropy (sources T)) ∧
    (∀ ℓ : ℕ, 0 < ℓ → ∀ ext : (Fin (b + 2) → Bool) → (Fin ℓ → Bool),
      ∃ T, (1 : ℝ) / 6 ≤ dist ((sources T).map ext)
        (PMF.uniformOfFintype (Fin ℓ → Bool))) := by
  have hV : Fintype.card V = 2 ^ b := by simpa using Fintype.card_congr em
  refine ⟨rfl, rfl, ?_, ?_, ?_⟩
  · intro T
    let K := (paddedKeys T).image ek
    have hK : K.Nonempty := (paddedKeys_nonempty T).image ek
    refine ⟨K, hK, ?_, ?_, ?_⟩
    · dsimp only
      rw [paddedSource_eq_uniform]
      exact PMF.map_uniformOfFinset_of_injOn _ _ ek.injective.injOn
    · change 2 ^ b ≤ ((paddedKeys T).image ek).card
      rw [Finset.card_image_of_injective _ ek.injective, card_paddedKeys, hV]
      have ht := Finset.card_le_univ T
      rw [hV] at ht
      omega
    · change ((paddedKeys T).image ek).card ≤ 2 ^ (b + 1)
      rw [Finset.card_image_of_injective _ ek.injective, card_paddedKeys, hV, pow_succ]
      omega
  · intro T
    have hent : (b : ℝ) ≤ PMF.minEntropy (paddedSource T) := by
      have h := paddedSource_minEntropy T
      rwa [hV, Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow,
        Real.logb_self_eq_one one_lt_two, mul_one] at h
    apply (PMF.le_minEntropy_iff _).mpr
    intro w
    rw [show ((paddedSource T).map ek) w = paddedSource T (ek.symm w) from
      PMF.map_equiv_apply _ _ _]
    exact (PMF.le_minEntropy_iff _).mp hent _
  · intro ℓ hℓ ext
    have hcard : Fintype.card Branch = 3 := by decide
    obtain ⟨T, hT⟩ := OddSources.no_string_extractor
      ({Branch.central} : Finset Branch) (by decide) (by decide) (by decide)
      ℓ hℓ (fun k => ext (ek (pad k)))
    refine ⟨T, ?_⟩
    simpa only [hcard, Nat.cast_ofNat, show (2 : ℝ) * 3 = 6 by norm_num,
      paddedSource_eq_map, PMF.map_comp, Function.comp_def, source] using hT

/-- Cardinality and admissible slope existence for `GaloisField 2 b` when `2 ≤ b`. -/
theorem galoisField_card_and_slope (b : ℕ) (hb : 2 ≤ b) :
    let : Fintype (GaloisField 2 b) := Fintype.ofFinite _
    Fintype.card (GaloisField 2 b) = 2 ^ b ∧
      ∃ α : GaloisField 2 b, α ≠ 0 ∧ α ≠ 1 := by
  let : Fintype (GaloisField 2 b) := Fintype.ofFinite _
  have hV : Fintype.card (GaloisField 2 b) = 2 ^ b := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 b (by omega)]
  have hcard : 2 < Fintype.card (GaloisField 2 b) := by
    rw [hV]
    have hpow : 2 ^ 2 ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) hb
    omega
  exact ⟨hV, exists_slope hcard⟩

/-- Statistical component of [Aggarwal2026STOC], Theorem 1.1, on literal bit-string alphabets.
The theorem gives the flat support sizes and covers every positive extractor output length.
The fixed bit bijections are noncomputable. The constant field-operation bound for the sharing
and reconstruction maps is proved in `binary_string_separation_with_field_ops`. -/
theorem binary_string_separation (b : ℕ) (hb : 2 ≤ b) :
    ∃ (sources : Finset (GaloisField 2 b) → PMF (Fin (b + 2) → Bool))
      (scheme : AccessScheme (Fin b → Bool) (Fin (b + 2) → Bool) Bool
        (fun _ => Fin (b + 1) → Bool)),
      scheme.access = AccessStructure.all Bool ∧ scheme.sources = Set.range sources ∧
      (∀ T, ∃ (K : Finset (Fin (b + 2) → Bool)) (hK : K.Nonempty),
        sources T = PMF.uniformOfFinset K hK ∧ 2 ^ b ≤ K.card ∧ K.card ≤ 2 ^ (b + 1)) ∧
      (∀ T, (b : ℝ) ≤ PMF.minEntropy (sources T)) ∧
      (∀ ℓ : ℕ, 0 < ℓ → ∀ ext : (Fin (b + 2) → Bool) → (Fin ℓ → Bool),
        ∃ T, (1 : ℝ) / 6 ≤ dist ((sources T).map ext)
          (PMF.uniformOfFintype (Fin ℓ → Bool))) := by
  classical
  let V := GaloisField 2 b
  let : Fintype V := Fintype.ofFinite _
  obtain ⟨hV, α, hα0, hα1⟩ := galoisField_card_and_slope b hb
  obtain ⟨hk, hs⟩ := alphabet_cardinalities hV
  let em : V ≃ (Fin b → Bool) := Fintype.equivOfCardEq (by simpa using hV)
  let ek : PaddedKey V ≃ (Fin (b + 2) → Bool) := Fintype.equivOfCardEq (by simpa using hk)
  let es : Share V ≃ (Fin (b + 1) → Bool) := Fintype.equivOfCardEq (by simpa using hs)
  exact ⟨fun T => (paddedSource T).map ek, binaryScheme hα0 hα1 em ek es,
    binaryScheme_statistical hα0 hα1 em ek es⟩

end Cslib.Crypto.Protocols.SecretSharing.ImperfectRandomness
