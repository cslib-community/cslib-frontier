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
The theorem also asserts a constant field-operation bound for sharing and reconstruction,
which remains open and is tracked in
[issue #2524](https://github.com/cslib-community/cslib-frontier/issues/2524).

## Main results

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
    (α : V) (hrec : ∀ m k, reconstruct α (paddedFirst m k) (paddedSecond α m k) = m)
    (hprivacy : ∀ T m m', (paddedSource T).map (paddedFirst m) =
      (paddedSource T).map (paddedFirst m') ∧
      (paddedSource T).map (paddedSecond α m) = (paddedSource T).map (paddedSecond α m')) :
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
    exact hrec m k
  view_indist P hP J hJ m m' := by
    obtain ⟨T, rfl⟩ := hP
    have hne := hJ ∘ (AccessStructure.all_authorized_iff_eq_univ J).mpr
    have hcard : J.card ≤ 1 := by
      have hlt := card_lt_card (ssubset_univ_iff.mpr hne)
      simp only [card_univ, Fintype.card_bool] at hlt
      omega
    obtain ⟨j, hj⟩ : ∃ j : Bool, ∀ i ∈ J, i = j := by
      by_cases h : J.Nonempty
      · obtain ⟨j, hj⟩ := h
        exact ⟨j, fun i hi => (card_le_one.mp hcard) i hi j hj⟩
      · exact ⟨false, fun i hi => (h ⟨i, hi⟩).elim⟩
    have hv (m : V) : AccessStructure.viewDistOf (paddedSource T)
        (fun k m i => if i then paddedSecond α m k else paddedFirst m k) J m =
        ((paddedSource T).map (if j then paddedSecond α m else paddedFirst m)).map
          (fun x (_ : J) => x) := by
      rw [AccessStructure.viewDistOf, PMF.map_comp]
      congr 1
      funext k i
      rw [hj i.val i.property]
      cases j <;> rfl
    change AccessStructure.viewDistOf _ _ _ _ = _
    rw [hv m, hv m']
    cases j
    · exact congrArg (PMF.map _) (hprivacy T m m').1
    · exact congrArg (PMF.map _) (hprivacy T m m').2

/-- Statistical component of [Aggarwal2026STOC], Theorem 1.1, on literal bit-string alphabets.
The theorem gives the flat support sizes and covers every positive extractor output length.
The fixed bit bijections are noncomputable. The cited constant field-operation bound for
sharing and reconstruction remains open in
[issue #2524](https://github.com/cslib-community/cslib-frontier/issues/2524). -/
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
  have hcard : Fintype.card V = 2 ^ b := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 b (by omega)]
  obtain ⟨hk, hs, α, hrec, hprivacy, hent, _⟩ := sharing_at_bit_size hb hcard
  let em : V ≃ (Fin b → Bool) := Fintype.equivOfCardEq (by simpa using hcard)
  let ek : PaddedKey V ≃ (Fin (b + 2) → Bool) :=
    Fintype.equivOfCardEq (by simpa using hk)
  let es : Share V ≃ (Fin (b + 1) → Bool) :=
    Fintype.equivOfCardEq (by simpa using hs)
  let sources (T : Finset V) := (paddedSource T).map ek
  let scheme := paddedScheme α hrec hprivacy
  let withKeys := scheme.comapKey ek.symm (Set.range sources) (by
    rintro _ ⟨T, rfl⟩
    refine ⟨T, ?_⟩
    simp only [sources, PMF.map_comp, show ek.symm ∘ ek = id from funext ek.symm_apply_apply,
      PMF.map_id])
  let bits := (withKeys.restrictSecret em.symm em em.apply_symm_apply).mapShare fun _ => es
  refine ⟨sources, bits, rfl, rfl, ?_, ?_, ?_⟩
  · intro T
    let K := (paddedKeys T).image ek
    have hK : K.Nonempty := (paddedKeys_nonempty T).image ek
    refine ⟨K, hK, ?_, ?_, ?_⟩
    · have hsource : paddedSource T = PMF.uniformOfFinset (paddedKeys T)
          (paddedKeys_nonempty T) := by
        ext w
        rw [paddedSource_apply, PMF.uniformOfFinset_apply]
        split_ifs <;> rfl
      exact (congrArg (PMF.map ek) hsource).trans
        (PMF.map_uniformOfFinset_of_injOn _ _ ek.injective.injOn)
    · change 2 ^ b ≤ ((paddedKeys T).image ek).card
      rw [Finset.card_image_of_injective _ ek.injective, card_paddedKeys, hcard]
      have ht := Finset.card_le_univ T
      rw [hcard] at ht
      omega
    · change ((paddedKeys T).image ek).card ≤ 2 ^ (b + 1)
      rw [Finset.card_image_of_injective _ ek.injective, card_paddedKeys, hcard, pow_succ]
      omega
  · intro T
    apply (PMF.le_minEntropy_iff _).mpr
    intro w
    rw [show sources T w = paddedSource T (ek.symm w) from PMF.map_equiv_apply _ _ _]
    exact (PMF.le_minEntropy_iff _).mp (hent T) _
  · intro ℓ hℓ ext
    let e : (Fin ℓ → Bool) ≃ Bool × (Fin (ℓ - 1) → Bool) :=
      (Equiv.cast (congrArg (fun n => Fin n → Bool) (by omega : ℓ = (ℓ - 1) + 1))).trans
        (Fin.consEquiv (fun _ : Fin ((ℓ - 1) + 1) => Bool)).symm
    obtain ⟨T, hT⟩ := padded_no_product_extractor (fun k : PaddedKey V => e (ext (ek k)))
    have hm := PMF.dist_map_le ((sources T).map ext)
      (PMF.uniformOfFintype (Fin ℓ → Bool)) e
    rw [PMF.uniformOfFintype_map_equiv] at hm
    refine ⟨T, ?_⟩
    have hT' : (1 : ℝ) / 6 ≤ dist (((sources T).map ext).map e)
        (PMF.uniformOfFintype (Bool × (Fin (ℓ - 1) → Bool))) := by
      simpa only [sources, PMF.map_comp, Function.comp_def] using hT
    exact hT'.trans hm

end Cslib.Crypto.Protocols.SecretSharing.ImperfectRandomness
