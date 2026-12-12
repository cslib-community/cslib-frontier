/-
Copyright (c) 2026 Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.DodisYampolskiyVRF
import Mathlib.Algebra.Algebra.Bilinear
import CslibFrontier.Crypto.Computational.DodisYampolskiyVRF.Security
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Tactic.RealizePPT
import CslibFrontierTests.Crypto.PrimeFieldGroups
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.NormNum.Prime

/-!
# Dodis–Yampolskiy VRF Correctness, Encoding, and Security Tests

Consolidated concrete VRF evaluation, `enc_structure` layout checks, and security tests.
-/

set_option linter.privateModule false

section

namespace CslibFrontierTests.Crypto.DodisYampolskiyVRF

open Cslib.Crypto.DodisYampolskiyVRF
open Cslib.Probability
open scoped ENNReal

/-- Concrete multiplicative pairing parameters over `ZMod q` with `g₁ = 1` and `g₂ = 1`. -/
def multParams (q : ℕ) : Params q (ZMod q) (ZMod q) (ZMod q) where
  pair := LinearMap.mul (ZMod q) (ZMod q)
  g₁ := 1
  g₂ := 1

/-- Degenerate zero-pairing parameters over `ZMod q` (`pair = 0`, violating left
non-degeneracy). -/
def zeroPairParams (q : ℕ) : Params q (ZMod q) (ZMod q) (ZMod q) where
  pair := 0
  g₁ := 1
  g₂ := 1

/-- Left-nondegenerate parameters over `ZMod q` with `g₁ = 0`, making `target = 0`. -/
def zeroG1Params (q : ℕ) : Params q (ZMod q) (ZMod q) (ZMod q) where
  pair := LinearMap.mul (ZMod q) (ZMod q)
  g₁ := 0
  g₂ := 1

private theorem multParams_leftNondegenerate (q : ℕ) : (multParams q).LeftNondegenerate := by
  intro a ha
  simpa [multParams] using ha

private theorem zeroG1Params_leftNondegenerate (q : ℕ) : (zeroG1Params q).LeftNondegenerate := by
  intro a ha
  simpa [zeroG1Params] using ha

private theorem multParams_target_ne_zero (q : ℕ) (hq : 1 < q) :
    (multParams q).target ≠ 0 := by
  have : Nontrivial (ZMod q) := ZMod.nontrivial_iff.mpr hq.ne'
  simp [multParams, Params.target]

/- ### Exhaustive `ZMod 7` completeness, injectivity, and negative witnesses -/

/-- Exhaustive check over all `49` `(s, x)` pairs in `ZMod 7`: completeness of `verify` and
specification of `evalWithProof`. -/
theorem zmod7_exhaustive_completeness :
    ∀ s x : ZMod 7,
      (s + x ≠ 0 →
        (multParams 7).verify ((multParams 7).pk s) x ((multParams 7).eval s x)
            ((multParams 7).proof s x) ∧
          (multParams 7).evalWithProof s x =
            some ⟨(multParams 7).eval s x, (multParams 7).proof s x⟩) ∧
      (s + x = 0 →
        (multParams 7).evalWithProof s x = none ∧
          ∀ y π : ZMod 7, ¬ (multParams 7).verify ((multParams 7).pk s) x y π) := by
  decide +kernel

/-- Exhaustive check over `ZMod 7`: `eval s` is injective on `ZMod 7`. -/
theorem zmod7_exhaustive_injectivity :
    ∀ s x₁ x₂ : ZMod 7,
      (multParams 7).eval s x₁ = (multParams 7).eval s x₂ → x₁ = x₂ := by
  decide +kernel

/-- Exact `PMF` output uniformity over `ZMod 7`: `eval 3` maps uniform valid inputs to the
uniform distribution on `(ZMod 7) \ {0}` with mass `6⁻¹` on nonzero outputs and `0` on `0`. -/
theorem zmod7_pmf_uniformity :
    (((PMF.uniformOfFinset (validInputs (3 : ZMod 7))
          (@validInputs_nonempty 7 ⟨by decide⟩ 3)).map
        ((multParams 7).eval 3)) 4 = (6 : ℝ≥0∞)⁻¹) ∧
    (((PMF.uniformOfFinset (validInputs (3 : ZMod 7))
          (@validInputs_nonempty 7 ⟨by decide⟩ 3)).map
        ((multParams 7).eval 3)) 0 = 0) := by
  have hcard : ((Finset.univ : Finset (ZMod 7)).erase 0).card = 6 := by decide
  have h4' : (4 : ZMod 7) ∈ (Finset.univ : Finset (ZMod 7)).erase 0 := by decide
  have h0' : (0 : ZMod 7) ∉ (Finset.univ : Finset (ZMod 7)).erase 0 := by decide
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hz : (multParams 7).target ≠ 0 := multParams_target_ne_zero 7 (by decide)
  have hspan : (multParams 7).nonzeroTargetSpan = (Finset.univ : Finset (ZMod 7)).erase 0 :=
    (multParams 7).nonzeroTargetSpan_eq_erase_zero (ZMod.card 7) hz
  have hmap := (multParams 7).map_eval_validInputs hz (3 : ZMod 7)
  rw [hmap]
  constructor
  · have h4 : (4 : ZMod 7) ∈ (multParams 7).nonzeroTargetSpan := hspan ▸ h4'
    rw [PMF.uniformOfFinset_apply, ite_eq_left h4, hspan, hcard]
    norm_num
  · have h0 : (0 : ZMod 7) ∉ (multParams 7).nonzeroTargetSpan := hspan ▸ h0'
    rw [PMF.uniformOfFinset_apply, ite_eq_right h0]

/- ### `ZMod 11` evaluations, witness checks, and secret-key `PMF` uniformity -/

/-- Exhaustive completeness over all `x : ZMod 11` at `s = 3`, concrete `eval`/`proof` values at
`x = 5` (`(3 + 5)⁻¹ = 7` in `ZMod 11`), and `q`-DBDHI / `q`-SDH algebraic witness identities. -/
theorem zmod11_completeness_and_witnesses :
    (∀ x : ZMod 11, x ≠ 8 →
      (multParams 11).verify ((multParams 11).pk 3) x ((multParams 11).eval 3 x)
        ((multParams 11).proof 3 x)) ∧
    (multParams 11).eval 3 5 = 7 ∧
    (multParams 11).proof 3 5 = 7 ∧
    ((3 + 5 : ZMod 11) • (multParams 11).eval 3 5 = (multParams 11).target) ∧
    ((3 + 5 : ZMod 11) • (multParams 11).proof 3 5 = (multParams 11).g₁) := by
  have hdec :
      (∀ x : ZMod 11, x ≠ 8 →
        (multParams 11).verify ((multParams 11).pk 3) x ((multParams 11).eval 3 x)
          ((multParams 11).proof 3 x)) ∧
      (multParams 11).eval 3 5 = 7 ∧
      (multParams 11).proof 3 5 = 7 := by
    decide +kernel
  refine ⟨hdec.left, hdec.right.left, hdec.right.right, ?_⟩
  have hv := hdec.left 5 (by decide)
  exact ⟨(multParams 11).dbdhi_witness_of_verify hv,
    (multParams 11).sdh_witness_of_verify (multParams_leftNondegenerate 11) hv⟩

/-- `PMF` output uniformity over secret keys for `ZMod 11` at input `x = 5`: uniform `s ≠ 6`
induces mass `10⁻¹` on `y = 2` and `0` on `y = 0`. -/
theorem zmod11_secret_pmf :
    (((PMF.uniformOfFinset (validInputs (5 : ZMod 11))
          (@validInputs_nonempty 11 ⟨by decide⟩ 5)).map
        (fun s => (multParams 11).eval s 5)) 2 = (10 : ℝ≥0∞)⁻¹) ∧
    (((PMF.uniformOfFinset (validInputs (5 : ZMod 11))
          (@validInputs_nonempty 11 ⟨by decide⟩ 5)).map
        (fun s => (multParams 11).eval s 5)) 0 = 0) := by
  have hcard : ((Finset.univ : Finset (ZMod 11)).erase 0).card = 10 := by decide
  have h2' : (2 : ZMod 11) ∈ (Finset.univ : Finset (ZMod 11)).erase 0 := by decide
  have h0' : (0 : ZMod 11) ∉ (Finset.univ : Finset (ZMod 11)).erase 0 := by decide
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  have hz : (multParams 11).target ≠ 0 := multParams_target_ne_zero 11 (by decide)
  have hspan : (multParams 11).nonzeroTargetSpan = (Finset.univ : Finset (ZMod 11)).erase 0 :=
    (multParams 11).nonzeroTargetSpan_eq_erase_zero (ZMod.card 11) hz
  have hmap := (multParams 11).map_eval_validSecrets hz (5 : ZMod 11)
  rw [hmap]
  constructor
  · have h2 : (2 : ZMod 11) ∈ (multParams 11).nonzeroTargetSpan := hspan ▸ h2'
    rw [PMF.uniformOfFinset_apply, ite_eq_left h2, hspan, hcard]
    norm_num
  · have h0 : (0 : ZMod 11) ∉ (multParams 11).nonzeroTargetSpan := hspan ▸ h0'
    rw [PMF.uniformOfFinset_apply, ite_eq_right h0]

/- ### Negative and boundary witnesses -/

/-- Negative witnesses in `ZMod 11`: forbidden point `s = 5, x = 6` (`5 + 6 = 0`) rejects all
`(y, π)`, and tampering with either `y` or `π` at `s = 3, x = 5` is rejected. -/
theorem zmod11_negative_witnesses :
    (multParams 11).evalWithProof 5 6 = none ∧
    (∀ y π : ZMod 11, ¬ (multParams 11).verify ((multParams 11).pk 5) 6 y π) ∧
    ¬ (multParams 11).verify ((multParams 11).pk 3) 5 6 7 ∧
    ¬ (multParams 11).verify ((multParams 11).pk 3) 5 7 6 := by
  decide +kernel

/-- Degenerate `zeroPairParams 7` fails `LeftNondegenerate` and breaks uniqueness even at an
admissible point `s = 1, x = 2` (`1 + 2 ≠ 0`): both `(0, 1)` and `(0, 2)` verify. -/
theorem zeroPair_breaks_uniqueness_at_admissible_input :
    ¬ (zeroPairParams 7).LeftNondegenerate ∧
    (zeroPairParams 7).verify ((zeroPairParams 7).pk 1) 2 0 1 ∧
    (zeroPairParams 7).verify ((zeroPairParams 7).pk 1) 2 0 2 := by
  refine ⟨?_, by decide, by decide⟩
  intro hnd
  have h1 : (1 : ZMod 7) = 0 := hnd 1 (by simp [zeroPairParams])
  exact (by decide : (1 : ZMod 7) ≠ 0) h1

/-- Left-nondegenerate `zeroG1Params 7` satisfies `LeftNondegenerate` with `target = 0` and breaks
uniqueness at the forbidden point `s = 3, x = 4` (`3 + 4 = 0`): both `(0, 0)` and `(1, 1)` verify,
demonstrating that `P.target ≠ 0` is strictly needed alongside `LeftNondegenerate`. -/
theorem zeroG1_leftNondegenerate_breaks_uniqueness_at_forbidden_input :
    (zeroG1Params 7).LeftNondegenerate ∧
    (zeroG1Params 7).target = 0 ∧
    (zeroG1Params 7).verify ((zeroG1Params 7).pk 3) 4 0 0 ∧
    (zeroG1Params 7).verify ((zeroG1Params 7).pk 3) 4 1 1 :=
  ⟨zeroG1Params_leftNondegenerate 7, by decide, by decide, by decide⟩

end CslibFrontierTests.Crypto.DodisYampolskiyVRF

end

section

noncomputable section

namespace CslibFrontierTests.Crypto.DodisYampolskiyVRFSecurity

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.PrimeOrderGroupFamily
open Cslib.Crypto.PairingGroupFamily Cslib.Crypto.DodisYampolskiyVRF Turing.MultiTapeTM
open CslibFrontierTests.Crypto.PrimeFieldGroups
open scoped ENNReal NNReal

/- ### Checked encoding-layout equalities and `fun_prop` composition -/

example (δ s : ℕ) : encWordSecretKey ⟨δ, s⟩ = encProd encNat encNat (δ, s) := rfl

example (baseWord pkWord : List Bool) :
    encWordPublicKey ⟨baseWord, pkWord⟩ = encProd encBits encBits (baseWord, pkWord) := rfl

example (δ s : ℕ) (baseWord pkWord : List Bool) :
    encWordKeyPair ⟨⟨δ, s⟩, ⟨baseWord, pkWord⟩⟩ =
      encProd (encProd encNat encNat) (encProd encBits encBits) ((δ, s), (baseWord, pkWord)) := rfl

example (valueWord proofWord : List Bool) :
    encWordEvalOutput ⟨valueWord, proofWord⟩ =
      encProd encBits encBits (valueWord, proofWord) := rfl

example (P : PairingGroupFamily) (n : ℕ) (d : P.G₀.Desc) (baseWord pkWord : List Bool) :
    encWordChooseInput P ⟨n, d, ⟨baseWord, pkWord⟩⟩ =
      encProd encUnary encBits
        (n, encProd P.G₀.encDesc (encProd encBits encBits) (d, (baseWord, pkWord))) := rfl

example (xStar : ℕ) (stateWord : List Bool) :
    encWordChoice ⟨xStar, stateWord⟩ = encProd encNat encBits (xStar, stateWord) := rfl

example (n : ℕ) (yStarWord stateWord : List Bool) :
    encWordGuessInput ⟨n, yStarWord, stateWord⟩ =
      encProd encUnary (encProd encBits encBits) (n, (yStarWord, stateWord)) := rfl

example (P : PairingGroupFamily) :
    IsPPTOn (encProd encUnary P.G₀.encDesc) encWordKeyPair
      (fun p => dyWordKeyGen P p.1 p.2) := by fun_prop

example (P : PairingGroupFamily) (sk : WordSecretKey) (pk : WordPublicKey) :
    ComputableInPolyTime (fun p : P.G₀.Desc × ℕ => dyWordEvalWithProof P p.1 sk pk p.2)
      (encProd P.G₀.encDesc encNat) (encSilentOption encWordEvalOutput) := by fun_prop

example (P : PairingGroupFamily) (pk : WordPublicKey) (x : ℕ) :
    ComputableInPolyTime (fun p : P.G₀.Desc × WordEvalOutput => dyWordVerify P p.1 pk x p.2)
      (encProd P.G₀.encDesc encWordEvalOutput) encBool := by fun_prop

/- ### Pairing fixture over `primeFields` -/

/-- Multiplication modulo `p` of encoded residues. -/
private def primePairEncoded : PrimeDesc × List Bool × List Bool → List Bool
  | (p, x, y) => ((ofBits x * ofBits y) % p.val).bits

/-- Symmetric pairing family over `ZMod p` (`G₀ = G₁ = GT = ZMod p` with generator `1` and pairing
`(u, v) ↦ u * v`). -/
private abbrev primePairing : PairingGroupFamily where
  G₀ := primeFields
  G₁ := primeFields.self
  GT := primeFields.self
  pair d := LinearMap.mul (ZMod d.val) (ZMod d.val)
  pair_generator _ := by simp [primeFields, self]
  pairEncoded := primePairEncoded
  pairEncoded_encode p u v := by
    have : NeZero p.val := ⟨p.property.ne_zero⟩
    simp [primePairEncoded, primeFields, self, ofBits_bits, ZMod.val_mul]
  computableInPolyTime_pairEncoded := by
    have hp := ComputableInPolyTime.id' (encIn := encDescBitsPair encPrime)
    have hxy := ComputableInPolyTime.snd' hp
    exact (ComputableInPolyTime.binary_mod'
      (ComputableInPolyTime.binary_mul'
        (Decoder.nat.computableInPolyTime.comp hxy.fst')
        (Decoder.nat.computableInPolyTime.comp hxy.snd'))
      (computableInPolyTime_val.comp hp.fst')).encoding_comp

/- ### Concrete word-level VRF execution, rejection, and uniqueness on `d5` and `d7` -/

private abbrev d5 : PrimeDesc := ⟨5, by norm_num⟩
private abbrev d7 : PrimeDesc := ⟨7, by norm_num⟩

-- On `d7` with secret `⟨δ = 2, s = 3⟩` and public key `⟨Nat.bits 2, Nat.bits 3⟩`:
-- at `x = 1`, `3 + 1 = 4`, `4⁻¹ ≡ 2 (mod 7)`, `π = 2 * 2 = 4`, `y = 4 * 1 = 4`.
example :
    dyWordEvalWithProof primePairing d7 ⟨2, 3⟩ ⟨Nat.bits 2, Nat.bits 3⟩ 1 =
      some ⟨Nat.bits 4, Nat.bits 4⟩ := by
  rw [show (⟨Nat.bits 2, Nat.bits 3⟩ : WordPublicKey) =
        ⟨primePairing.G₀.encode d7 (2 : ZMod 7), Nat.bits 3⟩ from rfl,
    dyWordEvalWithProof_eq_evalWithProof]
  dsimp only [dyParams, Params.evalWithProof, Params.eval, Params.proof, Params.target,
    primePairing, primeFields, self]
  split_ifs with h
  · exact absurd h (by decide)
  · rw [Option.map_some, Option.some.injEq, WordEvalOutput.mk.injEq]
    decide +kernel

example :
    dyWordVerify primePairing d7 ⟨Nat.bits 2, Nat.bits 3⟩ 1 ⟨Nat.bits 4, Nat.bits 4⟩ = true := by
  change dyWordVerify primePairing d7
    ⟨primePairing.G₀.encode d7 (2 : ZMod 7), primePairing.G₁.encode d7 (3 : ZMod 7)⟩ 1
    ⟨primePairing.GT.encode d7 (4 : ZMod 7), primePairing.G₀.encode d7 (4 : ZMod 7)⟩ = true
  rw [dyWordVerify_iff_verify]
  dsimp only [dyParams, Params.verify, Params.target, primePairing, primeFields, self]
  decide +kernel

-- Undefined input boundary: `3 + 4 = 7 ≡ 0 (mod 7)`, so `dyWordEvalWithProof` returns `none`.
example :
    dyWordEvalWithProof primePairing d7 ⟨2, 3⟩ ⟨Nat.bits 2, Nat.bits 3⟩ 4 = none := by
  decide

-- Tampered value or proof is rejected by `dyWordVerify`.
example :
    dyWordVerify primePairing d7 ⟨Nat.bits 2, Nat.bits 3⟩ 1 ⟨Nat.bits 5, Nat.bits 4⟩ = false ∧
      dyWordVerify primePairing d7 ⟨Nat.bits 2, Nat.bits 3⟩ 1 ⟨Nat.bits 4, Nat.bits 5⟩ =
        false := by
  rw [show (⟨Nat.bits 2, Nat.bits 3⟩ : WordPublicKey) =
        ⟨primePairing.G₀.encode d7 (2 : ZMod 7), primePairing.G₁.encode d7 (3 : ZMod 7)⟩ from rfl]
  have h5 : (Nat.bits 5 : List Bool) = primePairing.GT.encode d7 (5 : ZMod 7) := rfl
  have h4 : (Nat.bits 4 : List Bool) = primePairing.G₀.encode d7 (4 : ZMod 7) := rfl
  have h4T : (Nat.bits 4 : List Bool) = primePairing.GT.encode d7 (4 : ZMod 7) := rfl
  have h5₀ : (Nat.bits 5 : List Bool) = primePairing.G₀.encode d7 (5 : ZMod 7) := rfl
  refine ⟨?_, ?_⟩
  · rw [h5, h4, Bool.eq_false_iff, ne_eq, dyWordVerify_iff_verify]
    dsimp only [dyParams, Params.verify, Params.target, primePairing, primeFields, self]
    decide +kernel
  · rw [h4T, h5₀, Bool.eq_false_iff, ne_eq, dyWordVerify_iff_verify]
    dsimp only [dyParams, Params.verify, Params.target, primePairing, primeFields, self]
    decide +kernel

-- Completeness on `d5` via `dyWordVerify_dyWordEvalWithProof`:
-- with `⟨δ = 2, s = 1⟩` at `x = 2`, `(1 + 2)⁻¹ ≡ 2 (mod 5)`, `π = 4`, `y = 4`.
example :
    dyWordEvalWithProof primePairing d5 ⟨2, 1⟩
        ⟨primePairing.G₀.encode d5 ((2 : ZMod 5) • primePairing.G₀.generator d5),
         primePairing.G₁.encode d5 ((1 : ZMod 5) • primePairing.G₁.generator d5)⟩ 2 =
      some ⟨Nat.bits 4, Nat.bits 4⟩ ∧
      dyWordVerify primePairing d5
        ⟨primePairing.G₀.encode d5 ((2 : ZMod 5) • primePairing.G₀.generator d5),
         primePairing.G₁.encode d5 ((1 : ZMod 5) • primePairing.G₁.generator d5)⟩
        2 ⟨Nat.bits 4, Nat.bits 4⟩ = true := by
  have hev :
      dyWordEvalWithProof primePairing d5 ⟨2, 1⟩
        ⟨primePairing.G₀.encode d5 ((2 : ZMod 5) • primePairing.G₀.generator d5),
         primePairing.G₁.encode d5 ((1 : ZMod 5) • primePairing.G₁.generator d5)⟩ 2 =
        some ⟨Nat.bits 4, Nat.bits 4⟩ := by
    rw [dyWordEvalWithProof_eq_evalWithProof]
    dsimp only [dyParams, Params.evalWithProof, Params.eval, Params.proof, Params.target,
      primePairing, primeFields, self]
    split_ifs with h
    · exact absurd h (by decide)
    · rw [Option.map_some, Option.some.injEq, WordEvalOutput.mk.injEq]
      decide +kernel
  exact ⟨hev, dyWordVerify_dyWordEvalWithProof primePairing d5 ⟨2, 1⟩ _ (by decide) 2 hev⟩

-- Identity-base boundary (malformed key with `g₀' = 0`): `dyWordVerify` rejects `⟨0, -2 • g₁⟩` at
-- `x = 2` even for pairs `⟨y, π⟩` with `y = pair π g₁` that satisfy both pairing checks.
example :
    dyWordVerify primePairing d5
      ⟨primePairing.G₀.encode d5 0,
       primePairing.G₁.encode d5 ((-(2 : ZMod 5)) • primePairing.G₁.generator d5)⟩
      2 ⟨primePairing.GT.encode d5 (1 : ZMod 5), primePairing.G₀.encode d5 (1 : ZMod 5)⟩ =
      false ∧
    dyWordVerify primePairing d5
      ⟨primePairing.G₀.encode d5 0,
       primePairing.G₁.encode d5 ((-(2 : ZMod 5)) • primePairing.G₁.generator d5)⟩
      2 ⟨primePairing.GT.encode d5 0, primePairing.G₀.encode d5 0⟩ =
      false :=
  ⟨Bool.eq_false_iff.mpr <| (dyWordVerify_iff_verify primePairing d5 0 _ 2 _ _).not.mpr
    (fun ⟨h0, _⟩ => h0 rfl),
    Bool.eq_false_iff.mpr <| (dyWordVerify_iff_verify primePairing d5 0 _ 2 _ _).not.mpr
    (fun ⟨h0, _⟩ => h0 rfl)⟩

/- ### Nonvacuity of `PairingGroupFamily.QDBDHI` -/

/-- **`q`-DBDHI fails for every fixed pairing group**, as an immediate corollary of
`QDBDHI.negligible_expected_inv_order`. -/
private theorem not_qDbdhi_const (P : PairingGroupFamily) (degree : ℕ → ℕ) (d : P.G₀.Desc) :
    ¬ P.QDBDHI degree fun _ => PMF.pure d := fun hQDBDHI =>
  not_negligible_const (inv_ne_zero (Nat.cast_ne_zero.mpr (P.G₀.prime_order d).ne_zero)) <|
    hQDBDHI.negligible_expected_inv_order.congr fun _ => by
      simp [PMF.pure_apply, ENNReal.toNNReal_inv, ENNReal.toNNReal_natCast]

/- ### Adaptive PPT VRF adversary and asymptotic instantiation -/

/-- Adaptive VRF adversary making one evaluation oracle query on `0`, adapting `xStar ∈ {1, 2}`
from the oracle reply, threading `pk.baseWord` and oracle response bits into `stateWord`, and
reading `(yStarWord, stateWord)` in `guess`. -/
private def queryVrfAdversary (P : PairingGroupFamily) : VRFAdversary P where
  choose _ _ pk := do
    let resp ← List.take 1 <$> ProbOracleComp.query ((), [])
    return ⟨if resp.headD false then 2 else 1, List.take 1 pk.baseWord ++ resp⟩
  guess _ yStarWord stateWord := pure (yStarWord.headD false == stateWord.headD false)

private theorem queryVrfAdversary_isPPT (P : PairingGroupFamily) :
    (queryVrfAdversary P).IsPPT := by
  have _ := ComputableInPolyTime.headD (encA := encBool) (encL := encBits) false
  exact ⟨by realize_ppt [queryVrfAdversary], by realize_ppt [queryVrfAdversary]⟩

private theorem exists_bertrandPrime (n : ℕ) : ∃ p, p.Prime ∧ 2 ^ n < p ∧ p ≤ 2 * 2 ^ n :=
  Nat.exists_prime_lt_and_le_two_mul (2 ^ n) (pow_ne_zero n two_ne_zero)

private def bertrandPrime (n : ℕ) : primePairing.G₀.Desc :=
  ⟨(exists_bertrandPrime n).choose, (exists_bertrandPrime n).choose_spec.1⟩

/-- PPT distinguisher breaking `primePairing.QDBDHI` even under super-polynomial prime growth
(`bertrandPrime n > 2^n`), because `primePairing` encodes group elements as binary residues so
`pairEncoded` computes `((ofBits z * ofBits u₁) % p).bits`. -/
private def primePairingDbdhiBreaker : primePairing.QDBDHIDistinguisher :=
  fun _ d _ u₁ z =>
    pure (primePairEncoded (d, primePairing.GT.encode d z, primePairing.G₁.encode d u₁) == [true])

private theorem primePairingDbdhiBreaker_isPPT : primePairingDbdhiBreaker.IsPPT := by
  have hp := primePairing.computableInPolyTime_pairEncoded.comp
    ((primePairing.encQDBDHIInput_groupParameters_polyTime .id').prod
      ((primePairing.encQDBDHIInput_targetChallenge_polyTime .id').prod
        (primePairing.encQDBDHIInput_leftOne_polyTime .id')))
  refine (hp.beq (.const [true])).isPPTOn.congr fun x => ?_
  simp [primePairingDbdhiBreaker, ProbComp.eval_pure]

/-- `primePairing` violates `QDBDHI` even with exponentially growing `bertrandPrime n > 2 ^ n`. -/
example : ¬ primePairing.QDBDHI (fun n => n + 1) fun n => PMF.pure (bertrandPrime n) := by
  intro hQDBDHI
  have hneg := hQDBDHI primePairingDbdhiBreaker primePairingDbdhiBreaker_isPPT
  have hev : ∀ᶠ n in Filter.atTop, (3 / 5 : ℝ≥0) ≤ Game.advantage
      (primePairing.qDbdhiRealGame (fun n => n + 1)
        (fun n => PMF.pure (bertrandPrime n)) primePairingDbdhiBreaker n)
      (primePairing.qDbdhiRandomGame (fun n => n + 1)
        (fun n => PMF.pure (bertrandPrime n)) primePairingDbdhiBreaker n) := by
    filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    set d := bertrandPrime n
    have hp4 : 4 < d.val := lt_of_le_of_lt
      (Nat.pow_le_pow_right (by decide : 0 < 2) hn) (exists_bertrandPrime n).choose_spec.2.1
    have : Fact d.val.Prime := ⟨d.property⟩
    have : NeZero d.val := ⟨d.property.ne_zero⟩
    have hmul_eq : ∀ α β : ZMod d.val,
        (primePairEncoded (d, (β • (1 : ZMod d.val)).val.bits,
          (α • (1 : ZMod d.val)).val.bits) == [true]) = decide (β * α = 1) := by
      intro α β
      simp only [primePairEncoded, smul_eq_mul, mul_one, ofBits_bits, ← ZMod.val_mul]
      change (Nat.bits (β * α).val == Nat.bits 1) = decide (β * α = 1)
      rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
      exact ⟨fun h =>
          ZMod.val_injective d.val ((encNat.injective h).trans (ZMod.val_one d.val).symm),
        fun h => by rw [h, ZMod.val_one d.val]⟩
    have hreal : Game.succProbability (primePairing.qDbdhiRealGame (fun n => n + 1)
        (fun n => PMF.pure (bertrandPrime n)) primePairingDbdhiBreaker n) =
        ((d.val - 1 : ℕ) : ℝ≥0) * (d.val : ℝ≥0)⁻¹ := by
      have h : (primePairing.qDbdhiRealGame (fun n => n + 1)
          (fun n => PMF.pure (bertrandPrime n)) primePairingDbdhiBreaker n) true =
          ((d.val - 1 : ℕ) : ℝ≥0∞) * (d.val : ℝ≥0∞)⁻¹ := by
        simp only [PairingGroupFamily.qDbdhiRealGame, d, PMF.monad_bind_eq_bind, PMF.pure_bind,
          primePairingDbdhiBreaker, primePairing, primeFields, self, ProbComp.eval_pure, hmul_eq]
        rw [PMF.bind_apply, tsum_fintype,
          ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod d.val))]
        have h0 : PMF.uniformOfFintype (ZMod d.val) 0 *
            (PMF.pure (decide ((0 : ZMod d.val)⁻¹ * 0 = 1))) true = 0 := by simp
        have hsum : (∑ α ∈ Finset.univ.erase (0 : ZMod d.val),
            PMF.uniformOfFintype (ZMod d.val) α * (PMF.pure (decide (α⁻¹ * α = 1))) true) =
            ∑ _α ∈ Finset.univ.erase (0 : ZMod d.val), (d.val : ℝ≥0∞)⁻¹ := by
          refine Finset.sum_congr rfl fun α hα => ?_
          simp [PMF.uniformOfFintype_apply, ZMod.card, inv_mul_cancel₀ (Finset.ne_of_mem_erase hα)]
        rw [h0, zero_add, hsum, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, ZMod.card, nsmul_eq_mul]
      simp [Game.succProbability, h]
    have hrand : Game.succProbability (primePairing.qDbdhiRandomGame (fun n => n + 1)
        (fun n => PMF.pure (bertrandPrime n)) primePairingDbdhiBreaker n) ≤
        (d.val : ℝ≥0)⁻¹ := by
      have h : (primePairing.qDbdhiRandomGame (fun n => n + 1)
          (fun n => PMF.pure (bertrandPrime n)) primePairingDbdhiBreaker n) true ≤
          (d.val : ℝ≥0∞)⁻¹ := by
        simp only [PairingGroupFamily.qDbdhiRandomGame, d, PMF.monad_bind_eq_bind, PMF.pure_bind,
          primePairingDbdhiBreaker, primePairing, primeFields, self, ProbComp.eval_pure, hmul_eq]
        rw [PMF.bind_apply, tsum_fintype]
        refine (Finset.sum_le_sum (g := fun _ => (d.val : ℝ≥0∞)⁻¹ * (d.val : ℝ≥0∞)⁻¹)
          fun α _ => ?_).trans_eq ?_
        · rw [PMF.uniformOfFintype_apply, ZMod.card]
          refine mul_le_mul_of_nonneg_left ?_ zero_le
          rw [PMF.bind_apply, tsum_fintype]
          by_cases hα : α = 0
          · simp [hα]
          · refine le_of_eq <| (Finset.sum_eq_single α⁻¹ ?_ (by simp)).trans ?_
            · intro β _ hβ
              have hne : β * α ≠ 1 := fun h => hβ (eq_inv_of_mul_eq_one_left h)
              simp [hne]
            · simp [PMF.uniformOfFintype_apply, ZMod.card, inv_mul_cancel₀ hα, d]
        · simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, ← mul_assoc]
          rw [ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr d.property.ne_zero)
            (ENNReal.natCast_ne_top _), one_mul]
      simpa using ENNReal.toNNReal_mono (by simp [d.property.ne_zero]) h
    rw [← NNReal.coe_le_coe, Game.coe_advantage]
    have hsub : (3 / 5 : ℝ) ≤ ((d.val : ℝ) - 1) * (d.val : ℝ)⁻¹ - (d.val : ℝ)⁻¹ := by
      rw [← sub_one_mul, le_mul_inv_iff₀ (Nat.cast_pos.mpr d.property.pos)]
      have hd5 : (5 : ℝ) ≤ d.val := by exact_mod_cast (by omega : 5 ≤ d.val)
      linarith
    have hrand_r : (Game.succProbability (primePairing.qDbdhiRandomGame (fun n => n + 1)
        (fun n => PMF.pure (bertrandPrime n)) primePairingDbdhiBreaker n) : ℝ) ≤ (d.val : ℝ)⁻¹ := by
      exact_mod_cast hrand
    have hreal_r : (Game.succProbability (primePairing.qDbdhiRealGame (fun n => n + 1)
        (fun n => PMF.pure (bertrandPrime n)) primePairingDbdhiBreaker n) : ℝ) =
        ((d.val : ℝ) - 1) * (d.val : ℝ)⁻¹ := by
      have hcoe := congrArg (fun x : ℝ≥0 => (x : ℝ)) hreal
      rwa [NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_inv, NNReal.coe_natCast,
        Nat.cast_sub (by omega : 1 ≤ d.val), Nat.cast_one] at hcoe
    exact hsub.trans ((sub_le_sub (le_of_eq hreal_r.symm) hrand_r).trans (le_abs_self _))
  exact absurd
    (le_of_tendsto_of_tendsto tendsto_const_nhds (by simpa using hneg 0) hev) (by norm_num)

-- Asymptotic VRF security instantiation for `queryVrfAdversary` over an arbitrary
-- `PairingGroupFamily` and parameter law `setup` satisfying `P.QDBDHI`.
example (P : PairingGroupFamily) (setup : ℕ → PMF P.G₀.Desc)
    (hQDBDHI : P.QDBDHI (fun n => n + 1) setup) :
    Negligible fun n => Game.advantage
      (dyVrfRealGame P (fun n => n + 1) setup (queryVrfAdversary P) n)
      (dyVrfIdealGame P (fun n => n + 1) setup (queryVrfAdversary P) n) := by
  have hB : ComputableInPolyTime (fun n : ℕ => n + 1) encUnary encUnary :=
    ComputableInPolyTime.unary_add' ComputableInPolyTime.id' (.const 1)
  have hdeg : ∀ᶠ n in Filter.atTop, n + 1 ≤ n + 1 :=
    Filter.Eventually.of_forall fun _ => le_rfl
  exact QDBDHI.dyVrfPreChallengeSecure P hB hdeg hQDBDHI
    (queryVrfAdversary P) (queryVrfAdversary_isPPT P)

end CslibFrontierTests.Crypto.DodisYampolskiyVRFSecurity

end

end
