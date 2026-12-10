/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.LWE.Module
public import CslibFrontier.Crypto.Computational.RLWE.CKKS.Eval

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.UniformRelabel

/-!
# CKKS Single-Ciphertext Indistinguishability from Rank-1 Module-LWE

Formalizes concrete and asymptotic single-ciphertext, fixed-two-message symmetric eavesdropping
indistinguishability for CKKS [CheonKimKimSong2017] over `Negacyclic (ZMod q) d` directly from
rank-1 Module-LWE [LyubashevskyPeikertRegev2010]:

1. **Rank-1 Module-LWE ciphertext law and concrete one-time bound (`ciphertextLaw`,
   `ciphertextLaw_eq_encrypt`, `ciphertextLaw_eq_moduleLWE_map`, `oneTime_advantage_le`)**:
   shifting a rank-1 Module-LWE sample `(a, b) ↦ (a, b + castPoly m)` is a bijection on
   `Ciphertext d q` for any `[NeZero q]` and arbitrary secret/error distributions, bounding
   single-ciphertext distinguishing advantage between two fixed encoded plaintexts `m₀, m₁` by
   twice the rank-1 `ModuleLWE.advantage`.
2. **Asymptotic single-ciphertext indistinguishability (`msgCoeffs`, `encodeCiphertext`,
   `encodedEnsemble`, `oneTime_indistinguishable_of_moduleLWEWith`,
   `oneTime_indistinguishable_of_moduleLWE`)**: realizes ciphertext shifting on
   `ModuleLWE.encodeSample` words in strict polynomial time (`ComputableInPolyTime`) and derives
   `ComputationallyIndistinguishable` single-ciphertext ensembles from rank-1
   `DecisionModuleLWEWith` / `DecisionModuleLWE`.

## Scope

All security statements here prove **single-ciphertext, fixed-two-message symmetric eavesdropping
indistinguishability** against uniform strict-PPT word distinguishers, with no public key, no
relinearization/rotation evaluation keys in the adversary view, no chosen-plaintext encryption
oracle, and no adversary message choice (not full IND-CPA). Secret and error distributions are
parameterized by the caller (`DecisionModuleLWEWith`); correctness requires short secrets/errors
whose bounds are separate from the uniform-secret specialization
`oneTime_indistinguishable_of_moduleLWE`.

## Main definitions

* `Cslib.Crypto.RLWE.CKKS.pairToCtEquiv`, `Cslib.Crypto.RLWE.CKKS.shiftCt`,
  `Cslib.Crypto.RLWE.CKKS.polyLaw`, `Cslib.Crypto.RLWE.CKKS.uniformCiphertext`,
  `Cslib.Crypto.RLWE.CKKS.ciphertextLaw`.
* `Cslib.Crypto.RLWE.CKKS.msgCoeffs`, `Cslib.Crypto.RLWE.CKKS.encodeCiphertext`,
  `Cslib.Crypto.RLWE.CKKS.encodedEnsemble`.

## Main results

* `Cslib.Crypto.RLWE.CKKS.ciphertextLaw_eq_encrypt`,
  `Cslib.Crypto.RLWE.CKKS.ciphertextLaw_eq_moduleLWE_map`,
  `Cslib.Crypto.RLWE.CKKS.uniform_map_shiftCt`, `Cslib.Crypto.RLWE.CKKS.oneTime_advantage_le`.
* `Cslib.Crypto.RLWE.CKKS.oneTime_indistinguishable_of_moduleLWEWith`,
  `Cslib.Crypto.RLWE.CKKS.oneTime_indistinguishable_of_moduleLWE`.

## References

* [J. H. Cheon, A. Kim, M. Kim, and Y. Song, *Homomorphic Encryption for Arithmetic of Approximate
  Numbers*][CheonKimKimSong2017]
* [V. Lyubashevsky, C. Peikert, and O. Regev, *On Ideal Lattices and Learning with Errors over
  Rings*][LyubashevskyPeikertRegev2010]
-/

public section

namespace Cslib.Crypto.RLWE.CKKS

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Rank-1 Module-LWE Ciphertext Law and Concrete One-Time Bound -/

/-- Identification of rank-1, single-sample `(1 × 1)` Module-LWE pairs with `Ciphertext d q`. -/
@[expose] def pairToCtEquiv (d q : ℕ) :
    (Matrix (Fin 1) (Fin 1) (Fin d → ZMod q) × (Fin 1 → Fin d → ZMod q)) ≃ Ciphertext d q where
  toFun p := ⟨Negacyclic.ofCoeffs (p.1 0 0), Negacyclic.ofCoeffs (p.2 0)⟩
  invFun ct := (Matrix.of fun _ _ => ct.mask.coeffs, fun _ => ct.body.coeffs)
  left_inv p := Prod.ext (Matrix.ext fun i j => by fin_cases i; fin_cases j; rfl)
    (funext fun i => by fin_cases i; rfl)
  right_inv _ := rfl

/-- Shift an RLWE ciphertext `(mask, body)` by a modular polynomial `m`:
`(mask, body) ↦ (mask, body + m)`. -/
@[expose] def shiftCt {d q : ℕ} (m : Negacyclic (ZMod q) d)
    (ct : Ciphertext d q) : Ciphertext d q :=
  ⟨ct.mask, ct.body + m⟩

private def shiftCtEquiv {d q : ℕ} (m : Negacyclic (ZMod q) d) :
    Ciphertext d q ≃ Ciphertext d q where
  toFun := shiftCt m
  invFun ct := ⟨ct.mask, ct.body - m⟩
  left_inv ct := by simp [shiftCt]
  right_inv ct := by simp [shiftCt]

private def shiftSample {d q : ℕ} (m : Negacyclic (ZMod q) d)
    (p : Matrix (Fin 1) (Fin 1) (Fin d → ZMod q) × (Fin 1 → Fin d → ZMod q)) :
    Matrix (Fin 1) (Fin 1) (Fin d → ZMod q) × (Fin 1 → Fin d → ZMod q) :=
  (pairToCtEquiv d q).symm (shiftCt m (pairToCtEquiv d q p))

/-- Lift a rank-1 `ModuleLWE` vector law to `Negacyclic (ZMod q) d`. -/
noncomputable abbrev polyLaw {d q : ℕ} (L : PMF (Fin 1 → Fin d → ZMod q)) :
    PMF (Negacyclic (ZMod q) d) :=
  L.map fun v => Negacyclic.ofCoeffs (v 0)

/-- Uniform distribution over `Ciphertext d q`. -/
noncomputable def uniformCiphertext (d q : ℕ) [NeZero q] : PMF (Ciphertext d q) :=
  (PMF.uniformOfFintype (Negacyclic (ZMod q) d × Negacyclic (ZMod q) d)).map fun p => ⟨p.1, p.2⟩

theorem uniformCiphertext_eq (d q : ℕ) [NeZero q] :
    uniformCiphertext d q =
      (PMF.uniformOfFintype (Negacyclic (ZMod q) d × Negacyclic (ZMod q) d)).map
        fun p => ⟨p.1, p.2⟩ := by rfl

/-- Distribution of a CKKS ciphertext `⟨a, a * s + e + castPoly m⟩` encrypting `m`. -/
noncomputable def ciphertextLaw {d q : ℕ} [NeZero q]
    (secretLaw errorLaw : PMF (Negacyclic (ZMod q) d))
    (m : Negacyclic ℤ d) : PMF (Ciphertext d q) := do
  let s ← secretLaw
  let a ← PMF.uniformOfFintype (Negacyclic (ZMod q) d)
  let e ← errorLaw
  return ⟨a, a * s + e + castPoly m⟩

theorem ciphertextLaw_eq {d q : ℕ} [NeZero q]
    (secretLaw errorLaw : PMF (Negacyclic (ZMod q) d)) (m : Negacyclic ℤ d) :
    ciphertextLaw secretLaw errorLaw m = do
      let s ← secretLaw
      let a ← PMF.uniformOfFintype (Negacyclic (ZMod q) d)
      let e ← errorLaw
      return ⟨a, a * s + e + castPoly m⟩ := by rfl

/-- `ciphertextLaw` with integer-cast errors agrees with sampling `s`, uniform `a`, and integer
error `e`, then applying `CKKS.encrypt`. -/
theorem ciphertextLaw_eq_encrypt {d q : ℕ} [NeZero q]
    (secretLaw : PMF (Negacyclic (ZMod q) d)) (errorIntLaw : PMF (Negacyclic ℤ d))
    (m : Negacyclic ℤ d) :
    ciphertextLaw secretLaw (errorIntLaw.map castPoly) m = do
      let s ← secretLaw
      let a ← PMF.uniformOfFintype (Negacyclic (ZMod q) d)
      let e ← errorIntLaw
      return encrypt s a m e := by
  simp only [ciphertextLaw, encrypt_eq, pmf_norm]
  refine congrArg (PMF.bind _) (funext fun s => congrArg (PMF.bind _) (funext fun a =>
    congrArg (PMF.bind _) (funext fun e => congrArg PMF.pure ?_)))
  congr 1
  ring

private theorem uniform_map_mat {d q : ℕ} [NeZero q] :
    (PMF.uniformOfFintype (Matrix (Fin 1) (Fin 1) (Fin d → ZMod q))).map
        (fun A => Negacyclic.ofCoeffs (A 0 0)) =
      PMF.uniformOfFintype (Negacyclic (ZMod q) d) := by
  let eMat : Matrix (Fin 1) (Fin 1) (Fin d → ZMod q) ≃ Negacyclic (ZMod q) d :=
    { toFun := fun A => Negacyclic.ofCoeffs (A 0 0)
      invFun := fun a => Matrix.of fun _ _ => a.coeffs
      left_inv := fun A => Matrix.ext fun i j => by fin_cases i; fin_cases j; rfl
      right_inv := fun _ => rfl }
  exact PMF.uniformOfFintype_map_equiv eMat

private theorem ofCoeffs_sample_one {d q : ℕ}
    (A : Matrix (Fin 1) (Fin 1) (Fin d → ZMod q)) (s e : Fin 1 → Fin d → ZMod q) :
    Negacyclic.ofCoeffs (ModuleLWE.sample A s e 0) =
      Negacyclic.ofCoeffs (A 0 0) * Negacyclic.ofCoeffs (s 0) + Negacyclic.ofCoeffs (e 0) := by
  ext i
  simp [ModuleLWE.sample, moduleSISMap]

private theorem uniform_map_shiftSample {d q : ℕ} [NeZero q] (m : Negacyclic (ZMod q) d) :
    (PMF.uniformOfFintype
        (Matrix (Fin 1) (Fin 1) (Fin d → ZMod q) × (Fin 1 → Fin d → ZMod q))).map
        (shiftSample m) =
      PMF.uniformOfFintype
        (Matrix (Fin 1) (Fin 1) (Fin d → ZMod q) × (Fin 1 → Fin d → ZMod q)) :=
  PMF.uniformOfFintype_map_equiv
    (((pairToCtEquiv d q).trans (shiftCtEquiv m)).trans (pairToCtEquiv d q).symm)

/-- CKKS-to-ModuleLWE law identity: pushing forward rank-1 `ModuleLWE.sampleLaw` through
`(a, b) ↦ (a, b + castPoly m)` yields `ciphertextLaw` for any modulus `q`. -/
theorem ciphertextLaw_eq_moduleLWE_map {d q : ℕ} [NeZero q]
    (secretLaw errorLaw : PMF (Fin 1 → Fin d → ZMod q)) (m : Negacyclic ℤ d) :
    ciphertextLaw (polyLaw secretLaw) (polyLaw errorLaw) m =
      (ModuleLWE.sampleLaw secretLaw errorLaw).map
        (fun p => shiftCt (castPoly m) (pairToCtEquiv d q p)) := by
  unfold ciphertextLaw ModuleLWE.sampleLaw
  simp only [pmf_norm]
  refine congrArg (PMF.bind _) (funext fun s => ?_)
  rw [← uniform_map_mat, PMF.bind_map]
  dsimp only [Function.comp_def]
  refine congrArg (PMF.bind _) (funext fun A =>
    congrArg (PMF.bind _) (funext fun e => congrArg PMF.pure ?_))
  change (⟨Negacyclic.ofCoeffs (A 0 0),
      Negacyclic.ofCoeffs (A 0 0) * Negacyclic.ofCoeffs (s 0) + Negacyclic.ofCoeffs (e 0) +
        castPoly m⟩ : Ciphertext d q) =
    ⟨Negacyclic.ofCoeffs (A 0 0), Negacyclic.ofCoeffs (ModuleLWE.sample A s e 0) + castPoly m⟩
  rw [ofCoeffs_sample_one]

/-- Pushing forward a uniform rank-1 pair under `shiftCt m` yields `uniformCiphertext`. -/
theorem uniform_map_shiftCt {d q : ℕ} [NeZero q] (m : Negacyclic (ZMod q) d) :
    (PMF.uniformOfFintype
        (Matrix (Fin 1) (Fin 1) (Fin d → ZMod q) × (Fin 1 → Fin d → ZMod q))).map
        (fun p => shiftCt m (pairToCtEquiv d q p)) =
      uniformCiphertext d q := by
  unfold uniformCiphertext
  let eProd : Ciphertext d q ≃ Negacyclic (ZMod q) d × Negacyclic (ZMod q) d :=
    { toFun := fun ct => (ct.mask, ct.body)
      invFun := fun p => ⟨p.1, p.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  relabel_uniform ((pairToCtEquiv d q).trans ((shiftCtEquiv m).trans eProd))

/-- Concrete single-ciphertext, fixed-two-message symmetric distinguishing advantage bound for CKKS
from rank-1 `ModuleLWE`, valid for any modulus `q` and arbitrary secret/error distributions. -/
theorem oneTime_advantage_le {d q : ℕ} [NeZero q]
    (secretLaw errorLaw : PMF (Fin 1 → Fin d → ZMod q)) (m₀ m₁ : Negacyclic ℤ d)
    (D : Ciphertext d q → ProbComp Bool) :
    Game.advantage
        ((ciphertextLaw (polyLaw secretLaw) (polyLaw errorLaw) m₀).bind fun ct =>
          ProbComp.eval (D ct))
        ((ciphertextLaw (polyLaw secretLaw) (polyLaw errorLaw) m₁).bind fun ct =>
          ProbComp.eval (D ct)) ≤
      ModuleLWE.advantage secretLaw errorLaw (fun A b =>
        D (shiftCt (castPoly m₀) (pairToCtEquiv d q (A, b)))) +
      ModuleLWE.advantage secretLaw errorLaw (fun A b =>
        D (shiftCt (castPoly m₁) (pairToCtEquiv d q (A, b)))) := by
  have hgame (m : Negacyclic ℤ d) :
      (ciphertextLaw (polyLaw secretLaw) (polyLaw errorLaw) m).bind
          (fun ct => ProbComp.eval (D ct)) =
        ModuleLWE.realGame secretLaw errorLaw (fun A b =>
          D (shiftCt (castPoly m) (pairToCtEquiv d q (A, b)))) := by
    rw [ciphertextLaw_eq_moduleLWE_map]
    simp only [ModuleLWE.realGame, ModuleLWE.eval_realExperiment, ModuleLWE.sampleLaw]
    pmf_swap
  have hhop (m : Negacyclic ℤ d) :
      Game.advantage
          (ModuleLWE.realGame secretLaw errorLaw (fun A b =>
            D (shiftCt (castPoly m) (pairToCtEquiv d q (A, b)))))
          ((uniformCiphertext d q).bind fun ct => ProbComp.eval (D ct)) ≤
        ModuleLWE.advantage secretLaw errorLaw (fun A b =>
          D (shiftCt (castPoly m) (pairToCtEquiv d q (A, b)))) := by
    have hrand : (uniformCiphertext d q).bind (fun ct => ProbComp.eval (D ct)) =
        ModuleLWE.randomGame (fun A b =>
          D (shiftCt (castPoly m) (pairToCtEquiv d q (A, b)))) := by
      rw [← uniform_map_shiftCt (castPoly m), PMF.bind_map, ModuleLWE.randomGame_eq]
      rfl
    rw [hrand]
    exact le_rfl
  rw [hgame m₀, hgame m₁]
  game_trans using [hhop m₀, hhop m₁]

/-! ### Asymptotic Single-Ciphertext Indistinguishability from Rank-1 Module-LWE -/

/-- Canonical residue list of `castPoly (q := q) m` for rank-1 `flattenPolyVec`. -/
@[expose] def msgCoeffs {d : ℕ} (q : ℕ) (m : Negacyclic ℤ d) : List ℕ :=
  List.ofFn fun c : Fin (1 * d) =>
    (flattenPolyVec (fun _ : Fin 1 => (castPoly (q := q) m).coeffs) c).val

private def shiftWord (q : ℕ) (mCoeffs : List ℕ) (word : List Bool) : List Bool :=
  let p := (Decoder.pair Decoder.bits (Decoder.list Decoder.nat)).decode word
  let shiftedB := (List.range p.2.length).map fun idx =>
    (p.2.getD idx 0 + mCoeffs.getD idx 0) % q
  encProd encBits (encList encNat) (p.1, shiftedB)

private theorem shiftWord_encodeSample {d q : ℕ} [NeZero q] (m : Negacyclic ℤ d)
    (p : Matrix (Fin 1) (Fin 1) (Fin d → ZMod q) × (Fin 1 → Fin d → ZMod q)) :
    shiftWord q (msgCoeffs q m) (ModuleLWE.encodeSample p) =
      ModuleLWE.encodeSample (shiftSample (castPoly (q := q) m) p) := by
  rcases p with ⟨A, b⟩
  let m_mod : Negacyclic (ZMod q) d := castPoly m
  unfold shiftWord ModuleLWE.encodeSample
  rw [Decoder.decode_enc]
  refine congrArg (encProd encBits (encList encNat)) (Prod.ext ?_ ?_)
  · refine congrArg ModuleSIS.encodeMatrix (Matrix.ext fun i j => ?_)
    fin_cases i
    fin_cases j
    rfl
  · refine List.ext_getElem (by simp) fun c hc _ => ?_
    have hc' : c < 1 * d := by simpa using hc
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, msgCoeffs,
      List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left hc', Option.getD_some]
    have hb : flattenPolyVec (shiftSample m_mod (A, b)).2 ⟨c, hc'⟩ =
        flattenPolyVec b ⟨c, hc'⟩ + flattenPolyVec (fun _ : Fin 1 => m_mod.coeffs) ⟨c, hc'⟩ := by
      simp only [flattenPolyVec, Function.comp_apply, Function.uncurry, shiftSample,
        shiftCt, pairToCtEquiv]
      rw [Fin.eq_zero (finProdFinEquiv.symm ⟨c, hc'⟩).1]
      rfl
    rw [hb]
    simpa only [ZMod.val_natCast] using congrArg ZMod.val
      (show (((flattenPolyVec b ⟨c, hc'⟩).val +
          (flattenPolyVec (fun _ : Fin 1 => m_mod.coeffs) ⟨c, hc'⟩).val : ℕ) : ZMod q) =
          flattenPolyVec b ⟨c, hc'⟩ +
            flattenPolyVec (fun _ : Fin 1 => m_mod.coeffs) ⟨c, hc'⟩ by simp [Nat.cast_add])

private theorem computableInPolyTime_shiftWord
    {q : ℕ → ℕ} {mCoeffs : ℕ → List ℕ}
    (hq : ComputableInPolyTime q encUnary encNat)
    (hm : ComputableInPolyTime mCoeffs encUnary (encList encNat)) :
    ComputableInPolyTime
      (fun p : ℕ × List Bool => shiftWord (q p.1) (mCoeffs p.1) p.2)
      (encProd encUnary encBits) encBits := by
  unfold shiftWord
  have hshiftedB : ComputableInPolyTime
      (fun p : ℕ × List Bool =>
        (List.range
            ((Decoder.pair Decoder.bits (Decoder.list Decoder.nat)).decode p.2).2.length).map
          fun idx =>
            (((Decoder.pair Decoder.bits (Decoder.list Decoder.nat)).decode p.2).2.getD idx 0 +
              (mCoeffs p.1).getD idx 0) % q p.1)
      (encProd encUnary encBits) (encList encNat) :=
    ComputableInPolyTime.mapWithInput (by polytime) (by polytime)
  polytime

/-- Canonical word-level encoding of a CKKS ciphertext via `ModuleLWE.encodeSample`. -/
def encodeCiphertext {d q : ℕ} (ct : Ciphertext d q) : List Bool :=
  ModuleLWE.encodeSample ((pairToCtEquiv d q).symm ct)

theorem encodeCiphertext_eq {d q : ℕ} (ct : Ciphertext d q) :
    encodeCiphertext ct = ModuleLWE.encodeSample ((pairToCtEquiv d q).symm ct) := by rfl

/-- Encoded CKKS ciphertext ensemble encrypting integer plaintext family `m κ` at security
parameter `κ`. -/
noncomputable def encodedEnsemble (d q : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (secret error : (κ : ℕ) → PMF (Negacyclic (ZMod (q κ)) (d κ)))
    (m : (κ : ℕ) → Negacyclic ℤ (d κ)) (κ : ℕ) : PMF (List Bool) :=
  (ciphertextLaw (secret κ) (error κ) (m κ)).map encodeCiphertext

theorem encodedEnsemble_eq (d q : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (secret error : (κ : ℕ) → PMF (Negacyclic (ZMod (q κ)) (d κ)))
    (m : (κ : ℕ) → Negacyclic ℤ (d κ)) (κ : ℕ) :
    encodedEnsemble d q secret error m κ =
      (ciphertextLaw (secret κ) (error κ) (m κ)).map encodeCiphertext := by rfl

/-- Asymptotic single-ciphertext, fixed-two-message symmetric indistinguishability of CKKS from
rank-1 `DecisionModuleLWEWith` for any two poly-time computable encoded plaintext families
`m₀, m₁`. -/
theorem oneTime_indistinguishable_of_moduleLWEWith (d q : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (secret error : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ)))
    (m₀ m₁ : (κ : ℕ) → Negacyclic ℤ (d κ))
    (hq : ComputableInPolyTime q encUnary encNat)
    (hm₀ : ComputableInPolyTime (fun κ => msgCoeffs (q κ) (m₀ κ)) encUnary (encList encNat))
    (hm₁ : ComputableInPolyTime (fun κ => msgCoeffs (q κ) (m₁ κ)) encUnary (encList encNat))
    (hlwe : DecisionModuleLWEWith (fun _ => 1) (fun _ => 1) d q secret error) :
    ComputationallyIndistinguishable
      (encodedEnsemble d q (fun κ => polyLaw (secret κ)) (fun κ => polyLaw (error κ)) m₀)
      (encodedEnsemble d q (fun κ => polyLaw (secret κ)) (fun κ => polyLaw (error κ)) m₁) := by
  have h_unif (m : (κ : ℕ) → Negacyclic ℤ (d κ))
      (hm : ComputableInPolyTime (fun κ => msgCoeffs (q κ) (m κ)) encUnary (encList encNat)) :
      ComputationallyIndistinguishable
        (encodedEnsemble d q (fun κ => polyLaw (secret κ)) (fun κ => polyLaw (error κ)) m)
        (ModuleLWE.uniformEnsemble (fun _ => 1) (fun _ => 1) d q) := by
    have hmap := (DecisionModuleLWEWith.encoded hlwe).map
      (f := fun κ word => shiftWord (q κ) (msgCoeffs (q κ) (m κ)) word)
      (@computableInPolyTime_shiftWord q (fun κ => msgCoeffs (q κ) (m κ)) hq hm)
    have hL : (fun κ => (ModuleLWE.realEnsemble (fun _ => 1) (fun _ => 1) d q secret error κ).map
          (shiftWord (q κ) (msgCoeffs (q κ) (m κ)))) =
        encodedEnsemble d q (fun κ => polyLaw (secret κ)) (fun κ => polyLaw (error κ)) m :=
      funext fun κ => by
        rw [ModuleLWE.realEnsemble, encodedEnsemble, ciphertextLaw_eq_moduleLWE_map,
          PMF.map_comp, PMF.map_comp]
        exact congrArg (PMF.map · _) (funext (shiftWord_encodeSample (m κ)))
    have hR : (fun κ => (ModuleLWE.uniformEnsemble (fun _ => 1) (fun _ => 1) d q κ).map
          (shiftWord (q κ) (msgCoeffs (q κ) (m κ)))) =
        ModuleLWE.uniformEnsemble (fun _ => 1) (fun _ => 1) d q := funext fun κ => by
      rw [ModuleLWE.uniformEnsemble, PMF.map_comp,
        show (shiftWord (q κ) (msgCoeffs (q κ) (m κ)) ∘ ModuleLWE.encodeSample) =
          (ModuleLWE.encodeSample ∘ shiftSample (castPoly (q := q κ) (m κ))) from
          funext fun p => shiftWord_encodeSample (m κ) p,
        ← PMF.map_comp, uniform_map_shiftSample (castPoly (q := q κ) (m κ))]
    rwa [hL, hR] at hmap
  exact (h_unif m₀ hm₀).trans (h_unif m₁ hm₁).symm

/-- Asymptotic single-ciphertext, fixed-two-message symmetric indistinguishability of CKKS from
rank-1 `DecisionModuleLWE` (uniform secret and independent polynomial errors). -/
theorem oneTime_indistinguishable_of_moduleLWE (d q : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (noise : (κ : ℕ) → PMF (Fin (d κ) → ZMod (q κ)))
    (m₀ m₁ : (κ : ℕ) → Negacyclic ℤ (d κ))
    (hq : ComputableInPolyTime q encUnary encNat)
    (hm₀ : ComputableInPolyTime (fun κ => msgCoeffs (q κ) (m₀ κ)) encUnary (encList encNat))
    (hm₁ : ComputableInPolyTime (fun κ => msgCoeffs (q κ) (m₁ κ)) encUnary (encList encNat))
    (hlwe : DecisionModuleLWE (fun _ => 1) (fun _ => 1) d q noise) :
    ComputationallyIndistinguishable
      (encodedEnsemble d q
        (fun κ => polyLaw (PMF.uniformOfFintype (Fin 1 → Fin (d κ) → ZMod (q κ))))
        (fun κ => polyLaw (PMF.pi fun _ : Fin 1 => noise κ)) m₀)
      (encodedEnsemble d q
        (fun κ => polyLaw (PMF.uniformOfFintype (Fin 1 → Fin (d κ) → ZMod (q κ))))
        (fun κ => polyLaw (PMF.pi fun _ : Fin 1 => noise κ)) m₁) :=
  oneTime_indistinguishable_of_moduleLWEWith d q _ _ m₀ m₁ hq hm₀ hm₁
    ((decisionModuleLWE_iff_decisionModuleLWEWith _ _ _ _ _).mp hlwe)

end Cslib.Crypto.RLWE.CKKS
