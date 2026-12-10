/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.LWE.Module
public import CslibFrontier.Crypto.Computational.RLWE.BGV.Basic
public import CslibFrontier.Crypto.Computational.RLWE.RankOne

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.UniformRelabel

/-!
# BGV Fixed-Message Confidentiality from Rank-1 Module-LWE and Joint Pseudorandomness

Formalizes concrete and asymptotic single-ciphertext fixed-message confidentiality for Ring-LWE BGV
encryption over `Negacyclic (ZMod q) d`:

1. **Shared encryption law, `t`-scaling bijection, and concrete bound** (`scaleShiftCt`,
   `encryptLaw`, `encryptLaw_map_castPoly`, `ciphertextLaw`, `ciphertextLaw_eq_moduleLWE_map`,
   `fixedMessage_advantage_le`): factors the modular-error `encryptMod` operation from `Basic`
   through a single fixed-secret sampling step `encryptLaw` shared by `ciphertextLaw` and
   `withEvalKeysLaw` (matching `Basic.encrypt` when the modular error is the `castPoly` reduction
   of an integer error). When `Nat.Coprime t q`, `(a, b) ↦ (t • a, t • b + centerLiftPoly m)` is a
   bijection on ciphertexts sending rank-1 `ModuleLWE.sampleLaw` directly to `ciphertextLaw` and
   preserving uniformity.
2. **Asymptotic fixed-message confidentiality from rank-1 `DecisionModuleLWEWith` /
   `DecisionModuleLWE`** (`fixedMessage_of_moduleLWEWith`, `fixedMessage_of_moduleLWE`): a private
   polynomial-time word realization of the scale-and-shift map transports
   `DecisionModuleLWEWith.encoded` (`ComputationallyIndistinguishable.map`), proving computational
   indistinguishability of single encryptions of any two preselected poly-time computable
   plaintext families.
3. **Evaluation-key joint pseudorandomness and fixed-message confidentiality** (`EvalKeyPair`,
   `withEvalKeysLaw`, `evalKey_fixedMessage_advantage_le`, `CircularSecure`,
   `CircularSecure.decisionModuleLWEWith`, `evalKey_fixedMessage_of_circularSecure`): four-hop
   concrete bound separating evaluation-key joint pseudorandomness from rank-1 Module-LWE, plus an
   explicit single-key joint pseudorandomness assumption (`CircularSecure`, novel to this library)
   for relinearization and substitution key-switching keys (Galois keys when `Nat.Coprime k d`)
   paired with a rank-1 sample. Keys are drawn
   with the shared `Cslib.Crypto.RLWE.kskLaw` from the `t`-scaled error law and encoded with
   `Cslib.Crypto.RLWE.encodeKSK`.

## Scope

All security results here prove single-ciphertext **fixed-message confidentiality**: they compare
one encryption of two preselected messages `m₀, m₁` chosen independently of the sampled secret and
evaluation keys, rather than adaptive public-key IND-CPA where an adversary inspects a generated
public key before choosing its challenge. Ciphertext-only confidentiality
(`fixedMessage_of_moduleLWEWith`, `fixedMessage_of_moduleLWE`) reduces directly to the existing
standard rank-1 `DecisionModuleLWEWith` / `DecisionModuleLWE` assumptions with arbitrary secret and
error laws. Joint confidentiality with single-key relinearization and substitution keys
(`evalKey_fixedMessage_of_circularSecure`, using Galois keys when `Nat.Coprime k d`) rests on the
explicit joint pseudorandomness assumption `CircularSecure`, which is novel to this library and
implies rank-1 `DecisionModuleLWEWith` (`CircularSecure.decisionModuleLWEWith`). Full public-key
CPA security, parameter/key generation,
and uniform polynomial scheme runtime certificates belong to the [packed BFV/BGV roadmap
objective](https://github.com/cslib-community/cslib-frontier/blob/main/roadmap/cryptography.md).
No primary-source internal theorem/section locators or `register_result` entries are claimed.

## Main definitions

* `Cslib.Crypto.RLWE.BGV.scaleShiftCt`: ciphertext reduction map `(a, b) ↦ (t • a, t • b + m_q)`,
  the ciphertext scalar action followed by the shared body shift `Cslib.Crypto.RLWE.shiftCt`.
* `Cslib.Crypto.RLWE.BGV.encryptLaw`, `Cslib.Crypto.RLWE.BGV.ciphertextLaw`,
  `Cslib.Crypto.RLWE.BGV.encodedEnsemble`: fixed-secret encryption step built on `Basic.encryptMod`,
  symmetric BGV ciphertext law, and encoded ciphertext ensemble.
* `Cslib.Crypto.RLWE.BGV.EvalKeyPair`, `Cslib.Crypto.RLWE.BGV.withEvalKeysLaw`,
  `Cslib.Crypto.RLWE.BGV.CircularSecure`: evaluation-key pair record, joint evaluation-key and
  ciphertext law factored through `encryptLaw`, and explicit single-key joint pseudorandomness
  assumption (novel to this library).

## Main results

* `Cslib.Crypto.RLWE.BGV.encryptLaw_map_castPoly`,
  `Cslib.Crypto.RLWE.BGV.ciphertextLaw_map_castPoly`,
  `Cslib.Crypto.RLWE.BGV.withEvalKeysLaw_map_castPoly`: explicit equality tying `encryptLaw`,
  `ciphertextLaw`, and `withEvalKeysLaw` to `Basic.encrypt` when the modular error is cast from an
  integer error law.
* `Cslib.Crypto.RLWE.BGV.ciphertextLaw_eq_moduleLWE_map`,
  `Cslib.Crypto.RLWE.BGV.fixedMessage_advantage_le`: `t`-scaling pushforward identity and concrete
  two-message fixed-message confidentiality advantage bound.
* `Cslib.Crypto.RLWE.BGV.fixedMessage_of_moduleLWEWith`,
  `Cslib.Crypto.RLWE.BGV.fixedMessage_of_moduleLWE`: asymptotic fixed-message confidentiality from
  rank-1 `DecisionModuleLWEWith` and `DecisionModuleLWE`.
* `Cslib.Crypto.RLWE.BGV.evalKey_fixedMessage_advantage_le`,
  `Cslib.Crypto.RLWE.BGV.CircularSecure.decisionModuleLWEWith`,
  `Cslib.Crypto.RLWE.BGV.evalKey_fixedMessage_of_circularSecure`: concrete four-hop bound,
  implication to rank-1 `DecisionModuleLWEWith`, and asymptotic fixed-message confidentiality with
  evaluation keys under `CircularSecure`.

## References

Background references for Ring-LWE BGV security and circular security:

* [Z. Brakerski, C. Gentry, and V. Vaikuntanathan, *(Leveled) Fully Homomorphic Encryption without
  Bootstrapping*][BrakerskiGentryVaikuntanathan2014], ITCS 2012 / ACM TOCT 2014.
* [C. Gentry, S. Halevi, and N. P. Smart, *Fully Homomorphic Encryption with Polylog
  Overhead*][GentryHaleviSmart2012], EUROCRYPT 2012.
* [V. Lyubashevsky, C. Peikert, and O. Regev, *On Ideal Lattices and Learning with Errors over
  Rings*][LyubashevskyPeikertRegev2010], EUROCRYPT 2010.
-/

public section

namespace Cslib.Crypto.RLWE.BGV

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Probability
open scoped NNReal

/-! ### `t`-Scaling Bijection and Concrete Fixed-Message Confidentiality Bound -/

/-- Scale an RLWE ciphertext by `t` with the ciphertext scalar action, then shift its body by
`m_q` with the shared `shiftCt`. -/
@[expose] def scaleShiftCt {d q : ℕ} (t : ℕ) (m_q : Negacyclic (ZMod q) d)
    (ct : Ciphertext d q) : Ciphertext d q :=
  shiftCt m_q ((t : ZMod q) • ct)

/-- `scaleShiftCt t m_q` is a bijection on `Ciphertext d q` whenever `Nat.Coprime t q`. -/
@[expose] def scaleShiftCtEquiv {d q : ℕ} (t : ℕ) (hcop : Nat.Coprime t q)
    (m_q : Negacyclic (ZMod q) d) : Ciphertext d q ≃ Ciphertext d q :=
  ((ctEquivProd d q).trans
    ((MulAction.toPerm (ZMod.unitOfCoprime t hcop)).prodCongr
      ((MulAction.toPerm (ZMod.unitOfCoprime t hcop)).trans (Equiv.addRight m_q)))).trans
    (ctEquivProd d q).symm

/-- Scale-and-shift on rank-1 `(1 × 1)` Module-LWE pairs. -/
private def scaleShiftSample {d q : ℕ} (t : ℕ) (m_q : Negacyclic (ZMod q) d)
    (p : Matrix (Fin 1) (Fin 1) (Fin d → ZMod q) × (Fin 1 → Fin d → ZMod q)) :
    Matrix (Fin 1) (Fin 1) (Fin d → ZMod q) × (Fin 1 → Fin d → ZMod q) :=
  (pairToCtEquiv d q).symm (scaleShiftCt t m_q (pairToCtEquiv d q p))

private theorem uniform_map_smul_mat {d q t : ℕ} [NeZero q] (hcop : Nat.Coprime t q) :
    (PMF.uniformOfFintype (Matrix (Fin 1) (Fin 1) (Fin d → ZMod q))).map
        (fun A => (t : ZMod q) • Negacyclic.ofCoeffs (A 0 0)) =
      PMF.uniformOfFintype (Negacyclic (ZMod q) d) :=
  PMF.uniformOfFintype_map_equiv
    ((matPolyEquiv d q).trans (MulAction.toPerm (ZMod.unitOfCoprime t hcop)))

private theorem uniform_map_scaleShiftSample {d q t : ℕ} [NeZero q] (hcop : Nat.Coprime t q)
    (m_q : Negacyclic (ZMod q) d) :
    (PMF.uniformOfFintype
        (Matrix (Fin 1) (Fin 1) (Fin d → ZMod q) × (Fin 1 → Fin d → ZMod q))).map
        (scaleShiftSample t m_q) =
      PMF.uniformOfFintype
        (Matrix (Fin 1) (Fin 1) (Fin d → ZMod q) × (Fin 1 → Fin d → ZMod q)) :=
  PMF.uniformOfFintype_map_equiv
    (((pairToCtEquiv d q).trans (scaleShiftCtEquiv t hcop m_q)).trans (pairToCtEquiv d q).symm)

/-- Fixed-secret BGV encryption law: samples a uniform mask `a` and modular error
`e ← errorLaw`, and applies the shared `Basic.encryptMod` operation. -/
noncomputable def encryptLaw {d q t : ℕ} [NeZero q]
    (errorLaw : PMF (Negacyclic (ZMod q) d)) (s : Negacyclic (ZMod q) d)
    (m : Negacyclic (ZMod t) d) : PMF (Ciphertext d q) := do
  let a ← PMF.uniformOfFintype (Negacyclic (ZMod q) d)
  let e ← errorLaw
  return encryptMod t s a e m

/-- When the modular error law is the reduction `intErrorLaw.map castPoly` of an integer error
distribution, `encryptLaw` samples directly via `Basic.encrypt`. -/
theorem encryptLaw_map_castPoly {d q t : ℕ} [NeZero q]
    (intErrorLaw : PMF (Negacyclic ℤ d)) (s : Negacyclic (ZMod q) d)
    (m : Negacyclic (ZMod t) d) :
    encryptLaw (intErrorLaw.map (castPoly (q := q))) s m = do
      let a ← PMF.uniformOfFintype (Negacyclic (ZMod q) d)
      let e ← intErrorLaw
      return encrypt t s a e m := by
  simp only [encryptLaw, encrypt, pmf_norm]

/-- Distribution of a symmetric BGV ciphertext encrypting `m`, factored through `encryptLaw`. -/
noncomputable def ciphertextLaw {d q t : ℕ} [NeZero q]
    (secretLaw errorLaw : PMF (Negacyclic (ZMod q) d))
    (m : Negacyclic (ZMod t) d) : PMF (Ciphertext d q) := do
  let s ← secretLaw
  encryptLaw errorLaw s m

/-- When the modular error law is the reduction of `intErrorLaw`, `ciphertextLaw` samples directly
via `Basic.encrypt`. -/
theorem ciphertextLaw_map_castPoly {d q t : ℕ} [NeZero q]
    (secretLaw : PMF (Negacyclic (ZMod q) d)) (intErrorLaw : PMF (Negacyclic ℤ d))
    (m : Negacyclic (ZMod t) d) :
    ciphertextLaw secretLaw (intErrorLaw.map (castPoly (q := q))) m = do
      let s ← secretLaw
      let a ← PMF.uniformOfFintype (Negacyclic (ZMod q) d)
      let e ← intErrorLaw
      return encrypt t s a e m := by
  simp only [ciphertextLaw, encryptLaw_map_castPoly]

private theorem encryptLaw_eq_sample_map {d q t : ℕ} [NeZero q] (hcop : Nat.Coprime t q)
    (errorLaw : PMF (Fin 1 → Fin d → ZMod q)) (s : Fin 1 → Fin d → ZMod q)
    (m : Negacyclic (ZMod t) d) :
    encryptLaw (polyLaw errorLaw) (Negacyclic.ofCoeffs (s 0)) m = do
      let A ← PMF.uniformOfFintype (Matrix (Fin 1) (Fin 1) (Fin d → ZMod q))
      let e ← errorLaw
      return scaleShiftCt t (castPoly (centerLiftPoly m))
        (pairToCtEquiv d q (A, ModuleLWE.sample A s e)) := by
  unfold encryptLaw
  simp only [pmf_norm]
  rw [← uniform_map_smul_mat hcop, PMF.bind_map]
  dsimp only [Function.comp_def]
  refine congrArg (PMF.bind _) (funext fun A =>
    congrArg (PMF.bind _) (funext fun e => congrArg PMF.pure ?_))
  simp only [encryptMod, scaleShiftCt, pairToCtEquiv_apply, ofCoeffs_sample_one]
  refine Ciphertext.ext ?_ ?_ <;>
    simp only [shiftCt, Ciphertext.mask_smul, Ciphertext.body_smul, smul_add, smul_mul_assoc]

/-- Key BGV `t`-scaling reduction identity: when `Nat.Coprime t q`, pushing forward rank-1
`ModuleLWE.sampleLaw` through `(a, b) ↦ (t • a, t • b + m_ℤ)` yields `ciphertextLaw`. -/
theorem ciphertextLaw_eq_moduleLWE_map {d q t : ℕ} [NeZero q] (hcop : Nat.Coprime t q)
    (secretLaw errorLaw : PMF (Fin 1 → Fin d → ZMod q)) (m : Negacyclic (ZMod t) d) :
    ciphertextLaw (polyLaw secretLaw) (polyLaw errorLaw) m =
      (ModuleLWE.sampleLaw secretLaw errorLaw).map
        (fun p => scaleShiftCt t (castPoly (centerLiftPoly m)) (pairToCtEquiv d q p)) := by
  unfold ciphertextLaw ModuleLWE.sampleLaw
  simp only [pmf_norm]
  refine congrArg (PMF.bind _) (funext fun s => ?_)
  simpa only [pmf_norm] using encryptLaw_eq_sample_map hcop errorLaw s m

/-- Pushing forward a uniform rank-1 pair under `scaleShiftCt t m_q` yields
`uniformCiphertext d q`. -/
theorem uniform_map_scaleShiftCt {d q t : ℕ} [NeZero q] (hcop : Nat.Coprime t q)
    (m_q : Negacyclic (ZMod q) d) :
    (PMF.uniformOfFintype
        (Matrix (Fin 1) (Fin 1) (Fin d → ZMod q) × (Fin 1 → Fin d → ZMod q))).map
        (fun p => scaleShiftCt t m_q (pairToCtEquiv d q p)) =
      uniformCiphertext d q := by
  unfold uniformCiphertext
  relabel_uniform
    (((pairToCtEquiv d q).trans (scaleShiftCtEquiv t hcop m_q)).trans (ctEquivProd d q))

/-- Concrete single-ciphertext fixed-message confidentiality bound from rank-1 `ModuleLWE`
comparing encryptions of two preselected messages `m₀, m₁`. -/
theorem fixedMessage_advantage_le {d q t : ℕ} [NeZero q] (hcop : Nat.Coprime t q)
    (secretLaw errorLaw : PMF (Fin 1 → Fin d → ZMod q)) (m₀ m₁ : Negacyclic (ZMod t) d)
    (D : Ciphertext d q → ProbComp Bool) :
    Game.advantage
        ((ciphertextLaw (polyLaw secretLaw) (polyLaw errorLaw) m₀).bind fun ct =>
          ProbComp.eval (D ct))
        ((ciphertextLaw (polyLaw secretLaw) (polyLaw errorLaw) m₁).bind fun ct =>
          ProbComp.eval (D ct)) ≤
      ModuleLWE.advantage secretLaw errorLaw (fun A b =>
        D (scaleShiftCt t (castPoly (centerLiftPoly m₀)) (pairToCtEquiv d q (A, b)))) +
      ModuleLWE.advantage secretLaw errorLaw (fun A b =>
        D (scaleShiftCt t (castPoly (centerLiftPoly m₁)) (pairToCtEquiv d q (A, b)))) := by
  have hgame (m : Negacyclic (ZMod t) d) :
      (ciphertextLaw (polyLaw secretLaw) (polyLaw errorLaw) m).bind
          (fun ct => ProbComp.eval (D ct)) =
        ModuleLWE.realGame secretLaw errorLaw (fun A b =>
          D (scaleShiftCt t (castPoly (centerLiftPoly m)) (pairToCtEquiv d q (A, b)))) := by
    rw [ciphertextLaw_eq_moduleLWE_map hcop]
    simp only [ModuleLWE.realGame, ModuleLWE.eval_realExperiment, ModuleLWE.sampleLaw, pmf_norm]
    pmf_swap
  have hrand (m : Negacyclic (ZMod t) d) :
      (uniformCiphertext d q).bind (fun ct => ProbComp.eval (D ct)) =
        ModuleLWE.randomGame (fun A b =>
          D (scaleShiftCt t (castPoly (centerLiftPoly m)) (pairToCtEquiv d q (A, b)))) := by
    rw [← uniform_map_scaleShiftCt hcop (castPoly (centerLiftPoly m)), PMF.bind_map,
      ModuleLWE.randomGame_eq]
    rfl
  have hhop (m : Negacyclic (ZMod t) d) :
      Game.advantage
          ((ciphertextLaw (polyLaw secretLaw) (polyLaw errorLaw) m).bind fun ct =>
            ProbComp.eval (D ct))
          ((uniformCiphertext d q).bind fun ct => ProbComp.eval (D ct)) ≤
        ModuleLWE.advantage secretLaw errorLaw (fun A b =>
          D (scaleShiftCt t (castPoly (centerLiftPoly m)) (pairToCtEquiv d q (A, b)))) := by
    rw [hgame m, hrand m]
    rfl
  game_trans ((uniformCiphertext d q).bind fun ct => ProbComp.eval (D ct))
    using [hhop m₀, hhop m₁]

/-! ### Asymptotic Fixed-Message Confidentiality from Rank-1 `ModuleLWE` -/

section FixedMessageConfidentiality

open Turing.MultiTapeTM

/-- Word-level realization of `scaleShiftSample` on `ModuleLWE.encodeSample (A, b)`. -/
private def scaleShiftWord (q t : ℕ) (mCoeffs : List ℕ) (word : List Bool) : List Bool :=
  let p := (Decoder.pair Decoder.bits (Decoder.list Decoder.nat)).decode word
  let rows := (Decoder.list (Decoder.list Decoder.nat)).decode p.1
  let scaledRows := rows.map fun row => row.map fun x => (t * x) % q
  let shiftedB := (List.range p.2.length).map fun idx =>
    (t * p.2.getD idx 0 + mCoeffs.getD idx 0) % q
  encProd encBits (encList encNat) (encList (encList encNat) scaledRows, shiftedB)

private theorem scaleShiftWord_encodeSample {d q t : ℕ} [NeZero q]
    (m : Negacyclic (ZMod t) d)
    (p : Matrix (Fin 1) (Fin 1) (Fin d → ZMod q) × (Fin 1 → Fin d → ZMod q)) :
    scaleShiftWord q t (coeffResidues (castPoly (q := q) (centerLiftPoly m)))
        (ModuleLWE.encodeSample p) =
      ModuleLWE.encodeSample (scaleShiftSample t (castPoly (centerLiftPoly m)) p) := by
  rcases p with ⟨A, b⟩
  let m_q : Negacyclic (ZMod q) d := castPoly (centerLiftPoly m)
  unfold scaleShiftWord ModuleLWE.encodeSample
  rw [Decoder.decode_enc]
  dsimp only
  rw [ModuleSIS.encodeMatrix, SIS.encodeMatrix, Decoder.decode_enc]
  refine congrArg (encProd encBits (encList encNat)) (Prod.ext ?_ ?_)
  · rw [ModuleSIS.encodeMatrix, SIS.encodeMatrix]
    refine congrArg (encList (encList encNat)) (List.ext_getElem (by simp) fun i hi _ => ?_)
    have hi' : i < 1 * d := by simpa using hi
    simp only [List.getElem_map, List.getElem_ofFn]
    refine List.ext_getElem (by simp) fun j hj _ => ?_
    have hj' : j < 1 * d := by simpa using hj
    simp only [List.getElem_map, List.getElem_ofFn]
    have hA : expandModuleMatrix (scaleShiftSample t m_q (A, b)).1 ⟨i, hi'⟩ ⟨j, hj'⟩ =
        (t : ZMod q) * expandModuleMatrix A ⟨i, hi'⟩ ⟨j, hj'⟩ := by
      simp only [expandModuleMatrix, Matrix.of_apply, scaleShiftSample, scaleShiftCt,
        pairToCtEquiv]
      rw [Fin.eq_zero (finProdFinEquiv.symm ⟨i, hi'⟩).1,
        Fin.eq_zero (finProdFinEquiv.symm ⟨j, hj'⟩).1]
      exact congrFun (congrFun (rotMatrix_smul (t : ZMod q) (A 0 0)) _) _
    rw [hA]
    simpa only [ZMod.val_natCast] using congrArg ZMod.val
      (show ((t * (expandModuleMatrix A ⟨i, hi'⟩ ⟨j, hj'⟩).val : ℕ) : ZMod q) =
          (t : ZMod q) * expandModuleMatrix A ⟨i, hi'⟩ ⟨j, hj'⟩ by simp [Nat.cast_mul])
  · refine List.ext_getElem (by simp) fun c hc _ => ?_
    have hc' : c < 1 * d := by simpa using hc
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, coeffResidues,
      List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left hc', Option.getD_some]
    have hb : flattenPolyVec (scaleShiftSample t m_q (A, b)).2 ⟨c, hc'⟩ =
        (t : ZMod q) * flattenPolyVec b ⟨c, hc'⟩ +
          flattenPolyVec (fun _ : Fin 1 => m_q.coeffs) ⟨c, hc'⟩ := by
      simp only [flattenPolyVec, Function.comp_apply, Function.uncurry, scaleShiftSample,
        scaleShiftCt, pairToCtEquiv]
      rw [Fin.eq_zero (finProdFinEquiv.symm ⟨c, hc'⟩).1]
      rfl
    rw [hb]
    simpa only [ZMod.val_natCast] using congrArg ZMod.val
      (show ((t * (flattenPolyVec b ⟨c, hc'⟩).val +
          (flattenPolyVec (fun _ : Fin 1 => m_q.coeffs) ⟨c, hc'⟩).val : ℕ) : ZMod q) =
          (t : ZMod q) * flattenPolyVec b ⟨c, hc'⟩ +
            flattenPolyVec (fun _ : Fin 1 => m_q.coeffs) ⟨c, hc'⟩ by
        simp [Nat.cast_add, Nat.cast_mul])

private theorem computableInPolyTime_scaleShiftWord
    {q t : ℕ → ℕ} {mCoeffs : ℕ → List ℕ}
    (hq : ComputableInPolyTime q encUnary encNat)
    (ht : ComputableInPolyTime t encUnary encNat)
    (hm : ComputableInPolyTime mCoeffs encUnary (encList encNat)) :
    ComputableInPolyTime
      (fun p : ℕ × List Bool => scaleShiftWord (q p.1) (t p.1) (mCoeffs p.1) p.2)
      (encProd encUnary encBits) encBits := by
  have hdec1 := (Decoder.pair Decoder.bits (Decoder.list Decoder.nat)).computableInPolyTime
  have hdecRows := (Decoder.list (Decoder.list Decoder.nat)).computableInPolyTime
  have hrows : ComputableInPolyTime
      (fun p : ℕ × List Bool =>
        (Decoder.list (Decoder.list Decoder.nat)).decode
          ((Decoder.pair Decoder.bits (Decoder.list Decoder.nat)).decode p.2).1)
      (encProd encUnary encBits) (encList (encList encNat)) := by
    polytime
  have hbList : ComputableInPolyTime
      (fun p : ℕ × List Bool =>
        ((Decoder.pair Decoder.bits (Decoder.list Decoder.nat)).decode p.2).2)
      (encProd encUnary encBits) (encList encNat) := by
    polytime
  have hscaledRows : ComputableInPolyTime
      (fun p : ℕ × List Bool =>
        ((Decoder.list (Decoder.list Decoder.nat)).decode
          ((Decoder.pair Decoder.bits (Decoder.list Decoder.nat)).decode p.2).1).map
          fun row => row.map fun x => (t p.1 * x) % q p.1)
      (encProd encUnary encBits) (encList (encList encNat)) := by
    polytime
  have hshiftedB : ComputableInPolyTime
      (fun p : ℕ × List Bool =>
        (List.range
          ((Decoder.pair Decoder.bits (Decoder.list Decoder.nat)).decode p.2).2.length).map
          fun idx =>
            (t p.1 * ((Decoder.pair Decoder.bits (Decoder.list Decoder.nat)).decode p.2).2.getD
              idx 0 + (mCoeffs p.1).getD idx 0) % q p.1)
      (encProd encUnary encBits) (encList encNat) := by
    polytime
  exact ((hscaledRows.of_enc_eq fun _ => rfl).prod hshiftedB).of_enc_eq fun _ => rfl

/-- Encoded BGV ciphertext ensemble encrypting plaintext family `m κ` at security parameter `κ`. -/
noncomputable def encodedEnsemble (d q t : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (secret error : (κ : ℕ) → PMF (Negacyclic (ZMod (q κ)) (d κ)))
    (m : (κ : ℕ) → Negacyclic (ZMod (t κ)) (d κ)) (κ : ℕ) : PMF (List Bool) :=
  (ciphertextLaw (secret κ) (error κ) (m κ)).map encodeCiphertext

private theorem scaleShiftWord_comp_encodeSample {d q t : ℕ} [NeZero q]
    (m : Negacyclic (ZMod t) d) :
    (scaleShiftWord q t (coeffResidues (castPoly (q := q) (centerLiftPoly m))) ∘
        ModuleLWE.encodeSample) =
      (encodeCiphertext ∘ fun p => scaleShiftCt t (castPoly (centerLiftPoly m))
        (pairToCtEquiv d q p)) := funext (scaleShiftWord_encodeSample m)

/-- Asymptotic single-ciphertext fixed-message confidentiality of BGV from rank-1
`DecisionModuleLWEWith`: using `Nat.Coprime (t κ) (q κ)` to scale
`(a, a * s + e) ↦ (t • a, (t • a) * s + t • e + m)` in polynomial time, BGV encryptions of any two
preselected poly-time computable plaintext families `m₀, m₁` are
`ComputationallyIndistinguishable`. -/
theorem fixedMessage_of_moduleLWEWith (d q t : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (secret error : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ)))
    (m₀ m₁ : (κ : ℕ) → Negacyclic (ZMod (t κ)) (d κ))
    (hcop : ∀ κ, Nat.Coprime (t κ) (q κ))
    (hq : ComputableInPolyTime q encUnary encNat)
    (ht : ComputableInPolyTime t encUnary encNat)
    (hm₀ : ComputableInPolyTime
      (fun κ => coeffResidues (castPoly (q := q κ) (centerLiftPoly (m₀ κ))))
      encUnary (encList encNat))
    (hm₁ : ComputableInPolyTime
      (fun κ => coeffResidues (castPoly (q := q κ) (centerLiftPoly (m₁ κ))))
      encUnary (encList encNat))
    (hlwe : DecisionModuleLWEWith (fun _ => 1) (fun _ => 1) d q secret error) :
    ComputationallyIndistinguishable
      (encodedEnsemble d q t (fun κ => polyLaw (secret κ))
        (fun κ => polyLaw (error κ)) m₀)
      (encodedEnsemble d q t (fun κ => polyLaw (secret κ))
        (fun κ => polyLaw (error κ)) m₁) := by
  have h_unif (m : (κ : ℕ) → Negacyclic (ZMod (t κ)) (d κ))
      (hm : ComputableInPolyTime
        (fun κ => coeffResidues (castPoly (q := q κ) (centerLiftPoly (m κ))))
        encUnary (encList encNat)) :
      ComputationallyIndistinguishable
        (encodedEnsemble d q t (fun κ => polyLaw (secret κ)) (fun κ => polyLaw (error κ)) m)
        (ModuleLWE.uniformEnsemble (fun _ => 1) (fun _ => 1) d q) := by
    let mq κ : Negacyclic (ZMod (q κ)) (d κ) := castPoly (centerLiftPoly (m κ))
    have hreal : ∀ κ,
        (ModuleLWE.realEnsemble (fun _ => 1) (fun _ => 1) d q secret error κ).map
            (scaleShiftWord (q κ) (t κ) (coeffResidues (mq κ))) =
          encodedEnsemble d q t (fun κ => polyLaw (secret κ)) (fun κ => polyLaw (error κ)) m κ :=
      fun κ => by
      rw [ModuleLWE.realEnsemble, encodedEnsemble, ciphertextLaw_eq_moduleLWE_map (hcop κ),
        PMF.map_comp, PMF.map_comp]
      exact congrArg (PMF.map · _) (scaleShiftWord_comp_encodeSample (m κ))
    have hunif : ∀ κ,
        (ModuleLWE.uniformEnsemble (fun _ => 1) (fun _ => 1) d q κ).map
            (scaleShiftWord (q κ) (t κ) (coeffResidues (mq κ))) =
          ModuleLWE.uniformEnsemble (fun _ => 1) (fun _ => 1) d q κ := fun κ => by
      rw [ModuleLWE.uniformEnsemble, PMF.map_comp,
        show (scaleShiftWord (q κ) (t κ) (coeffResidues (mq κ)) ∘ ModuleLWE.encodeSample) =
          (ModuleLWE.encodeSample ∘ scaleShiftSample (t κ) (mq κ)) from
          funext fun p => scaleShiftWord_encodeSample (m κ) p,
        ← PMF.map_comp, uniform_map_scaleShiftSample (hcop κ) (mq κ)]
    have hmap := hlwe.encoded.map
      (f := fun κ => scaleShiftWord (q κ) (t κ) (coeffResidues (mq κ)))
      (computableInPolyTime_scaleShiftWord hq ht hm)
    rwa [show (fun κ => (ModuleLWE.realEnsemble (fun _ => 1) (fun _ => 1) d q secret error κ).map
        (scaleShiftWord (q κ) (t κ) (coeffResidues (mq κ)))) = _ from funext hreal,
      show (fun κ => (ModuleLWE.uniformEnsemble (fun _ => 1) (fun _ => 1) d q κ).map
        (scaleShiftWord (q κ) (t κ) (coeffResidues (mq κ)))) = _ from funext hunif] at hmap
  exact (h_unif m₀ hm₀).trans (h_unif m₁ hm₁).symm

/-- Asymptotic single-ciphertext fixed-message confidentiality of BGV from rank-1
`DecisionModuleLWE` (uniform secret and independent polynomial errors). -/
theorem fixedMessage_of_moduleLWE (d q t : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (noise : (κ : ℕ) → PMF (Fin (d κ) → ZMod (q κ)))
    (m₀ m₁ : (κ : ℕ) → Negacyclic (ZMod (t κ)) (d κ)) (hcop : ∀ κ, Nat.Coprime (t κ) (q κ))
    (hq : ComputableInPolyTime q encUnary encNat) (ht : ComputableInPolyTime t encUnary encNat)
    (hm₀ : ComputableInPolyTime
      (fun κ => coeffResidues (castPoly (q := q κ) (centerLiftPoly (m₀ κ))))
      encUnary (encList encNat))
    (hm₁ : ComputableInPolyTime
      (fun κ => coeffResidues (castPoly (q := q κ) (centerLiftPoly (m₁ κ))))
      encUnary (encList encNat))
    (hlwe : DecisionModuleLWE (fun _ => 1) (fun _ => 1) d q noise) :
    ComputationallyIndistinguishable
      (encodedEnsemble d q t
        (fun κ => polyLaw (PMF.uniformOfFintype (Fin 1 → Fin (d κ) → ZMod (q κ))))
        (fun κ => polyLaw (PMF.pi fun _ : Fin 1 => noise κ)) m₀)
      (encodedEnsemble d q t
        (fun κ => polyLaw (PMF.uniformOfFintype (Fin 1 → Fin (d κ) → ZMod (q κ))))
        (fun κ => polyLaw (PMF.pi fun _ : Fin 1 => noise κ)) m₁) :=
  fixedMessage_of_moduleLWEWith d q t _ _ m₀ m₁ hcop hq ht hm₀ hm₁
    ((decisionModuleLWE_iff_decisionModuleLWEWith _ _ _ _ _).mp hlwe)

/-! ### Evaluation-Key Joint Pseudorandomness and Fixed-Message Confidentiality -/

/-- Pair of BGV relinearization (`s^2 → s`) and substitution (`τ_k(s) → s`, Galois when
`Nat.Coprime k d`) key-switching keys. -/
@[ext]
structure EvalKeyPair (d q ℓ : ℕ) where
  /-- Relinearization key switching `s^2 → s`. -/
  rlk : KeySwitchKey d q ℓ
  /-- Substitution key switching `τ_k(s) → s` (a Galois key when `Nat.Coprime k d`). -/
  autk : KeySwitchKey d q ℓ

instance {d q ℓ : ℕ} [NeZero q] : Fintype (EvalKeyPair d q ℓ) :=
  Fintype.ofEquiv
    ((Fin ℓ → Negacyclic (ZMod q) d × Negacyclic (ZMod q) d) ×
      (Fin ℓ → Negacyclic (ZMod q) d × Negacyclic (ZMod q) d))
    { toFun := fun p =>
        ⟨⟨fun j => ⟨(p.1 j).1, (p.1 j).2⟩⟩, ⟨fun j => ⟨(p.2 j).1, (p.2 j).2⟩⟩⟩
      invFun := fun evk =>
        (fun j => ((evk.rlk.entries j).mask, (evk.rlk.entries j).body),
         fun j => ((evk.autk.entries j).mask, (evk.autk.entries j).body))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

instance {d q ℓ : ℕ} : Nonempty (EvalKeyPair d q ℓ) :=
  ⟨⟨⟨fun _ => 0⟩, ⟨fun _ => 0⟩⟩⟩

/-- Joint distribution of BGV relinearization (`s^2 → s`) and substitution (`τ_k(s) → s`, Galois
when `Nat.Coprime k d`) evaluation keys paired with a BGV encryption of `m` sampled via
`encryptLaw` under the same secret `s`. -/
noncomputable def withEvalKeysLaw {d q t : ℕ} (ℓ : ℕ) [NeZero q] (b k : ℕ)
    (hk : Odd k) (secretLaw errorLaw : PMF (Negacyclic (ZMod q) d))
    (m : Negacyclic (ZMod t) d) : PMF (EvalKeyPair d q ℓ × Ciphertext d q) := do
  let s ← secretLaw
  let rlk ← kskLaw ℓ b (errorLaw.map ((t : ZMod q) • ·)) s (s ^ 2)
  let autk ← kskLaw ℓ b (errorLaw.map ((t : ZMod q) • ·)) s (galoisAutomorph k hk s)
  let ct ← encryptLaw errorLaw s m
  return (⟨rlk, autk⟩, ct)

/-- When the modular error law is the reduction of `intErrorLaw`, the ciphertext component of
`withEvalKeysLaw` is sampled directly via `Basic.encrypt`. -/
theorem withEvalKeysLaw_map_castPoly {d q t : ℕ} (ℓ : ℕ) [NeZero q] (b k : ℕ)
    (hk : Odd k) (secretLaw : PMF (Negacyclic (ZMod q) d))
    (intErrorLaw : PMF (Negacyclic ℤ d)) (m : Negacyclic (ZMod t) d) :
    withEvalKeysLaw ℓ b k hk secretLaw (intErrorLaw.map (castPoly (q := q))) m = do
      let s ← secretLaw
      let rlk ← kskLaw ℓ b ((intErrorLaw.map (castPoly (q := q))).map ((t : ZMod q) • ·)) s
        (s ^ 2)
      let autk ← kskLaw ℓ b ((intErrorLaw.map (castPoly (q := q))).map ((t : ZMod q) • ·)) s
        (galoisAutomorph k hk s)
      let a ← PMF.uniformOfFintype (Negacyclic (ZMod q) d)
      let e ← intErrorLaw
      return (⟨rlk, autk⟩, encrypt t s a e m) := by
  simp only [withEvalKeysLaw, encryptLaw_map_castPoly, pmf_norm]

/-- Hybrid joint distribution where `(rlk, autk)` are independent uniform evaluation keys. -/
noncomputable def withUniformEvalKeysLaw {d q t : ℕ} (ℓ : ℕ) [NeZero q]
    (secretLaw errorLaw : PMF (Negacyclic (ZMod q) d)) (m : Negacyclic (ZMod t) d) :
    PMF (EvalKeyPair d q ℓ × Ciphertext d q) := do
  let evk ← PMF.uniformOfFintype (EvalKeyPair d q ℓ)
  let ct ← ciphertextLaw secretLaw errorLaw m
  return (evk, ct)

/-- Four-hop concrete fixed-message confidentiality bound with BGV relinearization and substitution
evaluation keys: separates evaluation-key decoupling from rank-1 `ModuleLWE` advantage (hiding
preselected `m₀, m₁` via `Nat.Coprime t q`). -/
theorem evalKey_fixedMessage_advantage_le {d q t ℓ : ℕ} [NeZero q]
    (hcop : Nat.Coprime t q) (b k : ℕ) (hk : Odd k)
    (secretLaw errorLaw : PMF (Fin 1 → Fin d → ZMod q)) (m₀ m₁ : Negacyclic (ZMod t) d)
    (D : EvalKeyPair d q ℓ × Ciphertext d q → ProbComp Bool) :
    let evalD (p : PMF (EvalKeyPair d q ℓ × Ciphertext d q)) : Game :=
      p.bind fun x => ProbComp.eval (D x)
    let realG m := evalD (withEvalKeysLaw ℓ b k hk (polyLaw secretLaw) (polyLaw errorLaw) m)
    let unifG m := evalD (withUniformEvalKeysLaw ℓ (polyLaw secretLaw) (polyLaw errorLaw) m)
    let D_lwe m A b_vec := do
      let evk ← ProbComp.uniform (EvalKeyPair d q ℓ)
      D (evk, scaleShiftCt t (castPoly (centerLiftPoly m)) (pairToCtEquiv d q (A, b_vec)))
    Game.advantage (realG m₀) (realG m₁) ≤
      Game.advantage (realG m₀) (unifG m₀) + Game.advantage (realG m₁) (unifG m₁) +
      (ModuleLWE.advantage secretLaw errorLaw (D_lwe m₀) +
       ModuleLWE.advantage secretLaw errorLaw (D_lwe m₁)) := by
  dsimp only
  let secP := polyLaw secretLaw
  let errP := polyLaw errorLaw
  let evalD (p : PMF (EvalKeyPair d q ℓ × Ciphertext d q)) : Game :=
    p.bind fun x => ProbComp.eval (D x)
  let D_unif (ct : Ciphertext d q) : ProbComp Bool := do
    let evk ← ProbComp.uniform (EvalKeyPair d q ℓ)
    D (evk, ct)
  have hhyb_eq (m : Negacyclic (ZMod t) d) :
      evalD (withUniformEvalKeysLaw ℓ secP errP m) =
        (ciphertextLaw secP errP m).bind fun ct => ProbComp.eval (D_unif ct) := by
    simp only [evalD, withUniformEvalKeysLaw, D_unif, pmf_norm, ProbComp.eval_uniform]
    pmf_swap
  have hmid := fixedMessage_advantage_le hcop secretLaw errorLaw m₀ m₁ D_unif
  rw [← hhyb_eq m₀, ← hhyb_eq m₁] at hmid
  have hbound :
      Game.advantage (evalD (withEvalKeysLaw ℓ b k hk secP errP m₀))
        (evalD (withEvalKeysLaw ℓ b k hk secP errP m₁)) ≤
      Game.advantage (evalD (withEvalKeysLaw ℓ b k hk secP errP m₀))
        (evalD (withUniformEvalKeysLaw ℓ secP errP m₀)) +
      (ModuleLWE.advantage secretLaw errorLaw (fun A b_vec =>
          D_unif (scaleShiftCt t (castPoly (centerLiftPoly m₀)) (pairToCtEquiv d q (A, b_vec)))) +
        ModuleLWE.advantage secretLaw errorLaw (fun A b_vec =>
          D_unif (scaleShiftCt t (castPoly (centerLiftPoly m₁)) (pairToCtEquiv d q (A, b_vec))))) +
      Game.advantage (evalD (withEvalKeysLaw ℓ b k hk secP errP m₁))
        (evalD (withUniformEvalKeysLaw ℓ secP errP m₁)) := by
    game_trans (evalD (withUniformEvalKeysLaw ℓ secP errP m₀)),
      (evalD (withUniformEvalKeysLaw ℓ secP errP m₁)) using [le_rfl, hmid, le_rfl]
  exact hbound.trans_eq (by ac_rfl)

/-- Canonical encoding of `(evk, sampleWord)`. -/
@[expose] def encodeEvalAndSample {d q ℓ : ℕ} (evk : EvalKeyPair d q ℓ)
    (sampleWord : List Bool) : List Bool :=
  encProd (encProd encBits encBits) encBits ((encodeKSK evk.rlk, encodeKSK evk.autk), sampleWord)

/-- Real circular-security ensemble: `(rlk(s), autk(s))` paired with rank-1 `(a, a * s + e)`. -/
noncomputable def circularRealEnsemble (d q t b ℓ k : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (hk : ∀ κ, Odd (k κ))
    (secret error : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ))) (κ : ℕ) : PMF (List Bool) := do
  let s ← secret κ
  let sP := Negacyclic.ofCoeffs (s 0)
  let rlk ← kskLaw (ℓ κ) (b κ) ((polyLaw (error κ)).map ((t κ : ZMod (q κ)) • ·)) sP (sP ^ 2)
  let autk ← kskLaw (ℓ κ) (b κ) ((polyLaw (error κ)).map ((t κ : ZMod (q κ)) • ·)) sP
    (galoisAutomorph (k κ) (hk κ) sP)
  let A ← PMF.uniformOfFintype (Matrix (Fin 1) (Fin 1) (Fin (d κ) → ZMod (q κ)))
  let e ← error κ
  return encodeEvalAndSample ⟨rlk, autk⟩ (ModuleLWE.encodeSample (A, ModuleLWE.sample A s e))

/-- Ideal circular-security ensemble: uniform `(rlk, autk)` paired with uniform `(a, u)`. -/
noncomputable def circularIdealEnsemble (d q ℓ : ℕ → ℕ) [∀ κ, NeZero (q κ)] (κ : ℕ) :
    PMF (List Bool) := do
  let evk ← PMF.uniformOfFintype (EvalKeyPair (d κ) (q κ) (ℓ κ))
  let p ← PMF.uniformOfFintype
    (Matrix (Fin 1) (Fin 1) (Fin (d κ) → ZMod (q κ)) × (Fin 1 → Fin (d κ) → ZMod (q κ)))
  return encodeEvalAndSample evk (ModuleLWE.encodeSample p)

/-- Explicit BGV circular-security assumption for single-key relinearization (`s^2 → s`) and
substitution (`τ_k(s) → s`, a Galois key when `Nat.Coprime k d`) evaluation keys paired with a
rank-1 Module-LWE sample.

This assumption is novel to this library. It requires *joint* pseudorandomness of the encoded
pair `(rlk, autk)` (both `t`-scaled key-switching keys encrypting functions of `s` under `s`)
together with a rank-1 sample `(a, a * s + e)` against uniform strict-PPT word distinguishers,
including for odd non-invertible substitutions (for example `k = d = 3`, where `τ_3` sends `X`
to `X ^ 3 = -1` and is not injective on `Negacyclic R 3`). This development establishes no
comparison between premises at different indices. Unlike `Encryption.CircularSecure` (bitwise
self-encryption under a generic PKE), the payload here fixes a quadratic key-switching key and a
ring-substitution key. By analogy with practical BGV schemes, relinearization keys and rotation
keys for invertible substitutions play this role when the joint indistinguishability of the
published evaluation keys and ciphertexts is stated as a separate assumption; fresh masks and
errors by themselves give no guarantee about the correlated payload. The checked implication
proved here keeps the Module-LWE sample and discards the keys to recover rank-1
`DecisionModuleLWEWith` (`CircularSecure.decisionModuleLWEWith`), while the converse is not known
to follow from `DecisionModuleLWEWith` alone. -/
def CircularSecure (d q t b ℓ k : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (hk : ∀ κ, Odd (k κ))
    (secret error : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ))) : Prop :=
  ComputationallyIndistinguishable (circularRealEnsemble d q t b ℓ k hk secret error)
    (circularIdealEnsemble d q ℓ)

/-- Projecting out the sample component from `CircularSecure` yields rank-1
`DecisionModuleLWEWith`. -/
theorem CircularSecure.decisionModuleLWEWith {d q t b ℓ k : ℕ → ℕ} [∀ κ, NeZero (q κ)]
    {hk : ∀ κ, Odd (k κ)}
    {secret error : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ))}
    (hcirc : CircularSecure d q t b ℓ k hk secret error) :
    DecisionModuleLWEWith (fun _ => 1) (fun _ => 1) d q secret error := by
  rw [decisionModuleLWEWith_iff_encoded]
  let proj : ℕ → List Bool → List Bool := fun _ word =>
    ((Decoder.pair (Decoder.pair Decoder.bits Decoder.bits) Decoder.bits).decode word).2
  have hdec :=
    (Decoder.pair (Decoder.pair Decoder.bits Decoder.bits) Decoder.bits).computableInPolyTime
  have hproj : ComputableInPolyTime (fun p : ℕ × List Bool => proj p.1 p.2)
      (encProd encUnary encBits) encBits := by
    polytime
  have hmap := hcirc.map (f := proj) hproj
  have hL : (fun κ => (circularRealEnsemble d q t b ℓ k hk secret error κ).map (proj κ)) =
      ModuleLWE.realEnsemble (fun _ => 1) (fun _ => 1) d q secret error := by
    funext κ
    unfold circularRealEnsemble ModuleLWE.realEnsemble ModuleLWE.sampleLaw
    simp only [proj, encodeEvalAndSample, Decoder.decode_enc, pmf_norm, PMF.bind_const]
  have hR : (fun κ => (circularIdealEnsemble d q ℓ κ).map (proj κ)) =
      ModuleLWE.uniformEnsemble (fun _ => 1) (fun _ => 1) d q := by
    funext κ
    unfold circularIdealEnsemble ModuleLWE.uniformEnsemble
    simp only [proj, encodeEvalAndSample, Decoder.decode_enc, pmf_norm, PMF.bind_const]
    rfl
  rwa [hL, hR] at hmap

/-- Encoded joint ensemble of BGV evaluation keys `(rlk, autk)` and encryption of `m`. -/
noncomputable def evalKeyEncodedEnsemble (d q t b ℓ k : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (hk : ∀ κ, Odd (k κ))
    (secret error : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ)))
    (m : (κ : ℕ) → Negacyclic (ZMod (t κ)) (d κ)) (κ : ℕ) : PMF (List Bool) :=
  (withEvalKeysLaw (ℓ κ) (b κ) (k κ) (hk κ) (polyLaw (secret κ))
    (polyLaw (error κ)) (m κ)).map fun x => encodeEvalAndSample x.1 (encodeCiphertext x.2)

/-- Fixed-message confidentiality step with BGV relinearization and substitution keys (Galois
keys when `Nat.Coprime k d`): under the novel joint pseudorandomness assumption `CircularSecure` and
`Nat.Coprime (t κ) (q κ)`, the joint encoded distributions of `(rlk, autk, ct(m₀))` and
`(rlk, autk, ct(m₁))` for two preselected poly-time computable message families `m₀, m₁`
(independent of the sampled evaluation keys) are `ComputationallyIndistinguishable`. -/
theorem evalKey_fixedMessage_of_circularSecure (d q t b ℓ k : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (hk : ∀ κ, Odd (k κ))
    (secret error : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ)))
    (m₀ m₁ : (κ : ℕ) → Negacyclic (ZMod (t κ)) (d κ)) (hcop : ∀ κ, Nat.Coprime (t κ) (q κ))
    (hq : ComputableInPolyTime q encUnary encNat) (ht : ComputableInPolyTime t encUnary encNat)
    (hm₀ : ComputableInPolyTime
      (fun κ => coeffResidues (castPoly (q := q κ) (centerLiftPoly (m₀ κ))))
      encUnary (encList encNat))
    (hm₁ : ComputableInPolyTime
      (fun κ => coeffResidues (castPoly (q := q κ) (centerLiftPoly (m₁ κ))))
      encUnary (encList encNat))
    (hcirc : CircularSecure d q t b ℓ k hk secret error) :
    ComputationallyIndistinguishable (evalKeyEncodedEnsemble d q t b ℓ k hk secret error m₀)
      (evalKeyEncodedEnsemble d q t b ℓ k hk secret error m₁) := by
  have h_unif (m : (κ : ℕ) → Negacyclic (ZMod (t κ)) (d κ))
      (hm : ComputableInPolyTime
        (fun κ => coeffResidues (castPoly (q := q κ) (centerLiftPoly (m κ))))
        encUnary (encList encNat)) :
      ComputationallyIndistinguishable (evalKeyEncodedEnsemble d q t b ℓ k hk secret error m)
        (circularIdealEnsemble d q ℓ) := by
    let post : ℕ → List Bool → List Bool := fun κ word =>
      let pair := (Decoder.pair (Decoder.pair Decoder.bits Decoder.bits) Decoder.bits).decode word
      encProd (encProd encBits encBits) encBits
        (pair.1, scaleShiftWord (q κ) (t κ)
          (coeffResidues (castPoly (q := q κ) (centerLiftPoly (m κ)))) pair.2)
    have hdec :=
      (Decoder.pair (Decoder.pair Decoder.bits Decoder.bits) Decoder.bits).computableInPolyTime
    have hsc := computableInPolyTime_scaleShiftWord hq ht hm
    have hpost : ComputableInPolyTime (fun p : ℕ × List Bool => post p.1 p.2)
        (encProd encUnary encBits) encBits := by
      have hpair : ComputableInPolyTime
          (fun p : ℕ × List Bool =>
            (Decoder.pair (Decoder.pair Decoder.bits Decoder.bits) Decoder.bits).decode p.2)
          (encProd encUnary encBits) (encProd (encProd encBits encBits) encBits) := by polytime
      exact (hpair.fst'.prod (hsc.comp ((ComputableInPolyTime.fst encUnary encBits).prod
        hpair.snd'))).of_enc_eq fun _ => rfl
    have hpost_apply (κ : ℕ) (evk : EvalKeyPair (d κ) (q κ) (ℓ κ))
        (p : Matrix (Fin 1) (Fin 1) (Fin (d κ) → ZMod (q κ)) × (Fin 1 → Fin (d κ) → ZMod (q κ))) :
        post κ (encodeEvalAndSample evk (ModuleLWE.encodeSample p)) =
          encodeEvalAndSample evk (ModuleLWE.encodeSample
            (scaleShiftSample (t κ) (castPoly (centerLiftPoly (m κ))) p)) := by
      simp only [post, encodeEvalAndSample, Decoder.decode_enc, scaleShiftWord_encodeSample (m κ)]
    have hmap := hcirc.map (f := post) hpost
    have hL : (fun κ => (circularRealEnsemble d q t b ℓ k hk secret error κ).map (post κ)) =
        evalKeyEncodedEnsemble d q t b ℓ k hk secret error m := by
      funext κ
      unfold circularRealEnsemble evalKeyEncodedEnsemble withEvalKeysLaw
      simp only [pmf_norm]
      refine congrArg (PMF.bind _) (funext fun s => congrArg (PMF.bind _) (funext fun rlk =>
        congrArg (PMF.bind _) (funext fun autk => ?_)))
      have hct := congrArg
        (PMF.map fun ct => encodeEvalAndSample ⟨rlk, autk⟩ (encodeCiphertext ct))
        (encryptLaw_eq_sample_map (hcop κ) (error κ) s (m κ))
      simpa only [pmf_norm, hpost_apply, encodeCiphertext, scaleShiftSample, PMF.map] using hct.symm
    have hR : (fun κ => (circularIdealEnsemble d q ℓ κ).map (post κ)) =
        circularIdealEnsemble d q ℓ := by
      funext κ
      unfold circularIdealEnsemble
      simp only [pmf_norm]
      refine congrArg (PMF.bind _) (funext fun evk => ?_)
      conv_rhs =>
        rw [← uniform_map_scaleShiftSample (hcop κ) (castPoly (centerLiftPoly (m κ))),
          PMF.bind_map]
      dsimp only [Function.comp_def]
      exact congrArg (PMF.bind _) (funext fun p => congrArg PMF.pure (hpost_apply κ evk p))
    rwa [hL, hR] at hmap
  exact (h_unif m₀ hm₀).trans (h_unif m₁ hm₁).symm

end FixedMessageConfidentiality

end Cslib.Crypto.RLWE.BGV
