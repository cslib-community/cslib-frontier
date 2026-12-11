/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.SIS.ModuleEncryption.Native
public import CslibFrontier.Crypto.Computational.SIS.ModuleEncryption.Sampling
public import CslibFrontier.Crypto.Computational.SIS.Module.ApproximateSampling
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Foundations.Data.List.RowMajor
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Tactic.RealizePPT

/-!
# Native randomized Module-LWE key generation

The existing centered-binomial samplers, structured matrix sampler and key generator compose
into a joint sampler of the actual signed secret and its public key. Rank, degree, both noise
widths and precision are unary; the modulus is binary. The existing secret/public codecs are
paired directly. These are original composition results, with no security assertion.

## Main results

* `exists_isPPTOn_moduleLWEKeyGenJoint`: native joint law, approximation and public marginal.

The native joint sampler retains the same secret used by `moduleLWEKeyGen`. Exact CBD draws
introduce no approximation error; only the structured matrix sampler contributes error.
No no-wrap margin is needed: the signed secret is interpreted by its residue when used.
-/

public section

namespace Cslib.Crypto

open Turing.MultiTapeTM Probability ProbComp
open scoped ENNReal

/-- Private parameter bundle for native Module-LWE key generation: module rank, ring degree,
secret/error centered-binomial widths, matrix-sampling precision, and binary modulus. -/
private structure Params where
  /-- Module rank `k` (unary `encUnary`). -/
  rank : ℕ
  /-- Polynomial ring degree `n` (unary `encUnary`). -/
  degree : ℕ
  /-- Centered-binomial width `ηs` for the secret (unary `encUnary`). -/
  secretWidth : ℕ
  /-- Centered-binomial width `ηe` for the error (unary `encUnary`). -/
  errorWidth : ℕ
  /-- Sampling precision bits (unary `encUnary`). -/
  precision : ℕ
  /-- Binary modulus `q` (`encNat`). -/
  modulus : ℕ

private def Params.ofTuple : (((ℕ × ℕ) × ℕ × ℕ) × ℕ × ℕ) → Params
  | (((k, n), ηs, ηe), precision, q) => ⟨k, n, ηs, ηe, precision, q⟩

private abbrev Rows := List (List ℤ)

/-- Private flat encoding of `Params`: framed unary `rank`, `degree`, `secretWidth`, `errorWidth`,
and `precision`, followed by binary `encNat` `modulus`. -/
private enc_structure encParams : Params where
  rank : encUnary,
  degree : encUnary,
  secretWidth : encUnary,
  errorWidth : encUnary,
  precision : encUnary,
  modulus : encNat

private def rowEncoding : Rows ↪ List Bool := encList (encList encIntBin)

private def encodeRows (rows : Rows) : List Bool := encList encIntBin rows.flatten

private theorem encodeRows_polyTime :
    ComputableInPolyTime encodeRows rowEncoding encBits :=
  (ComputableInPolyTime.flatMapWithInput (encA := encList encIntBin) .id' (.snd _ _)).of_enc_eq
    fun rows => congrArg (encList encIntBin) rows.flatten_eq_flatMap

private theorem encodeRows_ofFn {k n : ℕ} (z : Fin k → Fin n → ℤ) :
    encodeRows (List.ofFn fun j => List.ofFn (z j)) = ModuleSIS.encodeVec z := by
  unfold encodeRows ModuleSIS.encodeVec SIS.encodeVec flattenPolyVec
  simpa only [List.ofFn_eq_map, List.flatMap_def, Function.comp_def, Function.uncurry] using
    congrArg (encList encIntBin) (List.flatMap_ofFn_prod z)

private noncomputable def sampledKeys
    (sample : (((ℕ × ℕ) × ℕ) × ℕ × ℕ) → ProbComp (List Bool))
    (run : (((ℕ × ℕ) × ℕ) × List Bool × List Bool × List Bool) → List Bool)
    (a : Params) : ProbComp (List Bool × List Bool) := do
  let secret ← OracleComp.replicate a.rank
    (OracleComp.replicate a.degree (sampleCenteredBinomial a.secretWidth))
  let matrix ← sample (((a.rank, a.rank), a.degree), a.precision, a.modulus)
  let error ← OracleComp.replicate a.rank
    (OracleComp.replicate a.degree (sampleCenteredBinomial a.errorWidth))
  return (encodeRows secret,
    run (((a.rank, a.degree), a.modulus), (matrix, encodeRows secret, encodeRows error)))

private theorem sampledKeys_ppt
    (sample : (((ℕ × ℕ) × ℕ) × ℕ × ℕ) → ProbComp (List Bool))
    (run : (((ℕ × ℕ) × ℕ) × List Bool × List Bool × List Bool) → List Bool)
    (hsample : IsPPTOn
      (encProd (encProd (encProd encUnary encUnary) encUnary) (encProd encUnary encNat))
      encBits sample)
    (hrun : ComputableInPolyTime run
      (encProd (encProd (encProd encUnary encUnary) encNat)
        (encProd encBits (encProd encBits encBits))) encBits) :
    IsPPTOn encParams (encProd encBits encBits) (sampledKeys sample run) := by
  have _ : ComputableInPolyTime encodeRows (encList (encList encIntBin)) encBits :=
    encodeRows_polyTime
  have _ := isPPTOn_moduleLWECenteredBinomialRows
  realize_ppt [sampledKeys]

private theorem sampledKeys_eval
    (sample : (((ℕ × ℕ) × ℕ) × ℕ × ℕ) → ProbComp (List Bool))
    (run : (((ℕ × ℕ) × ℕ) × List Bool × List Bool × List Bool) → List Bool)
    (k n ηs ηe precision q : ℕ) :
    eval (sampledKeys sample run ⟨k, n, ηs, ηe, precision, q⟩) = (do
      let z ← eval (OracleComp.replicateFin k (OracleComp.replicateFin n
        (sampleCenteredBinomial ηs)))
      let word ← eval (sample (((k, k), n), precision, q))
      let e ← eval (OracleComp.replicateFin k (OracleComp.replicateFin n
        (sampleCenteredBinomial ηe)))
      return (ModuleSIS.encodeVec z,
        run (((k, n), q), (word, ModuleSIS.encodeVec z, ModuleSIS.encodeVec e)))) := by
  simp only [sampledKeys, eval_bind, eval_pure, eval_moduleLWECenteredBinomialRows, encodeRows_ofFn,
    pmf_norm]

/-- One native randomized key generator returns the actual signed CBD secret and its public
key, using the existing codecs. Its exact joint law uses the actual bounded modular matrix
sampler; the ideal joint law retains that same secret and uses `moduleLWEPublicKeyLaw`.
Only the matrix introduces approximation: the CBD secret and error are sampled exactly.
All dimensions, CBD widths and precision are unary inputs; the modulus is binary. -/
theorem exists_isPPTOn_moduleLWEKeyGenJoint :
    ∃ generate : (((ℕ × ℕ) × ℕ × ℕ) × ℕ × ℕ) → ProbComp (List Bool × List Bool),
      IsPPTOn
        (encProd (encProd (encProd encUnary encUnary) (encProd encUnary encUnary))
          (encProd encUnary encNat)) (encProd encBits encBits) generate ∧
      ∀ (k n ηs ηe precision q : ℕ) (hq : 0 < q),
        let : NeZero q := ⟨hq.ne'⟩
        let secrets := eval (OracleComp.replicateFin k
          (OracleComp.replicateFin n (sampleCenteredBinomial ηs)))
        let errors := eval (OracleComp.replicateFin k
          (OracleComp.replicateFin n (sampleCenteredBinomial ηe)))
        let noise := (eval (OracleComp.replicateFin n (sampleCenteredBinomial ηe))).map
          (fun z i => (z i : ZMod q))
        let actual := eval (generate (((k, n), ηs, ηe), precision, q))
        actual = (do
          let z ← secrets
          let A ← PMF.pi fun _ : Fin k => PMF.pi fun _ : Fin k => PMF.pi fun _ : Fin n =>
            (eval (sampleModNat (q.size + precision) q)).map (Nat.cast : ℕ → ZMod q)
          let e ← errors
          return (ModuleSIS.encodeVec z, ModuleLWE.encodeSample
            (moduleLWEKeyGen A (fun j i => (z j i : ZMod q)) (fun j i => (e j i : ZMod q))))) ∧
        CloseTo (do
          let z ← secrets
          let pk ← moduleLWEPublicKeyLaw k n q noise (PMF.pure (fun j i => (z j i : ZMod q)))
          return (ModuleSIS.encodeVec z, ModuleLWE.encodeSample pk)) actual
          ((k : ℝ≥0∞) * k * n / 2 ^ precision) ∧
        CloseTo
          ((moduleLWEPublicKeyLaw k n q noise
            (secrets.map (fun z j i => (z j i : ZMod q)))).map ModuleLWE.encodeSample)
          (actual.map Prod.snd) ((k : ℝ≥0∞) * k * n / 2 ^ precision) := by
  obtain ⟨sample, hppt, hlaw⟩ := exists_isPPTOn_sampleEncodedModuleMatrixWithPrecision
  obtain ⟨run, hnative, hrun⟩ := exists_computableInPolyTime_moduleLWEKeyGen
  refine ⟨fun p => sampledKeys sample run (Params.ofTuple p),
    (sampledKeys_ppt sample run hppt hnative).preprocess (prepare := Params.ofTuple)
      (by realize_ppt [Params.ofTuple]),
    fun k n ηs ηe precision q hq => ?_⟩
  let : NeZero q := ⟨hq.ne'⟩
  dsimp only [Params.ofTuple]
  have hraw := sampledKeys_eval sample run k n ηs ηe precision q
  obtain ⟨hmatrix, hclose⟩ := hlaw k k n precision q hq
  let matrices : PMF (Matrix (Fin k) (Fin k) (Fin n → ZMod q)) :=
    PMF.pi fun _ => PMF.pi fun _ => PMF.pi fun _ =>
      (eval (sampleModNat (q.size + precision) q)).map Nat.cast
  change eval (sample (((k, k), n), precision, q)) = matrices.map ModuleSIS.encodeMatrix at hmatrix
  have he := by
    simpa only [eval_replicateFin, eval_map] using
      eval_replicateFin_map_coords k (OracleComp.replicateFin n (sampleCenteredBinomial ηe))
        (fun z i => (z i : ZMod q))
  have hj := CloseTo.bind_right
    (eval (OracleComp.replicateFin k (OracleComp.replicateFin n (sampleCenteredBinomial ηs))))
    fun z _ => hclose.bind_left fun word =>
      (eval (OracleComp.replicateFin k (OracleComp.replicateFin n
        (sampleCenteredBinomial ηe)))).map fun e =>
          (ModuleSIS.encodeVec z,
            run (((k, n), q), (word, ModuleSIS.encodeVec z, ModuleSIS.encodeVec e)))
  refine ⟨?_, (fun hjoint => ⟨hjoint, ?marginal⟩) ?joint⟩
  · rw [hraw, hmatrix]
    simp only [hrun k n q hq, pmf_norm]; rfl
  case joint =>
    rw [hraw]
    simp only [moduleLWEPublicKeyLaw, he, pmf_norm]
    simp only [PMF.bind_map, Function.comp_def, hrun k n q hq] at hj
    simpa only [PMF.map, Function.comp_def] using hj
  case marginal =>
    simpa only [moduleLWEPublicKeyLaw, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
      PMF.map_bind, PMF.pure_map, PMF.pure_bind, PMF.bind_bind, PMF.bind_map,
      Function.comp_def] using hjoint.map Prod.snd

end Cslib.Crypto
