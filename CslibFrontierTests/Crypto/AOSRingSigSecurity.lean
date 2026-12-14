/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Protocols.AOSRingSig.Security
public import CslibFrontier.Crypto.Protocols.AOSRingSig.Anonymity
public import CslibFrontier.Crypto.Protocols.AOSRingSig.Scheme
public import CslibFrontier.Crypto.Computational.DiscreteLog
public import CslibFrontier.Languages.Probabilistic.Basic
public import CslibFrontier.Computability.Probabilistic.Parameter
public import CslibFrontierTests.Crypto.PrimeFieldGroups
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Crypto.Negligible.InversePolynomial
import CslibFrontier.Languages.Probabilistic.Repeat

/-!
# Concrete, Instantiation, and Nonvacuity Tests for Word-ROM AOS Ring Signatures

Tests the word-level CDS-style and homogeneous Schnorr AOS ring-signature security modules
(`CslibFrontier.Crypto.Protocols.AOSRingSig.Security`):

1. **Concrete `d7` / `d23` checks:** positive verification and two-transcript witness extraction on
   `cdsVerifyCheck`, `cdsForkIdx`, `cdsForkCoord`, `cdsForkExtract`, `aosVerifyCheck`,
   `aosForkIdx`, `aosForkCoord`, and `aosForkExtract`, plus signed-message log rejection.
2. **Concrete-parameter asymptotic instantiations:** specializes `DiscreteLog.cdsRingEufCma` and
   `DiscreteLog.aosRingEufCma` to concrete `w n := n + 2` and `ringSize _ := 2`, discharging
   the polynomial-time, positivity, and width side conditions directly.
3. **Fixed-group nonvacuity witnesses (`not_cdsRingEufCma_const` and
   `not_aosRingEufCma_const`):** explicit 1-RO-query strict oracle-PPT forgers breaking `RingEUFCMA`
   over the fixed group `d7` in `primeFields`, demonstrating that
   `PrimeOrderGroupFamily.DiscreteLog` is load-bearing in both EUF-CMA theorems.
-/

public section

namespace CslibFrontierTests.Crypto.AOSRingSigSecurity

open Cslib
open Cslib.Crypto
open Cslib.Crypto.PrimeOrderGroupFamily
open Cslib.Crypto.Protocols
open Cslib.Crypto.Protocols.AOSRingSig
open Cslib.OracleComp
open Cslib.Probability
open CslibFrontierTests.Crypto.PrimeFieldGroups
open Turing.MultiTapeTM
open scoped NNReal

/-- Fixed `p = 7` group descriptor in `primeFields`. -/
abbrev d7 : PrimeDesc := ⟨7, by decide⟩

/-- Fixed `p = 23` group descriptor in `primeFields`. -/
abbrev d23 : PrimeDesc := ⟨23, by decide⟩

/-- Test 2-member ring over `d7` with public keys `3 • 1` and `5 • 1`. -/
noncomputable def testRing7 : List (List Bool) :=
  [primeFields.encode d7 (3 : ZMod (primeFields.order d7)),
   primeFields.encode d7 (5 : ZMod (primeFields.order d7))]

/-- Test 2-member ring over `d23` with public keys `6 • 1` and `11 • 1`. -/
noncomputable def testRing23 : List (List Bool) :=
  [primeFields.encode d23 (6 : ZMod (primeFields.order d23)),
   primeFields.encode d23 (11 : ZMod (primeFields.order d23))]

/-- Commitment hash input for the `d7` concrete CDS ring-signature check. -/
noncomputable def cdsCommitPt7 : List Bool :=
  encRingHashInput ⟨testRing7, [true], encList encBits
    [primeFields.schnorrCommitBits (d7, (2 : ℕ).bits),
     primeFields.schnorrCommitBits (d7, (1 : ℕ).bits)]⟩

/-- Valid `d7` CDS ring signature with variable challenge branch `chal0 % 4`. -/
noncomputable def cdsSig7 (chal0 : ℕ) : List Bool :=
  let c0 := (chal0 % 4).bits
  let c1 := ((7 + 3 - chal0 % 4) % 7).bits
  let s0 := ((2 + (chal0 % 4) * 3) % 7).bits
  let s1 := ((1 + ((7 + 3 - chal0 % 4) % 7) * 5) % 7).bits
  let t0 := primeFields.schnorrRecoverCommitBits (d7, testRing7.getD 0 [], c0, s0)
  let t1 := primeFields.schnorrRecoverCommitBits (d7, testRing7.getD 1 [], c1, s1)
  encCDSRingSigWord ⟨[t0, t1], [c0, c1], [s0, s1]⟩

/-- Concrete `d7` CDS transcript output paired with a minimal single-entry RO table. -/
noncomputable def cdsOut7 (chal0 : ℕ) : (List Bool × List Bool) × RingForkState :=
  let st : RingForkState :=
    { table := [(cdsCommitPt7, (3 : ℕ).bits)]
      roKeys := [cdsCommitPt7]
      log := []
      count := 1
      used := 0 }
  (([true], cdsSig7 chal0), st)

private theorem zmod_val_one_bits (p : ℕ) :
    (ZMod.val (1 : ZMod p)).bits = (1 % p).bits := by
  rw [ZMod.val_one_eq_one_mod]

private theorem zmod_val_3_7 : (ZMod.val (3 : ZMod 7)).bits = (3 % 7).bits := by
  rw [show (3 : ZMod 7) = ((3 : ℕ) : ZMod 7) from rfl, ZMod.val_natCast]

private theorem zmod_val_5_7 : (ZMod.val (5 : ZMod 7)).bits = (5 % 7).bits := by
  rw [show (5 : ZMod 7) = ((5 : ℕ) : ZMod 7) from rfl, ZMod.val_natCast]

private theorem zmod_val_6_23 : (ZMod.val (6 : ZMod 23)).bits = (6 % 23).bits := by
  rw [show (6 : ZMod 23) = ((6 : ℕ) : ZMod 23) from rfl, ZMod.val_natCast]

private theorem zmod_val_11_23 : (ZMod.val (11 : ZMod 23)).bits = (11 % 23).bits := by
  rw [show (11 : ZMod 23) = ((11 : ℕ) : ZMod 23) from rfl, ZMod.val_natCast]

private theorem primeFields_smul_bits (d : PrimeDesc) (a k : ℕ) :
    primeFields.smul (d, a, (k % d.val).bits) = (a * k % d.val).bits := by
  have : Fact d.val.Prime := ⟨d.property⟩
  have h := primeFields.smul_encode d a (k : ZMod d.val)
  simpa [primeFields, ZMod.val_natCast, smul_eq_mul, ZMod.val_mul, Nat.mod_mul_mod] using h

private theorem primeFields_add_bits (d : PrimeDesc) (a b : ℕ) :
    primeFields.add (d, (a % d.val).bits, (b % d.val).bits) = ((a + b) % d.val).bits := by
  have : Fact d.val.Prime := ⟨d.property⟩
  have h := primeFields.add_encode d (a : ZMod d.val) (b : ZMod d.val)
  simpa [primeFields, ZMod.val_natCast, ZMod.val_add] using h

private theorem primeSMul_d7_bits (a k : ℕ) :
    primeSMul (d7, a, (k % 7).bits) = (a * k % 7).bits :=
  primeFields_smul_bits d7 a k

private theorem primeAdd_d7_bits (a b : ℕ) :
    primeAdd (d7, (a % 7).bits, (b % 7).bits) = ((a + b) % 7).bits :=
  primeFields_add_bits d7 a b

private theorem primeSMul_d7_one (a : ℕ) :
    primeSMul (d7, a, [true]) = (a % 7).bits := by
  have h1 : (1 % 7).bits = [true] := by decide
  simpa [h1] using primeSMul_d7_bits a 1

private theorem primeSMul_d23_bits (a k : ℕ) :
    primeSMul (d23, a, (k % 23).bits) = (a * k % 23).bits :=
  primeFields_smul_bits d23 a k

private theorem primeAdd_d23_bits (a b : ℕ) :
    primeAdd (d23, (a % 23).bits, (b % 23).bits) = ((a + b) % 23).bits :=
  primeFields_add_bits d23 a b

/-- Concrete `d7` CDS verification, fresh-message log rejection, and two-transcript witness
extraction test. -/
theorem cds_concrete_fork_checks :
    let out1 := cdsOut7 1
    let out2 := cdsOut7 2
    cdsVerifyCheck primeFields d7 testRing7 2 out1.2 [true] out1.1.2 = true ∧
    cdsVerifyCheck primeFields d7 testRing7 2
      { out1.2 with log := [[true]] } [true] out1.1.2 = false ∧
    cdsForkIdx primeFields d7 testRing7 2 out1 = some 0 ∧
    cdsForkCoord testRing7 2 out1 out2 = some ⟨0, by decide⟩ ∧
    cdsForkExtract primeFields d7 testRing7 2 out1 out2 =
      primeFields.encScalar d7 (3 : ZMod (primeFields.order d7)) := by
  simp only [cdsOut7, cdsSig7, cdsCommitPt7, testRing7, cdsVerifyCheck, cdsVerifyPrecheck,
    cdsForkIdx, cdsForkCoord, cdsForkExtract, decoderCDSRingSigWord.decode_enc,
    PrimeOrderGroupFamily.encodeSchnorrVerify, PrimeOrderGroupFamily.schnorrRecoverCommitBits,
    PrimeOrderGroupFamily.schnorrCommitBits, PrimeOrderGroupFamily.encScalar,
    Function.Embedding.coeFn_mk, encNat_apply, List.zip_cons_cons, List.zip_nil_right,
    List.all_cons, List.all_nil, List.getD_cons_zero, List.getD_cons_succ,
    zmod_val_3_7, zmod_val_5_7, zmod_val_one_bits, primeSMul_d7_bits, primeAdd_d7_bits]
  decide

/-- First RO hash point for the `d23` concrete AOS ring-signature check. -/
noncomputable def aosPt (c0 s0 : List Bool) : List Bool :=
  encRingHashInput ⟨testRing23, [false],
    primeFields.schnorrRecoverCommitBits (d23, testRing23.getD 0 [], c0, s0)⟩

/-- Minimal two-entry RO table and state for the `d23` concrete AOS ring-signature check. -/
noncomputable def aosState23 (c0 s0 s1 h0 : List Bool) : RingForkState :=
  let pt0 := aosPt c0 s0
  let pt1 := encRingHashInput ⟨testRing23, [false],
    primeFields.schnorrRecoverCommitBits (d23, testRing23.getD 1 [], h0, s1)⟩
  { table := [(pt0, h0), (pt1, c0)]
    roKeys := [pt0, pt1]
    log := []
    count := 2
    used := 0 }

/-- Concrete `d23` AOS forged-chain transcript parameterized by `(h0b, h1b, s0v, s1v)`. -/
noncomputable def aosForkedOut23 (h0b h1b : List Bool) (s0v s1v : ℕ) :
    (List Bool × List Bool) × RingForkState :=
  let c0 := h1b
  let s0 := (s0v % 23).bits
  let s1 := (s1v % 23).bits
  let sig := encAOSRingSigWord ⟨c0, [s0, s1]⟩
  (([false], sig), aosState23 c0 s0 s1 h0b)

/-- Concrete `d23` AOS cyclic-chain verification, fresh-message log rejection, and two-transcript
witness extraction test. -/
theorem aos_concrete_fork_checks :
    let hA : List Bool := [true, false, false, false]
    let hB : List Bool := [false, true, false, false]
    let outA := aosForkedOut23 hA hB 1 ((3 + ofBits hA * 11) % 23)
    let outB := aosForkedOut23 hB hB 1 ((3 + ofBits hB * 11) % 23)
    aosVerifyCheck primeFields d23 testRing23 4 outA.2 [false] outA.1.2 = true ∧
    aosVerifyCheck primeFields d23 testRing23 4
      { outA.2 with log := [[false]] } [false] outA.1.2 = false ∧
    aosForkIdx primeFields d23 testRing23 4 (1, 0) outA = some 1 ∧
    aosForkCoord testRing23 2 (1, 0) outA outB = some ⟨1, by decide⟩ ∧
    aosForkExtract primeFields d23 testRing23 4 (1, 0) outA outB =
      primeFields.encScalar d23 (11 : ZMod (primeFields.order d23)) := by
  have h10 : ((1 : ℕ) == 0) = false := rfl
  simp only [aosForkedOut23, aosState23, aosPt, testRing23, aosVerifyCheck,
    aosVerifyPrecheckWord, aosTableStep, aosWalkAt, aosPointAt, aosForkIdx, aosForkCoord,
    aosForkExtract, decoderAOSRingSigWord.decode_enc,
    PrimeOrderGroupFamily.schnorrRecoverCommitBits, PrimeOrderGroupFamily.encScalar,
    Function.Embedding.coeFn_mk, encNat_apply, h10, Bool.false_eq_true, ↓reduceIte, Nat.sub_self,
    List.length_cons, List.length_nil, zero_add, List.range_succ, List.range_zero,
    List.foldl_append, List.foldl_cons, List.foldl_nil, List.getD_cons_zero, List.getD_cons_succ,
    zmod_val_6_23, zmod_val_11_23, zmod_val_one_bits, primeSMul_d23_bits, primeAdd_d23_bits]
  decide

/-- Concrete-parameter instantiation of CDS-style ring-signature EUF-CMA with width `w n = n + 2`
and ring size `ringSize n = 2` for any group family satisfying `DiscreteLog`. -/
theorem cdsRingEufCma_widthPlusTwo_ringTwo (F : PrimeOrderGroupFamily)
    {setup : ℕ → ProbComp F.Desc} (hsetup : IsPPT F.encDesc (fun n _ => setup n))
    (hDL : F.DiscreteLog (fun n => (setup n).eval))
    (hwq : ∀ n, ∀ d ∈ (setup n).eval.support, 2 ^ (n + 2) ≤ F.order d) :
    RingEUFCMA F (cdsRingSign F) (cdsRingVerify F) setup (fun n => n + 2) (fun _ => 2) := by
  refine DiscreteLog.cdsRingEufCma F hsetup hDL (w := fun n => n + 2) (ringSize := fun _ => 2)
    ?_ ?_ (fun _ => by omega) (fun _ => by omega) hwq
  · exact ComputableInPolyTime.unary_add' ComputableInPolyTime.id' (ComputableInPolyTime.const 2)
  · exact ComputableInPolyTime.const 2

/-- Concrete-parameter instantiation of homogeneous Schnorr AOS ring-signature EUF-CMA with
width `w n = n + 2` and ring size `ringSize n = 2` for any group family satisfying `DiscreteLog`. -/
theorem aosRingEufCma_widthPlusTwo_ringTwo (F : PrimeOrderGroupFamily)
    {setup : ℕ → ProbComp F.Desc} (hsetup : IsPPT F.encDesc (fun n _ => setup n))
    (hDL : F.DiscreteLog (fun n => (setup n).eval))
    (hwq : ∀ n, ∀ d ∈ (setup n).eval.support, 2 ^ (n + 2) ≤ F.order d) :
    RingEUFCMA F (aosRingSign F) (aosRingVerify F) setup (fun n => n + 2) (fun _ => 2) := by
  refine DiscreteLog.aosRingEufCma F hsetup hDL (w := fun n => n + 2) (ringSize := fun _ => 2)
    ?_ ?_ (fun _ => by omega) (fun _ => by omega) hwq
  · exact ComputableInPolyTime.unary_add' ComputableInPolyTime.id' (ComputableInPolyTime.const 2)
  · exact ComputableInPolyTime.const 2

private noncomputable def constRingForger (pt : List Bool) (mkSig : List Bool → List Bool)
    (_ : ℕ) (_ : List Bool) : FunctionOracleComp Bool (List Bool × List Bool) := do
  let hBits ← List.take 2 <$>
    ProbOracleComp.query (spec := fun _ : Bool × List Bool => List Bool) (true, pt)
  return ([], mkSig hBits)

private theorem isOraclePPT_constRingForger (pt : List Bool) (mkSig : List Bool → List Bool)
    (hmk : ComputableInPolyTime mkSig encBits encBits) :
    IsOraclePPT (encProd encBits encBits) (constRingForger pt mkSig) := by
  have hq := IsOraclePPTOn.query_take (input := encProd encUnary encBits) true
    (ComputableInPolyTime.const pt) (ComputableInPolyTime.const 2)
  exact hq.map_with (f := fun _ h => ([], mkSig h))
    ((ComputableInPolyTime.const (encOut := encBits) []).prod
      (hmk.comp (ComputableInPolyTime.snd _ _)))

private theorem ringKeyGen_one_eq_map (n : ℕ) :
    ProbComp.eval (ringKeyGen primeFields n d7 1) =
      (ProbComp.eval (primeFields.schnorrSigKeyGen n d7)).map
        fun pksk => ([pksk.1], [pksk.2]) := by
  simp only [ringKeyGen, OracleComp.replicate_succ, OracleComp.replicate_zero,
    ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure, PMF.pure_map, PMF.bind_bind,
    PMF.pure_bind]
  exact PMF.bind_pure_comp _ _

private theorem le_succProbability_ringEufCma_of_forger
    (signAlg : ℕ → primeFields.Desc → ℕ → List (List Bool) → ℕ → List Bool → List Bool →
      FunctionOracleComp Unit (List Bool))
    (verifyAlg : primeFields.Desc → ℕ → List (List Bool) → List Bool → List Bool →
      FunctionOracleComp Unit Bool)
    (pt : List Bool) (mkSig : List Bool → List Bool)
    (hwin : ∀ wAns : BitString 2,
      wordCacheRunWith 2 (verifyAlg d7 2 [[true]] [] (mkSig (List.ofFn wAns)))
        [(pt, wAns)] = PMF.pure (true, [(pt, wAns)]))
    (n : ℕ) :
    (ProbComp.eval (primeFields.schnorrSigKeyGen n d7)) ([true], [true]) ≤
      (ringEufCmaGame primeFields signAlg verifyAlg
        (fun _ => pure d7) (fun _ => 2) (fun _ => 1)
        (constRingForger pt mkSig) n) true := by
  simp only [ringEufCmaGame, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
    ProbComp.eval_pure, PMF.pure_bind, ringKeyGen_one_eq_map, PMF.bind_map, PMF.bind_apply]
  refine le_trans ?_ (le_tsum _ ([true], [true]))
  dsimp only [Function.comp_def]
  have hrun :
      ProbOracleComp.runWith
          (ringEufCmaStep primeFields signAlg n d7 2 [[true]] [[true]])
          (constRingForger pt mkSig n
            (encProd primeFields.encDesc (encList encBits) (d7, [[true]])))
          ([], []) =
        (PMF.uniformOfFintype (BitString 2)).map fun wAns =>
          (([], mkSig (List.ofFn wAns)), ([(pt, wAns)], [])) := by
    simp only [constRingForger, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
      ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, ringEufCmaStep, ↓reduceIte,
      memoize_of_none _ _ _ List.lookup_nil, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
      PMF.bind_bind, PMF.map_bind, PMF.pure_bind, PMF.pure_map, Prod.map_apply, id_eq]
    rw [← PMF.bind_pure_comp]
    refine congrArg (PMF.bind _) (funext fun wAns => ?_)
    simp only [Function.comp_def, List.take_of_length_le (by simp : (List.ofFn wAns).length ≤ 2)]
  rw [hrun, PMF.bind_map]
  dsimp only [Function.comp_def]
  have h1 :
      ((PMF.uniformOfFintype (BitString 2)).bind fun wAns =>
          (wordCacheRunWith 2 (verifyAlg d7 2 [[true]] [] (mkSig (List.ofFn wAns)))
            [(pt, wAns)]).bind fun res =>
              PMF.pure (res.1 && !([ ] : List (List Bool)).contains [])) true = 1 := by
    simp only [hwin, PMF.pure_bind, List.contains_nil, Bool.not_false, Bool.and_true,
      PMF.bind_const, PMF.pure_apply, ↓reduceIte]
  rw [h1, mul_one]

private theorem not_ringEufCma_const_of_forger
    (signAlg : ℕ → primeFields.Desc → ℕ → List (List Bool) → ℕ → List Bool → List Bool →
      FunctionOracleComp Unit (List Bool))
    (verifyAlg : primeFields.Desc → ℕ → List (List Bool) → List Bool → List Bool →
      FunctionOracleComp Unit Bool)
    (pt : List Bool) (mkSig : List Bool → List Bool)
    (hmk : ComputableInPolyTime mkSig encBits encBits)
    (hwin : ∀ wAns : BitString 2,
      wordCacheRunWith 2 (verifyAlg d7 2 [[true]] [] (mkSig (List.ofFn wAns)))
        [(pt, wAns)] = PMF.pure (true, [(pt, wAns)])) :
    ¬ RingEUFCMA primeFields signAlg verifyAlg
        (fun _ => pure d7) (fun _ => 2) (fun _ => 1) := by
  intro hsec
  have hneg := (Game.indistinguishable_pure_false_iff _ _).mp hsec
    (constRingForger pt mkSig) (isOraclePPT_constRingForger pt mkSig hmk)
  have hconst : ¬ Negligible (fun n => Game.succProbability
      (ringEufCmaGame primeFields signAlg verifyAlg
        (fun _ => pure d7) (fun _ => 2) (fun _ => 1)
        (constRingForger pt mkSig) n)) := by
    refine not_negligible_of_eventually_ge (c := (1 / 14 : ℝ≥0)) (by norm_num) ?_
    filter_upwards [Filter.eventually_ge_atTop 4] with n hn
    have hclose := (primeFields.closeTo_schnorrSigKeyGen n d7) {([true], [true])}
    simp only [PMF.toOuterMeasure_apply_singleton] at hclose
    have hideal :
        (7⁻¹ : ENNReal) ≤ primeFields.schnorrIdealKeyGen d7 ([true], [true]) := by
      have : NeZero (primeFields.order d7) := ⟨d7.property.ne_zero⟩
      rw [PrimeOrderGroupFamily.schnorrIdealKeyGen, PMF.map_apply]
      refine le_trans ?_ (le_tsum _ (1 : ZMod (primeFields.order d7)))
      have heq :
          (primeFields.encode d7
              ((1 : ZMod (primeFields.order d7)) • primeFields.generator d7),
            primeFields.encScalar d7 (1 : ZMod (primeFields.order d7))) = ([true], [true]) := by
        rw [one_smul]
        simp [primeFields, PrimeOrderGroupFamily.encScalar, zmod_val_one_bits]
      rw [heq]
      simp only [↓reduceIte, PMF.uniformOfFintype_apply, ZMod.card]
      simp
    have hle16 : ((1 / 2 ^ n : ℝ≥0) : ENNReal) ≤ (16⁻¹ : ENNReal) := by
      have hpow : (16 : ENNReal) ≤ (2 : ENNReal) ^ n := by
        exact_mod_cast (show 16 = 2 ^ 4 by decide).symm ▸ Nat.pow_le_pow_right (by omega) hn
      push_cast
      rw [one_div]
      exact ENNReal.inv_le_inv.mpr hpow
    have hkey : ((1 / 14 : ℝ≥0) : ENNReal) ≤
        (ProbComp.eval (primeFields.schnorrSigKeyGen n d7)) ([true], [true]) := by
      have hsumNN : (1 / 14 : ℝ≥0) + 16⁻¹ ≤ 7⁻¹ := by
        rw [← NNReal.coe_le_coe]
        push_cast
        norm_num
      have hsum : ((1 / 14 : ℝ≥0) : ENNReal) + (16⁻¹ : ENNReal) ≤ (7⁻¹ : ENNReal) := by
        simpa using ENNReal.coe_le_coe.mpr hsumNN
      have h1 : (7⁻¹ : ENNReal) ≤
          (ProbComp.eval (primeFields.schnorrSigKeyGen n d7)) ([true], [true]) + (16⁻¹ : ENNReal) :=
        (hideal.trans hclose).trans (add_le_add_right hle16 _)
      exact ENNReal.le_of_add_le_add_right (by simp : (16⁻¹ : ENNReal) ≠ ⊤) (hsum.trans h1)
    have hsucc : (1 / 14 : ℝ≥0) ≤ Game.succProbability
        (ringEufCmaGame primeFields signAlg verifyAlg
          (fun _ => pure d7) (fun _ => 2) (fun _ => 1)
          (constRingForger pt mkSig) n) := by
      rw [Game.succProbability, ← ENNReal.coe_le_coe]
      refine le_trans (hkey.trans (le_succProbability_ringEufCma_of_forger signAlg verifyAlg
        pt mkSig hwin n)) ?_
      rw [ENNReal.coe_toNNReal (PMF.apply_ne_top _ _)]
    exact hsucc
  exact hconst hneg

private def cdsConstPt : List Bool :=
  encRingHashInput ⟨[[true]], [], encList encBits [[]]⟩

private def cdsConstMkSig (hBits : List Bool) : List Bool :=
  let c := (ofBits hBits % 7).bits
  encCDSRingSigWord ⟨[[]], [c], [c]⟩

private theorem computableInPolyTime_constChal :
    ComputableInPolyTime (fun h => takeBitsNat 2 h) encBits encBits :=
  computableInPolyTime_takeBitsNat.comp
    ((ComputableInPolyTime.const 2).prod ComputableInPolyTime.id')

private theorem computableInPolyTime_constResp :
    ComputableInPolyTime (fun h => (ofBits h % 7).bits) encBits encBits :=
  ComputableInPolyTime.natBits.comp
    (ComputableInPolyTime.binary_mod' ComputableInPolyTime.bitsToNat
      (ComputableInPolyTime.const 7))

private theorem computableInPolyTime_cdsConstMkSig :
    ComputableInPolyTime cdsConstMkSig encBits encBits := by
  have hs := computableInPolyTime_constResp
  have hword : ComputableInPolyTime
      (fun h => let s := (ofBits h % 7).bits; CDSRingSigWord.mk [[]] [s] [s])
      encBits encCDSRingSigWord := by
    have _ := hs; fun_prop
  exact ComputableInPolyTime.encoding_comp hword

private theorem wordCacheRunWith_cdsConstMkSig (wAns : BitString 2) :
    wordCacheRunWith 2 (cdsRingVerify primeFields d7 2 [[true]] []
        (cdsConstMkSig (List.ofFn wAns))) [(cdsConstPt, wAns)] =
      PMF.pure (true, [(cdsConstPt, wAns)]) := by
  have hpre : ∀ b0 b1 : Bool,
      cdsVerifyPrecheck primeFields d7 [[true]] (cdsConstMkSig [b0, b1]) =
        (true, [[]], [(ofBits [b0, b1] % 7).bits]) := by
    intro b0 b1
    rw [cdsVerifyPrecheck, cdsConstMkSig, decoderCDSRingSigWord.decode_enc]
    have hchk : ∀ x0 x1 : Bool,
        let s := (ofBits [x0, x1] % primeFields.order d7).bits
        ((encCDSRingSigWord ⟨[[]], [s], [s]⟩ == encCDSRingSigWord ⟨[[]], [s], [s]⟩) &&
          isCanonicalScalar (primeFields.order d7) s &&
          isCanonicalScalar (primeFields.order d7) s &&
          primeFields.encodeSchnorrVerify d7 [true] [] s s) = true := by
      simp only [PrimeOrderGroupFamily.encodeSchnorrVerify,
        PrimeOrderGroupFamily.schnorrRecoverCommitBits, zmod_val_one_bits,
        primeSMul_d7_bits, primeSMul_d7_one, primeAdd_d7_bits]
      decide
    have hok := hchk b0 b1
    simp only [List.isEmpty_cons, Bool.not_false, Bool.true_and, List.length_cons, List.length_nil,
      beq_self_eq_true, Bool.and_true, List.zip_cons_cons, List.zip_nil_right, List.all_cons,
      List.all_nil] at hok ⊢
    rw [hok]
  have hsum : ∀ b0 b1 : Bool,
      decide (sumMod (primeFields.order d7) [(ofBits [b0, b1] % 7).bits] ==
        ofBits [b0, b1] % primeFields.order d7) = true := by decide
  have hfn : List.ofFn wAns = [wAns 0, wAns 1] := by
    simp [List.ofFn_succ]
  have hlk : [(cdsConstPt, wAns)].lookup
      (encRingHashInput ⟨[[true]], [], encList encBits [[]]⟩) = some wAns := by
    simp [cdsConstPt]
  rw [hfn]
  simp only [cdsRingVerify, hpre (wAns 0) (wAns 1), Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    wordCacheRunWith, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
    ProbOracleComp.runWith_query, memoize_of_some _ _ _ _ hlk, PMF.monad_pure_eq_pure,
    PMF.pure_map, PMF.pure_bind, ProbOracleComp.runWith_pure, Prod.map_apply, id_eq, hfn,
    List.take_succ_cons, List.take_zero, hsum (wAns 0) (wAns 1)]

/-- Sharp fixed-group nonvacuity witness: over constant `d7` in `primeFields`, the CDS-style ring
signature scheme fails `RingEUFCMA` against a 1-RO-query strict oracle-PPT forger. -/
theorem not_cdsRingEufCma_const :
    ¬ RingEUFCMA primeFields (cdsRingSign primeFields) (cdsRingVerify primeFields)
        (fun _ => pure d7) (fun _ => 2) (fun _ => 1) :=
  not_ringEufCma_const_of_forger (cdsRingSign primeFields) (cdsRingVerify primeFields)
    cdsConstPt cdsConstMkSig computableInPolyTime_cdsConstMkSig wordCacheRunWith_cdsConstMkSig

private def aosConstPt : List Bool :=
  encRingHashInput ⟨[[true]], [], primeFields.schnorrCommitBits (d7, [])⟩

private def aosConstMkSig (hBits : List Bool) : List Bool :=
  encAOSRingSigWord ⟨takeBitsNat 2 hBits, [(ofBits hBits % 7).bits]⟩

private theorem computableInPolyTime_aosConstMkSig :
    ComputableInPolyTime aosConstMkSig encBits encBits := by
  have hc := computableInPolyTime_constChal
  have hs := computableInPolyTime_constResp
  have hword : ComputableInPolyTime
      (fun h => AOSRingSigWord.mk (takeBitsNat 2 h) [(ofBits h % 7).bits])
      encBits encAOSRingSigWord := by
    have _ := hc; have _ := hs; fun_prop
  exact ComputableInPolyTime.encoding_comp hword

private theorem wordCacheRunWith_aosConstMkSig (wAns : BitString 2) :
    wordCacheRunWith 2 (aosRingVerify primeFields d7 2 [[true]] []
        (aosConstMkSig (List.ofFn wAns))) [(aosConstPt, wAns)] =
      PMF.pure (true, [(aosConstPt, wAns)]) := by
  have hfn : List.ofFn wAns = [wAns 0, wAns 1] := by
    simp [List.ofFn_succ]
  have hdec : ∀ b0 b1 : Bool,
      isCanonicalScalar (primeFields.order d7) ((ofBits [b0, b1] % 7).bits) = true ∧
      (takeBitsNat 2 [b0, b1]).length = 2 ∧
      primeFields.schnorrRecoverCommitBits
        (d7, [true], takeBitsNat 2 [b0, b1], (ofBits [b0, b1] % 7).bits) =
        primeFields.schnorrCommitBits (d7, []) ∧
      takeBitsNat 2 [b0, b1] = [b0, b1] := by
    simp only [PrimeOrderGroupFamily.schnorrRecoverCommitBits,
      PrimeOrderGroupFamily.schnorrCommitBits, zmod_val_one_bits,
      primeSMul_d7_bits, primeSMul_d7_one, primeAdd_d7_bits]
    decide
  obtain ⟨hcan, hlen, hrec, hc0⟩ := hdec (wAns 0) (wAns 1)
  rw [hc0] at hrec
  have hlk : [(aosConstPt, wAns)].lookup
      (encRingHashInput ⟨[[true]], [], primeFields.schnorrCommitBits (d7, [])⟩) = some wAns := by
    simp [aosConstPt]
  rw [hfn, aosRingVerify]
  simp only [aosConstMkSig, decoderAOSRingSigWord.decode_enc, beq_self_eq_true, List.isEmpty_cons,
    Bool.not_false, List.length_cons, List.length_nil, zero_add, List.all_cons, List.all_nil,
    Bool.and_true, hcan, Bool.not_true, Bool.false_eq_true, ↓reduceIte, OracleComp.iterate,
    pure_bind, aosWalkStep, bind_pure_comp, List.getD_cons_zero, hrec, wordCacheRunWith,
    ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, memoize_of_some _ _ _ _ hlk,
    PMF.monad_pure_eq_pure, PMF.pure_map, Prod.map_apply, id_eq, hfn, List.take_succ_cons,
    List.take_zero, hc0, decide_true]

/-- Sharp fixed-group nonvacuity witness: over constant `d7` in `primeFields`, the homogeneous
Schnorr AOS ring signature scheme fails `RingEUFCMA` against a 1-RO-query strict oracle-PPT
forger. -/
theorem not_aosRingEufCma_const :
    ¬ RingEUFCMA primeFields (aosRingSign primeFields) (aosRingVerify primeFields)
        (fun _ => pure d7) (fun _ => 2) (fun _ => 1) :=
  not_ringEufCma_const_of_forger (aosRingSign primeFields) (aosRingVerify primeFields)
    aosConstPt aosConstMkSig computableInPolyTime_aosConstMkSig wordCacheRunWith_aosConstMkSig

end CslibFrontierTests.Crypto.AOSRingSigSecurity
