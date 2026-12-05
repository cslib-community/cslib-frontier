/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Crypto.Computational.MLDSA.ResponseBinding
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Languages.Probabilistic.Basic
import CslibFrontier.Probability.PMF
import CslibFrontier.Tactic.PPT

/-!
# Tests for word-level ML-DSA response binding and `HermiteModuleSIS`

Exercises:
1. Nonvacuity of `HermiteModuleSIS` (both zero-rank and modulus-bound instances).
2. Round-trip encoding/decoding (`ResponsePair.decode_encode`), injectivity
   (`ResponsePair.encode_injective`), and `responseDifferenceWord_eq` on concrete instances
   exercising nonzero `A`, `Power2Round` rounding, both hint bits, `Decompose` wrap-around
   (`r = q - 1`), `d = 0`, large `d > q.size + 1`, and malformed raw input words.
3. `ResponseBindingFamily.IsPolyTime`, `Finder.ofWord` / `Finder.isPPT_ofWord`,
   `isPPT_responseCollisionSolver`, and `negligible_responseCollisionGame_of_hermiteModuleSIS` on
   the ML-DSA-44 constant family, a growing-parameter family, and a zero-row family where
   response-collision finding succeeds with probability `1`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.MLDSAResponseBinding

open Cslib Cslib.Crypto Cslib.Crypto.MLDSA Cslib.Probability Turing.MultiTapeTM
open scoped NNReal ENNReal

/-! ### 1. Nonvacuity of `HermiteModuleSIS` -/

/-- Degenerate `ModuleSISParams` with zero rows (`d = 0, k = 1, n = 1, q = 5, β = 1`). -/
private def zeroRankParams : ModuleSISParams where
  n _ := 1
  d _ := 0
  k _ := 1
  q _ := 5
  β _ := 1
  hq _ := inferInstance

/-- Constant solver returning the all-ones vector for `zeroRankParams`. -/
private def zeroRankSolver : zeroRankParams.HermiteSolver := fun _ _ => pure 1

/-- With zero rows, `zeroRankSolver` wins `hermiteExperiment` with probability `1` in constant
time, witnessing that `HermiteModuleSIS` is not vacuous. -/
theorem not_hermiteModuleSIS_zeroRank : ¬HermiteModuleSIS zeroRankParams := fun h => by
  have hwin (κ : ℕ) : ModuleSIS.hermiteAdvantage (zeroRankParams.β κ) (zeroRankSolver κ) = 1 := by
    have hsol (A : Matrix (Fin 0) (Fin 1) (Fin 1 → ZMod 5)) :
        ModuleSIS.IsSolution (ModuleSIS.hermiteMatrix A) 1 1 :=
      ⟨by decide, by decide, funext fun i => i.elim0⟩
    unfold ModuleSIS.hermiteAdvantage ModuleSIS.hermiteExperiment zeroRankSolver zeroRankParams
    dsimp only
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind, hsol, decide_true,
      PMF.bind_const, Game.succProbability, PMF.pure_apply_self, ENNReal.toNNReal_one]
  refine not_negligible_const one_ne_zero ((h zeroRankSolver ?_).congr hwin)
  exact (ComputableInPolyTime.const (ModuleSIS.encodeVec (1 : Fin 1 → Fin 1 → ℤ))).isPPTOn.congr
    fun _ => rfl

/-- Positive-rank `ModuleSISParams` whose norm bound equals the modulus
(`d = k = n = 1, q = β = 5`). -/
private def boundAtModulusParams : ModuleSISParams where
  n _ := 1
  d _ := 1
  k _ := 1
  q _ := 5
  β _ := 5
  hq _ := inferInstance

/-- Constant solver returning `(5, 0)`, in the kernel of `[I | A]` modulo `5` for every `A`. -/
private def modulusSolver : boundAtModulusParams.HermiteSolver :=
  fun _ _ => pure ![![5], ![0]]

/-- With `β = q = 5` and positive rank `d = 1`, `modulusSolver` always succeeds. -/
theorem not_hermiteModuleSIS_boundAtModulus : ¬HermiteModuleSIS boundAtModulusParams := fun h => by
  have hwin (κ : ℕ) :
      ModuleSIS.hermiteAdvantage (boundAtModulusParams.β κ) (modulusSolver κ) = 1 := by
    have hsol (A : Matrix (Fin 1) (Fin 1) (Fin 1 → ZMod 5)) :
        ModuleSIS.IsSolution (ModuleSIS.hermiteMatrix A) 5 ![![5], ![0]] := by
      refine ⟨by decide, by decide, ?_⟩
      have hzero : (fun j s => ((![![5], ![0]] : Fin 2 → Fin 1 → ℤ) j s : ZMod 5)) = 0 := by
        funext a b; fin_cases a <;> fin_cases b <;> decide
      rw [hzero, moduleSISMap_zero]
    unfold ModuleSIS.hermiteAdvantage ModuleSIS.hermiteExperiment modulusSolver boundAtModulusParams
    dsimp only
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind, hsol, decide_true,
      PMF.bind_const, Game.succProbability, PMF.pure_apply_self, ENNReal.toNNReal_one]
  refine not_negligible_const one_ne_zero ((h modulusSolver ?_).congr hwin)
  exact (ComputableInPolyTime.const
    (ModuleSIS.encodeVec (![![5], ![0]] : Fin 2 → Fin 1 → ℤ))).isPPTOn.congr fun _ => rfl

/-! ### 2. Concrete round-trip and native extractor checks -/

private abbrev toyParams : Params where
  n := 2
  q := 17
  k := 1
  ℓ := 1
  η := 1
  γ₁ := 8
  γ₂ := 2
  τ := 1
  β := 1

private theorem toyParams_valid : toyParams.Valid :=
  ⟨by decide, by decide, by decide, by decide, by decide⟩

private instance : NeZero toyParams.q := ⟨by decide⟩

private def toyMatrix : Matrix (Fin toyParams.k) (Fin toyParams.ℓ) (Fin toyParams.n → ZMod 17) :=
  !![![3, 14]]

private def toyPair : ResponsePair toyParams where
  -- `16 = q - 1` hits `Decompose` wrap-around when `z = 0, c = 0`; `7` hits `Power2Round`.
  t := ![![7, 16]]
  first :=
    { z := ![![1, 16]]
      h := ![![true, false]]
      c := ![1, 0] }
  second :=
    { z := ![![2, 0]]
      h := ![![false, true]]
      c := ![1, 0] }

example : ResponsePair.decode toyParams (ResponsePair.encode toyPair) = toyPair :=
  ResponsePair.decode_encode toyPair

-- Canonical input word at `d = 2`, `d = 0`, and large `d = 100 > q.size + 1`.
example :
    responseDifferenceWord toyParams.n toyParams.q toyParams.k toyParams.ℓ toyParams.γ₂ 2
      (ModuleSIS.encodeMatrix toyMatrix) (ResponsePair.encode toyPair) =
    ModuleSIS.encodeVec (responseDifference 2 ⟨toyMatrix, toyPair.t⟩
      toyPair.first toyPair.second) := by
  rw [responseDifferenceWord_eq toyParams_valid (by decide) 2 toyMatrix, ResponsePair.decode_encode]

example :
    responseDifferenceWord toyParams.n toyParams.q toyParams.k toyParams.ℓ toyParams.γ₂ 0
      (ModuleSIS.encodeMatrix toyMatrix) (ResponsePair.encode toyPair) =
    ModuleSIS.encodeVec (responseDifference 0 ⟨toyMatrix, toyPair.t⟩
      toyPair.first toyPair.second) := by
  rw [responseDifferenceWord_eq toyParams_valid (by decide) 0 toyMatrix, ResponsePair.decode_encode]

example :
    responseDifferenceWord toyParams.n toyParams.q toyParams.k toyParams.ℓ toyParams.γ₂ 100
      (ModuleSIS.encodeMatrix toyMatrix) (ResponsePair.encode toyPair) =
    ModuleSIS.encodeVec (responseDifference 100 ⟨toyMatrix, toyPair.t⟩
      toyPair.first toyPair.second) := by
  rw [responseDifferenceWord_eq toyParams_valid (by decide) 100 toyMatrix,
    ResponsePair.decode_encode]

-- Malformed raw bitstring inputs agree with `ResponsePair.decode`.
example :
    responseDifferenceWord toyParams.n toyParams.q toyParams.k toyParams.ℓ toyParams.γ₂ 2
      (ModuleSIS.encodeMatrix toyMatrix) [true, false, true] =
    ModuleSIS.encodeVec (responseDifference 2
      ⟨toyMatrix, (ResponsePair.decode toyParams [true, false, true]).t⟩
      (ResponsePair.decode toyParams [true, false, true]).first
      (ResponsePair.decode toyParams [true, false, true]).second) :=
  responseDifferenceWord_eq toyParams_valid (by decide) 2 toyMatrix [true, false, true]

-- Wrap-around coefficient `r = 16 = q - 1` at `d = 0` and empty raw word `[]`.
private def wrapPair : ResponsePair toyParams where
  t := ![![16, 0]]
  first := { z := ![![0, 0]], h := ![![true, false]], c := ![1, 0] }
  second := { z := ![![0, 1]], h := ![![false, true]], c := ![1, 0] }

example :
    responseDifferenceWord 2 17 1 1 2 0
      (ModuleSIS.encodeMatrix toyMatrix) (ResponsePair.encode wrapPair) =
    ModuleSIS.encodeVec (responseDifference 0 ⟨toyMatrix, wrapPair.t⟩
      wrapPair.first wrapPair.second) := by
  rw [responseDifferenceWord_eq toyParams_valid (by decide) 0 toyMatrix, ResponsePair.decode_encode]

example :
    responseDifferenceWord 2 17 1 1 2 2 (ModuleSIS.encodeMatrix toyMatrix) [] =
    ModuleSIS.encodeVec (responseDifference 2
      ⟨toyMatrix, (ResponsePair.decode toyParams []).t⟩
      (ResponsePair.decode toyParams []).first
      (ResponsePair.decode toyParams []).second) :=
  responseDifferenceWord_eq toyParams_valid (by decide) 2 toyMatrix []

/-! ### 3. Asymptotic families, PPT certificates and headline instantiation -/

/-- Constant ML-DSA-44 family (`d = 13`), witnessing `ResponseBindingFamily.IsPolyTime` at the
standard FIPS 204 parameters. -/
private def mldsa44Family : ResponseBindingFamily where
  params _ := Params.mldsa44
  d _ := 13
  valid _ := Params.valid_mldsa44
  four_mul_γ₂_lt_q _ := by decide

private theorem mldsa44Family_isPolyTime : mldsa44Family.IsPolyTime where
  n := ComputableInPolyTime.const Params.mldsa44.n
  k := ComputableInPolyTime.const Params.mldsa44.k
  ℓ := ComputableInPolyTime.const Params.mldsa44.ℓ
  q := ComputableInPolyTime.const Params.mldsa44.q
  γ₂ := ComputableInPolyTime.const Params.mldsa44.γ₂
  d := ComputableInPolyTime.const 13

/-- Solver PPT certificate instantiated on the ML-DSA-44 constant family. -/
theorem mldsa44_solver_isPPT (find : mldsa44Family.Finder) (hfind : find.IsPPT) :
    ModuleSISParams.HermiteSolver.IsPPT (M := mldsa44Family.msisParams)
      (fun κ => responseCollisionSolver (find κ) (mldsa44Family.d κ)) :=
  isPPT_responseCollisionSolver mldsa44Family_isPolyTime hfind

private abbrev growingParams (κ : ℕ) : Params where
  n := κ + 1
  q := 12 * (κ + 1) + 1
  k := κ + 1
  ℓ := κ + 1
  η := 1
  γ₁ := 8 * (κ + 1)
  γ₂ := 2
  τ := 1
  β := 1

/-- A growing-parameter family with `n = k = ℓ = κ + 1`, `q = 12 (κ + 1) + 1`, `γ₂ = 2`, `d = 2`. -/
private def growingFamily : ResponseBindingFamily where
  params := growingParams
  d _ := 2
  valid κ :=
    { one_lt_q := by dsimp [growingParams]; omega
      γ₂_pos := by dsimp [growingParams]; omega
      two_mul_γ₂_dvd := ⟨3 * (κ + 1), by dsimp [growingParams]; omega⟩
      τ_mul_η_le_β := by dsimp [growingParams]; omega
      two_mul_β_lt_q := by dsimp [growingParams]; omega }
  four_mul_γ₂_lt_q κ := by dsimp [growingParams]; omega

private theorem growingFamily_isPolyTime : growingFamily.IsPolyTime where
  n := ComputableInPolyTime.unary_add' ComputableInPolyTime.id' (ComputableInPolyTime.const 1)
  k := ComputableInPolyTime.unary_add' ComputableInPolyTime.id' (ComputableInPolyTime.const 1)
  ℓ := ComputableInPolyTime.unary_add' ComputableInPolyTime.id' (ComputableInPolyTime.const 1)
  q := by
    change ComputableInPolyTime (fun κ : ℕ => 12 * (κ + 1) + 1) encUnary encNat
    have hκ : ComputableInPolyTime (fun κ : ℕ => κ + 1) encUnary encNat :=
      ComputableInPolyTime.unary_to_binary.comp
        (ComputableInPolyTime.unary_add' ComputableInPolyTime.id' (ComputableInPolyTime.const 1))
    exact ComputableInPolyTime.binary_add'
      (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 12) hκ)
      (ComputableInPolyTime.const 1)
  γ₂ := ComputableInPolyTime.const 2
  d := ComputableInPolyTime.const 2

/-- Positive instantiation of the headline on `growingFamily` and a raw word finder. -/
theorem growingFamily_word_headline (hMSIS : HermiteModuleSIS growingFamily.msisParams)
    (findWord : ℕ → List Bool → ProbComp (List Bool))
    (hfind : IsPPTOn (encProd encUnary encBits) encBits fun p => findWord p.1 p.2) :
    Negligible fun κ =>
      (responseCollisionGame (ResponseBindingFamily.Finder.ofWord growingFamily findWord κ)
        (growingFamily.d κ)).succProbability :=
  negligible_responseCollisionGame_of_hermiteModuleSIS growingFamily_isPolyTime hMSIS
    (ResponseBindingFamily.Finder.isPPT_ofWord growingFamily_isPolyTime hfind)

private abbrev zeroRowParam : Params where
  n := 1
  q := 17
  k := 0
  ℓ := 1
  η := 1
  γ₁ := 4
  γ₂ := 2
  τ := 1
  β := 1

/-- Constant zero-row `ResponseBindingFamily` where every matrix admits a trivial collision. -/
private abbrev zeroRowFamily : ResponseBindingFamily where
  params _ := zeroRowParam
  d _ := 2
  valid _ := ⟨by decide, by decide, by decide, by decide, by decide⟩
  four_mul_γ₂_lt_q _ := by decide

private theorem zeroRowFamily_isPolyTime : zeroRowFamily.IsPolyTime where
  n := ComputableInPolyTime.const 1
  k := ComputableInPolyTime.const 0
  ℓ := ComputableInPolyTime.const 1
  q := ComputableInPolyTime.const 17
  γ₂ := ComputableInPolyTime.const 2
  d := ComputableInPolyTime.const 2

private def zeroRowPair : ResponsePair zeroRowParam where
  t := Fin.elim0
  first := { z := 0, h := Fin.elim0, c := 0 }
  second := { z := fun _ _ => 1, h := Fin.elim0, c := 0 }

private def zeroRowFinder : zeroRowFamily.Finder := fun _ _ => pure zeroRowPair

/-- The asymptotic headline refutes `HermiteModuleSIS zeroRowFamily.msisParams`, showing that both
the hypotheses of `negligible_responseCollisionGame_of_hermiteModuleSIS` and its conclusion are
non-vacuous. -/
theorem not_hermiteModuleSIS_zeroRowFamily : ¬HermiteModuleSIS zeroRowFamily.msisParams :=
  fun hMSIS => by
    have hwin (κ : ℕ) :
        (responseCollisionGame (zeroRowFinder κ) (zeroRowFamily.d κ)).succProbability = 1 := by
      have hcond (A : Matrix (Fin 0) (Fin 1) (Fin 1 → ZMod 17)) :
          zeroRowPair.first ≠ zeroRowPair.second ∧
            zeroRowPair.first.c = zeroRowPair.second.c ∧
            zeroRowPair.first.recover 2 ⟨A, zeroRowPair.t⟩ =
              zeroRowPair.second.recover 2 ⟨A, zeroRowPair.t⟩ ∧
            ResponseShort zeroRowParam zeroRowPair.first.z ∧
            ResponseShort zeroRowParam zeroRowPair.second.z := by
        refine ⟨?_, rfl, funext fun i => i.elim0, ?_, ?_⟩
        · intro heq
          exact (by decide : (0 : ZMod 17) ≠ 1)
            (congrArg (fun σ : CompressedSignature zeroRowParam => σ.z 0 0) heq)
        · intro i j; fin_cases i; fin_cases j; decide
        · intro i j; fin_cases i; fin_cases j; decide
      simp only [responseCollisionGame, zeroRowFinder, ProbComp.eval_pure,
        PMF.map, PMF.pure_bind, Function.comp_apply, Game.succProbability]
      trans (((PMF.uniformOfFintype (Matrix (Fin 0) (Fin 1) (Fin 1 → ZMod 17))).bind
        fun _ => PMF.pure true) true).toNNReal
      · refine congrArg (fun g : PMF Bool => (g true).toNNReal) ?_
        refine congrArg ((PMF.uniformOfFintype _).bind) (funext fun A => ?_)
        refine congrArg PMF.pure ?_
        exact (fun {p} {s : Decidable p} => @decide_eq_true p s) (hcond A)
      · simp [PMF.bind_const]
    have hfind : zeroRowFinder.IsPPT :=
      (ComputableInPolyTime.const (ResponsePair.encode zeroRowPair)).isPPTOn.congr fun _ => rfl
    exact not_negligible_const one_ne_zero
      ((negligible_responseCollisionGame_of_hermiteModuleSIS zeroRowFamily_isPolyTime hMSIS
        hfind).congr hwin)

end CslibFrontierTests.Crypto.MLDSAResponseBinding
