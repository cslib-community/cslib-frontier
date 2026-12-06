/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Crypto.Computational.MLDSA.CompressedKeyOnlyPolyTime
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.Product
import CslibFrontier.Tactic.PPT

/-!
# Tests for strict-PPT compressed ML-DSA key-only reductions

Concrete boundary witnesses, direct strict-PPT instantiations, satisfiability of the asymptotic
theorems, and nonvacuity (`not_fixedHashSelfTargetMSIS_constZero`) for
`CslibFrontier.Crypto.Computational.MLDSA.CompressedKeyOnlyPolyTime`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.MLDSACompressedKeyOnlyPolyTime

open Cslib Cslib.Crypto Cslib.Crypto.MLDSA Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### 1. Native residue-arithmetic boundary checks -/

-- Degenerate modulus `0` and odd-modulus centered rounding.
example : centeredDivMod 0 5 = (0, 5) := by decide
example : centeredDivMod 5 3 = (1, -2) := by decide

-- `Power2Round` tie at `d = 13` (`4096`) and one past the tie (`4097`).
example : power2RoundResidue 13 4096 = (0, 4096) := by decide
example : power2RoundResidue 13 4097 = (1, -4095) := by decide

-- `Decompose` at `q = 17, γ₂ = 2` (`2γ₂ = 4 ∣ 16`, `m = 4`): normal and wrap-around boundaries.
example : decomposeResidue 17 2 2 = (0, 2) := by decide
example : decomposeResidue 17 2 3 = (1, -1) := by decide
example : decomposeResidue 17 2 15 = (0, -2) := by decide
example : decomposeResidue 17 2 16 = (0, -1) := by decide

-- `UseHint` and `hintResidual` across clear/set hints and wrap-around mod `m = 4`.
example : useHintResidue 17 2 false 15 = 0 := by decide
example : useHintResidue 17 2 true 15 = 3 := by decide
example : useHintResidue 17 2 true 14 = 0 := by decide
example : useHintResidue 17 2 true 2 = 1 := by decide
example : hintResidualResidue 17 2 true 15 = 14 := by decide

-- Challenge-ball test: `16 ≡ -1 (mod 17)` counts as a unit-magnitude nonzero entry.
example : inBallResidues 17 1 [16, 0] = true := by decide
example : inBallResidues 17 1 [16, 1] = false := by decide
example : inBallResidues 17 1 [2, 0] = false := by decide

/-! ### 2. Concrete compressed forgery and self-target candidate conversion -/

private abbrev toyParams : Params where
  n := 2
  q := 17
  k := 1
  ℓ := 1
  η := 1
  γ₁ := 6
  γ₂ := 2
  τ := 1
  β := 1

private instance : NeZero toyParams.q := ⟨by decide⟩

private theorem toyParams_valid : toyParams.Valid :=
  ⟨by decide, by decide, by decide, by decide, by decide⟩

-- Response-shortness boundary: `γ₁ - β = 5`, so `4` passes and `5` fails.
example : responseShortResidues toyParams [[4, 13]] = true := by decide
example : responseShortResidues toyParams [[5, 0]] = false := by decide

private def toyPk : PublicKey toyParams where
  A := fun _ _ => ![2, 1]
  t := fun _ => ![3, 0]

private def toySig : CompressedSignature toyParams where
  z := fun _ => ![1, 0]
  h := fun _ => ![true, false]
  c := ![1, 0]

private def toyHash : Hash toyParams := fun x =>
  if x.1 0 0 = 3 ∧ x.1 0 1 = 0 then ![1, 0] else 0

-- `r = A z - c t₁ 2^2 = ![15, 1]`, hitting wrap-around `decompose` and wrap-down `useHint`.
example : publicKeyHighTermResidues toyParams.q 2 (polyVecResidues toyPk.t) = [[4, 0]] := by decide
example : publicKeyLowPartResidues toyParams.q 2 (polyVecResidues toyPk.t) = [[16, 0]] := by decide

example :
    compressedVerifierCommitmentResidues toyParams 2 (compressedMatrixResidues toyPk.A)
      (polyVecResidues toyPk.t) (polyVecResidues toySig.z) (polyResidues toySig.c) = [[15, 1]] := by
  decide

example :
    useHintVecResidues toyParams 2 (compressedMatrixResidues toyPk.A) (polyVecResidues toyPk.t)
      (CompressedForgeryResidues.ofTyped ([], toySig)) = [[3, 0]] := by
  decide

example :
    compressedForgeryLowPartResidues toyParams 2 (compressedMatrixResidues toyPk.A)
      (polyVecResidues toyPk.t) (CompressedForgeryResidues.ofTyped ([], toySig)) = [[13, 16]] := by
  decide

example :
    ofCompressedForgeryResidues toyParams 2 (compressedMatrixResidues toyPk.A)
      (polyVecResidues toyPk.t) (CompressedForgeryResidues.ofTyped ([], toySig)) =
      SelfTargetCandidateResidues.ofTyped
        (SelfTargetCandidate.ofCompressedForgery toyParams 2 toyPk [] toySig) :=
  ofCompressedForgeryResidues_eq toyParams 2 toyPk [] toySig

private theorem toy_verifies : compressedVerify toyParams 2 toyHash toyPk [] toySig = true := by
  decide +kernel

example :
    IsSelfTargetSolution toyParams (selfTargetHash toyParams toyHash)
      (compressedSelfTargetRadius toyParams 2) toyPk
      (SelfTargetCandidate.ofCompressedForgery toyParams 2 toyPk [] toySig) :=
  isSelfTargetSolution_of_compressedVerify toyParams_valid (by decide) (by decide) toy_verifies

/-! ### 3. Concrete PPT certificates and growing parameter family -/

private abbrev constToyParams (_ : ℕ) : Params := toyParams

private instance (κ : ℕ) : NeZero (constToyParams κ).q := ⟨Nat.succ_ne_zero 16⟩

private def constZeroHash : CompressedHashFamily constToyParams := fun _ _ => 0

private theorem constZeroHash_isPolyTime : constZeroHash.IsPolyTime :=
  ComputableInPolyTime.const (polyResidues (0 : Fin toyParams.n → ZMod toyParams.q))

private def toyForger : CompressedForger constToyParams := fun _ _ => pure ([], toySig)

private theorem toyForger_isPPT : toyForger.IsPPT :=
  (ComputableInPolyTime.const (CompressedForgeryResidues.ofTyped ([], toySig))).isPPTOn.congr
    fun _ => rfl

/-- Direct uniform strict-PPT instantiation of `compressedForgeryDistinguisher`. -/
theorem toy_distinguisher_isPPT :
    ModuleLWE.Distinguisher.IsPPT fun κ =>
      compressedForgeryDistinguisher (constToyParams κ) 2 (constZeroHash κ) (toyForger κ) :=
  isPPT_compressedForgeryDistinguisher (ComputableInPolyTime.const toyParams)
    (ComputableInPolyTime.const 2) constZeroHash_isPolyTime toyForger_isPPT

/-- Direct uniform strict-PPT instantiation of `compressedSelfTargetReduction`. -/
theorem toy_selfTargetReduction_isPPT :
    CompressedSelfTargetSolver.IsPPT fun κ =>
      compressedSelfTargetReduction (constToyParams κ) 2 (toyForger κ) :=
  isPPT_compressedSelfTargetReduction (ComputableInPolyTime.const toyParams)
    (ComputableInPolyTime.const 2) toyForger_isPPT

private def growingParams (κ : ℕ) : Params where
  n := κ + 1
  q := 4 * 2 ^ (κ + 1) + 1
  k := κ + 1
  ℓ := κ + 1
  η := 1
  γ₁ := 2 * 2 ^ (κ + 1)
  γ₂ := 2
  τ := 1
  β := 1

/-- `growingParams` yields valid parameters with exponential modulus `4 · 2^(κ + 1) + 1` and
`4 γ₂ < q` at every security parameter `κ`. -/
theorem growingParams_valid (κ : ℕ) :
    (growingParams κ).Valid ∧ 4 * (growingParams κ).γ₂ < (growingParams κ).q := by
  have hpow : 2 ≤ 2 ^ (κ + 1) := by
    calc 2 = 2 ^ 1 := by simp
      _ ≤ 2 ^ (κ + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  exact ⟨⟨by simp [growingParams], by simp [growingParams],
    ⟨2 ^ (κ + 1), by simp [growingParams]⟩,
    by simp [growingParams], by simp [growingParams]; omega⟩,
    by simp [growingParams]; omega⟩

/-- `growingParams` is polynomial-time computable in `encCompressedParams` (unary dimensions,
binary exponential modulus and masking bound). -/
theorem growingParams_polyTime :
    ComputableInPolyTime growingParams encUnary encCompressedParams := by
  have hsuccU : ComputableInPolyTime (fun κ => κ + 1) encUnary encUnary :=
    ComputableInPolyTime.unary_add' ComputableInPolyTime.id' (ComputableInPolyTime.const 1)
  have hpow : ComputableInPolyTime (fun κ => 2 ^ (κ + 1)) encUnary encNat :=
    ComputableInPolyTime.binary_two_pow.comp hsuccU
  have hq : ComputableInPolyTime (fun κ => 4 * 2 ^ (κ + 1) + 1) encUnary encNat :=
    ComputableInPolyTime.binary_add'
      (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 4) hpow)
      (ComputableInPolyTime.const 1)
  have hγ₁ : ComputableInPolyTime (fun κ => 2 * 2 ^ (κ + 1)) encUnary encNat :=
    ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 2) hpow
  exact encCompressedParams_mk_polyTime hsuccU hq hsuccU hsuccU
    (ComputableInPolyTime.const 1) hγ₁ (ComputableInPolyTime.const 2)
    (ComputableInPolyTime.const 1) (ComputableInPolyTime.const 1)

/-! ### 4. Satisfiability of the asymptotic bounds and nonvacuity of `FixedHashSelfTargetMSIS` -/

private theorem uniform_decisionModuleLWEWith :
    DecisionModuleLWEWith
      (fun κ => (constToyParams κ).k) (fun κ => (constToyParams κ).ℓ)
      (fun κ => (constToyParams κ).n) (fun κ => (constToyParams κ).q)
      (fun κ => PMF.pi fun _ : Fin (constToyParams κ).ℓ =>
        PMF.pi fun _ : Fin (constToyParams κ).n => PMF.uniformOfFintype (ZMod (constToyParams κ).q))
      (fun κ => PMF.pi fun _ : Fin (constToyParams κ).k =>
        PMF.pi fun _ : Fin (constToyParams κ).n =>
          PMF.uniformOfFintype (ZMod (constToyParams κ).q)) := by
  intro D _
  have heq (κ : ℕ) :
      ModuleLWE.realGame
        (PMF.pi fun _ : Fin (constToyParams κ).ℓ =>
          PMF.pi fun _ : Fin (constToyParams κ).n =>
            PMF.uniformOfFintype (ZMod (constToyParams κ).q))
        (PMF.pi fun _ : Fin (constToyParams κ).k =>
          PMF.pi fun _ : Fin (constToyParams κ).n =>
            PMF.uniformOfFintype (ZMod (constToyParams κ).q)) (D κ) =
        ModuleLWE.randomGame (D κ) := by
    have hpi :
        (PMF.pi fun _ : Fin (constToyParams κ).k =>
          PMF.pi fun _ : Fin (constToyParams κ).n =>
            PMF.uniformOfFintype (ZMod (constToyParams κ).q)) =
          PMF.uniformOfFintype (Fin (constToyParams κ).k → Fin (constToyParams κ).n →
            ZMod (constToyParams κ).q) := by
      simp [PMF.pi_uniformOfFintype]
    rw [hpi, ModuleLWE.realGame_eq_uniform_bind, ModuleLWE.randomGame,
      ModuleLWE.eval_randomExperiment]
    refine congrArg _ (funext fun A => ?_)
    have hshift (s : Fin 1 → Fin 2 → ZMod 17) :
        (PMF.uniformOfFintype (Fin 1 → Fin 2 → ZMod 17)).bind
          (fun e => ProbComp.eval (D κ A (ModuleLWE.sample A s e))) =
          (PMF.uniformOfFintype (Fin 1 → Fin 2 → ZMod 17)).bind
            (fun b => ProbComp.eval (D κ A b)) :=
      PMF.uniformOfFintype_bind_equiv (Equiv.addLeft (moduleSISMap A s))
        fun b => ProbComp.eval (D κ A b)
    simp only [hshift, PMF.bind_const]
  simp only [heq, Game.advantage_self]
  exact negligible_zero

/-- With `τ = 1` and the constant-zero hash, no candidate has `InBall 1 0`, so
`FixedHashSelfTargetMSIS` is satisfiable. -/
theorem fixedHashSelfTargetMSIS_constZero_tauOne :
    FixedHashSelfTargetMSIS constToyParams constZeroHash
      (fun κ => compressedSelfTargetRadius (constToyParams κ) 2) := by
  intro B _
  have hzero (κ : ℕ) :
      (selfTargetGame (constToyParams κ) (uniformKeyLaw (constToyParams κ))
        (selfTargetHash (constToyParams κ) (constZeroHash κ))
        (compressedSelfTargetRadius (constToyParams κ) 2) (B κ)).succProbability = 0 := by
    have hno (pk : PublicKey toyParams) (s : SelfTargetCandidate toyParams) :
        ¬ IsSelfTargetSolution toyParams (selfTargetHash toyParams (constZeroHash κ))
            (compressedSelfTargetRadius toyParams 2) pk s := by
      rintro ⟨_, _, hc, hH⟩
      have hs0 : s.c = 0 := hH.symm
      have hcard := hc.2
      simp [hs0, toyParams] at hcard
    simp only [selfTargetGame, selfTargetExperiment, constToyParams, ProbComp.eval_bind,
      ProbComp.eval_pure, hno, decide_false, PMF.bind_const, Game.succProbability,
      PMF.pure_apply_of_ne false true (by decide), ENNReal.toNNReal_zero]
  simpa only [hzero] using negligible_zero

/-- End-to-end instantiation of the asymptotic Module-LWE key-switch bound. -/
theorem toy_negligible_compressedKoaGame_advantage :
    Negligible fun κ =>
      Game.advantage
        (compressedKoaGame (constToyParams κ) 2
          (keyLaw (constToyParams κ) (PMF.uniformOfFintype (ZMod (constToyParams κ).q)))
          (constZeroHash κ) (toyForger κ))
        (compressedKoaGame (constToyParams κ) 2
          (uniformKeyLaw (constToyParams κ)) (constZeroHash κ) (toyForger κ)) :=
  negligible_compressedKoaGame_advantage_of_decisionModuleLWEWith
    (ComputableInPolyTime.const toyParams) (ComputableInPolyTime.const 2)
    constZeroHash_isPolyTime toyForger_isPPT uniform_decisionModuleLWEWith

/-- End-to-end instantiation of the combined asymptotic compressed key-only security step. -/
theorem toy_negligible_compressedKoaGame :
    Negligible fun κ =>
      (compressedKoaGame (constToyParams κ) 2
        (keyLaw (constToyParams κ) (PMF.uniformOfFintype (ZMod (constToyParams κ).q)))
        (constZeroHash κ) (toyForger κ)).succProbability :=
  negligible_compressedKoaGame_of_decisionModuleLWEWith_fixedHashSelfTargetMSIS
    (fun _ => toyParams_valid) (fun _ => by decide) (fun _ => by decide)
    (ComputableInPolyTime.const toyParams) (ComputableInPolyTime.const 2)
    constZeroHash_isPolyTime toyForger_isPPT
    uniform_decisionModuleLWEWith fixedHashSelfTargetMSIS_constZero_tauOne

private abbrev zeroTauParams : Params where
  n := 1
  q := 5
  k := 1
  ℓ := 1
  η := 0
  γ₁ := 2
  γ₂ := 1
  τ := 0
  β := 0

private abbrev constZeroTauParams (_ : ℕ) : Params := zeroTauParams

private instance (κ : ℕ) : NeZero (constZeroTauParams κ).q := ⟨Nat.succ_ne_zero 4⟩

private def zeroCandidate : SelfTargetCandidate zeroTauParams := ⟨[], 0, 0, 0⟩

private def zeroSolver : CompressedSelfTargetSolver constZeroTauParams :=
  fun _ _ => pure zeroCandidate

/-- **`FixedHashSelfTargetMSIS` is not vacuous:** at `τ = 0` with the constant-zero hash, the
constant PPT solver returning `(msg = [], u = 0, z = 0, c = 0)` succeeds with probability `1`. -/
theorem not_fixedHashSelfTargetMSIS_constZero :
    ¬ FixedHashSelfTargetMSIS constZeroTauParams (fun _ _ => 0)
      (fun κ => compressedSelfTargetRadius (constZeroTauParams κ) 1) := by
  intro h
  have hsol (pk : PublicKey zeroTauParams) :
      IsSelfTargetSolution zeroTauParams (selfTargetHash zeroTauParams (fun _ => 0))
        (compressedSelfTargetRadius zeroTauParams 1) pk zeroCandidate :=
    ⟨by decide, by decide, by decide, rfl⟩
  have hwin (κ : ℕ) :
      (selfTargetGame (constZeroTauParams κ) (uniformKeyLaw (constZeroTauParams κ))
        (selfTargetHash (constZeroTauParams κ) (fun _ => 0))
        (compressedSelfTargetRadius (constZeroTauParams κ) 1)
        (zeroSolver κ)).succProbability = 1 := by
    simp only [selfTargetGame, selfTargetExperiment, constZeroTauParams, zeroSolver,
      ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind, hsol, decide_true,
      PMF.bind_const, Game.succProbability, PMF.pure_apply_self, ENNReal.toNNReal_one]
  have hB : zeroSolver.IsPPT :=
    (ComputableInPolyTime.const (SelfTargetCandidateResidues.ofTyped zeroCandidate)).isPPTOn.congr
      fun _ => rfl
  exact not_negligible_const one_ne_zero ((h zeroSolver hB).congr hwin)

end CslibFrontierTests.Crypto.MLDSACompressedKeyOnlyPolyTime
