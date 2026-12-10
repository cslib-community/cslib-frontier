/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module

import CslibFrontier.Crypto.Computational.MLDSA.KeyOnlyPolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary.Decode
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Probabilistic.PPT.Clock

/-! Concrete residue-level regression tests for `valMinAbsResidue`, `decomposeResidue`,
`responseShortResidues`, `inBallResidues`, `ofForgeryWord`, and `verifyWord`, plus end-to-end
instantiation of `isPPT_forgeryDistinguisher` and `isPPT_selfTargetReduction` on both a constant
toy family and a growing valid parameter family. -/

-- This regression module checks ordinary imports and exports no test fixtures.
set_option linter.privateModule false

open Cslib.Crypto Cslib.Crypto.MLDSA Cslib.Probability Turing.MultiTapeTM

namespace MLDSAKeyOnlyPolyTimeTests

/-! ### `valMinAbsResidue` boundary checks -/

example : valMinAbsResidue 0 0 = 0 := by decide +kernel
example : valMinAbsResidue 0 7 = 7 := by decide +kernel
example : valMinAbsResidue 4 0 = 0 := by decide +kernel
example : valMinAbsResidue 4 1 = 1 := by decide +kernel
example : valMinAbsResidue 4 2 = 2 := by decide +kernel
example : valMinAbsResidue 4 3 = -1 := by decide +kernel
example : valMinAbsResidue 4 15 = -1 := by decide +kernel
example : valMinAbsResidue 4 16 = 0 := by decide +kernel
example : valMinAbsResidue 17 8 = 8 := by decide +kernel
example : valMinAbsResidue 17 9 = -8 := by decide +kernel
example : valMinAbsResidue 17 16 = -1 := by decide +kernel

/-! ### `decomposeResidue` boundary and wrap-around checks -/

example : decomposeResidue 17 2 2 = (0, 2) := by decide +kernel
example : decomposeResidue 17 2 5 = (1, 1) := by decide +kernel
example : decomposeResidue 17 2 7 = (2, -1) := by decide +kernel
example : decomposeResidue 17 2 13 = (3, 1) := by decide +kernel
-- Wrap-around cases `r - r₀ = q - 1 = 16`.
example : decomposeResidue 17 2 15 = (0, -2) := by decide +kernel
example : decomposeResidue 17 2 16 = (0, -1) := by decide +kernel
-- Degenerate `γ₂ = 0` matches `decompose 17 0`.
example : decomposeResidue 17 0 5 = (0, 5) := by decide +kernel
example : decomposeResidue 17 0 5 = decompose 17 0 5 := by decide +kernel

/-! ### Toy parameter checks (`n = 2, q = 17, k = ℓ = 1`) -/

private abbrev toy : Params where
  n := 2
  q := 17
  k := 1
  ℓ := 1
  η := 1
  γ₁ := 6
  γ₂ := 2
  τ := 1
  β := 1

private instance : NeZero toy.q := ⟨by decide⟩

-- `γ₁ - β = 5`, so magnitude `4` passes and magnitude `5` fails strict inequality.
example : responseShortResidues toy [[4, 15]] = true := by decide +kernel
example : responseShortResidues toy [[5, 0]] = false := by decide +kernel
example : responseShortResidues toy [[12, 0]] = false := by decide +kernel

-- `τ = 1`, coefficients in `{-1, 0, 1}` modulo `17` (`{16, 0, 1}`).
example : inBallResidues toy [1, 0] = true := by decide +kernel
example : inBallResidues toy [16, 0] = true := by decide +kernel
example : inBallResidues toy [0, 0] = false := by decide +kernel
example : inBallResidues toy [1, 1] = false := by decide +kernel
example : inBallResidues toy [2, 0] = false := by decide +kernel

private def toyHash : Hash toy :=
  fun x => if x.1 = fun _ => ![3, 0] then ![1, 0] else ![0, 1]

private def toyHashWord (q : List (List ℤ) × List Bool) : List ℕ :=
  if q.1 == [[3, 0]] then [1, 0] else [0, 1]

private theorem toyHashWord_agree (w₁ : Fin toy.k → Fin toy.n → ℤ) (msg : List Bool) :
    toyHashWord (intVecLists w₁, msg) = polyResidues (toyHash (w₁, msg)) := by
  have heq : (intVecLists w₁ == [[3, 0]]) = decide (w₁ = fun _ => ![3, 0]) := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, decide_eq_true_eq, intVecLists, List.ofFn_succ, List.ofFn_zero,
      List.cons.injEq, and_true, funext_iff, Fin.forall_fin_one, Fin.forall_fin_two]
    rfl
  by_cases h : w₁ = fun _ => ![3, 0]
  · subst h
    simp only [toyHashWord, toyHash, intVecLists, polyResidues, List.ofFn_succ, List.ofFn_zero,
      Fin.isValue, Matrix.cons_val_zero, ↓reduceIte]
    rfl
  · simp only [toyHashWord, toyHash, heq, h, decide_false, Bool.false_eq_true, ↓reduceIte,
      polyResidues, List.ofFn_succ, List.ofFn_zero, Fin.isValue, Matrix.cons_val_zero,
      ZMod.val_zero]
    rfl

private def toySk : SecretKey toy :=
  ⟨Matrix.of fun _ _ => ![3, 2], fun _ => ![1, 0], fun _ => ![1, 0]⟩

private def toySig : Signature toy := ⟨fun _ => ![4, -2], ![1, 0]⟩
private def toyBadSig : Signature toy := ⟨fun _ => ![1, 0], ![1, 0]⟩

example :
    verifierCommitmentResidues toy [[[3, 2]]] [[4, 2]] [[4, 15]] [1, 0] = [[12, 0]] := by
  decide +kernel

example : highBitsVecResidues toy [[12, 0]] = [[3, 0]] := by decide +kernel
example : forgeryLowPartResidues toy [[12, 0]] = [[0, 0]] := by decide +kernel

theorem toy_verifyWord_true :
    verifyWord toy toyHashWord (encodePublicKey toySk.publicKey)
      (encodeForgery toy ([], toySig)) = true := by
  rw [verifyWord_encode toyHash toyHashWord toyHashWord_agree]
  decide +kernel

theorem toy_verifyWord_false :
    verifyWord toy toyHashWord (encodePublicKey toySk.publicKey)
      (encodeForgery toy ([], toyBadSig)) = false := by
  rw [verifyWord_encode toyHash toyHashWord toyHashWord_agree]
  decide +kernel

theorem toy_ofForgeryWord_eq :
    ofForgeryWord toy (encodePublicKey toySk.publicKey) (encodeForgery toy ([], toySig)) =
      encodeSelfTargetCandidate toy (SelfTargetCandidate.ofForgery toy toySk.publicKey [] toySig) :=
  ofForgeryWord_encode toySk.publicKey [] toySig

/-! ### `encPublicKeyInput` agrees definitionally with `ModuleLWE.encInput` -/

example (P : ℕ → Params) [∀ κ, NeZero (P κ).q] (κ : ℕ) (pk : PublicKey (P κ)) :
    encPublicKeyInput P ⟨κ, pk⟩ =
      ModuleLWE.encInput (fun i => (P i).k) (fun i => (P i).ℓ)
        (fun i => (P i).n) (fun i => (P i).q) ⟨κ, pk.A, pk.t⟩ :=
  rfl

/-! ### End-to-end PPT witness instantiation: constant toy family -/

private def constForger : Forger (fun _ => toy) := fun _ _ => pure ([], toySig)

theorem toy_isPPT_forgeryDistinguisher :
    ModuleLWE.Distinguisher.IsPPT
      (fun κ => forgeryDistinguisher toy toyHash (constForger κ)) := by
  have hP : ComputableInPolyTime (fun _ : ℕ => toy) encUnary encParams :=
    ComputableInPolyTime.const toy
  have hH : HashFamily.IsPolyTime (fun _ : ℕ => toy) (fun _ => toyHash) := by
    let dec := Decoder.pair (Decoder.list (Decoder.list Decoder.intBin)) Decoder.bits
    have hwords : ComputableInPolyTime
        (fun x : HashInput (fun _ => toy) => (x.secParam, encodeHashInput toy x.highBits x.msg))
        (encHashInput (fun _ => toy)) (encProd encUnary encBits) :=
      ComputableInPolyTime.of_eq fun _ => rfl
    have hdec := dec.computableInPolyTime.comp hwords.snd'
    have hcond := ComputableInPolyTime.beq hdec.fst'
      (ComputableInPolyTime.const ([[3, 0]] : List (List ℤ)))
    have hrun : ComputableInPolyTime _ (encHashInput (fun _ => toy)) (encList encNat) :=
      ComputableInPolyTime.ite' hcond
        (ComputableInPolyTime.const [1, 0]) (ComputableInPolyTime.const [0, 1])
    exact hrun.of_enc_eq fun x => congrArg (encList encNat) <| by
      have : dec.decode (encodeHashInput toy x.highBits x.msg) =
          (intVecLists x.highBits, x.msg) :=
        Decoder.decode_enc dec (intVecLists x.highBits, x.msg)
      simpa only [Function.comp_def, this, toyHashWord] using
        (toyHashWord_agree x.highBits x.msg).symm
  have hadv : Forger.IsPPT (fun _ : ℕ => toy) constForger :=
    (ComputableInPolyTime.const (encodeForgery toy ([], toySig))).isPPTOn
  exact isPPT_forgeryDistinguisher hP hH hadv

theorem toy_isPPT_selfTargetReduction :
    SelfTargetSolver.IsPPT (fun _ : ℕ => toy)
      (fun κ => selfTargetReduction toy (constForger κ)) :=
  isPPT_selfTargetReduction (ComputableInPolyTime.const toy)
    (ComputableInPolyTime.const (encodeForgery toy ([], toySig))).isPPTOn

/-! ### End-to-end PPT witness instantiation: growing valid parameter family -/

private def growingParams (κ : ℕ) : Params where
  n := κ + 1
  q := 17
  k := κ + 1
  ℓ := 1
  η := 1
  γ₁ := 6
  γ₂ := 2
  τ := 1
  β := 1

private instance (κ : ℕ) : NeZero (growingParams κ).q := ⟨by dsimp [growingParams]; decide⟩

private theorem growingParams_valid (κ : ℕ) : (growingParams κ).Valid :=
  ⟨by dsimp [growingParams]; decide, by dsimp [growingParams]; decide,
    by dsimp [growingParams]; decide, by dsimp [growingParams]; decide,
    by dsimp [growingParams]; decide⟩

private theorem growingParams_polyTime :
    ComputableInPolyTime growingParams encUnary encParams := by
  unfold growingParams
  fun_prop

private def growingHash (κ : ℕ) : Hash (growingParams κ) := fun _ _ => 0

private def growingForger : Forger growingParams :=
  fun _ _ => pure ([], ⟨fun _ _ => 0, fun _ => 0⟩)

private theorem growingHash_polyTime : HashFamily.IsPolyTime growingParams growingHash := by
  have hwords : ComputableInPolyTime (HashInput.words (P := growingParams))
      (encHashInput growingParams) (encProd encUnary encBits) :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have hlen : ComputableInPolyTime (fun x : HashInput growingParams => x.secParam + 1)
      (encHashInput growingParams) encUnary :=
    ComputableInPolyTime.unary_add' hwords.fst' (ComputableInPolyTime.const 1)
  refine (ComputableInPolyTime.replicate hlen (ComputableInPolyTime.const 0)).of_enc_eq fun x =>
    congrArg (encList encNat) ?_
  refine List.ext_getElem (by simp [polyResidues, growingParams]) fun i _ _ => ?_
  simp [polyResidues, growingHash]

private theorem growingForger_isPPT : Forger.IsPPT growingParams growingForger := by
  have hwords : ComputableInPolyTime (PublicKeyInput.words (P := growingParams))
      (encPublicKeyInput growingParams) (encProd encUnary encBits) :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have hlen : ComputableInPolyTime (fun x : PublicKeyInput growingParams => x.secParam + 1)
      (encPublicKeyInput growingParams) encUnary :=
    ComputableInPolyTime.unary_add' hwords.fst' (ComputableInPolyTime.const 1)
  have hzeroPoly : ComputableInPolyTime
      (fun x : PublicKeyInput growingParams => List.replicate (x.secParam + 1) 0)
      (encPublicKeyInput growingParams) (encList encNat) :=
    ComputableInPolyTime.replicate hlen (ComputableInPolyTime.const 0)
  have hzeroVec := ComputableInPolyTime.replicate (ComputableInPolyTime.const 1) hzeroPoly
  have hword := ((ComputableInPolyTime.const ([] : List Bool)).prod
    (hzeroVec.prod hzeroPoly)).encoding_comp (output := encForgeryWords)
  refine hword.isPPTOn.congr fun x => ?_
  simp only [growingForger, map_pure]
  refine congrArg (Cslib.ProbComp.eval ∘ pure) ?_
  simp only [encodeForgery, polyVecResidues, polyResidues, growingParams]
  refine congrArg encForgeryWords (Prod.ext rfl (Prod.ext ?_ ?_)) <;>
    · simp only [List.ofFn_const]; rfl

theorem growing_isPPT_forgeryDistinguisher :
    ModuleLWE.Distinguisher.IsPPT
      (fun κ => forgeryDistinguisher (growingParams κ) (growingHash κ) (growingForger κ)) :=
  isPPT_forgeryDistinguisher growingParams_polyTime growingHash_polyTime growingForger_isPPT

theorem growing_isPPT_selfTargetReduction :
    SelfTargetSolver.IsPPT growingParams
      (fun κ => selfTargetReduction (growingParams κ) (growingForger κ)) :=
  isPPT_selfTargetReduction growingParams_polyTime growingForger_isPPT

theorem growing_excess_bound
    (secret : (κ : ℕ) → PMF (ZMod (growingParams κ).q))
    (hmlwe : DecisionModuleLWEWith (fun κ => (growingParams κ).k) (fun κ => (growingParams κ).ℓ)
      (fun κ => (growingParams κ).n) (fun κ => (growingParams κ).q)
      (fun κ => PMF.pi fun _ : Fin (growingParams κ).ℓ =>
        PMF.pi fun _ : Fin (growingParams κ).n => secret κ)
      (fun κ => PMF.pi fun _ : Fin (growingParams κ).k =>
        PMF.pi fun _ : Fin (growingParams κ).n => secret κ)) :
    Negligible fun κ =>
      (koaGame (growingParams κ) (keyLaw (growingParams κ) (secret κ))
          (growingHash κ) (growingForger κ)).succProbability -
        (selfTargetGame (growingParams κ) (uniformKeyLaw (growingParams κ))
          (selfTargetHash (growingParams κ) (growingHash κ))
          (max (growingParams κ).γ₁ (growingParams κ).γ₂)
          (selfTargetReduction (growingParams κ) (growingForger κ))).succProbability :=
  negligible_sub_selfTarget_koaGame_of_decisionModuleLWEWith
    growingParams_polyTime growingParams_valid hmlwe growingHash_polyTime growingForger_isPPT

end MLDSAKeyOnlyPolyTimeTests
