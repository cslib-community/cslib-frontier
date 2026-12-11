/-
Copyright (c) 2026 Karn Seth, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.MLDSA.Hint
import CslibFrontier.Crypto.Computational.MLDSA.KeyOnly
import CslibFrontier.Crypto.Computational.MLDSA.ResponseBinding
import CslibFrontier.Crypto.Computational.MLDSA.SigningROM
import CslibFrontier.Crypto.Game.CloseTo.RejectedProgramming
import Mathlib.Data.Fin.VecNotation

/-!
# Tests for ML-DSA decompositions, hints, signing, and compressed verification

Concrete boundary tests for FIPS 204 `Power2Round`, `Decompose`, `MakeHint`/`UseHint` carries and
wrap-arounds, toy signing/verification/rejection, ML-DSA-44 compressed verification and hint
sensitivity, `responseDifference` Module-SIS extraction, bounded signing retries, and rejected
programming visibility.
-/

set_option linter.privateModule false

open Cslib Cslib.Crypto Cslib.Crypto.MLDSA Cslib.OracleComp

namespace MLDSATests

/-! ### 1. FIPS 204 `Power2Round`, `Decompose`, and `MakeHint`/`UseHint` boundaries -/

example : power2Round 8380417 13 4096 = (0, 4096) := by decide +kernel
example : power2Round 8380417 13 4097 = (1, -4095) := by decide +kernel
example : power2Round 8380417 13 8380416 = (1023, 0) := by decide +kernel

example : decompose 17 2 5 = (1, 1) := by decide +kernel
example : decompose 17 2 7 = (2, -1) := by decide +kernel
example : decompose 17 2 13 = (3, 1) := by decide +kernel
example : decompose 17 2 16 = (0, -1) := by decide +kernel
example : decompose 17 2 15 = (0, -2) := by decide +kernel
example : highBits 17 2 (2 + 1) ≠ highBits 17 2 2 := by decide +kernel

example : (Params.mldsa44.q - 1) / (2 * Params.mldsa44.γ₂) = 44 ∧
    (Params.mldsa65.q - 1) / (2 * Params.mldsa65.γ₂) = 16 := by decide

private def corrections44 : Fin 4 → ZMod 8380417 := ![1, -2, 1, -1]
private def residues44 : Fin 4 → ZMod 8380417 := ![95232, 95233, 8285184, -95232]

-- Positive carry, negative carry, positive wrap, and negative wrap at ML-DSA-44.
example : makeHintVec 8380417 95232 corrections44 residues44 = fun _ => true := by
  decide +kernel

example : useHintVec 8380417 95232
    (makeHintVec 8380417 95232 corrections44 residues44) residues44 = ![1, 0, 0, 43] := by
  decide +kernel

-- ML-DSA-65/87 negative wrap lands at bucket 15.
example : useHintVec 8380417 261888
    (makeHintVec 8380417 261888 ![1, -1] ![261888, -261888]) ![261888, -261888] = ![1, 15] := by
  decide +kernel

/-! ### 2. Toy instance: `R_17 = ℤ_17[X] / (X^2 + 1)`, `k = ℓ = 1` -/

private abbrev toy : Params where
  n := 2; q := 17; k := 1; ℓ := 1; η := 1; γ₁ := 6; γ₂ := 2; τ := 1; β := 1

private theorem toy_valid : toy.Valid :=
  ⟨by decide, by decide, by decide, by decide, by decide⟩

private def toyHash : Hash toy := fun x => if x.1 = fun _ => ![3, 0] then ![1, 0] else ![0, 1]

private theorem toyHash_inBall (x) : InBall toy.τ (toyHash x) := by
  unfold toyHash
  split <;> decide +kernel

private def toySk : SecretKey toy :=
  ⟨Matrix.of fun _ _ => ![3, 2], fun _ => ![1, 0], fun _ => ![1, 0]⟩

private theorem toySk_short : ∀ i j, |(toySk.s₂ i j).valMinAbs| ≤ toy.η := by decide +kernel

private def toyMask : Fin toy.ℓ → Fin toy.n → ZMod toy.q := fun _ => ![3, -2]

private theorem toy_signAttempt :
    signAttempt toy toyHash toySk [] toyMask = some ⟨fun _ => ![4, -2], ![1, 0]⟩ := by
  decide +kernel

example : verify toy toyHash toySk.publicKey [] ⟨fun _ => ![4, -2], ![1, 0]⟩ = true :=
  verify_signAttempt toy_valid toyHash_inBall toySk_short toy_signAttempt

-- Verification is non-trivial: perturbing `z` makes verification reject.
example : verify toy toyHash toySk.publicKey [] ⟨fun _ => ![1, 0], ![1, 0]⟩ = false := by
  decide +kernel

example : signAttempt toy toyHash toySk [] (fun _ => ![0, 0]) = none := by decide +kernel

/-! ### 3. ML-DSA-44 compressed verification, hint sensitivity, and MSIS extraction -/

private abbrev std44 := Params.mldsa44
private instance : NeZero std44.q := ⟨by decide⟩
private def row0 : Fin std44.k := ⟨0, by decide⟩
private def coeff0 : Fin std44.n := ⟨0, by decide⟩

private def challenge44 : Fin std44.n → ZMod std44.q := fun j =>
  if j.val < std44.τ then 1 else 0

private theorem challenge44_inBall : InBall std44.τ challenge44 := by decide +kernel

private def pk44 : PublicKey std44 where
  A := 0
  t := fun i j => if i = row0 ∧ j = coeff0 then 4097 else 0

private def sig44 : CompressedSignature std44 where
  z := 0
  h := fun i j => decide (i = row0 ∧ j = coeff0)
  c := challenge44

private theorem sig44_short : ResponseShort std44 sig44.z := by decide +kernel

private def checkedVal44 : ℤ :=
  useHint std44.q std44.γ₂ true
    (compressedVerifierCommitment std44 13 pk44 sig44.z sig44.c row0 coeff0)

private def hash44 : Hash std44 := fun x =>
  if x.1 row0 coeff0 = checkedVal44 then challenge44 else 0

example : (publicKeyLowPart std44 13 pk44 row0 coeff0).valMinAbs = -4095 := by decide +kernel

example : compressedVerify std44 13 hash44 pk44 [] sig44 = true := by
  simp only [compressedVerify, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨sig44_short, challenge44_inBall⟩, ?_⟩
  simp [hash44, checkedVal44, sig44, useHintVec]

-- Clearing the checked hint flips `UseHint` and makes verification reject.
example : compressedVerify std44 13 hash44 pk44 []
    { sig44 with h := fun i j => if i = row0 ∧ j = coeff0 then false else sig44.h i j } =
    false := by
  have hinj := useHint_injective (q := std44.q) (γ₂ := std44.γ₂)
    (by decide) (by decide) (by decide)
    (compressedVerifierCommitment std44 13 pk44 sig44.z sig44.c row0 coeff0)
  have hne :
      highBits std44.q std44.γ₂
          (compressedVerifierCommitment std44 13 pk44 0 challenge44 row0 coeff0) ≠
        checkedVal44 := by
    intro heq
    exact Bool.false_ne_true (hinj (by simpa [checkedVal44, useHint_false, sig44] using heq))
  have hcne : (0 : Fin std44.n → ZMod std44.q) ≠ challenge44 := by
    intro heq
    have h := congrFun heq coeff0
    change (0 : ZMod 8380417) = 1 at h
    exact (by decide : (0 : ZMod 8380417) ≠ 1) h
  have hshort : ResponseShort std44
      ({ sig44 with h := fun i j => if i = row0 ∧ j = coeff0 then false else sig44.h i j }).z :=
    sig44_short
  have hball : InBall std44.τ
      ({ sig44 with h := fun i j => if i = row0 ∧ j = coeff0 then false else sig44.h i j }).c :=
    challenge44_inBall
  rw [compressedVerify, decide_eq_true hshort, decide_eq_true hball]
  simp [hash44, sig44, useHintVec, hne, hcne]

-- Two responses with identical recovered commitment yield a nonzero Module-SIS kernel vector.
example : ModuleSIS.IsSolution (ModuleSIS.hermiteMatrix pk44.A)
    (max (2 * (std44.γ₁ - std44.β)) (4 * std44.γ₂ + 2))
    (responseDifference 13 pk44 sig44 { sig44 with z := fun _ _ => 1 }) := by
  apply isSolution_responseDifference Params.valid_mldsa44 (by decide) 13 pk44
  · intro heq
    have := congrArg (fun σ : CompressedSignature std44 => σ.z ⟨0, by decide⟩ coeff0) heq
    exact (by decide : (0 : ZMod std44.q) ≠ 1) this
  · rfl
  · funext i j
    simp [CompressedSignature.recover, compressedVerifierCommitment, pk44, sig44, moduleSISMap]
  · exact sig44_short
  · intro _ _
    change |(1 : ZMod 8380417).valMinAbs| < 131072 - 78
    decide

/-! ### 4. Second-stage rejection boundaries, bounded retries, and rejected-programming gap -/

private abbrev rejToy : Params where
  n := 1; q := 17; k := 1; ℓ := 1; η := 1; γ₁ := 8; γ₂ := 2; τ := 1; β := 0

private def rejHash : Hash rejToy := fun _ => ![1]
private def hintSk : SecretKey rejToy := ⟨Matrix.of fun _ _ => ![1], fun _ => ![0], fun _ => ![3]⟩
private def normSk : SecretKey rejToy := ⟨Matrix.of fun _ _ => ![1], fun _ => ![0], fun _ => ![2]⟩
private def accMask : Fin rejToy.ℓ → Fin rejToy.n → ZMod rejToy.q := fun _ => ![6]
private def rejMask : Fin rejToy.ℓ → Fin rejToy.n → ZMod rejToy.q := fun _ => ![8]

-- Hint weight boundary (`ω = 1` accepts, `ω = 0` rejects) and strict `|c t₀| = γ₂` boundary.
example : (compressedSignAttempt rejToy 2 1 rejHash hintSk [] accMask).isSome = true ∧
    (compressedSignAttempt rejToy 2 0 rejHash hintSk [] accMask).isNone = true ∧
    (compressedSignAttempt rejToy 2 1 rejHash normSk [] (fun _ => ![7])).isNone = true := by
  decide +kernel

-- Counter-stepped retries: 0 attempts fails, 2 attempts skips rejecting counter 0 and succeeds.
example :
    (compressedSignBounded rejToy 2 1 rejHash hintSk [] (fun _ => accMask) 0).isNone = true ∧
    (compressedSignBounded rejToy 2 1 rejHash hintSk []
      (fun κ => if κ = 0 then rejMask else accMask) 2).isSome = true ∧
    (compressedSignBounded rejToy 2 1 rejHash hintSk [] (fun _ => rejMask) 2).isNone = true := by
  decide +kernel

-- Of 16 masks for `s₁ = 1`, exactly 13 satisfy `|z| < 7`.
example : ((List.range 16).filter fun i =>
    (compressedSignAttempt { rejToy with β := 1 } 2 1 (fun _ => ![1]) ⟨0, fun _ => ![1], 0⟩ []
      (fun _ => ![(8 : ZMod 17) - i])).isSome).length = 13 := by decide +kernel

-- Retries stop early upon acceptance and propagate exhaustion after all permitted calls.
private def interleaved : OracleComp (SigningROMSpec rejToy Bool) Bool := do
  let before ← query (spec := SigningROMSpec rejToy Bool) (.inr (0, []))
  let sig ← query (spec := SigningROMSpec rejToy Bool) (.inl [])
  let after ← query (spec := SigningROMSpec rejToy Bool) (.inr (0, []))
  return !before && sig.isSome && after

private def countTrials : (q : List Bool ⊕ SigningHashPoint rejToy) →
    StateM ℕ (SigningROMSpec rejToy Bool q) :=
  sumHandler (fun _ n =>
    (if n == 0 then none else some (true, ⟨0, fun _ _ => false, 0⟩), n + 1))
    (fun _ n => (n != 0, n))

example : (interpret countTrials (expandSigningRetries rejToy 4 interleaved)).run 0 =
    (true, 2) := by
  have hr : List.range 4 = [0, 1, 2, 3] := by decide
  simp only [expandSigningRetries, interleaved, hr, List.findSomeM?_cons, List.findSomeM?_nil,
    sumHandler, interpret_bind, interpret_query, countTrials, StateT.run, bind_pure_comp]
  rfl

example :
    let handler : (q : List Bool ⊕ SigningHashPoint rejToy) →
        StateM ℕ (SigningTrialSpec rejToy Bool (Option Unit) q) :=
      sumHandler (fun _ n => (none, n + 1)) (fun _ n => (false, n))
    (interpret handler (expandSigningRetries rejToy 3
      (query (spec := SigningTrialSpec rejToy Bool (Option Unit)) (.inl [])))).run 0 =
      (none, 3) := by
  have hr : List.range 3 = [0, 1, 2] := by decide
  simp only [expandSigningRetries, hr, interpret_query, sumHandler, List.findSomeM?_cons,
    List.findSomeM?_nil, interpret_bind, StateT.run]
  rfl

-- Keeping vs erasing a rejected write separates later reads (1 vs 2 out of 4 tapes).
private def readAfterRejection (keep : Bool) (coins : Bool × Bool) : Bool :=
  let step := RandomOracle.programmedTrialStep keep (fun (_ : Unit) x => x) id
    (fun _ _ => (none : Option Unit))
  let rejected := step (.inl ()) coins.1 []
  (step (.inr false) coins.2 rejected.2).1

example :
    let tapes := [(false, false), (false, true), (true, false), (true, true)]
    (tapes.countP (readAfterRejection true), tapes.countP (readAfterRejection false)) = (1, 2) := by
  decide +kernel

end MLDSATests
