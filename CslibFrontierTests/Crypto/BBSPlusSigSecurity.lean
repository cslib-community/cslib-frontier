/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Computational.BBSPlusSig.Word
public import CslibFrontier.Crypto.Computational.BBSPlusSig.Assumption
public import CslibFrontier.Crypto.Computational.BBSPlusSig.Security
import CslibFrontier.Tactic.PPT

/-!
# BBS+ word signatures and EUF-CMA security: checked instances

Checks concrete word-level message codecs (`isMsgVector`, `decodeMsgVector`), modular scalar and
polynomial arithmetic (`nonzeroModOrOne`, `addScaledNat`, `polyProdRootsMod`, `polyMulLinearMod`,
`polyDivLinearMod`), word-level signing correctness (`bbsVectorVerify_sign`), constant-group
nonvacuity of `QSDHHard` (`not_qsdhHard_const`), instantiation of `bbsVectorEufCma_of_qsdhHard`,
and standard Lean axiom dependence across the main security theorems.
-/

set_option linter.privateModule false

public section

namespace CslibFrontierTests.Crypto.BBSPlusSigSecurity

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.BBSPlusSig Turing.MultiTapeTM
open scoped NNReal

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-! ### Concrete word-codec and modular polynomial checks -/

/-- `nonzeroModOrOne` maps zero residues modulo `7` to `1` and keeps nonzero residues. -/
example :
    nonzeroModOrOne 7 0 = 1 ∧ nonzeroModOrOne 7 7 = 1 ∧ nonzeroModOrOne 7 4 = 4 := by
  decide

/-- Word-level exponent accumulation matches `2 + 5 * 3 + 4 * 6 ≡ 6 (mod 7)` and modular
polynomial division of `(3 * X + 5) * (X + 1) * (X + 2)` yields remainder `0` at `(X + 1)` and `6`
at `(X + 3)`. -/
example :
    addScaledNat 7 2 2 [3, 6] [5, 4] = 6 ∧
    (let cs := polyMulLinearMod 7 3 5 (polyProdRootsMod 7 [1, 2])
     (polyDivLinearMod 7 1 cs).2 = 0 ∧ (polyDivLinearMod 7 3 cs).2 = 6) := by
  decide

/-- Canonical message-vector codec accepts valid `2`-element vectors modulo `7` and rejects
out-of-range and wrong-length encodings. -/
example :
    isMsgVector 7 2 (encList encNat [3, 6]) = true ∧
    isMsgVector 7 2 (encList encNat [3, 7]) = false ∧
    isMsgVector 7 2 (encList encNat [3]) = false := by
  simp only [isMsgVector, natListDecoder.decode_enc]
  decide

/-- `decodeMsgVector` recovers `![3, 6]` from its `encodeMsgVector` word and returns `none` on
out-of-range words. -/
example :
    (decodeMsgVector 7 2 (encodeMsgVector (q := 7) ![3, 6])).map (fun m => ![m 0, m 1]) =
      some ![3, 6] ∧
    decodeMsgVector 7 2 (encList encNat [3, 7]) = none := by
  refine ⟨?_, ?_⟩
  · rw [decodeMsgVector_encode]
    rfl
  · have his : isMsgVector 7 2 (encList encNat [3, 7]) = false := by
      simp only [isMsgVector, natListDecoder.decode_enc]
      decide
    rw [isMsgVector_eq_isSome_decodeMsgVector, Option.isSome_eq_false_iff] at his
    exact Option.isNone_iff_eq_none.mp his

/-! ### Word-level signing and verification correctness -/

/-- On a `2`-message vector `(0, 1)`, every supported word keypair and signature verifies under
`bbsVectorVerify`. -/
theorem wordSign_verify (P : DecodablePairingGroupFamily) (n : ℕ) (d : P.G₀.Desc)
    {pkWord skWord sigWord : List Bool}
    (hkeys : (pkWord, skWord) ∈ (ProbComp.eval (bbsVectorKeyGen P d 2 n)).support)
    (hsig : sigWord ∈ (ProbComp.eval
      (bbsVectorSign P n d 2 skWord (encodeMsgVector (q := P.G₀.order d) ![0, 1]))).support) :
    bbsVectorVerify P d 2 pkWord (encodeMsgVector (q := P.G₀.order d) ![0, 1]) sigWord = true :=
  bbsVectorVerify_sign P n d 2 hkeys ![0, 1] hsig

/-! ### Nonvacuity and adaptive EUF-CMA instantiation -/

/-- `QSDHHard` fails on every fixed group setup `fun _ => PMF.pure d`. -/
theorem not_qsdhHard_const (P : DecodablePairingGroupFamily) (d : P.G₀.Desc) :
    ¬ QSDHHard P.toPairingGroupFamily fun _ => PMF.pure d :=
  Cslib.Crypto.BBSPlusSig.not_qsdhHard_const P.toPairingGroupFamily d

/-- Trivial constant word forger returning empty message and signature words. -/
noncomputable def constEmptyForger : Forger :=
  fun _ _ => pure ([], [])

/-- `constEmptyForger` is uniform oracle-PPT. -/
theorem isOraclePPT_constEmptyForger :
    IsOraclePPT (encProd encBits encBits) constEmptyForger :=
  (ComputableInPolyTime.const (([] : List Bool), ([] : List Bool))).isOraclePPTOn.isOraclePPT

/-- Instantiation of `bbsVectorEufCma_of_qsdhHard` for `r = 2` on an arbitrary setup with
polynomially bounded descriptions and inverse-negligible orders. -/
theorem bbsVectorEufCma_constEmptyForger (P : DecodablePairingGroupFamily)
    (setup : ℕ → PMF P.G₀.Desc)
    (hdescBound : ∃ upper : ℕ → ℕ, PolynomiallyBounded upper ∧
      ∀ n, ∀ d ∈ (setup n).support, (P.G₀.encDesc d).length ≤ upper n)
    (horder : ∃ lower : ℕ → ℕ, (∀ n, 0 < lower n) ∧
      Negligible (fun n => (1 : ℝ≥0) / lower n) ∧
      ∀ n, ∀ d ∈ (setup n).support, lower n ≤ P.G₀.order d)
    (hHard : QSDHHard P.toPairingGroupFamily setup) :
    Negligible fun n => Game.succProbability (bbsVectorEufCmaGame P setup 2 constEmptyForger n) :=
  bbsVectorEufCma_of_qsdhHard P setup 2 hdescBound horder hHard constEmptyForger
    isOraclePPT_constEmptyForger

/-- Any uniform oracle-PPT forger enjoys negligible advantage in `bbsVectorEufCmaGame` under
`QSDHHard`. -/
theorem bbsVectorEufCma_client (P : DecodablePairingGroupFamily)
    (setup : ℕ → PMF P.G₀.Desc) (r : ℕ)
    (hdescBound : ∃ upper : ℕ → ℕ, PolynomiallyBounded upper ∧
      ∀ n, ∀ d ∈ (setup n).support, (P.G₀.encDesc d).length ≤ upper n)
    (horder : ∃ lower : ℕ → ℕ, (∀ n, 0 < lower n) ∧
      Negligible (fun n => (1 : ℝ≥0) / lower n) ∧
      ∀ n, ∀ d ∈ (setup n).support, lower n ≤ P.G₀.order d)
    (hHard : QSDHHard P.toPairingGroupFamily setup)
    (adversary : Forger) (hadv : IsOraclePPT (encProd encBits encBits) adversary) :
    Negligible fun n => Game.succProbability (bbsVectorEufCmaGame P setup r adversary n) :=
  bbsVectorEufCma_of_qsdhHard P setup r hdescBound horder hHard adversary hadv

/-! ### Standard axiom checks -/

/-- info: 'Cslib.Crypto.BBSPlusSig.bbsVectorVerify_sign' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Crypto.BBSPlusSig.bbsVectorVerify_sign

/-- info: 'Cslib.Crypto.BBSPlusSig.isPPT_bbsToQSDHAdversary' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Crypto.BBSPlusSig.isPPT_bbsToQSDHAdversary

/-- info: 'Cslib.Crypto.BBSPlusSig.bbsVectorEufCma_of_qsdhHard' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Crypto.BBSPlusSig.bbsVectorEufCma_of_qsdhHard

/-- info: 'CslibFrontierTests.Crypto.BBSPlusSigSecurity.not_qsdhHard_const' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms not_qsdhHard_const

end CslibFrontierTests.Crypto.BBSPlusSigSecurity
