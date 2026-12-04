/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Computational.PointchevalSandersSig.Word
public import CslibFrontier.Crypto.Computational.PointchevalSandersSig.Security
import CslibFrontier.Tactic.PPT

/-!
# Pointcheval–Sanders word signatures and EUF-CMA security: checked instances

Checks concrete word-level message codecs, inner-product accumulation (`addScaledNat`), invalid and
non-canonical message rejection (`isMsgVector` / `decodeMsgVector`), word-level signing and
re-randomization correctness (`psVectorVerify_sign`, `psVectorVerify_rerand`), constant-group
nonvacuity of `PSAssumptionHard` (`not_psAssumptionHard_const`), and instantiation of
`psVectorEufCma_of_psAssumptionHard`.
-/

set_option linter.privateModule false

public section

namespace CslibFrontierTests.Crypto.PointchevalSandersSigSecurity

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.PointchevalSandersSig Turing.MultiTapeTM
open scoped NNReal

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-! ### Concrete word-codec and arithmetic checks -/

/-- `nonzeroUnitOrOne` maps `0` to `1` and keeps positive residues modulo `7`. -/
example : (nonzeroUnitOrOne 7 0 : ZMod 7) = 1 ∧ (nonzeroUnitOrOne 7 4 : ZMod 7) = 4 := by
  decide

/-- Word-level exponent accumulation matches the scalar key-exponent `2 + 5 * 3 + 4 * 6 ≡ 6 (mod 7)`
from `PointchevalSandersSig`. -/
example : addScaledNat 7 2 2 [3, 6] [5, 4] = 6 := by decide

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

/-! ### Word-level signing, verification, and re-randomization correctness -/

/-- On a 2-message vector `(0, 1)`, every supported word keypair and signature verifies under
`psVectorVerify`. -/
theorem wordSign_verify (P : DecodablePairingGroupFamily) (n : ℕ) (d : P.G₀.Desc)
    {pkWord skWord sigWord : List Bool}
    (hkeys : (pkWord, skWord) ∈ (ProbComp.eval (psVectorKeyGen P d 2 n)).support)
    (hsig : sigWord ∈ (ProbComp.eval
      (psVectorSign P n d 2 skWord (encodeMsgVector (q := P.G₀.order d) ![0, 1]))).support) :
    psVectorVerify P d 2 pkWord (encodeMsgVector (q := P.G₀.order d) ![0, 1]) sigWord = true :=
  psVectorVerify_sign P n d 2 hkeys ![0, 1] hsig

/-- On a 2-message vector `(0, 1)`, every supported re-randomization of an accepted signature still
verifies under `psVectorVerify`. -/
theorem wordRerand_verify (P : DecodablePairingGroupFamily) (n : ℕ) (d : P.G₀.Desc)
    (pk : PublicKey (P.G₁.Carrier d) 2) {sigWord rerandWord : List Bool}
    (hver : psVectorVerify P d 2
      (encPKPayload (P.G₁.encode d pk.X, List.ofFn fun i => P.G₁.encode d (pk.Y i)))
      (encodeMsgVector (q := P.G₀.order d) ![0, 1]) sigWord = true)
    (hrerand : rerandWord ∈ (ProbComp.eval (psVectorRerand P n d sigWord)).support) :
    psVectorVerify P d 2
      (encPKPayload (P.G₁.encode d pk.X, List.ofFn fun i => P.G₁.encode d (pk.Y i)))
      (encodeMsgVector (q := P.G₀.order d) ![0, 1]) rerandWord = true :=
  psVectorVerify_rerand P n d 2 pk ![0, 1] hver hrerand

/-! ### Nonvacuity and adaptive EUF-CMA instantiation -/

/-- `PSAssumptionHard` fails on every fixed group setup `fun _ => PMF.pure d`. -/
theorem not_psAssumptionHard_const (P : DecodablePairingGroupFamily) (d : P.G₀.Desc) :
    ¬ PSAssumptionHard P fun _ => PMF.pure d :=
  Cslib.Crypto.PointchevalSandersSig.not_psAssumptionHard_const P d

/-- Trivial constant word forger returning empty message and signature words. -/
noncomputable def constEmptyForger : Forger :=
  fun _ _ => pure ([], [])

/-- `constEmptyForger` is uniform oracle-PPT. -/
theorem isOraclePPT_constEmptyForger :
    IsOraclePPT (encProd encBits encBits) constEmptyForger :=
  (ComputableInPolyTime.const (([] : List Bool), ([] : List Bool))).isOraclePPTOn.isOraclePPT

/-- Instantiation of `psVectorEufCma_of_psAssumptionHard` for `r = 2` on an arbitrary setup with
polynomially bounded descriptions and inverse-negligible orders. -/
theorem psVectorEufCma_constEmptyForger (P : DecodablePairingGroupFamily)
    (setup : ℕ → PMF P.G₀.Desc)
    (hdescBound : ∃ upper : ℕ → ℕ, PolynomiallyBounded upper ∧
      ∀ n, ∀ d ∈ (setup n).support, (P.G₀.encDesc d).length ≤ upper n)
    (horder : ∃ lower : ℕ → ℕ, (∀ n, 0 < lower n) ∧
      Negligible (fun n => (1 : ℝ≥0) / lower n) ∧
      ∀ n, ∀ d ∈ (setup n).support, lower n ≤ P.G₀.order d)
    (hHard : PSAssumptionHard P setup) :
    Negligible fun n => Game.succProbability (psVectorEufCmaGame P setup 2 constEmptyForger n) :=
  psVectorEufCma_of_psAssumptionHard P setup 2 hdescBound horder hHard constEmptyForger
    isOraclePPT_constEmptyForger

/-- Any uniform oracle-PPT forger enjoys negligible advantage in `psVectorEufCmaGame` under
`PSAssumptionHard`. -/
theorem psVectorEufCma_client (P : DecodablePairingGroupFamily)
    (setup : ℕ → PMF P.G₀.Desc) (r : ℕ)
    (hdescBound : ∃ upper : ℕ → ℕ, PolynomiallyBounded upper ∧
      ∀ n, ∀ d ∈ (setup n).support, (P.G₀.encDesc d).length ≤ upper n)
    (horder : ∃ lower : ℕ → ℕ, (∀ n, 0 < lower n) ∧
      Negligible (fun n => (1 : ℝ≥0) / lower n) ∧
      ∀ n, ∀ d ∈ (setup n).support, lower n ≤ P.G₀.order d)
    (hHard : PSAssumptionHard P setup)
    (adversary : Forger) (hadv : IsOraclePPT (encProd encBits encBits) adversary) :
    Negligible fun n => Game.succProbability (psVectorEufCmaGame P setup r adversary n) :=
  psVectorEufCma_of_psAssumptionHard P setup r hdescBound horder hHard adversary hadv

end CslibFrontierTests.Crypto.PointchevalSandersSigSecurity
