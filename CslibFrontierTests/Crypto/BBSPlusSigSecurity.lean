/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.BBSPlusSig.Security

/-!
# BBS+ word signatures and EUF-CMA security: checked instances

Checks concrete word-level message codecs (`isMsgVector`, `decodeMsgVector`), modular nonzero
normalization (`nonzeroModOrOne`), word-level signing correctness (`bbsVectorVerify_sign`), and
instantiation of `bbsVectorEufCma_of_qsdhHard` under `BonehBoyenSig.QSDHHard`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.BBSPlusSigSecurity

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.BBSPlusSig Turing.MultiTapeTM

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-! ### Concrete word-codec and modular helper checks -/

/-- `nonzeroModOrOne` maps zero residues modulo `7` to `1` and keeps nonzero residues. -/
example :
    nonzeroModOrOne 7 0 = 1 ∧ nonzeroModOrOne 7 7 = 1 ∧ nonzeroModOrOne 7 4 = 4 := by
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

/-! ### Word-level correctness and adaptive EUF-CMA reduction checks -/

/-- Word-level signing produces valid signatures that pass `bbsVectorVerify` (`r = 2`). -/
example (P : DecodablePairingGroupFamily) (n : ℕ) (d : P.G₀.Desc)
    {pkWord skWord sigWord : List Bool}
    (hkeys : (pkWord, skWord) ∈ (ProbComp.eval (bbsVectorKeyGen P d 2 n)).support)
    (hsig : sigWord ∈ (ProbComp.eval
      (bbsVectorSign P n d 2 skWord (encodeMsgVector (q := P.G₀.order d) ![0, 1]))).support) :
    bbsVectorVerify P d 2 pkWord (encodeMsgVector (q := P.G₀.order d) ![0, 1]) sigWord = true :=
  bbsVectorVerify_sign P n d 2 hkeys ![0, 1] hsig

/-- PPT certificates and asymptotic EUF-CMA reduction compose cleanly under `BonehBoyenSig.QSDHHard`
without an external group-order lower bound hypothesis. -/
example (P : DecodablePairingGroupFamily) (setup : ℕ → PMF P.G₀.Desc) (r : ℕ)
    (hdescBound : ∃ upper : ℕ → ℕ, PolynomiallyBounded upper ∧
      ∀ n, ∀ d ∈ (setup n).support, (P.G₀.encDesc d).length ≤ upper n)
    (hHard : BonehBoyenSig.QSDHHard P.toPairingGroupFamily setup)
    (adversary : Forger) (hadv : IsOraclePPT (encProd encBits encBits) adversary) :
    BonehBoyenSig.QSDHAdversary.IsPPT (bbsToQSDHAdversary P r adversary) ∧
      Negligible fun n => Game.succProbability (bbsVectorEufCmaGame P setup r adversary n) :=
  ⟨isPPT_bbsToQSDHAdversary P r adversary hadv,
    bbsVectorEufCma_of_qsdhHard P setup r hdescBound hHard adversary hadv⟩

end CslibFrontierTests.Crypto.BBSPlusSigSecurity
