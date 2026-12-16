/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

import CslibFrontier.Crypto.Computational.HashAndSign
import CslibFrontier.Crypto.Computational.HashAndSign.Concrete

/-!
# Tests for the Collision-Resistant Hash-and-Sign Paradigm

Provides concrete instantiations of `HashAndSign.scheme`, `HashAndSign.collisionFinder`,
`HashAndSign.baseForger`, and `WordSignatureScheme.fixedPairForger` on explicit fixed-length
signature and compression schemes, verifies compact signature evaluation and verification on
arbitrary-length bit strings via Merkle–Damgård hashing, checks collision extraction from forgery
logs, and demonstrates necessity of collision resistance against a constant hash family.
-/

namespace CslibFrontierTests.Crypto.HashAndSign

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-- Concrete fixed-length signature scheme that echoes the `n`-bit message as its signature and
verifies equality `sig == msg`. -/
def echoSignatureScheme : SignatureScheme where
  keyGen _ := pure ([], [])
  sign _ msg := pure msg
  verify _ msg sig := sig == msg
  keyGen_ppt := by ppt
  sign_ppt := by ppt
  verify_polyTime := by polytime
  verify_sign := by
    intro _ _ _ msg _ sig hsig
    simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hsig
    subst hsig
    exact beq_self_eq_true _

theorem sig_length_le_echoSignatureScheme (n : ℕ) (keys : List Bool × List Bool)
    (_ : keys ∈ (ProbComp.eval (echoSignatureScheme.keyGen n)).support)
    (msg : List Bool) (hmsg : msg.length = n) (sig : List Bool)
    (hsig : sig ∈ (ProbComp.eval (echoSignatureScheme.sign keys.2 msg)).support) :
    sig.length ≤ id n := by
  change sig ∈ (ProbComp.eval (pure msg)).support at hsig
  rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hsig
  subst hsig
  exact hmsg.le

/-- Concrete `2n → n` XOR compression function: split `x` into two `k.length`-bit halves
(normalized via `padOrTake k.length`) and XOR them bitwise. -/
def xorCompress (k x : List Bool) : List Bool :=
  (padOrTake k.length (x.take k.length)).zipWith Bool.xor
    (padOrTake k.length (x.drop k.length))

theorem length_xorCompress (k x : List Bool) : (xorCompress k x).length = k.length := by
  simp [xorCompress]

theorem computableInPolyTime_xorCompress :
    ComputableInPolyTime (fun p : List Bool × List Bool => xorCompress p.1 p.2)
      (encProd encBits encBits) encBits := by
  unfold xorCompress padOrTake
  polytime

theorem computableInPolyTime_mdXor :
    ComputableInPolyTime
      (fun p : List Bool × List Bool => merkleDamgard xorCompress p.1 p.2)
      (encProd encBits encBits) encBits :=
  computableInPolyTime_merkleDamgard computableInPolyTime_xorCompress
    (fun k x _ => length_xorCompress k x)

theorem length_mdXor (s msg : List Bool) :
    (merkleDamgard xorCompress s msg).length = s.length :=
  length_merkleDamgard (fun x _ => length_xorCompress s x)

/-- Concrete `WordSignatureScheme` obtained by applying `HashAndSign.scheme` to
`echoSignatureScheme` and `merkleDamgard xorCompress`. -/
noncomputable def mdEchoWordScheme : WordSignatureScheme :=
  HashAndSign.scheme echoSignatureScheme (merkleDamgard xorCompress)
    computableInPolyTime_mdXor length_mdXor

-- Signing an arbitrary-length message under a packed key `(sk₀, s)` produces a raw 2-bit digest
-- signature with no per-signature hash-key overhead:
example : HashAndSign.sign echoSignatureScheme (merkleDamgard xorCompress)
      (encProd encBits encBits ([], [false, false])) [false, true] =
    pure [false, true] := by
  rw [HashAndSign.sign_encProd]
  rfl

-- Verification accepts the matching signature on `[false, true]` and rejects a modified message:
example : HashAndSign.verify echoSignatureScheme (merkleDamgard xorCompress)
      (encProd encBits encBits ([], [false, false])) [false, true] [false, true] = true := by
  rw [HashAndSign.verify_encProd]
  decide

example : HashAndSign.verify echoSignatureScheme (merkleDamgard xorCompress)
      (encProd encBits encBits ([], [false, false])) [] [false, true] = false := by
  rw [HashAndSign.verify_encProd]
  decide

-- Collision extraction from a forgery log: `[false, false]` and `[]` collide under
-- `merkleDamgard xorCompress [false, false]`, so `collisionOf` extracts `([false, false], [])`.
example : HashAndSign.collisionOf (merkleDamgard xorCompress) [false, false]
      (([false, false], [false, false]), [[false, true], []]) =
    ([false, false], []) := rfl

example : isCollision (merkleDamgard xorCompress) (fun _ _ => true) 2 [false, false]
      (HashAndSign.collisionOf (merkleDamgard xorCompress) [false, false]
        (([false, false], [false, false]), [[false, true], []])).1
      (HashAndSign.collisionOf (merkleDamgard xorCompress) [false, false]
        (([false, false], [false, false]), [[false, true], []])).2 = true :=
  HashAndSign.isCollision_collisionOf_of_isSome (merkleDamgard xorCompress)
    (by decide) (by decide)

/-- Concrete one-query collision forger with identity signature-length bound `bound n = n`. -/
abbrev idCollisionForger : Forger :=
  WordSignatureScheme.fixedPairForger id [] [true]

theorem isOraclePPT_idCollisionForger :
    IsOraclePPT (encProd encBits encBits) idCollisionForger :=
  WordSignatureScheme.isOraclePPT_fixedPairForger .id' [] [true]

-- Plain PPT and OraclePPT certificates for the two reduction adversaries of Theorem 13.4:
example : IsPPT (encProd encBits encBits)
    (HashAndSign.collisionFinder echoSignatureScheme (merkleDamgard xorCompress)
      computableInPolyTime_mdXor length_mdXor idCollisionForger) :=
  HashAndSign.isPPT_collisionFinder echoSignatureScheme (merkleDamgard xorCompress)
    computableInPolyTime_mdXor length_mdXor isOraclePPT_idCollisionForger

example : IsOraclePPT (encProd encBits encBits)
    (HashAndSign.baseForger (merkleDamgard xorCompress) id idCollisionForger) :=
  HashAndSign.isOraclePPT_baseForger (merkleDamgard xorCompress)
    computableInPolyTime_mdXor .id' isOraclePPT_idCollisionForger

-- Pointwise reduction inequality for `mdEchoWordScheme` against `idCollisionForger`:
example (n : ℕ) :
    Game.succProbability (ProbComp.eval (mdEchoWordScheme.eufCmaGame idCollisionForger n)) ≤
      Game.succProbability
        (ProbComp.eval (echoSignatureScheme.eufCmaGame
          (HashAndSign.baseForger (merkleDamgard xorCompress) id idCollisionForger) n)) +
      Game.succProbability
        (ProbComp.eval (collisionGame (merkleDamgard xorCompress) (fun _ _ => true)
          (HashAndSign.collisionFinder echoSignatureScheme (merkleDamgard xorCompress)
            computableInPolyTime_mdXor length_mdXor idCollisionForger) n)) :=
  HashAndSign.succProbability_eufCmaGame_le echoSignatureScheme (merkleDamgard xorCompress)
    computableInPolyTime_mdXor length_mdXor sig_length_le_echoSignatureScheme
    idCollisionForger n

/-- Trivial length-preserving hash family that ignores the message and returns the key `s`. -/
def constHash (s _ : List Bool) : List Bool := s

theorem computableInPolyTime_constHash :
    ComputableInPolyTime (fun p : List Bool × List Bool => constHash p.1 p.2)
      (encProd encBits encBits) encBits :=
  ComputableInPolyTime.fst encBits encBits

theorem length_constHash (s msg : List Bool) : (constHash s msg).length = s.length := rfl

-- Under `constHash`, `idCollisionForger` queries `[]` and forges on `[true]` with probability 1:
example (n : ℕ) :
    Game.succProbability
      (ProbComp.eval
        ((HashAndSign.scheme echoSignatureScheme constHash
            computableInPolyTime_constHash length_constHash).eufCmaGame
          idCollisionForger n)) = 1 :=
  HashAndSign.succProbability_eufCmaGame_fixedCollisionForger echoSignatureScheme constHash
    computableInPolyTime_constHash length_constHash sig_length_le_echoSignatureScheme
    (List.cons_ne_nil true []) (fun _ => rfl) n

/-- Instantiating Construction 13.3 with `constHash` is never `EUFCMA`-secure for any base
`SignatureScheme` `S`. -/
theorem not_eufCMA_constHash (S : SignatureScheme) :
    ¬ (HashAndSign.scheme S constHash computableInPolyTime_constHash length_constHash).EUFCMA :=
  HashAndSign.not_eufCMA_scheme_of_collision S constHash
    computableInPolyTime_constHash length_constHash (m₀ := []) (m₁ := [true])
    (List.cons_ne_nil true []) (fun _ => rfl)

-- Query-budget preservation for `HashAndSign.baseForger` on `idCollisionForger`:
example (n : ℕ) :
    Game.WithinAllQueries n 1
      (HashAndSign.baseForger (merkleDamgard xorCompress) id idCollisionForger) :=
  HashAndSign.withinAllQueries_baseForger (merkleDamgard xorCompress) id
    (HashAndSign.withinAllQueries_fixedPairForger id [] [true] n)

-- `< 1` operating-regime check via `succWithin_eufCmaGame_lt_one_of_add_lt_one`:
example {SigResource ColResource TargetResource : Type}
    (S : SignatureScheme) (H : List Bool → List Bool → List Bool)
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ s msg, (H s msg).length = s.length)
    {bound : ℕ → ℕ}
    (hbound : ∀ n, ∀ keys ∈ (ProbComp.eval (S.keyGen n)).support,
      ∀ msg, msg.length = n →
        ∀ sig ∈ (ProbComp.eval (S.sign keys.2 msg)).support, sig.length ≤ bound n)
    {TargetWithin : ℕ → TargetResource → Forger → Prop}
    {SigWithin : ℕ → SigResource → Forger → Prop}
    {ColWithin : ℕ → ColResource → CollisionFinder → Prop}
    (hSig : Game.SuccWithin (fun F m => ProbComp.eval (S.eufCmaGame F m))
      SigWithin (fun _ _ => (1 / 4 : ℝ≥0)))
    (hCol : Game.SuccWithin
      (fun A m => ProbComp.eval (collisionGame H (fun _ _ => true) A m))
      ColWithin (fun _ _ => (1 / 4 : ℝ≥0)))
    (mapSig : ℕ → TargetResource → SigResource)
    (mapCol : ℕ → TargetResource → ColResource)
    (hmapSig : ∀ n r A, TargetWithin n r A →
      SigWithin n (mapSig n r) (HashAndSign.baseForger H bound A))
    (hmapCol : ∀ n r A, TargetWithin n r A →
      ColWithin n (mapCol n r) (HashAndSign.collisionFinder S H hH hlen A))
    {n : ℕ} {r : TargetResource} {adversary : Forger} (hw : TargetWithin n r adversary) :
    Game.succProbability
      (ProbComp.eval ((HashAndSign.scheme S H hH hlen).eufCmaGame adversary n)) < 1 :=
  HashAndSign.succWithin_eufCmaGame_lt_one_of_add_lt_one S H hH hlen hbound hSig hCol
    mapSig mapCol hmapSig hmapCol hw (by norm_num)

-- Concrete Merkle–Damgård hash-and-sign reduction and finite-control wrapper overhead (`2 ≤ n`):
example {n : ℕ} (hn : 2 ≤ n) :
    Game.succProbability (ProbComp.eval (mdEchoWordScheme.eufCmaGame idCollisionForger n)) ≤
      Game.succProbability
        (ProbComp.eval (echoSignatureScheme.eufCmaGame
          (HashAndSign.baseForger (merkleDamgard xorCompress) id idCollisionForger) n)) +
      Game.succProbability
        (ProbComp.eval (collisionGame xorCompress validCompressionInput
          (merkleDamgardWrapper xorCompress
            (HashAndSign.collisionFinder echoSignatureScheme (merkleDamgard xorCompress)
              computableInPolyTime_mdXor length_mdXor idCollisionForger)) n)) :=
  HashAndSign.succProbability_eufCmaGame_merkleDamgard_le echoSignatureScheme xorCompress
    computableInPolyTime_xorCompress (fun k x _ => length_xorCompress k x)
    sig_length_le_echoSignatureScheme idCollisionForger hn

example :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ (n : ℕ) (B : ControlTime.ControlProfile) (adversary : CollisionFinder),
        WithinCollisionControl encBits n B adversary →
        WithinCollisionControl encBits n
          (ControlTime.wrapControlProfile kGlue sGlue c d B)
          (merkleDamgardWrapper xorCompress adversary) :=
  HashAndSign.exists_withinControlProfile_merkleDamgardWrapper
    computableInPolyTime_xorCompress (fun k x _ => length_xorCompress k x)

-- `1`-query concrete `< 1` refutation under `constHash` (`n = 3`, `ε = 1 / 2 < 1`):
example :
    ¬ Game.SuccWithin
      (fun A m => ProbComp.eval
        ((HashAndSign.scheme echoSignatureScheme constHash
          computableInPolyTime_constHash length_constHash).eufCmaGame A m))
      Game.WithinAllQueries (fun _ _ => (1 / 2 : ℝ≥0)) :=
  HashAndSign.not_succWithin_eufCmaGame_of_collision echoSignatureScheme constHash
    computableInPolyTime_constHash length_constHash 3
    (sig_length_le_echoSignatureScheme 3) 1 (List.cons_ne_nil true []) (fun _ _ => rfl)
    (HashAndSign.withinAllQueries_fixedPairForger id [] [true] 3) (by norm_num)

-- Unconditional `n = 0` refutation (`ε = 1 / 2 < 1`) for `mdEchoWordScheme`:
example :
    ¬ Game.SuccWithin (fun A m => ProbComp.eval (mdEchoWordScheme.eufCmaGame A m))
      Game.WithinAllQueries (fun _ _ => (1 / 2 : ℝ≥0)) :=
  HashAndSign.not_succWithin_eufCmaGame_zero echoSignatureScheme (merkleDamgard xorCompress)
    computableInPolyTime_mdXor length_mdXor (sig_length_le_echoSignatureScheme 0) 1
    (HashAndSign.withinAllQueries_fixedPairForger id [false] [true] 0) (by norm_num)

end CslibFrontierTests.Crypto.HashAndSign
