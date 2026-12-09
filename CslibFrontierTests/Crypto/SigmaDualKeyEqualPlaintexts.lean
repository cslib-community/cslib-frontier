/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.SigmaProtocol.DualKeyEqualPlaintexts
import Mathlib.Tactic.NormNum

/-!
# Checked witnesses for the two-key equal-plaintexts Sigma protocol

Over `G = ZMod 5` (`g = 1`): a positive instance (keys `2, 3`, message `4`, exponents `1, 2`)
whose honest transcripts are accepted, a negative instance with no witness, and the Fiat–Shamir
zero-knowledge and soundness bounds evaluated at concrete parameters, where both are below `1`.
-/

set_option linter.privateModule false

open Cslib Cslib.Crypto Cslib.Crypto.Protocols Cslib.Crypto.Protocols.SigmaProtocol

instance : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

/-- Positive instance: honest encryptions of `4` under keys `2` and `3` satisfy the relation and
every honest transcript is accepted. -/
example :
    let y : DualKeyEqualPlaintextsStatement (ZMod 5) :=
      ⟨2, 3, ElGamal.encrypt (q := 5) (1 : ZMod 5) 2 4 (1 : ZMod 5),
        ElGamal.encrypt (q := 5) (1 : ZMod 5) 3 4 2⟩
    dualKeyEqualPlaintextsRel (1 : ZMod 5) ((1, 2) : ZMod 5 × ZMod 5) y ∧
      ∀ c : ZMod 5, ∀ tz ∈
        ((dualKeyEqualPlaintexts (Function.Embedding.refl (ZMod 5)) (1 : ZMod 5)).transcript
          (1, 2) y c).support,
        (dualKeyEqualPlaintexts (Function.Embedding.refl (ZMod 5)) (1 : ZMod 5)).Accepts
          y tz.1 c tz.2 := by
  intro y
  have hrel := dualKeyEqualPlaintextsRel_encrypt (1 : ZMod 5) 2 3 4 (1 : ZMod 5) 2
  exact ⟨hrel, fun c tz htz => dualKeyEqualPlaintexts_complete _ _ hrel c tz htz⟩

/-- Negative instance: encryptions of different messages (`4` under key `2`, `0` under key `3`)
have no witness. -/
example :
    ¬ ∃ w : ZMod 5 × ZMod 5, dualKeyEqualPlaintextsRel (1 : ZMod 5) w
      ⟨2, 3, ElGamal.encrypt (q := 5) (1 : ZMod 5) 2 4 (1 : ZMod 5),
        ElGamal.encrypt (q := 5) (1 : ZMod 5) 3 0 2⟩ := by
  rintro ⟨⟨r₀, r₁⟩, h0, h1, hdiff⟩
  simp only [ElGamal.encrypt, smul_eq_mul, mul_one] at h0 h1 hdiff
  subst h0 h1
  revert hdiff
  decide

/-- The zero-knowledge bound is nontrivial at `q = 5`, `Qp = Qro = 1`: advantage `≤ 2 / 25 < 1`. -/
example {D : OracleComp (NIZKDistinguisherSpec (ZMod 5 × ZMod 5)
      (DualKeyEqualPlaintextsStatement (ZMod 5)) (ZMod 5 × ZMod 5 × ZMod 5) (ZMod 5)
      (ZMod 5 × ZMod 5)) Bool}
    (hD : NIZKCallBounded D 1 1) :
    (Game.advantage
      (fiatShamirNIZKRealGame (dualKeyEqualPlaintexts (Function.Embedding.refl (ZMod 5)) 1)
        (fun w y => decide (dualKeyEqualPlaintextsRel (1 : ZMod 5) w y)) D)
      (fiatShamirNIZKSimGame
        (linearSimulate (dualKeyEqualPlaintextsPsi (1 : ZMod 5)) dualKeyEqualPlaintextsTarget
          (Function.Embedding.refl (ZMod 5)))
        (fun w y => decide (dualKeyEqualPlaintextsRel (1 : ZMod 5) w y)) D) : ℝ) < 1 := by
  refine (dualKeyEqualPlaintexts_advantage_fiatShamirNIZKRealGame_simGame_le
    (fun a b h => by simpa using h) hD).trans_lt ?_
  norm_num

/-- The soundness bound is nontrivial at `|C| = 5`, `Qro = 1`: on the negative instance above,
every prover with at most one random-oracle query is accepted with probability `≤ 2 / 5 < 1`. -/
example (A : NIZKProver (DualKeyEqualPlaintextsStatement (ZMod 5)) (ZMod 5 × ZMod 5 × ZMod 5)
      (ZMod 5) (ZMod 5 × ZMod 5))
    (hQro : ∀ s, OracleComp.IsQueryBounded (A.prove
      ⟨2, 3, ElGamal.encrypt (q := 5) (1 : ZMod 5) 2 4 (1 : ZMod 5),
        ElGamal.encrypt (q := 5) (1 : ZMod 5) 3 0 2⟩ s)
      1) :
    (Game.succProbability (fiatShamirNIZKPokGame
      (dualKeyEqualPlaintexts (Function.Embedding.refl (ZMod 5)) (1 : ZMod 5)) A
      ⟨2, 3, ElGamal.encrypt (q := 5) (1 : ZMod 5) 2 4 (1 : ZMod 5),
        ElGamal.encrypt (q := 5) (1 : ZMod 5) 3 0 2⟩) :
      ℝ) < 1 := by
  have hy : ¬ ∃ (m : ZMod 5) (r₀ r₁ : ZMod 5),
      ElGamal.encrypt (q := 5) (1 : ZMod 5) 2 4 (1 : ZMod 5) =
          ElGamal.encrypt (q := 5) (1 : ZMod 5) 2 m r₀ ∧
        ElGamal.encrypt (q := 5) (1 : ZMod 5) 3 0 2 =
          ElGamal.encrypt (q := 5) (1 : ZMod 5) 3 m r₁ := by
    rintro ⟨m, r₀, r₁, h0, h1⟩
    simp only [ElGamal.encrypt, smul_eq_mul, mul_one, Prod.mk.injEq] at h0 h1
    obtain ⟨rfl, h0⟩ := h0
    obtain ⟨rfl, h1⟩ := h1
    revert h0 h1
    decide +revert
  refine (dualKeyEqualPlaintexts_fiatShamirNIZK_soundness_le hy A hQro).trans_lt ?_
  simp only [ZMod.card]
  norm_num
