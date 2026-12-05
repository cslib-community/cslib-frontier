/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

import CslibFrontier.Crypto.Protocols.Cipher.FeistelNetworks.Concrete

/-!
# Concrete test fixtures for Feistel/Luby–Rackoff networks

Non-trivial finite instantiations (with zero `False` or refutable premises and zero exported test
definitions) exercising `CslibFrontier.Crypto.Protocols.Cipher.FeistelNetworks.Concrete` over
`BitString 4`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcreteFeistel

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.LubyRackoff
open scoped NNReal

private theorem card_bitString4 : Fintype.card (BitString 4) = 16 := by
  simp [BitString]

/-- Concrete 3-round random-round Luby–Rackoff bound on `BitString 4` for arbitrary query counts
`q`. -/
private theorem feistel3_bitString4_concrete :
    Game.IndistinguishableWithin
      (fun prog _ => feistel3RandomRoundsGame (G := BitString 4) prog)
      (fun prog _ => idealPermGame (G := BitString 4) prog)
      (fun _ (q : ℕ) prog => OracleComp.IsQueryBounded prog q)
      (fun _ q => 2 * ((q.choose 2 : ℝ≥0)) * (16 : ℝ≥0)⁻¹ +
        (q.choose 2 : ℝ≥0) * ((16 : ℝ≥0)⁻¹) ^ 2) := by
  simpa only [card_bitString4, Nat.cast_ofNat] using
    feistel3RandomRounds_idealPerm_indistinguishableWithin (G := BitString 4)
      (Within := fun _ (q : ℕ) prog => OracleComp.IsQueryBounded prog q) (fun _ q => q)
      (fun _ _ _ hq => hq)

/-- Concrete 4-round strong random-round Luby–Rackoff bound on `BitString 4`. -/
private theorem feistel4_bitString4_concrete :
    Game.IndistinguishableWithin
      (fun prog _ => feistel4StrongRandomRoundsGame (G := BitString 4) prog)
      (fun prog _ => idealStrongGame (G := BitString 4) prog)
      (fun _ (q : ℕ) prog => OracleComp.IsQueryBounded prog q)
      (fun _ q => 2 * ((q.choose 2 : ℝ≥0)) * (16 : ℝ≥0)⁻¹ +
        2 * (q.choose 2 : ℝ≥0) * ((16 : ℝ≥0)⁻¹) ^ 2) := by
  simpa only [card_bitString4, Nat.cast_ofNat] using
    feistel4StrongRandomRounds_idealStrong_indistinguishableWithin (G := BitString 4)
      (Within := fun _ (q : ℕ) prog => OracleComp.IsQueryBounded prog q) (fun _ q => q)
      (fun _ _ _ hq => hq)

/-- Concrete 1-round, 2-round, 3-round repeated-key CPA, 3-round CCA, and exact `= 1` period-2
zero-round-function Feistel (`2` vs `1` rounds) refutations on `BitString 4`. -/
private theorem feistel_bitString4_sharpness_suite :
    (¬ Game.IndistinguishableWithin
      (fun prog _ => OracleComp.interpret
        (fun p => PMF.pure (feistelRoundEquiv (0 : BitString 4 → BitString 4) p)) prog)
      (fun prog _ => idealPermGame prog)
      (fun _ (q : ℕ) prog => OracleComp.IsQueryBounded prog q)
      (fun _ _ => (2 : ℝ≥0)⁻¹)) ∧
    (¬ Game.IndistinguishableWithin
      (fun prog _ => OracleComp.interpret
        (fun p => PMF.pure (feistelNetwork [0, (0 : BitString 4 → BitString 4)] p)) prog)
      (fun prog _ => idealPermGame prog)
      (fun _ (q : ℕ) prog => OracleComp.IsQueryBounded prog q)
      (fun _ _ => (2 : ℝ≥0)⁻¹)) ∧
    (¬ Game.IndistinguishableWithin
      (fun prog _ => OracleComp.interpret (fun p => PMF.pure (feistel3 (id : BitString 4 → _)
        id id p)) prog)
      (fun prog _ => idealPermGame prog)
      (fun _ (q : ℕ) prog => OracleComp.IsQueryBounded prog q)
      (fun _ _ => (2 : ℝ≥0)⁻¹)) ∧
    (¬ Game.IndistinguishableWithin
      (fun prog _ => OracleComp.interpret
        (feistelStrongOracle (feistel3 (0 : BitString 4 → _) 0 0)) prog)
      (fun prog _ => idealStrongGame prog)
      (fun _ (q : ℕ) prog => OracleComp.IsQueryBounded prog q)
      (fun _ _ => (2 : ℝ≥0)⁻¹)) ∧
    (¬ Game.IndistinguishableWithin
      (fun prog _ => OracleComp.interpret
        (fun p => PMF.pure (feistelNetwork (List.replicate 2 (0 : BitString 4 → BitString 4)) p))
        prog)
      (fun prog _ => OracleComp.interpret
        (fun p => PMF.pure (feistelNetwork (List.replicate 1 (0 : BitString 4 → BitString 4)) p))
        prog)
      (fun _ (q : ℕ) prog => OracleComp.IsQueryBounded prog q)
      (fun _ _ => (2 : ℝ≥0)⁻¹)) := by
  let l₀ : BitString 4 := 0
  let l₁ : BitString 4 := fun _ => true
  have hne : l₀ ≠ l₁ := fun h => by
    have := congrFun h 0
    simp [l₀, l₁] at this
  have hneg : ∀ a : BitString 4, -a = a := fun a => by
    ext i; simp [Neg.neg]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact not_feistel1_idealPerm_indistinguishableWithin 0 l₀ l₀ 0 1
      (isQueryBounded_feistel1CPAAttack l₀ l₀) (by rw [card_bitString4]; norm_num)
  · exact not_feistel2_idealPerm_indistinguishableWithin 0 0 l₀ hne 0 2
      (isQueryBounded_feistel2CPAAttack l₀ l₁ l₀) (by rw [card_bitString4]; norm_num)
  · exact not_feistel3RepeatedKey_idealPerm_indistinguishableWithin hneg id l₀ 0 2
      (isQueryBounded_feistel3RepeatedKeyCPAAttack l₀) (by rw [card_bitString4]; norm_num)
  · exact not_feistel3_idealStrong_indistinguishableWithin 0 0 0 l₀ hne 0 3
      (isQueryBounded_feistel3CCAAttack l₀ l₁ l₀) (by rw [card_bitString4]; norm_num)
  · exact not_feistelZeroPeriod_indistinguishableWithin (by decide : 2 % 2 = 0)
      (by decide : 1 % 2 = 1) hne 0 1 (isQueryBounded_feistel1CPAAttack l₀ l₁) (by norm_num)

end CslibFrontierTests.Crypto.ConcreteFeistel
