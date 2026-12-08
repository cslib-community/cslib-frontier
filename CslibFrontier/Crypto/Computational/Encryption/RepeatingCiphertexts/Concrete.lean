/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.Encryption.RepeatingCiphertexts
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.PPT

/-!
# Concrete Query-Bounded Security and Collision Attacks for Repeating Ciphertexts

Query-bounded concrete reduction and deterministic collision attack complementing
`CslibFrontier.Crypto.Computational.Encryption.RepeatingCiphertexts` ([BonehShoup2023], Section 5.8,
Exercise 5.12, printed p. 211):

* **Concrete `Game.WithinQueries` reduction** (`repeatCiphertextGame_withinQueries_of_cpa`):
  `Game.WithinQueries` CPA indistinguishability at advantage bound `ε n q` together with a
  ciphertext length bound `ctBound` yields `Game.SuccWithin` security in `repeatCiphertextGame`
  with error `if 1 ≤ n then 2 * ε n q else 1` (at `n = 0`, `|M| = 1`, so any two `0`-bit queries
  collide trivially with probability `1` while CPA advantage is `0`). Because `Game.WithinQueries`
  constrains only oracle query count (independently of machine description size), this reduction
  is unaffected by runtime-without-size collapse (#5285).
* **Deterministic repeated-ciphertext attack** (`twoZeroRepeatAdversary`,
  `isQueryBounded_twoZeroRepeatAdversary`, `isOraclePPT_twoZeroRepeatAdversary`,
  `succProbability_repeatCiphertextGame_twoZeroRepeatAdversary`,
  `le_advantage_cpaGame_repeatToCPAAdversary_twoZeroRepeat`): any cipher with deterministic
  encryption on `0^n` loses `repeatCiphertextGame` with probability `1` to a 2-query oracle-PPT
  adversary and suffers CPA advantage at least `1 / 2` for `1 ≤ n` against the 2-query wrapper
  `repeatToCPAAdversary ctBound twoZeroRepeatAdversary`.
-/

public section

namespace Cslib.Crypto.SymmetricCipher

open Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

section QueryBoundedReduction

/-- Concrete query-bounded repeated-ciphertext security from `Game.WithinQueries` CPA
indistinguishability ([BonehShoup2023], Exercise 5.12, printed p. 211): for every `n` and query
budget `q`, an adversary making at most `q` encryption queries has collision probability at most
`if 1 ≤ n then 2 * ε n q else 1`. -/
theorem repeatCiphertextGame_withinQueries_of_cpa {α : Type} (E : SymmetricCipher)
    (ctBound : ℕ → ℕ) {ε : ℕ → ℕ → ℝ≥0}
    (hcpa : Game.IndistinguishableWithin
      (fun B n => ProbComp.eval (E.cpaGame B false n))
      (fun B n => ProbComp.eval (E.cpaGame B true n))
      Game.WithinQueries ε)
    (hct : ∀ n, 1 ≤ n → E.CiphertextLengthLE n (ctBound n)) :
    Game.SuccWithin (E.repeatCiphertextGame (α := α)) Game.WithinQueries
      (fun n q => if 1 ≤ n then 2 * ε n q else 1) := by
  intro n q A hq
  dsimp only
  split_ifs with hn
  · have hq' : Game.WithinQueries n q (repeatToCPAAdversary ctBound A) :=
      isQueryBounded_repeatToCPAAdversary ctBound hq
    exact (succProbability_repeatCiphertextGame_le_two_mul_advantage E ctBound A hn
      (hct n hn)).trans (mul_le_mul_of_nonneg_left (hcpa n q _ hq') (by positivity))
  · exact Game.succProbability_le_one _

end QueryBoundedReduction

section DeterministicAttackAndCPAbound

/-- Two-query adaptive adversary for `repeatCiphertextGame` that queries the encryption oracle twice
on the all-zero `n`-bit string `0^n` and outputs `()`. -/
@[expose] def twoZeroRepeatAdversary : ℕ → List Bool → WordOracleComp Unit Unit :=
  fun n _ => do
    let _ ← List.take 0 <$> ProbOracleComp.query ((), List.replicate n false)
    let _ ← List.take 0 <$> ProbOracleComp.query ((), List.replicate n false)
    pure ()

/-- `twoZeroRepeatAdversary n aux` makes at most `2` oracle queries on every input. -/
theorem isQueryBounded_twoZeroRepeatAdversary (n : ℕ) (aux : List Bool) :
    (twoZeroRepeatAdversary n aux).IsQueryBounded 2 := by
  unfold twoZeroRepeatAdversary ProbOracleComp.IsQueryBounded
  refine (OracleComp.IsCostBounded.bind (n := 1) (m := 1)
    ((OracleComp.isCostBounded_map_iff _ _ _).mpr
      (ProbOracleComp.IsQueryBounded.query _)) fun _ => ?_)
  exact OracleComp.IsCostBounded.bind (n := 1) (m := 0)
    ((OracleComp.isCostBounded_map_iff _ _ _).mpr
      (ProbOracleComp.IsQueryBounded.query _)) fun _ =>
      OracleComp.IsCostBounded.pure () 0

/-- `twoZeroRepeatAdversary` is uniformly strict oracle-PPT. -/
theorem isOraclePPT_twoZeroRepeatAdversary :
    IsOraclePPT (encFinEnum Unit) twoZeroRepeatAdversary := by
  unfold twoZeroRepeatAdversary
  ppt

private theorem eval_repeatCiphertextGame_twoZeroRepeatAdversary (E : SymmetricCipher) (n : ℕ)
    (hdet : ∀ k ∈ (ProbComp.eval (E.keyGen n)).support,
      ∃ c, ProbComp.eval (E.encrypt n k (List.replicate n false)) = PMF.pure c) :
    E.repeatCiphertextGame twoZeroRepeatAdversary n = PMF.pure true := by
  simp only [repeatCiphertextGame, twoZeroRepeatAdversary, ProbOracleComp.eval_runState,
    runWith_norm, pmf_norm]
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun k hk => ?_
  obtain ⟨c, hc⟩ := hdet k hk
  simp [ciEncryptionOracle, hc, pmf_norm]

/-- Exact winning probability `1` for `twoZeroRepeatAdversary` on any cipher whose encryption of
`0^n` is deterministic at security parameter `n`. -/
theorem succProbability_repeatCiphertextGame_twoZeroRepeatAdversary (E : SymmetricCipher) (n : ℕ)
    (hdet : ∀ k ∈ (ProbComp.eval (E.keyGen n)).support,
      ∃ c, ProbComp.eval (E.encrypt n k (List.replicate n false)) = PMF.pure c) :
    Game.succProbability (E.repeatCiphertextGame twoZeroRepeatAdversary n) = 1 := by
  rw [eval_repeatCiphertextGame_twoZeroRepeatAdversary E n hdet]
  simp [Game.succProbability]

/-- Quantitative CPA advantage lower bound
`1 / 2 ≤ CPAadv[repeatToCPAAdversary ctBound twoZeroRepeatAdversary, E](n)` whenever `1 ≤ n`,
`ctBound n` bounds ciphertext lengths, and `E.encrypt n k (0^n)` is deterministic for every
supported key. Together with `isQueryBounded_repeatToCPAAdversary` and
`isQueryBounded_twoZeroRepeatAdversary`, this gives concrete 2-query `Game.IndistinguishableWithin`
CPA refutations via `Game.IndistinguishableWithin.not_of_lt`. -/
theorem le_advantage_cpaGame_repeatToCPAAdversary_twoZeroRepeat
    (E : SymmetricCipher) (ctBound : ℕ → ℕ) {n : ℕ}
    (hn : 1 ≤ n) (hct : E.CiphertextLengthLE n (ctBound n))
    (hdet : ∀ k ∈ (ProbComp.eval (E.keyGen n)).support,
      ∃ c, ProbComp.eval (E.encrypt n k (List.replicate n false)) = PMF.pure c) :
    (1 / 2 : ℝ≥0) ≤
      Game.advantage
        (ProbComp.eval
          (E.cpaGame (repeatToCPAAdversary ctBound twoZeroRepeatAdversary) false n))
        (ProbComp.eval
          (E.cpaGame (repeatToCPAAdversary ctBound twoZeroRepeatAdversary) true n)) := by
  have hle := succProbability_repeatCiphertextGame_le_two_mul_advantage
    E ctBound twoZeroRepeatAdversary hn hct
  rw [succProbability_repeatCiphertextGame_twoZeroRepeatAdversary E n hdet] at hle
  apply NNReal.coe_le_coe.mp
  have hcoe := NNReal.coe_le_coe.mpr hle
  push_cast at hcoe ⊢
  linarith

end DeterministicAttackAndCPAbound

end Cslib.Crypto.SymmetricCipher
