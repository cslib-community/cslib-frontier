/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Encryption.RepeatingCiphertexts
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import CslibFrontier.Computability.Probabilistic.Oracle.Time
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.PPT

/-!
# Concrete security and query-bounded attacks for repeating ciphertexts

This module supplies resource-indexed (`Game.IndistinguishableWithin`, `Game.SuccWithin`,
`Game.WithinQueries`, `Game.WithinTimeAndQueries`) reductions, concrete-to-asymptotic lifts, and
an explicit `2`-query repeated-ciphertext attack on deterministic symmetric ciphers complementing
`CslibFrontier.Crypto.Computational.Encryption.RepeatingCiphertexts`.

## Main results

* `Cslib.Crypto.SymmetricCipher.repeatCiphertextGame_succWithin_of_reduction_le`: conditional
  step helper lifting concrete CPA security (`2 * ε`) to `Game.SuccWithin` of
  `E.repeatCiphertextGame` via `repeatToCPAAdversary`.
* `Cslib.Crypto.SymmetricCipher.negligible_repeatCiphertextGame_of_withinQueries`,
  `Cslib.Crypto.SymmetricCipher.negligible_repeatCiphertextGame_of_withinTimeAndQueries`,
  `Cslib.Crypto.SymmetricCipher.indcpa_of_withinTimeAndQueries`: concrete-to-asymptotic lifts
  from `Game.WithinQueries` and `Game.WithinTimeAndQueries` to asymptotic `repeatCiphertextGame`
  security and `INDCPA`.
* `Cslib.Crypto.SymmetricCipher.twoZeroRepeatAdversary`,
  `Cslib.Crypto.SymmetricCipher.isQueryBounded_twoZeroRepeatAdversary`,
  `Cslib.Crypto.SymmetricCipher.succProbability_repeatCiphertextGame_twoZeroRepeatAdversary`,
  `Cslib.Crypto.SymmetricCipher.not_succWithin_repeatCiphertextGame_of_deterministic`,
  `Cslib.Crypto.SymmetricCipher.not_cpaIndistinguishableWithin_of_deterministic`: explicit
  `2`-query oracle-PPT attack winning `repeatCiphertextGame` with probability `1` on any
  deterministic cipher, refuting concrete `Game.SuccWithin` and CPA `Game.IndistinguishableWithin`
  bounds over arbitrary `Within` predicates.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 5.3, Example 5.1 (p. 182) and Section 5.8, Exercise 5.12
  (p. 211).
-/

public section

namespace Cslib.Crypto.SymmetricCipher

open Probability Turing.MultiTapeTM
open scoped NNReal

section StepHelpersAndBridges

/-- Step helper: transfer a concrete `Game.IndistinguishableWithin` bound on `E.cpaGame` to a
concrete `Game.SuccWithin` bound `2 * ε n (mapRes n r)` on `E.repeatCiphertextGame` via
`repeatToCPAAdversary ctBound`. -/
theorem repeatCiphertextGame_succWithin_of_reduction_le {α : Type}
    {SourceResource TargetResource : Type*} (E : SymmetricCipher) (ctBound : ℕ → ℕ)
    {SourceWithin : ℕ → SourceResource → OracleDistinguisher → Prop}
    {TargetWithin : ℕ → TargetResource → (ℕ → List Bool → WordOracleComp Unit α) → Prop}
    {ε : ℕ → SourceResource → ℝ≥0}
    (hcpa : Game.IndistinguishableWithin
      (fun B n => ProbComp.eval (E.cpaGame B false n))
      (fun B n => ProbComp.eval (E.cpaGame B true n))
      SourceWithin ε)
    (mapRes : ℕ → TargetResource → SourceResource)
    (hwithin : ∀ n r A, TargetWithin n r A →
      SourceWithin n (mapRes n r) (repeatToCPAAdversary ctBound A))
    (hn : ∀ n r A, TargetWithin n r A → 1 ≤ n)
    (hct : ∀ n r A, TargetWithin n r A → E.CiphertextLengthLE n (ctBound n)) :
    Game.SuccWithin (E.repeatCiphertextGame (α := α)) TargetWithin
      (fun n r => 2 * ε n (mapRes n r)) := by
  intro n r A hA
  have hle := succProbability_repeatCiphertextGame_le_two_mul_advantage E ctBound A
    (hn n r A hA) (hct n r A hA)
  exact hle.trans (mul_le_mul_of_nonneg_left (hcpa n (mapRes n r) _ (hwithin n r A hA))
    (by positivity))

/-- Any uniform strict oracle-PPT adversary `A` and polynomial-time ciphertext bound `ctBound` yield
polynomially bounded `(T, Q)` schedules placing `repeatToCPAAdversary ctBound A` inside
`Game.WithinTimeAndQueries encBool`. -/
theorem exists_withinTimeAndQueries_repeatToCPAAdversary {α : Type} {encOut : α ↪ List Bool}
    {ctBound : ℕ → ℕ} (hctBound : ComputableInPolyTime ctBound encUnary encUnary)
    {A : ℕ → List Bool → WordOracleComp Unit α} (hA : IsOraclePPT encOut A) :
    ∃ T Q : ℕ → ℕ, PolynomiallyBounded T ∧ PolynomiallyBounded Q ∧
      ∀ n, Game.WithinTimeAndQueries encBool n (T n, Q n) (repeatToCPAAdversary ctBound A) := by
  have hred := isOraclePPT_repeatToCPAAdversary hctBound hA
  obtain ⟨T₀, Q₀, hT₀, hQ₀, hcomp, hqueries⟩ :=
    isOraclePPT_iff_exists_polyBounded_computesOracleInTimeAndQueries.mp hred
  obtain ⟨ct, dt, hlet⟩ := hT₀.exists_le
  obtain ⟨cq, dq, hleq⟩ := hQ₀.exists_le
  let T : ℕ → ℕ := fun n => ct * (n + 1) ^ dt
  let Q : ℕ → ℕ := fun n => cq * (n + 1) ^ dq
  have hT : PolynomiallyBounded T :=
    (PolynomiallyBounded.const ct).mul ((PolynomiallyBounded.id.add (.const 1)).pow dt)
  have hQ : PolynomiallyBounded Q :=
    (PolynomiallyBounded.const cq).mul ((PolynomiallyBounded.id.add (.const 1)).pow dq)
  refine ⟨T, Q, hT, hQ, fun n => ⟨Game.withinOracleTime_iff.mpr ⟨T₀, ?_, hcomp⟩, ?_⟩⟩
  · simpa [T] using hlet (n, 0)
  · exact (hqueries n []).mono (by simpa [Q] using hleq (n, 0))

/-- Concrete `(q, ε)` query-bounded security for `E.repeatCiphertextGame` implies asymptotic
negligible collision probability for every uniform strict `IsOraclePPT encOut` adversary. -/
theorem negligible_repeatCiphertextGame_of_withinQueries {α : Type} {encOut : α ↪ List Bool}
    (E : SymmetricCipher) (ε : ℕ → ℕ → ℝ≥0)
    (hconc : Game.SuccWithin (E.repeatCiphertextGame (α := α)) Game.WithinQueries ε)
    (hneg : ∀ Q : ℕ → ℕ, PolynomiallyBounded Q → Negligible (fun n => ε n (Q n)))
    (A : ℕ → List Bool → WordOracleComp Unit α) (hA : IsOraclePPT encOut A) :
    Negligible fun n => Game.succProbability (E.repeatCiphertextGame A n) := by
  refine (Game.SuccWithin.indistinguishable_pure_false PolynomiallyBounded hconc
    (fun adv hadv => ?_) hneg A hA).congr fun n => by simp
  obtain ⟨Q, _, hpoly, hQ⟩ := hadv.exists_computable_queryBound
  exact ⟨Q, hpoly, fun n => by simpa [Game.WithinQueries] using (hQ n []).1⟩

/-- Concrete `(t, q, ε)` security for `E.repeatCiphertextGame` against `Game.WithinTimeAndQueries`
implies asymptotic negligible collision probability for every uniform strict `IsOraclePPT encOut`
adversary. -/
theorem negligible_repeatCiphertextGame_of_withinTimeAndQueries {α : Type}
    {encOut : α ↪ List Bool} (E : SymmetricCipher) (ε : ℕ → ℕ × ℕ → ℝ≥0)
    (hconc : Game.SuccWithin (E.repeatCiphertextGame (α := α))
      (Game.WithinTimeAndQueries encOut) ε)
    (hneg : ∀ T Q : ℕ → ℕ, PolynomiallyBounded T → PolynomiallyBounded Q →
      Negligible (fun n => ε n (T n, Q n)))
    (A : ℕ → List Bool → WordOracleComp Unit α) (hA : IsOraclePPT encOut A) :
    Negligible fun n => Game.succProbability (E.repeatCiphertextGame A n) := by
  rw [← Game.indistinguishableWithin_pure_false_iff] at hconc
  have hind := Game.Indistinguishable.of_timeAndQueryBounded ε hconc hneg
  exact (hind A hA).congr fun n => by simp

/-- Concrete `(t, q, ε)` CPA security against `Game.WithinTimeAndQueries encBool` adversaries
implies asymptotic `E.INDCPA` security. -/
theorem indcpa_of_withinTimeAndQueries (E : SymmetricCipher) (ε : ℕ → ℕ × ℕ → ℝ≥0)
    (hcpa : Game.IndistinguishableWithin
      (fun B n => ProbComp.eval (E.cpaGame B false n))
      (fun B n => ProbComp.eval (E.cpaGame B true n))
      (Game.WithinTimeAndQueries encBool) ε)
    (hneg : ∀ T Q : ℕ → ℕ, PolynomiallyBounded T → PolynomiallyBounded Q →
      Negligible (fun n => ε n (T n, Q n))) :
    E.INDCPA :=
  Game.Indistinguishable.of_timeAndQueryBounded ε hcpa hneg

/-- Concrete `(t, q, ε)` CPA security against `Game.WithinTimeAndQueries encBool` implies
asymptotic repeated-ciphertext security via `INDCPA.negligible_repeatCiphertextGame`. -/
theorem negligible_repeatCiphertextGame_of_cpaWithinTimeAndQueries {α : Type}
    {encOut : α ↪ List Bool} (E : SymmetricCipher) (ε : ℕ → ℕ × ℕ → ℝ≥0)
    (hcpa : Game.IndistinguishableWithin
      (fun B n => ProbComp.eval (E.cpaGame B false n))
      (fun B n => ProbComp.eval (E.cpaGame B true n))
      (Game.WithinTimeAndQueries encBool) ε)
    (hneg : ∀ T Q : ℕ → ℕ, PolynomiallyBounded T → PolynomiallyBounded Q →
      Negligible (fun n => ε n (T n, Q n)))
    (A : ℕ → List Bool → WordOracleComp Unit α) (hA : IsOraclePPT encOut A) :
    Negligible fun n => Game.succProbability (E.repeatCiphertextGame A n) :=
  (indcpa_of_withinTimeAndQueries E ε hcpa hneg).negligible_repeatCiphertextGame A hA

end StepHelpersAndBridges

section DeterministicAttackAndRefutations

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

/-- `twoZeroRepeatAdversary` satisfies `Game.WithinQueries n q` for every `2 ≤ q`. -/
theorem withinQueries_twoZeroRepeatAdversary (n : ℕ) {q : ℕ} (hq : 2 ≤ q) :
    Game.WithinQueries n q twoZeroRepeatAdversary :=
  (isQueryBounded_twoZeroRepeatAdversary n []).mono hq

/-- `twoZeroRepeatAdversary` is uniformly strict oracle-PPT. -/
theorem isOraclePPT_twoZeroRepeatAdversary :
    IsOraclePPT (encFinEnum Unit) twoZeroRepeatAdversary := by
  unfold twoZeroRepeatAdversary
  ppt

/-- Explicit concrete `(t, 2)` realization of `twoZeroRepeatAdversary` under
`Game.WithinTimeAndQueries`. -/
theorem exists_withinTimeAndQueries_twoZeroRepeatAdversary :
    ∃ T : ℕ → ℕ, PolynomiallyBounded T ∧
      ∀ n, Game.WithinTimeAndQueries (encFinEnum Unit) n (T n, 2) twoZeroRepeatAdversary := by
  obtain ⟨T₀, _, hT₀, _, hcomp, _⟩ :=
    isOraclePPT_iff_exists_polyBounded_computesOracleInTimeAndQueries.mp
      isOraclePPT_twoZeroRepeatAdversary
  obtain ⟨ct, dt, hlet⟩ := hT₀.exists_le
  let T : ℕ → ℕ := fun n => ct * (n + 1) ^ dt
  have hT : PolynomiallyBounded T :=
    (PolynomiallyBounded.const ct).mul ((PolynomiallyBounded.id.add (.const 1)).pow dt)
  refine ⟨T, hT, fun n => ⟨Game.withinOracleTime_iff.mpr ⟨T₀, ?_, hcomp⟩, ?_⟩⟩
  · simpa [T] using hlet (n, 0)
  · exact isQueryBounded_twoZeroRepeatAdversary n []

/-- Whenever `E.encrypt n k (0^n)` is a point mass for every key `k` in `support (E.keyGen n)`,
`twoZeroRepeatAdversary` induces a ciphertext collision in `repeatCiphertextGame` with exact
probability `1`. -/
theorem eval_repeatCiphertextGame_twoZeroRepeatAdversary (E : SymmetricCipher) (n : ℕ)
    (hdet : ∀ k ∈ (ProbComp.eval (E.keyGen n)).support,
      ∃ c, ProbComp.eval (E.encrypt n k (List.replicate n false)) = PMF.pure c) :
    E.repeatCiphertextGame twoZeroRepeatAdversary n = PMF.pure true := by
  simp only [repeatCiphertextGame, twoZeroRepeatAdversary, ProbOracleComp.eval_runState,
    runWith_norm, pmf_norm]
  refine PMF.bind_eq_pure_of_forall_mem_support fun k hk => ?_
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

/-- **Concrete `Game.SuccWithin` refutation**: for ANY resource predicate `Within` admitting
`twoZeroRepeatAdversary` at `(n, r)` with `ε n r < 1`, if `E.encrypt n k (0^n)` is deterministic,
then `E.repeatCiphertextGame` violates `Game.SuccWithin`. -/
theorem not_succWithin_repeatCiphertextGame_of_deterministic
    {Resource : Type*} (E : SymmetricCipher)
    (Within : ℕ → Resource → (ℕ → List Bool → WordOracleComp Unit Unit) → Prop)
    (ε : ℕ → Resource → ℝ≥0) {n : ℕ} (r : Resource)
    (hdet : ∀ k ∈ (ProbComp.eval (E.keyGen n)).support,
      ∃ c, ProbComp.eval (E.encrypt n k (List.replicate n false)) = PMF.pure c)
    (hA : Within n r twoZeroRepeatAdversary) (hlt : ε n r < 1) :
    ¬ Game.SuccWithin (E.repeatCiphertextGame (α := Unit)) Within ε := by
  intro hsucc
  have hle := hsucc n r twoZeroRepeatAdversary hA
  rw [succProbability_repeatCiphertextGame_twoZeroRepeatAdversary E n hdet] at hle
  exact not_lt_of_ge hle hlt

/-- **Concrete CPA refutation for deterministic ciphers**: at any parameter `1 ≤ n` where
`ctBound n` bounds ciphertext lengths on `n`-bit messages and `E.encrypt n k (0^n)` is
deterministic, if `Within n r` admits `detCPAAdversary ctBound` with `ε n r < 1`, then
`E.cpaGame` violates `Game.IndistinguishableWithin`. -/
theorem not_cpaIndistinguishableWithin_of_deterministic
    {Resource : Type*} (E : SymmetricCipher) (ctBound : ℕ → ℕ)
    (Within : ℕ → Resource → OracleDistinguisher → Prop)
    (ε : ℕ → Resource → ℝ≥0) {n : ℕ} (hn : 1 ≤ n) (r : Resource)
    (hctLen : E.CiphertextLengthLE n (ctBound n))
    (hdet : ∀ k ∈ (ProbComp.eval (E.keyGen n)).support,
      ∃ c, ProbComp.eval (E.encrypt n k (List.replicate n false)) = PMF.pure c)
    (hB : Within n r (detCPAAdversary ctBound)) (hlt : ε n r < 1) :
    ¬ Game.IndistinguishableWithin
      (fun B m => ProbComp.eval (E.cpaGame B false m))
      (fun B m => ProbComp.eval (E.cpaGame B true m)) Within ε := by
  intro hcpa
  have hle := hcpa n r _ hB
  rw [advantage_cpaGame_detCPAAdversary E ctBound hn hctLen hdet] at hle
  exact not_lt_of_ge hle hlt

end DeterministicAttackAndRefutations

end Cslib.Crypto.SymmetricCipher
