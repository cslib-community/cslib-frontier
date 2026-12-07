/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.KeyDerivation.RandomOracle.Computational
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Probabilistic.Fold
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformBound
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Probability.Product

/-!
# Concrete query-bounded RO-KDF bounds and candidate-scan sharpness attacks

This module packages the random-oracle key-derivation inequalities of
`CslibFrontier/Crypto/Computational/KeyDerivation/RandomOracle.lean` into query-only
`Game.IndistinguishableWithin` and `Game.SuccWithin` bounds, paired with an explicit `q`-query
uniform strict oracle-PPT distinguishing attack demonstrating sharpness of the `q`-query guessing
factor.

## Scope and model boundaries

* **Query-only concrete upper bounds.** `indistinguishableWithin_ro_of_listGuess`,
  `indistinguishableWithin_ro_of_guess`, `indistinguishableWithin_wordRO_of_listGuess`, and
  `indistinguishableWithin_wordRO_of_guess` use purely query-bounded predicates
  (`WithinROQueries`, `WithinWordROQueries`, `WithinListGuessLength`) wrapping
  `roAdvantage_le_listGuessAdvantage` and `roAdvantage_le_mul_guessAdvantage` without sampler or
  index-modulus slack. Do not place asymptotic `IsPPT`/`IsOraclePPT` inside pointwise `Within`
  (#5285); for asymptotic computational Theorem 8.10 over encoded families, use
  `SecretGuessHard.negligible_roAdvantage` in
  `CslibFrontier/Crypto/Computational/KeyDerivation/RandomOracle/Computational.lean`.
* **Matching `q`-query PPT sharpness attack.** `candScanWordDistinguisher` queries up to `q`
  candidate secret words (potentially adapted to leaked side information) and checks whether any
  oracle reply matches the challenge key. When computable in polynomial time
  (`isPPT_candScanWordDistinguisher`), it simultaneously witnesses uniform strict oracle-PPT
  admissibility and a `q`-query budget, achieving advantage at least
  `Pr[s ∈ candidates] * (1 - q / |T|)` (`roAdvantage_toRODistinguisher_candScan_ge`) and
  `(q / 2 ^ m) * (1 - q / 2 ^ outLen)` on prefix-leaked BitStrings
  (`roAdvantage_bitStringSuffix_candScan_ge`).

## Main definitions

* `Cslib.Crypto.KeyDerivation.WithinROQueries`,
  `Cslib.Crypto.KeyDerivation.WithinWordROQueries`,
  `Cslib.Crypto.KeyDerivation.WithinListGuessLength`: query-budget and output-length predicates
  for random-oracle KDF distinguishers and list guessers.
* `Cslib.Crypto.KeyDerivation.candScanWordDistinguisher`,
  `Cslib.Crypto.KeyDerivation.bitStringSuffixWordCandidates`: explicit `q`-query word-oracle
  scanning attack and its fixed-width prefix-leaked BitString candidate words.

## Main results

* `Cslib.Crypto.KeyDerivation.isQueryBounded_toRODistinguisher`,
  `Cslib.Crypto.KeyDerivation.indistinguishableWithin_ro_of_listGuess`,
  `Cslib.Crypto.KeyDerivation.indistinguishableWithin_ro_of_guess`,
  `Cslib.Crypto.KeyDerivation.indistinguishableWithin_wordRO_of_listGuess`,
  `Cslib.Crypto.KeyDerivation.indistinguishableWithin_wordRO_of_guess`,
  `Cslib.Crypto.KeyDerivation.indistinguishableWithin_bitStringWordRO_of_guess`: slack-free
  query-bounded `Game.IndistinguishableWithin` bounds for typed and word-oracle RO-KDF
  distinguishers.
* `Cslib.Crypto.KeyDerivation.isQueryBounded_candScanWordDistinguisher`,
  `Cslib.Crypto.KeyDerivation.isPPT_candScanWordDistinguisher`,
  `Cslib.Crypto.KeyDerivation.roAdvantage_toRODistinguisher_candScan_ge`: query bound, uniform
  strict oracle-PPT certificate, and concrete advantage lower bound for
  `candScanWordDistinguisher`.
* `Cslib.Crypto.KeyDerivation.isQueryBounded_bitStringSuffix_candScan`,
  `Cslib.Crypto.KeyDerivation.isPPT_bitStringSuffix_candScan`,
  `Cslib.Crypto.KeyDerivation.roAdvantage_bitStringSuffix_candScan_ge`: certified `q`-query
  prefix-leaked BitString sharpness witness matching the `q / 2 ^ m` guessing bound.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 8.10.2 (Theorem 8.10, pp. 331–332).
-/

public section

open Cslib Probability Cslib.Crypto Turing.MultiTapeTM
open Cslib.Probability.PMF (uniformOfFintype)
open scoped ENNReal NNReal

namespace Cslib.Crypto.KeyDerivation

/-! ### 1. Query-only resource predicates and concrete KDF bounds -/

section ConcreteBounds

/-- Query-budget predicate for typed `RODistinguisher` families: at parameter `n`, every query
input `(x, t)` makes at most `q` random-oracle queries. -/
@[expose] def WithinROQueries {X S T : ℕ → Type}
    (n q : ℕ) (D : ∀ m, RODistinguisher (X m) (S m) (T m)) : Prop :=
  (D n).IsOracleQueryBounded q

/-- Query-budget predicate for word-oracle distinguishers: at parameter `n`, `D n x (encT n t)`
makes at most `q` oracle queries for every input `x : X n` and digest `t : T n`. -/
@[expose] def WithinWordROQueries {X T : ℕ → Type} (encT : ∀ n, T n ↪ List Bool)
    (n q : ℕ) (D : WordRODistinguisher X) : Prop :=
  ∀ x t, (D n x (encT n t)).IsQueryBounded q

/-- List-length resource predicate for `ListGuessFamilyAdversary`: every candidate list output at
parameter `n` has length at most `q`. -/
@[expose] def WithinListGuessLength {X S : ℕ → Type}
    (n q : ℕ) (B : ListGuessFamilyAdversary X S) : Prop :=
  ∀ x l, l ∈ (ProbComp.eval (B n x)).support → l.length ≤ q

/-- `toRODistinguisher decS encT D n` inherits `D`'s `q`-query bound under `WithinWordROQueries`,
as valid queries simulate to one typed query and malformed queries simulate to zero queries. -/
theorem isQueryBounded_toRODistinguisher {X S T : ℕ → Type}
    (decS : ∀ n, List Bool → Option (S n)) (encT : ∀ n, T n ↪ List Bool)
    {D : WordRODistinguisher X} {n q : ℕ} (hQ : WithinWordROQueries encT n q D) :
    WithinROQueries n q (toRODistinguisher decS encT D) := by
  intro x t
  refine ProbOracleComp.IsQueryBounded.simulate (fun req => ?_) (hQ x t)
  cases decS n req.2
  · exact (OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le 1)
  · simpa [ProbOracleComp.IsQueryBounded] using ProbOracleComp.IsQueryBounded.query _

/-- **Query-bounded list-guessing RO-KDF bound** ([BonehShoup2023], Theorem 8.10, §8.10.2,
pp. 331–332): lifts `roAdvantage_le_listGuessAdvantage` into a slack-free
`Game.IndistinguishableWithin` bound over `WithinROQueries`. -/
theorem indistinguishableWithin_ro_of_listGuess {X S T : ℕ → Type}
    [∀ n, Fintype (S n)] [∀ n, DecidableEq (S n)] [∀ n, Fintype (T n)] [∀ n, Nonempty (T n)]
    (sample : ∀ n, PMF (S n)) (info : ∀ n, S n → X n)
    {εList : ℕ → ℕ → ℝ≥0}
    (hList : Game.SuccWithin
      (fun (B : ListGuessFamilyAdversary X S) n => listGuessOutput (sample n) (info n) (B n))
      WithinListGuessLength εList) :
    Game.IndistinguishableWithin
      (fun (D : ∀ m, RODistinguisher (X m) (S m) (T m)) n =>
        roRealOutput (sample n) (info n) (D n))
      (fun (D : ∀ m, RODistinguisher (X m) (S m) (T m)) n =>
        roIdealOutput (sample n) (info n) (D n))
      WithinROQueries εList := by
  intro n q D hQ
  exact (roAdvantage_le_listGuessAdvantage (sample n) (info n) (D n)).trans
    (hList n q (fun m => roToListGuess (D m))
      (fun x _ hl => length_le_of_mem_support_roToListGuess hQ x hl))

/-- **Query-bounded singleton-guessing RO-KDF bound** ([BonehShoup2023], Theorem 8.10, §8.10.2,
pp. 331–332): lifts `roAdvantage_le_mul_guessAdvantage` into the slack-free
`Game.IndistinguishableWithin` bound `q * εGuess n ()` over `WithinROQueries` from statistical
guessing hardness against arbitrary guessers. -/
theorem indistinguishableWithin_ro_of_guess {X S T : ℕ → Type}
    [∀ n, Fintype (S n)] [∀ n, DecidableEq (S n)] [∀ n, Nonempty (S n)]
    [∀ n, Fintype (T n)] [∀ n, Nonempty (T n)]
    (sample : ∀ n, PMF (S n)) (info : ∀ n, S n → X n)
    {εGuess : ℕ → Unit → ℝ≥0}
    (hGuess : Game.SuccWithin
      (fun (A : GuessFamilyAdversary X S) n => guessOutput (sample n) (info n) (A n))
      (fun _ (_ : Unit) _ => True) εGuess) :
    Game.IndistinguishableWithin
      (fun (D : ∀ m, RODistinguisher (X m) (S m) (T m)) n =>
        roRealOutput (sample n) (info n) (D n))
      (fun (D : ∀ m, RODistinguisher (X m) (S m) (T m)) n =>
        roIdealOutput (sample n) (info n) (D n))
      WithinROQueries (fun n q => q * εGuess n ()) := by
  intro n q D hQ
  exact (roAdvantage_le_mul_guessAdvantage (sample n) (info n) hQ).trans
    (mul_le_mul_of_nonneg_left (hGuess n () (fun m => roToGuess q (D m)) trivial) zero_le)

/-- **Query-bounded list-guessing word-oracle RO-KDF bound** ([BonehShoup2023], Theorem 8.10):
specializes `indistinguishableWithin_ro_of_listGuess` to `toRODistinguisher decS encT` over
`WithinWordROQueries encT`. -/
theorem indistinguishableWithin_wordRO_of_listGuess {X S T : ℕ → Type}
    [∀ n, Fintype (S n)] [∀ n, DecidableEq (S n)] [∀ n, Fintype (T n)] [∀ n, Nonempty (T n)]
    (decS : ∀ n, List Bool → Option (S n)) (encT : ∀ n, T n ↪ List Bool)
    (sample : ∀ n, PMF (S n)) (info : ∀ n, S n → X n)
    {εList : ℕ → ℕ → ℝ≥0}
    (hList : Game.SuccWithin
      (fun (B : ListGuessFamilyAdversary X S) n => listGuessOutput (sample n) (info n) (B n))
      WithinListGuessLength εList) :
    Game.IndistinguishableWithin
      (fun (D : WordRODistinguisher X) n =>
        roRealOutput (sample n) (info n) (toRODistinguisher decS encT D n))
      (fun (D : WordRODistinguisher X) n =>
        roIdealOutput (sample n) (info n) (toRODistinguisher decS encT D n))
      (WithinWordROQueries encT) εList :=
  fun n q _ hQ =>
    indistinguishableWithin_ro_of_listGuess sample info hList n q _
      (isQueryBounded_toRODistinguisher decS encT hQ)

/-- **Query-bounded singleton-guessing word-oracle RO-KDF bound** ([BonehShoup2023], Theorem 8.10):
specializes `indistinguishableWithin_ro_of_guess` to `toRODistinguisher decS encT` over
`WithinWordROQueries encT`, yielding the slack-free bound `q * εGuess n ()`. -/
theorem indistinguishableWithin_wordRO_of_guess {X S T : ℕ → Type}
    [∀ n, Fintype (S n)] [∀ n, DecidableEq (S n)] [∀ n, Nonempty (S n)]
    [∀ n, Fintype (T n)] [∀ n, Nonempty (T n)]
    (decS : ∀ n, List Bool → Option (S n)) (encT : ∀ n, T n ↪ List Bool)
    (sample : ∀ n, PMF (S n)) (info : ∀ n, S n → X n)
    {εGuess : ℕ → Unit → ℝ≥0}
    (hGuess : Game.SuccWithin
      (fun (A : GuessFamilyAdversary X S) n => guessOutput (sample n) (info n) (A n))
      (fun _ (_ : Unit) _ => True) εGuess) :
    Game.IndistinguishableWithin
      (fun (D : WordRODistinguisher X) n =>
        roRealOutput (sample n) (info n) (toRODistinguisher decS encT D n))
      (fun (D : WordRODistinguisher X) n =>
        roIdealOutput (sample n) (info n) (toRODistinguisher decS encT D n))
      (WithinWordROQueries encT) (fun n q => q * εGuess n ()) :=
  fun n q _ hQ =>
    indistinguishableWithin_ro_of_guess sample info hGuess n q _
      (isQueryBounded_toRODistinguisher decS encT hQ)

/-- **Query-bounded fixed-width BitString RO-KDF bound** ([BonehShoup2023], Theorem 8.10):
specializes `indistinguishableWithin_wordRO_of_guess` to `toBitStringRODistinguisher secLen outLen`
over `WithinWordROQueries (fun n => encBitString (outLen n))` with slack-free bound
`q * εGuess n ()`. -/
theorem indistinguishableWithin_bitStringWordRO_of_guess {X : ℕ → Type} (secLen outLen : ℕ → ℕ)
    (sample : ∀ n, PMF (BitString (secLen n))) (info : ∀ n, BitString (secLen n) → X n)
    {εGuess : ℕ → Unit → ℝ≥0}
    (hGuess : Game.SuccWithin
      (fun (A : GuessFamilyAdversary X (fun n => BitString (secLen n))) n =>
        guessOutput (sample n) (info n) (A n))
      (fun _ (_ : Unit) _ => True) εGuess) :
    Game.IndistinguishableWithin
      (fun (D : WordRODistinguisher X) n =>
        roRealOutput (sample n) (info n) (toBitStringRODistinguisher secLen outLen D n))
      (fun (D : WordRODistinguisher X) n =>
        roIdealOutput (sample n) (info n) (toBitStringRODistinguisher secLen outLen D n))
      (WithinWordROQueries (fun n => encBitString (outLen n)))
      (fun n q => q * εGuess n ()) :=
  indistinguishableWithin_wordRO_of_guess
    (fun n q => (OracleCodec.bitString (secLen n)).decodeQuery ((), q))
    (fun n => encBitString (outLen n)) sample info hGuess

end ConcreteBounds

/-! ### 2. Concrete `q`-query PPT sharpness attack -/

section SharpnessAttack

private theorem take_succ_length_beq_self (u v : List Bool) :
    (List.take (u.length + 1) v == u) = (v == u) := by
  by_cases hv : v = u
  · subst hv
    simp [List.take_of_length_le (Nat.le_succ _)]
  · by_cases hlen : v.length ≤ u.length + 1
    · rw [List.take_of_length_le hlen]
    · have hne : List.take (u.length + 1) v ≠ u := by
        intro h
        have hl := congrArg List.length h
        simp [List.length_take, Nat.min_eq_left (Nat.le_of_not_ge hlen)] at hl
      simp [hv, hne]

/-- Word-oracle KDF distinguisher that queries each candidate secret word in
`candWords n (encX n x)` and outputs `true` iff any oracle reply equals the challenge key `z`. -/
def candScanWordDistinguisher {X : ℕ → Type}
    (candWords : ℕ → List Bool → List (List Bool)) (encX : ∀ n, X n ↪ List Bool) :
    WordRODistinguisher X :=
  fun n x z =>
    Prod.snd <$> (candWords n (encX n x)).foldlM
      (fun (acc : List Bool × Bool) (qWord : List Bool) =>
        (fun w => (acc.1, acc.2 || (w == acc.1))) <$>
          (List.take (acc.1.length + 1) <$>
            ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), qWord)))
      (z, false)

private theorem isQueryBounded_foldlM_candScanStep (words : List (List Bool))
    (acc : List Bool × Bool) :
    (words.foldlM
      (fun (st : List Bool × Bool) (qWord : List Bool) =>
        (fun w => (st.1, st.2 || (w == st.1))) <$>
          (List.take (st.1.length + 1) <$>
            ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), qWord)))
      acc).IsQueryBounded words.length := by
  induction words generalizing acc with
  | nil => exact OracleComp.IsCostBounded.pure _ 0
  | cons qWord rest ih =>
    have hstep :
        ((fun w => (acc.1, acc.2 || (w == acc.1))) <$>
          (List.take (acc.1.length + 1) <$>
            ProbOracleComp.query
              (spec := fun _ : Unit × List Bool => List Bool) ((), qWord))).IsQueryBounded 1 := by
      simpa [ProbOracleComp.IsQueryBounded] using
        (ProbOracleComp.IsQueryBounded.query
          (spec := fun _ : Unit × List Bool => List Bool) ((), qWord))
    rw [List.foldlM_cons, List.length_cons,
      show rest.length + 1 = 1 + rest.length from Nat.add_comm _ _]
    exact hstep.bind fun next => ih next

/-- `candScanWordDistinguisher` issues at most `(candWords n (encX n x)).length` external oracle
queries on `(n, x, z)`. -/
theorem isQueryBounded_candScanWordDistinguisher {X : ℕ → Type}
    (candWords : ℕ → List Bool → List (List Bool)) (encX : ∀ n, X n ↪ List Bool)
    (n : ℕ) (x : X n) (z : List Bool) :
    (candScanWordDistinguisher candWords encX n x z).IsQueryBounded
      (candWords n (encX n x)).length := by
  unfold candScanWordDistinguisher
  simpa [ProbOracleComp.IsQueryBounded] using
    isQueryBounded_foldlM_candScanStep (candWords n (encX n x)) (z, false)

/-- Whenever `(n, xBits) ↦ candWords n xBits` is computable in polynomial time,
`candScanWordDistinguisher candWords encX` is uniform strict oracle-PPT (`IsPPT encX`). -/
theorem isPPT_candScanWordDistinguisher {X : ℕ → Type}
    (candWords : ℕ → List Bool → List (List Bool)) (encX : ∀ n, X n ↪ List Bool)
    (hcand : ComputableInPolyTime (fun p : ℕ × List Bool => candWords p.1 p.2)
      (encProd encUnary encBits) (encList encBits)) :
    (candScanWordDistinguisher candWords encX).IsPPT encX := by
  unfold WordRODistinguisher.IsPPT candScanWordDistinguisher
  let step : List Bool × Bool → List Bool → WordOracleComp Unit (List Bool × Bool) :=
    fun acc qWord =>
      (fun w => (acc.1, acc.2 || (w == acc.1))) <$>
        (List.take (acc.1.length + 1) <$>
          ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), qWord))
  have hquery : IsOraclePPTOn (encProd (encProd encBits encBool) encBits) encBits
      (fun p : (List Bool × Bool) × List Bool =>
        List.take (p.1.1.length + 1) <$>
          ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), p.2)) :=
    IsOraclePPTOn.query_take () (by fun_prop)
      (ComputableInPolyTime.unary_add.comp
        ((ComputableInPolyTime.length_bits.comp (by fun_prop)).prod
          (ComputableInPolyTime.const 1)))
  have hstep : IsOraclePPTOn (encProd (encProd encBits encBool) encBits) (encProd encBits encBool)
      (Function.uncurry step) :=
    hquery.map_with (f := fun (p : (List Bool × Bool) × List Bool) (w : List Bool) =>
        (p.1.1, p.1.2 || (w == p.1.1)))
      (by fun_prop)
  have hgrowth : ∀ acc item next, next ∈ OracleComp.support (step acc item) →
      (encProd encBits encBool next).length ≤ (encProd encBits encBool acc).length + 0 := by
    intro acc item next hnext
    obtain ⟨w, _, rfl⟩ := (OracleComp.mem_supportWith_map_iff.mp hnext)
    simp only [length_encProd, Nat.add_zero]
    cases acc.2 <;> cases w == acc.1 <;> simp
  refine (IsOraclePPTOn.foldlM_of_bounded_growth [] ?_ ?_ hstep hgrowth).map
    (ComputableInPolyTime.snd encBits encBool)
  · exact hcand.comp (ComputableInPolyTime.prod (by fun_prop) (by fun_prop))
  · fun_prop

private theorem eval_toRODistinguisher_candScan_foldlM {S T : Type}
    [DecidableEq T] (encS : S ↪ List Bool) (encT : T ↪ List Bool)
    (handler : Unit × List Bool → ProbOracleComp (fun _ : S => T) (List Bool))
    (hhandler : ∀ s, handler ((), encS s) = encT <$> ProbOracleComp.query s)
    (table : S → T) (t : T) (cands : List S) (init : Bool) :
    ProbComp.eval
      ((ProbOracleComp.simulate handler
        ((cands.map encS).foldlM
          (fun (acc : List Bool × Bool) (qWord : List Bool) =>
            (fun w => (acc.1, acc.2 || (w == acc.1))) <$>
              (List.take (acc.1.length + 1) <$>
                ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), qWord)))
          (encT t, init))).run
        fun q => pure (table q)) =
      PMF.pure (encT t, init || decide (∃ c ∈ cands, table c = t)) := by
  induction cands generalizing init with
  | nil => simp [ProbOracleComp.simulate_pure]
  | cons c cs ih =>
    simp only [List.map_cons, List.foldlM_cons, ProbOracleComp.simulate_bind,
      ProbOracleComp.simulate_map, ProbOracleComp.simulate_query,
      ProbOracleComp.run_bind, ProbOracleComp.run_map, ProbComp.eval_bind, ProbComp.eval_map,
      hhandler c, ProbOracleComp.run_query, ProbComp.eval_pure, PMF.pure_map, PMF.pure_bind]
    have hbeq :
        (List.take ((encT t).length + 1) (encT (table c)) == encT t) = decide (table c = t) := by
      rw [take_succ_length_beq_self (encT t) (encT (table c)), beq_eq_decide]
      simp [encT.injective.eq_iff]
    rw [hbeq, ih (init || decide (table c = t))]
    by_cases hct : table c = t
    · simp [hct]
    · simp [hct, exists_eq_or_imp]

private theorem candScan_idealHit_toReal_le {S T : Type}
    [Fintype S] [DecidableEq S] [Fintype T] [Nonempty T] [DecidableEq T] (cands : List S) :
    (((uniformOfFintype (S → T)).bind fun table =>
      (uniformOfFintype T).bind fun t =>
        PMF.pure (decide (∃ c ∈ cands, table c = t))) true).toReal ≤
      (cands.length : ℝ) / Fintype.card T := by
  have hle_enn :
      ((uniformOfFintype (S → T)).bind fun table =>
        (uniformOfFintype T).bind fun t =>
          PMF.pure (decide (∃ c ∈ cands, table c = t))) true ≤
        (cands.length : ℝ≥0∞) * ((1 : ℝ≥0∞) / Fintype.card T) := by
    rw [PMF.bind_apply]
    nth_rw 1 [← one_mul ((cands.length : ℝ≥0∞) * (1 / (Fintype.card T : ℝ≥0∞))),
      ← (uniformOfFintype (S → T)).tsum_coe]
    rw [← ENNReal.tsum_mul_right]
    refine tsum_le_tsum fun table => mul_le_mul_of_nonneg_left ?_ zero_le
    rw [Cslib.Probability.PMF.bind_pure_decide_apply_true]
    have hset : {t : T | ∃ c ∈ cands, table c = t} = {t : T | t ∈ cands.map table} := by
      ext t
      simp
    rw [hset]
    simpa [List.length_map] using
      Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_mem_list_le (cands.map table)
  have htop : (cands.length : ℝ≥0∞) * ((1 : ℝ≥0∞) / (Fintype.card T : ℝ≥0∞)) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      (ENNReal.div_ne_top ENNReal.one_ne_top (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
  have hmono := ENNReal.toReal_mono htop hle_enn
  simpa [ENNReal.toReal_mul, ENNReal.toReal_inv, div_eq_mul_inv] using hmono

private theorem roRealOutput_candScan_apply_true {X S T : Type}
    [Fintype S] [DecidableEq S] [Fintype T] [Nonempty T] [DecidableEq T]
    (sample : PMF S) (info : S → X) (cands : X → List S) (D : RODistinguisher X S T)
    (hD : ∀ x t (table : S → T),
      ProbComp.eval ((D x t).run fun q => pure (table q)) =
        PMF.pure (decide (∃ c ∈ cands x, table c = t))) :
    let idealHit (x : X) : ℝ≥0∞ :=
      ((uniformOfFintype (S → T)).bind fun table =>
        (uniformOfFintype T).bind fun t =>
          PMF.pure (decide (∃ c ∈ cands x, table c = t))) true
    roRealOutput sample info D true =
      ∑ s : S, sample s * if s ∈ cands (info s) then 1 else idealHit (info s) := by
  intro idealHit
  simp only [roRealOutput, realOutput, hD, PMF.bind_apply, tsum_fintype, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [mul_left_comm (uniformOfFintype (S → T) _), ← Finset.mul_sum]
  refine congrArg (sample s * ·) ?_
  by_cases hs : s ∈ cands (info s)
  · simp only [hs, ↓reduceIte]
    have htrue (table : S → T) :
        (PMF.pure (decide (∃ c ∈ cands (info s), table c = table s))) true = 1 := by
      rw [decide_eq_true ⟨s, hs, rfl⟩, PMF.pure_apply_self]
    simp only [htrue, mul_one, PMF.uniformOfFintype_apply, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    rw [ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      (ENNReal.natCast_ne_top _)]
  · simp only [hs, ↓reduceIte]
    have hlhs :
        (∑ i : S → T, (uniformOfFintype (S → T)) i *
          (PMF.pure (decide (∃ c ∈ cands (info s), i c = i s))) true) =
        ((uniformOfFintype (S → T)).bind fun table =>
          PMF.pure (decide (∃ c ∈ cands (info s), table c = table s))) true := by
      rw [PMF.bind_apply, tsum_fintype]
    rw [hlhs, Cslib.Probability.PMF.bind_uniformOfFintype_update s
      (fun table => PMF.pure (decide (∃ c ∈ cands (info s), table c = table s))),
      PMF.bind_comm]
    congr 1
    refine PMF.bind_congr_on_support _ _ _ fun table _ =>
      PMF.bind_congr_on_support _ _ _ fun t _ => ?_
    have heq : (∃ c ∈ cands (info s), Function.update table s t c = Function.update table s t s) ↔
        ∃ c ∈ cands (info s), table c = t := by
      rw [Function.update_self]
      exact exists_congr fun c => and_congr_right fun hc => by
        rw [Function.update_of_ne (by rintro rfl; exact hs hc)]
    rw [decide_eq_decide.mpr heq]

private theorem roIdealOutput_candScan_apply_true {X S T : Type}
    [Fintype S] [DecidableEq S] [Fintype T] [Nonempty T] [DecidableEq T]
    (sample : PMF S) (info : S → X) (cands : X → List S) (D : RODistinguisher X S T)
    (hD : ∀ x t (table : S → T),
      ProbComp.eval ((D x t).run fun q => pure (table q)) =
        PMF.pure (decide (∃ c ∈ cands x, table c = t))) :
    roIdealOutput sample info D true =
      ∑ s : S, sample s *
        ((uniformOfFintype (S → T)).bind fun table =>
          (uniformOfFintype T).bind fun t =>
            PMF.pure (decide (∃ c ∈ cands (info s), table c = t))) true := by
  simp only [roIdealOutput, idealOutput, hD, PMF.bind_apply, tsum_fintype, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [mul_left_comm (uniformOfFintype (S → T) _), ← Finset.mul_sum]

private theorem roAdvantage_candScan_eq_sum {X S T : Type}
    [Fintype S] [DecidableEq S] [Fintype T] [Nonempty T] [DecidableEq T]
    (sample : PMF S) (info : S → X) (cands : X → List S) (D : RODistinguisher X S T)
    (hD : ∀ x t (table : S → T),
      ProbComp.eval ((D x t).run fun q => pure (table q)) =
        PMF.pure (decide (∃ c ∈ cands x, table c = t))) :
    (roAdvantage sample info D : ℝ) =
      ∑ s : S, (sample s).toReal *
        (if s ∈ cands (info s) then
          1 - (((uniformOfFintype (S → T)).bind fun table =>
            (uniformOfFintype T).bind fun t =>
              PMF.pure (decide (∃ c ∈ cands (info s), table c = t))) true).toReal
        else 0) := by
  have hreal := roRealOutput_candScan_apply_true sample info cands D hD
  have hideal := roIdealOutput_candScan_apply_true sample info cands D hD
  have hge : roIdealOutput sample info D true ≤ roRealOutput sample info D true := by
    rw [hreal, hideal]
    refine Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left ?_ zero_le
    split_ifs
    · exact PMF.coe_le_one _ _
    · exact le_rfl
  rw [roAdvantage, Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability,
    abs_of_nonneg (sub_nonneg.mpr (ENNReal.toReal_mono (PMF.apply_ne_top _ _) hge)),
    hreal, hideal, ENNReal.toReal_sum (fun _ _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
      (by split_ifs <;> [exact ENNReal.one_ne_top; exact PMF.apply_ne_top _ _])),
    ENNReal.toReal_sum (fun _ _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
      (PMF.apply_ne_top _ _)), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases hs : s ∈ cands (info s)
  · simp [hs, ENNReal.toReal_mul, mul_sub]
  · simp [hs]

/-- **Sharpness lower bound for `candScanWordDistinguisher`**: if `candWords n (encX n x)` encodes
the candidate list `cands n x` of length at most `q`, then `roAdvantage` under
`toRODistinguisher decS encT` is at least
`Pr_{s ← sample n}[s ∈ cands n (info n s)] * (1 - q / |T n|)`. -/
theorem roAdvantage_toRODistinguisher_candScan_ge {X S T : ℕ → Type}
    [∀ n, Fintype (S n)] [∀ n, DecidableEq (S n)]
    [∀ n, Fintype (T n)] [∀ n, Nonempty (T n)]
    {encX : ∀ n, X n ↪ List Bool} {encS : ∀ n, S n ↪ List Bool}
    {decS : ∀ n, List Bool → Option (S n)} {n q : ℕ}
    (hdecS : ∀ w s, decS n w = some s ↔ encS n s = w) (encT : ∀ n, T n ↪ List Bool)
    (sample : ∀ n, PMF (S n)) (info : ∀ n, S n → X n)
    (candWords : ℕ → List Bool → List (List Bool)) (cands : ∀ n, X n → List (S n))
    (hcands : ∀ x, candWords n (encX n x) = (cands n x).map (encS n))
    (hlen : ∀ s ∈ (sample n).support, (cands n (info n s)).length ≤ q) :
    ((sample n).toOuterMeasure {s | s ∈ cands n (info n s)}).toReal *
        (1 - (q : ℝ) / Fintype.card (T n)) ≤
      (roAdvantage (sample n) (info n)
        (toRODistinguisher decS encT (candScanWordDistinguisher candWords encX) n) : ℝ) := by
  classical
  have hD (x : X n) (t : T n) (table : S n → T n) :
      ProbComp.eval
        ((toRODistinguisher decS encT (candScanWordDistinguisher candWords encX) n x t).run
          fun k => pure (table k)) =
      PMF.pure (decide (∃ c ∈ cands n x, table c = t)) := by
    simp only [toRODistinguisher, candScanWordDistinguisher, hcands,
      ProbOracleComp.simulate_map, ProbOracleComp.run_map, ProbComp.eval_map]
    rw [eval_toRODistinguisher_candScan_foldlM (encS n) (encT n) _
      (fun s => by simp [(hdecS (encS n s) s).mpr rfl]) table t (cands n x) false]
    simp
  rw [roAdvantage_candScan_eq_sum (sample n) (info n) (cands n) _ hD,
    Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite, Finset.sum_mul]
  refine Finset.sum_le_sum fun s _ => ?_
  by_cases hs : s ∈ cands n (info n s)
  · simp only [Set.mem_ofPred_eq, hs, ↓reduceIte, mul_one]
    by_cases hzero : sample n s = 0
    · simp [hzero]
    · have hsupp : s ∈ (sample n).support := (PMF.mem_support_iff _ _).mpr hzero
      refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      have hid := candScan_idealHit_toReal_le (S := S n) (T := T n) (cands n (info n s))
      have hlen_s : ((cands n (info n s)).length : ℝ) / Fintype.card (T n) ≤
          (q : ℝ) / Fintype.card (T n) :=
        div_le_div_of_nonneg_right (Nat.cast_le.mpr (hlen s hsupp)) (Nat.cast_nonneg _)
      linarith
  · simp [hs]

/-- Word candidate list for `(k n + m n)`-bit secrets with leaked `k n`-bit prefix word `xBits`:
enumerates the `q n` candidate words `xBits ++ Cslib.BitString.lowBits (m n) i`. -/
def bitStringSuffixWordCandidates (m q : ℕ → ℕ) (n : ℕ) (xBits : List Bool) :
    List (List Bool) :=
  (List.range (q n)).map fun i => xBits ++ Cslib.BitString.lowBits (m n) i

/-- `bitStringSuffixWordCandidates m q n xBits` has exact length `q n`. -/
@[simp] theorem length_bitStringSuffixWordCandidates (m q : ℕ → ℕ) (n : ℕ) (xBits : List Bool) :
    (bitStringSuffixWordCandidates m q n xBits).length = q n := by
  simp [bitStringSuffixWordCandidates]

private def bitStringSuffixCandidates (k m q : ℕ → ℕ) (n : ℕ) (x : BitString (k n)) :
    List (BitString (k n + m n)) :=
  (List.range (q n)).map fun i =>
    Fin.append x (BitString.ofList (m n) (Cslib.BitString.lowBits (m n) i))

private theorem enc_bitStringSuffixCandidates (k m q : ℕ → ℕ) (n : ℕ) (x : BitString (k n)) :
    bitStringSuffixWordCandidates m q n (encBitString (k n) x) =
      (bitStringSuffixCandidates k m q n x).map (encBitString (k n + m n)) := by
  simp only [bitStringSuffixWordCandidates, bitStringSuffixCandidates, List.map_map,
    Function.comp_def]
  refine List.map_congr_left fun i _ => ?_
  simp only [encBitString_apply, List.ofFn_fin_append,
    BitString.ofFn_ofList (Cslib.BitString.length_lowBits _ _)]

private theorem mem_bitStringSuffixCandidates_iff {k m q : ℕ → ℕ} {n : ℕ}
    (hq : q n ≤ 2 ^ m n) (s : BitString (k n + m n)) :
    s ∈ bitStringSuffixCandidates k m q n (Fin.take (k n) (Nat.le_add_right (k n) (m n)) s) ↔
      Cslib.BitString.lsbValue (List.ofFn (BitString.sndBits s)) < q n := by
  simp only [bitStringSuffixCandidates, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi, hs⟩
    have hsnd :
        BitString.sndBits s = BitString.ofList (m n) (Cslib.BitString.lowBits (m n) i) := by
      rw [← hs, BitString.sndBits_append]
    rw [hsnd, BitString.ofFn_ofList (Cslib.BitString.length_lowBits _ _),
      Cslib.BitString.lsbValue_lowBits (hi.trans_le hq)]
    exact hi
  · intro hlt
    refine ⟨Cslib.BitString.lsbValue (List.ofFn (BitString.sndBits s)), hlt, ?_⟩
    have hlow : Cslib.BitString.lowBits (m n)
        (Cslib.BitString.lsbValue (List.ofFn (BitString.sndBits s))) =
        List.ofFn (BitString.sndBits s) := by
      simpa using Cslib.BitString.lowBits_lsbValue (List.ofFn (BitString.sndBits s))
    rw [hlow, BitString.ofList_ofFn]
    have hfst : Fin.take (k n) (Nat.le_add_right (k n) (m n)) s = BitString.fstBits s := by
      ext j
      rfl
    rw [hfst, BitString.append_fstBits_sndBits]

private theorem computableInPolyTime_bitStringSuffixWordCandidates {m q : ℕ → ℕ}
    (hm : ComputableInPolyTime m encUnary encUnary)
    (hqPoly : ComputableInPolyTime q encUnary encUnary) :
    ComputableInPolyTime
      (fun p : ℕ × List Bool => bitStringSuffixWordCandidates m q p.1 p.2)
      (encProd encUnary encBits) (encList encBits) := by
  unfold bitStringSuffixWordCandidates
  have hm1 : ComputableInPolyTime (fun p : (ℕ × List Bool) × ℕ => m p.1.1)
      (encProd (encProd encUnary encBits) encUnary) encUnary :=
    hm.comp (by fun_prop)
  have hlow : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × ℕ => Cslib.BitString.lowBits (m p.1.1) p.2)
      (encProd (encProd encUnary encBits) encUnary) encBits :=
    ComputableInPolyTime.bitsLow hm1 (ComputableInPolyTime.unary_to_binary.comp (by fun_prop))
  have happ : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × ℕ => p.1.2 ++ Cslib.BitString.lowBits (m p.1.1) p.2)
      (encProd (encProd encUnary encBits) encUnary) encBits :=
    ComputableInPolyTime.bitsAppend (by fun_prop) hlow
  exact ComputableInPolyTime.mapWithInput
    (ComputableInPolyTime.range.comp (hqPoly.comp (by fun_prop))) happ

private theorem card_bitString_lsbValue_lt {m q : ℕ} (hq : q ≤ 2 ^ m) :
    (Finset.univ.filter fun r : BitString m =>
      Cslib.BitString.lsbValue (List.ofFn r) < q).card = q := by
  let φ : BitString m ≃ Fin (2 ^ m) :=
    ⟨fun r => ⟨Cslib.BitString.lsbValue (List.ofFn r),
        (Cslib.BitString.lsbValue_lt (List.ofFn r)).trans_eq (by simp)⟩,
     fun j => BitString.ofList m (Cslib.BitString.lowBits m j.val),
     fun r => by
       dsimp only
       have h := Cslib.BitString.lowBits_lsbValue (List.ofFn r)
       simp only [List.length_ofFn] at h
       rw [h, BitString.ofList_ofFn],
     fun j => by
       ext
       dsimp only
       simp [BitString.ofFn_ofList (Cslib.BitString.length_lowBits _ _),
         Cslib.BitString.lsbValue_lowBits j.isLt]⟩
  rw [← Finset.card_map φ.toEmbedding]
  have hfin :
      (Finset.univ.filter fun r : BitString m =>
          Cslib.BitString.lsbValue (List.ofFn r) < q).map φ.toEmbedding =
        Finset.univ.map (Fin.castLEEmb hq) := by
    ext j
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Equiv.toEmbedding_apply, Fin.coe_castLEEmb]
    refine ⟨fun ⟨r, hr, hEq⟩ => ⟨⟨j.val, hEq ▸ hr⟩, rfl⟩, fun ⟨i, hi⟩ => ⟨φ.symm j, ?_, by simp⟩⟩
    have hval : (j : ℕ) = i := congrArg Fin.val hi.symm
    have hinv : φ.symm j = BitString.ofList m (Cslib.BitString.lowBits m j.val) := rfl
    rw [hinv, BitString.ofFn_ofList (Cslib.BitString.length_lowBits _ _),
      Cslib.BitString.lsbValue_lowBits j.isLt, hval]
    exact i.isLt
  rw [hfin, Finset.card_map, Finset.card_fin]

private theorem toOuterMeasure_bitStringSuffixCandidates {k m q : ℕ → ℕ} {n : ℕ}
    (hq : q n ≤ 2 ^ m n) :
    ((uniformOfFintype (BitString (k n + m n))).toOuterMeasure
      {s | s ∈ bitStringSuffixCandidates k m q n
        (Fin.take (k n) (Nat.le_add_right (k n) (m n)) s)}).toReal =
      (q n : ℝ) / 2 ^ m n := by
  have hset :
      {s : BitString (k n + m n) | s ∈ bitStringSuffixCandidates k m q n
        (Fin.take (k n) (Nat.le_add_right (k n) (m n)) s)} =
        {s | Cslib.BitString.lsbValue (List.ofFn (BitString.sndBits s)) < q n} :=
    Set.ext fun s => mem_bitStringSuffixCandidates_iff hq s
  rw [hset, Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal]
  simp only [Set.mem_ofPred_eq]
  let e : BitString (k n + m n) ≃ BitString (k n) × BitString (m n) :=
    (@Fin.appendEquiv Bool (k n) (m n)).symm
  have hfilt :
      (Finset.univ.filter fun s : BitString (k n + m n) =>
          Cslib.BitString.lsbValue (List.ofFn (BitString.sndBits s)) < q n).map
        e.toEmbedding =
      Finset.univ ×ˢ Finset.univ.filter
        (fun r : BitString (m n) => Cslib.BitString.lsbValue (List.ofFn r) < q n) := by
    ext ⟨u, v⟩
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Equiv.toEmbedding_apply, Finset.mem_product]
    refine ⟨fun ⟨s, hs, hEq⟩ => ?_,
      fun hv => ⟨e.symm (u, v), by simpa [e, BitString.sndBits] using hv, by simp⟩⟩
    have hsnd : BitString.sndBits s = v := congrArg Prod.snd hEq
    simpa [hsnd] using hs
  rw [← Finset.card_map e.toEmbedding, hfilt, Finset.card_product, Finset.card_univ,
    card_bitString_lsbValue_lt hq]
  simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, pow_add,
    Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  field_simp

/-- Query-budget certificate for `bitStringSuffixWordCandidates`: for every `x` and `z`, the
attack makes at most `q n` queries. -/
theorem isQueryBounded_bitStringSuffix_candScan (k m q : ℕ → ℕ) (n : ℕ)
    (x : BitString (k n)) (z : List Bool) :
    (candScanWordDistinguisher (bitStringSuffixWordCandidates m q)
      (fun r => encBitString (k r)) n x z).IsQueryBounded (q n) := by
  simpa only [length_bitStringSuffixWordCandidates] using
    isQueryBounded_candScanWordDistinguisher (bitStringSuffixWordCandidates m q)
      (fun r => encBitString (k r)) n x z

/-- Uniform strict oracle-PPT certificate for `candScanWordDistinguisher` on prefix-leaked
BitStrings whenever `m` and `q` are computable in polynomial time in unary. -/
theorem isPPT_bitStringSuffix_candScan {k m q : ℕ → ℕ}
    (hm : ComputableInPolyTime m encUnary encUnary)
    (hqPoly : ComputableInPolyTime q encUnary encUnary) :
    (candScanWordDistinguisher (bitStringSuffixWordCandidates m q)
      (fun r => encBitString (k r))).IsPPT (fun r => encBitString (k r)) :=
  isPPT_candScanWordDistinguisher (bitStringSuffixWordCandidates m q)
    (fun r => encBitString (k r))
    (computableInPolyTime_bitStringSuffixWordCandidates hm hqPoly)

/-- **Prefix-leaked BitString `q`-query sharpness lower bound**: for `q n ≤ 2 ^ m n`,
`candScanWordDistinguisher (bitStringSuffixWordCandidates m q)` achieves `roAdvantage` at least
`((q n : ℝ) / 2 ^ m n) * (1 - (q n : ℝ) / 2 ^ outLen n)`, matching `q * 2⁻¹ ^ m n` up to
collision probability `q n / 2 ^ outLen n`. -/
theorem roAdvantage_bitStringSuffix_candScan_ge (k m outLen q : ℕ → ℕ) {n : ℕ}
    (hq : q n ≤ 2 ^ m n) :
    ((q n : ℝ) / 2 ^ m n) * (1 - (q n : ℝ) / 2 ^ outLen n) ≤
      (roAdvantage (uniformOfFintype (BitString (k n + m n)))
        (Fin.take (k n) (Nat.le_add_right (k n) (m n)))
        (toBitStringRODistinguisher (fun r => k r + m r) outLen
          (candScanWordDistinguisher (bitStringSuffixWordCandidates m q)
            (fun r => encBitString (k r))) n) : ℝ) := by
  let decS : ∀ r, List Bool → Option (BitString (k r + m r)) :=
    fun r w => (OracleCodec.bitString (k r + m r)).decodeQuery ((), w)
  have hdecS : ∀ w s, decS n w = some s ↔ encBitString (k n + m n) s = w := fun w s => by
    simpa [decS, OracleCodec.bitString, encBitString_apply] using
      (OracleCodec.bitString (k n + m n)).decodeQuery_eq_some_iff ((), w) s
  have hge := roAdvantage_toRODistinguisher_candScan_ge (X := fun r => BitString (k r))
    (S := fun r => BitString (k r + m r)) (T := fun r => BitString (outLen r))
    (encX := fun r => encBitString (k r)) (encS := fun r => encBitString (k r + m r))
    hdecS (fun r => encBitString (outLen r))
    (fun r => uniformOfFintype (BitString (k r + m r)))
    (fun r => Fin.take (k r) (Nat.le_add_right (k r) (m r)))
    (bitStringSuffixWordCandidates m q) (bitStringSuffixCandidates k m q)
    (fun x => enc_bitStringSuffixCandidates k m q n x)
    (q := q n) (fun _ _ => by simp [bitStringSuffixCandidates])
  rw [toOuterMeasure_bitStringSuffixCandidates hq] at hge
  simpa [Fintype.card_bool] using hge

end SharpnessAttack

end Cslib.Crypto.KeyDerivation
