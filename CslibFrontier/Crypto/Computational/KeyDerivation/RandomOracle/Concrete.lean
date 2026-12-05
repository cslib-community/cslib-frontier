/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.KeyDerivation.RandomOracle.Computational
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Probabilistic.Fold
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Foundations.Data.BitString.List
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformBound
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Probability.Product
import CslibFrontier.Tactic.PPT

/-!
# Concrete security transfers and `q`-query sharpness attacks for random-oracle KDF

This module packages the lazy-simulation random-oracle key-derivation reductions of
`CslibFrontier/Crypto/Computational/KeyDerivation/RandomOracle/Computational.lean` into concrete
`Game.IndistinguishableWithin` and `Game.SuccWithin` statements for `WordRODistinguisher`, and
pairs them with an explicit `q`-query uniform strict oracle-PPT distinguishing attack demonstrating
sharpness of the `q`-query guessing factor.

## Scope and model boundaries

* **Concrete PPT + query-count transfers.** Under `WithinWordROPPT` (for exact uniform digest
  samplers) and `WithinWordROQueriesPPT` (for general approximate samplers `sampleT n` within
  statistical distance `εT n` of `uniformOfFintype (T n)`), the concrete bounds follow genuinely
  from `isPPT_lazyROToListGuess`, `length_le_of_mem_support_lazyROToListGuess`, and
  `isPPT_lazyROToGuess` (with constant query cap `fun _ => q`) without extra assumptions about
  the reductions. All bounds remain concrete finite-parameter inequalities matching
  [BonehShoup2023], Theorem 8.10 (§8.10.2, pp. 331–332).
* **Matching `q`-query sharpness attack.** `candScanWordDistinguisher` queries up to `q` candidate
  secret words (potentially adapted to leaked side information) and tests whether any oracle reply
  matches the challenge key. When computable in polynomial time
  (`isPPT_candScanWordDistinguisher`), it simultaneously witnesses uniform strict oracle-PPT
  admissibility and a `q`-query budget, achieving concrete advantage at least
  `Pr[s ∈ candidates] * (1 - q / |T|)` and refuting `Game.IndistinguishableWithin` below that
  threshold (`not_indistinguishableWithin_bitStringWordRO_ppt`).

## Main definitions

* `Cslib.Crypto.KeyDerivation.WithinWordROPPT`, `WithinWordROQueries`, `WithinWordROQueriesPPT`:
  uniform strict oracle-PPT and per-supported-input query-budget resource predicates on
  `WordRODistinguisher`.
* `Cslib.Crypto.KeyDerivation.WithinListGuessLength`, `WithinListGuessLengthPPT`: output-length
  and PPT resource predicates for `ListGuessFamilyAdversary`.
* `Cslib.Crypto.KeyDerivation.WithinBitStringWordROQueriesPPT`: fixed-width BitString resource
  predicate for `WordRODistinguisher`.
* `Cslib.Crypto.KeyDerivation.candScanWordDistinguisher`, `bitStringSuffixWordCandidates`,
  `bitStringSuffixCandidates`: explicit `q`-query PPT word-oracle scanning attack and its
  fixed-width prefix-leaked BitString candidate family.

## Main results

* `Cslib.Crypto.KeyDerivation.indistinguishableWithin_wordRO_of_listGuess_exact`: zero-query-cap
  concrete `Game.IndistinguishableWithin` transfer under exact uniform `sampleT n`.
* `Cslib.Crypto.KeyDerivation.indistinguishableWithin_wordRO_of_listGuess_add`: concrete
  `q`-query PPT list-guessing to random-oracle KDF transfer with `(q + 1) * εT n` sampler loss.
* `Cslib.Crypto.KeyDerivation.indistinguishableWithin_wordRO_of_guess_add`,
  `indistinguishableWithin_bitStringWordRO_of_guess`: concrete `q`-query PPT singleton-guessing
  to random-oracle KDF transfers with `q * εGuess + q / 2 ^ width + (q + 1) * εT` loss and
  exact fixed-width BitString specialization.
* `Cslib.Crypto.KeyDerivation.isQueryBounded_candScanWordDistinguisher`,
  `isPPT_candScanWordDistinguisher`, `roAdvantage_toRODistinguisher_candScan_ge`: query bound,
  uniform strict oracle-PPT witness, and concrete advantage lower bound for
  `candScanWordDistinguisher`.
* `Cslib.Crypto.KeyDerivation.not_indistinguishableWithin_roKDF_of_admits_candScan`,
  `not_indistinguishableWithin_bitStringWordRO_ppt`: general `Within` and `WithinWordROQueriesPPT`
  refutations matching the `q`-query guessing factor on meaningful secret and digest parameters.
-/

public section

open Cslib Cslib.Probability Cslib.Crypto Turing.MultiTapeTM
open Cslib.Probability.PMF (uniformOfFintype)
open scoped BigOperators ENNReal NNReal

namespace Cslib.Crypto.KeyDerivation

/-! ### 1. Resource predicates for word-oracle KDF and list-guessing -/

section Predicates

/-- Unbounded-query uniform strict oracle-PPT admissibility for `WordRODistinguisher`. -/
@[expose] def WithinWordROPPT {X : ℕ → Type} (encX : ∀ n, X n ↪ List Bool)
    (_ : ℕ) (_ : Unit) (D : WordRODistinguisher X) : Prop :=
  D.IsPPT encX

/-- At parameter `n`, `D` makes at most `q` oracle queries on `(info n s, encT n t)` for every
supported secret `s ∈ (sample n).support` and key `t ∈ (ProbComp.eval (sampleT n)).support`. -/
@[expose] def WithinWordROQueries {X S T : ℕ → Type}
    (sample : ∀ n, PMF (S n)) (info : ∀ n, S n → X n)
    (encT : ∀ n, T n ↪ List Bool) (sampleT : ∀ n, ProbComp (T n))
    (n q : ℕ) (D : WordRODistinguisher X) : Prop :=
  ∀ s ∈ (sample n).support, ∀ t ∈ (ProbComp.eval (sampleT n)).support,
    (D n (info n s) (encT n t)).IsQueryBounded q

/-- Joint uniform strict oracle-PPT and `q`-query resource predicate for `WordRODistinguisher`. -/
@[expose] def WithinWordROQueriesPPT {X S T : ℕ → Type}
    (encX : ∀ n, X n ↪ List Bool)
    (sample : ∀ n, PMF (S n)) (info : ∀ n, S n → X n)
    (encT : ∀ n, T n ↪ List Bool) (sampleT : ∀ n, ProbComp (T n))
    (n q : ℕ) (D : WordRODistinguisher X) : Prop :=
  D.IsPPT encX ∧ WithinWordROQueries sample info encT sampleT n q D

/-- List-length resource predicate for `ListGuessFamilyAdversary`: every list output on supported
side information `info n s` has length at most `q`. -/
@[expose] def WithinListGuessLength {X S : ℕ → Type}
    (sample : ∀ n, PMF (S n)) (info : ∀ n, S n → X n)
    (n q : ℕ) (B : ListGuessFamilyAdversary X S) : Prop :=
  ∀ s ∈ (sample n).support, ∀ l ∈ (ProbComp.eval (B n (info n s))).support, l.length ≤ q

/-- Joint uniform strict PPT and `q`-entry output-length predicate for
`ListGuessFamilyAdversary`. -/
@[expose] def WithinListGuessLengthPPT {X S : ℕ → Type}
    (encX : ∀ n, X n ↪ List Bool) (encS : ∀ n, S n ↪ List Bool)
    (sample : ∀ n, PMF (S n)) (info : ∀ n, S n → X n)
    (n q : ℕ) (B : ListGuessFamilyAdversary X S) : Prop :=
  B.IsPPT encX encS ∧ WithinListGuessLength sample info n q B

/-- Fixed-width BitString specialization of `WithinWordROQueriesPPT`: every query on
`(info n s, encBitString (outLen n) t)` makes at most `q` oracle calls and `D.IsPPT encX`. -/
@[expose] def WithinBitStringWordROQueriesPPT {X : ℕ → Type}
    (encX : ∀ n, X n ↪ List Bool) (secLen outLen : ℕ → ℕ)
    (sample : ∀ n, PMF (BitString (secLen n))) (info : ∀ n, BitString (secLen n) → X n)
    (n q : ℕ) (D : WordRODistinguisher X) : Prop :=
  D.IsPPT encX ∧ ∀ s ∈ (sample n).support, ∀ t : BitString (outLen n),
    (D n (info n s) (encBitString (outLen n) t)).IsQueryBounded q

end Predicates

/-! ### 2. Concrete `Game.IndistinguishableWithin` transfers via lazy simulation -/

section ConcreteTransfers

/-- **Exact-sampler concrete list-guessing transfer** ([BonehShoup2023], Theorem 8.10): when
`sampleT n` draws exact `uniformOfFintype (T n)`, PPT list-guessing hardness transfers without any
query-count hypothesis to `WithinWordROPPT` concrete random-oracle KDF indistinguishability. -/
theorem indistinguishableWithin_wordRO_of_listGuess_exact {X S T : ℕ → Type}
    [∀ n, Fintype (S n)] [∀ n, DecidableEq (S n)] [∀ n, Fintype (T n)] [∀ n, Nonempty (T n)]
    {encX : ∀ n, X n ↪ List Bool} {encS : ∀ n, S n ↪ List Bool}
    {decS : ∀ n, List Bool → Option (S n)}
    (hdecS : ∀ n w s, decS n w = some s ↔ encS n s = w)
    (hisSome : ComputableInPolyTime (fun p : ℕ × List Bool => (decS p.1 p.2).isSome)
      (encProd encUnary encBits) encBool)
    (encT : ∀ n, T n ↪ List Bool) (sampleT : ∀ n, ProbComp (T n))
    (hsampleT : IsPPTOn encUnary encBits fun n => encT n <$> sampleT n)
    (hunif : ∀ n, ProbComp.eval (sampleT n) = uniformOfFintype (T n))
    (sample : ∀ n, PMF (S n)) (info : ∀ n, S n → X n)
    {εList : ℕ → Unit → ℝ≥0}
    (hList : Game.SuccWithin
      (fun (B : ListGuessFamilyAdversary X S) n => listGuessOutput (sample n) (info n) (B n))
      (fun _ (_ : Unit) (B : ListGuessFamilyAdversary X S) => B.IsPPT encX encS)
      εList) :
    Game.IndistinguishableWithin
      (fun (D : WordRODistinguisher X) n =>
        roRealOutput (sample n) (info n) (toRODistinguisher decS encT D n))
      (fun (D : WordRODistinguisher X) n =>
        roIdealOutput (sample n) (info n) (toRODistinguisher decS encT D n))
      (WithinWordROPPT encX) εList := by
  intro n _ D hD
  refine (roAdvantage_toRODistinguisher_le_listGuessAdvantage hdecS encT sampleT sample info D n
    (hunif n)).trans ?_
  exact hList n () (lazyROToListGuess decS encT sampleT D)
    (isPPT_lazyROToListGuess hdecS hisSome hsampleT hD)

/-- **Approximate-sampler `q`-query concrete list-guessing transfer** ([BonehShoup2023], Theorem
8.10): transfers `Game.SuccWithin` over `WithinListGuessLengthPPT` to
`WithinWordROQueriesPPT` random-oracle KDF security with explicit digest-sampler slack
`(q + 1) * εT n`. -/
theorem indistinguishableWithin_wordRO_of_listGuess_add {X S T : ℕ → Type}
    [∀ n, Fintype (S n)] [∀ n, DecidableEq (S n)] [∀ n, Fintype (T n)] [∀ n, Nonempty (T n)]
    {encX : ∀ n, X n ↪ List Bool} {encS : ∀ n, S n ↪ List Bool}
    {decS : ∀ n, List Bool → Option (S n)}
    (hdecS : ∀ n w s, decS n w = some s ↔ encS n s = w)
    (hisSome : ComputableInPolyTime (fun p : ℕ × List Bool => (decS p.1 p.2).isSome)
      (encProd encUnary encBits) encBool)
    (encT : ∀ n, T n ↪ List Bool) (sampleT : ∀ n, ProbComp (T n))
    (hsampleT : IsPPTOn encUnary encBits fun n => encT n <$> sampleT n)
    {εT : ℕ → ℝ≥0}
    (hcloseT : ∀ n, CloseTo (uniformOfFintype (T n)) (ProbComp.eval (sampleT n)) (εT n))
    (sample : ∀ n, PMF (S n)) (info : ∀ n, S n → X n)
    {εList : ℕ → ℕ → ℝ≥0}
    (hList : Game.SuccWithin
      (fun (B : ListGuessFamilyAdversary X S) n => listGuessOutput (sample n) (info n) (B n))
      (WithinListGuessLengthPPT encX encS sample info)
      εList) :
    Game.IndistinguishableWithin
      (fun (D : WordRODistinguisher X) n =>
        roRealOutput (sample n) (info n) (toRODistinguisher decS encT D n))
      (fun (D : WordRODistinguisher X) n =>
        roIdealOutput (sample n) (info n) (toRODistinguisher decS encT D n))
      (WithinWordROQueriesPPT encX sample info encT sampleT)
      (fun n q => εList n q + (q + 1 : ℕ) * εT n) := by
  intro n q D ⟨hD, hQ⟩
  refine (roAdvantage_toRODistinguisher_le_listGuessAdvantage_add hdecS encT sampleT sample info
    D n q (hcloseT n) hQ).trans (add_le_add ?_ le_rfl)
  refine hList n q (lazyROToListGuess decS encT sampleT D)
    ⟨isPPT_lazyROToListGuess hdecS hisSome hsampleT hD, fun s hs l hl => ?_⟩
  exact length_le_of_mem_support_lazyROToListGuess (hQ s hs) hl

/-- **Concrete `q`-query singleton-guessing transfer** ([BonehShoup2023], Theorem 8.10): from
concrete singleton-guessing hardness against uniform strict PPT guessers (`GuessFamilyAdversary`),
transfers `Game.IndistinguishableWithin` to `WithinWordROQueriesPPT` using `isPPT_lazyROToGuess` at
constant query schedule `fun _ => q` with bound
`q * εGuess n () + q / 2 ^ width n + (q + 1) * εT n`. -/
theorem indistinguishableWithin_wordRO_of_guess_add {X S T : ℕ → Type}
    [∀ n, Fintype (S n)] [∀ n, DecidableEq (S n)] [∀ n, Fintype (T n)] [∀ n, Nonempty (T n)]
    {encX : ∀ n, X n ↪ List Bool} {encS : ∀ n, S n ↪ List Bool}
    {decS : ∀ n, List Bool → Option (S n)}
    (hdecS : ∀ n w s, decS n w = some s ↔ encS n s = w)
    (hisSome : ComputableInPolyTime (fun p : ℕ × List Bool => (decS p.1 p.2).isSome)
      (encProd encUnary encBits) encBool)
    {width : ℕ → ℕ} (hwidth : ComputableInPolyTime width encUnary encUnary)
    (defaultS : ∀ n, S n)
    (hdefault : ComputableInPolyTime (fun n => encS n (defaultS n)) encUnary encBits)
    (encT : ∀ n, T n ↪ List Bool) (sampleT : ∀ n, ProbComp (T n))
    (hsampleT : IsPPTOn encUnary encBits fun n => encT n <$> sampleT n)
    {εT : ℕ → ℝ≥0}
    (hcloseT : ∀ n, CloseTo (uniformOfFintype (T n)) (ProbComp.eval (sampleT n)) (εT n))
    (sample : ∀ n, PMF (S n)) (info : ∀ n, S n → X n)
    {εGuess : ℕ → Unit → ℝ≥0}
    (hGuess : Game.SuccWithin
      (fun (A : GuessFamilyAdversary X S) n => guessOutput (sample n) (info n) (A n))
      (fun _ (_ : Unit) (A : GuessFamilyAdversary X S) => A.IsPPT encX encS)
      εGuess) :
    Game.IndistinguishableWithin
      (fun (D : WordRODistinguisher X) n =>
        roRealOutput (sample n) (info n) (toRODistinguisher decS encT D n))
      (fun (D : WordRODistinguisher X) n =>
        roIdealOutput (sample n) (info n) (toRODistinguisher decS encT D n))
      (WithinWordROQueriesPPT encX sample info encT sampleT)
      (fun n q => q * εGuess n () + q / 2 ^ width n + (q + 1 : ℕ) * εT n) := by
  intro n q D ⟨hD, hQ⟩
  refine (roAdvantage_toRODistinguisher_le_mul_guessAdvantage_add hdecS width (fun _ => q)
    defaultS encT sampleT sample info D n (hcloseT n) hQ).trans ?_
  refine add_le_add (add_le_add (mul_le_mul_of_nonneg_left ?_ zero_le) le_rfl) le_rfl
  exact hGuess n () (lazyROToGuess width (fun _ => q) defaultS decS encT sampleT D)
    (isPPT_lazyROToGuess hwidth (ComputableInPolyTime.const q) hdefault hdecS hisSome hsampleT hD)

/-- **Concrete `q`-query fixed-width BitString singleton-guessing transfer** for
`toBitStringRODistinguisher secLen outLen` with exact digest sampling (`εT = 0`), yielding bound
`q * εGuess n () + q / 2 ^ width n`. -/
theorem indistinguishableWithin_bitStringWordRO_of_guess {X : ℕ → Type}
    {encX : ∀ n, X n ↪ List Bool} {secLen outLen width : ℕ → ℕ}
    (hsec : ComputableInPolyTime secLen encUnary encUnary)
    (hout : ComputableInPolyTime outLen encUnary encUnary)
    (hwidth : ComputableInPolyTime width encUnary encUnary)
    (sample : ∀ n, PMF (BitString (secLen n))) (info : ∀ n, BitString (secLen n) → X n)
    {εGuess : ℕ → Unit → ℝ≥0}
    (hGuess : Game.SuccWithin
      (fun (A : GuessFamilyAdversary X (fun n => BitString (secLen n))) n =>
        guessOutput (sample n) (info n) (A n))
      (fun _ (_ : Unit) (A : GuessFamilyAdversary X (fun n => BitString (secLen n))) =>
        A.IsPPT encX (fun n => encBitString (secLen n)))
      εGuess) :
    Game.IndistinguishableWithin
      (fun (D : WordRODistinguisher X) n =>
        roRealOutput (sample n) (info n) (toBitStringRODistinguisher secLen outLen D n))
      (fun (D : WordRODistinguisher X) n =>
        roIdealOutput (sample n) (info n) (toBitStringRODistinguisher secLen outLen D n))
      (WithinBitStringWordROQueriesPPT encX secLen outLen sample info)
      (fun n q => q * εGuess n () + q / 2 ^ width n) := by
  let sampleT : ∀ n, ProbComp (BitString (outLen n)) :=
    fun n => BitString.ofList (outLen n) <$> BitString.sampleList (outLen n)
  have hdecS : ∀ n w s,
      (OracleCodec.bitString (secLen n)).decodeQuery ((), w) = some s ↔
        encBitString (secLen n) s = w := fun n w s => by
    simpa [OracleCodec.bitString, encBitString_apply] using
      (OracleCodec.bitString (secLen n)).decodeQuery_eq_some_iff ((), w) s
  have hisSome : ComputableInPolyTime
      (fun p : ℕ × List Bool =>
        ((OracleCodec.bitString (secLen p.1)).decodeQuery ((), p.2)).isSome)
      (encProd encUnary encBits) encBool :=
    (show ComputableInPolyTime (fun p : ℕ × List Bool => p.2.length == secLen p.1)
      (encProd encUnary encBits) encBool by fun_prop).of_enc_eq
        fun p => congrArg encBool <| by
          by_cases h : p.2.length = secLen p.1 <;> simp [OracleCodec.bitString, h]
  have hdefault : ComputableInPolyTime
      (fun n : ℕ => encBitString (secLen n) (fun _ => false)) encUnary encBits :=
    ((bits_encList_polyTime encBool).2.comp (.replicate hsec (.const false))).of_enc_eq fun n => by
      simp [encBitString_apply, List.ofFn_const]
  have hsampleT_eval (n : ℕ) :
      ProbComp.eval (sampleT n) = uniformOfFintype (BitString (outLen n)) := by
    simp only [sampleT, ProbComp.eval_map, BitString.eval_sampleList, BitString.uniformList,
      PMF.map_comp, Function.comp_def, BitString.ofList_ofFn]
    exact PMF.map_id _
  have hsampleT_ppt : IsPPTOn encUnary encBits fun n => encBitString (outLen n) <$> sampleT n :=
    hout.sampleList.congr fun n => by
      rw [ProbComp.eval_map, hsampleT_eval, BitString.eval_sampleList]; rfl
  have hmain := indistinguishableWithin_wordRO_of_guess_add hdecS hisSome hwidth
    (fun _ _ => false) hdefault (fun n => encBitString (outLen n)) sampleT hsampleT_ppt
    (εT := fun _ => 0) (fun n => by simp [hsampleT_eval]) sample info hGuess
  intro n q D ⟨hD, hQ⟩
  simpa using hmain n q D ⟨hD, fun s hs t _ => hQ s hs t⟩

end ConcreteTransfers

/-! ### 3. Concrete `q`-query PPT sharpness attack -/

section SharpnessAttack

private theorem take_succ_length_beq_self (u v : List Bool) :
    (List.take (u.length + 1) v == u) = (v == u) := by
  by_cases hv : v = u
  · subst hv; simp [List.take_of_length_le (Nat.le_succ _)]
  · by_cases hlen : v.length ≤ u.length + 1
    · rw [List.take_of_length_le hlen]
    · have hne : List.take (u.length + 1) v ≠ u := by
        intro h
        have hl := congrArg List.length h
        simp [List.length_take, Nat.min_eq_left (Nat.le_of_not_ge hlen)] at hl
      simp [hv, hne]

/-- Word-oracle KDF distinguisher that queries each candidate secret word in
`candWords n (encX n x)` and outputs `true` iff any oracle reply equals the challenge key `z`. -/
@[expose] def candScanWordDistinguisher {X : ℕ → Type}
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
  have hsec : ComputableInPolyTime (fun y : WordROInput X => y.secParam)
      (encWordROInput encX) encUnary := by fun_prop
  have hside : ComputableInPolyTime (fun y : WordROInput X => encX y.secParam y.sideInfo)
      (encWordROInput encX) encBits := by fun_prop
  have hlist : ComputableInPolyTime
      (fun y : WordROInput X => candWords y.secParam (encX y.secParam y.sideInfo))
      (encWordROInput encX) (encList encBits) :=
    hcand.comp (hsec.prod hside)
  have hinit : ComputableInPolyTime (fun y : WordROInput X => (y.key, false))
      (encWordROInput encX) (encProd encBits encBool) := by fun_prop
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
  have hfold := IsOraclePPTOn.foldlM_of_bounded_growth [] hlist hinit hstep hgrowth
  exact hfold.map (ComputableInPolyTime.snd encBits encBool)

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
      ext t; simp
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
    {decS : ∀ n, List Bool → Option (S n)}
    (hdecS : ∀ n w s, decS n w = some s ↔ encS n s = w) (encT : ∀ n, T n ↪ List Bool)
    (sample : ∀ n, PMF (S n)) (info : ∀ n, S n → X n)
    (candWords : ℕ → List Bool → List (List Bool)) (cands : ∀ n, X n → List (S n))
    (hcands : ∀ n x, candWords n (encX n x) = (cands n x).map (encS n))
    {n q : ℕ} (hlen : ∀ s ∈ (sample n).support, (cands n (info n s)).length ≤ q) :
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
      (fun s => by simp [(hdecS n (encS n s) s).mpr rfl]) table t (cands n x) false]
    simp
  rw [roAdvantage_candScan_eq_sum (sample n) (info n) (cands n) _ hD, PMF.toOuterMeasure_apply]
  simp only [tsum_fintype, Set.indicator_apply, Set.mem_ofPred_eq]
  rw [ENNReal.toReal_sum (fun _ _ => by split_ifs <;> simp [PMF.apply_ne_top]), Finset.sum_mul]
  refine Finset.sum_le_sum fun s _ => ?_
  by_cases hs : s ∈ cands n (info n s)
  · simp only [hs, ↓reduceIte]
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

/-- Over an arbitrary resource predicate `Within` admitting `candScanWordDistinguisher` at `(n, r)`,
`roAdvantage` strictly above `ε n r` refutes `Game.IndistinguishableWithin`. -/
theorem not_indistinguishableWithin_roKDF_of_admits_candScan {X S T : ℕ → Type}
    [∀ n, Fintype (S n)] [∀ n, DecidableEq (S n)]
    [∀ n, Fintype (T n)] [∀ n, Nonempty (T n)]
    {encX : ∀ n, X n ↪ List Bool} {encS : ∀ n, S n ↪ List Bool}
    {decS : ∀ n, List Bool → Option (S n)}
    (hdecS : ∀ n w s, decS n w = some s ↔ encS n s = w) (encT : ∀ n, T n ↪ List Bool)
    (sample : ∀ n, PMF (S n)) (info : ∀ n, S n → X n)
    (candWords : ℕ → List Bool → List (List Bool)) (cands : ∀ n, X n → List (S n))
    (hcands : ∀ n x, candWords n (encX n x) = (cands n x).map (encS n))
    {Resource : Type*} {Within : ℕ → Resource → WordRODistinguisher X → Prop}
    {ε : ℕ → Resource → ℝ≥0} {n q : ℕ} {r : Resource}
    (hlen : ∀ s ∈ (sample n).support, (cands n (info n s)).length ≤ q)
    (hD : Within n r (candScanWordDistinguisher candWords encX))
    (hε : (ε n r : ℝ) <
      ((sample n).toOuterMeasure {s | s ∈ cands n (info n s)}).toReal *
        (1 - (q : ℝ) / Fintype.card (T n))) :
    ¬ Game.IndistinguishableWithin
      (fun (D : WordRODistinguisher X) m =>
        roRealOutput (sample m) (info m) (toRODistinguisher decS encT D m))
      (fun (D : WordRODistinguisher X) m =>
        roIdealOutput (sample m) (info m) (toRODistinguisher decS encT D m))
      Within ε := by
  classical
  intro hind
  have hbound : (roAdvantage (sample n) (info n)
      (toRODistinguisher decS encT (candScanWordDistinguisher candWords encX) n) : ℝ) ≤
      ε n r :=
    NNReal.coe_le_coe.mpr (hind n r (candScanWordDistinguisher candWords encX) hD)
  exact not_lt_of_ge (hbound.trans'
    (roAdvantage_toRODistinguisher_candScan_ge hdecS encT sample info candWords cands hcands hlen))
    hε

/-- Word candidate list for `(k n + m n)`-bit secrets with leaked `k n`-bit prefix word `xBits`:
enumerates the `q n` candidate words `xBits ++ Cslib.BitString.lowBits (m n) i`. -/
@[expose] def bitStringSuffixWordCandidates (m q : ℕ → ℕ) (n : ℕ) (xBits : List Bool) :
    List (List Bool) :=
  (List.range (q n)).map fun i => xBits ++ Cslib.BitString.lowBits (m n) i

/-- Typed BitString candidate list for `(k n + m n)`-bit secrets with leaked prefix `x`. -/
@[expose] def bitStringSuffixCandidates (k m q : ℕ → ℕ) (n : ℕ) (x : BitString (k n)) :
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
    have hsnd : BitString.sndBits s = BitString.ofList (m n) (Cslib.BitString.lowBits (m n) i) := by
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
      ext j; rfl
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
  have hcard :
      (Finset.univ.filter fun s : BitString (k n + m n) =>
        Cslib.BitString.lsbValue (List.ofFn (BitString.sndBits s)) < q n).card =
        Fintype.card (BitString (k n)) * q n := by
    rw [← Finset.card_map e.toEmbedding]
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
        fun hv => ⟨(@Fin.appendEquiv Bool (k n) (m n)) (u, v),
          by simpa [BitString.sndBits] using hv, by simp [e]⟩⟩
      have hsnd : (e s).2 = BitString.sndBits s := rfl
      rw [hEq] at hsnd
      dsimp only at hsnd
      simpa [hsnd] using hs
    rw [hfilt, Finset.card_product, Finset.card_univ, card_bitString_lsbValue_lt hq]
  simp only [hcard, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, pow_add,
    Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  field_simp

/-- **Certified `q`-query PPT sharpness refutation on prefix-leaked BitStrings**: matches the
upper bound `q n / 2 ^ m n` of `indistinguishableWithin_bitStringWordRO_of_guess` (paired with
`guessAdvantage_uniformOfFintype_take_le`) whenever `q n ≤ 2 ^ m n` and
`ε n (q n) < (q n / 2 ^ m n) * (1 - q n / 2 ^ outLen n)`. -/
theorem not_indistinguishableWithin_bitStringWordRO_ppt
    {k m outLen q : ℕ → ℕ}
    (hm : ComputableInPolyTime m encUnary encUnary)
    (hqPoly : ComputableInPolyTime q encUnary encUnary)
    {n : ℕ} (hq : q n ≤ 2 ^ m n)
    {ε : ℕ → ℕ → ℝ≥0}
    (hε : (ε n (q n) : ℝ) <
      ((q n : ℝ) / 2 ^ m n) * (1 - (q n : ℝ) / 2 ^ outLen n)) :
    ¬ Game.IndistinguishableWithin
      (fun (D : WordRODistinguisher (fun r => BitString (k r))) r =>
        roRealOutput (uniformOfFintype (BitString (k r + m r)))
          (Fin.take (k r) (Nat.le_add_right (k r) (m r)))
          (toBitStringRODistinguisher (fun r => k r + m r) outLen D r))
      (fun (D : WordRODistinguisher (fun r => BitString (k r))) r =>
        roIdealOutput (uniformOfFintype (BitString (k r + m r)))
          (Fin.take (k r) (Nat.le_add_right (k r) (m r)))
          (toBitStringRODistinguisher (fun r => k r + m r) outLen D r))
      (WithinBitStringWordROQueriesPPT (fun r => encBitString (k r)) (fun r => k r + m r) outLen
        (fun r => uniformOfFintype (BitString (k r + m r)))
        (fun r => Fin.take (k r) (Nat.le_add_right (k r) (m r))))
      ε := by
  let encX : ∀ r, BitString (k r) ↪ List Bool := fun r => encBitString (k r)
  let encS : ∀ r, BitString (k r + m r) ↪ List Bool := fun r => encBitString (k r + m r)
  let decS : ∀ r, List Bool → Option (BitString (k r + m r)) :=
    fun r w => (OracleCodec.bitString (k r + m r)).decodeQuery ((), w)
  have hdecS : ∀ r w s, decS r w = some s ↔ encS r s = w := fun r w s => by
    simpa [decS, encS, OracleCodec.bitString, encBitString_apply] using
      (OracleCodec.bitString (k r + m r)).decodeQuery_eq_some_iff ((), w) s
  have hD_ppt : (candScanWordDistinguisher (bitStringSuffixWordCandidates m q) encX).IsPPT encX :=
    isPPT_candScanWordDistinguisher (bitStringSuffixWordCandidates m q) encX
      (computableInPolyTime_bitStringSuffixWordCandidates hm hqPoly)
  have hD_q (s : BitString (k n + m n)) (_ : s ∈ (uniformOfFintype _).support)
      (t : BitString (outLen n)) :
      (candScanWordDistinguisher (bitStringSuffixWordCandidates m q) encX n
        (Fin.take (k n) (Nat.le_add_right (k n) (m n)) s)
        (encBitString (outLen n) t)).IsQueryBounded (q n) := by
    have hlen : (bitStringSuffixWordCandidates m q n
        (encX n (Fin.take (k n) (Nat.le_add_right (k n) (m n)) s))).length = q n := by
      simp [bitStringSuffixWordCandidates]
    rw [← hlen]
    exact isQueryBounded_candScanWordDistinguisher (bitStringSuffixWordCandidates m q) encX n _ _
  refine not_indistinguishableWithin_roKDF_of_admits_candScan hdecS
    (fun r => encBitString (outLen r))
    (fun r => uniformOfFintype (BitString (k r + m r)))
    (fun r => Fin.take (k r) (Nat.le_add_right (k r) (m r)))
    (bitStringSuffixWordCandidates m q) (bitStringSuffixCandidates k m q)
    (enc_bitStringSuffixCandidates k m q)
    (q := q n) (fun s _ => by simp [bitStringSuffixCandidates])
    ⟨hD_ppt, hD_q⟩ ?_
  rw [toOuterMeasure_bitStringSuffixCandidates hq]
  simpa [Fintype.card_bool] using hε

end SharpnessAttack

end Cslib.Crypto.KeyDerivation
