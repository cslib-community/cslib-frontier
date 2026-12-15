/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Encryption.CCA.Interleaved
public import CslibFrontier.Crypto.Computational.Encryption.CCA.Malleability
public import CslibFrontier.Crypto.Computational.Encryption.LoRCPA.Concrete
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Crypto.Computational.Encryption.DecryptionBound
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Probability.PMF.Bind -- shake: keep
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Concrete Query-Bounded Security, Asymptotic Recovery, and Breaks for Interleaved CCA2

Concrete query-bounded security infrastructure, `< 1` regime criteria, bidirectional 1CCA ↔
interleaved multi-challenge transfers, concrete-to-asymptotic recovery, malleable `1`-round breaks,
and multi-round leakage amplification separations for
`CslibFrontier.Crypto.Computational.Encryption.CCA.Interleaved`.

## Model and scope (`#4088`, `#5285`, `[BonehShoup2023]` §12.1)

* **Query-bounded concrete transfers (no `#5285` oracle-control predicates yet):**
  `Cslib.Probability.ComputesInControlTimeOn` currently covers closed `ProbComp` computations,
  without an oracle-machine counterpart (`#5285`). Concrete transfers here are therefore stated in
  the unconditional query-bounded model (`CCA2WithinQueries` and `InterleavedWithinQueries`), with
  no caller-supplied reduction-admissibility hypotheses:
  `indcca2InterleavedWithinQueries_of_indcca2WithinQueries` lifts any concrete
  `CCA2WithinQueries` bound `ε₁` to `dyadicSize qR * ε₁` (`interleavedCCAError`) with per-stage
  budgets `(qR * (qS + 1), qR * (qS + 1) + qF)`.
* **Asymptotic recovery via honest-length clamping:** `indcca2On_of_cca2WithinQueries`,
  `indcca2InterleavedOn_of_cca2WithinQueries`, and `indcca2InterleavedOn_of_withinQueries` clamp
  adversary queries outside polynomial length envelopes for `(keyGen, choose, encrypt)`, recovering
  uniform strict oracle PPT `INDCCA2On` and `INDCCA2InterleavedOn` from concrete query-bounded
  security along every pair or triple of polynomially bounded query schedules.
* **Concrete breaks & multi-round scaling sharpness:** `maulAdversary.toInterleaved` yields exact
  `1`-round, `(0, 1)`-query malleable advantage `= 1`, while `(leakyKeyGen, leakyBitEncrypt k,
  fun _ _ _ => none)` satisfies `≤ 2⁻ᵏ` 1CCA advantage against all unbounded single-challenge
  adversaries yet admits a `0`-decryption-query strict-PPT `qR`-round interleaved attacker
  (`interleavedMultiLeakAdversary qR`) achieving exact advantage `1 - (1 - 2⁻ᵏ) ^ qR n`.

## Main definitions

* `Cslib.Crypto.Encryption.interleavedCCAError`: quantitative `dyadicSize qRounds * ε` Theorem
  12.1 hybrid error scale.
* `Cslib.Crypto.Encryption.CCA2WithinQueries`,
  `Cslib.Crypto.Encryption.InterleavedWithinQueries`: unconditional per-stage decryption/round
  query predicates over `CCA2AdversaryOf.IsQueryBounded` and
  `InterleavedCCA2AdversaryOf.IsQueryBounded`.
* `Cslib.Crypto.Encryption.interleavedMultiLeakAdversary`: strict-PPT `0`-decryption-query
  `qR`-round adaptive challenge OR-detector.

## Main results

* `Cslib.Crypto.Encryption.interleavedCCAError_lt_one`,
  `Cslib.Crypto.Encryption.interleavedCCAError_le_inv_two_pow`,
  `Cslib.Crypto.Encryption.interleavedCCAError_lt_one_of_two_pow`: explicit `< 1` regime criteria.
* `Cslib.Crypto.Encryption.eval_interleavedCca2GameOn_zeroRounds`,
  `Cslib.Crypto.Encryption.interleavedCca2_zeroRounds_indistinguishableWithin`: exact `0`-round
  indistinguishability (`0` error).
* `Cslib.Crypto.Encryption.indcca2InterleavedWithinQueries_of_indcca2WithinQueries`,
  `Cslib.Crypto.Encryption.indcca2InterleavedWithinQueries_of_ppt`,
  `Cslib.Crypto.Encryption.indcca2WithinQueries_of_interleavedWithinQueries`: unconditional
  bidirectional query-bounded Theorem 12.1 transfers.
* `Cslib.Crypto.Encryption.indcca2On_of_cca2WithinQueries`,
  `Cslib.Crypto.Encryption.indcca2InterleavedOn_of_cca2WithinQueries`,
  `Cslib.Crypto.Encryption.indcca2InterleavedOn_of_withinQueries`: concrete-to-asymptotic
  recovery of `INDCCA2On` and `INDCCA2InterleavedOn`.
* `Cslib.Crypto.Encryption.isQueryBounded_maulAdversary_toInterleaved`,
  `Cslib.Crypto.Encryption.advantage_interleavedCca2GameOn_maulAdversary_eq_one`,
  `Cslib.Crypto.Encryption.not_indcca2InterleavedWithin_of_maul`,
  `Cslib.Crypto.Encryption.not_indcca2InterleavedOn_of_maul`: `1`-round malleable breaks.
* `Cslib.Crypto.Encryption.advantage_cca2GameOn_leakyBitEncrypt_le`,
  `Cslib.Crypto.Encryption.isPPT_interleavedMultiLeakAdversary`,
  `Cslib.Crypto.Encryption.isQueryBounded_interleavedMultiLeakAdversary`,
  `Cslib.Crypto.Encryption.advantage_interleavedCca2GameOn_multiLeak_eq`,
  `Cslib.Crypto.Encryption.not_indcca2InterleavedWithin_leakyBitEncrypt`,
  `Cslib.Crypto.Encryption.not_indcca2Interleaved_leakyBitEncrypt_const`: unconditional
  `1CCA` vs `qR`-round interleaved multi-challenge separation (`≤ 2⁻ᵏ` vs `1 - (1 - 2⁻ᵏ)^qR`).

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 12.1 (Attack Game 12.1, Definitions 12.1–12.2,
  Theorem 12.1, pp. 467–469) and Section 12.2.1 (pp. 469–470).
-/

public section

namespace Cslib.Crypto.Encryption

open Probability Turing.MultiTapeTM
open scoped NNReal ENNReal

/-! ### 1. Hybrid Error Scale, `< 1` Criteria, and Concrete Query-Budget Predicates -/

/-- Hybrid distinguishing error `dyadicSize qRounds * ε` for a `qRounds`-round interleaved
reduction from single-challenge advantage `ε` ([BonehShoup2023], Theorem 12.1). -/
@[expose] def interleavedCCAError (qRounds : ℕ) (ε : ℝ≥0) : ℝ≥0 :=
  (dyadicSize qRounds : ℝ≥0) * ε

/-- `interleavedCCAError qRounds ε < 1` whenever `ε < (dyadicSize qRounds)⁻¹`. -/
theorem interleavedCCAError_lt_one {qRounds : ℕ} {ε : ℝ≥0}
    (hε : ε < 1 / (dyadicSize qRounds : ℝ≥0)) :
    interleavedCCAError qRounds ε < 1 := by
  unfold interleavedCCAError
  have hpos : (0 : ℝ≥0) < (dyadicSize qRounds : ℝ≥0) :=
    Nat.cast_pos.mpr (dyadicSize_pos qRounds)
  have h : (dyadicSize qRounds : ℝ≥0) * ε < (dyadicSize qRounds : ℝ≥0) *
      (1 / (dyadicSize qRounds : ℝ≥0)) := mul_lt_mul_of_pos_left hε hpos
  rwa [mul_one_div_cancel hpos.ne'] at h

/-- If `ε ≤ 1 / (dyadicSize qRounds * 2 ^ s)`, then `interleavedCCAError qRounds ε ≤ 1 / 2 ^ s`. -/
theorem interleavedCCAError_le_inv_two_pow {qRounds s : ℕ} {ε : ℝ≥0}
    (hε : ε ≤ 1 / ((dyadicSize qRounds : ℝ≥0) * 2 ^ s)) :
    interleavedCCAError qRounds ε ≤ 1 / 2 ^ s := by
  unfold interleavedCCAError
  have hpos : (0 : ℝ≥0) < (dyadicSize qRounds : ℝ≥0) :=
    Nat.cast_pos.mpr (dyadicSize_pos qRounds)
  have h2 : (0 : ℝ≥0) < 2 ^ s := pow_pos two_pos s
  calc
    (dyadicSize qRounds : ℝ≥0) * ε ≤
        (dyadicSize qRounds : ℝ≥0) * (1 / ((dyadicSize qRounds : ℝ≥0) * 2 ^ s)) :=
      mul_le_mul_of_nonneg_left hε zero_le
    _ = 1 / 2 ^ s := by
      have hne : (dyadicSize qRounds : ℝ≥0) ≠ 0 := hpos.ne'
      have hne2 : (2 : ℝ≥0) ^ s ≠ 0 := h2.ne'
      field_simp [hne, hne2]

/-- Any margin `s ≥ 1` with `ε ≤ 1 / (dyadicSize qRounds * 2 ^ s)` yields a non-vacuous
interleaved bound `< 1`. -/
theorem interleavedCCAError_lt_one_of_two_pow {qRounds s : ℕ} {ε : ℝ≥0} (hs : 1 ≤ s)
    (hε : ε ≤ 1 / ((dyadicSize qRounds : ℝ≥0) * 2 ^ s)) :
    interleavedCCAError qRounds ε < 1 :=
  (interleavedCCAError_le_inv_two_pow hε).trans_lt (by
    rw [one_div, inv_lt_one_iff₀]
    exact Or.inr (one_lt_pow₀ (by norm_num) (by omega)))

/-- Unconditional concrete per-stage decryption-query predicate for `CCA2AdversaryOf Msg` at
budget `r = (q₁, q₂)`: Phase 1 (`choose`) makes at most `q₁` queries on every `(n, pk)` and
Phase 2 (`guess`) makes at most `q₂` queries on every `(n, state, ct)`. -/
@[expose] def CCA2WithinQueries {Msg : Type} (_n : ℕ) (r : ℕ × ℕ)
    (adversary : CCA2AdversaryOf Msg) : Prop :=
  adversary.IsQueryBounded (fun _ => r.1) (fun _ => r.2)

/-- Unconditional concrete query predicate for `InterleavedCCA2AdversaryOf Msg` at budget
`r = (qRounds, qStep, qFinish)`: `numRounds n ≤ qRounds`, each adaptive round makes at most
`qStep` inner decryption queries, and `finish` makes at most `qFinish` inner decryption
queries. -/
@[expose] def InterleavedWithinQueries {Msg : Type} (_n : ℕ) :
    ℕ × ℕ × ℕ → InterleavedCCA2AdversaryOf Msg → Prop
  | (qRounds, qStep, qFinish), adversary =>
    adversary.IsQueryBounded (fun _ => qRounds) (fun _ => qStep) (fun _ => qFinish)

/-! ### 2. `0`-Round Identity, Bidirectional Concrete Query Transfers, & Asymptotic Recovery -/

/-- When an interleaved adversary runs `0` rounds at parameter `n`, `interleavedCca2GameOn`
evaluates identically under `bit = false` and `bit = true` (`forbidden` remains `[]`). -/
theorem eval_interleavedCca2GameOn_zeroRounds {Msg Out : Type}
    (valid : ℕ → List Bool → Msg → Msg → Bool) (encOut : Out ↪ List Bool)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encrypt : ℕ → List Bool → Msg → ProbComp (List Bool))
    (decrypt : ℕ → List Bool → List Bool → Option Out)
    (adversary : InterleavedCCA2AdversaryOf Msg) {n : ℕ} (h0 : adversary.numRounds n = 0) :
    ProbComp.eval
      (interleavedCca2GameOn valid encOut keyGen encrypt decrypt adversary false n) =
    ProbComp.eval
      (interleavedCca2GameOn valid encOut keyGen encrypt decrypt adversary true n) := by
  simp [interleavedCca2GameOn, h0]

/-- Concrete `0`-round interleaved CCA security: every `0`-round adversary with inner query
budgets `(qStep, qFinish)` has exact advantage `0`. -/
theorem interleavedCca2_zeroRounds_indistinguishableWithin {Msg Out : Type}
    (valid : ℕ → List Bool → Msg → Msg → Bool) (encOut : Out ↪ List Bool)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encrypt : ℕ → List Bool → Msg → ProbComp (List Bool))
    (decrypt : ℕ → List Bool → List Bool → Option Out) :
    Game.IndistinguishableWithin
      (fun adv n =>
        ProbComp.eval (interleavedCca2GameOn valid encOut keyGen encrypt decrypt adv false n))
      (fun adv n =>
        ProbComp.eval (interleavedCca2GameOn valid encOut keyGen encrypt decrypt adv true n))
      (fun n (r : ℕ × ℕ) adv => InterleavedWithinQueries n (0, r.1, r.2) adv)
      (fun _ _ => 0) := by
  intro n _ adv hQ
  have h0 : adv.numRounds n = 0 := Nat.eq_zero_of_le_zero (hQ.numRounds_le n)
  simp [eval_interleavedCca2GameOn_zeroRounds valid encOut keyGen encrypt decrypt adv h0]

/-- **Unconditional concrete forward Theorem 12.1 transfer (`1CCA → Interleaved`)**: given an
explicit supported decryption reply-length cap `decBound` and concrete `CCA2WithinQueries` bound
`ε₁`, any `InterleavedWithinQueries n (qR, qS, qF)` adversary has advantage at most
`dyadicSize qR * ε₁ n (qR * (qS + 1), qR * (qS + 1) + qF)`. -/
theorem indcca2InterleavedWithinQueries_of_indcca2WithinQueries {Msg Out : Type} [Inhabited Msg]
    {valid : ℕ → List Bool → Msg → Msg → Bool} {encOut : Out ↪ List Bool}
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encrypt : ℕ → List Bool → Msg → ProbComp (List Bool)}
    {decrypt : ℕ → List Bool → List Bool → Option Out}
    (decBound : ℕ → List Bool → ℕ)
    (hdecBound : ∀ n, ∀ keys ∈ (ProbComp.eval (keyGen n)).support,
      ∀ req, (encSilentOption encOut (decrypt n keys.2 req)).length ≤ decBound n req)
    {ε₁ : ℕ → ℕ × ℕ → ℝ≥0}
    (h1cca : Game.IndistinguishableWithin
      (fun adv n => ProbComp.eval (cca2GameOn valid encOut keyGen encrypt decrypt adv false n))
      (fun adv n => ProbComp.eval (cca2GameOn valid encOut keyGen encrypt decrypt adv true n))
      CCA2WithinQueries ε₁) :
    Game.IndistinguishableWithin
      (fun adv n =>
        ProbComp.eval (interleavedCca2GameOn valid encOut keyGen encrypt decrypt adv false n))
      (fun adv n =>
        ProbComp.eval (interleavedCca2GameOn valid encOut keyGen encrypt decrypt adv true n))
      InterleavedWithinQueries
      (fun n ⟨qR, qS, qF⟩ =>
        interleavedCCAError qR (ε₁ n (qR * (qS + 1), qR * (qS + 1) + qF))) := by
  intro n ⟨qR, qS, qF⟩ adv hQ
  rw [advantage_interleavedCca2GameOn valid encOut keyGen encrypt decrypt decBound (fun _ => qR)
    adv n (hdecBound n) (hQ.numRounds_le n)]
  have hsingleQ :
      CCA2WithinQueries n (qR * (qS + 1), qR * (qS + 1) + qF)
        (interleavedToSingle valid encrypt decBound (fun _ => qR) adv) :=
    isQueryBounded_interleavedToSingle valid encrypt decBound (fun _ => qR) hQ
  exact mul_le_mul_of_nonneg_left (h1cca n _ _ hsingleQ) zero_le

/-- Concrete `1CCA → Interleaved` query-bounded transfer discharging the decryption reply cap
automatically when `keyGen` is `IsPPTOn` and `decrypt` is `ComputableInPolyTime`. -/
theorem indcca2InterleavedWithinQueries_of_ppt {Msg Out : Type} [Inhabited Msg]
    {encOut : Out ↪ List Bool}
    {valid : ℕ → List Bool → Msg → Msg → Bool}
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encrypt : ℕ → List Bool → Msg → ProbComp (List Bool)}
    {decrypt : ℕ → List Bool → List Bool → Option Out}
    (hkeyGen : IsPPTOn encUnary (encProd encBits encBits) keyGen)
    (hdecrypt : ComputableInPolyTime (fun ⟨n, sk, ct⟩ => decrypt n sk ct)
      (encKeyedInput encBits) (encSilentOption encOut))
    {ε₁ : ℕ → ℕ × ℕ → ℝ≥0}
    (h1cca : Game.IndistinguishableWithin
      (fun adv n => ProbComp.eval (cca2GameOn valid encOut keyGen encrypt decrypt adv false n))
      (fun adv n => ProbComp.eval (cca2GameOn valid encOut keyGen encrypt decrypt adv true n))
      CCA2WithinQueries ε₁) :
    Game.IndistinguishableWithin
      (fun adv n =>
        ProbComp.eval (interleavedCca2GameOn valid encOut keyGen encrypt decrypt adv false n))
      (fun adv n =>
        ProbComp.eval (interleavedCca2GameOn valid encOut keyGen encrypt decrypt adv true n))
      InterleavedWithinQueries
      (fun n ⟨qR, qS, qF⟩ =>
        interleavedCCAError qR (ε₁ n (qR * (qS + 1), qR * (qS + 1) + qF))) := by
  obtain ⟨decBound, _, hdecBound⟩ := exists_decryption_length_bound hkeyGen hdecrypt
  exact indcca2InterleavedWithinQueries_of_indcca2WithinQueries decBound hdecBound h1cca

/-- **Unconditional concrete converse (`Interleaved → 1CCA`)**: any `InterleavedWithinQueries`
bound `εInter` transfers directly to `CCA2WithinQueries` at `(q₁, q₂) ↦ εInter n (1, q₁, q₂)`. -/
theorem indcca2WithinQueries_of_interleavedWithinQueries {Msg Out : Type}
    {valid : ℕ → List Bool → Msg → Msg → Bool} {encOut : Out ↪ List Bool}
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encrypt : ℕ → List Bool → Msg → ProbComp (List Bool)}
    {decrypt : ℕ → List Bool → List Bool → Option Out}
    {εInter : ℕ → ℕ × ℕ × ℕ → ℝ≥0}
    (hInter : Game.IndistinguishableWithin
      (fun adv n =>
        ProbComp.eval (interleavedCca2GameOn valid encOut keyGen encrypt decrypt adv false n))
      (fun adv n =>
        ProbComp.eval (interleavedCca2GameOn valid encOut keyGen encrypt decrypt adv true n))
      InterleavedWithinQueries εInter) :
    Game.IndistinguishableWithin
      (fun adv n => ProbComp.eval (cca2GameOn valid encOut keyGen encrypt decrypt adv false n))
      (fun adv n => ProbComp.eval (cca2GameOn valid encOut keyGen encrypt decrypt adv true n))
      CCA2WithinQueries (fun n r => εInter n (1, r.1, r.2)) := by
  intro n r adv hQ
  have hle := hInter n (1, r.1, r.2) adv.toInterleaved hQ.toInterleaved
  simpa only [eval_interleavedCca2GameOn_toInterleaved] using hle

/-- Clamp a `CCA2AdversaryOf Msg` outside polynomial envelopes `(Lpk, Lst, Lct)` at parameter
`n₀` so its universal query budgets are independent of adversarial input lengths while
preserving `cca2GameOn` at `n₀`. -/
private def clampCCA2Adversary {Msg : Type} [Inhabited Msg]
    (n₀ : ℕ) (Lpk Lst Lct : ℕ → ℕ) (adv : CCA2AdversaryOf Msg) : CCA2AdversaryOf Msg where
  choose n pk :=
    if n = n₀ ∧ pk.length ≤ Lpk n₀ then adv.choose n pk
    else pure { msg₀ := default, msg₁ := default, state := [] }
  guess n state ct :=
    if n = n₀ ∧ state.length ≤ Lst n₀ ∧ ct.length ≤ Lct n₀ then adv.guess n state ct
    else pure false

private theorem isQueryBounded_clampCCA2Adversary {Msg : Type} [Inhabited Msg]
    (Lpk Lst Lct q₁ q₂ : ℕ → ℕ) {adv : CCA2AdversaryOf Msg}
    (h₁ : ∀ n pk, pk.length ≤ Lpk n → (adv.choose n pk).IsQueryBounded (q₁ n))
    (h₂ : ∀ n st ct, st.length ≤ Lst n → ct.length ≤ Lct n →
      (adv.guess n st ct).IsQueryBounded (q₂ n))
    (n : ℕ) :
    CCA2WithinQueries n (q₁ n, q₂ n) (clampCCA2Adversary n Lpk Lst Lct adv) := by
  constructor
  · intro m pk
    dsimp only [clampCCA2Adversary]
    split_ifs with h
    · rcases h with ⟨rfl, hpk⟩
      exact h₁ m pk hpk
    · exact OracleComp.IsCostBounded.pure _ _
  · intro m st ct
    dsimp only [clampCCA2Adversary]
    split_ifs with h
    · rcases h with ⟨rfl, hst, hct⟩
      exact h₂ m st ct hst hct
    · exact OracleComp.IsCostBounded.pure _ _

private theorem eval_cca2GameOn_clampCCA2Adversary {Msg Out : Type} [Inhabited Msg]
    (valid : ℕ → List Bool → Msg → Msg → Bool) (encOut : Out ↪ List Bool)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encrypt : ℕ → List Bool → Msg → ProbComp (List Bool))
    (decrypt : ℕ → List Bool → List Bool → Option Out)
    (Lpk Lst Lct : ℕ → ℕ) (adv : CCA2AdversaryOf Msg) (bit : Bool) (n : ℕ)
    (hpk : ∀ keys ∈ (ProbComp.eval (keyGen n)).support, keys.1.length ≤ Lpk n)
    (hst : ∀ keys ∈ (ProbComp.eval (keyGen n)).support,
      ∀ ch, (ch, ()) ∈ (ProbComp.eval ((OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
          (cca2Phase1Oracle encOut decrypt n keys.2)) (adv.choose n keys.1)).run ())).support →
        ch.state.length ≤ Lst n)
    (hct : ∀ keys ∈ (ProbComp.eval (keyGen n)).support,
      ∀ ch, (ch, ()) ∈ (ProbComp.eval ((OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
          (cca2Phase1Oracle encOut decrypt n keys.2)) (adv.choose n keys.1)).run ())).support →
        ∀ ct ∈ (ProbComp.eval
          (encrypt n keys.1 (if bit then ch.msg₁ else ch.msg₀))).support,
          ct.length ≤ Lct n) :
    ProbComp.eval
      (cca2GameOn valid encOut keyGen encrypt decrypt
        (clampCCA2Adversary n Lpk Lst Lct adv) bit n) =
    ProbComp.eval (cca2GameOn valid encOut keyGen encrypt decrypt adv bit n) := by
  simp only [cca2GameOn, clampCCA2Adversary, ProbComp.eval_bind]
  refine PMF.bind_congr_on_support _ _ _ fun keys hkeys => ?_
  simp only [hpk keys hkeys, true_and, ↓reduceIte]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨ch, ⟨⟩⟩ hch => ?_
  by_cases hv : valid n keys.1 ch.msg₀ ch.msg₁ = true
  · simp only [hv, ↓reduceIte, ProbComp.eval_bind]
    refine PMF.bind_congr_on_support _ _ _ fun ct hctMem => ?_
    simp only [hst keys hkeys ch hch, hct keys hkeys ch hch ct hctMem, and_self, ↓reduceIte]
  · simp [hv]

private theorem exists_clampEnvelopes {Msg : Type} {encMsg : Msg ↪ List Bool}
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encrypt : ℕ → List Bool → Msg → ProbComp (List Bool)} {adv : CCA2AdversaryOf Msg}
    (hkeyGen : IsPPTOn encUnary (encProd encBits encBits) keyGen)
    (hencrypt : IsPPTOn (encKeyedInput encMsg) encBits (fun ⟨n, pk, m⟩ => encrypt n pk m))
    (hA : adv.IsPPT encMsg) :
    ∃ Lpk Lst Lct q₁ q₂ : ℕ → ℕ,
      PolynomiallyBounded q₁ ∧ PolynomiallyBounded q₂ ∧
      (∀ n keys, keys ∈ (ProbComp.eval (keyGen n)).support → keys.1.length ≤ Lpk n) ∧
      (∀ n pk (State : Type) (oracle : Unit × List Bool → StateT State PMF (List Bool)) s s' ch,
        (ch, s') ∈ (ProbOracleComp.runWith oracle (adv.choose n pk) s).support →
        pk.length ≤ Lpk n →
        ch.state.length ≤ Lst n ∧
          ∀ ct ∈ (ProbComp.eval (encrypt n pk ch.msg₀)).support ∪
            (ProbComp.eval (encrypt n pk ch.msg₁)).support, ct.length ≤ Lct n) ∧
      (∀ n pk, pk.length ≤ Lpk n → (adv.choose n pk).IsQueryBounded (q₁ n)) ∧
      (∀ n st ct, st.length ≤ Lst n → ct.length ≤ Lct n →
        (adv.guess n st ct).IsQueryBounded (q₂ n)) := by
  obtain ⟨ck, dk, hkLen⟩ := hkeyGen.length_le
  obtain ⟨ce, de, heLen⟩ := hencrypt.length_le
  obtain ⟨cc, dc, hcLen⟩ := hA.choose.on.length_le
  obtain ⟨c₁, d₁, c₂, d₂, _, _, hqb₁, hqb₂, _⟩ := hA.query_bounds
  let Lpk : ℕ → ℕ := fun n => ck * (n + 1) ^ dk
  let Lch : ℕ → ℕ := fun n => cc * (2 * n + Lpk n + 4) ^ dc
  let Lct : ℕ → ℕ := fun n => ce * (2 * n + 2 * Lpk n + Lch n + 4) ^ de
  let q₁ : ℕ → ℕ := fun n => c₁ * (n + Lpk n + 2) ^ d₁
  let q₂ : ℕ → ℕ := fun n => c₂ * (n + Lch n + Lct n + 2) ^ d₂
  have hPpk : PolynomiallyBounded Lpk :=
    (PolynomiallyBounded.const ck).mul ((PolynomiallyBounded.id.add (.const 1)).pow dk)
  have hPch : PolynomiallyBounded Lch :=
    (PolynomiallyBounded.const cc).mul
      ((((PolynomiallyBounded.const 2).mul .id |>.add hPpk).add (.const 4)).pow dc)
  refine ⟨Lpk, Lch, Lct, q₁, q₂,
    (PolynomiallyBounded.const c₁).mul
      (((PolynomiallyBounded.id.add hPpk).add (.const 2)).pow d₁),
    (PolynomiallyBounded.const c₂).mul ((((PolynomiallyBounded.id.add hPch).add
      ((PolynomiallyBounded.const ce).mul (((((PolynomiallyBounded.const 2).mul .id |>.add
        ((PolynomiallyBounded.const 2).mul hPpk)).add hPch).add (.const 4)).pow de))).add
      (.const 2)).pow d₂),
    fun n keys hkeys => (by enc_len : keys.1.length ≤ (encProd encBits encBits keys).length).trans
      (by simpa [Lpk, encUnary_apply] using hkLen n keys hkeys),
    fun n pk State oracle s s' ch hmem hpk => ?_,
    fun n pk _ => (hqb₁ n pk).mono (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)),
    fun n st ct _ _ =>
      (hqb₂ n st ct).mono (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))⟩
  have hlenPack : (encProd encUnary encBits (n, pk)).length + 1 ≤ 2 * n + Lpk n + 4 := by enc_len
  have hchLe : (encChoiceOut encMsg ch).length ≤ Lch n :=
    (hcLen (n, pk) State oracle s s' ch hmem).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlenPack _))
  refine ⟨(encChoiceOut_state_length_le encMsg ch).trans hchLe, fun ct hct => ?_⟩
  have hEncLe (m : Msg) (hctM : ct ∈ (ProbComp.eval (encrypt n pk m)).support)
      (hm : (encMsg m).length ≤ (encChoiceOut encMsg ch).length) : ct.length ≤ Lct n := by
    have hmLe : (encMsg m).length ≤ Lch n := hm.trans hchLe
    have h : ct.length ≤ ce * ((encKeyedInput encMsg (n, pk, m)).length + 1) ^ de := by
      simpa [encBits_apply] using heLen (n, pk, m) ct hctM
    have hlen : (encKeyedInput encMsg (n, pk, m)).length + 1 ≤ 2 * n + 2 * Lpk n + Lch n + 4 := by
      enc_len [encKeyedInput]
    exact h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlen _))
  rcases hct with hct | hct
  · exact hEncLe ch.msg₀ hct
      (by enc_len [encChoiceOut_apply, encChoiceOutFields, encMessagePair_apply])
  · exact hEncLe ch.msg₁ hct
      (by enc_len [encChoiceOut_apply, encChoiceOutFields, encMessagePair_apply])

/-- Recover asymptotic `INDCCA2On` from concrete `CCA2WithinQueries` security when `keyGen` and
`encrypt` are strict PPT and `ε₁ n (q₁ n, q₂ n)` is negligible for all polynomial schedules
`(q₁, q₂)`. -/
theorem indcca2On_of_cca2WithinQueries {Msg Out : Type} [Inhabited Msg]
    {valid : ℕ → List Bool → Msg → Msg → Bool}
    {encMsg : Msg ↪ List Bool} {encOut : Out ↪ List Bool}
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encrypt : ℕ → List Bool → Msg → ProbComp (List Bool)}
    {decrypt : ℕ → List Bool → List Bool → Option Out}
    (hkeyGen : IsPPTOn encUnary (encProd encBits encBits) keyGen)
    (hencrypt : IsPPTOn (encKeyedInput encMsg) encBits (fun ⟨n, pk, m⟩ => encrypt n pk m))
    {ε₁ : ℕ → ℕ × ℕ → ℝ≥0}
    (h1cca : Game.IndistinguishableWithin
      (fun adv n => ProbComp.eval (cca2GameOn valid encOut keyGen encrypt decrypt adv false n))
      (fun adv n => ProbComp.eval (cca2GameOn valid encOut keyGen encrypt decrypt adv true n))
      CCA2WithinQueries ε₁)
    (hneg : ∀ q₁ q₂ : ℕ → ℕ, PolynomiallyBounded q₁ → PolynomiallyBounded q₂ →
      Negligible (fun n => ε₁ n (q₁ n, q₂ n))) :
    INDCCA2On valid encMsg encOut keyGen encrypt decrypt := by
  intro adv hA
  obtain ⟨Lpk, Lst, Lct, q₁, q₂, hPq₁, hPq₂, hpk, hch, hqb₁, hqb₂⟩ :=
    exists_clampEnvelopes hkeyGen hencrypt hA
  have hcl := hneg q₁ q₂ hPq₁ hPq₂
  refine negligible_of_le hcl fun n => ?_
  have heq (bit : Bool) :
      ProbComp.eval (cca2GameOn valid encOut keyGen encrypt decrypt
        (clampCCA2Adversary n Lpk Lst Lct adv) bit n) =
      ProbComp.eval (cca2GameOn valid encOut keyGen encrypt decrypt adv bit n) := by
    refine eval_cca2GameOn_clampCCA2Adversary valid encOut keyGen encrypt decrypt Lpk Lst Lct adv
      bit n (hpk n) (fun keys hkeys ch hmem => ?_) (fun keys hkeys ch hmem ct hctMem => ?_)
    · rw [ProbOracleComp.eval_run_interpret_eq_runWith] at hmem
      exact (hch n keys.1 Unit _ () () ch hmem (hpk n keys hkeys)).1
    · rw [ProbOracleComp.eval_run_interpret_eq_runWith] at hmem
      have hctU := (hch n keys.1 Unit _ () () ch hmem (hpk n keys hkeys)).2
      cases bit
      · exact hctU ct (Or.inl hctMem)
      · exact hctU ct (Or.inr hctMem)
  change Game.advantage
      (ProbComp.eval (cca2GameOn valid encOut keyGen encrypt decrypt adv false n))
      (ProbComp.eval (cca2GameOn valid encOut keyGen encrypt decrypt adv true n)) ≤ _
  rw [← heq false, ← heq true]
  exact h1cca n (q₁ n, q₂ n) (clampCCA2Adversary n Lpk Lst Lct adv)
    (isQueryBounded_clampCCA2Adversary Lpk Lst Lct q₁ q₂ hqb₁ hqb₂ n)

/-- Recover asymptotic `INDCCA2InterleavedOn` from concrete `CCA2WithinQueries` security under
strict PPT scheme components via `indcca2On_of_cca2WithinQueries` and Theorem 12.1. -/
theorem indcca2InterleavedOn_of_cca2WithinQueries {Msg Out : Type} [Inhabited Msg]
    {valid : ℕ → List Bool → Msg → Msg → Bool}
    {encMsg : Msg ↪ List Bool} {encOut : Out ↪ List Bool}
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encrypt : ℕ → List Bool → Msg → ProbComp (List Bool)}
    {decrypt : ℕ → List Bool → List Bool → Option Out}
    (hvalid : ComputableInPolyTime (fun ⟨n, pk, m₀, m₁⟩ => valid n pk m₀ m₁)
      (encChallengePairInput encMsg) encBool)
    (hkeyGen : IsPPTOn encUnary (encProd encBits encBits) keyGen)
    (hencrypt : IsPPTOn (encKeyedInput encMsg) encBits (fun ⟨n, pk, m⟩ => encrypt n pk m))
    (hdecrypt : ComputableInPolyTime (fun ⟨n, sk, ct⟩ => decrypt n sk ct)
      (encKeyedInput encBits) (encSilentOption encOut))
    {ε₁ : ℕ → ℕ × ℕ → ℝ≥0}
    (h1cca : Game.IndistinguishableWithin
      (fun adv n => ProbComp.eval (cca2GameOn valid encOut keyGen encrypt decrypt adv false n))
      (fun adv n => ProbComp.eval (cca2GameOn valid encOut keyGen encrypt decrypt adv true n))
      CCA2WithinQueries ε₁)
    (hneg : ∀ q₁ q₂ : ℕ → ℕ, PolynomiallyBounded q₁ → PolynomiallyBounded q₂ →
      Negligible (fun n => ε₁ n (q₁ n, q₂ n))) :
    INDCCA2InterleavedOn valid encMsg encOut keyGen encrypt decrypt :=
  (indcca2On_of_cca2WithinQueries hkeyGen hencrypt h1cca hneg).indcca2InterleavedOn
    hvalid hkeyGen hencrypt hdecrypt

/-- Recover asymptotic `INDCCA2InterleavedOn` directly from concrete `InterleavedWithinQueries`
security when `εInter n (1, q₁ n, q₂ n)` is negligible for all polynomial `(q₁, q₂)`. -/
theorem indcca2InterleavedOn_of_withinQueries {Msg Out : Type} [Inhabited Msg]
    {valid : ℕ → List Bool → Msg → Msg → Bool}
    {encMsg : Msg ↪ List Bool} {encOut : Out ↪ List Bool}
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encrypt : ℕ → List Bool → Msg → ProbComp (List Bool)}
    {decrypt : ℕ → List Bool → List Bool → Option Out}
    (hvalid : ComputableInPolyTime (fun ⟨n, pk, m₀, m₁⟩ => valid n pk m₀ m₁)
      (encChallengePairInput encMsg) encBool)
    (hkeyGen : IsPPTOn encUnary (encProd encBits encBits) keyGen)
    (hencrypt : IsPPTOn (encKeyedInput encMsg) encBits (fun ⟨n, pk, m⟩ => encrypt n pk m))
    (hdecrypt : ComputableInPolyTime (fun ⟨n, sk, ct⟩ => decrypt n sk ct)
      (encKeyedInput encBits) (encSilentOption encOut))
    {εInter : ℕ → ℕ × ℕ × ℕ → ℝ≥0}
    (hInter : Game.IndistinguishableWithin
      (fun adv n =>
        ProbComp.eval (interleavedCca2GameOn valid encOut keyGen encrypt decrypt adv false n))
      (fun adv n =>
        ProbComp.eval (interleavedCca2GameOn valid encOut keyGen encrypt decrypt adv true n))
      InterleavedWithinQueries εInter)
    (hneg : ∀ q₁ q₂ : ℕ → ℕ, PolynomiallyBounded q₁ → PolynomiallyBounded q₂ →
      Negligible (fun n => εInter n (1, q₁ n, q₂ n))) :
    INDCCA2InterleavedOn valid encMsg encOut keyGen encrypt decrypt :=
  indcca2InterleavedOn_of_cca2WithinQueries hvalid hkeyGen hencrypt hdecrypt
    (indcca2WithinQueries_of_interleavedWithinQueries hInter) hneg

/-! ### 3. `1`-Round Malleability Breaks in `interleavedCca2GameOn` -/

/-- Embedding `maulAdversary msg₀ msg₁ maul target` via `.toInterleaved` yields a `1`-round
interleaved attacker with `0` step decryption queries and `1` finalization decryption query. -/
theorem isQueryBounded_maulAdversary_toInterleaved {Msg : Type} (msg₀ msg₁ : ℕ → List Bool → Msg)
    (maul : ℕ → List Bool → List Bool → List Bool) (target : ℕ → List Bool → List Bool) :
    (maulAdversary msg₀ msg₁ maul target).toInterleaved.IsQueryBounded
      (fun _ => 1) (fun _ => 0) (fun _ => 1) :=
  (isQueryBounded_maulAdversary msg₀ msg₁ maul target).toInterleaved

/-- Under the malleability hypotheses of `eval_cca2GameOn_maulAdversary`, the `1`-round
interleaved attacker `(maulAdversary msg₀ msg₁ maul target).toInterleaved` achieves exact
advantage `1` in `interleavedCca2GameOn`. -/
theorem advantage_interleavedCca2GameOn_maulAdversary_eq_one {Msg Out : Type}
    {valid : ℕ → List Bool → Msg → Msg → Bool} {encOut : Out ↪ List Bool}
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encrypt : ℕ → List Bool → Msg → ProbComp (List Bool)}
    {decrypt : ℕ → List Bool → List Bool → Option Out}
    {msg₀ msg₁ : ℕ → List Bool → Msg} {maul : ℕ → List Bool → List Bool → List Bool}
    {target : ℕ → List Bool → List Bool} {n : ℕ}
    (hvalid : ∀ keys ∈ (ProbComp.eval (keyGen n)).support,
      valid n keys.1 (msg₀ n keys.1) (msg₁ n keys.1) = true)
    (hmaul : ∀ bit, ∀ keys ∈ (ProbComp.eval (keyGen n)).support,
      ∀ ct ∈ (ProbComp.eval
        (encrypt n keys.1 (if bit then msg₁ n keys.1 else msg₀ n keys.1))).support,
        maul n keys.1 ct ≠ ct ∧
          (encSilentOption encOut (decrypt n keys.2 (maul n keys.1 ct)) = target n keys.1 ↔
            bit = true)) :
    Game.advantage
      (ProbComp.eval (interleavedCca2GameOn valid encOut keyGen encrypt decrypt
        (maulAdversary msg₀ msg₁ maul target).toInterleaved false n))
      (ProbComp.eval (interleavedCca2GameOn valid encOut keyGen encrypt decrypt
        (maulAdversary msg₀ msg₁ maul target).toInterleaved true n)) = 1 := by
  simpa only [eval_interleavedCca2GameOn_toInterleaved] using
    advantage_cca2GameOn_maulAdversary hvalid hmaul

/-- Any concrete interleaved security class admitting
`(maulAdversary msg₀ msg₁ maul target).toInterleaved` at `(n, r)` fails whenever `ε n r < 1`. -/
theorem not_indcca2InterleavedWithin_of_maul {Msg Out : Type} {Resource : Type*}
    {Within : ℕ → Resource → InterleavedCCA2AdversaryOf Msg → Prop}
    {ε : ℕ → Resource → ℝ≥0}
    {valid : ℕ → List Bool → Msg → Msg → Bool} {encOut : Out ↪ List Bool}
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encrypt : ℕ → List Bool → Msg → ProbComp (List Bool)}
    {decrypt : ℕ → List Bool → List Bool → Option Out}
    {msg₀ msg₁ : ℕ → List Bool → Msg} {maul : ℕ → List Bool → List Bool → List Bool}
    {target : ℕ → List Bool → List Bool} {n : ℕ} {r : Resource}
    (hW : Within n r (maulAdversary msg₀ msg₁ maul target).toInterleaved) (hε : ε n r < 1)
    (hvalid : ∀ keys ∈ (ProbComp.eval (keyGen n)).support,
      valid n keys.1 (msg₀ n keys.1) (msg₁ n keys.1) = true)
    (hmaul : ∀ bit, ∀ keys ∈ (ProbComp.eval (keyGen n)).support,
      ∀ ct ∈ (ProbComp.eval
        (encrypt n keys.1 (if bit then msg₁ n keys.1 else msg₀ n keys.1))).support,
        maul n keys.1 ct ≠ ct ∧
          (encSilentOption encOut (decrypt n keys.2 (maul n keys.1 ct)) = target n keys.1 ↔
            bit = true)) :
    ¬ Game.IndistinguishableWithin
      (fun adv k =>
        ProbComp.eval (interleavedCca2GameOn valid encOut keyGen encrypt decrypt adv false k))
      (fun adv k =>
        ProbComp.eval (interleavedCca2GameOn valid encOut keyGen encrypt decrypt adv true k))
      Within ε :=
  Game.IndistinguishableWithin.not_of_lt n r _ hW
    (by simpa only [advantage_interleavedCca2GameOn_maulAdversary_eq_one hvalid hmaul] using hε)

/-- Under polynomial-time malleability components, `INDCCA2InterleavedOn` fails. -/
theorem not_indcca2InterleavedOn_of_maul {Msg Out : Type}
    {valid : ℕ → List Bool → Msg → Msg → Bool} {encMsg : Msg ↪ List Bool}
    {encOut : Out ↪ List Bool} {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encrypt : ℕ → List Bool → Msg → ProbComp (List Bool)}
    {decrypt : ℕ → List Bool → List Bool → Option Out}
    {msg₀ msg₁ : ℕ → List Bool → Msg} {maul : ℕ → List Bool → List Bool → List Bool}
    {target : ℕ → List Bool → List Bool}
    (hmsg₀ : ComputableInPolyTime (fun ⟨n, pk⟩ => msg₀ n pk) (encProd encUnary encBits) encMsg)
    (hmsg₁ : ComputableInPolyTime (fun ⟨n, pk⟩ => msg₁ n pk) (encProd encUnary encBits) encMsg)
    (hmaulPoly : ComputableInPolyTime (fun ⟨n, pk, ct⟩ => maul n pk ct) encGuessInput encBits)
    (htarget : ComputableInPolyTime (fun ⟨n, pk⟩ => target n pk) (encProd encUnary encBits)
      encBits)
    (hvalid : ∀ n, ∀ keys ∈ (ProbComp.eval (keyGen n)).support,
      valid n keys.1 (msg₀ n keys.1) (msg₁ n keys.1) = true)
    (hmaul : ∀ n bit, ∀ keys ∈ (ProbComp.eval (keyGen n)).support,
      ∀ ct ∈ (ProbComp.eval
        (encrypt n keys.1 (if bit then msg₁ n keys.1 else msg₀ n keys.1))).support,
        maul n keys.1 ct ≠ ct ∧
          (encSilentOption encOut (decrypt n keys.2 (maul n keys.1 ct)) = target n keys.1 ↔
            bit = true)) :
    ¬ INDCCA2InterleavedOn valid encMsg encOut keyGen encrypt decrypt := by
  intro hInter
  exact not_indcca2On_of_maulAdversary hmsg₀ hmsg₁ hmaulPoly htarget hvalid hmaul hInter.indcca2On

/-! ### 4. Multi-Round Challenge Amplification Separation (`≤ 2⁻ᵏ` vs `1 - (1 - 2⁻ᵏ)^qR`) -/

private def cca2ToCPAWithNullDecrypt {Msg Out : Type} (encOut : Out ↪ List Bool)
    (adv : CCA2AdversaryOf Msg) : AdversaryOf Msg where
  choose n pk := Prod.fst <$> (OracleComp.interpret
    (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
      (cca2Phase1Oracle encOut (fun _ _ _ => none) n [])) (adv.choose n pk)).run ()
  guess n state ct := Prod.fst <$> (OracleComp.interpret
    (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
      (cca2Phase2Oracle encOut (fun _ _ _ => none) n [] ct)) (adv.guess n state ct)).run ()

private theorem eval_cca2GameOn_nullDecrypt_eq_gameOn {Msg Out : Type} (encOut : Out ↪ List Bool)
    (valid : ℕ → List Bool → Msg → Msg → Bool)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encrypt : ℕ → List Bool → Msg → ProbComp (List Bool))
    (adv : CCA2AdversaryOf Msg) (bit : Bool) (n : ℕ)
    (hsk : ∀ keys ∈ (ProbComp.eval (keyGen n)).support, keys.2 = []) :
    ProbComp.eval (cca2GameOn valid encOut keyGen encrypt (fun _ _ _ => none) adv bit n) =
    ProbComp.eval (gameOn valid keyGen encrypt (cca2ToCPAWithNullDecrypt encOut adv) bit n) := by
  simp only [cca2GameOn, gameOn, cca2ToCPAWithNullDecrypt, ProbComp.eval_bind]
  refine PMF.bind_congr_on_support _ _ _ fun keys hkeys => ?_
  have hs := hsk keys hkeys
  simp only [hs, ProbComp.eval_map, PMF.bind_map]
  refine PMF.bind_congr_on_support _ _ _ fun ch _ => ?_
  dsimp only [Function.comp_def]
  by_cases hv : valid n keys.1 ch.1.msg₀ ch.1.msg₁
  · cases bit <;> simp [hv, ProbComp.eval_bind, ProbComp.eval_map]
  · simp [hv]

/-- **Unconditional single-challenge 1CCA upper bound for `(leakyKeyGen, leakyBitEncrypt k,
constDecrypt)`**: EVERY `1CCA` adversary (regardless of runtime or decryption query count) has
distinguishing advantage at most `((2 : ℝ≥0) ^ k)⁻¹`. -/
theorem advantage_cca2GameOn_leakyBitEncrypt_le (k : ℕ)
    (valid : ℕ → List Bool → Bool → Bool → Bool) (adv : CCA2Adversary) (n : ℕ) :
    Game.advantage
      (ProbComp.eval
        (cca2GameOn valid encBool leakyKeyGen (leakyBitEncrypt k) (fun _ _ _ => none) adv false n))
      (ProbComp.eval
        (cca2GameOn valid encBool leakyKeyGen (leakyBitEncrypt k) (fun _ _ _ => none) adv true n)) ≤
      ((2 : ℝ≥0) ^ k)⁻¹ := by
  have hsk : ∀ keys ∈ (ProbComp.eval (leakyKeyGen n)).support, keys.2 = [] := by
    intro keys hk
    have hk' : keys = ([], []) := by simpa [leakyKeyGen] using hk
    rw [hk']
  rw [eval_cca2GameOn_nullDecrypt_eq_gameOn encBool valid leakyKeyGen (leakyBitEncrypt k) adv
      false n hsk,
    eval_cca2GameOn_nullDecrypt_eq_gameOn encBool valid leakyKeyGen (leakyBitEncrypt k) adv
      true n hsk]
  exact leakyBitEncrypt_singleChallenge_indistinguishableWithin k valid n () _ trivial

/-- Strict-PPT `0`-decryption-query `qR`-round interleaved attacker against `leakyBitEncrypt k`:
each round submits `.challenge false true` and carries `[hit]` in its state word once `[true]` is
observed (`lastReply == [true, true]`). -/
@[expose] def interleavedMultiLeakAdversary (qR : ℕ → ℕ) : InterleavedCCA2Adversary where
  numRounds := qR
  step _ _ state lastReply :=
    pure (.challenge false true, [state.headD false || (lastReply == [true, true])])
  finish _ _ state lastReply :=
    pure (state.headD false || (lastReply == [true, true]))

/-- Uniform strict oracle PPT certificate for `interleavedMultiLeakAdversary qR` whenever `qR` is
computable in polynomial time on unary `n`. -/
theorem isPPT_interleavedMultiLeakAdversary {qR : ℕ → ℕ}
    (hqR : ComputableInPolyTime qR encUnary encUnary) :
    (interleavedMultiLeakAdversary qR).IsPPT where
  numRounds := hqR
  step := by realize_ppt [interleavedMultiLeakAdversary]
  finish := by realize_ppt [interleavedMultiLeakAdversary]
  step_length_le := by
    refine ⟨(encProd (encCCAQuery encBool) encBits (.challenge false true, [true])).length + 1,
      0, fun n pk state lastReply out hout => ?_⟩
    have hout' :
        out = (.challenge false true, [state.headD false || (lastReply == [true, true])]) := by
      simpa [interleavedMultiLeakAdversary] using hout
    subst hout'
    simp only [length_encProd, encCCAQuery_apply, CCAQuery.toOptionPair, encSilentOption,
      encBits_apply, Nat.pow_zero, Nat.mul_one]
    cases state.headD false || (lastReply == [true, true]) <;> decide

/-- `interleavedMultiLeakAdversary qR` executes at most `qR n` rounds and makes `0` decryption
queries in every round and in `finish`. -/
theorem isQueryBounded_interleavedMultiLeakAdversary (qR : ℕ → ℕ) :
    (interleavedMultiLeakAdversary qR).IsQueryBounded qR (fun _ => 0) (fun _ => 0) where
  numRounds_le _ := le_rfl
  step _ _ _ _ := OracleComp.IsCostBounded.pure _ 0
  finish _ _ _ _ := OracleComp.IsCostBounded.pure _ 0

private theorem eval_leakyRoundStep (qR : ℕ → ℕ) (k n : ℕ) (bit bNext : Bool)
    (st : InterleavedLoopState)
    (hb : (st.state.headD false || (st.lastReply == [true, true])) = bNext) :
    ProbComp.eval (interleavedRoundStep (fun _ _ _ _ => true) encBool (leakyBitEncrypt k)
      (fun _ _ _ => none) (interleavedMultiLeakAdversary qR) n [] [] bit st) =
    (ProbComp.eval (leakyBitEncrypt k n [] bit)).map
      (fun ct => (⟨[bNext], true :: ct, ct :: st.forbidden⟩ : InterleavedLoopState)) := by
  have hb' : (st.state.head?.getD false || (st.lastReply == [true, true])) = bNext := by
    rw [← List.headD_eq_head?_getD]; exact hb
  simp [interleavedRoundStep, interleavedMultiLeakAdversary, interleavedCcaFunctionOracle,
    interleavedCcaOracle, encodeCCAResponseWord, hb']

private theorem eval_leakyRound_false (qR : ℕ → ℕ) (k n q : ℕ) (st : InterleavedLoopState)
    (hst : st.state.headD false = false) (hrep : st.lastReply ≠ [true, true]) :
    ∀ s ∈ (ProbComp.eval (OracleComp.iterate q
      (interleavedRoundStep (fun _ _ _ _ => true) encBool (leakyBitEncrypt k)
        (fun _ _ _ => none) (interleavedMultiLeakAdversary qR) n [] [] false) st)).support,
      s.state.headD false = false ∧ s.lastReply ≠ [true, true] := by
  induction q generalizing st with
  | zero => intro s hs; supp_cases hs [OracleComp.iterate_zero]; exact ⟨hst, hrep⟩
  | succ q ih =>
    intro s hs; supp_cases hs [OracleComp.iterate_succ] with ⟨mid, hmid, hstep⟩
    have hm := ih st hst hrep mid hmid
    rw [eval_leakyRoundStep qR k n false false mid
      (by rw [hm.1, beq_eq_false_iff_ne.mpr hm.2]; rfl), PMF.mem_support_map_iff] at hstep
    rcases hstep with ⟨ct, hct, rfl⟩
    have ⟨w, _, hwEq⟩ : ∃ w ∈ (BitString.uniformList k).support,
        (if w = List.replicate k false then [false] else []) = ct := by
      simpa [leakyBitEncrypt] using hct
    subst hwEq; exact ⟨rfl, by by_cases hw : w = List.replicate k false <;> simp [hw]⟩

private theorem eval_leakyRound_true_hit (qR : ℕ → ℕ) (k n q : ℕ) (st : InterleavedLoopState)
    (hhit : st.state.headD false = true ∨ st.lastReply = [true, true]) :
    ((ProbComp.eval (OracleComp.iterate q
      (interleavedRoundStep (fun _ _ _ _ => true) encBool (leakyBitEncrypt k)
        (fun _ _ _ => none) (interleavedMultiLeakAdversary qR) n [] [] true) st)).bind
      fun s => PMF.pure (s.state.headD false || (s.lastReply == [true, true]))) false = 0 := by
  induction q generalizing st with
  | zero =>
    have hb : (st.state.headD false || (st.lastReply == [true, true])) = true := by
      rcases hhit with h | h <;> [rw [h]; rw [h]] <;> simp
    have hb' : (st.state.head?.getD false || (st.lastReply == [true, true])) = true := by
      rw [← List.headD_eq_head?_getD]; exact hb
    simp [OracleComp.iterate_zero, hb']
  | succ q ih =>
    have hb : (st.state.headD false || (st.lastReply == [true, true])) = true := by
      rcases hhit with h | h <;> [rw [h]; rw [h]] <;> simp
    rw [OracleComp.iterate_succ_bind, ProbComp.eval_bind, PMF.bind_bind,
      eval_leakyRoundStep qR k n true true st hb, PMF.bind_map, PMF.bind_apply, tsum_eq_zero_iff]
    intro ct
    exact mul_eq_zero_of_right _ (ih ⟨[true], true :: ct, ct :: st.forbidden⟩ (Or.inl rfl))

private theorem eval_leakyBit_true_apply_hit (k n : ℕ) (f : List Bool → PMF Bool) :
    ((ProbComp.eval (leakyBitEncrypt k n [] true)).bind f) false =
      ((2 : ℝ≥0∞) ^ k)⁻¹ * f [true] false + (1 - ((2 : ℝ≥0∞) ^ k)⁻¹) * f [] false := by
  let z0 : Fin k → Bool := fun _ => false
  rw [leakyBitEncrypt, ProbComp.eval_bind, BitString.eval_sampleList, PMF.bind_bind,
    BitString.uniformList, PMF.map]
  simp only [ProbComp.eval_pure, Function.comp_def, PMF.bind_bind, PMF.pure_bind,
    PMF.bind_apply, PMF.uniformOfFintype_apply, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, tsum_fintype]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ z0)]
  have h0 : List.ofFn z0 = List.replicate k false := by simp [z0]
  simp only [h0, beq_self_eq_true, ↓reduceIte]
  congr 1
  have hcongr : ∑ r ∈ Finset.univ.erase z0,
      ((2 : ℝ≥0∞) ^ k)⁻¹ * f (if List.ofFn r == List.replicate k false then [true] else []) false =
      ((Finset.univ.erase z0).card : ℝ≥0∞) * (((2 : ℝ≥0∞) ^ k)⁻¹ * f [] false) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hne : List.ofFn r ≠ List.replicate k false := fun heq =>
      (Finset.mem_erase.mp hr).1 (List.ofFn_injective (heq.trans h0.symm))
    simp [hne]
  have hsub : ((2 ^ k - 1 : ℕ) : ℝ≥0∞) = (2 : ℝ≥0∞) ^ k - 1 := by
    have h1 := congrArg (Nat.cast : ℕ → ℝ≥0∞) (Nat.sub_add_cancel (Nat.one_le_two_pow (n := k)))
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat] at h1
    exact (ENNReal.sub_eq_of_eq_add ENNReal.one_ne_top h1.symm).symm
  rw [hcongr, Finset.card_erase_of_mem (Finset.mem_univ z0), Finset.card_univ, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin, hsub, ← mul_assoc,
    ENNReal.sub_mul (fun _ _ => ENNReal.inv_ne_top.mpr (pow_ne_zero k two_ne_zero)), one_mul,
    ENNReal.mul_inv_cancel (pow_ne_zero k two_ne_zero) (ENNReal.pow_ne_top (by norm_num))]

private theorem eval_leakyRound_true_miss (qR : ℕ → ℕ) (k n q : ℕ) (st : InterleavedLoopState)
    (hst : st.state.headD false = false) (hrep : st.lastReply ≠ [true, true]) :
    ((ProbComp.eval (OracleComp.iterate q
      (interleavedRoundStep (fun _ _ _ _ => true) encBool (leakyBitEncrypt k)
        (fun _ _ _ => none) (interleavedMultiLeakAdversary qR) n [] [] true) st)).bind
      fun s => PMF.pure (s.state.headD false || (s.lastReply == [true, true]))) false =
      ((1 - ((2 : ℝ≥0) ^ k)⁻¹ : ℝ≥0) : ℝ≥0∞) ^ q := by
  induction q generalizing st with
  | zero =>
    have hb : (st.state.headD false || (st.lastReply == [true, true])) = false := by
      rw [hst, beq_eq_false_iff_ne.mpr hrep]; rfl
    have hb' : (st.state.head?.getD false || (st.lastReply == [true, true])) = false := by
      rw [← List.headD_eq_head?_getD]; exact hb
    simp [OracleComp.iterate_zero, hb']
  | succ q ih =>
    rw [OracleComp.iterate_succ_bind, ProbComp.eval_bind, PMF.bind_bind,
      eval_leakyRoundStep qR k n true false st (by rw [hst, beq_eq_false_iff_ne.mpr hrep]; rfl),
      PMF.bind_map]
    dsimp only [Function.comp_def]
    rw [eval_leakyBit_true_apply_hit, eval_leakyRound_true_hit qR k n q _ (Or.inr rfl), mul_zero,
      zero_add, ih _ rfl (by simp)]
    rw [show (1 - ((2 : ℝ≥0∞) ^ k)⁻¹) = ((1 - ((2 : ℝ≥0) ^ k)⁻¹ : ℝ≥0) : ℝ≥0∞) by
      rw [ENNReal.coe_sub, ENNReal.coe_one, ENNReal.coe_inv (pow_ne_zero k (by norm_num))]; rfl,
      ← pow_succ']

/-- Exact `qR n`-round interleaved multi-challenge advantage of `interleavedMultiLeakAdversary qR`
against `(leakyKeyGen, leakyBitEncrypt k, constDecrypt)`: `1 - (1 - 2⁻ᵏ) ^ qR n`. -/
theorem advantage_interleavedCca2GameOn_multiLeak_eq (k : ℕ) (qR : ℕ → ℕ) (n : ℕ) :
    Game.advantage
      (ProbComp.eval (interleavedCca2Game encBool leakyKeyGen (leakyBitEncrypt k)
        (fun _ _ _ => none) (interleavedMultiLeakAdversary qR) false n))
      (ProbComp.eval (interleavedCca2Game encBool leakyKeyGen (leakyBitEncrypt k)
        (fun _ _ _ => none) (interleavedMultiLeakAdversary qR) true n)) =
      1 - (1 - ((2 : ℝ≥0) ^ k)⁻¹) ^ qR n := by
  let p0 : Game := ProbComp.eval (interleavedCca2Game encBool leakyKeyGen (leakyBitEncrypt k)
    (fun _ _ _ => none) (interleavedMultiLeakAdversary qR) false n)
  let p1 : Game := ProbComp.eval (interleavedCca2Game encBool leakyKeyGen (leakyBitEncrypt k)
    (fun _ _ _ => none) (interleavedMultiLeakAdversary qR) true n)
  have hp0 : p0 true = 0 := by
    change (ProbComp.eval (interleavedCca2Game encBool leakyKeyGen (leakyBitEncrypt k)
      (fun _ _ _ => none) (interleavedMultiLeakAdversary qR) false n)) true = 0
    rw [PMF.apply_eq_zero_iff]
    intro hmem
    supp_cases hmem [interleavedCca2Game, interleavedCca2GameOn, leakyKeyGen,
      interleavedMultiLeakAdversary] with ⟨st, hst, htrue⟩
    have hno := eval_leakyRound_false qR k n (qR n) initInterleavedLoopState rfl
      (by simp [initInterleavedLoopState]) st hst
    have hno1 : st.state.head?.getD false = false := by
      rw [← List.headD_eq_head?_getD]; exact hno.1
    simp [hno1, beq_eq_false_iff_ne.mpr hno.2] at htrue
  have hp0_succ : p0.succProbability = 0 := by simp [Game.succProbability, hp0]
  have hp1_false : p1 false = (((1 - ((2 : ℝ≥0) ^ k)⁻¹ : ℝ≥0) ^ qR n : ℝ≥0) : ℝ≥0∞) := by
    change (ProbComp.eval (interleavedCca2Game encBool leakyKeyGen (leakyBitEncrypt k)
      (fun _ _ _ => none) (interleavedMultiLeakAdversary qR) true n)) false = _
    simpa [interleavedCca2Game, interleavedCca2GameOn, leakyKeyGen,
      interleavedMultiLeakAdversary, runWith_norm, pmf_norm, ENNReal.coe_pow] using
      eval_leakyRound_true_miss qR k n (qR n) initInterleavedLoopState rfl
        (by simp [initInterleavedLoopState])
  have hp1_fail : p1.failProbability = (1 - ((2 : ℝ≥0) ^ k)⁻¹) ^ qR n := by
    rw [Game.failProbability, hp1_false, ENNReal.toNNReal_coe]
  have hp1_succ : p1.succProbability = 1 - (1 - ((2 : ℝ≥0) ^ k)⁻¹) ^ qR n :=
    eq_tsub_of_add_eq ((hp1_fail ▸ Game.succProbability_add_failProbability p1))
  change Game.advantage p0 p1 = _
  rw [← NNReal.coe_inj, Game.coe_advantage, hp0_succ, hp1_succ, NNReal.coe_zero, zero_sub,
    abs_neg, abs_of_nonneg (NNReal.coe_nonneg _)]

/-- Any concrete interleaved class admitting `interleavedMultiLeakAdversary qR` at `(n, r)`
cannot satisfy `Game.IndistinguishableWithin` on `(leakyKeyGen, leakyBitEncrypt k, constDecrypt)`
with error `ε n r < 1 - (1 - 2⁻ᵏ) ^ qR n`. -/
theorem not_indcca2InterleavedWithin_leakyBitEncrypt {Resource : Type*}
    {Within : ℕ → Resource → InterleavedCCA2Adversary → Prop} {ε : ℕ → Resource → ℝ≥0}
    (k : ℕ) (qR : ℕ → ℕ) {n : ℕ} {r : Resource}
    (hW : Within n r (interleavedMultiLeakAdversary qR))
    (hε : ε n r < 1 - (1 - ((2 : ℝ≥0) ^ k)⁻¹) ^ qR n) :
    ¬ Game.IndistinguishableWithin
      (fun adv m => ProbComp.eval (interleavedCca2Game encBool leakyKeyGen (leakyBitEncrypt k)
        (fun _ _ _ => none) adv false m))
      (fun adv m => ProbComp.eval (interleavedCca2Game encBool leakyKeyGen (leakyBitEncrypt k)
        (fun _ _ _ => none) adv true m))
      Within ε :=
  Game.IndistinguishableWithin.not_of_lt n r _ hW
    (by simpa only [advantage_interleavedCca2GameOn_multiLeak_eq] using hε)

/-- For every fixed constant `k`, `(leakyKeyGen, leakyBitEncrypt k, constDecrypt)` violates
asymptotic `INDCCA2Interleaved` (even though every unbounded `1CCA` adversary has advantage at
most `2⁻ᵏ`). -/
theorem not_indcca2Interleaved_leakyBitEncrypt_const (k : ℕ) :
    ¬ INDCCA2Interleaved leakyKeyGen (leakyBitEncrypt k) (fun _ _ _ => none) := by
  intro hsec
  have hneg := hsec (interleavedMultiLeakAdversary (fun _ => 1))
    (isPPT_interleavedMultiLeakAdversary (ComputableInPolyTime.const 1))
  have hsub : (1 : ℝ≥0) - (1 - ((2 : ℝ≥0) ^ k)⁻¹) = ((2 : ℝ≥0) ^ k)⁻¹ :=
    tsub_tsub_cancel_of_le (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num)))
  simp only [advantage_interleavedCca2GameOn_multiLeak_eq, pow_one, hsub] at hneg
  exact not_negligible_const (inv_ne_zero (pow_ne_zero k two_ne_zero)) hneg

end Cslib.Crypto.Encryption
