/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Encryption.CCA.Interleaved
public import CslibFrontier.Crypto.Computational.Encryption.CCA.Malleability
public import CslibFrontier.Crypto.Computational.Encryption.CCA.Multi
public import CslibFrontier.Crypto.Computational.Encryption.CCA.NonAdaptive
public import CslibFrontier.Crypto.Computational.Encryption.CCA.Sloppy
public import CslibFrontier.Crypto.Game.Concrete
-- `import all`: inspects private `interleavedOpenRoundStep`, state decoder, and reducers to
-- certify query budgets of `toMulti`, `interleavedToSingle`, `maulAdversary`, `sloppyAdversary`.
import all CslibFrontier.Crypto.Computational.Encryption.CCA
import all CslibFrontier.Crypto.Computational.Encryption.CCA.Interleaved
import all CslibFrontier.Crypto.Computational.Encryption.CCA.Malleability
import all CslibFrontier.Crypto.Computational.Encryption.CCA.Sloppy
import CslibFrontier.Languages.Probabilistic.QueryCount.Iterate
import CslibFrontier.Tactic.PolyTime

/-!
# Concrete security reductions for chosen-ciphertext encryption

Lifts the concrete game equivalence and advantage theorems of `CCA`, `CCA.Multi`,
`CCA.Interleaved`, `CCA.NonAdaptive`, `CCA.Malleability`, and `CCA.Sloppy` to explicit
`Game.IndistinguishableWithin` bounds tracking strict oracle PPT admissibility and explicit
decryption-query and challenge-round budgets:

* Query-budget monotonicity (`IsQueryBounded.mono`) and adapter query bounds (`toInterleaved`,
  `interleavedToSingle`, `maulAdversary`, `sloppyAdversary`).
* Batch multi-challenge IND-CCA2 (`cca2MultiGameOn_indistinguishableWithin_of_single`) with
  concrete factor `dyadicSize (Q n)` from `1CCA`, and zero-loss backward transfer
  (`cca2GameOn_indistinguishableWithin_of_multi`).
* Adaptive interleaved multi-challenge IND-CCA2
  (`interleavedCca2GameOn_indistinguishableWithin_of_single`, Boneh–Shoup Theorem 12.1) with
  concrete factor `dyadicSize (Q n)` and Phase 1 / Phase 2 query preservation, plus zero-loss
  backward transfer (`cca2GameOn_indistinguishableWithin_of_interleaved`).
* Zero-loss concrete `1CCA` to non-adaptive `1CCA` and `IND-CPA` transfers
  (`cpaGameOn_indistinguishableWithin_of_cca2`).
* Certified `1`-query PPT refutations for malleable schemes (`maulAdversary`) and sloppy decryption
  (`sloppyEncrypt` / `sloppyAdversary`) in single-challenge, batch multi-challenge, and interleaved
  CCA2 games whenever a candidate concrete bound satisfies `ε n r < 1`.
-/

@[expose] public section

namespace Cslib.Crypto.Encryption

open Probability Turing.MultiTapeTM OracleComp
open scoped NNReal

/-! ### Query-budget monotonicity and adapter query bounds -/

section QueryBounds

/-- Enlarging per-stage decryption query budgets preserves `CCA2AdversaryOf.IsQueryBounded`. -/
theorem CCA2AdversaryOf.IsQueryBounded.mono {Msg : Type} {adversary : CCA2AdversaryOf Msg}
    {Q₁ Q₂ Q₁' Q₂' : ℕ → ℕ} (hQ : adversary.IsQueryBounded Q₁ Q₂)
    (h₁ : ∀ n, Q₁ n ≤ Q₁' n) (h₂ : ∀ n, Q₂ n ≤ Q₂' n) :
    adversary.IsQueryBounded Q₁' Q₂' :=
  ⟨fun n pk => (hQ.1 n pk).mono (h₁ n), fun n st ct => (hQ.2 n st ct).mono (h₂ n)⟩

/-- Enlarging per-stage decryption query budgets preserves
`MultiCCA2AdversaryOf.IsQueryBounded`. -/
theorem MultiCCA2AdversaryOf.IsQueryBounded.mono {Msg : Type}
    {adversary : MultiCCA2AdversaryOf Msg} {Q₁ Q₂ Q₁' Q₂' : ℕ → ℕ}
    (hQ : adversary.IsQueryBounded Q₁ Q₂) (h₁ : ∀ n, Q₁ n ≤ Q₁' n) (h₂ : ∀ n, Q₂ n ≤ Q₂' n) :
    adversary.IsQueryBounded Q₁' Q₂' :=
  ⟨fun n pk => (hQ.1 n pk).mono (h₁ n), fun n st cts => (hQ.2 n st cts).mono (h₂ n)⟩

/-- Enlarging round, step, and final query budgets preserves
`InterleavedCCA2AdversaryOf.IsQueryBounded`. -/
theorem InterleavedCCA2AdversaryOf.IsQueryBounded.mono {Msg : Type}
    {adversary : InterleavedCCA2AdversaryOf Msg} {qRounds qStep qFinish qRounds' qStep' qFinish' :
      ℕ → ℕ} (hQ : adversary.IsQueryBounded qRounds qStep qFinish)
    (hR : ∀ n, qRounds n ≤ qRounds' n) (hS : ∀ n, qStep n ≤ qStep' n)
    (hF : ∀ n, qFinish n ≤ qFinish' n) :
    adversary.IsQueryBounded qRounds' qStep' qFinish' :=
  ⟨fun n => le_trans (hQ.1 n) (hR n),
   fun n pk st reply => (hQ.2.1 n pk st reply).mono (hS n),
   fun n pk st reply => (hQ.2.2 n pk st reply).mono (hF n)⟩

/-- Embedding a `1CCA` adversary with per-stage budgets `(Q₁, Q₂)` via
`CCA2AdversaryOf.toInterleaved` yields a `1`-round interleaved adversary with step budget `Q₁` and
finalization budget `Q₂`. -/
theorem CCA2AdversaryOf.IsQueryBounded.toInterleaved {Msg : Type}
    {adversary : CCA2AdversaryOf Msg} {Q₁ Q₂ : ℕ → ℕ} (hQ : adversary.IsQueryBounded Q₁ Q₂) :
    (adversary.toInterleaved).IsQueryBounded (fun _ => 1) Q₁ Q₂ := by
  refine ⟨fun _ => le_rfl, fun n pk _ _ => ?_, fun n _ state lastReply => ?_⟩
  · dsimp only [CCA2AdversaryOf.toInterleaved]
    exact (hQ.1 n pk).bind fun _ => IsCostBounded.pure _ 0
  · dsimp only [CCA2AdversaryOf.toInterleaved]
    split_ifs
    · exact hQ.2 n _ _
    · exact IsCostBounded.pure false (Q₂ n)

/-- Inner round execution makes at most `qStep n + 1` oracle queries when `adversary.step` is
`qStep n`-bounded. -/
private theorem isQueryBounded_interleavedInnerRound {Msg : Type} [Inhabited Msg]
    (valid : ℕ → List Bool → Msg → Msg → Bool)
    (encrypt : ℕ → List Bool → Msg → ProbComp (List Bool))
    (decBound : ℕ → List Bool → ℕ)
    {adversary : InterleavedCCA2AdversaryOf Msg} {qStep : ℕ → ℕ}
    (hstep : ∀ n pk st lastReply,
      ProbOracleComp.IsQueryBounded (adversary.step n pk st lastReply) (qStep n))
    (roundBit : Bool) (n : ℕ) (pk : List Bool) (loopSt : InterleavedLoopState) :
    ProbOracleComp.IsQueryBounded
      (interleavedInnerRound valid encrypt decBound adversary roundBit n pk loopSt)
      (qStep n + 1) := by
  dsimp only [interleavedInnerRound]
  refine (hstep n pk loopSt.state loopSt.lastReply).bind fun ⟨qOut, nextSt⟩ => ?_
  by_cases hch : qOut.isChallenge = true
  · simp only [hch, ↓reduceIte]
    by_cases hval : valid n pk qOut.challengePair.1 qOut.challengePair.2 = true
    · simp only [hval, ↓reduceIte]
      exact ((ProbOracleComp.IsQueryBounded.sample _).bind fun _ =>
        IsCostBounded.pure _ 0).mono (by omega)
    · simp only [hval, Bool.false_eq_true, ↓reduceIte]
      exact IsCostBounded.pure _ 1
  · simp only [hch, Bool.false_eq_true, ↓reduceIte]
    have hq : ProbOracleComp.IsQueryBounded
        (ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
          ((), qOut.decryptCiphertext)) 1 :=
      ProbOracleComp.IsQueryBounded.query _
    exact ((isCostBounded_map_iff _ _ _).mpr hq).bind fun _ => IsCostBounded.pure _ 0

/-- Filtered open-round simulation makes at most `qStep n + 1` external decryption queries. -/
private theorem isQueryBounded_interleavedOpenRoundStep {Msg : Type} [Inhabited Msg]
    (valid : ℕ → List Bool → Msg → Msg → Bool)
    (encrypt : ℕ → List Bool → Msg → ProbComp (List Bool))
    (decBound : ℕ → List Bool → ℕ)
    {adversary : InterleavedCCA2AdversaryOf Msg} {qStep : ℕ → ℕ}
    (hstep : ∀ n pk st lastReply,
      ProbOracleComp.IsQueryBounded (adversary.step n pk st lastReply) (qStep n))
    (roundBit : Bool) (n : ℕ) (pk : List Bool) (loopSt : InterleavedLoopState) :
    ProbOracleComp.IsQueryBounded
      (interleavedOpenRoundStep valid encrypt decBound adversary roundBit n pk loopSt)
      (qStep n + 1) := by
  dsimp only [interleavedOpenRoundStep]
  refine (isCostBounded_map_iff _ _ _).mpr ?_
  refine ProbOracleComp.IsCostBounded.run_interpret (fun q st => ?_)
    (isQueryBounded_interleavedInnerRound valid encrypt decBound hstep roundBit n pk loopSt) ()
  exact isQueryBounded_multiPhase2FilterHandler (decBound n) loopSt.forbidden q st

/-- Iterating `interleavedOpenRoundStep` `count` times makes at most `count * (qStep n + 1)`
external decryption queries. -/
private theorem isQueryBounded_iterate_interleavedOpenRoundStep {Msg : Type} [Inhabited Msg]
    (valid : ℕ → List Bool → Msg → Msg → Bool)
    (encrypt : ℕ → List Bool → Msg → ProbComp (List Bool))
    (decBound : ℕ → List Bool → ℕ)
    {adversary : InterleavedCCA2AdversaryOf Msg} {qStep : ℕ → ℕ}
    (hstep : ∀ n pk st lastReply,
      ProbOracleComp.IsQueryBounded (adversary.step n pk st lastReply) (qStep n))
    (roundBit : Bool) (n : ℕ) (pk : List Bool) (count : ℕ)
    (loopSt : InterleavedLoopState) :
    ProbOracleComp.IsQueryBounded
      (OracleComp.iterate count
        (interleavedOpenRoundStep valid encrypt decBound adversary roundBit n pk) loopSt)
      (count * (qStep n + 1)) :=
  OracleComp.IsCostBounded.iterate
    (isQueryBounded_interleavedOpenRoundStep valid encrypt decBound hstep roundBit n pk)
    count loopSt

/-- Query-budgeted `InterleavedCCA2AdversaryOf` wrapper for `interleavedToSingle` clamping
`remRounds ≤ Q n` in `guess` so Phase 2 satisfies an explicit uniform query budget over arbitrary
state words while preserving `cca2GameOn` identically. -/
private noncomputable def interleavedToSingleCapped {Msg : Type} [Inhabited Msg]
    (valid : ℕ → List Bool → Msg → Msg → Bool)
    (encrypt : ℕ → List Bool → Msg → ProbComp (List Bool))
    (decBound : ℕ → List Bool → ℕ) (Q : ℕ → ℕ)
    (adversary : InterleavedCCA2AdversaryOf Msg) : CCA2AdversaryOf Msg where
  choose := (interleavedToSingle valid encrypt decBound Q adversary).choose
  guess n state ct :=
    let st := interleavedSingleStateDecoder.decode state
    if st.remRounds ≤ Q n then
      (interleavedToSingle valid encrypt decBound Q adversary).guess n state ct
    else
      pure false

private theorem isQueryBounded_interleavedToSingleCapped_choose {Msg : Type} [Inhabited Msg]
    (valid : ℕ → List Bool → Msg → Msg → Bool)
    (encrypt : ℕ → List Bool → Msg → ProbComp (List Bool))
    (decBound : ℕ → List Bool → ℕ) (Q : ℕ → ℕ)
    {adversary : InterleavedCCA2AdversaryOf Msg} {qStep qFinish : ℕ → ℕ}
    (hQ : adversary.IsQueryBounded Q qStep qFinish) (n : ℕ) (pk : List Bool) :
    ProbOracleComp.IsQueryBounded
      ((interleavedToSingleCapped valid encrypt decBound Q adversary).choose n pk)
      (Q n * (qStep n + 1)) := by
  rcases hQ with ⟨hRounds, hStep, _⟩
  dsimp only [interleavedToSingleCapped, interleavedToSingle, interleavedToSingleAt]
  rw [← Nat.zero_add (Q n * (qStep n + 1))]
  refine (ProbOracleComp.IsQueryBounded.sample _).bind fun split => ?_
  by_cases hlt : split < adversary.numRounds n
  · simp only [hlt, decide_true, ↓reduceIte]
    have hlt' : split < Q n := lt_of_lt_of_le hlt (hRounds n)
    refine (IsCostBounded.bind (m := qStep n)
      (isQueryBounded_iterate_interleavedOpenRoundStep valid encrypt decBound hStep true n pk
        split initInterleavedLoopState) fun stMid => ?_).mono ?_
    · rw [← Nat.add_zero (qStep n)]
      refine ((isCostBounded_map_iff Prod.fst _ _).mpr (ProbOracleComp.IsCostBounded.run_interpret
        (fun q st => isQueryBounded_multiPhase2FilterHandler (decBound n) stMid.forbidden q st)
        (hStep n pk stMid.state stMid.lastReply) ())).bind (m := 0) fun ⟨qOut, _⟩ => ?_
      let (m₀, m₁) := qOut.challengePair
      by_cases hcond : (qOut.isChallenge && valid n pk m₀ m₁) = true
      · simp only [hcond, ↓reduceIte]
        exact IsCostBounded.pure _ 0
      · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
        exact IsCostBounded.pure _ 0
    · have hle : split + 1 ≤ Q n := hlt'
      calc
        split * (qStep n + 1) + qStep n ≤ (split + 1) * (qStep n + 1) := by
          rw [Nat.add_mul, Nat.one_mul]; omega
        _ ≤ Q n * (qStep n + 1) := Nat.mul_le_mul_right _ hle
  · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
    exact IsCostBounded.pure _ (Q n * (qStep n + 1))

private theorem isQueryBounded_interleavedToSingleCapped_guess {Msg : Type} [Inhabited Msg]
    (valid : ℕ → List Bool → Msg → Msg → Bool)
    (encrypt : ℕ → List Bool → Msg → ProbComp (List Bool))
    (decBound : ℕ → List Bool → ℕ) (Q : ℕ → ℕ)
    {adversary : InterleavedCCA2AdversaryOf Msg} {qStep qFinish : ℕ → ℕ}
    (hQ : adversary.IsQueryBounded Q qStep qFinish) (n : ℕ) (state ct : List Bool) :
    ProbOracleComp.IsQueryBounded
      ((interleavedToSingleCapped valid encrypt decBound Q adversary).guess n state ct)
      (Q n * (qStep n + 1) + qFinish n) := by
  rcases hQ with ⟨_, hStep, hFinish⟩
  dsimp only [interleavedToSingleCapped, interleavedToSingle, interleavedToSingleAt]
  let decSt := interleavedSingleStateDecoder.decode state
  by_cases hcap : decSt.remRounds ≤ Q n
  · simp only [decSt, hcap, ↓reduceIte]
    by_cases hact : decSt.active = true
    · simp only [decSt, hact, ↓reduceIte]
      have hiter := isQueryBounded_iterate_interleavedOpenRoundStep valid encrypt decBound hStep
        false n decSt.pk decSt.remRounds (decSt.state, true :: ct, ct :: decSt.forbidden)
      refine (hiter.bind fun finalSt => ?_).mono
        (Nat.add_le_add_right (Nat.mul_le_mul_right _ hcap) _)
      exact ((ProbOracleComp.IsCostBounded.run_interpret
        (fun q st => isQueryBounded_multiPhase2FilterHandler (decBound n) finalSt.forbidden q st)
        (hFinish n decSt.pk finalSt.state finalSt.lastReply) ()).bind
        fun _ => IsCostBounded.pure _ 0)
    · simp only [decSt, hact, Bool.false_eq_true, ↓reduceIte]
      exact IsCostBounded.pure _ (Q n * (qStep n + 1) + qFinish n)
  · simp only [decSt, hcap, ↓reduceIte]
    exact IsCostBounded.pure _ (Q n * (qStep n + 1) + qFinish n)

private theorem isQueryBounded_interleavedToSingleCapped {Msg : Type} [Inhabited Msg]
    (valid : ℕ → List Bool → Msg → Msg → Bool)
    (encrypt : ℕ → List Bool → Msg → ProbComp (List Bool))
    (decBound : ℕ → List Bool → ℕ) (Q : ℕ → ℕ)
    {adversary : InterleavedCCA2AdversaryOf Msg} {qStep qFinish : ℕ → ℕ}
    (hQ : adversary.IsQueryBounded Q qStep qFinish) :
    (interleavedToSingleCapped valid encrypt decBound Q adversary).IsQueryBounded
      (fun n => Q n * (qStep n + 1)) (fun n => Q n * (qStep n + 1) + qFinish n) :=
  ⟨isQueryBounded_interleavedToSingleCapped_choose valid encrypt decBound Q hQ,
   isQueryBounded_interleavedToSingleCapped_guess valid encrypt decBound Q hQ⟩

private theorem isPPT_interleavedToSingleCapped {Msg : Type} [Inhabited Msg]
    {encMsg : Msg ↪ List Bool} {valid : ℕ → List Bool → Msg → Msg → Bool}
    {encrypt : ℕ → List Bool → Msg → ProbComp (List Bool)}
    {decBound : ℕ → List Bool → ℕ} {Q : ℕ → ℕ}
    {adversary : InterleavedCCA2AdversaryOf Msg}
    (hvalid : ComputableInPolyTime (fun ⟨n, pk, m₀, m₁⟩ => valid n pk m₀ m₁)
      (encChallengePairInput encMsg) encBool)
    (hencrypt : IsPPTOn (encKeyedInput encMsg) encBits (fun ⟨n, pk, m⟩ => encrypt n pk m))
    (hdecBound : ComputableInPolyTime (fun ⟨n, req⟩ => decBound n req)
      (encProd encUnary encBits) encUnary)
    (hQ_poly : ComputableInPolyTime Q encUnary encUnary)
    (hA : adversary.IsPPT encMsg) :
    (interleavedToSingleCapped valid encrypt decBound Q adversary).IsPPT encMsg := by
  have hbase := isPPT_interleavedToSingle hvalid hencrypt hdecBound hQ_poly hA
  refine ⟨hbase.choose, ?_⟩
  have hstate_poly : ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool =>
        let (_, st, _) := p
        interleavedSingleStateDecoder.decode st)
      encGuessInput encInterleavedSingleState := by
    refine (Decoder.computableInPolyTime _).comp ?_
    polytime [encGuessInput]
  have htuple : ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool =>
        let (_, st, _) := p
        let s := interleavedSingleStateDecoder.decode st
        (s.active, s.pk, s.remRounds, s.state, s.forbidden))
      encGuessInput
      (encProd encBool (encProd encBits (encProd encUnary (encProd encBits (encList encBits))))) :=
    ComputableInPolyTime.of_enc_eq hstate_poly fun _ => rfl
  have hrem1 := htuple.snd'
  have hrem2 := hrem1.snd'
  have hrem := hrem2.fst'
  have hQn : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => let (n, _, _) := p; Q n)
      encGuessInput encUnary := by
    polytime [encGuessInput]
  have hcond := ComputableInPolyTime.unary_le' hrem hQn
  refine (IsOraclePPTOn.ite (condition := fun p : ℕ × List Bool × List Bool =>
      let (n, st, _) := p
      decide ((interleavedSingleStateDecoder.decode st).remRounds ≤ Q n))
    hcond hbase.guess (ComputableInPolyTime.const false).isOraclePPTOn).congr
      fun p _ _ _ => ?_
  rcases p with ⟨n, state, ct⟩
  dsimp only [interleavedToSingleCapped]
  simp only [decide_eq_true_eq]

private theorem remRounds_le_choose_interleavedToSingle {Msg : Type} [Inhabited Msg] {Out : Type}
    (valid : ℕ → List Bool → Msg → Msg → Bool)
    (encrypt : ℕ → List Bool → Msg → ProbComp (List Bool))
    (encOut : Out ↪ List Bool) (decrypt : ℕ → List Bool → List Bool → Option Out)
    (decBound : ℕ → List Bool → ℕ) (Q : ℕ → ℕ)
    (adversary : InterleavedCCA2AdversaryOf Msg) (hQ : ∀ n, adversary.numRounds n ≤ Q n)
    {n : ℕ} {pk sk : List Bool} {choice : ChoiceOut Msg}
    (hmem : (choice, ()) ∈ ((OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
        (cca2Phase1Oracle encOut decrypt n sk))
      ((interleavedToSingle valid encrypt decBound Q adversary).choose
        n pk)).run ()).eval.support) :
    (interleavedSingleStateDecoder.decode choice.2).remRounds ≤ Q n := by
  dsimp only [interleavedToSingle, interleavedToSingleAt] at hmem
  rw [OracleComp.interpret_bind, StateT.run_bind, ProbComp.eval_bind,
    PMF.mem_support_bind_iff] at hmem
  rcases hmem with ⟨⟨split, u0⟩, -, hrest⟩
  split_ifs at hrest with hlt
  · rw [OracleComp.interpret_bind, StateT.run_bind, ProbComp.eval_bind,
      PMF.mem_support_bind_iff] at hrest
    rcases hrest with ⟨⟨stMid, u1⟩, -, hrest2⟩
    rw [OracleComp.interpret_bind, StateT.run_bind, ProbComp.eval_bind,
      PMF.mem_support_bind_iff] at hrest2
    rcases hrest2 with ⟨⟨stepOut, u2⟩, -, hrest3⟩
    split_ifs at hrest3
    · rw [OracleComp.run_interpret_pure, ProbComp.eval_pure, PMF.mem_support_pure_iff,
        Prod.mk.injEq] at hrest3
      rcases hrest3 with ⟨rfl, -⟩
      simp only [interleavedSingleStateDecoder.decode_enc]
      have := hQ n
      omega
    · rw [OracleComp.run_interpret_pure, ProbComp.eval_pure, PMF.mem_support_pure_iff,
        Prod.mk.injEq] at hrest3
      rcases hrest3 with ⟨rfl, -⟩
      simp only [rejectInterleavedSingleState, interleavedSingleStateDecoder.decode_enc]
      exact Nat.zero_le _
  · rw [OracleComp.run_interpret_pure, ProbComp.eval_pure, PMF.mem_support_pure_iff,
      Prod.mk.injEq] at hrest
    rcases hrest with ⟨rfl, -⟩
    simp only [rejectInterleavedSingleState, interleavedSingleStateDecoder.decode_enc]
    exact Nat.zero_le _

private theorem eval_cca2GameOn_interleavedToSingleCapped {Msg Out : Type} [Inhabited Msg]
    (valid : ℕ → List Bool → Msg → Msg → Bool) (encOut : Out ↪ List Bool)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encrypt : ℕ → List Bool → Msg → ProbComp (List Bool))
    (decrypt : ℕ → List Bool → List Bool → Option Out)
    (decBound : ℕ → List Bool → ℕ) (Q : ℕ → ℕ)
    (adversary : InterleavedCCA2AdversaryOf Msg) (hQ : ∀ n, adversary.numRounds n ≤ Q n)
    (bit : Bool) (n : ℕ) :
    ProbComp.eval (cca2GameOn valid encOut keyGen encrypt decrypt
      (interleavedToSingleCapped valid encrypt decBound Q adversary) bit n) =
    ProbComp.eval (cca2GameOn valid encOut keyGen encrypt decrypt
      (interleavedToSingle valid encrypt decBound Q adversary) bit n) := by
  simp only [cca2GameOn, ProbComp.eval_bind]
  refine congrArg _ (funext fun keys => PMF.ext fun b => ?_)
  simp only [PMF.bind_apply]
  refine tsum_congr fun ⟨choice, u⟩ => ?_
  by_cases hsupp : (choice, u) ∈ ((OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
        (cca2Phase1Oracle encOut decrypt n keys.2))
      ((interleavedToSingle valid encrypt decBound Q adversary).choose n keys.1)).run
      ()).eval.support
  · cases u
    congr 1
    refine congrArg (fun p : ProbComp Bool => (ProbComp.eval p) b) ?_
    by_cases hval : valid n keys.1 (ChoiceOut.msg₀ choice) (ChoiceOut.msg₁ choice) = true
    · simp only [hval, ↓reduceIte]
      have hrem := remRounds_le_choose_interleavedToSingle valid encrypt encOut decrypt decBound Q
        adversary hQ hsupp
      have hguess : ∀ ct,
          (interleavedToSingleCapped valid encrypt decBound Q adversary).guess n
            (ChoiceOut.state choice) ct =
          (interleavedToSingle valid encrypt decBound Q adversary).guess n
            (ChoiceOut.state choice) ct := by
        intro ct
        dsimp only [interleavedToSingleCapped]
        simp only [ChoiceOut.state, hrem, ↓reduceIte]
      simp only [hguess]
    · simp only [hval, Bool.false_eq_true, ↓reduceIte]
  · rw [PMF.mem_support_iff, not_not] at hsupp
    dsimp only [interleavedToSingleCapped]
    rw [hsupp, zero_mul, zero_mul]

end QueryBounds

/-! ### Batch multi-challenge IND-CCA2 (`Multi.lean`) -/

section Multi

/-- Phase 1 challenge-pair count bound for `MultiCCA2AdversaryOf`: on every supported execution
of `adversary.choose n pk` against `cca2Phase1Oracle`, the returned challenge list has length at
most `Q n`. -/
def MultiCCA2AdversaryOf.ChallengeBounded {Msg Out : Type}
    (encOut : Out ↪ List Bool) (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (decrypt : ℕ → List Bool → List Bool → Option Out) (Q : ℕ → ℕ)
    (adversary : MultiCCA2AdversaryOf Msg) (n : ℕ) : Prop :=
  ∀ keys ∈ (keyGen n).eval.support, ∀ challenges stateA,
    ((challenges, stateA), ()) ∈
      ((OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
          (cca2Phase1Oracle encOut decrypt n keys.2))
        (adversary.choose n keys.1)).run ()).eval.support →
    challenges.length ≤ Q n

/-- **Conditional reduction-step helper** (cf. `#5285`, `#11120`): lifts any concrete advantage
bound `ε₁ n r` on the batch-to-single reducer `cca2MultiToSingle` to a concrete
`Game.IndistinguishableWithin` bound `(dyadicSize (Q n) : ℝ≥0) * ε₁ n r` on
`cca2MultiGameOn`. -/
theorem cca2MultiGameOn_indistinguishableWithin_of_reduction_le {Msg Out Resource : Type}
    [Inhabited Msg] (valid : ℕ → List Bool → Msg → Msg → Bool)
    (encOut : Out ↪ List Bool) (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encrypt : ℕ → List Bool → Msg → ProbComp (List Bool))
    (decrypt : ℕ → List Bool → List Bool → Option Out)
    (decBound : ℕ → List Bool → ℕ) (Q : ℕ → ℕ)
    (Within : ℕ → Resource → MultiCCA2AdversaryOf Msg → Prop)
    (ε₁ : ℕ → Resource → ℝ≥0)
    (hdecBound : ∀ n, ∀ keys ∈ (keyGen n).eval.support, ∀ req,
      ((encOption encOut) (decrypt n keys.2 req)).length ≤ decBound n req)
    (hQ : ∀ n r adversary, Within n r adversary →
      MultiCCA2AdversaryOf.ChallengeBounded encOut keyGen decrypt Q adversary n)
    (hsingle : ∀ n r adversary, Within n r adversary →
      Game.advantage
        (ProbComp.eval (cca2GameOn valid encOut keyGen encrypt decrypt
          (cca2MultiToSingle valid encrypt decBound Q adversary) false n))
        (ProbComp.eval (cca2GameOn valid encOut keyGen encrypt decrypt
          (cca2MultiToSingle valid encrypt decBound Q adversary) true n)) ≤ ε₁ n r) :
    Game.IndistinguishableWithin
      (fun adversary n =>
        ProbComp.eval (cca2MultiGameOn valid encOut keyGen encrypt decrypt adversary false n))
      (fun adversary n =>
        ProbComp.eval (cca2MultiGameOn valid encOut keyGen encrypt decrypt adversary true n))
      Within (fun n r => (dyadicSize (Q n) : ℝ≥0) * ε₁ n r) := by
  intro n r adversary hW
  rw [advantage_cca2MultiGameOn valid encOut keyGen encrypt decrypt decBound Q adversary n
    (hdecBound n) (hQ n r adversary hW)]
  exact mul_le_mul_of_nonneg_left (hsingle n r adversary hW) (by positivity)

/-- Concrete batch multi-challenge IND-CCA2 from concrete single-challenge IND-CCA2: preserves
uniform strict oracle PPT admissibility and per-stage query budgets `(Q₁, Q₂)` while scaling the
concrete error bound by `dyadicSize (Q n)`. -/
theorem cca2MultiGameOn_indistinguishableWithin_of_single {Msg Out Resource : Type}
    [Inhabited Msg] {encMsg : Msg ↪ List Bool} (encOut : Out ↪ List Bool)
    (valid : ℕ → List Bool → Msg → Msg → Bool)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encrypt : ℕ → List Bool → Msg → ProbComp (List Bool))
    (decrypt : ℕ → List Bool → List Bool → Option Out)
    (decBound : ℕ → List Bool → ℕ) (Q : ℕ → ℕ)
    (Q₁ Q₂ : ℕ → Resource → ℕ) (ε₁ : ℕ → Resource → ℝ≥0)
    (hvalid : ComputableInPolyTime (fun ⟨n, pk, m₀, m₁⟩ => valid n pk m₀ m₁)
      (encChallengePairInput encMsg) encBool)
    (hencrypt : IsPPTOn (encKeyedInput encMsg) encBits (fun ⟨n, pk, m⟩ => encrypt n pk m))
    (hdecBound : ComputableInPolyTime (fun ⟨n, req⟩ => decBound n req)
      (encProd encUnary encBits) encUnary)
    (hdecLen : ∀ n, ∀ keys ∈ (keyGen n).eval.support, ∀ req,
      ((encOption encOut) (decrypt n keys.2 req)).length ≤ decBound n req)
    (hQ_poly : ComputableInPolyTime Q encUnary encUnary)
    (hsingle : Game.IndistinguishableWithin
      (fun adversary n =>
        ProbComp.eval (cca2GameOn valid encOut keyGen encrypt decrypt adversary false n))
      (fun adversary n =>
        ProbComp.eval (cca2GameOn valid encOut keyGen encrypt decrypt adversary true n))
      (fun _ r adversary => adversary.IsPPT encMsg ∧
        adversary.IsQueryBounded (fun m => Q₁ m r) (fun m => Q₂ m r)) ε₁) :
    Game.IndistinguishableWithin
      (fun adversary n =>
        ProbComp.eval (cca2MultiGameOn valid encOut keyGen encrypt decrypt adversary false n))
      (fun adversary n =>
        ProbComp.eval (cca2MultiGameOn valid encOut keyGen encrypt decrypt adversary true n))
      (fun _ r adversary => adversary.IsPPT encMsg ∧
        adversary.IsQueryBounded (fun m => Q₁ m r) (fun m => Q₂ m r) ∧
        ∀ m, MultiCCA2AdversaryOf.ChallengeBounded encOut keyGen decrypt Q adversary m)
      (fun n r => (dyadicSize (Q n) : ℝ≥0) * ε₁ n r) := by
  refine cca2MultiGameOn_indistinguishableWithin_of_reduction_le valid encOut keyGen encrypt
    decrypt decBound Q _ ε₁ hdecLen (fun n _ _ hW => hW.2.2 n)
    fun n r _ hW => ?_
  have hredPPT := isPPT_cca2MultiToSingle hvalid hencrypt hdecBound hQ_poly hW.1
  have hredQ := isQueryBounded_cca2MultiToSingle valid encrypt decBound Q hW.2.1
  exact hsingle n r _ ⟨hredPPT, hredQ⟩

private theorem challengeBounded_toMulti {Msg Out : Type}
    (encOut : Out ↪ List Bool) (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (decrypt : ℕ → List Bool → List Bool → Option Out) {Q : ℕ → ℕ}
    (hQ_pos : ∀ n, 1 ≤ Q n) (adversary : CCA2AdversaryOf Msg) (m : ℕ) :
    MultiCCA2AdversaryOf.ChallengeBounded encOut keyGen decrypt Q adversary.toMulti m := by
  intro keys _ ch st hch
  dsimp only [CCA2AdversaryOf.toMulti] at hch
  rw [← bind_pure_comp, OracleComp.interpret_bind, StateT.run_bind, ProbComp.eval_bind,
    PMF.mem_support_bind_iff] at hch
  rcases hch with ⟨⟨choice, u⟩, _, hpure⟩
  rw [OracleComp.run_interpret_pure, ProbComp.eval_pure, PMF.mem_support_pure_iff,
    Prod.mk.injEq, Prod.mk.injEq] at hpure
  rcases hpure with ⟨⟨rfl, -⟩, -⟩
  simpa only [List.length_singleton] using hQ_pos m

/-- Zero-loss backward transfer: batch multi-challenge IND-CCA2 security for at least one
challenge (`1 ≤ Q n`) implies single-challenge `1CCA` security with the exact same error and
query budgets via `CCA2AdversaryOf.toMulti`. -/
theorem cca2GameOn_indistinguishableWithin_of_multi {Msg Out Resource : Type}
    {encMsg : Msg ↪ List Bool} (valid : ℕ → List Bool → Msg → Msg → Bool)
    (encOut : Out ↪ List Bool) (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encrypt : ℕ → List Bool → Msg → ProbComp (List Bool))
    (decrypt : ℕ → List Bool → List Bool → Option Out)
    (Q : ℕ → ℕ) (Q₁ Q₂ : ℕ → Resource → ℕ) (ε : ℕ → Resource → ℝ≥0)
    (hQ_pos : ∀ n, 1 ≤ Q n)
    (hmulti : Game.IndistinguishableWithin
      (fun adversary n =>
        ProbComp.eval (cca2MultiGameOn valid encOut keyGen encrypt decrypt adversary false n))
      (fun adversary n =>
        ProbComp.eval (cca2MultiGameOn valid encOut keyGen encrypt decrypt adversary true n))
      (fun _ r adversary => adversary.IsPPT encMsg ∧
        adversary.IsQueryBounded (fun m => Q₁ m r) (fun m => Q₂ m r) ∧
        ∀ m, MultiCCA2AdversaryOf.ChallengeBounded encOut keyGen decrypt Q adversary m) ε) :
    Game.IndistinguishableWithin
      (fun adversary n =>
        ProbComp.eval (cca2GameOn valid encOut keyGen encrypt decrypt adversary false n))
      (fun adversary n =>
        ProbComp.eval (cca2GameOn valid encOut keyGen encrypt decrypt adversary true n))
      (fun _ r adversary => adversary.IsPPT encMsg ∧
        adversary.IsQueryBounded (fun m => Q₁ m r) (fun m => Q₂ m r)) ε := by
  intro n r adversary hW
  have hev0 := eval_cca2MultiGameOn_toMulti valid encOut keyGen encrypt decrypt adversary false n
  have hev1 := eval_cca2MultiGameOn_toMulti valid encOut keyGen encrypt decrypt adversary true n
  dsimp only
  rw [← hev0, ← hev1]
  exact hmulti n r adversary.toMulti ⟨CCA2AdversaryOf.isPPT_toMulti hW.1,
    CCA2AdversaryOf.isQueryBounded_toMulti hW.2,
    fun m => challengeBounded_toMulti encOut keyGen decrypt hQ_pos adversary m⟩

end Multi

/-! ### Adaptive interleaved multi-challenge IND-CCA2 (`Interleaved.lean`) -/

section Interleaved

/-- **Conditional reduction-step helper** (cf. `#5285`, `#11120`): lifts any concrete advantage
bound `ε₁ n r` on the interleaved-to-single reducer `interleavedToSingle` to a concrete
`Game.IndistinguishableWithin` bound `(dyadicSize (Q n) : ℝ≥0) * ε₁ n r` on
`interleavedCca2GameOn`. -/
theorem interleavedCca2GameOn_indistinguishableWithin_of_reduction_le {Msg Out Resource : Type}
    [Inhabited Msg] (valid : ℕ → List Bool → Msg → Msg → Bool)
    (encOut : Out ↪ List Bool) (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encrypt : ℕ → List Bool → Msg → ProbComp (List Bool))
    (decrypt : ℕ → List Bool → List Bool → Option Out)
    (decBound : ℕ → List Bool → ℕ) (Q : ℕ → ℕ)
    (Within : ℕ → Resource → InterleavedCCA2AdversaryOf Msg → Prop)
    (ε₁ : ℕ → Resource → ℝ≥0)
    (hdecBound : ∀ n, ∀ keys ∈ (keyGen n).eval.support, ∀ req,
      ((encOption encOut) (decrypt n keys.2 req)).length ≤ decBound n req)
    (hQ : ∀ n r adversary, Within n r adversary → adversary.numRounds n ≤ Q n)
    (hsingle : ∀ n r adversary, Within n r adversary →
      Game.advantage
        (ProbComp.eval (cca2GameOn valid encOut keyGen encrypt decrypt
          (interleavedToSingle valid encrypt decBound Q adversary) false n))
        (ProbComp.eval (cca2GameOn valid encOut keyGen encrypt decrypt
          (interleavedToSingle valid encrypt decBound Q adversary) true n)) ≤ ε₁ n r) :
    Game.IndistinguishableWithin
      (fun adversary n =>
        ProbComp.eval (interleavedCca2GameOn valid encOut keyGen encrypt decrypt adversary false n))
      (fun adversary n =>
        ProbComp.eval (interleavedCca2GameOn valid encOut keyGen encrypt decrypt adversary true n))
      Within (fun n r => (dyadicSize (Q n) : ℝ≥0) * ε₁ n r) := by
  intro n r adversary hW
  rw [advantage_interleavedCca2GameOn valid encOut keyGen encrypt decrypt decBound Q adversary n
    (hdecBound n) (hQ n r adversary hW)]
  exact mul_le_mul_of_nonneg_left (hsingle n r adversary hW) (by positivity)

/-- Concrete adaptive interleaved multi-challenge IND-CCA2 from concrete single-challenge
IND-CCA2 (Boneh–Shoup Theorem 12.1): an interleaved PPT adversary with at most `Q n` rounds,
step budget `qStep`, and finalization budget `qFinish` reduces to a single-challenge PPT adversary
with per-stage budgets `(Q n * (qStep n + 1), Q n * (qStep n + 1) + qFinish n)` and concrete
advantage factor `dyadicSize (Q n)`. -/
theorem interleavedCca2GameOn_indistinguishableWithin_of_single {Msg Out Resource : Type}
    [Inhabited Msg] {encMsg : Msg ↪ List Bool} (encOut : Out ↪ List Bool)
    (valid : ℕ → List Bool → Msg → Msg → Bool)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encrypt : ℕ → List Bool → Msg → ProbComp (List Bool))
    (decrypt : ℕ → List Bool → List Bool → Option Out)
    (decBound : ℕ → List Bool → ℕ) (Q : ℕ → ℕ)
    (qStep qFinish : ℕ → Resource → ℕ) (ε₁ : ℕ → Resource → ℝ≥0)
    (hvalid : ComputableInPolyTime (fun ⟨n, pk, m₀, m₁⟩ => valid n pk m₀ m₁)
      (encChallengePairInput encMsg) encBool)
    (hencrypt : IsPPTOn (encKeyedInput encMsg) encBits (fun ⟨n, pk, m⟩ => encrypt n pk m))
    (hdecBound : ComputableInPolyTime (fun ⟨n, req⟩ => decBound n req)
      (encProd encUnary encBits) encUnary)
    (hdecLen : ∀ n, ∀ keys ∈ (keyGen n).eval.support, ∀ req,
      ((encOption encOut) (decrypt n keys.2 req)).length ≤ decBound n req)
    (hQ_poly : ComputableInPolyTime Q encUnary encUnary)
    (hsingle : Game.IndistinguishableWithin
      (fun adversary n =>
        ProbComp.eval (cca2GameOn valid encOut keyGen encrypt decrypt adversary false n))
      (fun adversary n =>
        ProbComp.eval (cca2GameOn valid encOut keyGen encrypt decrypt adversary true n))
      (fun _ r adversary => adversary.IsPPT encMsg ∧
        adversary.IsQueryBounded (fun m => Q m * (qStep m r + 1))
          (fun m => Q m * (qStep m r + 1) + qFinish m r)) ε₁) :
    Game.IndistinguishableWithin
      (fun adversary n =>
        ProbComp.eval (interleavedCca2GameOn valid encOut keyGen encrypt decrypt adversary false n))
      (fun adversary n =>
        ProbComp.eval (interleavedCca2GameOn valid encOut keyGen encrypt decrypt adversary true n))
      (fun _ r adversary => adversary.IsPPT encMsg ∧
        adversary.IsQueryBounded Q (fun m => qStep m r) (fun m => qFinish m r))
      (fun n r => (dyadicSize (Q n) : ℝ≥0) * ε₁ n r) := by
  refine interleavedCca2GameOn_indistinguishableWithin_of_reduction_le valid encOut keyGen encrypt
    decrypt decBound Q _ ε₁ hdecLen (fun n _ adversary hW => hW.2.1 n)
    fun n r adversary hW => ?_
  rw [← eval_cca2GameOn_interleavedToSingleCapped valid encOut keyGen encrypt decrypt decBound Q
        adversary hW.2.1 false n,
      ← eval_cca2GameOn_interleavedToSingleCapped valid encOut keyGen encrypt decrypt decBound Q
        adversary hW.2.1 true n]
  exact hsingle n r (interleavedToSingleCapped valid encrypt decBound Q adversary)
    ⟨isPPT_interleavedToSingleCapped hvalid hencrypt hdecBound hQ_poly hW.1,
     isQueryBounded_interleavedToSingleCapped valid encrypt decBound Q hW.2⟩

/-- Zero-loss backward transfer: adaptive interleaved multi-challenge IND-CCA2 security for
`1 ≤ Q n` rounds implies single-challenge `1CCA` security with the exact same error and query
budgets via `CCA2AdversaryOf.toInterleaved`. -/
theorem cca2GameOn_indistinguishableWithin_of_interleaved {Msg Out Resource : Type}
    {encMsg : Msg ↪ List Bool} (valid : ℕ → List Bool → Msg → Msg → Bool)
    (encOut : Out ↪ List Bool) (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encrypt : ℕ → List Bool → Msg → ProbComp (List Bool))
    (decrypt : ℕ → List Bool → List Bool → Option Out)
    (Q : ℕ → ℕ) (Q₁ Q₂ : ℕ → Resource → ℕ) (ε : ℕ → Resource → ℝ≥0)
    (hQ_pos : ∀ n, 1 ≤ Q n)
    (hint : Game.IndistinguishableWithin
      (fun adversary n =>
        ProbComp.eval
          (interleavedCca2GameOn valid encOut keyGen encrypt decrypt adversary false n))
      (fun adversary n =>
        ProbComp.eval
          (interleavedCca2GameOn valid encOut keyGen encrypt decrypt adversary true n))
      (fun _ r adversary => adversary.IsPPT encMsg ∧
        adversary.IsQueryBounded Q (fun m => Q₁ m r) (fun m => Q₂ m r)) ε) :
    Game.IndistinguishableWithin
      (fun adversary n =>
        ProbComp.eval (cca2GameOn valid encOut keyGen encrypt decrypt adversary false n))
      (fun adversary n =>
        ProbComp.eval (cca2GameOn valid encOut keyGen encrypt decrypt adversary true n))
      (fun _ r adversary => adversary.IsPPT encMsg ∧
        adversary.IsQueryBounded (fun m => Q₁ m r) (fun m => Q₂ m r)) ε := by
  intro n r adversary hW
  have hev0 := eval_interleavedCca2GameOn_toInterleaved valid encOut keyGen encrypt decrypt
    adversary false n
  have hev1 := eval_interleavedCca2GameOn_toInterleaved valid encOut keyGen encrypt decrypt
    adversary true n
  dsimp only
  rw [← hev0, ← hev1]
  exact hint n r adversary.toInterleaved ⟨isPPT_toInterleaved hW.1,
    hW.2.toInterleaved.mono hQ_pos (fun _ => le_rfl) (fun _ => le_rfl)⟩

end Interleaved

/-! ### Non-adaptive 1CCA and IND-CPA transfers (`NonAdaptive.lean`, `CCA.lean`) -/

section NonAdaptiveAndCPA

/-- Concrete adaptive `1CCA` security implies concrete non-adaptive `1CCA` (`IND-CCA1`, zero
Phase 2 decryption queries) with zero advantage loss. -/
theorem cca2NonAdaptive_indistinguishableWithin_of_cca2 {Msg Out Resource : Type}
    {encMsg : Msg ↪ List Bool} (valid : ℕ → List Bool → Msg → Msg → Bool)
    (encOut : Out ↪ List Bool) (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encrypt : ℕ → List Bool → Msg → ProbComp (List Bool))
    (decrypt : ℕ → List Bool → List Bool → Option Out)
    (Q₁ Q₂ : ℕ → Resource → ℕ) (ε : ℕ → Resource → ℝ≥0)
    (hcca2 : Game.IndistinguishableWithin
      (fun adversary n =>
        ProbComp.eval (cca2GameOn valid encOut keyGen encrypt decrypt adversary false n))
      (fun adversary n =>
        ProbComp.eval (cca2GameOn valid encOut keyGen encrypt decrypt adversary true n))
      (fun _ r adversary => adversary.IsPPT encMsg ∧
        adversary.IsQueryBounded (fun m => Q₁ m r) (fun m => Q₂ m r)) ε) :
    Game.IndistinguishableWithin
      (fun adversary n =>
        ProbComp.eval (cca2GameOn valid encOut keyGen encrypt decrypt adversary false n))
      (fun adversary n =>
        ProbComp.eval (cca2GameOn valid encOut keyGen encrypt decrypt adversary true n))
      (fun _ r adversary => adversary.IsPPT encMsg ∧
        adversary.IsQueryBounded (fun m => Q₁ m r) (fun _ => 0)) ε := by
  intro n r adversary hW
  exact hcca2 n r adversary ⟨hW.1, hW.2.mono (fun _ => le_rfl) (fun _ => Nat.zero_le _)⟩

/-- Concrete `1CCA` security (including non-adaptive `Q₂ = 0`) implies concrete chosen-plaintext
`IND-CPA` security over uniform strict PPT adversaries with zero advantage loss via
`CCA2AdversaryOf.ofCPA`. -/
theorem cpaGameOn_indistinguishableWithin_of_cca2 {Msg Out Resource : Type}
    {encMsg : Msg ↪ List Bool} (valid : ℕ → List Bool → Msg → Msg → Bool)
    (encOut : Out ↪ List Bool) (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encrypt : ℕ → List Bool → Msg → ProbComp (List Bool))
    (decrypt : ℕ → List Bool → List Bool → Option Out)
    (Q₁ Q₂ : ℕ → Resource → ℕ) (ε : ℕ → Resource → ℝ≥0)
    (hcca2 : Game.IndistinguishableWithin
      (fun adversary n =>
        ProbComp.eval (cca2GameOn valid encOut keyGen encrypt decrypt adversary false n))
      (fun adversary n =>
        ProbComp.eval (cca2GameOn valid encOut keyGen encrypt decrypt adversary true n))
      (fun _ r adversary => adversary.IsPPT encMsg ∧
        adversary.IsQueryBounded (fun m => Q₁ m r) (fun m => Q₂ m r)) ε) :
    Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (gameOn valid keyGen encrypt adversary false n))
      (fun adversary n => ProbComp.eval (gameOn valid keyGen encrypt adversary true n))
      (fun _ _ adversary => adversary.IsPPT encMsg) ε := by
  intro n r adversary hPPT
  dsimp only
  rw [← eval_cca2GameOn_ofCPA valid encOut keyGen encrypt decrypt adversary false n,
      ← eval_cca2GameOn_ofCPA valid encOut keyGen encrypt decrypt adversary true n]
  exact hcca2 n r (CCA2AdversaryOf.ofCPA adversary)
    ⟨CCA2AdversaryOf.isPPT_ofCPA hPPT,
     (CCA2AdversaryOf.isQueryBounded_ofCPA adversary).mono (fun _ => Nat.zero_le _)
       (fun _ => Nat.zero_le _)⟩

end NonAdaptiveAndCPA

/-! ### Certified `1`-query PPT refutations (`Malleability.lean`, `Sloppy.lean`) -/

section Refutations

private theorem not_indistinguishableWithin_of_advantage_eq_one {Adv Resource : Type}
    {g0 g1 : Adv → ℕ → PMF Bool} {Within : ℕ → Resource → Adv → Prop}
    {ε : ℕ → Resource → ℝ≥0} {n : ℕ} {r : Resource} {adversary : Adv}
    (hW : Within n r adversary) (hadv : Game.advantage (g0 adversary n) (g1 adversary n) = 1)
    (hε : ε n r < 1) : ¬ Game.IndistinguishableWithin g0 g1 Within ε := by
  intro hind
  have hle := hind n r adversary hW
  rw [hadv] at hle
  exact absurd hle (not_le_of_gt hε)

private theorem not_cca2MultiGameOn_of_single_eq_one {Msg Out Resource : Type}
    (valid : ℕ → List Bool → Msg → Msg → Bool) (encOut : Out ↪ List Bool)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encrypt : ℕ → List Bool → Msg → ProbComp (List Bool))
    (decrypt : ℕ → List Bool → List Bool → Option Out)
    (Within : ℕ → Resource → MultiCCA2AdversaryOf Msg → Prop)
    (ε : ℕ → Resource → ℝ≥0) {n : ℕ} {r : Resource} {adversary : CCA2AdversaryOf Msg}
    (hW : Within n r adversary.toMulti)
    (hadv : Game.advantage
      (ProbComp.eval (cca2GameOn valid encOut keyGen encrypt decrypt adversary false n))
      (ProbComp.eval (cca2GameOn valid encOut keyGen encrypt decrypt adversary true n)) = 1)
    (hε : ε n r < 1) :
    ¬ Game.IndistinguishableWithin
      (fun adv k =>
        ProbComp.eval (cca2MultiGameOn valid encOut keyGen encrypt decrypt adv false k))
      (fun adv k =>
        ProbComp.eval (cca2MultiGameOn valid encOut keyGen encrypt decrypt adv true k))
      Within ε := by
  refine not_indistinguishableWithin_of_advantage_eq_one hW ?_ hε
  rw [eval_cca2MultiGameOn_toMulti, eval_cca2MultiGameOn_toMulti]
  exact hadv

private theorem not_interleavedCca2GameOn_of_single_eq_one {Msg Out Resource : Type}
    (valid : ℕ → List Bool → Msg → Msg → Bool) (encOut : Out ↪ List Bool)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encrypt : ℕ → List Bool → Msg → ProbComp (List Bool))
    (decrypt : ℕ → List Bool → List Bool → Option Out)
    (Within : ℕ → Resource → InterleavedCCA2AdversaryOf Msg → Prop)
    (ε : ℕ → Resource → ℝ≥0) {n : ℕ} {r : Resource} {adversary : CCA2AdversaryOf Msg}
    (hW : Within n r adversary.toInterleaved)
    (hadv : Game.advantage
      (ProbComp.eval (cca2GameOn valid encOut keyGen encrypt decrypt adversary false n))
      (ProbComp.eval (cca2GameOn valid encOut keyGen encrypt decrypt adversary true n)) = 1)
    (hε : ε n r < 1) :
    ¬ Game.IndistinguishableWithin
      (fun adv k =>
        ProbComp.eval (interleavedCca2GameOn valid encOut keyGen encrypt decrypt adv false k))
      (fun adv k =>
        ProbComp.eval (interleavedCca2GameOn valid encOut keyGen encrypt decrypt adv true k))
      Within ε := by
  refine not_indistinguishableWithin_of_advantage_eq_one hW ?_ hε
  rw [eval_interleavedCca2GameOn_toInterleaved, eval_interleavedCca2GameOn_toInterleaved]
  exact hadv

/-- The malleability attacker `maulAdversary` makes `0` Phase 1 decryption queries and at most `1`
Phase 2 decryption query. -/
theorem isQueryBounded_maulAdversary {Msg : Type} (msg₀ msg₁ : ℕ → List Bool → Msg)
    (maul : ℕ → List Bool → List Bool → List Bool) (target : ℕ → List Bool → List Bool) :
    (maulAdversary msg₀ msg₁ maul target).IsQueryBounded (fun _ => 0) (fun _ => 1) := by
  refine ⟨fun _ _ => ?_, fun n state ct => ?_⟩
  · dsimp only [maulAdversary]
    exact IsCostBounded.pure _ 0
  · dsimp only [maulAdversary]
    exact (ProbOracleComp.IsQueryBounded.query ((), maul n state ct)).bind fun _ =>
      IsCostBounded.pure _ 0

/-- The sloppy-decryption attacker `sloppyAdversary` makes `0` Phase 1 decryption queries and at
most `1` Phase 2 decryption query. -/
theorem isQueryBounded_sloppyAdversary {Msg : Type} (encMsg : Msg ↪ List Bool)
    (msg₀ msg₁ : ℕ → List Bool → Msg) :
    (sloppyAdversary encMsg msg₀ msg₁).IsQueryBounded (fun _ => 0) (fun _ => 1) :=
  isQueryBounded_maulAdversary msg₀ msg₁ _ _

/-- Any concrete `1CCA` class admitting `maulAdversary` at `(n, r)` cannot achieve
indistinguishability below error `1`. -/
theorem not_cca2GameOn_indistinguishableWithin_of_maulAdversary {Msg Out Resource : Type}
    (valid : ℕ → List Bool → Msg → Msg → Bool) (encOut : Out ↪ List Bool)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encrypt : ℕ → List Bool → Msg → ProbComp (List Bool))
    (decrypt : ℕ → List Bool → List Bool → Option Out)
    (msg₀ msg₁ : ℕ → List Bool → Msg) (maul : ℕ → List Bool → List Bool → List Bool)
    (target : ℕ → List Bool → List Bool)
    (Within : ℕ → Resource → CCA2AdversaryOf Msg → Prop)
    (ε : ℕ → Resource → ℝ≥0) (n : ℕ) (r : Resource)
    (hvalid : ∀ keys ∈ (keyGen n).eval.support,
      valid n keys.1 (msg₀ n keys.1) (msg₁ n keys.1) = true)
    (hmaul : ∀ bit : Bool, ∀ keys ∈ (keyGen n).eval.support,
      ∀ ct ∈ (encrypt n keys.1 (if bit then msg₁ n keys.1 else msg₀ n keys.1)).eval.support,
        maul n keys.1 ct ≠ ct ∧
        (encOption encOut (decrypt n keys.2 (maul n keys.1 ct)) = target n keys.1 ↔
          bit = true))
    (hW : Within n r (maulAdversary msg₀ msg₁ maul target)) (hε : ε n r < 1) :
    ¬ Game.IndistinguishableWithin
      (fun adversary k =>
        ProbComp.eval (cca2GameOn valid encOut keyGen encrypt decrypt adversary false k))
      (fun adversary k =>
        ProbComp.eval (cca2GameOn valid encOut keyGen encrypt decrypt adversary true k))
      Within ε :=
  not_indistinguishableWithin_of_advantage_eq_one hW
    (advantage_cca2GameOn_maulAdversary hvalid hmaul) hε

/-- Any concrete batch multi-challenge IND-CCA2 class admitting
`(maulAdversary msg₀ msg₁ maul target).toMulti` at `(n, r)` cannot achieve indistinguishability
below error `1`. -/
theorem not_cca2MultiGameOn_indistinguishableWithin_of_maulAdversary {Msg Out Resource : Type}
    (valid : ℕ → List Bool → Msg → Msg → Bool) (encOut : Out ↪ List Bool)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encrypt : ℕ → List Bool → Msg → ProbComp (List Bool))
    (decrypt : ℕ → List Bool → List Bool → Option Out)
    (msg₀ msg₁ : ℕ → List Bool → Msg) (maul : ℕ → List Bool → List Bool → List Bool)
    (target : ℕ → List Bool → List Bool)
    (Within : ℕ → Resource → MultiCCA2AdversaryOf Msg → Prop)
    (ε : ℕ → Resource → ℝ≥0) (n : ℕ) (r : Resource)
    (hvalid : ∀ keys ∈ (keyGen n).eval.support,
      valid n keys.1 (msg₀ n keys.1) (msg₁ n keys.1) = true)
    (hmaul : ∀ bit : Bool, ∀ keys ∈ (keyGen n).eval.support,
      ∀ ct ∈ (encrypt n keys.1 (if bit then msg₁ n keys.1 else msg₀ n keys.1)).eval.support,
        maul n keys.1 ct ≠ ct ∧
        (encOption encOut (decrypt n keys.2 (maul n keys.1 ct)) = target n keys.1 ↔
          bit = true))
    (hW : Within n r (maulAdversary msg₀ msg₁ maul target).toMulti) (hε : ε n r < 1) :
    ¬ Game.IndistinguishableWithin
      (fun adversary k =>
        ProbComp.eval (cca2MultiGameOn valid encOut keyGen encrypt decrypt adversary false k))
      (fun adversary k =>
        ProbComp.eval (cca2MultiGameOn valid encOut keyGen encrypt decrypt adversary true k))
      Within ε :=
  not_cca2MultiGameOn_of_single_eq_one valid encOut keyGen encrypt decrypt Within ε hW
    (advantage_cca2GameOn_maulAdversary hvalid hmaul) hε

/-- Any concrete adaptive interleaved IND-CCA2 class admitting
`(maulAdversary msg₀ msg₁ maul target).toInterleaved` at `(n, r)` cannot achieve
indistinguishability below error `1`. -/
theorem not_interleavedCca2GameOn_indistinguishableWithin_of_maulAdversary
    {Msg Out Resource : Type}
    (valid : ℕ → List Bool → Msg → Msg → Bool) (encOut : Out ↪ List Bool)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encrypt : ℕ → List Bool → Msg → ProbComp (List Bool))
    (decrypt : ℕ → List Bool → List Bool → Option Out)
    (msg₀ msg₁ : ℕ → List Bool → Msg) (maul : ℕ → List Bool → List Bool → List Bool)
    (target : ℕ → List Bool → List Bool)
    (Within : ℕ → Resource → InterleavedCCA2AdversaryOf Msg → Prop)
    (ε : ℕ → Resource → ℝ≥0) (n : ℕ) (r : Resource)
    (hvalid : ∀ keys ∈ (keyGen n).eval.support,
      valid n keys.1 (msg₀ n keys.1) (msg₁ n keys.1) = true)
    (hmaul : ∀ bit : Bool, ∀ keys ∈ (keyGen n).eval.support,
      ∀ ct ∈ (encrypt n keys.1 (if bit then msg₁ n keys.1 else msg₀ n keys.1)).eval.support,
        maul n keys.1 ct ≠ ct ∧
        (encOption encOut (decrypt n keys.2 (maul n keys.1 ct)) = target n keys.1 ↔
          bit = true))
    (hW : Within n r (maulAdversary msg₀ msg₁ maul target).toInterleaved) (hε : ε n r < 1) :
    ¬ Game.IndistinguishableWithin
      (fun adversary k =>
        ProbComp.eval (interleavedCca2GameOn valid encOut keyGen encrypt decrypt adversary false k))
      (fun adversary k =>
        ProbComp.eval (interleavedCca2GameOn valid encOut keyGen encrypt decrypt adversary true k))
      Within ε :=
  not_interleavedCca2GameOn_of_single_eq_one valid encOut keyGen encrypt decrypt Within ε hW
    (advantage_cca2GameOn_maulAdversary hvalid hmaul) hε

/-- Any concrete `1CCA` class admitting `sloppyAdversary` at `(n, r)` cannot achieve
indistinguishability below error `1` for `sloppyEncrypt` / `sloppyDecrypt`. -/
theorem not_cca2GameOn_indistinguishableWithin_of_sloppy {Msg Resource : Type}
    (valid : ℕ → List Bool → Msg → Msg → Bool) (encMsg : Msg ↪ List Bool)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encrypt : ℕ → List Bool → Msg → ProbComp (List Bool))
    (decrypt : ℕ → List Bool → List Bool → Option Msg)
    (msg₀ msg₁ : ℕ → List Bool → Msg)
    (Within : ℕ → Resource → CCA2AdversaryOf Msg → Prop)
    (ε : ℕ → Resource → ℝ≥0) (n : ℕ) (r : Resource)
    (hcorr : PKE.Correct { keyGen := keyGen n, encrypt := encrypt n, decrypt := decrypt n })
    (hvalid : ∀ keys ∈ (keyGen n).eval.support,
      valid n keys.1 (msg₀ n keys.1) (msg₁ n keys.1) = true)
    (hne : ∀ keys ∈ (keyGen n).eval.support, msg₀ n keys.1 ≠ msg₁ n keys.1)
    (hW : Within n r (sloppyAdversary encMsg msg₀ msg₁)) (hε : ε n r < 1) :
    ¬ Game.IndistinguishableWithin
      (fun adversary k =>
        ProbComp.eval (cca2GameOn valid encMsg keyGen (sloppyEncrypt encrypt)
          (sloppyDecrypt decrypt) adversary false k))
      (fun adversary k =>
        ProbComp.eval (cca2GameOn valid encMsg keyGen (sloppyEncrypt encrypt)
          (sloppyDecrypt decrypt) adversary true k))
      Within ε :=
  not_indistinguishableWithin_of_advantage_eq_one hW
    (advantage_cca2GameOn_sloppyAdversary hcorr hvalid hne) hε

/-- Any concrete batch multi-challenge IND-CCA2 class admitting
`(sloppyAdversary encMsg msg₀ msg₁).toMulti` at `(n, r)` cannot achieve indistinguishability below
error `1` for `sloppyEncrypt` / `sloppyDecrypt`. -/
theorem not_cca2MultiGameOn_indistinguishableWithin_of_sloppy {Msg Resource : Type}
    (valid : ℕ → List Bool → Msg → Msg → Bool) (encMsg : Msg ↪ List Bool)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encrypt : ℕ → List Bool → Msg → ProbComp (List Bool))
    (decrypt : ℕ → List Bool → List Bool → Option Msg)
    (msg₀ msg₁ : ℕ → List Bool → Msg)
    (Within : ℕ → Resource → MultiCCA2AdversaryOf Msg → Prop)
    (ε : ℕ → Resource → ℝ≥0) (n : ℕ) (r : Resource)
    (hcorr : PKE.Correct { keyGen := keyGen n, encrypt := encrypt n, decrypt := decrypt n })
    (hvalid : ∀ keys ∈ (keyGen n).eval.support,
      valid n keys.1 (msg₀ n keys.1) (msg₁ n keys.1) = true)
    (hne : ∀ keys ∈ (keyGen n).eval.support, msg₀ n keys.1 ≠ msg₁ n keys.1)
    (hW : Within n r (sloppyAdversary encMsg msg₀ msg₁).toMulti) (hε : ε n r < 1) :
    ¬ Game.IndistinguishableWithin
      (fun adversary k =>
        ProbComp.eval (cca2MultiGameOn valid encMsg keyGen (sloppyEncrypt encrypt)
          (sloppyDecrypt decrypt) adversary false k))
      (fun adversary k =>
        ProbComp.eval (cca2MultiGameOn valid encMsg keyGen (sloppyEncrypt encrypt)
          (sloppyDecrypt decrypt) adversary true k))
      Within ε :=
  not_cca2MultiGameOn_of_single_eq_one valid encMsg keyGen (sloppyEncrypt encrypt)
    (sloppyDecrypt decrypt) Within ε hW
    (advantage_cca2GameOn_sloppyAdversary hcorr hvalid hne) hε

/-- Any concrete adaptive interleaved IND-CCA2 class admitting
`(sloppyAdversary encMsg msg₀ msg₁).toInterleaved` at `(n, r)` cannot achieve
indistinguishability below error `1` for `sloppyEncrypt` / `sloppyDecrypt`. -/
theorem not_interleavedCca2GameOn_indistinguishableWithin_of_sloppy {Msg Resource : Type}
    (valid : ℕ → List Bool → Msg → Msg → Bool) (encMsg : Msg ↪ List Bool)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encrypt : ℕ → List Bool → Msg → ProbComp (List Bool))
    (decrypt : ℕ → List Bool → List Bool → Option Msg)
    (msg₀ msg₁ : ℕ → List Bool → Msg)
    (Within : ℕ → Resource → InterleavedCCA2AdversaryOf Msg → Prop)
    (ε : ℕ → Resource → ℝ≥0) (n : ℕ) (r : Resource)
    (hcorr : PKE.Correct { keyGen := keyGen n, encrypt := encrypt n, decrypt := decrypt n })
    (hvalid : ∀ keys ∈ (keyGen n).eval.support,
      valid n keys.1 (msg₀ n keys.1) (msg₁ n keys.1) = true)
    (hne : ∀ keys ∈ (keyGen n).eval.support, msg₀ n keys.1 ≠ msg₁ n keys.1)
    (hW : Within n r (sloppyAdversary encMsg msg₀ msg₁).toInterleaved) (hε : ε n r < 1) :
    ¬ Game.IndistinguishableWithin
      (fun adversary k =>
        ProbComp.eval (interleavedCca2GameOn valid encMsg keyGen (sloppyEncrypt encrypt)
          (sloppyDecrypt decrypt) adversary false k))
      (fun adversary k =>
        ProbComp.eval (interleavedCca2GameOn valid encMsg keyGen (sloppyEncrypt encrypt)
          (sloppyDecrypt decrypt) adversary true k))
      Within ε :=
  not_interleavedCca2GameOn_of_single_eq_one valid encMsg keyGen (sloppyEncrypt encrypt)
    (sloppyDecrypt decrypt) Within ε hW
    (advantage_cca2GameOn_sloppyAdversary hcorr hvalid hne) hε

end Refutations

end Cslib.Crypto.Encryption
