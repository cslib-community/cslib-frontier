/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.GMW.Sequential
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Foundations.Analysis.ENNRealNatDiv
import CslibFrontier.Probability.PMF.Uniform

/-!
# Concrete Soundness, Sequential Repetition, and Cheating-Prover Sharpness for GMW

Packages the 3-copy masked-3SAT GMW zero-knowledge protocol
(`CslibFrontier/Crypto/Computational/GMW/Protocol.lean`,
`CslibFrontier/Crypto/Computational/GMW/Soundness.lean`, and
`CslibFrontier/Crypto/Computational/GMW/Sequential.lean`) into `Game.SuccWithin` concrete
completeness, soundness, and `t`-round sequential repetition bounds, together with an explicit
challenge-guessing cheating prover proving `1 / 8` single-round and `(1 / 8) ^ (t n)` sequential
sharpness lower bounds.

## Main definitions

* `Cslib.Crypto.GMW.interactionGame`: `Game` induced by running any `WordOracleComp` verifier
  against a stateful `Prover`.
* `Cslib.Crypto.GMW.gmwSingleGame`, `Cslib.Crypto.GMW.gmwSeqGame`: single-round and `t`-round
  sequential GMW verifier games parameterized by `Prover Unit`.
* `Cslib.Crypto.GMW.gmwCheatProver`, `Cslib.Crypto.GMW.gmwSeqCheatProver`: deterministic
  challenge-guessing cheating provers answering every commitment query with simulated bits for a
  fixed challenge `[false, false, false]` using zero-filled seeds and pads.

## Main results

* `Cslib.Crypto.GMW.succProbability_gmwSingleGame_gmwProver`,
  `Cslib.Crypto.GMW.succProbability_gmwSeqGame_gmwSeqProver`: exact `1`-probability completeness
  for valid `ThreeSAT` witnesses.
* `Cslib.Crypto.GMW.replicateVerifier_succWithin`: generic `p ^ (t n)` concrete sequential
  soundness amplification for arbitrary interactive verifiers over any resource predicate `Within`.
* `Cslib.Crypto.GMW.gmwSingle_succWithin`, `Cslib.Crypto.GMW.gmwSeq_succWithin`: unconditional
  `Game.SuccWithin` soundness bounds `1 / 3` and `(1 / 3) ^ (t n)` on unsatisfiable formulas
  whenever `3 * k + 1 ≤ length k`.
* `Cslib.Crypto.GMW.gmwSingleGame_cheatProver_ge`,
  `Cslib.Crypto.GMW.gmwSingleGame_cheatProver_eq`,
  `Cslib.Crypto.GMW.not_gmwSingle_succWithin_of_admits`,
  `Cslib.Crypto.GMW.gmwSeqGame_cheatProver_ge`,
  `Cslib.Crypto.GMW.gmwSeqGame_cheatProver_eq`,
  `Cslib.Crypto.GMW.not_gmwSeq_succWithin_of_admits`: concrete cheating-prover lower bounds and
  exact `1 / 8` / `(1 / 8) ^ (t n)` equalities refuting sub-threshold `Game.SuccWithin` over
  arbitrary resource predicates `Within` admitting the cheating prover (`hP`).
-/

@[expose] public section

namespace Cslib.Crypto.GMW

open Cslib.Complexity Cslib.Probability Cslib.Logic.PL
open scoped NNReal ENNReal

/-! ### Concrete interaction games and `toNNReal` bridges -/

/-- Concrete `Game` induced by running `verifier n` against the stateful prover `P`. -/
noncomputable def interactionGame {Operation : Type}
    (verifier : ℕ → WordOracleComp Operation Bool) (P : Prover Operation) (n : ℕ) : Game :=
  (P.run (verifier n) P.init).map Prod.fst

/-- Single-round concrete GMW verifier game on instance `f a` for stateful provers `P`. -/
noncomputable def gmwSingleGame {α : Type} (generator : List Bool → List Bool)
    (length : ℕ → ℕ) (f : α → CNF ℕ) (a : α) (P : Prover Unit) (n : ℕ) : Game :=
  interactionGame (fun k => gmwVerifier generator length f k a) P n

/-- Sequentially repeated concrete GMW verifier game (`t n` rounds) on instance `f a`. -/
noncomputable def gmwSeqGame {α : Type} (generator : List Bool → List Bool)
    (length : ℕ → ℕ) (f : α → CNF ℕ) (t : ℕ → ℕ) (a : α) (P : Prover Unit) (n : ℕ) : Game :=
  interactionGame (fun k => gmwSeqVerifier generator length f t k a) P n

theorem succProbability_interactionGame {Operation : Type}
    (verifier : ℕ → WordOracleComp Operation Bool) (P : Prover Operation) (n : ℕ) :
    Game.succProbability (interactionGame verifier P n) = (acceptProb (verifier n) P).toNNReal :=
  rfl

private theorem acceptProb_le_coe_of_succProbability_le {Operation : Type}
    {verifier : WordOracleComp Operation Bool} {P : Prover Operation} {c : ℝ≥0}
    (h : Game.succProbability ((P.run verifier P.init).map Prod.fst) ≤ c) :
    acceptProb verifier P ≤ (c : ℝ≥0∞) := by
  have hne : acceptProb verifier P ≠ ⊤ := PMF.apply_ne_top _ _
  calc
    acceptProb verifier P = ((acceptProb verifier P).toNNReal : ℝ≥0∞) :=
      (ENNReal.coe_toNNReal hne).symm
    _ ≤ (c : ℝ≥0∞) := ENNReal.coe_le_coe.mpr h

private theorem succProbability_le_of_acceptProb_le {Operation : Type}
    {verifier : WordOracleComp Operation Bool} {P : Prover Operation} {c : ℝ≥0}
    (h : acceptProb verifier P ≤ (c : ℝ≥0∞)) :
    Game.succProbability ((P.run verifier P.init).map Prod.fst) ≤ c := by
  simpa [Game.succProbability, acceptProb] using ENNReal.toNNReal_mono ENNReal.coe_ne_top h

private theorem le_succProbability_of_le_acceptProb {Operation : Type}
    {verifier : WordOracleComp Operation Bool} {P : Prover Operation} {c : ℝ≥0}
    (h : (c : ℝ≥0∞) ≤ acceptProb verifier P) :
    c ≤ Game.succProbability ((P.run verifier P.init).map Prod.fst) := by
  simpa [Game.succProbability, acceptProb] using
    ENNReal.toNNReal_mono (PMF.apply_ne_top ((P.run verifier P.init).map Prod.fst) true) h

/-! ### Exact completeness (`succProbability = 1`) -/

/-- Exact `1`-probability completeness for single-round `gmwSingleGame` on valid `ThreeSAT`
witnesses. -/
theorem succProbability_gmwSingleGame_gmwProver {α : Type} {generator : List Bool → List Bool}
    {length : ℕ → ℕ} (hlen : ∀ seed, (generator seed).length = length seed.length)
    (f : α → CNF ℕ) (n : ℕ) (a : α) {w : List Bool}
    (hw : ThreeSAT.verifier (f a, w) = true) :
    Game.succProbability
      (gmwSingleGame generator length f a
        (gmwProver generator (n + 7) (length (n + 7)) (f a) w) n) = 1 := by
  rw [gmwSingleGame, succProbability_interactionGame,
    acceptProb_gmwVerifier_gmwProver hlen f n a hw, ENNReal.toNNReal_one]

/-- Exact `1`-probability completeness for sequentially repeated `gmwSeqGame` on valid `ThreeSAT`
witnesses. -/
theorem succProbability_gmwSeqGame_gmwSeqProver {α : Type} {generator : List Bool → List Bool}
    {length : ℕ → ℕ} (hlen : ∀ seed, (generator seed).length = length seed.length)
    (f : α → CNF ℕ) (t : ℕ → ℕ) (n : ℕ) (a : α) {w : List Bool}
    (hw : ThreeSAT.verifier (f a, w) = true) :
    Game.succProbability
      (gmwSeqGame generator length f t a
        (gmwSeqProver generator (n + 7) (length (n + 7)) (f a) w (t n)) n) = 1 := by
  rw [gmwSeqGame, succProbability_interactionGame,
    acceptProb_gmwSeqVerifier_gmwSeqProver hlen f t n a hw, ENNReal.toNNReal_one]

/-! ### Unconditional `Game.SuccWithin` soundness and `p ^ t` sequential amplification -/

/-- Generic `t n`-round sequential soundness amplification packaged as `Game.SuccWithin`: if no
stateful prover convinces `verifier n` with probability above `p n`, then repeating `verifier n`
sequentially `t n` times has concrete soundness error at most `(p n) ^ (t n)` against arbitrary
resource predicates `Within`. -/
theorem replicateVerifier_succWithin {Operation Resource : Type}
    (verifier : ℕ → WordOracleComp Operation Bool) (p : ℕ → ℝ≥0) (t : ℕ → ℕ)
    (Within : ℕ → Resource → Prover Operation → Prop)
    (hsingle : ∀ n (P : Prover Operation),
      Game.succProbability (interactionGame verifier P n) ≤ p n) :
    Game.SuccWithin
      (interactionGame fun n => (fun bs => bs.all id) <$> OracleComp.replicate (t n) (verifier n))
      Within (fun n _ => (p n) ^ (t n)) := by
  intro n _ P _
  refine succProbability_le_of_acceptProb_le ?_
  have hle : acceptProb ((fun bs => bs.all id) <$> OracleComp.replicate (t n) (verifier n)) P ≤
      ((p n : ℝ≥0∞) ^ (t n)) :=
    acceptProb_replicate_all_le
      (fun Q => acceptProb_le_coe_of_succProbability_le (hsingle n Q)) (t n) P
  simpa only [ENNReal.coe_pow] using hle

/-- Single-round concrete GMW `Game.SuccWithin` soundness (`1 / 3`) on unsatisfiable formulas over
arbitrary prover resource predicates `Within`. -/
theorem gmwSingle_succWithin {α Resource : Type} {generator : List Bool → List Bool}
    {length : ℕ → ℕ} (hlen : ∀ seed, (generator seed).length = length seed.length)
    (hstretch : ∀ k, 3 * k + 1 ≤ length k)
    (f : α → CNF ℕ) (a : α) (hnot : f a ∉ ThreeSAT)
    (Within : ℕ → Resource → Prover Unit → Prop) :
    Game.SuccWithin (gmwSingleGame generator length f a) Within (fun _ _ => 1 / 3) := by
  intro n _ P _
  refine succProbability_le_of_acceptProb_le ?_
  calc
    acceptProb (gmwVerifier generator length f n a) P ≤ (1 / 3 : ℝ≥0∞) :=
      acceptProb_gmwVerifier_le hlen hstretch f n a hnot P
    _ = (((1 / 3 : ℝ≥0) : ℝ≥0∞)) := by norm_num

/-- `t n`-round sequentially repeated GMW `Game.SuccWithin` soundness (`(1 / 3) ^ (t n)`) on
unsatisfiable formulas over arbitrary prover resource predicates `Within`. -/
theorem gmwSeq_succWithin {α Resource : Type} {generator : List Bool → List Bool}
    {length : ℕ → ℕ} (hlen : ∀ seed, (generator seed).length = length seed.length)
    (hstretch : ∀ k, 3 * k + 1 ≤ length k)
    (f : α → CNF ℕ) (t : ℕ → ℕ) (a : α) (hnot : f a ∉ ThreeSAT)
    (Within : ℕ → Resource → Prover Unit → Prop) :
    Game.SuccWithin (gmwSeqGame generator length f t a) Within
      (fun n _ => (1 / 3 : ℝ≥0) ^ (t n)) := by
  intro n r P hP
  rw [gmwSeqGame]
  exact replicateVerifier_succWithin (fun k => gmwVerifier generator length f k a)
    (fun _ => 1 / 3) t Within (fun k Q => gmwSingle_succWithin hlen hstretch f a hnot
      (fun _ (_ : Unit) _ => True) k () Q trivial) n r P hP

/-! ### Challenge-guessing cheating provers and `1 / 8` / `(1 / 8) ^ (t n)` sharpness -/

private def cheatBits (φ : CNF ℕ) : List Bool :=
  let z := List.replicate φ.vars.length false
  simBits φ [false, false, false] z z z

private def cheatSeeds (s : ℕ) (φ : CNF ℕ) : List (List Bool) :=
  List.replicate (totalLen φ) (List.replicate s false)

private def cheatPads (m : ℕ) (φ : CNF ℕ) : List (List Bool) :=
  List.replicate (totalLen φ) (List.replicate m false)

private def cheatReply1 (generator : List Bool → List Bool) (s m : ℕ) (φ : CNF ℕ)
    (r : List Bool) : List Bool :=
  let bits := cheatBits φ
  proverReply1 generator m r (allOpenFlags φ [false, false, false] bits) bits
    (cheatSeeds s φ) (cheatPads m φ)

private def cheatReply2 (s : ℕ) (φ : CNF ℕ) : List Bool :=
  proverReply2 s φ [false, false, false] (cheatBits φ) (cheatSeeds s φ)

/-- Deterministic single-round cheating prover guessing challenge `[false, false, false]` with
simulated bits and zero-filled seeds and pads. -/
noncomputable def gmwCheatProver (generator : List Bool → List Bool) (s m : ℕ) (φ : CNF ℕ) :
    Prover Unit :=
  { State := TwoRoundState
    init := .init
    respond := fun q st =>
      let z := List.replicate φ.vars.length false
      let bits := simBits φ [false, false, false] z z z
      let flags := allOpenFlags φ [false, false, false] bits
      let seeds := List.replicate (totalLen φ) (List.replicate s false)
      let pads := List.replicate (totalLen φ) (List.replicate m false)
      PMF.pure (twoRoundStep (fun r => proverReply1 generator m r flags bits seeds pads)
        (fun _ => proverReply2 s φ [false, false, false] bits seeds) q.2 st) }

/-- Deterministic multi-round cheating prover repeating the `[false, false, false]` guessing
strategy independently across sequential two-round GMW sessions (`State := Bool`). -/
noncomputable def gmwSeqCheatProver (generator : List Bool → List Bool) (s m : ℕ) (φ : CNF ℕ) :
    Prover Unit :=
  { State := Bool
    init := false
    respond := fun q (st : Bool) =>
      let z := List.replicate φ.vars.length false
      let bits := simBits φ [false, false, false] z z z
      let flags := allOpenFlags φ [false, false, false] bits
      let seeds := List.replicate (totalLen φ) (List.replicate s false)
      let pads := List.replicate (totalLen φ) (List.replicate m false)
      PMF.pure (if st then (proverReply2 s φ [false, false, false] bits seeds, false)
        else (proverReply1 generator m q.2 flags bits seeds pads, true)) }

private noncomputable def cheatRespond (generator : List Bool → List Bool) (s m : ℕ)
    (φ : CNF ℕ) : Unit × List Bool → TwoRoundState → PMF (List Bool × TwoRoundState) :=
  fun q st => PMF.pure (twoRoundStep (cheatReply1 generator s m φ) (fun _ => cheatReply2 s φ)
    q.2 st)

private theorem gmwCheatProver_eq_struct (generator : List Bool → List Bool) (s m : ℕ)
    (φ : CNF ℕ) :
    gmwCheatProver generator s m φ =
      { State := TwoRoundState, init := .init, respond := cheatRespond generator s m φ } :=
  rfl

private noncomputable def seqCheatRespond (generator : List Bool → List Bool) (s m : ℕ)
    (φ : CNF ℕ) : Unit × List Bool → Bool → PMF (List Bool × Bool) :=
  fun q (st : Bool) =>
    PMF.pure (if st then (cheatReply2 s φ, false)
      else (cheatReply1 generator s m φ q.2, true))

private theorem gmwSeqCheatProver_eq_struct (generator : List Bool → List Bool) (s m : ℕ)
    (φ : CNF ℕ) :
    gmwSeqCheatProver generator s m φ =
      { State := Bool, init := false, respond := seqCheatRespond generator s m φ } :=
  rfl

private theorem length_mem_cheatNaorCommitSplit {generator : List Bool → List Bool}
    {length : ℕ → ℕ} {s : ℕ} {φ : CNF ℕ} {r : List Bool}
    (hlen : ∀ seed, (generator seed).length = length seed.length) :
    ∀ u ∈ naorCommitSplit generator (BitString.listRow (length s) 0 r)
        (allOpenFlags φ [false, false, false] (cheatBits φ)) (cheatBits φ)
        (cheatSeeds s φ) (cheatPads (length s) φ),
      u.length = length s := by
  let m := length s
  let bits := cheatBits φ
  let flags := allOpenFlags φ [false, false, false] bits
  let seeds := cheatSeeds s φ
  let pads := cheatPads m φ
  rw [naorCommitSplit_eq_map]
  intro u hu
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hu
  rw [List.mem_range] at hi
  have hi_tot : i < totalLen φ := by simpa [bits, cheatBits] using hi
  have hseed : (cheatSeeds s φ)[i]?.getD [] = List.replicate s false := by
    simp [cheatSeeds, hi_tot]
  have hpad : (cheatPads (length s) φ)[i]?.getD [] = List.replicate (length s) false := by
    simp [cheatPads, hi_tot]
  cases hflag : flags.getD i false
  · simp [naorCommitAt, hpad]
  · simp [naorCommitAt, length_naorCommit, hlen, hseed]

private theorem cheatReply1_eq_flatten {generator : List Bool → List Bool} {length : ℕ → ℕ}
    {s : ℕ} {φ : CNF ℕ} (r : List Bool)
    (hlen : ∀ seed, (generator seed).length = length seed.length) :
    cheatReply1 generator s (length s) φ r =
      (naorCommitSplit generator (BitString.listRow (length s) 0 r)
        (allOpenFlags φ [false, false, false] (cheatBits φ)) (cheatBits φ)
        (cheatSeeds s φ) (cheatPads (length s) φ)).flatten := by
  let m := length s
  let bits := cheatBits φ
  let flags := allOpenFlags φ [false, false, false] bits
  let seeds := cheatSeeds s φ
  let pads := cheatPads m φ
  have hlen_flat :
      (naorCommitSplit generator (BitString.listRow m 0 r) flags bits seeds pads).flatten.length =
        bits.length * m := by
    rw [List.length_flatten, List.map_congr_left (length_mem_cheatNaorCommitSplit hlen),
      List.map_const']
    simp [naorCommitSplit_eq_map, bits, m]
  rw [cheatReply1, proverReply1, List.take_of_length_le]
  simpa [List.length_flatten, bits, flags, seeds, pads, m] using hlen_flat.le

private theorem length_cheatReply1_le (generator : List Bool → List Bool) (s m : ℕ) (φ : CNF ℕ)
    (r : List Bool) :
    (cheatReply1 generator s m φ r).length ≤ totalLen φ * m := by
  simp [cheatReply1, proverReply1, cheatBits]

private theorem length_cheatReply2 (s : ℕ) (φ : CNF ℕ) :
    (cheatReply2 s φ).length = totalLen φ * (s + 1) := by
  rw [cheatReply2, length_proverReply2_any]
  simp [cheatBits]

private theorem verifyTranscript_cheat_zero (generator : List Bool → List Bool)
    {length : ℕ → ℕ} {s : ℕ} {φ : CNF ℕ} (hwidth : ∀ c ∈ φ, c.length ≤ 3)
    (hlen : ∀ seed, (generator seed).length = length seed.length) (r : List Bool) :
    verifyTranscript generator s (length s) φ r (cheatReply1 generator s (length s) φ r)
      [false, false, false] (cheatReply2 s φ) = true := by
  let m := length s
  let K := totalLen φ
  let bits := cheatBits φ
  let flags := allOpenFlags φ [false, false, false] bits
  let seeds := cheatSeeds s φ
  let z := List.replicate φ.vars.length false
  have hbits_len : bits.length = K := length_simBits φ [false, false, false] z z z
  have hmask : naorMaskBits flags bits = bits :=
    naorMaskBits_simBits φ [false, false, false] z z z
  have hmask_len : (naorMaskBits flags bits).length = K := by rw [hmask, hbits_len]
  have htake : (cheatReply2 s φ).take K = bits := by
    dsimp only [cheatReply2, proverReply2]
    rw [show naorMaskBits (allOpenFlags φ [false, false, false] (cheatBits φ)) (cheatBits φ) =
      cheatBits φ from hmask, List.take_left' (by simpa [K, bits] using hbits_len)]
  have hdrop : (cheatReply2 s φ).drop K = (naorSelectSeeds s flags bits seeds).flatten := by
    dsimp only [cheatReply2, proverReply2]
    rw [show naorMaskBits (allOpenFlags φ [false, false, false] (cheatBits φ)) (cheatBits φ) =
      cheatBits φ from hmask, List.drop_left' (by simpa [K, bits] using hbits_len)]
  have hseeds_len : seeds.length = K := List.length_replicate
  have hseed_each : ∀ sd ∈ seeds, sd.length = s := fun sd hsd => by
    obtain ⟨_, rfl⟩ := List.mem_replicate.mp hsd
    simp
  dsimp only [verifyTranscript, K]
  rw [htake, hdrop]
  refine (Bool.and_eq_true _ _).mpr ⟨by
    simp only [bits, cheatBits, gmwCopy0_simBits, gmwCopy1_simBits, gmwCopy2_simBits,
      verifyCopyBits_simCopyBits, Bool.and_true, List.all_eq_true, decide_eq_true_eq]
    exact fun c hc => hwidth c hc, ?_⟩
  simp only [verifyCommitments, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_true', beq_iff_eq]
  intro i hi
  by_cases hfi : flags.getD i false = true
  · right
    have hi_bits : i < bits.length := hbits_len ▸ hi
    have hseed_mem : seeds.getD i [] ∈ seeds := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
      exact List.getElem_mem _
    have hseed_i : BitString.listRow s i (naorSelectSeeds s flags bits seeds).flatten =
        seeds.getD i [] := by
      rw [BitString.listRow_flatten (fun _ h => length_mem_naorSelectSeeds h) (by simp [hi_bits]),
        getD_naorSelectSeeds s flags bits seeds i hi_bits, hfi]
      simp only [↓reduceIte, BitString.listRow, Nat.zero_mul, List.drop_zero,
        List.take_left' (hseed_each _ hseed_mem)]
    have hcommit_i : BitString.listRow m i (cheatReply1 generator s m φ r) =
        naorCommit generator (BitString.listRow m 0 r) (bits.getD i false) (seeds.getD i []) := by
      rw [cheatReply1_eq_flatten r hlen,
        BitString.listRow_flatten (length_mem_cheatNaorCommitSplit hlen)
          (by simpa [bits] using hi_bits),
        getD_naorCommitSplit _ _ _ _ _ _ i (by simpa [bits] using hi_bits)]
      have hfi' : (allOpenFlags φ [false, false, false] (cheatBits φ)).getD i false = true := hfi
      rw [hfi']
      simp [naorCommitAt, bits, seeds, m]
    change naorCommit generator (BitString.listRow m 0 r) (bits.getD i false)
        (BitString.listRow s i (naorSelectSeeds s flags bits seeds).flatten) =
      BitString.listRow m i (cheatReply1 generator s m φ r)
    rw [hseed_i, hcommit_i]
  · left
    exact Bool.eq_false_iff.mpr hfi

private theorem verifyCopyBits_true_cheatCopy_false {φ : CNF ℕ}
    (hwidth : ∀ c ∈ φ, c.length ≤ 3)
    (hfail : ∃ c ∈ φ, c.eval (fun _ => false) = false) :
    verifyCopyBits φ true (simCopyBits φ false (List.replicate φ.vars.length false)) = false := by
  let z := List.replicate φ.vars.length false
  obtain ⟨c, hc_mem, hc_eval⟩ := hfail
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hc_mem
  have hk_bound : k * 8 < 8 * φ.length := by omega
  have hrow_act : BitString.listRow 8 k
      (activeTableFlags φ (vPart φ (simCopyBits φ false z))) =
      clauseActiveRow φ (vPart φ (simCopyBits φ false z)) φ[k] := by
    rw [activeTableFlags, BitString.listRow_flatten (by simp) (by simpa using hk)]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
  have hrow_tab : BitString.listRow 8 k
      (tablePart φ (simCopyBits φ false z)) =
      clauseTableRow φ (mPart φ (simCopyBits φ false z)) φ[k] := by
    rw [tablePart_simCopyBits_false, mPart_simCopyBits_false, tableBits,
      BitString.listRow_flatten (by simp) (by simpa using hk)]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
  have hrow_z : BitString.listRow φ.vars.length 0 z = z := by
    simp [BitString.listRow, z]
  have hvpart : vPart φ (simCopyBits φ false z) = z := by
    simp only [vPart, simCopyBits, Bool.false_eq_true, ↓reduceIte, hrow_z, z]
    rw [List.append_assoc, List.drop_append_of_le_length (by simp), List.drop_replicate,
      Nat.sub_self, List.replicate_zero, List.nil_append, List.take_left' (by simp)]
  have hvar0 : ∀ v, varBit φ (vPart φ (simCopyBits φ false z)) v = false := fun v => by
    rw [hvpart]
    simp only [varBit, z]
    split_ifs <;> simp
  have hm0 : ∀ v, varBit φ (mPart φ (simCopyBits φ false z)) v = false := fun v => by
    simp only [mPart_simCopyBits_false, hrow_z, varBit, z]
    split_ifs <;> simp
  have hact0 : (activeTableFlags φ (vPart φ (simCopyBits φ false z))).getD (k * 8) false =
      true := by
    rw [← Nat.add_zero (k * 8), ← BitString.getD_listRow (row := k) (by omega : 0 < 8), hrow_act,
      getD_clauseActiveRow _ _ _ (by omega : 0 < 8)]
    simp [hvar0, gmwActiveIdx]
  have htab0 : (tablePart φ (simCopyBits φ false z)).getD (k * 8) false = false := by
    rw [← Nat.add_zero (k * 8), ← BitString.getD_listRow (row := k) (by omega : 0 < 8), hrow_tab,
      getD_clauseTableRow _ _ _ (by omega : 0 < 8)]
    simp only [hm0, gmwBit0Of8, gmwBit1Of8, gmwBit2Of8, Bool.bne_false]
    change clauseEvalBits φ[k] false false false = false
    rw [clauseEvalBits_eq_eval (hwidth _ hc_mem) (fun _ => false), hc_eval]
  simp only [verifyCopyBits, ↓reduceIte, Bool.eq_false_iff]
  intro hall
  have hi := (List.all_eq_true.mp hall) (k * 8) (List.mem_range.mpr hk_bound)
  simp only [List.getD_eq_getElem?_getD, tablePart_simCopyBits_false] at hact0 htab0
  simp [z, hact0, htab0] at hi

private theorem verifyTranscript_cheat_ne_zero (generator : List Bool → List Bool) {s m : ℕ}
    {φ : CNF ℕ} (hwidth : ∀ c ∈ φ, c.length ≤ 3)
    (hfail : ∃ c ∈ φ, c.eval (fun _ => false) = false)
    (r commitReply : List Bool) {ch : List Bool} (hclen : ch.length = 3)
    (hch : ch ≠ [false, false, false]) :
    verifyTranscript generator s m φ r commitReply ch (cheatReply2 s φ) = false := by
  let K := totalLen φ
  let z := List.replicate φ.vars.length false
  have hbits_len : (cheatBits φ).length = K := length_simBits φ [false, false, false] z z z
  have hmask : naorMaskBits (allOpenFlags φ [false, false, false] (cheatBits φ)) (cheatBits φ) =
      cheatBits φ := naorMaskBits_simBits φ [false, false, false] z z z
  have htake : (cheatReply2 s φ).take K = cheatBits φ := by
    dsimp only [cheatReply2, proverReply2]
    rw [show naorMaskBits (allOpenFlags φ [false, false, false] (cheatBits φ)) (cheatBits φ) =
      cheatBits φ from hmask, List.take_left' hbits_len]
  have hbad : verifyCopyBits φ (ch.getD 0 false) (gmwCopy0 φ (cheatBits φ)) = false ∨
      verifyCopyBits φ (ch.getD 1 false) (gmwCopy1 φ (cheatBits φ)) = false ∨
      verifyCopyBits φ (ch.getD 2 false) (gmwCopy2 φ (cheatBits φ)) = false := by
    rcases ch with _ | ⟨b₀, _ | ⟨b₁, _ | ⟨b₂, _ | _⟩⟩⟩ <;> simp at hclen
    cases b₀ <;> cases b₁ <;> cases b₂
    · exact absurd rfl hch
    · exact Or.inr (Or.inr (by simp [cheatBits, verifyCopyBits_true_cheatCopy_false hwidth hfail]))
    · exact Or.inr (Or.inl (by simp [cheatBits, verifyCopyBits_true_cheatCopy_false hwidth hfail]))
    · exact Or.inr (Or.inl (by simp [cheatBits, verifyCopyBits_true_cheatCopy_false hwidth hfail]))
    · exact Or.inl (by simp [cheatBits, verifyCopyBits_true_cheatCopy_false hwidth hfail])
    · exact Or.inl (by simp [cheatBits, verifyCopyBits_true_cheatCopy_false hwidth hfail])
    · exact Or.inl (by simp [cheatBits, verifyCopyBits_true_cheatCopy_false hwidth hfail])
    · exact Or.inl (by simp [cheatBits, verifyCopyBits_true_cheatCopy_false hwidth hfail])
  dsimp only [verifyTranscript, K]
  rw [htake]
  rcases hbad with h0 | h1 | h2
  · simp [List.getD_eq_getElem?_getD] at h0; simp [h0]
  · simp [List.getD_eq_getElem?_getD] at h1; simp [h1]
  · simp [List.getD_eq_getElem?_getD] at h2; simp [h2]

private noncomputable def cheatSingleOutPMF {α : Type} (generator : List Bool → List Bool)
    (length : ℕ → ℕ) (f : α → CNF ℕ) (n : ℕ) (a : α) : PMF Bool :=
  let φ := f a
  let s := n + 7
  let m := length s
  (BitString.uniformList m).bind fun r =>
    (BitString.uniformList 3).bind fun ch =>
      PMF.pure (verifyTranscript generator s m φ r (cheatReply1 generator s m φ r) ch
        (cheatReply2 s φ))

private theorem run_gmwVerifier_cheatProver_fst {α : Type} (generator : List Bool → List Bool)
    (length : ℕ → ℕ) (f : α → CNF ℕ) (n : ℕ) (a : α) :
    let φ := f a
    let s := n + 7
    let m := length s
    let P := gmwCheatProver generator s m φ
    (P.run (gmwVerifier generator length f n a) P.init).map Prod.fst =
      cheatSingleOutPMF generator length f n a := by
  intro φ s m P
  dsimp only [P]
  rw [gmwCheatProver_eq_struct]
  simp only [gmwVerifier, cheatSingleOutPMF, cheatRespond, Prover.run_bind, Prover.run_sample,
    Prover.run_map, Prover.run_query, Prover.run_pure, StateT.run, twoRoundStep,
    TwoRoundState.init, Prod.map, id_eq, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
    BitString.eval_sampleList, PMF.map_bind, PMF.bind_map, PMF.pure_bind, PMF.pure_map,
    Function.comp_def]
  congr 1 with r
  congr 1 with ch
  rw [List.take_of_length_le (length_cheatReply1_le generator s m φ r),
    List.take_of_length_le (length_cheatReply2 s φ).le]

private theorem runWith_gmwVerifier_seqCheat {α : Type}
    (generator : List Bool → List Bool) (length : ℕ → ℕ) (f : α → CNF ℕ) (n : ℕ) (a : α) :
    let φ := f a
    let s := n + 7
    let m := length s
    ProbOracleComp.runWith (seqCheatRespond generator s m φ)
        (gmwVerifier generator length f n a) false =
      (cheatSingleOutPMF generator length f n a).map (·, false) := by
  intro φ s m
  simp only [gmwVerifier, cheatSingleOutPMF, seqCheatRespond, ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_sample, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
    ProbOracleComp.runWith_pure, Prod.map, id_eq, BitString.eval_sampleList, PMF.map_bind,
    PMF.bind_map, PMF.pure_bind, PMF.pure_map, Bool.false_eq_true, ↓reduceIte, Function.comp_def]
  congr 1 with r
  congr 1 with ch
  rw [List.take_of_length_le (length_cheatReply1_le generator s m φ r),
    List.take_of_length_le (length_cheatReply2 s φ).le]

private theorem uniformList_three_zeros :
    BitString.uniformList 3 [false, false, false] = (1 / 8 : ℝ≥0∞) := by
  rw [BitString.uniformList, PMF.map_apply]
  have hsingle : (List.ofFn (fun _ : Fin 3 => false)) = [false, false, false] := rfl
  rw [tsum_eq_single (fun _ : Fin 3 => false)]
  · rw [hsingle]
    simp [Probability.PMF.uniformOfFintype_apply, Fintype.card_fin]
  · intro x hx
    have hne : List.ofFn x ≠ [false, false, false] := by
      intro h
      apply hx
      funext i
      have hget := congrArg (·.getD i.val false) h
      fin_cases i
      · exact (by simpa using hget : x 0 = false)
      · exact (by simpa using hget : x 1 = false)
      · exact (by simpa using hget : x 2 = false)
    split_ifs with h
    · exact absurd h.symm hne
    · simp

private theorem cheatSingleOutPMF_ge {α : Type} {generator : List Bool → List Bool}
    {length : ℕ → ℕ} (hlen : ∀ seed, (generator seed).length = length seed.length)
    (f : α → CNF ℕ) (n : ℕ) (a : α) (hwidth : ∀ c ∈ f a, c.length ≤ 3) :
    (1 / 8 : ℝ≥0∞) ≤ cheatSingleOutPMF generator length f n a true := by
  let φ := f a
  let s := n + 7
  let m := length s
  have hterm : ∀ r, (1 / 8 : ℝ≥0∞) ≤
      ((BitString.uniformList 3).bind fun ch =>
        PMF.pure (verifyTranscript generator s m φ r (cheatReply1 generator s m φ r) ch
          (cheatReply2 s φ))) true := by
    intro r
    rw [PMF.bind_apply]
    calc
      (1 / 8 : ℝ≥0∞) = BitString.uniformList 3 [false, false, false] *
          (PMF.pure (verifyTranscript generator s m φ r (cheatReply1 generator s m φ r)
            [false, false, false] (cheatReply2 s φ))) true := by
          rw [uniformList_three_zeros, verifyTranscript_cheat_zero generator hwidth hlen r]
          simp
      _ ≤ ∑' ch, BitString.uniformList 3 ch *
            (PMF.pure (verifyTranscript generator s m φ r (cheatReply1 generator s m φ r) ch
              (cheatReply2 s φ))) true :=
          le_tsum (fun ch => BitString.uniformList 3 ch *
            (PMF.pure (verifyTranscript generator s m φ r (cheatReply1 generator s m φ r) ch
              (cheatReply2 s φ))) true) [false, false, false]
  calc
    (1 / 8 : ℝ≥0∞) = ∑' r, BitString.uniformList m r * (1 / 8 : ℝ≥0∞) := by
        rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    _ ≤ ∑' r, BitString.uniformList m r *
          ((BitString.uniformList 3).bind fun ch =>
            PMF.pure (verifyTranscript generator s m φ r (cheatReply1 generator s m φ r) ch
              (cheatReply2 s φ))) true :=
        tsum_le_tsum fun r => mul_le_mul_right (hterm r) _
    _ = cheatSingleOutPMF generator length f n a true := by
        simp [φ, s, m, cheatSingleOutPMF, PMF.bind_apply]

private theorem cheatSingleOutPMF_eq {α : Type} {generator : List Bool → List Bool}
    {length : ℕ → ℕ} (hlen : ∀ seed, (generator seed).length = length seed.length)
    (f : α → CNF ℕ) (n : ℕ) (a : α) (hwidth : ∀ c ∈ f a, c.length ≤ 3)
    (hfail : ∃ c ∈ f a, c.eval (fun _ => false) = false) :
    cheatSingleOutPMF generator length f n a true = 1 / 8 := by
  let φ := f a
  let s := n + 7
  let m := length s
  have hterm : ∀ r,
      ((BitString.uniformList 3).bind fun ch =>
        PMF.pure (verifyTranscript generator s m φ r (cheatReply1 generator s m φ r) ch
          (cheatReply2 s φ))) true = 1 / 8 := by
    intro r
    rw [PMF.bind_apply, tsum_eq_single [false, false, false]]
    · rw [uniformList_three_zeros, verifyTranscript_cheat_zero generator hwidth hlen r]
      simp
    · intro ch hch
      by_cases hmem : ch ∈ (BitString.uniformList 3).support
      · have hclen := BitString.length_of_mem_support_uniformList hmem
        rw [verifyTranscript_cheat_ne_zero generator hwidth hfail r _ hclen hch]
        simp
      · rw [(PMF.apply_eq_zero_iff _ _).mpr hmem, zero_mul]
  rw [cheatSingleOutPMF, PMF.bind_apply]
  calc
    ∑' r, BitString.uniformList m r *
        ((BitString.uniformList 3).bind fun ch =>
          PMF.pure (verifyTranscript generator s m φ r (cheatReply1 generator s m φ r) ch
            (cheatReply2 s φ))) true
      = ∑' r, BitString.uniformList m r * (1 / 8 : ℝ≥0∞) := by
        refine tsum_congr fun r => ?_
        rw [hterm r]
    _ = 1 / 8 := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

/-- Lower bound `1 / 8` for `gmwCheatProver` on any width-`≤ 3` 3CNF formula `f a` (regardless of
satisfiability). -/
theorem gmwSingleGame_cheatProver_ge {α : Type} {generator : List Bool → List Bool}
    {length : ℕ → ℕ} (hlen : ∀ seed, (generator seed).length = length seed.length)
    (f : α → CNF ℕ) (n : ℕ) (a : α) (hwidth : ∀ c ∈ f a, c.length ≤ 3) :
    (1 / 8 : ℝ≥0) ≤ Game.succProbability
      (gmwSingleGame generator length f a
        (gmwCheatProver generator (n + 7) (length (n + 7)) (f a)) n) := by
  refine le_succProbability_of_le_acceptProb ?_
  rw [acceptProb, run_gmwVerifier_cheatProver_fst]
  calc
    ((1 / 8 : ℝ≥0) : ℝ≥0∞) = 1 / 8 := by norm_num
    _ ≤ cheatSingleOutPMF generator length f n a true :=
      cheatSingleOutPMF_ge hlen f n a hwidth

/-- Exact `1 / 8` acceptance probability for `gmwCheatProver` whenever `f a` is width-`≤ 3` and
contains a clause falsified by the all-`false` assignment. -/
theorem gmwSingleGame_cheatProver_eq {α : Type} {generator : List Bool → List Bool}
    {length : ℕ → ℕ} (hlen : ∀ seed, (generator seed).length = length seed.length)
    (f : α → CNF ℕ) (n : ℕ) (a : α) (hwidth : ∀ c ∈ f a, c.length ≤ 3)
    (hfail : ∃ c ∈ f a, c.eval (fun _ => false) = false) :
    Game.succProbability
      (gmwSingleGame generator length f a
        (gmwCheatProver generator (n + 7) (length (n + 7)) (f a)) n) = 1 / 8 := by
  rw [gmwSingleGame, succProbability_interactionGame, acceptProb,
    run_gmwVerifier_cheatProver_fst, cheatSingleOutPMF_eq hlen f n a hwidth hfail,
    ENNReal.toNNReal_div, ENNReal.toNNReal_one, ENNReal.toNNReal_ofNat]

/-- Any resource predicate `Within` admitting `gmwCheatProver` on a width-`≤ 3` formula `f a`
refutes single-round `Game.SuccWithin` below `1 / 8`. -/
theorem not_gmwSingle_succWithin_of_admits {α Resource : Type}
    {generator : List Bool → List Bool} {length : ℕ → ℕ}
    (hlen : ∀ seed, (generator seed).length = length seed.length)
    (f : α → CNF ℕ) {n : ℕ} (r : Resource) (a : α) (hwidth : ∀ c ∈ f a, c.length ≤ 3)
    (Within : ℕ → Resource → Prover Unit → Prop) {ε : ℕ → Resource → ℝ≥0}
    (hP : Within n r (gmwCheatProver generator (n + 7) (length (n + 7)) (f a)))
    (hlt : ε n r < 1 / 8) :
    ¬ Game.SuccWithin (gmwSingleGame generator length f a) Within ε := by
  intro hsucc
  have hge := gmwSingleGame_cheatProver_ge hlen f n a hwidth
  have hle := hsucc n r _ hP
  exact absurd (hge.trans hle) hlt.not_ge

private theorem acceptProb_replicate_seqCheatProver_eq {α : Type}
    (generator : List Bool → List Bool) (length : ℕ → ℕ) (f : α → CNF ℕ) (n : ℕ) (a : α)
    (k : ℕ) :
    let φ := f a
    let s := n + 7
    let m := length s
    acceptProb
        ((fun bs => bs.all id) <$> OracleComp.replicate k (gmwVerifier generator length f n a))
        (gmwSeqCheatProver generator s m φ) =
      (cheatSingleOutPMF generator length f n a true) ^ k := by
  intro φ s m
  rw [gmwSeqCheatProver_eq_struct]
  dsimp only [φ, s, m]
  induction k with
  | zero =>
    simp only [acceptProb, OracleComp.replicate, List.replicate_zero, List.mapM_nil,
      Prover.run_map, Prover.run_pure, PMF.pure_map]
    simp [PMF.pure_apply]
  | succ k ih =>
    have hbind :
        ((fun bs => bs.all id) <$>
            OracleComp.replicate (k + 1) (gmwVerifier generator length f n a)) =
          (gmwVerifier generator length f n a >>= fun b =>
            (fun bs => b && bs.all id) <$>
              OracleComp.replicate k (gmwVerifier generator length f n a)) := by
      simp [OracleComp.replicate_succ, map_bind, Functor.map_map]
    rw [hbind, acceptProb_eq_acceptProbWith, ProbOracleComp.acceptProbWith_bind]
    have hstep := runWith_gmwVerifier_seqCheat generator length f n a
    rw [hstep, tsum_prod', tsum_bool]
    have hfalse (s' : Bool) :
        ProbOracleComp.acceptProbWith (seqCheatRespond generator (n + 7) (length (n + 7)) (f a))
          ((fun bs => false && bs.all id) <$>
            OracleComp.replicate k (gmwVerifier generator length f n a))
          s' = 0 := by
      refine acceptProb_eq_zero
        ⟨Bool, s', seqCheatRespond generator (n + 7) (length (n + 7)) (f a)⟩
        fun x hx => ?_
      obtain ⟨_, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp (Prover.run_map _ _ _ _ ▸ hx)
      rfl
    have htrue :
        ∑' s' : Bool,
            ((cheatSingleOutPMF generator length f n a).map (·, false)) (true, s') *
              ProbOracleComp.acceptProbWith
                (seqCheatRespond generator (n + 7) (length (n + 7)) (f a))
                ((fun bs => true && bs.all id) <$>
                  OracleComp.replicate k (gmwVerifier generator length f n a))
                s' =
          cheatSingleOutPMF generator length f n a true *
            (cheatSingleOutPMF generator length f n a true) ^ k := by
      rw [tsum_eq_single false]
      · rw [PMF.map_apply, tsum_eq_single true]
        · split_ifs with h
          · simp only [Bool.true_and]
            rw [← ih]
            rfl
          · exact absurd rfl h
        · intro x hx
          simp [hx]
      · intro s' hs'
        simp [PMF.map_apply, hs']
    simp only [hfalse, mul_zero, tsum_zero, zero_add]
    rw [htrue, ← pow_succ']

/-- Sequential lower bound `(1 / 8) ^ (t n)` for `gmwSeqCheatProver` on any width-`≤ 3` 3CNF
formula `f a`. -/
theorem gmwSeqGame_cheatProver_ge {α : Type} {generator : List Bool → List Bool}
    {length : ℕ → ℕ} (hlen : ∀ seed, (generator seed).length = length seed.length)
    (f : α → CNF ℕ) (t : ℕ → ℕ) (n : ℕ) (a : α) (hwidth : ∀ c ∈ f a, c.length ≤ 3) :
    (1 / 8 : ℝ≥0) ^ (t n) ≤ Game.succProbability
      (gmwSeqGame generator length f t a
        (gmwSeqCheatProver generator (n + 7) (length (n + 7)) (f a)) n) := by
  rw [gmwSeqGame, interactionGame]
  refine le_succProbability_of_le_acceptProb ?_
  rw [gmwSeqVerifier, acceptProb_replicate_seqCheatProver_eq]
  have hge := cheatSingleOutPMF_ge hlen f n a hwidth
  calc
    (((1 / 8 : ℝ≥0) ^ (t n) : ℝ≥0) : ℝ≥0∞) = (1 / 8 : ℝ≥0∞) ^ (t n) := by norm_num
    _ ≤ (cheatSingleOutPMF generator length f n a true) ^ (t n) := by gcongr

/-- Exact `(1 / 8) ^ (t n)` sequential acceptance probability for `gmwSeqCheatProver` whenever
`f a` is width-`≤ 3` and contains a clause falsified by the all-`false` assignment. -/
theorem gmwSeqGame_cheatProver_eq {α : Type} {generator : List Bool → List Bool}
    {length : ℕ → ℕ} (hlen : ∀ seed, (generator seed).length = length seed.length)
    (f : α → CNF ℕ) (t : ℕ → ℕ) (n : ℕ) (a : α) (hwidth : ∀ c ∈ f a, c.length ≤ 3)
    (hfail : ∃ c ∈ f a, c.eval (fun _ => false) = false) :
    Game.succProbability
      (gmwSeqGame generator length f t a
        (gmwSeqCheatProver generator (n + 7) (length (n + 7)) (f a)) n) =
      (1 / 8 : ℝ≥0) ^ (t n) := by
  rw [gmwSeqGame, succProbability_interactionGame, gmwSeqVerifier,
    acceptProb_replicate_seqCheatProver_eq, cheatSingleOutPMF_eq hlen f n a hwidth hfail,
    ENNReal.toNNReal_pow, ENNReal.toNNReal_div, ENNReal.toNNReal_one, ENNReal.toNNReal_ofNat]

/-- Any resource predicate `Within` admitting `gmwSeqCheatProver` on a width-`≤ 3` formula `f a`
refutes `t n`-round sequential `Game.SuccWithin` below `(1 / 8) ^ (t n)`. -/
theorem not_gmwSeq_succWithin_of_admits {α Resource : Type}
    {generator : List Bool → List Bool} {length : ℕ → ℕ}
    (hlen : ∀ seed, (generator seed).length = length seed.length)
    (f : α → CNF ℕ) (t : ℕ → ℕ) {n : ℕ} (r : Resource) (a : α)
    (hwidth : ∀ c ∈ f a, c.length ≤ 3)
    (Within : ℕ → Resource → Prover Unit → Prop) {ε : ℕ → Resource → ℝ≥0}
    (hP : Within n r (gmwSeqCheatProver generator (n + 7) (length (n + 7)) (f a)))
    (hlt : ε n r < (1 / 8 : ℝ≥0) ^ (t n)) :
    ¬ Game.SuccWithin (gmwSeqGame generator length f t a) Within ε := by
  intro hsucc
  have hge := gmwSeqGame_cheatProver_ge hlen f t n a hwidth
  have hle := hsucc n r _ hP
  exact absurd (hge.trans hle) hlt.not_ge

end Cslib.Crypto.GMW
