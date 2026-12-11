/-
Copyright (c) 2026 Samuel Schlesinger, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.MAC
public import CslibFrontier.Crypto.Computational.MAC.EncryptedBirthday
public import CslibFrontier.Crypto.Computational.PseudorandomFunction.BlockDomain
public import CslibFrontier.Crypto.Computational.PseudorandomFunction.HashThenPRF
public import CslibFrontier.Init
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Sqrt
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Unpair
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Crypto.Negligible.InversePolynomial
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Polynomial
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Probability.PMF.Bind

/-!
# Birthday bounds in guarded encrypted word games

The guarded word MAC splits a uniformly sampled word into two keys. At even total key lengths
this has the law of two independent keys of equal length. When the birthday sample count is
polynomially bounded, one strict oracle-PPT program uses the finite guarded birthday argument
at infinitely many such lengths. A final verification query turns the same finite forger into a
distinguisher for the guarded hash-then-PRF word games, with a loss of at most one ideal reply
guess.

## Main results

* `not_indistinguishable_encryptedWordMAC_of_polynomialBirthdayCount` gives an asymptotic
  consequence for the word fresh-message game under a polynomial sample budget.

* `choose_div_eight_le_advantage_encryptedMACBirthdayForger` gives a finite quadratic lower
  bound on distinguishing advantage when the sample, input, and reply spaces are in range.
  `isOraclePPTOn_macToPrfOnDistinguisher_encryptedMACBirthdayForger` certifies the
  distinguisher uniformly in the unary security level and sample count.

## References

* [BonehShoup2023], v0.6, §6.5, printed p. 232, for the finite MAC argument. The asymptotic
  statement here is its polynomial-budget consequence for the word game. The full PRF tightness
  comparison in (6.18) remains open under
  [#5801](https://github.com/cslib-community/cslib-frontier/issues/5801).
-/

public section

namespace Cslib.Crypto

open Filter Probability Turing.MultiTapeTM

private abbrev Word := List Bool

private def guardedSigner {K : Type} (valid : Word → Bool) (tag : K → Word → Word) :
    Signer K (Unit × Word) Word :=
  (Signer.ofSign (fun key req => pure (tag key req.2))).restrict (fun req => valid req.2)

private def reverseMessages (log : List ((Unit × Word) × Word)) : List Word :=
  (log.map (fun ((_, msg), _) => msg)).reverse

private theorem eval_runLogWith_guardedSigner {K α : Type} (valid : Word → Bool)
    (tag : K → Word → Word) (key : K) (program : FunctionOracleComp Unit α) :
    (ProbComp.eval (program.runLogWith (guardedSigner valid tag key))).map
        (Prod.map id reverseMessages) =
      ProbComp.eval ((program.runState (macChannelSigningOracleOn (fun _ => valid)
        (fun req => tag key req.2) Prod.snd 0)).run []) := by
  simp only [ProbOracleComp.runLogWith, ProbOracleComp.eval_runState]
  refine ProbOracleComp.runWith_map_state _ _ reverseMessages ?_ program []
  intro req log
  change (ProbComp.eval ((ProbOracleComp.logOracle (guardedSigner valid tag key) req).run log)).map
      (fun out => (out.1, reverseMessages out.2)) = _
  rw [ProbOracleComp.logOracle_run]
  by_cases h : valid req.2 = true
  · simp [guardedSigner, macChannelSigningOracleOn, h, reverseMessages]
  · have hDefault : (default : Word) = [] := rfl
    simp [guardedSigner, macChannelSigningOracleOn, h, reverseMessages, hDefault]

private theorem freshMessage_reverseMessages (req : Unit × Word) (tag : Word)
    (log : List ((Unit × Word) × Word)) :
    freshMessage req tag log = !(reverseMessages log).contains req.2 := by
  rcases req with ⟨⟨⟩, word⟩
  apply Bool.eq_iff_iff.mpr
  simp only [freshMessage, decide_eq_true_eq, Bool.not_eq_true', List.contains_eq_mem,
    decide_eq_false_iff_not, reverseMessages, List.mem_reverse, List.mem_map]
  constructor
  · intro h ⟨entry, hentry, heq⟩
    exact h ⟨entry, hentry, Prod.ext (Subsingleton.elim _ _) heq⟩
  · intro h ⟨entry, hentry, heq⟩
    exact h ⟨entry, hentry, congrArg Prod.snd heq⟩

private def guardedForgeGame {K : Type} (valid : Word → Bool) (setup : ProbComp K)
    (tag : K → Word → Word) (forger : FunctionOracleComp Unit (Word × Word)) : Experiment :=
  forgeExperiment ((fun key => ((), key)) <$> setup)
    (guardedSigner valid tag)
    (fun _ key req reply => valid req.2 && decide (tag key req.2 = reply)) freshMessage
    (fun _ => (fun out => (((), out.1), out.2)) <$> forger)

private theorem eval_guardedForgeGame {K : Type} (valid : Word → Bool) (setup : ProbComp K)
    (tag : K → Word → Word) (forger : FunctionOracleComp Unit (Word × Word)) :
    ProbComp.eval (guardedForgeGame valid setup tag forger) =
      (ProbComp.eval setup).bind fun key =>
        (ProbComp.eval ((forger.runState (macChannelSigningOracleOn (fun _ => valid)
          (fun req => tag key req.2) Prod.snd 0)).run [])).map fun ((msg, reply), log) =>
            valid msg && !log.contains msg && (tag key msg == reply) := by
  simp only [guardedForgeGame, eval_forgeExperiment_eq, ProbComp.eval_map, PMF.bind_map,
    Function.comp_def]
  congr 1
  funext key
  change (ProbComp.eval
    (((fun out : Word × Word => (((), out.1), out.2)) <$> forger).runLogWith
      (guardedSigner valid tag key))).map _ = _
  rw [← eval_runLogWith_guardedSigner valid tag key forger]
  simp only [ProbOracleComp.runLogWith_map, ProbComp.eval_map, PMF.map_comp, Function.comp_def]
  congr 1
  funext out
  rcases out with ⟨⟨msg, reply⟩, log⟩
  change ((valid msg && decide (tag key msg = reply)) && freshMessage ((), msg) reply log) =
    ((valid msg && !(reverseMessages log).contains msg) && (tag key msg == reply))
  rw [freshMessage_reverseMessages, beq_eq_decide, Bool.and_right_comm]

private noncomputable def birthdayBitKeySetup (n : ℕ) : ProbComp (BitString n × BitString n) := do
  let k ← ProbComp.uniform (BitString n)
  (k, ·) <$> ProbComp.uniform (BitString n)

private theorem eval_birthdayBitKeySetup_words (n : ℕ) :
    ProbComp.eval (Prod.map List.ofFn List.ofFn <$> birthdayBitKeySetup n) =
      (BitString.uniformList n).bind (fun left => (BitString.uniformList n).map (left, ·)) := by
  simp only [ProbComp.eval_map, birthdayBitKeySetup, Prod.map, ProbComp.eval_bind,
    ProbComp.eval_uniform, PMF.map_bind, PMF.map_comp, Function.comp_def, BitString.uniformList,
    PMF.bind_map]

private theorem eval_macEufCmaGameOn_eq_guardedForgeGame
    (valid : ℕ → Word → Bool) (tag : Word × Word → Word → Word)
    (adversary : Forger) (n : ℕ) :
    ProbComp.eval (macEufCmaGameOn (fun k => valid (k / 2))
      (fun key => tag (key.take (key.length / 2), key.drop (key.length / 2))) adversary (n + n)) =
      ProbComp.eval (guardedForgeGame (valid n) (birthdayBitKeySetup n)
        (fun key => tag (List.ofFn key.1, List.ofFn key.2)) (adversary (n + n) [])) := by
  rw [eval_guardedForgeGame]
  let next (left right : Word) :=
    (ProbComp.eval (((adversary (n + n) []).runState
      (macChannelSigningOracleOn (fun _ => valid n) (fun req => tag (left, right) req.2)
        Prod.snd 0)).run [])).map fun ((msg, reply), log) =>
          valid n msg && !log.contains msg && (tag (left, right) msg == reply)
  have hReal : ProbComp.eval (macEufCmaGameOn (fun k => valid (k / 2))
      (fun key => tag (key.take (key.length / 2), key.drop (key.length / 2))) adversary (n + n)) =
      (BitString.uniformList n).bind (fun left => (BitString.uniformList n).bind (next left)) := by
    simp only [macEufCmaGameOn, BitString.eval_sampleList, ProbComp.eval_bind]
    rw [← BitString.uniformList_bind_split]
    refine PMF.bind_congr_on_support _ _ _ fun key hk => ?_
    have hHalf : (n + n) / 2 = n := by omega
    have hLen := BitString.length_of_mem_support_uniformList hk
    have hOracle : macSigningOracleOn (fun k => valid (k / 2))
        (fun word => tag (word.take (word.length / 2), word.drop (word.length / 2))) (n + n) key =
        macChannelSigningOracleOn (fun _ => valid n)
          (fun req => tag (key.take n, key.drop n) req.2) Prod.snd 0 := by
      funext req log
      simp only [macSigningOracleOn, macChannelSigningOracleOn, hLen, hHalf]
    simp only [ProbComp.eval_pure, ← PMF.bind_pure_comp, next, ProbOracleComp.runState, hOracle,
      hLen, hHalf, Function.comp_def]
  rw [hReal]
  have hSplit := congrArg (fun (keys : PMF (Word × Word)) =>
    keys.bind (fun key => next key.1 key.2)) (eval_birthdayBitKeySetup_words n)
  simp only [ProbComp.eval_map, PMF.bind_map, PMF.bind_bind, Function.comp_def,
    Prod.map] at hSplit
  exact hSplit.symm

private theorem computableInPolyTime_birthdaySampleCount (digest : ℕ → ℕ)
    (hDigestTime : ComputableInPolyTime digest encUnary encUnary)
    (hCount : PolynomiallyBounded (fun n => Nat.sqrt (2 ^ digest n))) :
    ComputableInPolyTime (fun n => Nat.sqrt (2 ^ digest n)) encUnary encUnary := by
  obtain ⟨p, hp⟩ := hCount.exists_polynomial_le
  exact ComputableInPolyTime.binary_to_unary_bounded
    (ComputableInPolyTime.binary_sqrt.comp (ComputableInPolyTime.binary_two_pow.comp hDigestTime))
    (ComputableInPolyTime.unary_eval p) (fun n => (hp n).2)

private noncomputable def encryptedMACBirthdayForgerAt
    (digest width limit : ℕ → ℕ) : Forger := fun k _ =>
  encryptedMACBirthdayForger ⟨Nat.sqrt (2 ^ digest (k / 2)), width (k / 2), limit (k / 2)⟩

private theorem isOraclePPT_encryptedMACBirthdayForgerAt {digest width limit : ℕ → ℕ}
    (hDigestTime : ComputableInPolyTime digest encUnary encUnary)
    (hWidthTime : ComputableInPolyTime width encUnary encUnary)
    (hLimitTime : ComputableInPolyTime limit encUnary encUnary)
    (hCount : PolynomiallyBounded (fun n => Nat.sqrt (2 ^ digest n))) :
    IsOraclePPT (encProd encBits encBits) (encryptedMACBirthdayForgerAt digest width limit) := by
  have hHalf := (ComputableInPolyTime.unary_div_const 2).comp
    (ComputableInPolyTime.fst encUnary encBits)
  exact isOraclePPTOn_encryptedMACBirthdayForger.preprocess
    (encEncryptedMACBirthdayInput_mk_polyTime
      ((computableInPolyTime_birthdaySampleCount digest hDigestTime hCount).comp hHalf)
      (hWidthTime.comp hHalf) (hLimitTime.comp hHalf))

open scoped NNReal in
/-- In the split-key guarded word game, no uniform fresh-message security holds under the stated
parameters and evaluator laws when the birthday sample count is polynomially bounded. The proof
builds one strict oracle-PPT forger and gets probability at least `1/8` at infinitely many even
total key lengths. This is the word-model consequence of the finite MAC step in #5801. -/
theorem not_indistinguishable_encryptedWordMAC_of_polynomialBirthdayCount
    (PF F : List Bool → List Bool → List Bool) (digest width cap limit : ℕ → ℕ)
    (hDigestTime : ComputableInPolyTime digest encUnary encUnary)
    (hWidthTime : ComputableInPolyTime width encUnary encUnary)
    (hLimitTime : ComputableInPolyTime limit encUnary encUnary)
    (hCount : PolynomiallyBounded (fun n => Nat.sqrt (2 ^ digest n)))
    (hGood : ∃ᶠ n in atTop, 3 ≤ cap n ∧ 16 ≤ 2 ^ digest n ∧ 2 ^ digest n ≤ 2 ^ width n)
    (hInner : ∀ n (key : BitString n) word, word.length = 2 * width n →
      (PF (List.ofFn key) word).length = digest n)
    (hExtend : ∀ n (key : BitString n) left right block,
      left.length = 2 * width n → right.length = 2 * width n → block.length = width n →
      PF (List.ofFn key) left = PF (List.ofFn key) right →
      PF (List.ofFn key) (left ++ block) = PF (List.ofFn key) (right ++ block))
    (hOuter : ∀ n (key : BitString n),
      Set.InjOn (F (List.ofFn key)) {word | word.length = digest n})
    (hReply : ∀ n (key : BitString n × BitString n) word,
      word.length = 2 * width n ∨ word.length = 3 * width n →
      (F (List.ofFn key.2) (PF (List.ofFn key.1) word)).length ≤ limit n) :
    ¬ Game.Indistinguishable
      (fun A k => ProbComp.eval (macEufCmaGameOn
        (fun i => PRF.boundedBlockWordValid width cap (i / 2))
        (fun key word => F (key.drop (key.length / 2)) (PF (key.take (key.length / 2)) word)) A k))
      (fun _ _ => PMF.pure false) (IsOraclePPT (encProd encBits encBits)) := by
  intro hind
  let A := encryptedMACBirthdayForgerAt digest width limit
  apply not_negligible_of_frequently_ge (c := (1 / 8 : ℝ≥0)) (by norm_num) _
    (hind.negligible_succProbability A
      (isOraclePPT_encryptedMACBirthdayForgerAt hDigestTime hWidthTime hLimitTime hCount))
  apply frequently_atTop.mpr
  intro k
  obtain ⟨n, hkn, hCap, hDigest, hAlphabet⟩ := frequently_atTop.mp hGood k
  refine ⟨n + n, hkn.trans (Nat.le_add_right n n), ?_⟩
  have hHalf : (n + n) / 2 = n := by omega
  rw [eval_macEufCmaGameOn_eq_guardedForgeGame (PRF.boundedBlockWordValid width cap)
    (fun key word => F key.2 (PF key.1 word)) A n]
  simpa only [A, encryptedMACBirthdayForgerAt, hHalf, Experiment.succProbability,
    guardedForgeGame, guardedSigner] using
    (succProbability_encryptedMACBirthdayForger PF F (birthdayBitKeySetup n)
      hCap hDigest hAlphabet (hInner n) (hExtend n) (hOuter n) (hReply n)).2

private def firstBlockDigest (_ : Word) (word : Word) : Word :=
  (word ++ List.replicate 4 false).take 4

private theorem firstBlockDigest_length (key word : Word) :
    (firstBlockDigest key word).length = 4 := by
  simp only [firstBlockDigest, List.length_take, List.length_append, List.length_replicate]
  omega

private theorem firstBlockDigest_extend (key block : Word) {left right : Word}
    (hl : left.length = 2 * 4) (hr : right.length = 2 * 4)
    (he : firstBlockDigest key left = firstBlockDigest key right) :
    firstBlockDigest key (left ++ block) = firstBlockDigest key (right ++ block) := by
  have hl' : 4 ≤ left.length := by omega
  have hr' : 4 ≤ right.length := by omega
  simpa only [firstBlockDigest, List.append_assoc, List.take_append_of_le_length hl',
    List.take_append_of_le_length hr'] using he

private example :
    ¬ Game.Indistinguishable
      (fun A k => ProbComp.eval (macEufCmaGameOn
        (fun i => PRF.boundedBlockWordValid (fun _ => 4) (fun _ => 3) (i / 2))
        (fun key => firstBlockDigest (key.take (key.length / 2))) A k))
      (fun _ _ => PMF.pure false) (IsOraclePPT (encProd encBits encBits)) :=
  not_indistinguishable_encryptedWordMAC_of_polynomialBirthdayCount
    firstBlockDigest (fun _ value => value) (fun _ => 4) (fun _ => 4) (fun _ => 3) (fun _ => 4)
    (ComputableInPolyTime.const 4) (ComputableInPolyTime.const 4) (ComputableInPolyTime.const 4)
    (PolynomiallyBounded.const (Nat.sqrt (2 ^ 4)))
    (Eventually.of_forall fun _ => ⟨Nat.le_refl 3, Nat.le_refl 16, Nat.le_refl 16⟩).frequently
    (fun _ key word _ => firstBlockDigest_length (List.ofFn key) word)
    (fun _ key _ _ block hl hr _ he => firstBlockDigest_extend (List.ofFn key) block hl hr he)
    (fun _ _ _ _ _ _ he => he) (fun _ _ _ _ => List.length_take_le _ _)

private theorem eval_hashThenPRFWordRealGame_macToPrfOnDistinguisher
    {valid : ℕ → Word → Bool} {outLen : ℕ → ℕ}
    (PF F : Word → Word → Word) (A : Forger) (n : ℕ)
    (hReply : ∀ (key : BitString n × BitString n) word, valid n word = true →
      (F (List.ofFn key.2) (PF (List.ofFn key.1) word)).length ≤ outLen n) :
    let D := macToPrfOnDistinguisher valid outLen A
    let tag := fun (key : BitString n × BitString n) word =>
      F (List.ofFn key.2) (PF (List.ofFn key.1) word)
    ProbComp.eval (PRF.hashThenPRFWordRealGame id valid (fun _ => PF) F D n) =
      ProbComp.eval (guardedForgeGame (valid n) (birthdayBitKeySetup n) tag (A n [])) := by
  intro D tag
  have hKeySetup := congrArg (fun keys => keys.bind fun (key : Word × Word) =>
    ProbComp.eval ((D n []).run fun req => pure (if valid n req.2 then
      PRF.hashThenPRF PF F key req.2 else []))) (eval_birthdayBitKeySetup_words n)
  simp only [PRF.hashThenPRFWordRealGame, BitString.eval_sampleList, ProbComp.eval_bind,
    ProbComp.eval_map, PMF.bind_bind, PMF.bind_map, Function.comp_def, Prod.map, id_eq,
    PRF.hashThenPRF] at hKeySetup ⊢
  rw [← hKeySetup, eval_guardedForgeGame]
  congr 1
  funext key
  exact eval_run_macToPrfOnDistinguisher A n (tag key) (hReply key)

open scoped NNReal in
private theorem choose_div_eight_le_advantage_margin {q D T : ℕ}
    (hD : 0 < D) (hSpace : 8 * D ≤ q.choose 2 * T) :
    (q.choose 2 : ℝ≥0) / (8 * D) ≤ (q.choose 2 : ℝ≥0) / (4 * D) - 1 / T := by
  have hT : (0 : ℝ≥0) < T := by
    exact_mod_cast (Nat.pos_of_ne_zero fun h => by simp [h, hD.ne'] at hSpace)
  have hGuess : (1 : ℝ≥0) / T ≤ (q.choose 2 : ℝ≥0) / (8 * D) := by
    rw [div_le_div_iff₀ hT (by positivity), one_mul]
    exact_mod_cast hSpace
  refine le_tsub_of_add_le_right ((add_le_add le_rfl hGuess).trans_eq ?_)
  ring

/-- One strict oracle-PPT distinguisher takes the security level and birthday sample count
as a pair of unary inputs. At each pair it runs the guarded MAC-to-PRF wrapper around the
birthday forger with that sample count. -/
theorem isOraclePPTOn_macToPrfOnDistinguisher_encryptedMACBirthdayForger
    {width cap outLen : ℕ → ℕ}
    (hWidth : ComputableInPolyTime width encUnary encUnary)
    (hCap : ComputableInPolyTime cap encUnary encUnary)
    (hOutLen : ComputableInPolyTime outLen encUnary encUnary) :
    IsOraclePPTOn (encProd encUnary encUnary) encBool
      (fun (n, q) => macToPrfOnDistinguisher (PRF.boundedBlockWordValid width cap) outLen
        (fun _ _ => encryptedMACBirthdayForger ⟨q, width n, outLen n⟩) n []) := by
  let index (m : ℕ) := m.unpair.1
  let valid := PRF.boundedBlockWordValid width cap
  let adversary : Forger := fun m _ =>
    encryptedMACBirthdayForger ⟨m.unpair.2, width (index m), outLen (index m)⟩
  have hIndex : ComputableInPolyTime index encUnary encUnary :=
    (ComputableInPolyTime.fst _ _).comp ComputableInPolyTime.unary_unpair
  have hCaller := ComputableInPolyTime.fst encUnary encBits
  have hSample := (ComputableInPolyTime.snd encUnary encUnary).comp
    (ComputableInPolyTime.unary_unpair.comp hCaller)
  have hAdversary : IsOraclePPT (encProd encBits encBits) adversary :=
    isOraclePPTOn_encryptedMACBirthdayForger.preprocess
      (encEncryptedMACBirthdayInput_mk_polyTime hSample
        (hWidth.comp (hIndex.comp hCaller)) (hOutLen.comp (hIndex.comp hCaller)))
  have hValid := (PRF.computableInPolyTime_boundedBlockWordValid hWidth hCap).comp
    ((hIndex.comp hCaller).prod (ComputableInPolyTime.snd encUnary encBits))
  have hPacked := isOraclePPT_macToPrfOnDistinguisher (valid := fun m => valid (index m))
    hValid (hOutLen.comp hIndex) hAdversary
  have hInput : ComputableInPolyTime (fun (n, q) => (Nat.pair n q, ([] : Word)))
      (encProd encUnary encUnary) (encProd encUnary encBits) :=
    ComputableInPolyTime.unary_pair.prod (.const [])
  refine (hPacked.on.preprocess hInput).congr ?_
  rintro ⟨n, q⟩ State oracle state
  change ProbOracleComp.runWith oracle
    (macToPrfOnDistinguisher (fun m => valid (index m)) (outLen ∘ index)
      adversary (Nat.pair n q) []) state = _
  unfold macToPrfOnDistinguisher macLogHandlerOn macChannelLogHandlerOn
  simp only [index, adversary, valid, Function.comp_apply, Nat.unpair_pair]

open scoped NNReal in
/-- A finite guarded word-game lower bound by fresh-message forgery, a step toward the
tightness discussion following Theorem 6.5 of [BonehShoup2023], v0.6, §6.5, printed p. 232.
The distinguisher uses at most `q + 2` queries with unrestricted query prefixes. Uniform
runtime is certified separately by
`isOraclePPTOn_macToPrfOnDistinguisher_encryptedMACBirthdayForger`. A collision of
the inner evaluator on two blocks must persist under a common third block, and the outer
evaluator must be injective on digest words. For `D = 2^d`, there are at most `D` sample
pairs, at least `4D` two-block inputs, and the ideal final reply guess must be no greater
than half the guarded MAC success lower bound. -/
theorem choose_div_eight_le_advantage_encryptedMACBirthdayForger
    {n d q : ℕ} {width cap outLen : ℕ → ℕ}
    (PF F : List Bool → List Bool → List Bool)
    (hCap : 3 ≤ cap n)
    (hSpace : 4 * 2 ^ d ≤ 2 ^ (2 * width n)) (hQuerySize : q.choose 2 ≤ 2 ^ d)
    (hReplySpace : 8 * 2 ^ d ≤ q.choose 2 * 2 ^ outLen n)
    (hInner : ∀ (key : BitString n) word, word.length = 2 * width n →
      (PF (List.ofFn key) word).length = d)
    (hExtend : ∀ (key : BitString n) left right block,
      left.length = 2 * width n → right.length = 2 * width n → block.length = width n →
      PF (List.ofFn key) left = PF (List.ofFn key) right →
      PF (List.ofFn key) (left ++ block) = PF (List.ofFn key) (right ++ block))
    (hOuter : ∀ key : BitString n, Set.InjOn (F (List.ofFn key)) {word | word.length = d})
    (hReply : ∀ (key : BitString n × BitString n) word,
      PRF.boundedBlockWordValid width cap n word = true →
      (F (List.ofFn key.2) (PF (List.ofFn key.1) word)).length ≤ outLen n) :
    let p : EncryptedMACBirthdayInput := ⟨q, width n, outLen n⟩
    let valid := PRF.boundedBlockWordValid width cap
    let D := macToPrfOnDistinguisher valid outLen (fun _ _ => encryptedMACBirthdayForger p)
    (D n []).IsQueryBounded (p.sampleCount + 2) ∧
      (q.choose 2 : ℝ≥0) / (8 * (2 : ℝ≥0) ^ d) ≤
        Game.advantage
          (ProbComp.eval (PRF.hashThenPRFWordRealGame id valid (fun _ => PF) F D n))
          ((ProbComp.eval (PRF.hashThenPRFWordIdealRun outLen valid D (n, []))).map Prod.fst) := by
  intro p valid D
  let A : Forger := fun _ _ => encryptedMACBirthdayForger p
  have hQuery := encryptedMACBirthdayForger_queryBound p
  refine ⟨isQueryBounded_macToPrfOnDistinguisher valid outLen A hQuery, ?_⟩
  have hValid (m : List Bool) (hm : m.length = 2 * width n ∨ m.length = 3 * width n) :
      valid n m = true := by
    change PRF.boundedBlockWordValid width cap n m = true
    rw [PRF.boundedBlockWordValid_spec]
    rcases hm with h | h <;> rw [h] <;>
      exact ⟨dvd_mul_left _ _, Nat.mul_le_mul_right _ (by omega)⟩
  have hMac := choose_div_four_le_succProbability_encryptedMACBirthdayForger (q := q) PF F
    (birthdayBitKeySetup n) hCap hSpace hQuerySize hInner hExtend hOuter
    (fun key m hm => hReply key m (hValid m hm))
  have hReal := eval_hashThenPRFWordRealGame_macToPrfOnDistinguisher
    (valid := valid) (outLen := outLen) PF F A n hReply
  have hIdeal :
      (ProbComp.eval (PRF.hashThenPRFWordIdealRun outLen valid D (n, []))).map Prod.fst =
      ProbComp.eval (prfIdealGameOn valid outLen D n) := by
    simp only [PRF.hashThenPRFWordIdealRun, prfIdealGameOn, ProbComp.eval_map,
      ProbOracleComp.runState]
  have hMargin : (q.choose 2 : ℝ≥0) / (8 * (2 : ℝ≥0) ^ d) ≤
      (q.choose 2 : ℝ≥0) / (4 * (2 : ℝ≥0) ^ d) - 1 / 2 ^ outLen n := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using
      choose_div_eight_le_advantage_margin (by positivity) hReplySpace
  let real := ProbComp.eval (PRF.hashThenPRFWordRealGame id valid (fun _ => PF) F D n)
  let ideal := ProbComp.eval (prfIdealGameOn valid outLen D n)
  have hSuccess : (q.choose 2 : ℝ≥0) / (4 * (2 : ℝ≥0) ^ d) ≤ Game.succProbability real := by
    dsimp only [real]
    rw [hReal]
    exact hMac.2
  have hGuess : Game.succProbability ideal ≤ (1 : ℝ≥0) / 2 ^ outLen n :=
    succProbability_prfIdealGameOn_macToPrfOnDistinguisher_le valid outLen A n
  rw [hIdeal]
  exact hMargin.trans (Game.tsub_le_advantage_of_le hSuccess hGuess)

open scoped NNReal in
private example (q : ℕ) (hq : q = 5) :
    let valid := PRF.boundedBlockWordValid (fun _ => 4) (fun _ => 3)
    let D := macToPrfOnDistinguisher valid (fun _ => 4)
      (fun _ _ => encryptedMACBirthdayForger ⟨q, 4, 4⟩)
    (D 1 []).IsQueryBounded 7 ∧
      (5 / 64 : ℝ≥0) ≤ Game.advantage
        (ProbComp.eval (PRF.hashThenPRFWordRealGame id valid (fun _ => firstBlockDigest)
          (fun _ value => value) D 1))
        ((ProbComp.eval (PRF.hashThenPRFWordIdealRun (fun _ => 4) valid D (1, []))).map
          Prod.fst) := by
  have hChoose : q.choose 2 = 10 := hq ▸ (by decide : Nat.choose 5 2 = 10)
  have hQuerySize : q.choose 2 ≤ 16 := by
    rw [hChoose]
    decide
  have hReplySize : 128 ≤ q.choose 2 * 16 := by
    rw [hChoose]
    decide
  have hQueries : q + 2 = 7 := by rw [hq]
  have h := choose_div_eight_le_advantage_encryptedMACBirthdayForger
    (n := 1) (d := 4) (q := q) (width := fun _ => 4) (cap := fun _ => 3) (outLen := fun _ => 4)
    firstBlockDigest (fun _ value => value) (Nat.le_refl 3) (show 64 ≤ 256 by decide)
    hQuerySize hReplySize
    (fun key word _ => firstBlockDigest_length (List.ofFn key) word)
    (fun key _ _ block hl hr _ he => firstBlockDigest_extend (List.ofFn key) block hl hr he)
    (fun _ _ _ _ _ he => he) (fun _ _ _ => List.length_take_le _ _)
  have hmargin : (q.choose 2 : ℝ≥0) / (8 * (2 : ℝ≥0) ^ 4) = 5 / 64 := by
    norm_num [hChoose]
  exact ⟨hQueries ▸ h.1, (le_of_eq hmargin.symm).trans h.2⟩

end Cslib.Crypto
