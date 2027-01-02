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
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Sqrt
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Unpair
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Crypto.Negligible.InversePolynomial
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Polynomial
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.QueryCount.Congr
import CslibFrontier.Probability.IID.FunctionCollision
import CslibFrontier.Probability.PMF.Bind

/-!
# Birthday bounds in guarded encrypted word games

The guarded word MAC splits a uniformly sampled word into two keys. At even total key lengths
this has the law of two independent keys of equal length. The forger samples a block width
from a dyadic range covering a polynomial bound, then uses the scheduled sample budget.
A final verification query turns a finite forger into a distinguisher for the guarded
hash-then-PRF word games, with a loss of at most one ideal reply guess.

## Main results

* `exists_boundedForger_encryptedWordMAC_of_polynomialBirthdayBudget` gives one strict
  oracle-PPT forger with a signing-query cap of `budget (k / 2) + 1` at every total key length `k`
  and nonnegligible fresh-message success along even total key lengths `2 * n`, where the split
  produces two independent `n`-bit keys.

* `exists_boundedDistinguisher_encryptedWordPRF_of_polynomialBirthdayBudget` gives one
  strict oracle-PPT distinguisher with nonnegligible advantage in the guarded hash-then-PRF
  word games under a frequent inverse-polynomial birthday margin. It uses the full scheduled
  sample budget without computing the digest width and makes at most two additional queries.

* `choose_div_eight_le_advantage_encryptedMACBirthdayForger` gives a finite quadratic lower
  bound on distinguishing advantage when the sample, input, and reply spaces are in range.
  `isOraclePPTOn_macToPrfOnDistinguisher_encryptedMACBirthdayForger` certifies the
  distinguisher uniformly in the unary security level and sample count.
* `min_choose_div_eight_le_advantage_encryptedMACBirthdayForger` clips the sample
  count at the square root of the digest space. If the ideal reply space is at least as
  large as the digest space, it gives a quadratic lower bound up to a constant for every
  budget of at least five. `isOraclePPTOn_cappedBirthdayDistinguisher` certifies the same
  family uniformly in the unary security level and query budget.

## References

* [BonehShoup2023], v0.6, §6.5, printed p. 232, for the finite MAC argument. The asymptotic
  statements here are its polynomial-budget consequences for the word games. The full PRF tightness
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

private theorem eval_guardedForgeGame_sample_bind {K α : Type} (valid : Word → Bool)
    (setup : ProbComp K) (tag : K → Word → Word) (sample : ProbComp α)
    (forger : α → FunctionOracleComp Unit (Word × Word)) :
    ProbComp.eval (guardedForgeGame valid setup tag (do
      let w ← ProbOracleComp.sample sample
      forger w)) = (ProbComp.eval sample).bind
        (fun w => ProbComp.eval (guardedForgeGame valid setup tag (forger w))) := by
  simp only [eval_guardedForgeGame, ProbOracleComp.eval_runState,
    ProbOracleComp.runWith_sample_bind, PMF.map_bind]
  exact PMF.bind_comm _ _ _

open scoped NNReal in
private theorem inv_dyadicSize_mul_succProbability_bind_le (bound w : ℕ)
    (hw : w < dyadicSize bound) (games : ℕ → Game) :
    (dyadicSize bound : ℝ≥0)⁻¹ * Game.succProbability (games w) ≤
      Game.succProbability ((ProbComp.eval (ProbComp.sampleDyadicIndex bound)).bind games) := by
  let i : Fin (dyadicSize bound) := ⟨w, hw⟩
  rw [ProbComp.eval_sampleDyadicIndex, PMF.bind_map]
  have hMass : PMF.uniformOfFintype (Fin (dyadicSize bound)) i * (games w true) ≤
      ((PMF.uniformOfFintype (Fin (dyadicSize bound))).bind (games ∘ Fin.val)) true := by
    rw [PMF.bind_apply, tsum_fintype]
    simpa only [i, Function.comp_apply] using
      (Finset.single_le_sum
        (f := fun j : Fin (dyadicSize bound) => PMF.uniformOfFintype _ j * games j.val true)
        (fun _ _ => zero_le) (Finset.mem_univ i))
  have h := ENNReal.toNNReal_mono (PMF.apply_ne_top _ _) hMass
  simpa only [Game.succProbability, PMF.uniformOfFintype_apply, Fintype.card_fin,
    ENNReal.toNNReal_mul, ENNReal.toNNReal_inv, ENNReal.toNNReal_natCast] using h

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

private def firstBlockDigest (width : ℕ) (_ : Word) (word : Word) : Word :=
  (word ++ List.replicate width false).take width

private theorem firstBlockDigest_length (width : ℕ) (key word : Word) :
    (firstBlockDigest width key word).length = width := by
  simp only [firstBlockDigest, List.length_take, List.length_append, List.length_replicate]
  omega

private theorem firstBlockDigest_extend (width : ℕ) (key block : Word) {left right : Word}
    (hl : left.length = 2 * width) (hr : right.length = 2 * width)
    (he : firstBlockDigest width key left = firstBlockDigest width key right) :
    firstBlockDigest width key (left ++ block) = firstBlockDigest width key (right ++ block) := by
  have hl' : width ≤ left.length := by omega
  have hr' : width ≤ right.length := by omega
  simpa only [firstBlockDigest, List.append_assoc, List.take_append_of_le_length hl',
    List.take_append_of_le_length hr'] using he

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
private theorem birthdaySuccess_sub_guess_le_advantage
    {n d q s : ℕ} {width cap outLen : ℕ → ℕ}
    (PF F : List Bool → List Bool → List Bool)
    (hCap : 3 ≤ cap n)
    (hSpace : 4 * 2 ^ d ≤ 2 ^ (2 * width n)) (hs : s ≤ q)
    (hQuerySize : s.choose 2 ≤ 2 ^ d)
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
      (s.choose 2 : ℝ≥0) / (4 * (2 : ℝ≥0) ^ d) - 1 / 2 ^ outLen n ≤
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
    (birthdayBitKeySetup n) hCap hSpace hs hQuerySize hInner hExtend hOuter
    (fun key m hm => hReply key m (hValid m hm))
  have hReal := eval_hashThenPRFWordRealGame_macToPrfOnDistinguisher
    (valid := valid) (outLen := outLen) PF F A n hReply
  have hIdeal :
      (ProbComp.eval (PRF.hashThenPRFWordIdealRun outLen valid D (n, []))).map Prod.fst =
      ProbComp.eval (prfIdealGameOn valid outLen D n) := by
    simp only [PRF.hashThenPRFWordIdealRun, prfIdealGameOn, ProbComp.eval_map,
      ProbOracleComp.runState]
  let real := ProbComp.eval (PRF.hashThenPRFWordRealGame id valid (fun _ => PF) F D n)
  let ideal := ProbComp.eval (prfIdealGameOn valid outLen D n)
  have hSuccess : (s.choose 2 : ℝ≥0) / (4 * (2 : ℝ≥0) ^ d) ≤ Game.succProbability real := by
    dsimp only [real]
    rw [hReal]
    exact hMac.2
  have hGuess : Game.succProbability ideal ≤ (1 : ℝ≥0) / 2 ^ outLen n :=
    succProbability_prfIdealGameOn_macToPrfOnDistinguisher_le valid outLen A n
  rw [hIdeal]
  exact Game.tsub_le_advantage_of_le hSuccess hGuess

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
  have hMargin : (q.choose 2 : ℝ≥0) / (8 * (2 : ℝ≥0) ^ d) ≤
      (q.choose 2 : ℝ≥0) / (4 * (2 : ℝ≥0) ^ d) - 1 / 2 ^ outLen n := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using
      choose_div_eight_le_advantage_margin (by positivity) hReplySpace
  have h := birthdaySuccess_sub_guess_le_advantage (q := q) PF F
    hCap hSpace le_rfl hQuerySize hInner hExtend hOuter hReply
  exact ⟨h.1, hMargin.trans h.2⟩

open scoped NNReal in
private example (q : ℕ) (hq : q = 5) :
    let valid := PRF.boundedBlockWordValid (fun _ => 4) (fun _ => 3)
    let D := macToPrfOnDistinguisher valid (fun _ => 4)
      (fun _ _ => encryptedMACBirthdayForger ⟨q, 4, 4⟩)
    (D 1 []).IsQueryBounded 7 ∧
      (5 / 64 : ℝ≥0) ≤ Game.advantage
        (ProbComp.eval (PRF.hashThenPRFWordRealGame id valid (fun _ => firstBlockDigest 4)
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
    (firstBlockDigest 4) (fun _ value => value) (Nat.le_refl 3) (show 64 ≤ 256 by decide)
    hQuerySize hReplySize
    (fun key word _ => firstBlockDigest_length 4 (List.ofFn key) word)
    (fun key _ _ block hl hr _ he => firstBlockDigest_extend 4 (List.ofFn key) block hl hr he)
    (fun _ _ _ _ _ he => he) (fun _ _ _ => List.length_take_le _ _)
  have hmargin : (q.choose 2 : ℝ≥0) / (8 * (2 : ℝ≥0) ^ 4) = 5 / 64 := by
    norm_num [hChoose]
  exact ⟨hQueries ▸ h.1, (le_of_eq hmargin.symm).trans h.2⟩

/-- The clipped-budget distinguisher is strict oracle PPT in the unary security level and
budget when the digest-width, block-width, block-cap, and reply-width schedules are polynomial
time on unary inputs. The binary clip uses the original budget to bound conversion to unary. -/
theorem isOraclePPTOn_cappedBirthdayDistinguisher
    {digest width cap outLen : ℕ → ℕ}
    (hDigest : ComputableInPolyTime digest encUnary encUnary)
    (hWidth : ComputableInPolyTime width encUnary encUnary)
    (hCap : ComputableInPolyTime cap encUnary encUnary)
    (hOutLen : ComputableInPolyTime outLen encUnary encUnary) :
    IsOraclePPTOn (encProd encUnary encUnary) encBool
      (fun (n, q) => macToPrfOnDistinguisher (PRF.boundedBlockWordValid width cap) outLen
        (fun _ _ => encryptedMACBirthdayForger ⟨min q (Nat.sqrt (2 ^ digest n)),
          width n, outLen n⟩) n []) := by
  have hLevel := ComputableInPolyTime.fst encUnary encUnary
  have hBudget := ComputableInPolyTime.snd encUnary encUnary
  have hSqrt := ComputableInPolyTime.binary_sqrt.comp
    (ComputableInPolyTime.binary_two_pow.comp (hDigest.comp hLevel))
  have hCount := ComputableInPolyTime.binary_to_unary_bounded
    (ComputableInPolyTime.binary_min' (ComputableInPolyTime.unary_to_binary.comp hBudget) hSqrt)
    hBudget (fun p => min_le_left p.2 _)
  exact (isOraclePPTOn_macToPrfOnDistinguisher_encryptedMACBirthdayForger
    hWidth hCap hOutLen).preprocess (hLevel.prod hCount)

private theorem digestSpace_add_le_eight_mul_choose_sqrt {d : ℕ} (hD : 16 ≤ 2 ^ d) :
    2 ^ d + 32 ≤ 8 * (Nat.sqrt (2 ^ d)).choose 2 := by
  by_cases hd : d = 4
  · subst d
    have hSqrt : (2 ^ 4 : ℕ).sqrt = 4 := (Nat.eq_sqrt'.mpr (by decide)).symm
    rw [hSqrt]
    decide
  have hFive : 5 ≤ d := by
    by_contra! h
    exact (not_lt_of_ge hD) (Nat.pow_lt_pow_right (by decide) (by omega : d < 4))
  let s := Nat.sqrt (2 ^ d)
  have hLarge : (2 : ℕ) ^ 5 ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) hFive
  have hUpper : 2 ^ d ≤ s * s + s + s := Nat.sqrt_le_add _
  have hSquare : s * 4 ≤ s * s := Nat.mul_le_mul_left s (Nat.le_sqrt'.mpr hD)
  change 2 ^ d + 32 ≤ 8 * s.choose 2
  have hPairs : 2 * s.choose 2 = s * (s - 1) := by
    rw [Nat.choose_two_right, Nat.mul_comm 2, Nat.div_mul_cancel]
    exact even_iff_two_dvd.mp (Nat.even_mul_pred_self s)
  rw [show 8 * s.choose 2 = 4 * (2 * s.choose 2) by ring, hPairs,
    Nat.mul_sub_left_distrib, mul_one]
  omega

open scoped NNReal in
private theorem one_div_thirtyTwo_le_birthdaySuccess_sub_guess {d outLen : ℕ}
    (hD : 16 ≤ 2 ^ d) (hReplyWidth : d ≤ outLen) :
    (1 / 32 : ℝ≥0) ≤ ((Nat.sqrt (2 ^ d)).choose 2 : ℝ≥0) / (4 * (2 : ℝ≥0) ^ d) -
      1 / (2 : ℝ≥0) ^ outLen := by
  have hPos : (0 : ℝ≥0) < (2 : ℝ≥0) ^ d := by positivity
  have hPairs : (2 : ℝ≥0) ^ d + 32 ≤ 8 * ((Nat.sqrt (2 ^ d)).choose 2 : ℝ≥0) := by
    exact_mod_cast digestSpace_add_le_eight_mul_choose_sqrt hD
  have hGuess : (1 : ℝ≥0) / 2 ^ outLen ≤ 1 / 2 ^ d :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hReplyWidth)
  apply le_tsub_of_add_le_right
  refine (add_le_add_right hGuess _).trans ?_
  calc
    (1 / 32 : ℝ≥0) + 1 / (2 : ℝ≥0) ^ d =
        ((2 : ℝ≥0) ^ d + 32) / (32 * (2 : ℝ≥0) ^ d) := by
          field_simp
    _ ≤ 8 * ((Nat.sqrt (2 ^ d)).choose 2 : ℝ≥0) / (32 * (2 : ℝ≥0) ^ d) :=
      div_le_div_of_nonneg_right hPairs (by positivity)
    _ = _ := by ring

private theorem choose_min_sqrt_le_digestSpace (d q : ℕ) :
    (min q (Nat.sqrt (2 ^ d))).choose 2 ≤ 2 ^ d :=
  (Nat.choose_le_choose 2 (min_le_right _ _)).trans
    ((Nat.choose_le_pow _ _).trans (Nat.sqrt_le' _))

open scoped NNReal in
private theorem min_choose_div_eight_le_birthdaySuccess_sub_guess {d q outLen : ℕ}
    (hDigestSpace : 16 ≤ 2 ^ d) (hBudget : 5 ≤ q) (hReplyWidth : d ≤ outLen) :
    min ((q.choose 2 : ℝ≥0) / (8 * (2 : ℝ≥0) ^ d)) (1 / 32) ≤
      ((min q (Nat.sqrt (2 ^ d))).choose 2 : ℝ≥0) / (4 * (2 : ℝ≥0) ^ d) -
        1 / 2 ^ outLen := by
  by_cases hBudgetFits : q ≤ Nat.sqrt (2 ^ d)
  · rw [min_eq_left hBudgetFits]
    have hChoose : 8 ≤ q.choose 2 :=
      (show 8 ≤ (5 : ℕ).choose 2 by decide).trans (Nat.choose_le_choose 2 hBudget)
    have hReplySpace : 8 * 2 ^ d ≤ q.choose 2 * 2 ^ outLen :=
      Nat.mul_le_mul hChoose (Nat.pow_le_pow_right (by decide) hReplyWidth)
    refine (min_le_left _ _).trans ?_
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using
      choose_div_eight_le_advantage_margin (by positivity) hReplySpace
  · rw [min_eq_right (le_of_lt (not_le.mp hBudgetFits))]
    exact (min_le_right _ _).trans
      (one_div_thirtyTwo_le_birthdaySuccess_sub_guess hDigestSpace hReplyWidth)

open scoped NNReal in
/-- For digest space size `D` and ideal reply space size at least `D`, clipping the sample
count at `floor(sqrt(D))` gives a finite guarded word-game advantage of at least
`min (choose(q, 2) / (8D)) (1 / 32)`. For budgets `q ≥ 5` and `D ≥ 16`, the
distinguisher makes at most the clipped sample count plus two queries, hence at most
`q + 2`. For uniform runtime see `isOraclePPTOn_cappedBirthdayDistinguisher`.
As in `choose_div_eight_le_advantage_encryptedMACBirthdayForger`, the inner
evaluator must preserve collisions under a common block extension, and the outer evaluator
must be injective on digest words. This is a bounded-word step toward the tightness
discussion after Theorem 6.5 of [BonehShoup2023], v0.6, §6.5, printed p. 232. -/
theorem min_choose_div_eight_le_advantage_encryptedMACBirthdayForger
    {n d q : ℕ} {width cap outLen : ℕ → ℕ}
    (PF F : List Bool → List Bool → List Bool)
    (hCap : 3 ≤ cap n) (hDigestSpace : 16 ≤ 2 ^ d) (hBudget : 5 ≤ q)
    (hSpace : 4 * 2 ^ d ≤ 2 ^ (2 * width n))
    (hReplyWidth : d ≤ outLen n)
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
    let s := min q (Nat.sqrt (2 ^ d))
    let p : EncryptedMACBirthdayInput := ⟨s, width n, outLen n⟩
    let valid := PRF.boundedBlockWordValid width cap
    let D := macToPrfOnDistinguisher valid outLen (fun _ _ => encryptedMACBirthdayForger p)
    (D n []).IsQueryBounded (s + 2) ∧
      min ((q.choose 2 : ℝ≥0) / (8 * (2 : ℝ≥0) ^ d)) (1 / 32) ≤
        Game.advantage
          (ProbComp.eval (PRF.hashThenPRFWordRealGame id valid (fun _ => PF) F D n))
          ((ProbComp.eval (PRF.hashThenPRFWordIdealRun outLen valid D (n, []))).map Prod.fst) := by
  intro s p valid D
  have h := birthdaySuccess_sub_guess_le_advantage (q := s) PF F
    hCap hSpace le_rfl (choose_min_sqrt_le_digestSpace d q) hInner hExtend hOuter hReply
  exact ⟨h.1, (min_choose_div_eight_le_birthdaySuccess_sub_guess
    hDigestSpace hBudget hReplyWidth).trans h.2⟩

open scoped NNReal in
private example (w q : ℕ) (hw : w = 4 ∨ w = 5) (hq : q = 100) :
    let valid := PRF.boundedBlockWordValid (fun _ => w) (fun _ => 3)
    let s := min q (Nat.sqrt (2 ^ w))
    let B := macToPrfOnDistinguisher valid (fun _ => w)
      (fun _ _ => encryptedMACBirthdayForger ⟨s, w, w⟩)
    (B 1 []).IsQueryBounded (w + 2) ∧
      (1 / 32 : ℝ≥0) ≤ Game.advantage
        (ProbComp.eval (PRF.hashThenPRFWordRealGame id valid (fun _ => firstBlockDigest w)
          (fun _ value => value) B 1))
        ((ProbComp.eval (PRF.hashThenPRFWordIdealRun (fun _ => w) valid B (1, []))).map
          Prod.fst) := by
  intro valid s B
  have hBudget : 5 ≤ q := by omega
  have hChoose : q.choose 2 = 4950 :=
    hq ▸ (by norm_num [Nat.choose_two_right] : Nat.choose 100 2 = 4950)
  have hSqrt : (2 ^ w : ℕ).sqrt = w := by
    rcases hw with rfl | rfl <;> exact (Nat.eq_sqrt'.mpr (by decide)).symm
  have hCount : s = w := by
    change min q (Nat.sqrt (2 ^ w)) = w
    rw [hSqrt, min_eq_right (by omega)]
  have hDigest : 16 ≤ 2 ^ w := by rcases hw with rfl | rfl <;> decide
  have hSpace : 4 * 2 ^ w ≤ 2 ^ (2 * w) := by rcases hw with rfl | rfl <;> decide
  have h := min_choose_div_eight_le_advantage_encryptedMACBirthdayForger (n := 1) (d := w) (q := q)
    (width := fun _ => w) (cap := fun _ => 3) (outLen := fun _ => w)
    (firstBlockDigest w) (fun _ value => value) (Nat.le_refl 3) hDigest hBudget hSpace le_rfl
    (fun key word _ => firstBlockDigest_length w (List.ofFn key) word)
    (fun key _ _ block hl hr _ he => firstBlockDigest_extend w (List.ofFn key) block hl hr he)
    (fun _ _ _ _ _ he => he) (fun _ word _ => List.length_take_le _ _)
  have hmin : min ((q.choose 2 : ℝ≥0) / (8 * (2 : ℝ≥0) ^ w)) (1 / 32) = 1 / 32 := by
    rw [hChoose, min_eq_right]
    rcases hw with rfl | rfl <;> norm_num [div_le_div_iff₀]
  refine ⟨hCount ▸ h.1, ?_⟩
  rw [← hmin]
  exact h.2

open scoped NNReal in
/-- A scheduled polynomial-time sample budget yields a strict oracle-PPT forger for the split-key
guarded word MAC when its birthday term is at least an inverse polynomial at infinitely many
qualifying component-key lengths. It samples a block width and bounds replies with polynomial
upper bounds. At every total key length `k` it uses at most `budget (k / 2) + 1` signing queries
(hence `budget n + 1` at `k = 2 * n`), and its fresh-message success is nonnegligible along even
total key lengths `2 * n`, where `key.take (key.length / 2)` and `key.drop (key.length / 2)` are
two independent uniform `n`-bit keys matching `hInner`, `hExtend`, `hOuter`, and `hReply` (ruling
out odd-length key-split artifacts). This is a word-model consequence of the finite MAC step
following Theorem 6.5 of [BonehShoup2023], v0.6, §6.5, printed p. 232
([#5801](https://github.com/cslib-community/cslib-frontier/issues/5801)). -/
theorem exists_boundedForger_encryptedWordMAC_of_polynomialBirthdayBudget
    (PF F : List Bool → List Bool → List Bool) (digest width cap limit budget : ℕ → ℕ)
    (hWidth : PolynomiallyBounded width) (hLimit : PolynomiallyBounded limit)
    (hBudget : ComputableInPolyTime budget encUnary encUnary)
    {P : ℕ → ℕ} (hP : PolynomiallyBounded P)
    (hGood : ∃ᶠ n in atTop, 3 ≤ cap n ∧
      4 * 2 ^ digest n ≤ 2 ^ (2 * width n) ∧
      0 < P n ∧ (P n : ℝ≥0)⁻¹ ≤ ((budget n).choose 2 : ℝ≥0) / (4 * (2 : ℝ≥0) ^ digest n))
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
    ∃ A : Forger, IsOraclePPT (encProd encBits encBits) A ∧
      (∀ k aux, (A k aux).IsQueryBounded (budget (k / 2) + 1)) ∧
      ¬ Negligible fun n => Game.succProbability (ProbComp.eval (macEufCmaGameOn
        (fun i => PRF.boundedBlockWordValid width cap (i / 2))
        (fun key word => F (key.drop (key.length / 2)) (PF (key.take (key.length / 2)) word))
        A (2 * n))) := by
  obtain ⟨widthBound, hWidthBound⟩ := hWidth.exists_polynomial_le
  obtain ⟨replyBound, hReplyBound⟩ := hLimit.exists_polynomial_le
  let atWidth (n w : ℕ) := encryptedMACBirthdayForger ⟨budget n, w, replyBound.eval n⟩
  let A : Forger := fun k _ => do
    let w ← ProbOracleComp.sample (ProbComp.sampleDyadicIndex (widthBound.eval (k / 2)))
    atWidth (k / 2) w
  have hLevel := ComputableInPolyTime.fst encUnary encUnary
  have hAtWidth : IsOraclePPTOn (encProd encUnary encUnary) (encProd encBits encBits)
      (fun (n, w) => atWidth n w) :=
    isOraclePPTOn_encryptedMACBirthdayForger.preprocess
      (encEncryptedMACBirthdayInput_mk_polyTime (hBudget.comp hLevel)
        (ComputableInPolyTime.snd encUnary encUnary)
        ((ComputableInPolyTime.unary_eval replyBound).comp hLevel))
  have hSample := (isPPTOn_sampleDyadicIndex
    (ComputableInPolyTime.unary_eval widthBound)).isOraclePPTOn (Operation := Unit)
  have hHalf := (ComputableInPolyTime.unary_div_const 2).comp
    (ComputableInPolyTime.fst encUnary encBits)
  refine ⟨A, ((hSample.bind_with hAtWidth).preprocess hHalf).isOraclePPT, ?_, ?_⟩
  · intro k aux
    have hWidthSample :=
      ProbOracleComp.IsQueryBounded.sample (spec := fun _ : Unit × Word => Word)
        (ProbComp.sampleDyadicIndex (widthBound.eval (k / 2)))
    simpa only [A, atWidth, Nat.zero_add] using hWidthSample.bind fun w =>
      encryptedMACBirthdayForger_queryBound ⟨budget (k / 2), w, replyBound.eval (k / 2)⟩
  have hDyadic :=
    dyadicSize_polynomiallyBounded.comp (PolynomiallyBounded.polynomial_eval widthBound)
  apply not_negligible_of_frequently_inv_le
    ((PolynomiallyBoundedNNReal.natCast hDyadic).mul
      ((PolynomiallyBoundedNNReal.natCast hP).add (.const 32)))
  refine hGood.mono fun n ⟨hCap, hSpace, hPos, hMargin⟩ => ?_
  have hn : (n + n) / 2 = n := by omega
  have hPos' : 0 < (P n : ℝ≥0) := by exact_mod_cast hPos
  refine ⟨mul_pos (by exact_mod_cast dyadicSize_pos (widthBound.eval n))
    (add_pos hPos' (by norm_num)), ?_⟩
  rw [two_mul, eval_macEufCmaGameOn_eq_guardedForgeGame (PRF.boundedBlockWordValid width cap)
    (fun key word => F key.2 (PF key.1 word)) A n]
  simp only [A, hn, eval_guardedForgeGame_sample_bind]
  obtain ⟨s, hs, hPairs, hFinite⟩ :=
    Probability.PMF.exists_birthdaySubsample_le (budget n) (2 ^ digest n) (by positivity)
  have hBound := (choose_div_four_le_succProbability_encryptedMACBirthdayForger
    (q := budget n) (s := s) PF F (birthdayBitKeySetup n) hCap hSpace hs hPairs
    (hInner n) (hExtend n) (hOuter n)
    (fun key word hw => (hReply n key word hw).trans (hReplyBound n).2)).2
  have hRecip : ((P n : ℝ≥0) + 32)⁻¹ ≤
      (s.choose 2 : ℝ≥0) / (4 * (2 : ℝ≥0) ^ digest n) := by
    have hDenom : (P n : ℝ≥0) ≤ (P n : ℝ≥0) + 32 := le_add_of_nonneg_right zero_le
    have hSmall : ((P n : ℝ≥0) + 32)⁻¹ ≤ 1 / 32 := by
      rw [one_div]
      exact inv_anti₀ (by norm_num) (le_add_of_nonneg_left zero_le)
    exact (le_min ((inv_anti₀ hPos' hDenom).trans hMargin) hSmall).trans
      (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using hFinite)
  have hWidthRange := ((hWidthBound n).2).trans_lt (lt_dyadicSize (widthBound.eval n))
  rw [mul_inv_rev, mul_comm ((P n : ℝ≥0) + 32)⁻¹]
  refine (mul_le_mul_of_nonneg_left (hRecip.trans ?_) zero_le).trans
    (inv_dyadicSize_mul_succProbability_bind_le _ _ hWidthRange _)
  simpa only [atWidth, Experiment.succProbability, guardedForgeGame, guardedSigner] using hBound

open scoped NNReal in
/-- A scheduled polynomial-time query budget yields a strict oracle-PPT distinguisher for
the guarded hash-then-PRF word games when its birthday term is at least an inverse polynomial
at infinitely many qualifying levels. The distinguisher uses at most `budget n + 2` queries
at each level by using the full sample budget. The proof applies the finite estimate to a
subsample determined by the digest width, which is used only in the proof.
The digest length, collision-extension and outer injectivity conditions apply at every level.
Replies to valid words of at most three blocks fit the reply schedule. This is a consequence of the
guarded finite step toward the tightness discussion after Theorem 6.5 of [BonehShoup2023],
v0.6, §6.5, printed p. 232
([#5801](https://github.com/cslib-community/cslib-frontier/issues/5801)). -/
theorem exists_boundedDistinguisher_encryptedWordPRF_of_polynomialBirthdayBudget
    (PF F : List Bool → List Bool → List Bool) (digest width cap outLen budget : ℕ → ℕ)
    (hWidth : ComputableInPolyTime width encUnary encUnary)
    (hOutLen : ComputableInPolyTime outLen encUnary encUnary)
    (hBudget : ComputableInPolyTime budget encUnary encUnary)
    {P : ℕ → ℕ} (hP : PolynomiallyBounded P)
    (hGood : ∃ᶠ n in atTop, 3 ≤ cap n ∧ 16 ≤ 2 ^ digest n ∧
      4 * 2 ^ digest n ≤ 2 ^ (2 * width n) ∧ digest n ≤ outLen n ∧ 5 ≤ budget n ∧
      0 < P n ∧ (P n : ℝ≥0)⁻¹ ≤ ((budget n).choose 2 : ℝ≥0) / (8 * (2 : ℝ≥0) ^ digest n))
    (hInner : ∀ n (key : BitString n) word, word.length = 2 * width n →
      (PF (List.ofFn key) word).length = digest n)
    (hExtend : ∀ n (key : BitString n) left right block,
      left.length = 2 * width n → right.length = 2 * width n → block.length = width n →
      PF (List.ofFn key) left = PF (List.ofFn key) right →
      PF (List.ofFn key) (left ++ block) = PF (List.ofFn key) (right ++ block))
    (hOuter : ∀ n (key : BitString n),
      Set.InjOn (F (List.ofFn key)) {word | word.length = digest n})
    (hReply : ∀ n (key : BitString n × BitString n) word,
      PRF.boundedBlockWordValid width (fun _ => 3) n word = true →
      (F (List.ofFn key.2) (PF (List.ofFn key.1) word)).length ≤ outLen n) :
    let valid := PRF.boundedBlockWordValid width cap
    ∃ A : OracleDistinguisher, IsOraclePPT encBool A ∧
      (∀ n aux, (A n aux).IsQueryBounded (budget n + 2)) ∧
      ¬ Negligible fun n => Game.advantage
        (ProbComp.eval (PRF.hashThenPRFWordRealGame id valid (fun _ => PF) F A n))
        ((ProbComp.eval (PRF.hashThenPRFWordIdealRun outLen valid A (n, []))).map Prod.fst) := by
  intro valid
  let valid3 := PRF.boundedBlockWordValid width (fun _ => 3)
  let A : OracleDistinguisher := fun n _ =>
    macToPrfOnDistinguisher valid3 outLen
      (fun _ _ => encryptedMACBirthdayForger ⟨budget n, width n, outLen n⟩) n []
  have hLevel := ComputableInPolyTime.fst encUnary encBits
  have hTime : IsOraclePPT encBool A :=
    ((isOraclePPTOn_macToPrfOnDistinguisher_encryptedMACBirthdayForger
      hWidth (.const 3) hOutLen).preprocess (hLevel.prod (hBudget.comp hLevel))).isOraclePPT
  refine ⟨A, hTime, ?_, ?_⟩
  · intro n aux
    exact isQueryBounded_macToPrfOnDistinguisher valid3 outLen
      (fun _ _ => encryptedMACBirthdayForger ⟨budget n, width n, outLen n⟩)
      (n := n) (encryptedMACBirthdayForger_queryBound ⟨budget n, width n, outLen n⟩)
  apply not_negligible_of_frequently_inv_le ((PolynomiallyBoundedNNReal.natCast hP).add (.const 32))
  exact hGood.mono fun n ⟨hnCap, hnDigest, hnSpace, hnReply, hnBudget, hPos, hnMargin⟩ => by
    have hPos' : (0 : ℝ≥0) < P n := by exact_mod_cast hPos
    refine ⟨add_pos hPos' (by norm_num), ?_⟩
    have hQueries : (A n []).QueriesSatisfy (fun req => valid3 n req.2 = true) :=
      queriesSatisfy_macToPrfOnDistinguisher valid3 outLen _ n []
    have hAgree : (A n []).QueriesSatisfy (fun req => valid n req.2 = valid3 n req.2) :=
      hQueries.mono fun req hReq => by
        obtain ⟨hAlign, hLen⟩ := PRF.boundedBlockWordValid_spec.mp hReq
        have hValid : valid n req.2 = true := PRF.boundedBlockWordValid_spec.mpr
          ⟨hAlign, hLen.trans (Nat.mul_le_mul_right _ hnCap)⟩
        exact hValid.trans hReq.symm
    have hReal :
        ProbComp.eval (PRF.hashThenPRFWordRealGame id valid (fun _ => PF) F A n) =
        ProbComp.eval (PRF.hashThenPRFWordRealGame id valid3 (fun _ => PF) F A n) := by
      simp only [PRF.hashThenPRFWordRealGame, ProbComp.eval_bind]
      refine congrArg (PMF.bind _) (funext fun hashKey => ?_)
      refine congrArg (PMF.bind _) (funext fun prfKey => ?_)
      exact hAgree.eval_run_congr fun req hReq => by simp only [hReq]
    have hIdeal : PRF.hashThenPRFWordIdealRun outLen valid A (n, []) =
        PRF.hashThenPRFWordIdealRun outLen valid3 A (n, []) :=
      congrArg (fun run : StateT (List (List Bool × List Bool)) ProbComp Bool => run.run [])
        (runState_cachedSamplerOracle_congr (BitString.sampleList (outLen n)) hAgree)
    rw [hReal, hIdeal]
    have hMargin : ((P n : ℝ≥0) + 32)⁻¹ ≤ min ((budget n).choose 2 / (8 * (2 : ℝ≥0) ^ digest n))
        (1 / 32) := by
      apply le_min
      · exact (inv_anti₀ hPos' (le_add_of_nonneg_right zero_le)).trans hnMargin
      · rw [one_div]
        exact inv_anti₀ (by norm_num) (le_add_of_nonneg_left zero_le)
    have hAdv := birthdaySuccess_sub_guess_le_advantage (cap := fun _ => 3) (q := budget n)
      PF F le_rfl hnSpace (min_le_left (budget n) (Nat.sqrt (2 ^ digest n)))
      (choose_min_sqrt_le_digestSpace (digest n) (budget n))
      (hInner n) (hExtend n) (hOuter n) (hReply n)
    exact hMargin.trans ((min_choose_div_eight_le_birthdaySuccess_sub_guess
      hnDigest hnBudget hnReply).trans hAdv.2)

private abbrev birthdayLogWidth : ℕ → ℕ := Nat.log 2

open scoped NNReal in
private theorem eventually_birthdayLogWidth_margin :
    ∀ᶠ n in atTop, 16 ≤ 2 ^ birthdayLogWidth n ∧
      4 * 2 ^ birthdayLogWidth n ≤ 2 ^ (2 * birthdayLogWidth n) ∧
      0 < n ∧ (n : ℝ≥0)⁻¹ ≤ (Nat.choose 5 2 : ℝ≥0) / (8 * (2 : ℝ≥0) ^ birthdayLogWidth n) := by
  refine (eventually_ge_atTop (16 : ℕ)).mono fun n hn => ?_
  have hLog : 4 ≤ birthdayLogWidth n := Nat.le_log_of_pow_le (by decide) hn
  have hD : 16 ≤ 2 ^ birthdayLogWidth n := Nat.pow_le_pow_right (show 0 < (2 : ℕ) by decide) hLog
  have hUpper : 2 ^ birthdayLogWidth n ≤ n := Nat.pow_log_le_self 2 (by omega)
  refine ⟨hD, ?_, by omega, ?_⟩
  · rw [two_mul, pow_add]
    exact Nat.mul_le_mul_right _ (hD.trans' (show 4 ≤ 16 by decide))
  · have hUpperCast : (2 : ℝ≥0) ^ birthdayLogWidth n ≤ n := by exact_mod_cast hUpper
    rw [inv_eq_one_div]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    calc
      1 * (8 * (2 : ℝ≥0) ^ birthdayLogWidth n) ≤ 8 * n := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_left hUpperCast zero_le
      _ ≤ (Nat.choose 5 2 : ℝ≥0) * n := by
        exact mul_le_mul_of_nonneg_right (by norm_num [Nat.choose_two_right]) zero_le

open scoped NNReal in
private example :
    ∃ A : Forger, IsOraclePPT (encProd encBits encBits) A ∧
      (∀ k aux, (A k aux).IsQueryBounded 6) ∧
      ¬ Negligible fun n => Game.succProbability (ProbComp.eval (macEufCmaGameOn
        (fun i => PRF.boundedBlockWordValid (fun _ => 1) (fun _ => 3) (i / 2))
        (fun _ _ => []) A (2 * n))) := by
  refine exists_boundedForger_encryptedWordMAC_of_polynomialBirthdayBudget
    (fun _ _ => []) (fun _ _ => []) (fun _ => 0) (fun _ => 1) (fun _ => 3) (fun _ => 0)
    (fun _ => 5) (.const 1) (.const 0) (.const 5) (PolynomiallyBounded.const 4)
    ?_ (fun _ _ _ _ => rfl) (fun _ _ _ _ _ _ _ _ _ => rfl) ?_ (fun _ _ _ _ => Nat.zero_le _)
  · refine (Eventually.of_forall fun _ => ?_).frequently
    norm_num [Nat.choose_two_right]
    rw [div_le_div_iff₀ (by norm_num) (by norm_num)]
    norm_num
  · intro n key left hl right hr _
    exact (List.eq_nil_of_length_eq_zero hl).trans (List.eq_nil_of_length_eq_zero hr).symm

open scoped NNReal in
private example :
    let PF := fun (key : Word) => firstBlockDigest (birthdayLogWidth key.length) key
    ∃ A : Forger, IsOraclePPT (encProd encBits encBits) A ∧
      (∀ k aux, (A k aux).IsQueryBounded 6) ∧
      ¬ Negligible fun n => Game.succProbability (ProbComp.eval (macEufCmaGameOn
        (fun i => PRF.boundedBlockWordValid birthdayLogWidth (fun _ => 4) (i / 2))
        (fun key word => PF (key.take (key.length / 2)) word) A (2 * n))) := by
  intro PF
  refine exists_boundedForger_encryptedWordMAC_of_polynomialBirthdayBudget
    PF (fun _ word => word) birthdayLogWidth birthdayLogWidth (fun _ => 4) birthdayLogWidth
    (fun _ => 5) (PolynomiallyBounded.id.mono_of_le (Nat.log_le_self 2))
    (PolynomiallyBounded.id.mono_of_le (Nat.log_le_self 2)) (.const 5) PolynomiallyBounded.id
    ?_ ?_ ?_ (fun _ _ => Set.injOn_id _) ?_
  · refine eventually_birthdayLogWidth_margin.frequently.mono
      fun _ ⟨_, hSpace, hPos, hMargin⟩ => ⟨by decide, hSpace, hPos, hMargin.trans ?_⟩
    exact div_le_div_of_nonneg_left zero_le (by positivity)
      (mul_le_mul_of_nonneg_right (by norm_num) zero_le)
  · intro n key word _
    simpa [PF] using firstBlockDigest_length (birthdayLogWidth n) (List.ofFn key) word
  · intro n key left right block hl hr _ he
    simpa [PF] using firstBlockDigest_extend (birthdayLogWidth n) (List.ofFn key) block
      hl hr (by simpa [PF] using he)
  · intro n key word _
    dsimp only [PF]
    simpa only [List.length_ofFn, Fintype.card_fin] using
      (firstBlockDigest_length (birthdayLogWidth n) (List.ofFn key.1) word).le

-- Positive even-length witness on a domain-guarded outer permutation `F` whose domain check
-- depends on `k2.length`.
open scoped NNReal in
private example :
    let PF := fun (key : Word) => firstBlockDigest (birthdayLogWidth key.length) key
    let F := fun (k2 y : Word) => if y.length == birthdayLogWidth k2.length then y else []
    ∃ A : Forger, IsOraclePPT (encProd encBits encBits) A ∧
      (∀ k aux, (A k aux).IsQueryBounded 6) ∧
      ¬ Negligible fun n => Game.succProbability (ProbComp.eval (macEufCmaGameOn
        (fun i => PRF.boundedBlockWordValid birthdayLogWidth (fun _ => 4) (i / 2))
        (fun key word => F (key.drop (key.length / 2)) (PF (key.take (key.length / 2)) word))
        A (2 * n))) := by
  intro PF F
  refine exists_boundedForger_encryptedWordMAC_of_polynomialBirthdayBudget
    PF F birthdayLogWidth birthdayLogWidth (fun _ => 4) birthdayLogWidth
    (fun _ => 5) (PolynomiallyBounded.id.mono_of_le (Nat.log_le_self 2))
    (PolynomiallyBounded.id.mono_of_le (Nat.log_le_self 2)) (.const 5) PolynomiallyBounded.id
    ?_ ?_ ?_ ?_ ?_
  · refine eventually_birthdayLogWidth_margin.frequently.mono
      fun _ ⟨_, hSpace, hPos, hMargin⟩ => ⟨by decide, hSpace, hPos, hMargin.trans ?_⟩
    exact div_le_div_of_nonneg_left zero_le (by positivity)
      (mul_le_mul_of_nonneg_right (by norm_num) zero_le)
  · intro n key word _
    simpa [PF] using firstBlockDigest_length (birthdayLogWidth n) (List.ofFn key) word
  · intro n key left right block hl hr _ he
    simpa [PF] using firstBlockDigest_extend (birthdayLogWidth n) (List.ofFn key) block
      hl hr (by simpa [PF] using he)
  · intro n key y hy z hz heq
    have hy' : y.length = birthdayLogWidth n := hy
    have hz' : z.length = birthdayLogWidth n := hz
    simpa [F, hy', hz'] using heq
  · intro n key word _
    simp [PF, F, firstBlockDigest_length]

-- Negative odd-vs-even boundary witness: against the same domain-guarded `F`, the 0-query
-- empty-tag forger wins with probability `1` at odd `k = 7` (where `|key.drop 3| = 4` changes
-- `birthdayLogWidth`), but has success probability `0` at every even `2 * n` with `2 ≤ n`
-- (hence `Negligible` along `2 * n`), so it cannot satisfy the even-length conclusion.
open scoped NNReal in
private example :
    let PF := fun (key : Word) => firstBlockDigest (birthdayLogWidth key.length) key
    let F := fun (k2 y : Word) => if y.length == birthdayLogWidth k2.length then y else []
    let valid := fun i => PRF.boundedBlockWordValid birthdayLogWidth (fun _ => 4) (i / 2)
    let tag := fun (key word : Word) =>
      F (key.drop (key.length / 2)) (PF (key.take (key.length / 2)) word)
    let A0 : Forger := fun k _ => pure (List.replicate (2 * birthdayLogWidth (k / 2)) false, [])
    (∀ n, 2 ≤ n → Game.succProbability (ProbComp.eval (macEufCmaGameOn valid tag A0 (2 * n))) = 0) ∧
    Negligible (fun n =>
      Game.succProbability (ProbComp.eval (macEufCmaGameOn valid tag A0 (2 * n)))) ∧
    Game.succProbability (ProbComp.eval (macEufCmaGameOn valid tag A0 7)) = 1 := by
  intro PF F valid tag A0
  have hEven : ∀ n, 2 ≤ n →
      Game.succProbability (ProbComp.eval (macEufCmaGameOn valid tag A0 (2 * n))) = 0 := by
    intro n hn
    have hlog : 0 < birthdayLogWidth n := Nat.log_pos (by decide) hn
    have hEval : ProbComp.eval (macEufCmaGameOn valid tag A0 (2 * n)) = PMF.pure false := by
      simp only [macEufCmaGameOn, A0, BitString.eval_sampleList, ProbComp.eval_bind,
        OracleComp.interpret_pure, StateT.run_pure, ProbComp.eval_pure, PMF.pure_bind]
      refine (PMF.bind_congr_on_support _ _ _ fun key hkey => ?_).trans (PMF.bind_const _ _)
      have hlen : key.length = 2 * n := BitString.length_of_mem_support_uniformList hkey
      have htake : (key.take (key.length / 2)).length = n := by
        rw [List.length_take, hlen]
        omega
      have hdrop : key.length - key.length / 2 = n := by omega
      have hdig : (PF (key.take (key.length / 2))
          (List.replicate (2 * birthdayLogWidth n) false)).length = birthdayLogWidth n := by
        simpa only [PF, htake] using firstBlockDigest_length (birthdayLogWidth n) _ _
      have htagLen : (tag key (List.replicate (2 * birthdayLogWidth n) false)).length =
          birthdayLogWidth n := by
        simp only [tag, F, List.length_drop, hdrop, hdig, beq_self_eq_true, ↓reduceIte]
      have hne : tag key (List.replicate (2 * birthdayLogWidth n) false) ≠ [] := by
        intro hemp
        rw [hemp, List.length_nil] at htagLen
        omega
      simp [List.isEmpty_eq_false_iff.mpr hne]
    rw [hEval]
    simp [Game.succProbability]
  have hOdd : Game.succProbability (ProbComp.eval (macEufCmaGameOn valid tag A0 7)) = 1 := by
    have hlog3 : birthdayLogWidth 3 = 1 := by decide
    have hlog4 : birthdayLogWidth 4 = 2 := by decide
    have hEval : ProbComp.eval (macEufCmaGameOn valid tag A0 7) = PMF.pure true := by
      simp only [macEufCmaGameOn, A0, BitString.eval_sampleList, ProbComp.eval_bind,
        OracleComp.interpret_pure, StateT.run_pure, ProbComp.eval_pure, PMF.pure_bind]
      refine (PMF.bind_congr_on_support _ _ _ fun key hkey => ?_).trans (PMF.bind_const _ _)
      have hlen : key.length = 7 := BitString.length_of_mem_support_uniformList hkey
      have htake : (key.take (key.length / 2)).length = 3 := by simp [hlen]
      have hdrop : key.length - key.length / 2 = 4 := by omega
      have hdig : (PF (key.take (key.length / 2))
          (List.replicate (2 * birthdayLogWidth (7 / 2)) false)).length = 1 := by
        simpa only [PF, htake, hlog3] using firstBlockDigest_length 1 _ _
      have htag : tag key (List.replicate (2 * birthdayLogWidth (7 / 2)) false) = [] := by
        simp only [tag, F, List.length_drop, hdrop, hdig, hlog4]
        rfl
      have hvalid :
          valid 7 (List.replicate (2 * birthdayLogWidth (7 / 2)) false) = true := by decide
      simp [hvalid, htag]
    rw [hEval]
    simp [Game.succProbability]
  exact ⟨hEven, negligible_of_eventually_le negligible_zero
    ((eventually_ge_atTop 2).mono fun n hn => (hEven n hn).le), hOdd⟩

open scoped NNReal in
private example :
    let valid := PRF.boundedBlockWordValid birthdayLogWidth (fun _ => 4)
    let PF := fun (key : Word) => firstBlockDigest (birthdayLogWidth key.length) key
    ∃ A : OracleDistinguisher, IsOraclePPT encBool A ∧
      (∀ n aux, (A n aux).IsQueryBounded 7) ∧
      ¬ Negligible fun n => Game.advantage
        (ProbComp.eval (PRF.hashThenPRFWordRealGame id valid
          (fun _ => PF) (fun _ word => word) A n))
        ((ProbComp.eval (PRF.hashThenPRFWordIdealRun birthdayLogWidth
          valid A (n, []))).map Prod.fst) := by
  intro valid PF
  have hWidth := ComputableInPolyTime.unary_log_two
  refine exists_boundedDistinguisher_encryptedWordPRF_of_polynomialBirthdayBudget
    PF (fun _ word => word)
    birthdayLogWidth birthdayLogWidth (fun _ => 4) birthdayLogWidth
    (fun _ => 5) hWidth hWidth (.const 5)
    PolynomiallyBounded.id
    ?_ ?_ ?_ (fun _ _ => Set.injOn_id _) ?_
  · exact eventually_birthdayLogWidth_margin.frequently.mono
      fun _ ⟨hD, hSpace, hPos, hMargin⟩ => ⟨by decide, hD, hSpace, le_rfl, by decide, hPos, hMargin⟩
  · intro n key word _
    simpa [PF] using firstBlockDigest_length (birthdayLogWidth n) (List.ofFn key) word
  · intro n key left right block hl hr _ he
    simpa [PF] using firstBlockDigest_extend (birthdayLogWidth n) (List.ofFn key) block
      hl hr (by simpa [PF] using he)
  · intro n key word _
    dsimp only [PF]
    simpa only [List.length_ofFn, Fintype.card_fin] using
      (firstBlockDigest_length (birthdayLogWidth n) (List.ofFn key.1) word).le

end Cslib.Crypto
