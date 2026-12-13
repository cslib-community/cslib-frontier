/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.TreeSignature.CoinHybrid
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.Rewinding
import CslibFrontier.Tactic.PPT
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.Finiteness
import Mathlib.Tactic.NormNum

/-!
# Rewinding and tree-coin hybrid tests
-/

/-!
## Biased and state-dependent challenge tests for rewinding

A Boolean challenge with masses `3 / 4` and `1 / 4` checks the maximum-atom loss, including a
case attaining the bound. A challenge determined by the saved state checks that the hypothesis
concerns the conditional challenge law: its marginal can be uniform while rewinding never
produces distinct challenges. An unreachable state checks that the atom bound is required only
on the first-stage support.
-/

namespace CslibFrontierTests.Crypto.Rewinding

open Cslib.Probability

/-- A biased challenge, with the heavy atom at `true`. -/
private noncomputable def biased : PMF Bool :=
  PMF.ofFintype (fun b => cond b (3 / 4) (1 / 4)) (by
    simp only [Fintype.sum_bool, Bool.cond_true, Bool.cond_false]
    rw [ENNReal.div_add_div_same]
    norm_num
    exact ENNReal.div_self (by norm_num) (by finiteness))

private theorem biased_atom_le (b : Bool) : (biased b).toReal ≤ 3 / 4 := by
  cases b <;> norm_num [biased]

/-! ### The uniform-cardinality loss does not apply to a biased challenge -/

theorem biased_once :
    (Rewinding.once (PMF.pure ()) (fun _ => biased) (fun _ _ => PMF.pure ())
      (fun _ _ _ => true) true).toReal = 1 := by
  simp [Rewinding.once]

theorem biased_twice :
    (Rewinding.twice (PMF.pure ()) (fun _ => biased) (fun _ _ => PMF.pure ())
      (fun _ _ _ => true) true).toReal = 3 / 8 := by
  norm_num [Rewinding.twice, biased, PMF.bind_apply, tsum_bool]
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
  norm_num [ENNReal.toReal_mul]

/-- The old cardinality loss would predict `1 / 2`, exceeding the actual `3 / 8`. -/
example :
    (Rewinding.twice (PMF.pure ()) (fun _ => biased) (fun _ _ => PMF.pure ())
      (fun _ _ _ => true) true).toReal < (1 - 1 / Fintype.card Bool : ℝ) := by
  rw [biased_twice]
  norm_num

/-- The maximum-atom theorem applies and gives the valid lower bound `1 / 4`. -/
example :
    (1 / 4 : ℝ) ≤
      (Rewinding.twice (PMF.pure ()) (fun _ => biased) (fun _ _ => PMF.pure ())
        (fun _ _ _ => true) true).toReal := by
  have h := Rewinding.sq_sub_mul_le_twice (PMF.pure ()) (fun _ => biased)
    (fun _ _ => PMF.pure ()) (fun _ _ _ => true) (κ := 3 / 4)
    (fun _ _ => biased_atom_le)
  rw [biased_once] at h
  norm_num at h ⊢
  exact h

/-! ### The maximum-atom loss is sharp -/

theorem heavy_once :
    (Rewinding.once (PMF.pure ()) (fun _ => biased) (fun _ _ => PMF.pure ())
      (fun _ b _ => b) true).toReal = 3 / 4 := by
  norm_num [Rewinding.once, biased, PMF.bind_apply, tsum_bool]

theorem heavy_twice :
    (Rewinding.twice (PMF.pure ()) (fun _ => biased) (fun _ _ => PMF.pure ())
      (fun _ b _ => b) true).toReal = 0 := by
  norm_num [Rewinding.twice, biased, PMF.bind_apply, tsum_bool]

/-- Acceptance only at the heavy atom attains `δ = ε² - κ ε = 0`. -/
example :
    (Rewinding.once (PMF.pure ()) (fun _ => biased) (fun _ _ => PMF.pure ())
      (fun _ b _ => b) true).toReal ^ 2 -
        (3 / 4 : ℝ) *
          (Rewinding.once (PMF.pure ()) (fun _ => biased) (fun _ _ => PMF.pure ())
            (fun _ b _ => b) true).toReal =
      (Rewinding.twice (PMF.pure ()) (fun _ => biased) (fun _ _ => PMF.pure ())
        (fun _ b _ => b) true).toReal := by
  rw [heavy_once, heavy_twice]
  norm_num

/-- The inverse bound also attains equality on the heavy-atom strategy. -/
example :
    (Rewinding.once (PMF.pure ()) (fun _ => biased) (fun _ _ => PMF.pure ())
      (fun _ b _ => b) true).toReal ≤
        3 / 4 + Real.sqrt
          ((Rewinding.twice (PMF.pure ()) (fun _ => biased) (fun _ _ => PMF.pure ())
            (fun _ b _ => b) true).toReal) :=
  Rewinding.le_add_sqrt_twice (PMF.pure ()) (fun _ => biased)
    (fun _ _ => PMF.pure ()) (fun _ b _ => b) (fun _ _ => biased_atom_le)

/-! ### Rewinding draws fresh second-stage coins -/

/-- A fair independent response bit is accepted with probability `1 / 2`. -/
example :
    (Rewinding.once (PMF.pure ()) (fun _ => PMF.uniformOfFintype Bool)
      (fun _ _ => PMF.uniformOfFintype Bool) (fun _ _ answer => answer) true).toReal =
        1 / 2 := by
  norm_num [Rewinding.once, PMF.bind_apply, tsum_bool]

/-- Two fresh response bits and distinct fair challenges succeed with probability `1 / 8`.
Reusing the first response bit would instead give `1 / 4`. -/
example :
    (Rewinding.twice (PMF.pure ()) (fun _ => PMF.uniformOfFintype Bool)
      (fun _ _ => PMF.uniformOfFintype Bool) (fun _ _ answer => answer) true).toReal =
        1 / 8 := by
  norm_num [Rewinding.twice, PMF.bind_apply, tsum_bool]
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
  norm_num [ENNReal.toReal_mul]

/-! ### Conditional laws, rather than marginal laws, control rewinding -/

/-- A challenge equal to a uniform saved bit has a uniform marginal. -/
example :
    (do
      let state ← PMF.uniformOfFintype Bool
      pure state) = PMF.uniformOfFintype Bool := by
  simp

theorem saved_state_once :
    (Rewinding.once (PMF.uniformOfFintype Bool) (fun state => PMF.pure state)
      (fun _ _ => PMF.pure ()) (fun _ _ _ => true) true).toReal = 1 := by
  simp [Rewinding.once]

theorem saved_state_twice :
    (Rewinding.twice (PMF.uniformOfFintype Bool) (fun state => PMF.pure state)
      (fun _ _ => PMF.pure ()) (fun _ _ _ => true) true).toReal = 0 := by
  simp [Rewinding.twice]

/-- The conditional maximum atom is one: reusing the state forces equal challenges. -/
example :
    (Rewinding.once (PMF.uniformOfFintype Bool) (fun state => PMF.pure state)
      (fun _ _ => PMF.pure ()) (fun _ _ _ => true) true).toReal ^ 2 -
        (Rewinding.once (PMF.uniformOfFintype Bool) (fun state => PMF.pure state)
          (fun _ _ => PMF.pure ()) (fun _ _ _ => true) true).toReal ≤
      (Rewinding.twice (PMF.uniformOfFintype Bool) (fun state => PMF.pure state)
        (fun _ _ => PMF.pure ()) (fun _ _ _ => true) true).toReal := by
  simpa only [one_mul] using
    Rewinding.sq_sub_mul_le_twice (PMF.uniformOfFintype Bool) (fun state => PMF.pure state)
      (fun _ _ => PMF.pure ()) (fun _ _ _ => true) (κ := 1) (by
        intro state _ challenge
        cases state <;> cases challenge <;> norm_num)

/-! ### Unreachable states need no atom bound -/

/-- The first stage always returns `false`; the deterministic law at `true` is unreachable. -/
example :
    (Rewinding.once (PMF.pure false)
      (fun state => if state then PMF.pure true else biased)
      (fun _ _ => PMF.pure ()) (fun _ b _ => b) true).toReal ^ 2 -
        (3 / 4 : ℝ) *
          (Rewinding.once (PMF.pure false)
            (fun state => if state then PMF.pure true else biased)
            (fun _ _ => PMF.pure ()) (fun _ b _ => b) true).toReal ≤
      (Rewinding.twice (PMF.pure false)
        (fun state => if state then PMF.pure true else biased)
        (fun _ _ => PMF.pure ()) (fun _ b _ => b) true).toReal := by
  apply Rewinding.sq_sub_mul_le_twice
  intro state hstate challenge
  have hstate' : state = false := (PMF.mem_support_pure_iff _ _).mp hstate
  subst state
  exact biased_atom_le challenge

end CslibFrontierTests.Crypto.Rewinding

/-!
## Tests for the tree-signature PRF coin hybrid

Behavioral checks for `CslibFrontier.Crypto.Computational.TreeSignature.CoinHybrid`:

1. `coinParam` and `coinParamInv` on a non-monotone budget (`oscBudget 0 = 5`, `oscBudget 1 = 2`),
   verifying exact parameter recovery even when `coinParam oscBudget 1 < coinParam oscBudget 0`,
   and rejection (`pure false`) by `treeCoinAdversary` at parameters outside `Set.range N`.
2. A coin-consuming toy indexed scheme `seededToy` (`keyGenBudget _ = 2`, `signBudget _ _ _ = 1`)
   whose keys equal their 2-bit seed (`pk = sk`):
   - `cheatForger` recovers `rootPk = rootSk` at depth `1` and forges on `0^n` with zero queries,
     achieving exact success probability `1` in `coinRealGame` at every parameter `n`, while
     scoring `0` in `coinIdealGame` at out-of-range PRF parameter `M = 5`.
   - `replayForger` queries `0^n` and replays the returned signature on `0^n`, achieving exact
     success probability `0` because `!queried.contains msg` rejects queried messages.
   - `exists_negligible_treeGame_coinParam_le` instantiates end-to-end on `seededToy`.
-/

namespace CslibFrontierTests.Crypto.TreeCoinHybrid

open Cslib Cslib.Crypto Cslib.Crypto.TreeSignature Cslib.Probability Turing.MultiTapeTM

/-! ### Non-monotone coin-budget parameter schedule -/

/-- A non-monotone budget (`oscBudget 0 = 5 > oscBudget 1 = 2`) exercising `coinParam` without
monotonicity. -/
def oscBudget : ℕ → ℕ
  | 0 => 5
  | 1 => 2
  | n + 2 => n

theorem computableInPolyTime_oscBudget : ComputableInPolyTime oscBudget encUnary encUnary := by
  have heq : oscBudget = fun n => if n == 0 then 5 else if n == 1 then 2 else n - 2 := by
    funext n
    rcases n with _ | _ | n <;> rfl
  rw [heq]
  polytime

-- Even though `coinParam oscBudget 1 < coinParam oscBudget 0`, `coinParamInv` recovers both.
example : coinParam oscBudget 0 = 36 := by decide
example : coinParam oscBudget 1 = 10 := by decide
example : coinParamInv oscBudget 36 = 0 := by decide
example : coinParamInv oscBudget 10 = 1 := by decide
example : oscBudget 0 < coinParam oscBudget 0 ∧ oscBudget 1 < coinParam oscBudget 1 := by decide
-- `M = 5` is outside `Set.range (coinParam oscBudget)`:
-- `coinParam oscBudget (coinParamInv _ 5) ≠ 5`.
example : coinParam oscBudget (coinParamInv oscBudget 5) ≠ 5 := by decide

/-! ### A coin-consuming toy indexed signature scheme -/

private def padCoins (k : ℕ) (coins : List Bool) : List Bool :=
  (coins ++ List.replicate k false).take k

private theorem length_padCoins (k : ℕ) (coins : List Bool) : (padCoins k coins).length = k := by
  simp only [padCoins, List.length_take, List.length_append, List.length_replicate]
  omega

private theorem map_uniformList_padCoins {k length : ℕ} (h : k ≤ length) :
    (BitString.uniformList length).map (padCoins k) = BitString.uniformList k := by
  have hcongr : (BitString.uniformList length).map (padCoins k) =
      (BitString.uniformList length).map (List.take k) := by
    simp only [PMF.map]
    refine PMF.bind_congr_on_support _ _ _ fun coins hcoins => ?_
    have hlen := BitString.length_of_mem_support_uniformList hcoins
    simp only [Function.comp_apply, padCoins, List.take_append_of_le_length (hlen ▸ h)]
  rw [hcongr, BitString.uniformList_take h]

private def sigEnc :=
  encProd encBits (encProd encUnary (encProd encBits encBits))

private def sigDec : Decoder sigEnc :=
  Decoder.bits.pair (Decoder.unary.pair (Decoder.bits.pair Decoder.bits))

/-- A toy indexed scheme whose keys consume 2 coin bits (`pk = sk`) and whose signatures consume
1 coin bit. -/
noncomputable def seededToy : IndexedSignatureScheme where
  capacity _ := 2
  keyGen _ := do
    let c ← BitString.sampleList 2
    return (c, c)
  sign sk u msg := do
    let r ← BitString.sampleList 1
    return sigEnc (sk, u, msg, r)
  verify pk u msg sig :=
    let decoded := sigDec.decode sig
    (decoded.1 == pk) && (decoded.2.1 == u) && (decoded.2.2.1 == msg)
  capacity_polyTime := ComputableInPolyTime.const 2
  keyGen_ppt := by
    have hsample := (ComputableInPolyTime.const (encIn := encUnary) 2).sampleList
    have hid := ComputableInPolyTime.id' (encIn := encBits)
    simpa only [bind_pure_comp] using hsample.map (hid.prod hid)
  sign_ppt := by
    have hcoin := (ComputableInPolyTime.const (encIn := encIndexedSignInput) 1).sampleList
    have hp := ComputableInPolyTime.id' (encIn := encProd encIndexedSignInput encBits)
    have hpost : ComputableInPolyTime
        (fun p : (List Bool × ℕ × List Bool) × List Bool =>
          sigEnc (p.1.1, p.1.2.1, p.1.2.2, p.2))
        (encProd encIndexedSignInput encBits) encBits :=
      (hp.fst'.fst'.prod (hp.fst'.snd'.fst'.prod
        (hp.fst'.snd'.snd'.prod hp.snd'))).encoding_comp
    simpa only [bind_pure_comp] using
      hcoin.map_with (f := fun input coins => sigEnc
        (input.1, input.2.1, input.2.2, coins)) hpost
  verify_polyTime := by
    have hp := ComputableInPolyTime.id'
      (encIn := encProd encBits encIndexedSignedMessage)
    have hdec := sigDec.computableInPolyTime.comp hp.snd'.snd'.snd'
    exact ((hdec.fst'.beq hp.fst').bool_and' (hdec.snd'.fst'.beq hp.snd'.fst')).bool_and'
      (hdec.snd'.snd'.fst'.beq hp.snd'.snd'.fst')
  verify_sign _ keys hkeys _ _ msg sig hsig := by
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, BitString.eval_sampleList,
      PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hkeys hsig
    obtain ⟨c, _, rfl⟩ := hkeys
    obtain ⟨r, _, rfl⟩ := hsig
    simp [sigDec.decode_enc]

/-- Concrete seeded algorithms of `seededToy` consuming 2 key bits and 1 signing bit. -/
noncomputable def seededToySeeded : seededToy.Seeded where
  keyGenWith _ coins := (padCoins 2 coins, padCoins 2 coins)
  keyGenBudget _ := 2
  signWith sk u msg coins := sigEnc (sk, u, msg, padCoins 1 coins)
  signBudget _ _ _ := 1
  keyGenWith_polyTime := by
    unfold padCoins
    polytime
  keyGenBudget_polyTime := ComputableInPolyTime.const 2
  keyGenWith_mem_support _ coins := by
    simp only [seededToy, ProbComp.eval_bind, ProbComp.eval_pure, BitString.eval_sampleList,
      PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
    exact ⟨padCoins 2 coins, BitString.mem_support_uniformList_iff.mpr (length_padCoins 2 coins),
      rfl⟩
  eval_keyGen _ length h := by
    simp only [seededToy, ProbComp.eval_bind, ProbComp.eval_pure, BitString.eval_sampleList]
    rw [← map_uniformList_padCoins h, PMF.bind_map]
    rfl
  signWith_polyTime := by
    unfold sigEnc padCoins
    polytime
  signBudget_polyTime := ComputableInPolyTime.const 1
  signWith_mem_support sk u msg coins := by
    simp only [seededToy, ProbComp.eval_bind, ProbComp.eval_pure, BitString.eval_sampleList,
      PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
    exact ⟨padCoins 1 coins, BitString.mem_support_uniformList_iff.mpr (length_padCoins 1 coins),
      rfl⟩
  eval_sign sk u msg length h := by
    simp only [seededToy, ProbComp.eval_bind, ProbComp.eval_pure, BitString.eval_sampleList]
    rw [← map_uniformList_padCoins h, PMF.bind_map]
    rfl

/-! ### Concrete coin-dependent node keys and deterministic oracle simulation -/

def maskFamily (key query : List Bool) : List Bool := List.zipWith xor key query

-- Derived root keys under distinct PRF secrets differ because `seededToy` consumes the coin bits.
example :
    nodeKey seededToy seededToySeeded (prfCoins maskFamily) 2 [false, false, false, false] [] ≠
      nodeKey seededToy seededToySeeded (prfCoins maskFamily) 2 [true, true, false, false] [] := by
  decide +kernel

/-! ### Zero-query forger (probability 1) vs. out-of-range parameter (probability 0) -/

/-- Because `seededToy` publishes `pk = sk`, at depth `1` a zero-query forger extracts `rootPk`
and signs `0^n` at leaf `[false]` directly. -/
def cheatForger : Forger := fun n pk =>
  let rootPk := (keyDecoder.decode pk).2
  let msg := List.replicate n false
  pure (msg, encodeSignature [false] [] (sigEnc (rootPk, 0, msg, [false])))

theorem isOraclePPT_cheatForger : IsOraclePPT (encProd encBits encBits) cheatForger := by
  refine IsOraclePPTOn.isOraclePPT ?_
  have hp := ComputableInPolyTime.id' (encIn := encProd encUnary encBits)
  have hroot := (keyDecoder.computableInPolyTime.comp hp.snd').snd'
  have hmsg := (ComputableInPolyTime.bitsReplicate false).comp hp.fst'
  have hlast := (hroot.prod ((ComputableInPolyTime.const (encOut := encUnary) 0).prod
    (hmsg.prod (ComputableInPolyTime.const (encOut := encBits) [false])))).encoding_comp
  have hcerts := ComputableInPolyTime.const
    (encIn := encProd encUnary encBits) (encOut := encList (encProd encBits encBits))
    ([] : List (List Bool × List Bool))
  have hsig := ((ComputableInPolyTime.const (encOut := encBits) [false]).prod
    (hcerts.prod hlast)).encoding_comp
  exact (hmsg.prod hsig).isOraclePPTOn

-- At `M = 5` (outside `Set.range (coinParam oscBudget)`), `treeCoinAdversary` outputs `false`
-- with success probability `0`.
example : Game.succProbability (ProbComp.eval
    (coinIdealGame (treeCoinAdversary seededToy seededToySeeded (fun _ => 1)
      (coinParam oscBudget) (coinParamInv oscBudget) cheatForger) 5)) = 0 := by
  have h5 : coinParam oscBudget (coinParamInv oscBudget 5) ≠ 5 := by decide
  simp [coinIdealGame, ProbOracleComp.run, treeCoinAdversary, h5, Game.succProbability]

-- At every `N n = coinParam oscBudget n`, `cheatForger` wins `coinRealGame` with exact
-- probability `1`.
example (n : ℕ) : Game.succProbability (ProbComp.eval
    (coinRealGame maskFamily (treeCoinAdversary seededToy seededToySeeded (fun _ => 1)
      (coinParam oscBudget) (coinParamInv oscBudget) cheatForger)
      (coinParam oscBudget n))) = 1 := by
  rw [eval_coinRealGame_treeCoinAdversary maskFamily (coinParamInv_coinParam oscBudget)]
  have heval : ProbComp.eval (treeGame seededToy seededToySeeded (fun _ => 1) (coinParam oscBudget)
      (prfCoins maskFamily) cheatForger n) = PMF.pure true := by
    rw [eval_treeGame]
    refine (congrArg (PMF.bind _) (funext fun k => ?_)).trans (PMF.bind_const _ _)
    rw [treeGameWith, treeScheme, Forger.eval_eufCmaExperiment_restrict_toTyped]
    simp only [cheatForger, OracleComp.interpret_pure, StateT.run_pure,
      ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind, verify, encodeSignature,
      keyDecoder.decode_enc, signatureDecoder.decode_enc]
    simp [seededToy, sigDec.decode_enc]
  simp [heval, Game.succProbability]

/-! ### Replay rejection and end-to-end hybrid instantiation -/

/-- A 1-query forger that queries `0^n` and replays the returned signature prefix on `0^n`. -/
def replayForger : Forger := fun n _ => do
  let msg := List.replicate n false
  let sig ← List.take (2 * n + 20) <$> ProbOracleComp.query ((), msg)
  return (msg, sig)

theorem isOraclePPT_replayForger : IsOraclePPT (encProd encBits encBits) replayForger := by
  refine IsOraclePPTOn.isOraclePPT ?_
  unfold replayForger
  have hq := IsOraclePPTOn.query_take (input := encProd encUnary encBits) ()
    (request := fun p : ℕ × List Bool => List.replicate p.1 false)
    (limit := fun p => 2 * p.1 + 20) (by polytime) (by polytime)
  exact hq.bind_with
    (second := fun (p : ℕ × List Bool) (sig : List Bool) =>
      (pure (List.replicate p.1 false, sig) : FunctionOracleComp Unit (List Bool × List Bool)))
    ((ComputableInPolyTime.isOraclePPTOn (by polytime)))

-- Replaying the queried message `0^n` is rejected (`!queried.contains msg = false`), so the
-- success probability in `treeIdealGame` is `0`.
example (n : ℕ) : Game.succProbability (ProbComp.eval
    (treeIdealGame seededToy seededToySeeded (fun _ => 1) (coinParam oscBudget)
      replayForger n)) = 0 := by
  have hzero : (ProbComp.eval (treeIdealGame seededToy seededToySeeded (fun _ => 1)
      (coinParam oscBudget) replayForger n)) true = 0 := by
    rw [PMF.apply_eq_zero_iff]
    intro hb
    simp only [treeIdealGame, ProbComp.eval_bind, treeGameWith, treeScheme,
      Forger.eval_eufCmaExperiment_restrict_toTyped] at hb
    simp only [replayForger, OracleComp.interpret_bind,
      OracleComp.interpret_map, OracleComp.interpret_pure, ProbOracleComp.interpret_query,
      StateT.run_bind, StateT.run_map, StateT.run_pure] at hb
    simp only [StateT.run, SignatureScheme.signingOracleOn, List.length_replicate,
      beq_self_eq_true, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure,
      PMF.mem_support_bind_iff, PMF.mem_support_map_iff, PMF.mem_support_pure_iff] at hb
    obtain ⟨_, -, _, ⟨_, ⟨_, ⟨_, -, rfl⟩, rfl⟩, rfl⟩, htrue⟩ := hb
    simp at htrue
  simp [Game.succProbability, hzero]

-- End-to-end instantiation of the parameter-shifted PRF coin hybrid on `seededToy`.
example {F : List Bool → List Bool → List Bool} (hF : PseudorandomFunction F) :
    ∃ ε, Negligible ε ∧ ∀ n,
      Game.succProbability (ProbComp.eval
        (treeGame seededToy seededToySeeded (· + 1) (coinParam oscBudget) (prfCoins F)
          cheatForger n)) ≤
        Game.succProbability (ProbComp.eval
          (treeIdealGame seededToy seededToySeeded (· + 1) (coinParam oscBudget)
            cheatForger n)) + ε n :=
  exists_negligible_treeGame_coinParam_le seededToy seededToySeeded (· + 1) hF (by polytime)
    computableInPolyTime_oscBudget isOraclePPT_cheatForger

end CslibFrontierTests.Crypto.TreeCoinHybrid
