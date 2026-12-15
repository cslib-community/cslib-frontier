/-
Copyright (c) 2026 Karn Seth, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.Encryption.OFBMode
import CslibFrontier.Crypto.Computational.Encryption.OFBMode.Concrete
import CslibFrontier.Crypto.Computational.Encryption.OFBMode.Uniform
import CslibFrontier.Crypto.Primitives.BlockCipher.LengthPrependedCBCMAC
import CslibFrontier.Probability.BitString.List
import CslibFrontier.Probability.PMF.Uniform

/-!
# Tests for OFB Mode CPA Security and Length-Prepended CBC-MAC

Concrete evaluations and non-vacuity witnesses for OFB mode
(block-level and uniform word-level) and length-prepended CBC-MAC.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.OFBAndLengthCBCMAC
open Cslib Cslib.Probability Cslib.Crypto

/-! ### OFB queries, block costs, and word-level keystream -/

/-- A valid left-or-right query: two messages of two 8-bit blocks each. -/
private def ofbQueryLR : BlockModeQuery 8 := ([0, 1], [1, 1])

/-- A query whose two messages differ in length. -/
private def ofbQueryUnequal : BlockModeQuery 8 := ([0], [1, 1])

/-- A valid query encrypts the selected message and costs its number of blocks. -/
example : blockModeSelect 2 true ofbQueryLR = [1, 1] ∧
    blockModeSelect 2 false ofbQueryLR = [0, 1] ∧ blockModeBlocks 2 ofbQueryLR = 2 := by
  decide

/-- Messages of different lengths, or longer than the per-query limit, encrypt the empty message
and cost nothing. -/
example : blockModeSelect 2 true ofbQueryUnequal = [] ∧ blockModeBlocks 2 ofbQueryUnequal = 0 ∧
    blockModeSelect 1 false ofbQueryLR = [] ∧ blockModeBlocks 1 ofbQueryLR = 0 := by
  decide

/-- Toy XOR family on bit lists for checking `ofbWordKeystream`. -/
private def xorWordFamily (key query : List Bool) : List Bool := List.zipWith xor key query

/-- The chain from `[false, false]` under key `[true, false]` alternates between
`[true, false]` and `[false, false]`. -/
example : ofbWordKeystream xorWordFamily 2 [true, false] [false, false] 3 =
    [true, false, false, false, true, false] := by
  decide

/-! ### A concrete adversary for the OFB bounds -/

/-- A one-query adversary: it asks `ofbQueryLR` and outputs `true` when the first ciphertext
block is zero. -/
private def ofbOneQueryAdversary : BlockModeAdversary 8 := do
  let r ← ProbOracleComp.query (spec := BlockModeSpec 8) ofbQueryLR
  return decide (r.2.head? = some 0)

/-- The adversary asks for two blocks in total, with at most two blocks per query. -/
private theorem isCostBounded_ofbOneQueryAdversary :
    OracleComp.IsCostBounded (blockModeCost 2) ofbOneQueryAdversary 2 := by
  unfold ofbOneQueryAdversary ProbOracleComp.query
  exact OracleComp.IsCostBounded.mono
    (OracleComp.IsCostBounded.bind (OracleComp.IsCostBounded.query (Sum.inr ofbQueryLR)) fun _ =>
      OracleComp.IsCostBounded.pure _ 0)
    (by decide)

/-- The keyed function `F k x = k + x` on 8-bit blocks. -/
private def xorKeyed (k x : BitString 8) : BitString 8 := k + x

/-- With a uniform random function on 8-bit blocks, the adversary's view is within
`2 · (2 + 2) / 2 ^ 8 = 1 / 32` of the ideal experiment. -/
example :
    (Game.advantage
        (ProbComp.eval (PRF.idealExperiment (ofbReduction 2 false ofbOneQueryAdversary)))
        (ProbComp.eval (blockModeIdealExperiment 2 ofbOneQueryAdversary)) : ℝ) ≤ 1 / 32 :=
  (advantage_idealExperiment_ofbReduction_le 2 false isCostBounded_ofbOneQueryAdversary).trans_eq
    (by norm_num)

/-- OFB mode with a uniform random function on 8-bit blocks: the adversary's left-or-right
advantage is at most `2 · 2 · (2 + 2) / 2 ^ 8 = 1 / 16`. -/
example :
    (Game.advantage
        (ofbCpaGame (fun f : BitString 8 → BitString 8 => f) 2 false ofbOneQueryAdversary)
        (ofbCpaGame (fun f : BitString 8 → BitString 8 => f) 2 true ofbOneQueryAdversary) :
      ℝ) ≤ 1 / 16 :=
  (advantage_ofbCpaGame_randomFunction_le 2 isCostBounded_ofbOneQueryAdversary).trans_eq
    (by norm_num)

/-- OFB mode with the keyed function `xorKeyed`: the left-or-right advantage is at most the two
PRF advantages plus `1 / 16`. -/
example :
    (Game.advantage (ofbCpaGame xorKeyed 2 false ofbOneQueryAdversary)
        (ofbCpaGame xorKeyed 2 true ofbOneQueryAdversary) : ℝ) ≤
      PRF.advantage xorKeyed (ofbReduction 2 false ofbOneQueryAdversary) +
        PRF.advantage xorKeyed (ofbReduction 2 true ofbOneQueryAdversary) + 1 / 16 :=
  (advantage_ofbCpaGame_le xorKeyed 2 isCostBounded_ofbOneQueryAdversary).trans_eq
    (by norm_num)

/-! ### Length-prepended CBC-MAC -/

/-- The length encoding used below. -/
private def encode83 : Fin (3 + 1) → BitString 8 := blockCountBlock (by norm_num)

/-- The one-block message whose block is all ones. -/
private def lpMsgOne : LengthPrependedInput 8 3 := ⟨⟨1, by decide⟩, ![1]⟩

/-- The two-block message with blocks all ones, then all zeros. It extends `lpMsgOne`. -/
private def lpMsgTwo : LengthPrependedInput 8 3 := ⟨⟨2, by decide⟩, ![1, 0]⟩

/-- The empty message. -/
private def lpMsgEmpty : LengthPrependedInput 8 3 := ⟨⟨0, by decide⟩, ![]⟩

/-- Without length prepending, the block list of `lpMsgOne` is a prefix of that of `lpMsgTwo`,
so these inputs are not prefix-free for basic CBC-MAC. -/
example : lengthPrependedBlocks lpMsgOne <+: lengthPrependedBlocks lpMsgTwo :=
  ⟨[0], by decide⟩

/-- Length prepending puts the encoded block count in front of the message blocks. -/
example : cbcInputBlocks (prependLength encode83 lpMsgTwo) = [encode83 ⟨2, by decide⟩, 1, 0] := by
  rw [cbcInputBlocks_prependLength]
  rfl

/-- With length prepending, the input for `lpMsgOne` is no longer a prefix of the input for
`lpMsgTwo`. -/
example : ¬(cbcInputBlocks (prependLength encode83 lpMsgOne)).IsPrefix
    (cbcInputBlocks (prependLength encode83 lpMsgTwo)) :=
  not_isPrefix_prependLength (blockCountBlock_injective _) (by decide)

/-- Length-prepended CBC-MAC of `lpMsgTwo` chains the blocks `1, 0` from the image of the encoded
block count. -/
example (g : BitString 8 → BitString 8) :
    lengthPrependedCbcMac g encode83 lpMsgTwo = g (g (g (encode83 ⟨2, by decide⟩) + 1) + 0) := by
  rw [lengthPrependedCbcMac_eq]
  rfl

/-- An adaptive two-query distinguisher: it asks `lpMsgOne`, then asks `lpMsgTwo` if the tag is
zero and the empty message otherwise. -/
private def lpTree : OracleComp (LengthPrependedSpec 8 3) Bool := do
  let t ← OracleComp.query lpMsgOne
  if t = 0 then
    let t' ← OracleComp.query lpMsgTwo
    return decide (t' = 0)
  else
    let t' ← OracleComp.query lpMsgEmpty
    return decide (t' = t)

/-- The distinguisher makes at most two queries on every path. -/
private theorem isQueryBounded_lpTree : OracleComp.IsQueryBounded lpTree 2 := by
  refine .liftBind (n := 1) lpMsgOne _ fun t => ?_
  split
  · exact .liftBind (n := 0) lpMsgTwo _ fun _ => .pure _ 0
  · exact .liftBind (n := 0) lpMsgEmpty _ fun _ => .pure _ 0

/-- Non-vacuous instance of the length-prepended CBC-MAC uniform-random-function step (#6046): two
queries of at most three 8-bit blocks give `2 ^ 2 · (3 + 1) ^ 2 / (2 · 2 ^ 8) = 1 / 8`. -/
example :
    |lengthPrependedUniformFunctionSuccess encode83 (PMF.pure lpTree) -
        lengthPrependedIdealSuccess 8 3 (PMF.pure lpTree)| ≤ 1 / 8 :=
  (abs_lengthPrependedUniformFunctionSuccess_sub_lengthPrependedIdealSuccess_le 8 2 3
      (blockCountBlock_injective _) (PMF.pure lpTree) fun tree htree => by
        have hEq : tree = lpTree :=
          (PMF.mem_support_pure_iff _ _).1 ((PMF.mem_support_iff _ _).2 htree)
        subst hEq
        exact isQueryBounded_lpTree).trans_eq
    (by norm_num)

/-! ### Axiom audits for the choice-free combinatorial results -/

/-- info: 'Cslib.Crypto.length_blockModeSelect' depends on axioms: [propext] -/
#guard_msgs in
#print axioms length_blockModeSelect
/-- info: 'Cslib.Crypto.run_ofbChainQueries' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms run_ofbChainQueries

/-- Ordinary external `module` clients can unfold all four newly exposed definitions in
`OFBMode.Uniform` (`ofbWordEncrypt`, `ofbWordDecrypt`, `ofbKeystreamStep`, and
`ofbKeystreamQueries`) by `rfl`. -/
example (family : List Bool → List Bool → List Bool) (n blocks : ℕ)
    (state : List Bool × List Bool) (iv : List Bool) :
    ofbWordEncrypt family = ivStreamEncrypt (ofbWordKeystream family) ∧
    ofbWordDecrypt family = ivStreamDecrypt (ofbWordKeystream family) ∧
    ofbKeystreamStep n state =
      ((fun y => (y, state.2 ++ y)) <$>
        (List.take n <$> ProbOracleComp.query ((), state.1))) ∧
    ofbKeystreamQueries n iv blocks =
      (Prod.snd <$> OracleComp.iterate blocks (ofbKeystreamStep n) (iv, [])) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-! ### Concrete OFB bounds, sharpness witnesses, and word-level breaks -/

/-- At `n = 8`, `K = 2`, `ℓ = 2`, the block-level OFB collision bound is `1 / 16 < 1`, so
`ofbOneQueryAdversary` has random-function CPA advantage strictly below `1`. -/
example :
    Game.advantage
        (ofbCpaGame (fun f : BitString 8 → BitString 8 => f) 2 false ofbOneQueryAdversary)
        (ofbCpaGame (fun f : BitString 8 → BitString 8 => f) 2 true ofbOneQueryAdversary) < 1 :=
  (ofbCpaGame_randomFunction_advantage_le 2 isCostBounded_ofbOneQueryAdversary).trans_lt (by
    unfold ofbBlockCollisionError
    exact (div_lt_one (by exact_mod_cast (by decide : 0 < 2 ^ 8))).mpr
      (by exact_mod_cast (by decide : 2 * (2 * (2 + 2)) < 2 ^ 8)))

/-- Any fixed `8`-bit block function `g` is broken with exact advantage `1` in `1`-query OFB mode,
forcing summed PRF advantage at least `1 - 1 / 64 = 63 / 64`. -/
example (g : BitString 8 → BitString 8) :
    Game.advantage (ofbCpaGame (fun _ : Unit => g) 1 false (ofbKnownFunctionAdversary g))
        (ofbCpaGame (fun _ : Unit => g) 1 true (ofbKnownFunctionAdversary g)) = 1 ∧
      63 / 64 ≤
        PRF.advantage (fun _ : Unit => g)
            (ofbReduction 1 false (ofbKnownFunctionAdversary g)) +
          PRF.advantage (fun _ : Unit => g)
            (ofbReduction 1 true (ofbKnownFunctionAdversary g)) := by
  refine ⟨advantage_ofbCpaGame_knownFunction_eq_one (by decide) (by decide) g, ?_⟩
  have hge := prf_advantage_knownFunction_ge (by decide : 1 ≤ 8) (by decide : 1 ≤ 1) g
  have hcol : ofbBlockCollisionError 8 1 1 = (1 : NNReal) / 64 := by
    apply NNReal.coe_inj.mp
    dsimp only [ofbBlockCollisionError]
    push_cast
    norm_num
  have herr : (1 : NNReal) - ofbBlockCollisionError 8 1 1 = 63 / 64 := by
    rw [hcol]
    apply NNReal.coe_inj.mp
    rw [NNReal.coe_sub (NNReal.coe_le_coe.mp (by push_cast; norm_num))]
    push_cast
    norm_num
  simpa only [herr] using hge

/-- Against a truly uniform random function on `8`-bit blocks, the `2`-block fixed-point
distinguisher achieves exact advantage `1 / 256` (`isCostBounded_ofbFixedPointAdversary`). -/
example :
    OracleComp.IsCostBounded (blockModeCost 2) (ofbFixedPointAdversary 8) 2 ∧
      Game.advantage
          (ofbCpaGame (fun f : BitString 8 → BitString 8 => f) 2 false (ofbFixedPointAdversary 8))
          (ofbCpaGame (fun f : BitString 8 → BitString 8 => f) 2 true (ofbFixedPointAdversary 8)) =
        1 / 256 := by
  refine ⟨isCostBounded_ofbFixedPointAdversary (by decide), ?_⟩
  rw [advantage_ofbCpaGame_randomFunction_fixedPoint_eq (by decide) (by decide)]
  norm_num

private theorem interpret_zero_prfOracle {α : Type}
    (o₁ o₂ : Unit × List Bool → PMF (List Bool)) (prog : FunctionOracleComp Unit α)
    {r : ℕ} (hr : r = 0) (hc : prog.IsQueryBounded r) :
    OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle o₁) prog =
      OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle o₂) prog := by
  induction hc with
  | pure _ _ => rfl
  | liftBind q _ m _ ih =>
    cases q with
    | inl k =>
      simp only [OracleComp.interpret_bind, OracleComp.interpret_query, PMF.monad_bind_eq_bind]
      exact congrArg (PMF.bind _) (funext fun b =>
        ih b (by simp only [Sum.elim_inl, add_zero] at hr; exact hr))
    | inr _ =>
      simp only [Sum.elim_inr] at hr
      omega

private theorem uniformList_map_eval_table (n : ℕ) (x : BitString n) :
    (PMF.uniformOfFintype (BitString n → BitString n)).map (fun table => List.ofFn (table x)) =
      BitString.uniformList n := by
  have hcoord :
      (PMF.uniformOfFintype (BitString n → BitString n)).map (fun table => table x) =
        PMF.uniformOfFintype (BitString n) :=
    Cslib.Probability.PMF.uniformOfFintype_pi_map_eval (π := fun _ => BitString n) x
  change ((PMF.uniformOfFintype (BitString n → BitString n)).map
    (List.ofFn ∘ fun table => table x)) = _
  rw [← PMF.map_comp, hcoord, BitString.uniformList]

private theorem eval_prfReal_ofbXor_eq_ideal (n : ℕ) {α : Type}
    (prog : FunctionOracleComp Unit α) {r : ℕ} (hr : r ≤ 1) (hc : prog.IsQueryBounded r) :
    (BitString.uniformList n).bind (fun key =>
      OracleComp.interpret
        (OracleComp.sumHandler ProbComp.unifOracle
          (fun req => PMF.pure (prfOracle ofbXorWordFamily n key req.2))) prog) =
      (PMF.uniformOfFintype (BitString n → BitString n)).bind (fun table =>
        OracleComp.interpret
          (OracleComp.sumHandler ProbComp.unifOracle
            (fun req => PMF.pure (randomFunctionOracle n table req.2))) prog) := by
  induction hc with
  | pure a _ => simp [PMF.monad_pure_eq_pure, PMF.bind_const]
  | liftBind q cont m hcont ih =>
    cases q with
    | inl k =>
      simp only [OracleComp.interpret_bind, OracleComp.interpret_query, OracleComp.sumHandler,
        PMF.monad_bind_eq_bind]
      rw [PMF.bind_comm, PMF.bind_comm (PMF.uniformOfFintype (BitString n → BitString n))]
      exact congrArg (PMF.bind _) (funext fun b =>
        ih b (by simp only [Sum.elim_inl, add_zero] at hr; exact hr))
    | inr req =>
      rcases req with ⟨⟨⟩, query⟩
      have hm0 : m = 0 := by simp only [Sum.elim_inr] at hr; omega
      let dummy : Unit × List Bool → PMF (List Bool) := fun _ => PMF.pure []
      simp only [OracleComp.interpret_bind, OracleComp.interpret_query, OracleComp.sumHandler,
        PMF.monad_bind_eq_bind, PMF.pure_bind]
      have hlhs : ∀ key,
          OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle
            (fun req => PMF.pure (prfOracle ofbXorWordFamily n key req.2)))
            (cont (prfOracle ofbXorWordFamily n key query)) =
          OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle dummy)
            (cont (prfOracle ofbXorWordFamily n key query)) :=
        fun key => interpret_zero_prfOracle _ dummy _ hm0 (hcont _)
      have hrhs : ∀ table : BitString n → BitString n,
          OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle
            (fun req => PMF.pure (randomFunctionOracle n table req.2)))
            (cont (randomFunctionOracle n table query)) =
          OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle dummy)
            (cont (randomFunctionOracle n table query)) :=
        fun table => interpret_zero_prfOracle _ dummy _ hm0 (hcont _)
      simp_rw [hlhs, hrhs]
      by_cases hlen : query.length = n
      · simp only [prfOracle, randomFunctionOracle, hlen, ↓reduceIte, ofbXorWordFamily]
        have hx : (BitString.uniformList n).bind (fun key =>
            OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle dummy)
              (cont (List.zipWith xor key query))) =
            (BitString.uniformList n).bind (fun reply =>
              OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle dummy)
                (cont reply)) := by
          conv_rhs => rw [← hlen, ← BitString.uniformList_map_zipWith_xor query, hlen, PMF.bind_map]
          rfl
        rw [hx, ← uniformList_map_eval_table n (BitString.ofList n query), PMF.bind_map]
        rfl
      · simp only [prfOracle, randomFunctionOracle, hlen, ↓reduceIte, PMF.bind_const]

private theorem ofbXorWordFamily_withinQueries :
    Game.IndistinguishableWithin
      (fun a n => ProbComp.eval (prfRealGame id ofbXorWordFamily a n))
      (fun a n => ProbComp.eval (prfIdealGame id id a n))
      Game.WithinQueries (fun _ q => if q ≤ 1 then (0 : NNReal) else 1) := by
  intro n q adversary hq
  by_cases hq1 : q ≤ 1
  · simp only [hq1, ↓reduceIte]
    have heq : ProbComp.eval (prfRealGame id ofbXorWordFamily adversary n) =
        ProbComp.eval (prfIdealGame id id adversary n) := by
      simp only [prfRealGame, prfIdealGame, ProbComp.eval_bind, BitString.eval_sampleList,
        ProbComp.eval_uniform, ← ProbOracleComp.interpret_pure_eq_eval_run]
      exact eval_prfReal_ofbXor_eq_ideal n (adversary n []) hq1 hq
    rw [heq, Game.advantage_self]
  · simp only [hq1, ↓reduceIte]
    exact Game.advantage_le_one _ _

/-- Non-vacuity witness for `ofbWord_indistinguishableWithin_queries` without `Negligible`:
the `1`-query-perfect XOR mask `ofbXorWordFamily` yields concrete `OFBWithinQueries` CPA security
with advantage `≤ 1 / 64 < 1` at `(n, Q, B) = (8, 1, 1)` against `ofbWordSingleBlockAdversary`,
while both single- and two-block query bounds hold from `n = 0`. -/
example :
    OFBWithinQueries 0 (1, 1) ofbWordSingleBlockAdversary ∧
      Game.advantage
          (ProbComp.eval (symmetricCPAGameOn blockPairValid BitString.sampleList
            (ofbWordEncrypt ofbXorWordFamily) ofbWordSingleBlockAdversary false 8))
          (ProbComp.eval (symmetricCPAGameOn blockPairValid BitString.sampleList
            (ofbWordEncrypt ofbXorWordFamily) ofbWordSingleBlockAdversary true 8)) < 1 := by
  have hlen : ∀ key query : List Bool, query.length = key.length →
      (ofbXorWordFamily key query).length = key.length :=
    fun key query h => by simp [ofbXorWordFamily, h]
  have hind := ofbWord_indistinguishableWithin_queries hlen ofbXorWordFamily_withinQueries
  have hbound := hind 8 (1, 1) ofbWordSingleBlockAdversary
    (ofbWithinQueries_ofbWordSingleBlockAdversary 8)
  refine ⟨ofbWithinQueries_ofbWordSingleBlockAdversary 0, hbound.trans_lt ?_⟩
  simp only [Nat.mul_one, le_refl, ↓reduceIte, mul_zero, zero_add, ofbWordCollisionError]
  exact (div_lt_one (by exact_mod_cast (by decide : 0 < 2 ^ 8))).mpr
    (by exact_mod_cast (by decide : 2 * (1 * 1) * (1 * 1 + 1) < 2 ^ 8))

/-- Query-budget specialization for `ofbToPrfDistinguisher` on the word-level `2`-block attacker
at `n = 8`: at most `1 * 2 = 2` PRF queries. -/
example (bit : Bool) (aux : List Bool) :
    ((ofbToPrfDistinguisher ofbWordTwoBlockInvolutionAdversary bit) 8 aux).IsQueryBounded 2 := by
  have hw := ofbWithinQueries_ofbWordTwoBlockInvolutionAdversary 8
  exact isQueryBounded_ofbToPrfDistinguisher bit aux hw.1 (hw.2.mono fun _ h _ => h)

/-- Concrete `= 1` refutations for both `ofbConstZeroFamily` (`1` block) and `ofbXorWordFamily`
(`2`-block involution) against any `OFBWithinQueries` error surface strictly below `1` as well
as asymptotic `SymmetricINDCPAOn`. -/
example (ε : ℕ → ℕ × ℕ → NNReal) (h0 : ε 8 (1, 1) < 1) (h1 : ε 8 (1, 2) < 1) :
    (¬ Game.IndistinguishableWithin
        (fun adversary m => ProbComp.eval (symmetricCPAGameOn blockPairValid BitString.sampleList
          (ofbWordEncrypt ofbConstZeroFamily) adversary false m))
        (fun adversary m => ProbComp.eval (symmetricCPAGameOn blockPairValid BitString.sampleList
          (ofbWordEncrypt ofbConstZeroFamily) adversary true m))
        OFBWithinQueries ε) ∧
      (¬ SymmetricINDCPAOn blockPairValid BitString.sampleList
          (ofbWordEncrypt ofbConstZeroFamily)) ∧
      (¬ Game.IndistinguishableWithin
        (fun adversary m => ProbComp.eval (symmetricCPAGameOn blockPairValid BitString.sampleList
          (ofbWordEncrypt ofbXorWordFamily) adversary false m))
        (fun adversary m => ProbComp.eval (symmetricCPAGameOn blockPairValid BitString.sampleList
          (ofbWordEncrypt ofbXorWordFamily) adversary true m))
        OFBWithinQueries ε) ∧
      (¬ SymmetricINDCPAOn blockPairValid BitString.sampleList
          (ofbWordEncrypt ofbXorWordFamily)) :=
  ⟨not_ofbWord_indistinguishableWithin_constZero (by decide) h0,
    not_symmetricINDCPAOn_constZero,
    not_ofbWord_indistinguishableWithin_xorWordFamily (by decide) h1,
    not_symmetricINDCPAOn_xorWordFamily⟩

end CslibFrontierTests.Crypto.OFBAndLengthCBCMAC
