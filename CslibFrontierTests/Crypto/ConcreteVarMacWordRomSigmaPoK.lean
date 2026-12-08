/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.MAC.VariableLength.Concrete
import CslibFrontier.Crypto.Computational.Signature.WordRandomOracle.Concrete
import CslibFrontier.Crypto.Protocols.SigmaProtocol.ProofOfKnowledge.Concrete
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Probabilistic.PPT
import CslibFrontier.Crypto.Protocols.SigmaProtocol.Linear
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum.Prime

/-!
# Concrete instantiation and separation tests for VarMAC, WordROM, and Sigma PoK

Private standalone checks exercising concrete resource transfers, strict-PPT separation witnesses,
and sharp guessing lower bounds for:

1. `VariableLength.Concrete` (`fixed12MAC`, query expansion `q ↦ q * maxLen`, `1`- and `2`-query
   `WithinQueries` separations on `noIndexEncoder`, `noLengthEncoder`, `noIdentifierEncoder`).
2. `WordRandomOracle.Concrete` (`malleableScheme` with non-empty public key `[true, false]`,
   input-reading `pkPrefixTweak`, `0` EUF vs. `1` SUF, `Game.WithinAllQueries` & `¬ SUFCMA`).
3. `ProofOfKnowledge.Concrete` (witnessless `ZMod 2` Schnorr `0` at `y = 1`, exact extraction
   collapse `PMF.pure false`, and multiplicative `(1 - 1 / 2) / 2 = 1 / 4` sharpness refutation
   via `wordGuessingProver` where the additive `1 / 2 - 1 / 2 = 0` bound yields nothing).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcreteVarMacWordRomSigmaPoK

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.BlockwiseMAC
open Cslib.Crypto.Protocols Cslib.Crypto.Protocols.ROMSignature
open Cslib.Crypto.Protocols.SigmaProtocol
open Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### Section 1: Concrete VarMAC (`fixed12MAC`) query expansion and breaks -/

private noncomputable def fixed12MAC : MACScheme where
  msgLen _ := 12
  msgLen_polyTime := by realize_ppt
  keyGen _ := pure [true, false]
  sign sk msg := pure (sk ++ msg)
  verify sk msg tag := decide (tag = sk ++ msg)
  keyGen_ppt := by realize_ppt
  sign_ppt := by realize_ppt
  verify_polyTime := by realize_ppt
  verify_sign _ _ _ _ _ tag htag := by
    rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at htag
    simp [htag]

private theorem fixed12_fieldWidth (n : ℕ) : fieldWidth (fixed12MAC.msgLen n) = 3 := by
  simp [fixed12MAC, fieldWidth]

private example :
    BlockwiseMACForger.WithinQueries 0 (1, 6)
      (fixed12MAC.swapBlocksAdversary.toForger fun _ _ => 10) := by
  simpa [fixed12_fieldWidth] using withinQueries_swapBlocksAdversary fixed12MAC (fun _ _ => 10) 0

private example :
    BlockwiseMACForger.WithinQueries 0 (1, 6)
      (fixed12MAC.truncateAdversary.toForger fun _ _ => 10) := by
  simpa [fixed12_fieldWidth] using withinQueries_truncateAdversary fixed12MAC (fun _ _ => 10) 0

private example :
    BlockwiseMACForger.WithinQueries 0 (2, 6)
      (fixed12MAC.mixBlocksAdversary.toForger fun _ _ => 10) := by
  simpa [fixed12_fieldWidth] using withinQueries_mixBlocksAdversary fixed12MAC (fun _ _ => 10) 0

private example :
    Game.WithinQueries 0 6
      (fixed12MAC.blockwiseBoundedReduction fullEncoder (fun _ => 14)
        (fixed12MAC.swapBlocksAdversary.toForger fun _ _ => 10)) := by
  have hwithin :
      BlockwiseMACForger.WithinQueries 0 (1, 6)
        (fixed12MAC.swapBlocksAdversary.toForger fun _ _ => 10) := by
    simpa [fixed12_fieldWidth] using withinQueries_swapBlocksAdversary fixed12MAC (fun _ _ => 10) 0
  simpa using isQueryBounded_blockwiseBoundedReduction fixed12MAC (fun _ => 14) _ 0 1 6 hwithin

private example :
    Game.WithinQueries 0 12
      (fixed12MAC.blockwiseBoundedReduction fullEncoder (fun _ => 14)
        (fixed12MAC.mixBlocksAdversary.toForger fun _ _ => 10)) := by
  have hwithin :
      BlockwiseMACForger.WithinQueries 0 (2, 6)
        (fixed12MAC.mixBlocksAdversary.toForger fun _ _ => 10) := by
    simpa [fixed12_fieldWidth] using withinQueries_mixBlocksAdversary fixed12MAC (fun _ _ => 10) 0
  simpa using isQueryBounded_blockwiseBoundedReduction fixed12MAC (fun _ => 14) _ 0 2 6 hwithin

private example :
    ¬ Game.SuccWithin
      (fun (F : BlockwiseMACForger) n =>
        ProbComp.eval (fixed12MAC.blockwiseGame noIndexEncoder F.toAdversary n))
      BlockwiseMACForger.WithinQueries (fun _ _ => (3 : ℝ≥0) / 4) :=
  not_succWithin_blockwiseGame_noIndex fixed12MAC ⟨0, by decide, by norm_num⟩

private example :
    ¬ Game.SuccWithin
      (fun (F : BlockwiseMACForger) n =>
        ProbComp.eval (fixed12MAC.blockwiseGame noLengthEncoder F.toAdversary n))
      BlockwiseMACForger.WithinQueries (fun _ _ => (3 : ℝ≥0) / 4) :=
  not_succWithin_blockwiseGame_noLength fixed12MAC ⟨0, by decide, by norm_num⟩

private example :
    ¬ Game.SuccWithin
      (fun (F : BlockwiseMACForger) n =>
        ProbComp.eval (fixed12MAC.blockwiseGame noIdentifierEncoder F.toAdversary n))
      BlockwiseMACForger.WithinQueries (fun _ _ => (3 : ℝ≥0) / 4) :=
  not_succWithin_blockwiseGame_noIdentifier fixed12MAC ⟨0, by decide, by norm_num⟩

private example (M : MACScheme) {tagBound : ℕ → ℕ}
    (htag : ∀ n, ∀ sk ∈ (ProbComp.eval (M.keyGen n)).support,
      ∀ msg, msg.length = M.msgLen n →
        ∀ tag ∈ (ProbComp.eval (M.sign sk msg)).support, tag.length ≤ tagBound n)
    {ε : ℕ → ℕ → ℝ≥0}
    (hsuff : Game.SuccWithin (fun A n => ProbComp.eval (M.eufCmaGame A n)) Game.WithinQueries ε) :
    Game.SuccWithin
      (fun (F : BlockwiseMACForger) n =>
        ProbComp.eval (M.blockwiseGame fullEncoder F.toAdversary n))
      BlockwiseMACForger.WithinQueries
      (fun n r =>
        ε n (r.1 * r.2) +
          ((∑ i ∈ Finset.range r.1, i : ℕ) : ℝ≥0) / 2 ^ fieldWidth (M.msgLen n)) :=
  succWithin_blockwiseGame M htag hsuff

/-! ### Section 2: Concrete WordROM (`malleableScheme`) 1-query SUF/EUF separation -/

private def encUnitDigest : Unit ↪ List Bool where
  toFun _ := []
  inj' _ _ _ := rfl

private noncomputable def malleableScheme :
    ℕ → Scheme (List Bool) Unit (List Bool) (List Bool) (List Bool) Unit := fun _ =>
  { keyGen := PMF.pure ([true, false], ())
    SignCoins := Unit
    signCoins := fun _ _ => PMF.pure ()
    sign := fun _ msg _ => pure msg
    verify := fun pk msg sig => pure (decide (sig = msg ∨ sig = pk ++ msg)) }

private def pkPrefixTweak : ℕ → List Bool → List Bool → List Bool :=
  fun _ pk sig => pk ++ sig

private def msgConst : ℕ → List Bool := fun _ => [false]
private def replyCap : ℕ → ℕ := fun n => n + 1

private theorem replyCap_poly : ComputableInPolyTime replyCap encUnary encUnary := by
  unfold replyCap
  fun_prop

private theorem msgConst_poly : ComputableInPolyTime msgConst encUnary encBits := by
  unfold msgConst
  fun_prop

private theorem pkPrefixTweak_poly :
    ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => pkPrefixTweak p.1 p.2.1 p.2.2)
      (encProd encUnary (encProd encBits encBits)) encBits := by
  realize_ppt [pkPrefixTweak]

private theorem pkPrefixTweak_distinct_and_valid (n : ℕ) :
    ∀ keys ∈ (malleableScheme n).keyGen.support,
      ∀ sc ∈ ((malleableScheme n).signCoins keys.2 (msgConst n)).support,
      ∀ out ∈ ((OracleComp.interpret (ROMSignature.oracle Unit)
        ((malleableScheme n).sign keys.2 (msgConst n) sc)).run []).support,
      out.1.length ≤ replyCap n ∧
        pkPrefixTweak n keys.1 out.1 ≠ out.1 ∧
        ∀ ver ∈ ((OracleComp.interpret (ROMSignature.oracle Unit)
          ((malleableScheme n).verify keys.1 (msgConst n)
            (pkPrefixTweak n keys.1 out.1))).run out.2).support,
          ver.1 = true := by
  intro ⟨pk, sk⟩ hkeys sc hsc out hout
  simp only [malleableScheme, PMF.mem_support_pure_iff, Prod.mk.injEq] at hkeys
  rcases hkeys with ⟨rfl, _⟩
  cases sk
  cases sc
  clear hsc
  simp only [malleableScheme, OracleComp.interpret_pure, StateT.run_pure,
    PMF.monad_pure_eq_pure, PMF.mem_support_pure_iff] at hout
  subst hout
  refine ⟨by simp [msgConst, replyCap], by simp [pkPrefixTweak, msgConst], fun ver hver => ?_⟩
  simp only [malleableScheme, OracleComp.interpret_pure, StateT.run_pure,
    PMF.monad_pure_eq_pure, PMF.mem_support_pure_iff] at hver
  subst hver
  simp [pkPrefixTweak]

private example :
    Game.WithinAllQueries 0 1 (tweakForger replyCap msgConst pkPrefixTweak) :=
  withinAllQueries_tweakForger replyCap msgConst pkPrefixTweak 0

private example :
    IsOraclePPT (encProd encBits encBits) (tweakForger replyCap msgConst pkPrefixTweak) :=
  isOraclePPT_tweakForger replyCap_poly msgConst_poly pkPrefixTweak_poly

private example :
    wordEufCmaGame encUnitDigest (malleableScheme 0)
      (tweakForger replyCap msgConst pkPrefixTweak 0) = PMF.pure false :=
  wordEufCmaGame_tweakForger encUnitDigest (malleableScheme 0) replyCap msgConst pkPrefixTweak 0

private example :
    wordSufCmaGame encUnitDigest (malleableScheme 0)
      (tweakForger replyCap msgConst pkPrefixTweak 0) = PMF.pure true :=
  wordSufCmaGame_tweakForger_eq_one encUnitDigest (malleableScheme 0) replyCap msgConst
    pkPrefixTweak 0 (pkPrefixTweak_distinct_and_valid 0)

private example :
    ¬ Game.SuccWithin
      (fun forger n => wordSufCmaGame encUnitDigest (malleableScheme n) (forger n))
      Game.WithinAllQueries (fun _ _ => (3 : ℝ≥0) / 4) :=
  not_succWithin_wordSufCmaGame_of_malleable
    (withinAllQueries_tweakForger replyCap msgConst pkPrefixTweak 0)
    (pkPrefixTweak_distinct_and_valid 0) (by norm_num)

private example : ¬ SUFCMA (fun _ => encUnitDigest) malleableScheme :=
  not_sufCma_of_malleable (fun _ => encUnitDigest) malleableScheme replyCap msgConst pkPrefixTweak
    replyCap_poly msgConst_poly pkPrefixTweak_poly
    (Filter.Eventually.of_forall pkPrefixTweak_distinct_and_valid)

private example {Within : ℕ → ℕ →
    (ℕ → List Bool → WordOracleComp Bool (List Bool × List Bool)) → Prop}
    {ε : ℕ → ℕ → ℝ≥0}
    (hsuf : Game.SuccWithin
      (fun forger n => wordSufCmaGame encUnitDigest (malleableScheme n) (forger n)) Within ε) :
    Game.SuccWithin
      (fun forger n => wordEufCmaGame encUnitDigest (malleableScheme n) (forger n)) Within ε :=
  succWithin_wordEufCmaGame_of_wordSufCmaGame hsuf

/-! ### Section 3: Concrete Sigma PoK witnessless soundness & `1 / 4` guessing break -/

private instance : Fact (Nat.Prime 2) := ⟨by norm_num⟩

private abbrev zmod2Refl : ZMod 2 ↪ ZMod 2 := Function.Embedding.refl _

private def encZMod2 : ZMod 2 ↪ List Bool where
  toFun z := [decide (z = 1)]
  inj' a b h := by fin_cases a <;> fin_cases b <;> first | rfl | exact absurd h (by decide)

private def zmod2Enc :
    Encoding Unit (fun _ => ZMod 2) (fun _ => ZMod 2) (fun _ => ZMod 2) (fun _ => ZMod 2) where
  index := encFinEnum Unit
  statement _ := encZMod2
  commitment _ := encZMod2
  challenge _ := encZMod2
  response _ := encZMod2

private noncomputable def zmod2ZeroProto :
    Unit → SigmaProtocol (ZMod 2) (ZMod 2) (ZMod 2) (ZMod 2) (ZMod 2) :=
  fun _ => schnorr zmod2Refl (0 : ZMod 2)

private noncomputable def zmod2Sim :
    ∀ _ : Unit, ZMod 2 → ZMod 2 → PMF (ZMod 2 × ZMod 2) :=
  fun _ y c => PMF.pure (c * y, 0)

private theorem zmod2Sim_accepts (y c : ZMod 2)
    (tz : ZMod 2 × ZMod 2) (htz : tz ∈ (zmod2Sim () y c).support) :
    (zmod2ZeroProto ()).Accepts y tz.1 c tz.2 := by
  rw [zmod2Sim, PMF.mem_support_pure_iff] at htz
  subst htz
  simp only [zmod2ZeroProto, schnorr_accepts_iff, zmod2Refl, Function.Embedding.refl_apply,
    smul_zero]
  fin_cases y <;> fin_cases c <;> decide

private noncomputable def zmod2SampleChall : Unit → ProbComp (ZMod 2) := fun _ => do
  let bs ← BitString.sampleList 1
  return if bs == [true] then 1 else 0

private noncomputable def zmod2HalfWordSim :
    Unit × List Bool × List Bool → ProbComp (List Bool × List Bool) :=
  fun input => do
    let bs ← BitString.sampleList 1
    let tWord := if (input.2.1 == [true]) && (input.2.2 == [true]) then [true] else [false]
    return (if bs == [true] then tWord else [], [false])

private theorem eval_sampleList_one_bind_apply {α : Type} (f : List Bool → PMF α) (a : α) :
    ((ProbComp.eval (BitString.sampleList 1)).bind f) a =
      2⁻¹ * f [true] a + 2⁻¹ * f [false] a := by
  conv_lhs =>
    rw [BitString.eval_sampleList, show (1 : ℕ) = 0 + 1 from rfl,
      BitString.uniformList_succ, BitString.uniformList_zero]
  simp only [PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_apply, PMF.bind_apply,
    PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat, tsum_fintype, Fintype.sum_bool]

private theorem zmod2SampleChall_eval :
    ProbComp.eval (zmod2SampleChall ()) = PMF.uniformOfFintype (ZMod 2) := by
  ext c
  rw [zmod2SampleChall, ProbComp.eval_bind, eval_sampleList_one_bind_apply]
  simp only [ProbComp.eval_pure, PMF.pure_apply, PMF.uniformOfFintype_apply, ZMod.card,
    Nat.cast_ofNat]
  rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) c with rfl | rfl
  · simp [show (0 : ZMod 2) ≠ 1 by decide]
  · simp [show (1 : ZMod 2) ≠ 0 by decide]

private theorem zmod2SampleChall_ppt :
    IsPPTOn zmod2Enc.index encBits fun i => zmod2Enc.challenge i <$> zmod2SampleChall i := by
  have heq : (fun i => zmod2Enc.challenge i <$> zmod2SampleChall i) =
      (fun _ => do
        let bs ← BitString.sampleList 1
        pure (if bs == [true] then [true] else [false])) := by
    funext i
    simp only [zmod2SampleChall, zmod2Enc, map_bind]
    congr 1; funext bs
    by_cases h : bs == [true]
    · simp only [h, ↓reduceIte]; rw [map_pure]; rfl
    · simp only [h, Bool.false_eq_true, ↓reduceIte]; rw [map_pure]; rfl
  rw [heq]
  change IsPPTOn (encFinEnum Unit) encBits _
  realize_ppt

private theorem zmod2HalfWordSim_ppt :
    IsPPTOn (encSimulatorWordInput zmod2Enc.index) (encProd encBits encBits)
      zmod2HalfWordSim := by
  realize_ppt [zmod2HalfWordSim]

private theorem zmod2HalfWordSim_close :
    WordSimulatorRealizedBy zmod2Enc zmod2Sim zmod2HalfWordSim
      (fun _ => (2⁻¹ : ℝ≥0∞)) := by
  intro i y c E
  cases i
  have hideal :
      ((zmod2Sim () y c).map (Prod.map (zmod2Enc.commitment ()) (zmod2Enc.response ()))) =
        PMF.pure (encZMod2 (c * y), [false]) := by
    simp only [zmod2Sim, PMF.map, PMF.pure_bind, Function.comp_apply, Prod.map_apply, zmod2Enc]
    rw [show encZMod2 0 = [false] by decide]
  rw [hideal, PMF.toOuterMeasure_pure_apply]
  split_ifs with hmem
  · have hhalf : (2⁻¹ : ℝ≥0∞) ≤
        ProbComp.eval (zmod2HalfWordSim ((), zmod2Enc.statement () y, zmod2Enc.challenge () c))
          (encZMod2 (c * y), [false]) := by
      rw [zmod2HalfWordSim, ProbComp.eval_bind, eval_sampleList_one_bind_apply]
      have htarget :
          (if (zmod2Enc.statement () y == [true] && zmod2Enc.challenge () c == [true]) = true
            then [true] else [false]) = encZMod2 (c * y) := by
        fin_cases y <;> fin_cases c <;> decide
      simp only [ProbComp.eval_pure, htarget, BEq.rfl, ↓reduceIte, PMF.pure_apply, mul_one]
      exact le_add_of_le_of_nonneg le_rfl zero_le
    have hle :
        ProbComp.eval
            (zmod2HalfWordSim ((), zmod2Enc.statement () y, zmod2Enc.challenge () c))
            (encZMod2 (c * y), [false]) ≤
          (ProbComp.eval
            (zmod2HalfWordSim ((), zmod2Enc.statement () y,
              zmod2Enc.challenge () c))).toOuterMeasure E := by
      rw [← PMF.toOuterMeasure_apply_singleton]
      exact (ProbComp.eval
        (zmod2HalfWordSim ((), zmod2Enc.statement () y,
          zmod2Enc.challenge () c))).toOuterMeasure.mono (Set.singleton_subset_iff.mpr hmem)
    calc
      (1 : ℝ≥0∞) = 2⁻¹ + 2⁻¹ := ENNReal.inv_two_add_inv_two.symm
      _ ≤ _ := add_le_add (hhalf.trans hle) le_rfl
  · exact zero_le

private def zmod2ExtractWord :
    Unit × List Bool × List Bool × List Bool × List Bool × List Bool × List Bool → List Bool :=
  fun p =>
    if p.2.2.2.1 == p.2.2.2.2.2.1 then [false] else [decide (p.2.2.2.2.1 ≠ p.2.2.2.2.2.2)]

private theorem zmod2ExtractWord_realized :
    ExtractorRealizedBy zmod2Enc (fun _ => encZMod2) (fun _ => linearExtract zmod2Refl)
      zmod2ExtractWord := by
  have hZ2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  have hinv : ∀ x : ZMod 2, x⁻¹ = x := by
    intro x
    rcases hZ2 x with rfl | rfl <;> simp
  intro i y t c z c' z'
  cases i
  dsimp only [zmod2ExtractWord, zmod2Enc, encZMod2, linearExtract, zmod2Refl,
    Function.Embedding.coeFn_mk, Function.Embedding.refl_apply]
  rw [hinv, smul_eq_mul]
  decide +revert

private example :
    (wordGuessingProver zmod2Enc zmod2SampleChall zmod2HalfWordSim).IsPPT zmod2Enc.index :=
  isPPT_wordGuessingProver zmod2SampleChall_ppt zmod2HalfWordSim_ppt

private example :
    (1 - (1 : ℝ≥0) / 2) / Fintype.card (ZMod 2) ≤ Game.succProbability
      (wordAcceptanceGame zmod2ZeroProto zmod2Enc () 1
        (wordGuessingProver zmod2Enc zmod2SampleChall zmod2HalfWordSim) 0) :=
  one_sub_div_card_le_wordAcceptanceGame (P := zmod2ZeroProto) (enc := zmod2Enc) 1
    (fun _ _ tz htz => zmod2Sim_accepts 1 _ tz htz) zmod2HalfWordSim_close
    (errBound := (1 : ℝ≥0) / 2) (by rw [ENNReal.coe_div two_ne_zero]; simp) 0

private example :
    (1 - (1 : ℝ≥0) / 2) / Fintype.card (ZMod 2) ≤ Game.succProbability
      ((PMF.pure (1 : ZMod 2)).bind fun y =>
        wordAcceptanceGame zmod2ZeroProto zmod2Enc () y
          (wordGuessingProver zmod2Enc zmod2SampleChall zmod2HalfWordSim) 0) :=
  one_sub_div_card_le_bind_wordAcceptanceGame (P := zmod2ZeroProto) (enc := zmod2Enc)
    (PMF.pure 1) (fun y hy _ _ tz htz => by
      rw [PMF.mem_support_pure_iff] at hy; subst hy; exact zmod2Sim_accepts 1 _ tz htz)
    zmod2HalfWordSim_close (errBound := (1 : ℝ≥0) / 2)
    (by rw [ENNReal.coe_div two_ne_zero]; simp) 0

private example :
    ¬ Game.SuccWithin (wordAcceptanceGame zmod2ZeroProto zmod2Enc () 1)
      (fun _ (_ : ℕ) A => A.IsPPT zmod2Enc.index) (fun _ _ => (1 : ℝ≥0) / 8) := by
  have hsub : (1 : ℝ≥0) - 1 / 2 = 1 / 2 := by
    rw [← NNReal.coe_inj, NNReal.coe_sub (by norm_num)]
    norm_num
  refine not_wordAcceptanceGame_succWithin_lt_one_sub_div_card (P := zmod2ZeroProto)
    (enc := zmod2Enc) 1 (fun _ _ tz htz => zmod2Sim_accepts 1 _ tz htz) zmod2HalfWordSim_close
    (errBound := (1 : ℝ≥0) / 2) (by rw [ENNReal.coe_div two_ne_zero]; simp) (κ := 0) (r := 0)
    (isPPT_wordGuessingProver zmod2SampleChall_ppt zmod2HalfWordSim_ppt) ?_
  rw [hsub]
  norm_num

private example (E : Unit × List Bool → ProbComp (List Bool)) :
    extractionGame zmod2Enc (fun _ => encZMod2) (fun _ (x y : ZMod 2) => x • (0 : ZMod 2) = y)
      E () 1 = PMF.pure false :=
  extractionGame_eq_pure_false_of_not_exists zmod2Enc (fun _ => encZMod2) _ E () 1
    fun x hx => by simp at hx

private example :
    Game.SuccWithin (wordAcceptanceGame zmod2ZeroProto zmod2Enc () 1)
      (fun _ (_ : ℕ) A => A.IsPPT zmod2Enc.index) (fun _ _ => (Fintype.card (ZMod 2) : ℝ≥0)⁻¹) :=
  succWithin_wordAcceptanceGame_uniform_of_not_exists (P := zmod2ZeroProto) (enc := zmod2Enc)
    (fun _ => schnorr_specialSoundness) zmod2ExtractWord_realized zmod2SampleChall_eval
    (fun x hx => by simp at hx) _

end CslibFrontierTests.Crypto.ConcreteVarMacWordRomSigmaPoK
