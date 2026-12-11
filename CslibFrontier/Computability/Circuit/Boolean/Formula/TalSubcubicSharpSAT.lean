/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.Formula.AndreevLanguageAndWilliams
public import CslibFrontier.Computability.Circuit.Boolean.Formula.Restriction
public import CslibFrontier.Computability.Complexity.FineGrained
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
public import Mathlib.Data.Nat.NthRoot.Defs

import CslibFrontier.Computability.Circuit.Boolean.Formula.TalSubcubicSharpSAT.BatchEval
import CslibFrontier.Computability.Circuit.Boolean.Formula.TalSubcubicSharpSAT.PolyCompile
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTimePow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
import Mathlib.Tactic.Ring
/-!
# Tal (2015) subexponential `#FormulaSAT` and `Formula-CAPP` up to `L ≤ n ^ (3 - 16 / q)`

This module formalizes Tal's deterministic subexponential-savings exact `#SAT` algorithm for
subcubic-size De Morgan formulas (after Avishay Tal, *#SAT Algorithms from Shrinkage*, ECCC
TR15-114, 2015) on native multi-tape Turing machines (`Turing.MultiTapeTM.ComputableInO`),
bypassing both the `n ^ (25 / 16)` Paterson–Zwick barrier and the `n ^ 2`
constant-leaf decision-tree barrier all the way to `L ≤ n ^ (3 - 16 / q)` (`q ≥ 17`):

1. **Canonical prefix-token encoding (`Cslib.Circuits.Boolean.encDeMorganFormula`)**: reuses the
   canonical arity-prefixed Polish-prefix encoding from
   `CslibFrontier/Computability/Circuit/Boolean/Formula/AndreevLanguageAndWilliams.lean` and
   `CslibFrontier/Computability/Complexity/Problems/FormulaValue.lean` (`encSigma encUnary` over
   `Cslib.Complexity.encFormula`), translating in linear-blowup polynomial time to the internal
   NNF token stream so all headline statements are byte-compatible with the Williams `FormulaPoly`
   bridges.
2. **Exact small-subformula canonicalizer (`buildMinNnfTable`)**: dynamic programming by leaf size
   `ℓ = 0, …, 2 k` for `k = Θ(log n / log log n)` precomputes the exact leaf-minimal equivalent
   NNF formula for every achievable truth table on `2 k` local variables in deterministic `poly(n)`
   time.
3. **Computable macro-tree decomposition (`macroTreeDecomp`)**: splits any constant-free NNF
   formula into `K ≤ 3 L / k + 1` components of leaf size `≤ 2 k`, with every variable occurring
   at most `2 * deg(v)` times across components.
4. **Heavy-variable conditioning + exact integer conditional expectations + McDiarmid tail**:
   in each shrinkage round, conditioning on the `≤ n_cur / 10` heavy variables leaves every light
   variable with bounded multiplicity `≤ 10 L_cur / n_cur`; greedy conditional expectations on an
   exact integer martingale (`2 ^ a * P(dec) = P(in) + (2 ^ a - 1) * P(out)`) deterministically
   selects `J'` of exact size `n_next = n' / (2 * 2 ^ a)` matching Håstad's `Γ = 2 - 1 / (2 q)`
   expectation (`Cslib.Circuits.Formula.Hastad.expected_formulaSize_restrict_le`); McDiarmid's
   bounded-differences inequality (`BitString.card_filter_expect_add_le_le`) bounds the
   bad-assignment fraction by `≤ 2 ^ (-2 m)`.
5. **Streaming `MultiTapeTM` execution & radix-sort deduplication**: iterating
   `O(log n / log log n)` rounds via `streamFold_pair_list` and `ComputableInO.iterate` reduces
   every surviving good branch to leaf size `≤ M = ⌊n ^ (1 - 10 / q)⌋` on
   `m = (Nat.nthRoot q n) ^ 2` renamed variables; LSB radix sort + streaming run-length
   deduplication collapses the `≤ 2 ^ (n - m)` leaves to at most `(2 m + 4) ^ (2 M + 1)` distinct
   formulas, each counted once on `{0, 1} ^ m` in total time
   `O(2 ^ (n - Nat.nthRoot q n) * poly(|enc|))`.

## Main definitions

* `Cslib.Circuits.Boolean.subcubicFormulaGuard`, `Cslib.Circuits.Boolean.SubcubicFormulaSAT`:
  subcubic leaf-size promise `F.leafSize ^ q ≤ n ^ (3 * q - 16)` and guarded `FormulaSAT` language
  over canonical `Cslib.Circuits.Boolean.encDeMorganFormula`.

## Main results

* `Cslib.Circuits.Boolean.exists_subcubic_formulaSharpSAT_native`: native `MultiTapeTM`
  subexponential exact `#FormulaSAT` for `q ≥ 17` and `F.leafSize ^ q ≤ n ^ (3 * q - 16)`.
* `Cslib.Circuits.Boolean.decidableInTimeO_subcubicFormulaSAT`: `DecidableInTimeO` corollary for
  `SubcubicFormulaSAT q`.
* `Cslib.Circuits.Boolean.exists_subcubic_formulaCAPP_native`: zero-error deterministic rational
  `Formula-CAPP` corollary on `encRat`.

## References

* [S. Jukna, *Boolean Function Complexity: Advances and Frontiers*, Chapter 6][Jukna2012]
* [C. McDiarmid, *On the method of bounded differences*][McDiarmid1989]
* [W. Hoeffding, *Probability Inequalities for Sums of Bounded Random Variables*][Hoeffding1963]
* J. Håstad, *The Shrinkage Exponent of de Morgan Formulas is 2*, SIAM J. Comput. 27(1):48–64, 1998
* A. Tal, *#SAT Algorithms from Shrinkage*, ECCC Report TR15-114, 2015 (primary PDF not consulted;
  clean-room formalization of the subcubic `#FormulaSAT` algorithm via black-box Håstad shrinkage)
-/

public section

namespace Cslib.Circuits.Boolean

open Cslib.BitString Cslib.Circuits Cslib.Circuits.Formula Cslib.Circuits.Formula.Hastad
open Cslib.Complexity Turing.MultiTapeTM Finset Function
open scoped BigOperators

/-! ### Section 1: Internal Prefix-Token Representation & Subcubic Guard -/

open Cslib.Circuits.Boolean.TalSubcubicSharpSAT

/-- Subcubic leaf-size promise `F.leafSize ^ q ≤ n ^ (3 * q - 16)` (`L ≤ n ^ (3 - 16 / q)`). -/
@[expose] def subcubicFormulaGuard (q : ℕ) (x : Σ n, Formula signature n) : Prop :=
  x.2.leafSize ^ q ≤ x.1 ^ (3 * q - 16)

/-- Guarded satisfiability language for subcubic De Morgan formulas (`L ≤ n ^ (3 - 16 / q)`). -/
@[expose] def SubcubicFormulaSAT (q : ℕ) : Set (Σ n, Formula signature n) :=
  {x | subcubicFormulaGuard q x ∧ ∃ a : BitString x.1, x.2.eval interpretation a = true}

private theorem talGuardBool_eq (q : ℕ) (x : Σ n, Formula signature n) :
    talGuardBool q x = true ↔ subcubicFormulaGuard q x := by
  unfold talGuardBool subcubicFormulaGuard
  rw [formulaToksToNnf_eq, leafCountToks_nnfToTokens, leafSize_nnfOfDeMorgan, decide_eq_true_eq]

section FacadeRuntime

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

private local instance : Inhabited RoundState := ⟨⟨⟨0, []⟩, 0, 0, [], 0⟩⟩

/-- Native `MultiTapeTM` subexponential-savings time & space certificate for `talSharpSAT`. -/
private theorem computableInO_talSharpSAT {q C_nat N₀ : ℕ} (hq : 17 ≤ q) (hC1 : 1 ≤ C_nat)
    (hC : ∀ {n : ℕ} (G : DMFormula n),
      ∑ ρ : PartialAssignment (Fin n),
          rpWeight (1 / (2 ^ talA n : ℝ)) ρ * (Boolean.formulaSize (G.eval ∘ ρ.fill) : ℝ) ≤
        ((C_nat : ℝ) / 2 - 1 / 2) * (1 / (2 ^ talA n : ℝ)) ^ ((2 : ℝ) - 1 / (2 * q : ℝ)) *
          (G.leafSize : ℝ) + 3)
    (hN₀ : ∀ n ≥ N₀, TalParamsOK q C_nat n) :
    ∃ e : ℕ, ComputableInO (talSharpSAT q C_nat N₀) encTalFormula encNat
      (fun x => 2 ^ (x.1 - Nat.nthRoot q x.1) * ((encTalFormula x).length + 1) ^ e)
      (fun x => 2 ^ (x.1 - Nat.nthRoot q x.1) * ((encTalFormula x).length + 1) ^ e) := by
  let encX := encTalFormula
  have pt_initToks : ComputableInPolyTime
      (fun x : Σ n, Formula signature n =>
        simplifyNnfToks (formulaToksToNnf (deMorganTokens x.2)))
      encX encNnfToks :=
    (pt_simplifyNnfToks.comp (pt_formulaToksToNnf.comp pt_encDeMorgan_toks)).of_enc_eq fun _ =>
      congrArg encNnfToks (by simp only [Function.comp_apply])
  have pt_notGuard : ComputableInPolyTime (fun x => !(talGuardBool q x)) encX encBool :=
    bool_not.comp (pt_talGuardBool q)
  have pt_isSmall : ComputableInPolyTime (fun x : Σ n, Formula signature n => decide (x.1 < N₀))
      encX encBool :=
    unary_lt.comp (pt_encDeMorgan_n.prod (ComputableInPolyTime.const N₀))
  have pt_smallIn : ComputableInPolyTime
      (fun x : Σ n, Formula signature n =>
        (x.1, [⟨List.range x.1,
          simplifyNnfToks (formulaToksToNnf (deMorganTokens x.2)), 1⟩]))
      encX (encProd encNat (encList encWeightedNode)) :=
    (unary_to_binary.comp pt_encDeMorgan_n).prod
      ((encWeightedNode_mk_polyTime ((reencodeList range unary_to_binary).comp pt_encDeMorgan_n)
        pt_initToks (ComputableInPolyTime.const 1)).cons' (ComputableInPolyTime.const []))
  have pt_table : ComputableInPolyTime
      (fun x : Σ n, Formula signature n => buildMinNnfTable (2 * talK x.1) (x.1 + 64))
      encX (encList encMinNnfEntry) :=
    (pt_buildMinNnfTable_talK.comp pt_encDeMorgan_n).of_enc_eq fun _ =>
      congrArg (encList encMinNnfEntry) (by simp only [Function.comp_apply])
  have pt_l0 : ComputableInPolyTime
      (fun x : Σ n, Formula signature n =>
        leafCountToks (simplifyNnfToks (formulaToksToNnf (deMorganTokens x.2))))
      encX encUnary :=
    (pt_leafCountToks.comp pt_initToks).of_enc_eq fun _ =>
      congrArg encUnary (by simp only [Function.comp_apply])
  have pt_st0 : ComputableInPolyTime talInitState encX encRoundState :=
    encRoundState_mk_polyTime
      (encRoundEnv_mk_polyTime pt_encDeMorgan_n pt_table)
      pt_encDeMorgan_n pt_l0
      ((encFormulaNode_mk_polyTime ((reencodeList range unary_to_binary).comp pt_encDeMorgan_n)
        pt_initToks).cons' (ComputableInPolyTime.const []))
      (ComputableInPolyTime.const 0)
  have pt_Tmax : ComputableInPolyTime
      (fun x : Σ n, Formula signature n => Nat.log 2 (x.1 + 4)) encX encNat :=
    unary_to_binary.comp (unary_log_two.comp
      (unary_add.comp (pt_encDeMorgan_n.prod (ComputableInPolyTime.const 4))))
  have pt_m : ComputableInPolyTime (fun x : Σ n, Formula signature n => talM q x.1) encX encUnary :=
    ((pt_talM q (by omega)).comp pt_encDeMorgan_n).of_enc_eq fun _ =>
      congrArg encUnary (by simp only [Function.comp_apply])
  have pt_bKey : ComputableInPolyTime
      (fun x : Σ n, Formula signature n =>
        (2 * (leafCountToks (simplifyNnfToks (formulaToksToNnf (deMorganTokens x.2))) + 64) + 1) *
          (2 * (x.1.size + 11) + 1) + 2)
      encX encUnary := by
    have hsz : ComputableInPolyTime (fun x : Σ n, Formula signature n => x.1.size) encX encUnary :=
      binary_size.comp (unary_to_binary.comp pt_encDeMorgan_n)
    have ha : ComputableInPolyTime
        (fun x : Σ n, Formula signature n =>
          2 * (leafCountToks (simplifyNnfToks (formulaToksToNnf (deMorganTokens x.2))) + 64) + 1)
        encX encUnary :=
      unary_add.comp ((unary_mul.comp ((ComputableInPolyTime.const 2).prod
        (unary_add.comp (pt_l0.prod (ComputableInPolyTime.const 64))))).prod
        (ComputableInPolyTime.const 1))
    have hb : ComputableInPolyTime
        (fun x : Σ n, Formula signature n => 2 * (x.1.size + 11) + 1) encX encUnary :=
      unary_add.comp ((unary_mul.comp ((ComputableInPolyTime.const 2).prod
        (unary_add.comp (hsz.prod (ComputableInPolyTime.const 11))))).prod
        (ComputableInPolyTime.const 1))
    exact unary_add.comp ((unary_mul.comp (ha.prod hb)).prod (ComputableInPolyTime.const 2))
  have pt_finalPar : ComputableInPolyTime
      (fun x : Σ n, Formula signature n =>
        (talM q x.1,
         (2 * (leafCountToks (simplifyNnfToks (formulaToksToNnf (deMorganTokens x.2))) + 64) + 1) *
           (2 * (x.1.size + 11) + 1) + 2))
      encX (encProd encUnary encUnary) :=
    pt_m.prod pt_bKey
  obtain ⟨dG, io_notGuard⟩ := pt_notGuard.exists_computableInO_pow
  obtain ⟨dSm, io_isSmall⟩ := pt_isSmall.exists_computableInO_pow
  obtain ⟨dSmIn, io_smallIn⟩ := pt_smallIn.exists_computableInO_pow
  obtain ⟨cSmIn, dSmOut, hcSmIn⟩ := pt_smallIn.polyBounded_length.exists_le
  obtain ⟨dBF, io_bf⟩ := computableInO_bruteForceWeighted
  have co_small := io_bf.comp io_smallIn
  obtain ⟨dTmax, io_Tmax⟩ := pt_Tmax.exists_computableInO_pow
  obtain ⟨dSt0, io_st0⟩ := pt_st0.exists_computableInO_pow
  obtain ⟨cTab, dTab, hcTab⟩ := pt_table.polyBounded_length.exists_le
  obtain ⟨dSR, io_sr⟩ := computableInO_shrinkRound q C_nat (by omega)
  let Riter : (Σ n, Formula signature n) → ℕ := fun x =>
    rangeMax (fun k => talSrCost q C_nat dSR ((shrinkRound q C_nat)^[k] (talInitState x)))
      (Nat.log 2 (x.1 + 4))
  let Biter : (Σ n, Formula signature n) → ℕ := fun x =>
    rangeMax (fun k => (encRoundState ((shrinkRound q C_nat)^[k] (talInitState x))).length)
      (Nat.log 2 (x.1 + 4))
  have co_stT : ComputableInO
      (fun x => (shrinkRound q C_nat)^[Nat.log 2 (x.1 + 4)] (talInitState x))
      encX encRoundState _ _ :=
    (ComputableInO.iterate io_Tmax io_st0 io_sr (R := Riter) (Q := Riter) (B := Biter)
      (fun x k hk => le_rangeMax
        (fun j => talSrCost q C_nat dSR ((shrinkRound q C_nat)^[j] (talInitState x))) hk)
      (fun x k hk => le_rangeMax
        (fun j => talSrCost q C_nat dSR ((shrinkRound q C_nat)^[j] (talInitState x))) hk)
      (fun x k hk => le_rangeMax
        (fun j => (encRoundState ((shrinkRound q C_nat)^[j] (talInitState x))).length) hk))
      |>.of_enc_eq fun _ => rfl
  obtain ⟨dM, io_m_raw⟩ := pt_m.exists_computableInO_pow
  obtain ⟨dBK, io_bKey_raw⟩ := pt_bKey.exists_computableInO_pow
  let dFP := max dM dBK
  have io_m : ComputableInO (fun x : Σ n, Formula signature n => talM q x.1) encX encUnary
      (fun x => ((encX x).length + 1) ^ dFP) (fun x => ((encX x).length + 1) ^ dFP) :=
    io_m_raw.weaken
      ⟨1, fun x => by
        dsimp only [dFP]
        have := Nat.pow_le_pow_right (show 0 < (encX x).length + 1 by omega) (le_max_left dM dBK)
        omega⟩
      ⟨1, fun x => by
        dsimp only [dFP]
        have := Nat.pow_le_pow_right (show 0 < (encX x).length + 1 by omega) (le_max_left dM dBK)
        omega⟩
  have io_bKey : ComputableInO
      (fun x : Σ n, Formula signature n =>
        (2 * (leafCountToks (simplifyNnfToks (formulaToksToNnf (deMorganTokens x.2))) + 64) + 1) *
          (2 * (x.1.size + 11) + 1) + 2)
      encX encUnary
      (fun x => ((encX x).length + 1) ^ dFP) (fun x => ((encX x).length + 1) ^ dFP) :=
    io_bKey_raw.weaken
      ⟨1, fun x => by
        dsimp only [dFP]
        have := Nat.pow_le_pow_right (show 0 < (encX x).length + 1 by omega) (le_max_right dM dBK)
        omega⟩
      ⟨1, fun x => by
        dsimp only [dFP]
        have := Nat.pow_le_pow_right (show 0 < (encX x).length + 1 by omega) (le_max_right dM dBK)
        omega⟩
  obtain ⟨cFP, dFP_out, hcFP⟩ := pt_finalPar.polyBounded_length.exists_le
  obtain ⟨dFin, io_fin⟩ := computableInO_talFinalStage
  have co_main := io_fin.comp (encFinalIn_mk_inO io_m io_bKey co_stT)
  have co_all : ComputableInO (talSharpSAT q C_nat N₀) encX encNat _ _ :=
    (io_notGuard.ite (ComputableInO.constZero 0)
      (io_isSmall.ite co_small co_main)).of_enc_eq fun x => congrArg encNat (by
        unfold talSharpSAT talInitState; dsimp only [Function.comp_apply]
        simp only [decide_eq_true_eq])
  let E := dG + dSm + dSmIn + dBF + dTmax + dSt0 + dSR + dFP + dFin + 4
  let D0 := max (max dTab dSmOut) (max dFP_out 3)
  let e := D0 * E + 3
  let C0 := cTab + cSmIn + cFP + 300000
  let K := (100 * C0) ^ E * 2 ^ N₀ + 100
  have hdist : ∀ a b : ℕ, 200 * a * (b + 1) = 200 * (a * b) + 200 * a := fun _ _ => by ring
  refine ⟨e, co_all.weaken ⟨200 * K, fun x => ?_⟩ ⟨200 * K, fun x => ?_⟩⟩
  all_goals
    dsimp only [Function.comp_apply, encX, K, C0, E, D0, e]
    obtain ⟨hG, hL, hSm, hsmall, hbig⟩ :=
      talSharpSAT_branch_bounds hq hC1 hC hN₀ (dG := dG) (dSm := dSm) (dSmIn := dSmIn)
        (dBF := dBF) (dTmax := dTmax) (dSt0 := dSt0) (dSR := dSR) (dFP := dFP) (dFin := dFin)
        hcTab hcSmIn hcFP x
    rw [hdist]
    by_cases hng : (!(talGuardBool q x)) = true
    · rw [ite_eq_left hng]; omega
    · rw [ite_eq_right hng]
      have hgb : talGuardBool q x = true := by
        cases h : talGuardBool q x
        · exfalso; exact hng (by simp [h])
        · rfl
      have hguard : subcubicFormulaGuard q x := (talGuardBool_eq q x).1 hgb
      by_cases hlt : decide (x.1 < N₀) = true
      · rw [ite_eq_left hlt]
        obtain ⟨s1, s2, s3, s4⟩ := hsmall (of_decide_eq_true hlt)
        simp only [List.length_singleton]
        omega
      · rw [ite_eq_right hlt]
        have hge : N₀ ≤ x.1 := by
          have : ¬(x.1 < N₀) := fun h => hlt (decide_eq_true h)
          omega
        obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ := hbig hguard hge
        dsimp only [Riter, Biter] at b9 ⊢
        omega

end FacadeRuntime

/-- Token-by-token translation from canonical `Cslib.Complexity.FormulaToken` to `FormulaTok`. -/
private def formulaTokenToTalTok : FormulaToken → FormulaTok
  | .input i => ⟨0, i⟩
  | .const false => ⟨1, 0⟩
  | .const true => ⟨2, 0⟩
  | .not => ⟨3, 0⟩
  | .and => ⟨4, 0⟩
  | .or => ⟨5, 0⟩

private theorem deMorganTokens_eq_map_tokens {n : ℕ} (F : Formula signature n) :
    deMorganTokens F = F.tokens.map formulaTokenToTalTok := by
  induction F with
  | input i => rfl
  | gate op args ih =>
    cases op with
    | const b => cases b <;> rfl
    | not =>
      simp only [deMorganTokens, Formula.tokens, List.map_cons, formulaTokenToTalTok, ih 0]
    | and =>
      simp only [deMorganTokens, Formula.tokens, List.cons_append, List.map_cons,
        List.map_append, formulaTokenToTalTok, ih 0, ih 1]
    | or =>
      simp only [deMorganTokens, Formula.tokens, List.cons_append, List.map_cons,
        List.map_append, formulaTokenToTalTok, ih 0, ih 1]

private theorem length_encFormulaTok_le_four_mul (t : FormulaToken) :
    (encFormulaTok (formulaTokenToTalTok t)).length ≤ 4 * (encFormulaToken t).length := by
  have h1 : ∀ a b : ℕ, (encFormulaTok ⟨a, b⟩).length ≤ 2 * a + 2 + (encNat b).length :=
    fun a b => by
    simp only [encFormulaTok_apply, encFormulaTokFields, length_encProd, encUnary_apply,
      List.length_replicate]
    omega
  have h0 : (encNat 0).length = 0 := rfl
  cases t with
  | input i =>
    have hi := h1 0 i
    simp only [formulaTokenToTalTok, encFormulaToken, Function.Embedding.coeFn_mk,
      List.length_cons] at hi ⊢; omega
  | const b =>
    cases b
    · have hi := h1 1 0
      simp only [formulaTokenToTalTok, h0, encFormulaToken, Function.Embedding.coeFn_mk,
        List.length_cons, List.length_nil] at hi ⊢; omega
    · have hi := h1 2 0
      simp only [formulaTokenToTalTok, h0, encFormulaToken, Function.Embedding.coeFn_mk,
        List.length_cons, List.length_nil] at hi ⊢; omega
  | not =>
    have hi := h1 3 0
    simp only [formulaTokenToTalTok, h0, encFormulaToken, Function.Embedding.coeFn_mk,
      List.length_cons, List.length_nil] at hi ⊢; omega
  | and =>
    have hi := h1 4 0
    simp only [formulaTokenToTalTok, h0, encFormulaToken, Function.Embedding.coeFn_mk,
      List.length_cons, List.length_nil] at hi ⊢; omega
  | or =>
    have hi := h1 5 0
    simp only [formulaTokenToTalTok, h0, encFormulaToken, Function.Embedding.coeFn_mk,
      List.length_cons, List.length_nil] at hi ⊢; omega

private theorem length_encTalFormula_le_four_mul (x : Σ n, Formula signature n) :
    (encTalFormula x).length ≤ 4 * (encDeMorganFormula x).length := by
  have hlist : ∀ ts : List FormulaToken,
      (encList encFormulaTok (ts.map formulaTokenToTalTok)).length ≤
        4 * (encList encFormulaToken ts).length := by
    intro ts
    induction ts with
    | nil => simp [encList_nil]
    | cons a ts ih =>
      simp only [List.map_cons, encList_cons, List.length_append, length_delimit]
      have ha := length_encFormulaTok_le_four_mul a
      omega
  rw [encTalFormula_apply, deMorganTokens_eq_map_tokens, length_encProd]
  change _ ≤ 4 * (encProd encUnary (encList encFormulaToken) (x.1, x.2.tokens)).length
  rw [length_encProd]
  dsimp only
  have hl := hlist x.2.tokens
  omega

private theorem le_length_encDeMorganFormula_n (x : Σ n, Formula signature n) :
    x.1 ≤ (encDeMorganFormula x).length := by
  change x.1 ≤ (encProd encUnary (encList encFormulaToken) (x.1, x.2.tokens)).length
  rw [length_encProd]
  dsimp only
  rw [encUnary_apply, List.length_replicate]
  omega

private theorem length_encNat_le_encDeMorgan_succ {x : Σ n, Formula signature n} {v : ℕ}
    (hv : v ≤ 2 ^ x.1) : (encNat v).length ≤ (encDeMorganFormula x).length + 1 := by
  rw [encNat_apply, Nat.size_eq_bits_len]
  have hsz : v.size ≤ x.1 + 1 :=
    Nat.size_le.2 (hv.trans_lt (Nat.pow_lt_pow_right one_lt_two (Nat.lt_succ_self _)))
  have := le_length_encDeMorganFormula_n x; omega

private theorem scaled_pow_le_exp_poly {a c d E q n L : ℕ} (hd : d ≤ E)
    (ha : a ≤ c * (L + 1)) :
    a ^ d ≤ c ^ d * (2 ^ (n - Nat.nthRoot q n) * (L + 1) ^ E) := by
  calc a ^ d ≤ (c * (L + 1)) ^ d := Nat.pow_le_pow_left ha d
    _ = c ^ d * (L + 1) ^ d := Nat.mul_pow _ _ _
    _ ≤ c ^ d * (2 ^ (n - Nat.nthRoot q n) * (L + 1) ^ E) :=
        Nat.mul_le_mul_left _ ((Nat.pow_le_pow_right (Nat.succ_pos _) hd).trans
          (Nat.le_mul_of_pos_left _ Nat.one_le_two_pow))

private theorem pt_encDeMorgan_to_tal :
    ComputableInPolyTime (fun x : Σ n, Formula signature n => x)
      encDeMorganFormula encTalFormula := by
  open ComputableInPolyTime in
  have hb : ComputableInPolyTime (fun t => encFormulaToken t) encFormulaToken encBits :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have b0 : ComputableInPolyTime (fun t => (encFormulaToken t)[0]?.getD false)
      encFormulaToken encBool :=
    optionGetDWithInput (bitsGetElem? hb (ComputableInPolyTime.const 0))
      (ComputableInPolyTime.const false)
  have b1 : ComputableInPolyTime (fun t => (encFormulaToken t)[1]?.getD false)
      encFormulaToken encBool :=
    optionGetDWithInput (bitsGetElem? hb (ComputableInPolyTime.const 1))
      (ComputableInPolyTime.const false)
  have b2 : ComputableInPolyTime (fun t => (encFormulaToken t)[2]?.getD false)
      encFormulaToken encBool :=
    optionGetDWithInput (bitsGetElem? hb (ComputableInPolyTime.const 2))
      (ComputableInPolyTime.const false)
  have htag : ComputableInPolyTime (fun t => (formulaTokenToTalTok t).tag)
      encFormulaToken encUnary :=
    (b0.ite
      (b1.ite (b2.ite (ComputableInPolyTime.const 5) (ComputableInPolyTime.const 4))
        (ComputableInPolyTime.const 3))
      (b1.ite (ComputableInPolyTime.const 0)
        (b2.ite (ComputableInPolyTime.const 2) (ComputableInPolyTime.const 1)))).of_enc_eq
      fun t => by
        cases t with
        | input i => rfl
        | const b => cases b <;> rfl
        | not | and | or => rfl
  have hdrop : ComputableInPolyTime (fun t => (encFormulaToken t).drop 2)
      encFormulaToken encBits :=
    bitsDropWithInput hb (ComputableInPolyTime.const 2)
  have hvar : ComputableInPolyTime (fun t => (formulaTokenToTalTok t).varIdx)
      encFormulaToken encNat :=
    ((bool_and' (bool_not.comp b0) b1).ite hdrop (ComputableInPolyTime.const [])).of_enc_eq
      fun t => by
        cases t with
        | input i => rfl
        | const b => cases b <;> rfl
        | not | and | or => rfl
  have htok : ComputableInPolyTime formulaTokenToTalTok encFormulaToken encFormulaTok :=
    (encFormulaTok_mk_polyTime htag hvar).of_enc_eq fun _ => rfl
  have hpair : ComputableInPolyTime
      (fun p : ℕ × List FormulaToken => (p.1, p.2.map formulaTokenToTalTok))
      (encProd encUnary (encList encFormulaToken)) (encProd encUnary (encList encFormulaTok)) :=
    (fst encUnary (encList encFormulaToken)).prod
      ((ComputableInPolyTime.map htok).comp (snd encUnary (encList encFormulaToken)))
  have hraw : ComputableInPolyTime
      (fun x : Σ n, Formula signature n => (x.1, x.2.tokens))
      encDeMorganFormula (encProd encUnary (encList encFormulaToken)) :=
    ComputableInPolyTime.of_eq fun _ => rfl
  exact (hpair.comp hraw).of_enc_eq fun x => by
    rw [encTalFormula_apply, deMorganTokens_eq_map_tokens]; rfl

/-- Shared Håstad-shrinkage, asymptotic-threshold, and canonical-encoding setup for
`talSharpSAT q C_nat N₀` on `Boolean.encDeMorganFormula`. -/
private theorem exists_talSharpSAT_instance {q : ℕ} (hq : 17 ≤ q) :
    ∃ C_nat N₀ e : ℕ,
      (∀ x : Σ n, Formula signature n, subcubicFormulaGuard q x →
        talSharpSAT q C_nat N₀ x =
          #{a : BitString x.1 | x.2.eval interpretation a = true}) ∧
      (∀ x : Σ n, Formula signature n, talSharpSAT q C_nat N₀ x ≤ 2 ^ x.1) ∧
      ComputableInO (talSharpSAT q C_nat N₀) encDeMorganFormula encNat
        (fun x => 2 ^ (x.1 - Nat.nthRoot q x.1) * ((encDeMorganFormula x).length + 1) ^ e)
        (fun x => 2 ^ (x.1 - Nat.nthRoot q x.1) * ((encDeMorganFormula x).length + 1) ^ e) := by
  obtain ⟨C_nat, hC1, hC⟩ := exists_tal_hastad_shrinkage_const (q := q) (by omega)
  obtain ⟨N₀, hN₀⟩ := exists_talParamsOK (C_nat := C_nat) hq
  obtain ⟨e0, hio_tal⟩ := computableInO_talSharpSAT hq hC1 hC hN₀
  obtain ⟨dAd, io_ad⟩ := pt_encDeMorgan_to_tal.exists_computableInO_pow
  have hio : ComputableInO (talSharpSAT q C_nat N₀) encDeMorganFormula encNat
      (fun x => 2 ^ (x.1 - Nat.nthRoot q x.1) *
        ((encDeMorganFormula x).length + 1) ^ (e0 + dAd + 1))
      (fun x => 2 ^ (x.1 - Nat.nthRoot q x.1) *
        ((encDeMorganFormula x).length + 1) ^ (e0 + dAd + 1)) := by
    refine ((hio_tal.comp io_ad).of_enc_eq fun _ => rfl).weaken
      ⟨4 ^ e0 + 4, fun x => ?_⟩ ⟨4 ^ e0 + 4, fun x => ?_⟩
    all_goals
      dsimp only [Function.comp_apply]
      set L := (encDeMorganFormula x).length
      have hlen : (encTalFormula x).length + 1 ≤ 4 * (L + 1) := by
        have := length_encTalFormula_le_four_mul x; omega
      have hP1 : (L + 1) ^ dAd ≤ 2 ^ (x.1 - Nat.nthRoot q x.1) * (L + 1) ^ (e0 + dAd + 1) :=
        (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)).trans
          (Nat.le_mul_of_pos_left _ Nat.one_le_two_pow)
      have hP2 : 2 ^ (x.1 - Nat.nthRoot q x.1) * ((encTalFormula x).length + 1) ^ e0 ≤
          4 ^ e0 * (2 ^ (x.1 - Nat.nthRoot q x.1) * (L + 1) ^ (e0 + dAd + 1)) := by
        have hp : ((encTalFormula x).length + 1) ^ e0 ≤ 4 ^ e0 * (L + 1) ^ (e0 + dAd + 1) := by
          calc _ ≤ (4 * (L + 1)) ^ e0 := Nat.pow_le_pow_left hlen e0
            _ = 4 ^ e0 * (L + 1) ^ e0 := Nat.mul_pow _ _ _
            _ ≤ 4 ^ e0 * (L + 1) ^ (e0 + dAd + 1) :=
                Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega))
        calc _ ≤ 2 ^ (x.1 - Nat.nthRoot q x.1) * (4 ^ e0 * (L + 1) ^ (e0 + dAd + 1)) :=
              Nat.mul_le_mul_left _ hp
          _ = 4 ^ e0 * (2 ^ (x.1 - Nat.nthRoot q x.1) * (L + 1) ^ (e0 + dAd + 1)) := by ring
      have h4pos : 1 ≤ 4 ^ e0 := Nat.one_le_pow _ _ (by decide)
      have hdist : ∀ a b : ℕ, (a + 4) * (b + 1) = a * b + 4 * b + a + 4 := fun _ _ => by ring
      rw [hdist]; omega
  exact ⟨C_nat, N₀, e0 + dAd + 1, fun x hg => talSharpSAT_eq_satCount hq hC1 hC hN₀ x hg,
    fun x => talSharpSAT_le_two_pow hq hC1 hC hN₀ x, hio⟩

/-- **Tal (2015) deterministic subexponential-savings exact `#FormulaSAT` for subcubic De Morgan
formulas on native multi-tape Turing machines**: for every integer `q ≥ 17`, there exist an
algorithm `f : (Σ n, Formula signature n) → ℕ` and a polynomial degree `e : ℕ` such that:

1. on every De Morgan formula `x = ⟨n, F⟩` satisfying `subcubicFormulaGuard q x`
   (`F.leafSize ^ q ≤ n ^ (3 * q - 16)`), `f x` equals the exact number of satisfying assignments
   `#{a : BitString x.1 | x.2.eval interpretation a = true}`;
2. `f` is computable in native `Turing.MultiTapeTM.ComputableInO` time and space
   `O(2 ^ (x.1 - Nat.nthRoot q x.1) * ((encDeMorganFormula x).length + 1) ^ e)`. -/
theorem exists_subcubic_formulaSharpSAT_native {q : ℕ} (hq : 17 ≤ q) :
    ∃ (f : (Σ n, Formula signature n) → ℕ) (e : ℕ),
      (∀ x : Σ n, Formula signature n, subcubicFormulaGuard q x →
        f x = #{a : BitString x.1 | x.2.eval interpretation a = true}) ∧
      ComputableInO f encDeMorganFormula encNat
        (fun x => 2 ^ (x.1 - Nat.nthRoot q x.1) * ((encDeMorganFormula x).length + 1) ^ e)
        (fun x => 2 ^ (x.1 - Nat.nthRoot q x.1) * ((encDeMorganFormula x).length + 1) ^ e) := by
  obtain ⟨C_nat, N₀, e, heq, _, hio⟩ := exists_talSharpSAT_instance hq
  exact ⟨talSharpSAT q C_nat N₀, e, heq, hio⟩

/-- **Subexponential-savings `DecidableInTimeO` for subcubic De Morgan `FormulaSAT`**: for every
`q ≥ 17`, `SubcubicFormulaSAT q` is decidable on native multi-tape Turing machines in time
`O(2 ^ ((x.1 : ℝ) - (Nat.nthRoot q x.1 : ℝ)) * ((encDeMorganFormula x).length + 1 : ℝ) ^ e)`. -/
theorem decidableInTimeO_subcubicFormulaSAT {q : ℕ} (hq : 17 ≤ q) :
    ∃ e : ℕ, DecidableInTimeO (SubcubicFormulaSAT q) encDeMorganFormula
      (fun x => (2 : ℝ) ^ ((x.1 : ℝ) - (Nat.nthRoot q x.1 : ℝ)) *
        ((encDeMorganFormula x).length + 1 : ℝ) ^ e) := by
  obtain ⟨C_nat, N₀, e, heq, hle_pow, hio⟩ := exists_talSharpSAT_instance hq
  obtain ⟨dG, io_guard⟩ :=
    ((pt_talGuardBool q).comp pt_encDeMorgan_to_tal).exists_computableInO_pow
  obtain ⟨dP, io_pos⟩ := ComputableInPolyTime.binary_pos.exists_computableInO_pow
  obtain ⟨dAnd, io_and⟩ := ComputableInPolyTime.bool_and.exists_computableInO_pow
  let g : (Σ n, Formula signature n) → Bool := fun x =>
    talGuardBool q x && decide (0 < talSharpSAT q C_nat N₀ x)
  have hdec : ComputableInO g encDeMorganFormula encBool
      (fun x => 2 ^ (x.1 - Nat.nthRoot q x.1) *
        ((encDeMorganFormula x).length + 1) ^ (e + dG + dP + dAnd + 2))
      (fun x => 2 ^ (x.1 - Nat.nthRoot q x.1) *
        ((encDeMorganFormula x).length + 1) ^ (e + dG + dP + dAnd + 2)) := by
    have hcomp := io_and.comp (io_guard.prod (io_pos.comp hio))
    let E' := e + dG + dP + dAnd + 2
    refine (hcomp.of_enc_eq fun _ => rfl).weaken ⟨20 * (2 ^ dP + 10 ^ dAnd), fun x => ?_⟩
      ⟨20 * (2 ^ dP + 10 ^ dAnd), fun x => ?_⟩
    all_goals
      dsimp only [Function.comp_apply]
      set L := (encDeMorganFormula x).length
      have h1 := length_encNat_le_encDeMorgan_succ (hle_pow x)
      have hP1 : (L + 1) ^ dG ≤ 2 ^ (x.1 - Nat.nthRoot q x.1) * (L + 1) ^ E' :=
        (Nat.pow_le_pow_right (Nat.succ_pos _) (by dsimp [E']; omega)).trans
          (Nat.le_mul_of_pos_left _ Nat.one_le_two_pow)
      have hP2 : 2 ^ (x.1 - Nat.nthRoot q x.1) * (L + 1) ^ e ≤
          2 ^ (x.1 - Nat.nthRoot q x.1) * (L + 1) ^ E' :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (by dsimp [E']; omega))
      have hP3 : ((encNat (talSharpSAT q C_nat N₀ x)).length + 1) ^ dP ≤
          2 ^ dP * (2 ^ (x.1 - Nat.nthRoot q x.1) * (L + 1) ^ E') :=
        scaled_pow_le_exp_poly (c := 2) (by dsimp [E']; omega) (by omega)
      have hP4 : ((encProd encBool encBool
          (talGuardBool q x, decide (0 < talSharpSAT q C_nat N₀ x))).length + 1) ^ dAnd ≤
          10 ^ dAnd := by
        have hp := @length_encProd _ _ encBool encBool
          (talGuardBool q x, decide (0 < talSharpSAT q C_nat N₀ x))
        have hb1 := encBool_length_le_two (talGuardBool q x)
        have hb2 := encBool_length_le_two (decide (0 < talSharpSAT q C_nat N₀ x))
        dsimp only at hp; exact Nat.pow_le_pow_left (by omega) dAnd
      have ho1 : 1 ≤ 2 ^ dP := Nat.one_le_two_pow
      have hm1 : 1 ≤ 10 ^ dAnd := Nat.one_le_pow _ _ (by decide)
      have hQ_le : 2 ^ (x.1 - Nat.nthRoot q x.1) * (L + 1) ^ E' ≤
          (2 ^ dP + 10 ^ dAnd) * (2 ^ (x.1 - Nat.nthRoot q x.1) * (L + 1) ^ E') :=
        Nat.le_mul_of_pos_left _ (by omega)
      have hP3' := hP3.trans (Nat.mul_le_mul_right _ (Nat.le_add_right (2 ^ dP) (10 ^ dAnd)))
      have hdist : ∀ a b : ℕ, 20 * a * (b + 1) = 20 * (a * b) + 20 * a := fun _ _ => by ring
      dsimp only [E'] at hP1 hP2 hP3' hQ_le; rw [hdist]; omega
  refine ⟨e + dG + dP + dAnd + 2,
    DecidableInTimeO.of_computableInO hdec (fun x => ?_) (fun x => ?_)⟩
  · simp only [SubcubicFormulaSAT, Set.mem_ofPred_eq, g, Bool.and_eq_true, talGuardBool_eq,
      decide_eq_true_eq]
    constructor
    · rintro ⟨hg, a, ha⟩
      refine ⟨hg, ?_⟩
      rw [heq x hg]
      exact Finset.card_pos.2 ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ _, ha⟩⟩
    · rintro ⟨hg, hpos⟩
      rw [heq x hg, Finset.card_pos] at hpos
      obtain ⟨a, ha⟩ := hpos
      exact ⟨hg, a, (Finset.mem_filter.1 ha).2⟩
  · have hle : Nat.nthRoot q x.1 ≤ x.1 := by
      by_contra hgt
      have h1 : x.1 + 1 ≤ Nat.nthRoot q x.1 := by omega
      have hpow : (Nat.nthRoot q x.1) ^ q ≤ x.1 := Nat.pow_nthRoot_le (Or.inl (by omega))
      have h2 : x.1 + 1 ≤ (x.1 + 1) ^ q := Nat.le_self_pow (by omega) _
      have h3 : (x.1 + 1) ^ q ≤ (Nat.nthRoot q x.1) ^ q := Nat.pow_le_pow_left h1 q
      omega
    push_cast
    rw [← Real.rpow_natCast (2 : ℝ) (x.1 - Nat.nthRoot q x.1), Nat.cast_sub hle]

/-- **Exact deterministic `Formula-CAPP` for subcubic De Morgan formulas on native multi-tape
Turing machines**: for every integer `q ≥ 17`, there exist an algorithm
`g : (Σ n, Formula signature n) → ℚ` and a polynomial degree `e : ℕ` such that:

1. on every De Morgan formula `x = ⟨n, F⟩` satisfying `subcubicFormulaGuard q x`, `g x` equals the
   exact rational acceptance probability
   `(#{a : BitString x.1 | x.2.eval interpretation a = true} : ℚ) / (2 ^ x.1 : ℚ)`;
2. `g` is computable in native `Turing.MultiTapeTM.ComputableInO` time and space
   `O(2 ^ (x.1 - Nat.nthRoot q x.1) * ((encDeMorganFormula x).length + 1) ^ e)` on `encRat`. -/
theorem exists_subcubic_formulaCAPP_native {q : ℕ} (hq : 17 ≤ q) :
    ∃ (g : (Σ n, Formula signature n) → ℚ) (e : ℕ),
      (∀ x : Σ n, Formula signature n, subcubicFormulaGuard q x →
        g x = (#{a : BitString x.1 | x.2.eval interpretation a = true} : ℚ) / (2 ^ x.1 : ℚ)) ∧
      ComputableInO g encDeMorganFormula encRat
        (fun x => 2 ^ (x.1 - Nat.nthRoot q x.1) * ((encDeMorganFormula x).length + 1) ^ e)
        (fun x => 2 ^ (x.1 - Nat.nthRoot q x.1) * ((encDeMorganFormula x).length + 1) ^ e) := by
  obtain ⟨C_nat, N₀, e, heq, hle_pow, hio⟩ := exists_talSharpSAT_instance hq
  obtain ⟨dPow, io_pow⟩ :=
    ((ComputableInPolyTime.binary_two_pow.comp pt_encDeMorgan_n).comp
      pt_encDeMorgan_to_tal).exists_computableInO_pow
  have pt_div : ComputableInPolyTime
      (fun p : ℕ × ℕ => Rat.divInt (p.1 : ℤ) (p.2 : ℤ))
      (encProd encNat encNat) encRat :=
    ComputableInPolyTime.rat_divInt'
      (ComputableInPolyTime.intBin_natCast.comp (ComputableInPolyTime.fst encNat encNat))
      (ComputableInPolyTime.intBin_natCast.comp (ComputableInPolyTime.snd encNat encNat))
  obtain ⟨dDiv, io_div⟩ := pt_div.exists_computableInO_pow
  let g : (Σ n, Formula signature n) → ℚ := fun x =>
    Rat.divInt (talSharpSAT q C_nat N₀ x : ℤ) ((2 ^ x.1 : ℕ) : ℤ)
  refine ⟨g, e + dPow + dDiv + 2, fun x hg => ?_, ?_⟩
  · dsimp only [g]
    rw [heq x hg, Rat.divInt_eq_div]
    push_cast; rfl
  · have hcomp := io_div.comp (hio.prod io_pow)
    let E' := e + dPow + dDiv + 2
    refine (hcomp.of_enc_eq fun _ => rfl).weaken ⟨10 * 6 ^ dDiv, fun x => ?_⟩
      ⟨10 * 6 ^ dDiv, fun x => ?_⟩
    all_goals
      dsimp only [Function.comp_apply]
      set L := (encDeMorganFormula x).length
      have hnum_le := length_encNat_le_encDeMorgan_succ (hle_pow x)
      have hden_le := length_encNat_le_encDeMorgan_succ (x := x) (le_refl (2 ^ x.1))
      have hpair_le : (encProd encNat encNat (talSharpSAT q C_nat N₀ x, 2 ^ x.1)).length + 1 ≤
          6 * (L + 1) := by
        have hp := @length_encProd _ _ encNat encNat (talSharpSAT q C_nat N₀ x, 2 ^ x.1)
        dsimp only at hp; omega
      have hP1 : 2 ^ (x.1 - Nat.nthRoot q x.1) * (L + 1) ^ e ≤
          2 ^ (x.1 - Nat.nthRoot q x.1) * (L + 1) ^ E' :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (by dsimp [E']; omega))
      have hP2 : (L + 1) ^ dPow ≤ 2 ^ (x.1 - Nat.nthRoot q x.1) * (L + 1) ^ E' :=
        (Nat.pow_le_pow_right (Nat.succ_pos _) (by dsimp [E']; omega)).trans
          (Nat.le_mul_of_pos_left _ Nat.one_le_two_pow)
      have hP3 : ((encProd encNat encNat (talSharpSAT q C_nat N₀ x, 2 ^ x.1)).length + 1) ^ dDiv ≤
          6 ^ dDiv * (2 ^ (x.1 - Nat.nthRoot q x.1) * (L + 1) ^ E') :=
        scaled_pow_le_exp_poly (c := 6) (by dsimp [E']; omega) hpair_le
      have h1_6 : 2 ^ (x.1 - Nat.nthRoot q x.1) * (L + 1) ^ E' ≤
          6 ^ dDiv * (2 ^ (x.1 - Nat.nthRoot q x.1) * (L + 1) ^ E') :=
        Nat.le_mul_of_pos_left _ (Nat.one_le_pow _ _ (by decide))
      have hdist : ∀ a b : ℕ, 10 * a * (b + 1) = 10 * (a * b) + 10 * a := fun _ _ => by ring
      dsimp only [E'] at hP1 hP2 hP3 h1_6; rw [hdist]; omega

end Cslib.Circuits.Boolean
