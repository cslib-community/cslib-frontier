/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.Formula.TalSubcubicSharpSAT.StageDefs
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTimePow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.StreamFoldFinal
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.NthRoot
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OCountedIteration
import CslibFrontier.Foundations.Data.Nat.NthRootGrowth
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Native `MultiTapeTM` polynomial-time and streaming complexity certificates for Tal `#FormulaSAT`

`ComputableInPolyTime` certificates for the canonical `FormulaToken → NnfTok` translator,
small-subformula canonicalizer, macro-tree decomposition, and integer conditional-expectation
chooser, together with native `ComputableInO` bounds for `dedupSorted`, `bruteForceWeighted`,
`shrinkRound`, and `talFinalStage`.

## Main results

* `pt_encDeMorgan_n`, `pt_encDeMorgan_toks`, `pt_formulaTokensToNnf`, `pt_simplifyNnfToks`,
  `pt_talGuardBool`, `pt_buildMinNnfTable_talK`, `pt_leafCountToks`, `pt_talM`: native
  polynomial-time certificates for the front-end token and canonicalizer stages.
* `computableInO_bruteForceWeighted`, `computableInO_shrinkRound`,
  `computableInO_talFinalStage`: native `MultiTapeTM` streaming `ComputableInO` bounds for the
  shrinking rounds and final stage.
-/

public section

namespace Cslib.Circuits.Boolean.TalSubcubicSharpSAT

open Cslib.BitString Cslib.Circuits Cslib.Circuits.Formula Cslib.Complexity
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime Finset Function
open scoped BigOperators

/-! ### Internal encodings for auxiliary polynomial-time records -/

private enc_structure encSpineState : SpineState where
  done : encBool,
  isBranch : encBool,
  isOr : encBool,
  ctxL : encNnfToks,
  ctxR : encNnfToks,
  cur : encNnfToks,
  u1 : encNnfToks,
  u2 : encNnfToks

private structure TableDec where
  n : ℕ
  table : List MinNnfEntry
  dec : List (ℕ × Bool)

private enc_structure encTableDec : TableDec where
  n : encUnary,
  table : (encList encMinNnfEntry),
  dec : (encList (encProd encNat encBool))

private structure BinomArgs where
  a : ℕ
  n' : ℕ
  c : ℕ
  r : ℕ
  mLo : ℕ

private enc_structure encBinomArgs : BinomArgs where
  a : encUnary,
  n' : encUnary,
  c : encUnary,
  r : encUnary,
  mLo : encUnary

private structure ChoosePar where
  n : ℕ
  table : List MinNnfEntry
  n' : ℕ
  bX : ℕ
  mLo : ℕ
  comps : List (List NnfTok)

private enc_structure encChoosePar : ChoosePar where
  n : encUnary,
  table : (encList encMinNnfEntry),
  n' : encUnary,
  bX : encNat,
  mLo : encUnary,
  comps : (encList encNnfToks)

private enc_structure encChooseFreeState : ChooseFreeState where
  dec : (encList (encProd encNat encBool)),
  freeCount : encUnary,
  rem : encUnary

private structure ChooseIn where
  env : RoundEnv
  bX : ℕ
  mLo : ℕ
  vLight : List ℕ
  comps : List (List NnfTok)

private enc_structure encChooseIn : ChooseIn where
  env : encRoundEnv,
  bX : encNat,
  mLo : encUnary,
  vLight : (encList encNat),
  comps : (encList encNnfToks)

private structure HeavyPar where
  hCnt : ℕ
  dMax : ℕ

private enc_structure encHeavyPar : HeavyPar where
  hCnt : encUnary,
  dMax : encUnary

private structure DecompPar where
  env : RoundEnv
  bX : ℕ
  mLo : ℕ

private enc_structure encDecompPar : DecompPar where
  env : encRoundEnv,
  bX : encNat,
  mLo : encUnary

attribute [local irreducible] encNnfTok encMinNnfEntry encMacroTok
  encSpineState encTableDec encBinomArgs encChoosePar encChooseFreeState encChooseIn
  encHeavyPar encDecompPar encNat encUnary

/-! ### Front-end `encDeMorganFormula`, parameter schedule, and NNF token engine -/

@[fun_prop]
theorem pt_encDeMorgan_n :
    ComputableInPolyTime (fun x : Σ n, Formula signature n => x.1)
      encDeMorganFormula encUnary :=
  (fst encUnary (encList encFormulaToken)).comp
    (of_eq (f := fun x : Σ n, Formula signature n => (x.1, x.2.tokens))
      (encIn := encDeMorganFormula) (encOut := encProd encUnary (encList encFormulaToken))
      fun _ => rfl)

@[fun_prop]
theorem pt_encDeMorgan_toks :
    ComputableInPolyTime (fun x : Σ n, Formula signature n => x.2.tokens)
      encDeMorganFormula (encList encFormulaToken) :=
  (snd encUnary (encList encFormulaToken)).comp
    (of_eq (f := fun x : Σ n, Formula signature n => (x.1, x.2.tokens))
      (encIn := encDeMorganFormula) (encOut := encProd encUnary (encList encFormulaToken))
      fun _ => rfl)

@[fun_prop]
private theorem pt_talK : ComputableInPolyTime talK encUnary encUnary := by
  polytime [talK]

@[fun_prop]
private theorem pt_talA : ComputableInPolyTime talA encUnary encUnary := by
  polytime [talA]

@[fun_prop]
theorem pt_talM (q : ℕ) (hq : 1 ≤ q) :
    ComputableInPolyTime (talM q) encUnary encUnary := by
  unfold talM
  have hroot : ComputableInPolyTime (Nat.nthRoot q) encUnary encUnary := by
    have hbin : ComputableInPolyTime (Nat.nthRoot q) encUnary encNat :=
      binary_nthRoot' (const q) unary_to_binary
    refine (binary_min_unary' id' hbin).of_enc_eq fun n => congrArg encUnary ?_
    exact (Nat.min_eq_right (Nat.nthRoot_le_self (by omega) n)).symm
  polytime

@[fun_prop]
private theorem pt_talStop (q : ℕ) (hq : 1 ≤ q) :
    ComputableInPolyTime (talStop q) encUnary encUnary := by
  have := pt_talM q hq
  polytime [talStop]

@[fun_prop]
private theorem pt_negateNnfTok : ComputableInPolyTime negateNnfTok encNnfTok encNnfTok := by
  polytime [negateNnfTok]

@[fun_prop]
private theorem pt_negateNnfToks : ComputableInPolyTime negateNnfToks encNnfToks encNnfToks := by
  polytime [negateNnfToks]

private theorem pt_toNnfStep :
    ComputableInPolyTime (fun p : List (List NnfTok) × FormulaToken => toNnfStep p.1 p.2)
      (encProd (encList encNnfToks) encFormulaToken) (encList encNnfToks) := by
  have hb : ComputableInPolyTime (fun t => encFormulaToken t) encFormulaToken encBits :=
    of_eq fun _ => rfl
  have bit (k : ℕ) : ComputableInPolyTime (fun t => (encFormulaToken t)[k]?.getD false)
      encFormulaToken encBool :=
    optionGetDWithInput (bitsGetElem? hb (const k)) (const false)
  have hvar : ComputableInPolyTime
      (fun t => match t with | .input i => i | _ => 0) encFormulaToken encNat := by
    have hdrop : ComputableInPolyTime (fun t => (encFormulaToken t).drop 2)
        encFormulaToken encBits := bitsDropWithInput hb (const 2)
    refine ((bool_and' (bool_not.comp (bit 0)) (bit 1)).ite hdrop (const [])).of_enc_eq fun t => by
      cases t with
      | input _ => simp [encFormulaToken, encBits_apply]
      | const b => cases b <;> simp [encFormulaToken, encNat_apply, encBits_apply]
      | not | and | or => simp [encFormulaToken, encNat_apply, encBits_apply]
  have hbin (tag : ℕ) : ComputableInPolyTime
      (fun p : List (List NnfTok) × FormulaToken =>
        if p.1.isEmpty || p.1.tail.isEmpty then p.1
        else (⟨tag, 0⟩ :: p.1.headD [] ++ p.1.tail.headD []) :: p.1.tail.tail)
      (encProd (encList encNnfToks) encFormulaToken) (encList encNnfToks) := by
    polytime
  have hnot : ComputableInPolyTime
      (fun p : List (List NnfTok) × FormulaToken =>
        if p.1.isEmpty then p.1 else negateNnfToks (p.1.headD []) :: p.1.tail)
      (encProd (encList encNnfToks) encFormulaToken) (encList encNnfToks) := by
    polytime
  have hleaf : ComputableInPolyTime
      (fun p : List (List NnfTok) × FormulaToken =>
        if (encFormulaToken p.2)[1]?.getD false then
          [⟨1, match p.2 with | .input i => i | _ => 0⟩] :: p.1
        else if (encFormulaToken p.2)[2]?.getD false then [⟨3, 0⟩] :: p.1
        else [⟨2, 0⟩] :: p.1)
      (encProd (encList encNnfToks) encFormulaToken) (encList encNnfToks) := by
    have _ := bit 1; have _ := bit 2
    polytime
  have hgate : ComputableInPolyTime
      (fun p : List (List NnfTok) × FormulaToken =>
        if (encFormulaToken p.2)[1]?.getD false then
          if (encFormulaToken p.2)[2]?.getD false then
            if p.1.isEmpty || p.1.tail.isEmpty then p.1
            else (⟨5, 0⟩ :: p.1.headD [] ++ p.1.tail.headD []) :: p.1.tail.tail
          else
            if p.1.isEmpty || p.1.tail.isEmpty then p.1
            else (⟨4, 0⟩ :: p.1.headD [] ++ p.1.tail.headD []) :: p.1.tail.tail
        else if p.1.isEmpty then p.1 else negateNnfToks (p.1.headD []) :: p.1.tail)
      (encProd (encList encNnfToks) encFormulaToken) (encList encNnfToks) :=
    ((bit 1).comp (snd _ _)).ite (((bit 2).comp (snd _ _)).ite (hbin 5) (hbin 4)) hnot
  refine (((bit 0).comp (snd _ _)).ite hgate hleaf).of_enc_eq fun ⟨stk, tok⟩ =>
    congrArg (encList encNnfToks) ?_
  cases tok with
  | input _ => rfl
  | const b => cases b <;> rfl
  | not => cases stk <;> rfl
  | and | or =>
    cases stk with
    | nil => rfl
    | cons _ r => cases r <;> rfl

private theorem encList_nnfToks_le_of_bound {L : List (List NnfTok)} {M B : ℕ}
    (hsum : (L.map List.length).sum ≤ M) (hlen : L.length ≤ M)
    (htok : ∀ a ∈ L, ∀ t ∈ a, (encNnfTok t).length ≤ B) :
    (encList encNnfToks L).length ≤ M * (2 * (M * (2 * B + 1)) + 1) := by
  refine length_encList_le_mul encNnfToks hlen fun a ha => ?_
  have hal : a.length ≤ M :=
    (List.le_sum_of_mem (List.mem_map_of_mem ha)).trans hsum
  exact length_encList_le_mul encNnfTok hal (htok a ha)

private theorem toNnfStep_bounds (l : List FormulaToken) {B : ℕ}
    (hl : ∀ f ∈ l, (encFormulaToken f).length ≤ B) :
    ∀ (stk : List (List NnfTok)),
      (∀ a ∈ stk, ∀ t ∈ a, t.tag ≤ 5 ∧ t.varIdx.size ≤ B) →
      let res := l.foldl toNnfStep stk
      res.length ≤ stk.length + l.length ∧
      (res.map List.length).sum ≤ (stk.map List.length).sum + l.length ∧
      ∀ a ∈ res, ∀ t ∈ a, t.tag ≤ 5 ∧ t.varIdx.size ≤ B := by
  induction l with
  | nil => intro stk htok; exact ⟨le_rfl, le_rfl, htok⟩
  | cons f fs ih =>
    intro stk htok
    have hstep : (toNnfStep stk f).length ≤ stk.length + 1 ∧
        ((toNnfStep stk f).map List.length).sum ≤ (stk.map List.length).sum + 1 ∧
        ∀ a ∈ toNnfStep stk f, ∀ t ∈ a, t.tag ≤ 5 ∧ t.varIdx.size ≤ B := by
      have hf := hl f (List.mem_cons_self ..)
      cases f with
      | input v =>
        have hv : v.size ≤ B := by
          simp only [encFormulaToken, Function.Embedding.coeFn_mk, List.length_cons,
            encNat_apply, Nat.size_eq_bits_len] at hf
          omega
        refine ⟨by simp [toNnfStep], by simp [toNnfStep]; omega, fun c hc t ht => ?_⟩
        rcases List.mem_cons.1 hc with rfl | hc'
        · exact (List.mem_singleton.1 ht) ▸ ⟨by simp, hv⟩
        · exact htok c hc' t ht
      | const b =>
        cases b <;>
          refine ⟨by simp [toNnfStep], by simp [toNnfStep]; omega, fun c hc t ht => ?_⟩ <;>
          (rcases List.mem_cons.1 hc with rfl | hc'
           · exact (List.mem_singleton.1 ht) ▸ ⟨by decide, by simp⟩
           · exact htok c hc' t ht)
      | not =>
        cases stk with
        | nil => exact ⟨Nat.le_succ _, Nat.le_succ _, htok⟩
        | cons a rest =>
          refine ⟨by simp [toNnfStep], by simp [toNnfStep, negateNnfToks], fun c hc t ht => ?_⟩
          rcases List.mem_cons.1 hc with rfl | hc'
          · obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.1 ht
            obtain ⟨_, hv0⟩ := htok a (List.mem_cons_self ..) t₀ ht₀
            unfold negateNnfTok
            split_ifs <;> exact ⟨by simp, by simp [hv0]⟩
          · exact htok c (List.mem_cons_of_mem _ hc') t ht
      | and | or =>
        cases stk with
        | nil => exact ⟨Nat.le_succ _, Nat.le_succ _, htok⟩
        | cons a r =>
          cases r with
          | nil => exact ⟨Nat.le_succ _, Nat.le_succ _, htok⟩
          | cons b r' =>
            refine ⟨by simp [toNnfStep], by simp only [toNnfStep, List.map_cons, List.sum_cons,
              List.length_cons, List.length_append]; omega, fun c hc t ht => ?_⟩
            rcases List.mem_cons.1 hc with rfl | hc'
            · simp only [List.cons_append, List.mem_cons, List.mem_append] at ht
              rcases ht with rfl | ht | ht
              · exact ⟨by decide, by simp⟩
              · exact htok a (List.mem_cons_self ..) t ht
              · exact htok b (List.mem_cons_of_mem _ (List.mem_cons_self ..)) t ht
            · exact htok c (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hc')) t ht
    obtain ⟨h1, h2, h3⟩ := ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))
      (toNnfStep stk f) hstep.2.2
    exact ⟨by simp only [List.foldl_cons, List.length_cons]; omega,
      by simp only [List.foldl_cons, List.length_cons]; omega, h3⟩

@[fun_prop]
theorem pt_formulaTokensToNnf :
    ComputableInPolyTime formulaTokensToNnf (encList encFormulaToken) encNnfToks := by
  have hfold :
      ComputableInPolyTime (fun toks : List FormulaToken => toks.reverse.foldl toNnfStep [])
        (encList encFormulaToken) (encList encNnfToks) := by
    refine foldl' (listReverse encFormulaToken) (const []) pt_toNnfStep
      (B := fun toks => let L := (encList encFormulaToken toks).length
        L * (2 * (L * (2 * (L + 11) + 1)) + 1))
      (PolyBounded.of_polynomiallyBounded (fun toks => (encList encFormulaToken toks).length)
        (bound := fun L => L * (2 * (L * (2 * (L + 11) + 1)) + 1)) (by fun_prop))
      fun toks i _ => ?_
    set L := (encList encFormulaToken toks).length
    have hlen_le : toks.length ≤ L :=
      SizedListEncoding.length_le (encA := encFormulaToken) (encL := encList encFormulaToken) toks
    have hf_le : ∀ f ∈ toks.reverse.take i, (encFormulaToken f).length ≤ L := fun f hf =>
      SizedListEncoding.length_elem_le (encA := encFormulaToken) (encL := encList encFormulaToken)
        toks f (List.mem_reverse.1 (List.mem_of_mem_take hf))
    obtain ⟨h1, h2, h3⟩ := toNnfStep_bounds (toks.reverse.take i) hf_le [] (fun _ h => by simp at h)
    have hti : (toks.reverse.take i).length ≤ L := by
      simp only [List.length_take, List.length_reverse]; omega
    simp only [List.length_nil, List.map_nil, List.sum_nil, Nat.zero_add] at h1 h2
    refine encList_nnfToks_le_of_bound (M := L) (B := L + 11) (h2.trans hti) (h1.trans hti)
      fun a ha t ht => ?_
    obtain ⟨ht1, ht2⟩ := h3 a ha t ht
    rw [length_encNnfTok]; omega
  unfold formulaTokensToNnf
  exact listHeadDWithInput hfold (const ([⟨2, 0⟩] : List NnfTok))

@[fun_prop]
theorem pt_leafCountToks : ComputableInPolyTime leafCountToks encNnfToks encUnary := by
  polytime [leafCountToks]

@[fun_prop]
theorem pt_talGuardBool (q : ℕ) :
    ComputableInPolyTime (talGuardBool q) encDeMorganFormula encBool := by
  have _ : ComputableInPolyTime (fun x : Σ n, Formula signature n => x.1)
      encDeMorganFormula encNat := unary_to_binary.comp pt_encDeMorgan_n
  have _ : ComputableInPolyTime
      (fun x : Σ n, Formula signature n => leafCountToks (formulaTokensToNnf x.2.tokens))
      encDeMorganFormula encNat :=
    unary_to_binary.comp (pt_leafCountToks.comp (pt_formulaTokensToNnf.comp pt_encDeMorgan_toks))
  polytime [talGuardBool]

@[fun_prop]
private theorem pt_mkAndNnfToks :
    ComputableInPolyTime (fun p : List NnfTok × List NnfTok => mkAndNnfToks p.1 p.2)
      (encProd encNnfToks encNnfToks) encNnfToks := by
  polytime [mkAndNnfToks]

@[fun_prop]
private theorem pt_mkOrNnfToks :
    ComputableInPolyTime (fun p : List NnfTok × List NnfTok => mkOrNnfToks p.1 p.2)
      (encProd encNnfToks encNnfToks) encNnfToks := by
  polytime [mkOrNnfToks]

private theorem pt_simplifyNnfStep :
    ComputableInPolyTime (fun p : List (List NnfTok) × NnfTok => simplifyNnfStep p.1 p.2)
      (encProd (encList encNnfToks) encNnfTok) (encList encNnfToks) := by
  have heq : (fun p : List (List NnfTok) × NnfTok => simplifyNnfStep p.1 p.2) = fun p =>
      if p.2.tag = 4 then
        if p.1.isEmpty || p.1.tail.isEmpty then p.1
        else mkAndNnfToks (p.1.headD []) (p.1.tail.headD []) :: p.1.tail.tail
      else if p.2.tag = 5 then
        if p.1.isEmpty || p.1.tail.isEmpty then p.1
        else mkOrNnfToks (p.1.headD []) (p.1.tail.headD []) :: p.1.tail.tail
      else [p.2] :: p.1 := by
    funext ⟨stk, tok⟩
    dsimp only [simplifyNnfStep]
    cases stk with
    | nil => simp
    | cons _ r => cases r <;> simp
  rw [heq]; polytime

@[fun_prop]
theorem pt_simplifyNnfToks :
    ComputableInPolyTime simplifyNnfToks encNnfToks encNnfToks := by
  have hfold :
      ComputableInPolyTime (fun toks : List NnfTok => toks.reverse.foldl simplifyNnfStep [])
        encNnfToks (encList encNnfToks) := by
    refine foldl' (listReverse encNnfTok) (const []) pt_simplifyNnfStep
      (B := fun toks => let L := (encNnfToks toks).length
        L * (2 * (L * (2 * (L + 11) + 1)) + 1))
      (PolyBounded.of_polynomiallyBounded (fun toks => (encNnfToks toks).length)
        (bound := fun L => L * (2 * (L * (2 * (L + 11) + 1)) + 1)) (by fun_prop))
      fun toks i _ => ?_
    set L := (encNnfToks toks).length
    have hlen_le : toks.length ≤ L :=
      SizedListEncoding.length_le (encA := encNnfTok) (encL := encNnfToks) toks
    have htok_le : ∀ t ∈ toks.reverse.take i, (encNnfTok t).length ≤ L := fun t ht =>
      SizedListEncoding.length_elem_le (encA := encNnfTok) (encL := encNnfToks) toks t
        (List.mem_reverse.1 (List.mem_of_mem_take ht))
    obtain ⟨h1, h2, h3⟩ := simplifyNnfStep_bounds (toks.reverse.take i) htok_le []
      (fun _ h => by simp at h)
    have hti : (toks.reverse.take i).length ≤ L := by
      simp only [List.length_take, List.length_reverse]; omega
    simp only [List.length_nil, List.map_nil, List.sum_nil, Nat.zero_add] at h1 h2
    exact encList_nnfToks_le_of_bound (M := L) (B := L + 11) (h2.trans hti) (h1.trans hti)
      fun a ha t ht => (h3 a ha t ht).trans (by omega)
  unfold simplifyNnfToks
  exact listHeadDWithInput hfold (const ([⟨2, 0⟩] : List NnfTok))

private theorem pt_evalNnfStep :
    ComputableInPolyTime
      (fun p : (List Bool × List Bool) × NnfTok => evalNnfStep p.1.1 p.1.2 p.2)
      (encProd (encProd encBits encBits) encNnfTok) encBits := by
  let encP := encProd (encProd encBits encBits) encNnfTok
  have _ : ComputableInPolyTime
      (fun p : (List Bool × List Bool) × NnfTok =>
        p.1.1.getD (min p.1.1.length p.2.varIdx) false) encP encBool :=
    bitsGetDWithInput (by polytime)
      (binary_min_unary' (by polytime) (by polytime)) false
  have heq : (fun p : (List Bool × List Bool) × NnfTok => evalNnfStep p.1.1 p.1.2 p.2) = fun p =>
      let b := p.1.1.getD (min p.1.1.length p.2.varIdx) false
      if p.2.tag = 0 then (!b) :: p.1.2
      else if p.2.tag = 1 then b :: p.1.2
      else if p.2.tag = 2 then false :: p.1.2
      else if p.2.tag = 3 then true :: p.1.2
      else if p.2.tag = 4 then
        if p.1.2.isEmpty || p.1.2.tail.isEmpty then p.1.2
        else (p.1.2.headD false && p.1.2.tail.headD false) :: p.1.2.tail.tail
      else
        if p.1.2.isEmpty || p.1.2.tail.isEmpty then p.1.2
        else (p.1.2.headD false || p.1.2.tail.headD false) :: p.1.2.tail.tail := by
    funext ⟨⟨assign, stk⟩, tok⟩
    have hget : assign.getD (min assign.length tok.varIdx) false =
        assign.getD tok.varIdx false := by
      by_cases h : tok.varIdx < assign.length
      · rw [Nat.min_eq_right h.le]
      · rw [Nat.min_eq_left (by omega), List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_eq_none le_rfl, List.getElem?_eq_none (by omega)]
    simp only [List.getD_eq_getElem?_getD] at hget
    dsimp only [evalNnfStep]
    cases stk with
    | nil => simp [hget]
    | cons a r => cases r <;> simp [hget]
  rw [heq]
  polytime

@[fun_prop]
private theorem pt_evalNnfToks :
    ComputableInPolyTime (fun p : List Bool × List NnfTok => evalNnfToks p.1 p.2)
      (encProd encBits encNnfToks) encBool := by
  have hfold : ComputableInPolyTime
      (fun p : List Bool × List NnfTok => p.2.reverse.foldl (evalNnfStep p.1) [])
      (encProd encBits encNnfToks) encBits := by
    refine foldlWith_of_bounded_growth (encA := encNnfTok) (encL := encNnfToks)
      (par := fun p : List Bool × List NnfTok => p.1)
      (list := fun p : List Bool × List NnfTok => p.2.reverse) (init := fun _ => [])
      (step := evalNnfStep) (by polytime) (by polytime)
      (by polytime) pt_evalNnfStep (growth := fun _ => 1) (.const 1) fun p stk tok _ => ?_
    simp only [encBits_apply, evalNnfStep]
    split_ifs <;> (cases stk with | nil => simp | cons _ r => cases r <;> simp)
  polytime [evalNnfToks]

@[fun_prop]
private theorem pt_varsOfNnfToks :
    ComputableInPolyTime varsOfNnfToks encNnfToks (encList encNat) := by
  unfold varsOfNnfToks
  refine eraseDupsByWithInput ?_ (decide_eq' (fst _ _).snd' (snd _ _))
  polytime

@[fun_prop]
private theorem pt_substTok :
    ComputableInPolyTime (fun p : List (ℕ × Bool) × NnfTok => substTok p.1 p.2)
      (encProd (encList (encProd encNat encBool)) encNnfTok) encNnfTok := by
  have heq : (fun p : List (ℕ × Bool) × NnfTok => substTok p.1 p.2) = fun p =>
      if p.2.tag = 0 || p.2.tag = 1 then
        (p.1.find? fun q => decide (q.1 = p.2.varIdx)).elim p.2 fun q =>
          if q.2 == decide (p.2.tag = 1) then ⟨3, 0⟩ else ⟨2, 0⟩
      else p.2 := by
    funext ⟨rho, t⟩
    dsimp only [substTok]
    by_cases h1 : (decide (t.tag = 0) || decide (t.tag = 1)) = true
    · simp only [h1, ↓reduceIte]
      cases rho.find? (fun q => decide (q.1 = t.varIdx)) <;> simp
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
  rw [heq]; polytime

@[fun_prop]
private theorem pt_restrictNnfToks :
    ComputableInPolyTime (fun p : List (ℕ × Bool) × List NnfTok => restrictNnfToks p.1 p.2)
      (encProd (encList (encProd encNat encBool)) encNnfToks) encNnfToks := by
  polytime [restrictNnfToks]

@[fun_prop]
private theorem pt_renameNnfToks :
    ComputableInPolyTime (fun p : List ℕ × List NnfTok => renameNnfToks p.1 p.2)
      (encProd (encList encNat) encNnfToks) encNnfToks := by
  have htok : ComputableInPolyTime (fun p : List ℕ × NnfTok => renameTok p.1 p.2)
      (encProd (encList encNat) encNnfTok) encNnfTok := by
    unfold renameTok
    have _ : ComputableInPolyTime (fun p : List ℕ × NnfTok => p.1.idxOf p.2.varIdx)
        (encProd (encList encNat) encNnfTok) encNat :=
      unary_to_binary.comp (idxOfWithInput (fst _ _) (by polytime))
    polytime
  polytime [renameNnfToks]

@[fun_prop]
private theorem pt_unrenameNnfToks :
    ComputableInPolyTime (fun p : List ℕ × List NnfTok => unrenameNnfToks p.1 p.2)
      (encProd (encList encNat) encNnfToks) encNnfToks := by
  have htok : ComputableInPolyTime (fun p : List ℕ × NnfTok => unrenameTok p.1 p.2)
      (encProd (encList encNat) encNnfTok) encNnfTok := by
    unfold unrenameTok
    have _ : ComputableInPolyTime (fun p : List ℕ × NnfTok => p.1.getD p.2.varIdx 0)
        (encProd (encList encNat) encNnfTok) encNat :=
      listGetD_binary 0 (fst _ _) (encNnfTok_varIdx_polyTime (snd _ _))
    polytime
  polytime [unrenameNnfToks]

/-! ### Small-subformula canonicalizer (`buildMinNnfTable`) -/

@[fun_prop]
private theorem pt_ttAnd :
    ComputableInPolyTime (fun p : List Bool × List Bool => ttAnd p.1 p.2)
      (encProd encBits encBits) encBits :=
  bitsZipWithInput (· && ·) (fst _ _) (snd _ _)

@[fun_prop]
private theorem pt_ttOr :
    ComputableInPolyTime (fun p : List Bool × List Bool => ttOr p.1 p.2)
      (encProd encBits encBits) encBits :=
  bitsZipWithInput (· || ·) (fst _ _) (snd _ _)

@[fun_prop]
private theorem pt_enumList_talK :
    ComputableInPolyTime (fun n : ℕ => BitString.enumList (2 * talK n))
      encUnary (encList encBits) := by
  refine bitsEnumList (by polytime) (size := fun n => (n + 4) * (2 * (n + 4) + 1)) (by fun_prop)
    fun n => ?_
  have h1 := two_pow_two_mul_talK_le n
  have h2 : 2 * talK n ≤ n + 4 := by
    have := @Nat.lt_two_pow_self (2 * talK n); omega
  simp only [encUnary_apply, List.length_replicate]
  exact Nat.mul_le_mul h1 (by omega)

@[fun_prop]
private theorem pt_nnfTruthTable_talK :
    ComputableInPolyTime (fun p : ℕ × List NnfTok => nnfTruthTable (2 * talK p.1) p.2)
      (encProd encUnary encNnfToks) encBits := by
  unfold nnfTruthTable
  have henum : ComputableInPolyTime (fun p : ℕ × List NnfTok => BitString.enumList (2 * talK p.1))
      (encProd encUnary encNnfToks) (encList encBits) :=
    pt_enumList_talK.comp (by polytime)
  exact mapToBitsWithInput henum (by polytime)

@[fun_prop]
private theorem pt_minNnfLevelCandidates :
    ComputableInPolyTime
      (fun p : List MinNnfEntry × ℕ => minNnfLevelCandidates p.1 p.2)
      (encProd (encList encMinNnfEntry) encUnary) (encList encMinNnfEntry) := by
  polytime [minNnfLevelCandidates]

@[fun_prop]
private theorem pt_minNnfStep :
    ComputableInPolyTime
      (fun p : (ℕ × List MinNnfEntry) × ℕ => minNnfStep p.1.1 p.1.2 p.2)
      (encProd (encProd encUnary (encList encMinNnfEntry)) encUnary) (encList encMinNnfEntry) := by
  unfold minNnfStep
  have hfresh : ComputableInPolyTime
      (fun p : (ℕ × List MinNnfEntry) × ℕ =>
        (minNnfLevelCandidates p.1.2 p.2).filter fun e =>
          !(p.1.2.any fun s => decide (s.tt = e.tt)))
      (encProd (encProd encUnary (encList encMinNnfEntry)) encUnary) (encList encMinNnfEntry) := by
    polytime
  have hdedup : ComputableInPolyTime
      (fun p : (ℕ × List MinNnfEntry) × ℕ =>
        ((minNnfLevelCandidates p.1.2 p.2).filter fun e =>
          !(p.1.2.any fun s => decide (s.tt = e.tt))).eraseDupsBy fun a b => decide (a.tt = b.tt))
      (encProd (encProd encUnary (encList encMinNnfEntry)) encUnary) (encList encMinNnfEntry) :=
    eraseDupsByWithInput hfresh (by polytime)
  exact listTakeWithInput (listAppend' (fst _ _).snd' hdedup) (fst _ _).fst'

private def MinNnfEntryOK (n : ℕ) (e : MinNnfEntry) : Prop :=
  e.tt.length ≤ n + 4 ∧ e.leafSz ≤ n + 4 ∧
  e.toks.length ≤ max 1 (2 * e.leafSz - 1) ∧ ∀ t ∈ e.toks, t.tag ≤ 5 ∧ t.varIdx ≤ n + 4

private theorem minNnfEntryOK_enc_le {n : ℕ} {e : MinNnfEntry} (he : MinNnfEntryOK n e) :
    (encMinNnfEntry e).length ≤ 10 * (n + 4) ^ 2 + 100 * (n + 4) + 100 := by
  obtain ⟨htt, hsz, hlen, htok⟩ := he
  have htl : (encNnfToks e.toks).length ≤ (2 * (n + 4) + 1) * (2 * (n + 15) + 1) := by
    refine length_encList_le_mul encNnfTok (by omega) fun t ht => ?_
    obtain ⟨h1, h2⟩ := htok t ht
    have hvs := Nat.size_le_self t.varIdx
    rw [length_encNnfTok]; omega
  have henc : (encMinNnfEntry e).length =
      2 * e.tt.length + 1 + (2 * e.leafSz + 1 + (encNnfToks e.toks).length) := by
    simp only [encMinNnfEntry_apply, encMinNnfEntryFields, length_encProd, encBits_apply,
      encUnary_apply, List.length_replicate]
  nlinarith

private theorem minNnfStep_inv (n ℓ : ℕ) (seen : List MinNnfEntry) (hℓ : ℓ ≤ 2 * talK n)
    (hseen : ∀ e ∈ seen, MinNnfEntryOK n e) :
    (minNnfStep (n + 64) seen ℓ).length ≤ n + 64 ∧
    ∀ e ∈ minNnfStep (n + 64) seen ℓ, MinNnfEntryOK n e := by
  have hk : 2 * talK n ≤ n + 4 := by
    have := two_pow_two_mul_talK_le n; have := @Nat.lt_two_pow_self (2 * talK n); omega
  refine ⟨by unfold minNnfStep; simp, fun e he => ?_⟩
  unfold minNnfStep at he
  rcases List.mem_append.1 (List.mem_of_mem_take he) with hs | hd
  · exact hseen e hs
  · have hcand : e ∈ minNnfLevelCandidates seen ℓ :=
      (List.mem_filter.1 (List.eraseDupsBy_sublist.subset hd)).1
    unfold minNnfLevelCandidates at hcand
    obtain ⟨ℓ₁, hℓ₁r, hcand⟩ := List.mem_flatMap.1 hcand
    have hℓ₁_lt : ℓ₁ < ℓ := List.mem_range.1 hℓ₁r
    split_ifs at hcand with h0
    · simp at hcand
    · obtain ⟨e₁, he₁, hcand⟩ := List.mem_flatMap.1 hcand
      obtain ⟨e₂, he₂, hmem2⟩ := List.mem_flatMap.1 hcand
      have h1s : e₁.leafSz = ℓ₁ := of_decide_eq_true (List.mem_filter.1 he₁).2
      have h2s : e₂.leafSz = ℓ - ℓ₁ := of_decide_eq_true (List.mem_filter.1 he₂).2
      obtain ⟨h1t, _, h1l, h1k⟩ := hseen e₁ (List.mem_filter.1 he₁).1
      obtain ⟨h2t, _, h2l, h2k⟩ := hseen e₂ (List.mem_filter.1 he₂).1
      have hlen_c : e₁.toks.length + e₂.toks.length + 1 ≤ max 1 (2 * ℓ - 1) := by
        rw [h1s] at h1l; rw [h2s] at h2l; omega
      have hcomb (tag : ℕ) (htag : tag ≤ 5) (tt : List Bool) (htt : tt.length ≤ n + 4) :
          MinNnfEntryOK n ⟨tt, ℓ, ⟨tag, 0⟩ :: e₁.toks ++ e₂.toks⟩ := by
        refine ⟨htt, by dsimp only; omega,
          by simp only [List.length_cons, List.length_append]; omega, fun t ht => ?_⟩
        simp only [List.cons_append, List.mem_cons, List.mem_append] at ht
        rcases ht with rfl | ht | ht
        · exact ⟨htag, by simp⟩
        · exact h1k t ht
        · exact h2k t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem2
      rcases hmem2 with rfl | rfl
      · exact hcomb 4 (by decide) _ (by simp only [ttAnd, List.length_zipWith]; omega)
      · exact hcomb 5 (by decide) _ (by simp only [ttOr, List.length_zipWith]; omega)

@[fun_prop]
theorem pt_buildMinNnfTable_talK :
    ComputableInPolyTime (fun n : ℕ => buildMinNnfTable (2 * talK n) (n + 64))
      encUnary (encList encMinNnfEntry) := by
  have hpow : ComputableInPolyTime (fun n : ℕ => 2 ^ (2 * talK n)) encUnary encUnary :=
    ((length encBits).comp pt_enumList_talK).of_enc_eq fun n => by simp [BitString.length_enumList]
  let base0Fn : ℕ → List MinNnfEntry := fun n =>
    [⟨List.replicate (2 ^ (2 * talK n)) false, 0, [⟨2, 0⟩]⟩,
     ⟨List.replicate (2 ^ (2 * talK n)) true, 0, [⟨3, 0⟩]⟩]
  let base1Fn : ℕ → List MinNnfEntry := fun n =>
    (List.range (2 * talK n)).flatMap fun j =>
      [⟨nnfTruthTable (2 * talK n) [⟨0, j⟩], 1, [⟨0, j⟩]⟩,
       ⟨nnfTruthTable (2 * talK n) [⟨1, j⟩], 1, [⟨1, j⟩]⟩]
  have hbase0 : ComputableInPolyTime base0Fn encUnary (encList encMinNnfEntry) := by
    have _ : ComputableInPolyTime (fun n => List.replicate (2 ^ (2 * talK n)) false)
        encUnary encBits := (bitsReplicate false).comp hpow
    have _ : ComputableInPolyTime (fun n => List.replicate (2 ^ (2 * talK n)) true)
        encUnary encBits := (bitsReplicate true).comp hpow
    polytime [base0Fn]
  have hbase1 : ComputableInPolyTime base1Fn encUnary (encList encMinNnfEntry) := by
    refine flatMapWithInput (range.comp (by polytime)) ?_
    have hj : ComputableInPolyTime (fun p : ℕ × ℕ => p.2)
        (encProd encUnary encUnary) encNat := unary_to_binary.comp (snd _ _)
    have ht0 : ComputableInPolyTime (fun p : ℕ × ℕ => ([⟨0, p.2⟩] : List NnfTok))
        (encProd encUnary encUnary) encNnfToks := by polytime
    have ht1 : ComputableInPolyTime (fun p : ℕ × ℕ => ([⟨1, p.2⟩] : List NnfTok))
        (encProd encUnary encUnary) encNnfToks := by polytime
    have _ := pt_nnfTruthTable_talK.comp ((fst _ _).prod ht0)
    have _ := pt_nnfTruthTable_talK.comp ((fst _ _).prod ht1)
    polytime
  have hinit : ComputableInPolyTime
      (fun n : ℕ => ((base0Fn n ++ base1Fn n).eraseDupsBy fun a b => decide (a.tt = b.tt)).take
        (n + 64)) encUnary (encList encMinNnfEntry) :=
    listTakeWithInput
      (eraseDupsByWithInput (listAppend' hbase0 hbase1) (by polytime)) (by polytime)
  unfold buildMinNnfTable
  refine foldlWith_inv (par := fun n : ℕ => n + 64)
    (list := fun n : ℕ => (List.range (2 * talK n + 1)).drop 2)
    (step := minNnfStep) (by polytime) (by polytime) hinit pt_minNnfStep
    (fun n acc => acc.length ≤ n + 64 ∧ ∀ e ∈ acc, MinNnfEntryOK n e)
    (fun n => ?_)
    (fun n acc ℓ hℓ hacc =>
      minNnfStep_inv n ℓ acc (by
        have := List.mem_range.1 (List.mem_of_mem_drop hℓ)
        omega) hacc.2)
    (size := fun n => (n + 64) * (2 * (10 * (n + 4) ^ 2 + 100 * (n + 4) + 100) + 1))
    ((PolyBounded.of_polynomiallyBounded (fun n : ℕ => (encUnary n).length)
      (bound := fun k => (k + 64) * (2 * (10 * (k + 4) ^ 2 + 100 * (k + 4) + 100) + 1))
      (by fun_prop)).mono fun n => by simp [encUnary_apply])
    fun n acc hacc =>
      length_encList_le_mul encMinNnfEntry hacc.1 fun e he => minNnfEntryOK_enc_le (hacc.2 e he)
  have h2k : 2 * talK n ≤ n + 4 := by
    have := two_pow_two_mul_talK_le n
    have := @Nat.lt_two_pow_self (2 * talK n)
    omega
  refine ⟨by simp, fun e he => ?_⟩
  rcases List.mem_append.1 (List.eraseDupsBy_sublist.subset (List.mem_of_mem_take he)) with h0 | h1
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h0
    rcases h0 with rfl | rfl <;>
      exact ⟨by simp [two_pow_two_mul_talK_le], by simp, by simp, fun t ht =>
        (List.mem_singleton.1 ht) ▸ ⟨by decide, by simp⟩⟩
  · obtain ⟨j, hj, hmem⟩ := List.mem_flatMap.1 h1
    have hjlt : j < 2 * talK n := List.mem_range.1 hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl <;>
      exact ⟨by
        rw [length_nnfTruthTable]
        exact two_pow_two_mul_talK_le n, by simp, by simp, fun t ht =>
        (List.mem_singleton.1 ht) ▸ ⟨by simp, by
          simp
          omega⟩⟩

private theorem pt_canonFind_talK :
    ComputableInPolyTime
      (fun p : RoundEnv × List NnfTok =>
        p.1.table.find? fun e =>
          decide (e.tt = nnfTruthTable (2 * talK p.1.n) (renameNnfToks (varsOfNnfToks p.2) p.2)))
      (encProd encRoundEnv encNnfToks) (encOption encMinNnfEntry) := by
  have htt : ComputableInPolyTime
      (fun p : RoundEnv × List NnfTok =>
        nnfTruthTable (2 * talK p.1.n) (renameNnfToks (varsOfNnfToks p.2) p.2))
      (encProd encRoundEnv encNnfToks) encBits :=
    pt_nnfTruthTable_talK.comp
      ((encRoundEnv_n_polyTime (fst encRoundEnv encNnfToks)).prod
        (by polytime : ComputableInPolyTime
          (fun p : RoundEnv × List NnfTok => renameNnfToks (varsOfNnfToks p.2) p.2)
          (encProd encRoundEnv encNnfToks) encNnfToks))
  exact findWithInput (encRoundEnv_table_polyTime (fst _ _))
    (decide_eq' (encMinNnfEntry_tt_polyTime (snd _ _)) (htt.comp (fst _ _)))

@[fun_prop]
private theorem pt_canonWithTable_talK :
    ComputableInPolyTime
      (fun p : RoundEnv × List NnfTok => canonWithTable (2 * talK p.1.n) p.1.table p.2)
      (encProd encRoundEnv encNnfToks) encNnfToks := by
  have hbody : ComputableInPolyTime
      (fun r : (RoundEnv × List NnfTok) × MinNnfEntry =>
        unrenameNnfToks (varsOfNnfToks r.1.2) r.2.toks)
      (encProd (encProd encRoundEnv encNnfToks) encMinNnfEntry) encNnfToks := by
    polytime
  exact (optionElimWithInput
    (body := fun (p : RoundEnv × List NnfTok) (e : MinNnfEntry) =>
      unrenameNnfToks (varsOfNnfToks p.2) e.toks)
    pt_canonFind_talK (snd _ _) hbody).of_enc_eq fun ⟨env, toks⟩ => by
    dsimp only [canonWithTable]
    cases env.table.find? _ <;> rfl

@[fun_prop]
private theorem pt_canonLeafSize_talK :
    ComputableInPolyTime
      (fun p : RoundEnv × List NnfTok => canonLeafSize (2 * talK p.1.n) p.1.table p.2)
      (encProd encRoundEnv encNnfToks) encUnary := by
  have hnone : ComputableInPolyTime (fun p : RoundEnv × List NnfTok => leafCountToks p.2)
      (encProd encRoundEnv encNnfToks) encUnary := by polytime
  have hbody : ComputableInPolyTime
      (fun q : (RoundEnv × List NnfTok) × MinNnfEntry => q.2.leafSz)
      (encProd (encProd encRoundEnv encNnfToks) encMinNnfEntry) encUnary := by polytime
  refine (optionElimWithInput (body := fun (_ : RoundEnv × List NnfTok) (e : MinNnfEntry) =>
    e.leafSz) pt_canonFind_talK hnone hbody).of_enc_eq fun ⟨env, toks⟩ => ?_
  dsimp only [canonLeafSize]
  cases env.table.find? _ <;> rfl

/-! ### Macro-tree decomposition and canonicalizing reassembly -/

@[fun_prop]
private theorem pt_prefixSpan :
    ComputableInPolyTime prefixSpan encNnfToks encUnary := by
  have hstep : ComputableInPolyTime (fun p : (ℕ × ℕ) × NnfTok => prefixSpanStep p.1 p.2)
      (encProd (encProd encUnary encUnary) encNnfTok) (encProd encUnary encUnary) := by
    polytime [prefixSpanStep]
  have hfold : ComputableInPolyTime (fun toks : List NnfTok => toks.foldl prefixSpanStep (1, 0))
      encNnfToks (encProd encUnary encUnary) := by
    refine foldl_of_bounded_growth (encA := encNnfTok) (encL := encNnfToks) (growth := 3)
      id' (const (1, 0)) hstep fun st tok => ?_
    unfold prefixSpanStep
    split_ifs <;> enc_len
  exact hfold.snd'

private theorem pt_spineWalkStep :
    ComputableInPolyTime (fun p : ℕ × SpineState => spineWalkStep p.1 p.2)
      (encProd encUnary encSpineState) encSpineState := by
  have heq : (fun p : ℕ × SpineState => spineWalkStep p.1 p.2) = fun p =>
      let k := p.1; let st := p.2
      if st.done then st
      else if st.cur.isEmpty then
        ⟨true, false, st.isOr, st.ctxL, st.ctxR, st.cur, [], st.u2⟩
      else
        let op := st.cur.headD ⟨0, 0⟩
        let rest := st.cur.tail
        if op.tag = 4 || op.tag = 5 then
          let sp := prefixSpan rest
          let a := rest.take sp
          let b := rest.drop sp
          let la := leafCountToks a
          let lb := leafCountToks b
          let lc := leafCountToks st.ctxL + leafCountToks st.ctxR
          if k < la && k < lb then
            ⟨true, true, decide (op.tag = 5), st.ctxL, st.ctxR, st.cur, a, b⟩
          else if la ≤ k then
            let ctxL' := st.ctxL ++ (op :: a)
            if lc + la ≤ k then
              ⟨st.done, st.isBranch, st.isOr, ctxL', st.ctxR, b, st.u1, st.u2⟩
            else ⟨true, false, st.isOr, ctxL', st.ctxR, st.cur, b, st.u2⟩
          else
            let ctxL' := st.ctxL ++ [op]
            let ctxR' := b ++ st.ctxR
            if lc + lb ≤ k then
              ⟨st.done, st.isBranch, st.isOr, ctxL', ctxR', a, st.u1, st.u2⟩
            else ⟨true, false, st.isOr, ctxL', ctxR', st.cur, a, st.u2⟩
        else ⟨true, false, st.isOr, st.ctxL, st.ctxR, st.cur, st.cur, st.u2⟩ := by
    funext ⟨k, st⟩
    cases st with
    | mk done isBr isOr ctxL ctxR cur u1 u2 =>
      dsimp only [spineWalkStep]
      cases done
      · cases cur <;> rfl
      · rfl
  rw [heq]; polytime

@[fun_prop]
private theorem pt_heavySpineToks :
    ComputableInPolyTime (fun p : ℕ × List NnfTok => heavySpineToks p.1 p.2)
      (encProd encUnary encNnfToks) encSpineState := by
  unfold heavySpineToks
  refine iterateWith (par := Prod.fst) (count := fun p => p.2.length)
    (init := fun p => ⟨false, false, false, [], [], p.2, [], []⟩)
    (step := spineWalkStep) (fst _ _) ((length encNnfTok).comp (snd _ _))
    (by polytime) pt_spineWalkStep
    (bound := fun p => let L := (encProd encUnary encNnfToks p).length
      20 + 20 * (L * (2 * L + 1)))
    (PolyBounded.of_polynomiallyBounded (fun p => (encProd encUnary encNnfToks p).length)
      (bound := fun L => 20 + 20 * (L * (2 * L + 1))) (by fun_prop))
    fun p i _ => ?_
  set L := (encProd encUnary encNnfToks p).length with hL_def
  have hL2 : (encNnfToks p.2).length ≤ L := by rw [hL_def]; enc_len
  have hlen_p2 : p.2.length ≤ L :=
    (SizedListEncoding.length_le (encA := encNnfTok) (encL := encNnfToks) p.2).trans hL2
  have htok_p2 : ∀ t ∈ p.2, (encNnfTok t).length ≤ L := fun t ht =>
    (SizedListEncoding.length_elem_le (encA := encNnfTok) (encL := encNnfToks) p.2 t ht).trans hL2
  obtain ⟨_, hLR, hcurLen, hu1, hu2, h1, h2, h3, h4, h5⟩ := spineWalkStep_bounds p.1 p.2 i
  set st := (spineWalkStep p.1)^[i] ⟨false, false, false, [], [], p.2, [], []⟩
  have hb (xs : List NnfTok) (hxl : xs.length ≤ p.2.length) (hxm : ∀ t ∈ xs, t ∈ p.2) :
      (encNnfToks xs).length ≤ L * (2 * L + 1) :=
    length_encList_le_mul encNnfTok (hxl.trans hlen_p2) fun t ht => htok_p2 t (hxm t ht)
  have e1 := hb st.ctxL (by omega) h1
  have e2 := hb st.ctxR (by omega) h2
  have e3 := hb st.cur hcurLen h3
  have e4 := hb st.u1 hu1 h4
  have e5 := hb st.u2 hu2 h5
  enc_len [encSpineState_apply, encSpineStateFields]

private theorem pt_macroDecompStep :
    ComputableInPolyTime
      (fun p : ℕ × (List MacroTok × List MacroTok) => macroDecompStep p.1 p.2)
      (encProd encUnary (encProd (encList encMacroTok) (encList encMacroTok)))
      (encProd (encList encMacroTok) (encList encMacroTok)) := by
  have heq : (fun p : ℕ × (List MacroTok × List MacroTok) => macroDecompStep p.1 p.2) = fun p =>
      let k := p.1; let st := p.2
      if st.2.isEmpty then st
      else
        let item := st.2.headD default
        let rest := st.2.tail
        if item.tag ≠ 0 || leafCountToks item.comp ≤ 2 * k then (st.1 ++ [item], rest)
        else
          let sp := heavySpineToks k item.comp
          let b0 := simplifyNnfToks (sp.ctxL ++ [⟨2, 0⟩] ++ sp.ctxR)
          let b1 := simplifyNnfToks (sp.ctxL ++ [⟨3, 0⟩] ++ sp.ctxR)
          if sp.isBranch then
            let opTok : MacroTok := if sp.isOr then ⟨2, []⟩ else ⟨1, []⟩
            (st.1, ⟨2, []⟩ :: ⟨1, []⟩ :: opTok :: ⟨0, sp.u1⟩ :: ⟨0, sp.u2⟩ ::
              ⟨0, b1⟩ :: ⟨0, b0⟩ :: rest)
          else (st.1, ⟨2, []⟩ :: ⟨1, []⟩ :: ⟨0, sp.u1⟩ :: ⟨0, b1⟩ :: ⟨0, b0⟩ :: rest) := by
    funext ⟨k, out, work⟩; cases work <;> rfl
  rw [heq]; polytime

private theorem macroDecompStep_inv (k : ℕ) (toks : List NnfTok) {B : ℕ}
    (hB : ∀ t ∈ toks, (encNnfTok t).length ≤ B) (i : ℕ) :
    let st := (macroDecompStep k)^[i] ([], [⟨0, toks⟩])
    st.1.length + st.2.length ≤ 1 + 6 * i ∧
    ∀ m ∈ st.1 ++ st.2, m.tag ≤ 2 ∧ m.comp.length ≤ max 1 toks.length + i ∧
      ∀ t ∈ m.comp, (encNnfTok t).length ≤ B + 11 := by
  induction i with
  | zero =>
    refine ⟨by simp, fun m hm => ?_⟩
    simp only [Function.iterate_zero, id_eq, List.nil_append, List.mem_singleton] at hm
    subst hm
    exact ⟨by simp, by simp, fun t ht => (hB t ht).trans (by omega)⟩
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    set st := (macroDecompStep k)^[i] ([], [⟨0, toks⟩])
    obtain ⟨hl, hm⟩ := ih
    dsimp only [macroDecompStep]
    cases hwork : st.2 with
    | nil =>
      exact ⟨by simp [hwork] at hl ⊢; omega, fun m hmem => by
        obtain ⟨h1, h2, h3⟩ := hm m (by simpa [hwork] using hmem)
        exact ⟨h1, by omega, h3⟩⟩
    | cons item rest =>
      rw [hwork] at hl hm
      have hitem := hm item (List.mem_append_right _ (List.mem_cons_self ..))
      have hrest (m : MacroTok) (hmem : m ∈ st.1 ++ rest) :
          m.tag ≤ 2 ∧ m.comp.length ≤ max 1 toks.length + (i + 1) ∧
          ∀ t ∈ m.comp, (encNnfTok t).length ≤ B + 11 := by
        obtain ⟨a, b, c⟩ := hm m (by
          rcases List.mem_append.1 hmem with h1 | h2
          · exact List.mem_append_left _ h1
          · exact List.mem_append_right _ (List.mem_cons_of_mem _ h2))
        exact ⟨a, by omega, c⟩
      by_cases hleaf : (item.tag ≠ 0 || leafCountToks item.comp ≤ 2 * k) = true
      · simp only [hleaf, ↓reduceIte]
        refine ⟨by simp at hl ⊢; omega, fun m hmem => ?_⟩
        simp only [List.append_assoc, List.singleton_append, List.mem_append, List.mem_cons] at hmem
        rcases hmem with h1 | rfl | h2
        · exact hrest m (List.mem_append_left _ h1)
        · exact ⟨hitem.1, by omega, hitem.2.2⟩
        · exact hrest m (List.mem_append_right _ h2)
      · simp only [hleaf, Bool.false_eq_true, ↓reduceIte]
        set sp := heavySpineToks k item.comp
        obtain ⟨_, hspLR, _, hspu1, hspu2, hspL, hspR, _, hspU1, hspU2⟩ :=
          spineWalkStep_bounds k item.comp item.comp.length
        have hitemLen : item.comp.length ≤ max 1 toks.length + i := hitem.2.1
        have hspLR' : sp.ctxL.length + sp.ctxR.length ≤ item.comp.length := hspLR
        have hspu1' : sp.u1.length ≤ item.comp.length := hspu1
        have hspu2' : sp.u2.length ≤ item.comp.length := hspu2
        have hsp_b (c : NnfTok) (hc : c.tag ≤ 5) (hv : c.varIdx = 0) :
            let b := simplifyNnfToks (sp.ctxL ++ [c] ++ sp.ctxR)
            b.length ≤ max 1 toks.length + (i + 1) ∧
            ∀ t ∈ b, (encNnfTok t).length ≤ B + 11 := by
          have hl1 : (sp.ctxL ++ [c] ++ sp.ctxR).length ≤ item.comp.length + 1 := by
            simp only [List.length_append, List.length_singleton]; omega
          have ht_in : ∀ t ∈ sp.ctxL ++ [c] ++ sp.ctxR, (encNnfTok t).length ≤ B + 11 := by
            intro t ht
            simp only [List.mem_append, List.mem_singleton] at ht
            rcases ht with (ht | rfl) | ht
            · exact hitem.2.2 t (hspL t ht)
            · rw [length_encNnfTok, hv]; simp only [Nat.size_zero]; omega
            · exact hitem.2.2 t (hspR t ht)
          exact ⟨(length_simplifyNnfToks_le _).trans (by omega),
            fun t ht => (mem_simplifyNnfToks_enc_le _ ht_in t ht).trans (by omega)⟩
        obtain ⟨hb0l, hb0t⟩ := hsp_b ⟨2, 0⟩ (by decide) rfl
        obtain ⟨hb1l, hb1t⟩ := hsp_b ⟨3, 0⟩ (by decide) rfl
        have hnil (tag : ℕ) (ht : tag ≤ 2) :
            tag ≤ 2 ∧ ([] : List NnfTok).length ≤ max 1 toks.length + (i + 1) ∧
            ∀ t ∈ ([] : List NnfTok), (encNnfTok t).length ≤ B + 11 :=
          ⟨ht, by simp, fun _ h => by simp at h⟩
        by_cases hbr : sp.isBranch = true
        · simp only [hbr, ↓reduceIte]
          refine ⟨by simp at hl ⊢; omega, fun m hmem => ?_⟩
          rcases List.mem_append.1 hmem with h1 | h2
          · exact hrest m (List.mem_append_left _ h1)
          · simp only [List.mem_cons] at h2
            rcases h2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | h2
            · exact hnil 2 (by decide)
            · exact hnil 1 (by decide)
            · by_cases hor : sp.isOr = true <;>
                simp only [hor, ↓reduceIte, Bool.false_eq_true] <;> exact hnil _ (by decide)
            · exact ⟨by simp, by simp only; omega, fun t ht => hitem.2.2 t (hspU1 t ht)⟩
            · exact ⟨by simp, by simp only; omega, fun t ht => hitem.2.2 t (hspU2 t ht)⟩
            · exact ⟨by simp, hb1l, hb1t⟩
            · exact ⟨by simp, hb0l, hb0t⟩
            · exact hrest m (List.mem_append_right _ h2)
        · simp only [hbr, Bool.false_eq_true, ↓reduceIte]
          refine ⟨by simp at hl ⊢; omega, fun m hmem => ?_⟩
          rcases List.mem_append.1 hmem with h1 | h2
          · exact hrest m (List.mem_append_left _ h1)
          · simp only [List.mem_cons] at h2
            rcases h2 with rfl | rfl | rfl | rfl | rfl | h2
            · exact hnil 2 (by decide)
            · exact hnil 1 (by decide)
            · exact ⟨by simp, by simp only; omega, fun t ht => hitem.2.2 t (hspU1 t ht)⟩
            · exact ⟨by simp, hb1l, hb1t⟩
            · exact ⟨by simp, hb0l, hb0t⟩
            · exact hrest m (List.mem_append_right _ h2)

@[fun_prop]
private theorem pt_macroTreeDecompToks :
    ComputableInPolyTime (fun p : ℕ × List NnfTok => macroTreeDecompToks p.1 p.2)
      (encProd encUnary encNnfToks) (encList encMacroTok) := by
  unfold macroTreeDecompToks
  refine (iterateWith (par := Prod.fst) (count := fun p => 20 * leafCountToks p.2 + 2)
    (init := fun p => ([], [⟨0, p.2⟩])) (step := macroDecompStep)
    (fst _ _) (by polytime) (by polytime) pt_macroDecompStep
    (bound := fun p => let L := (encProd encUnary encNnfToks p).length
      3 * ((120 * L + 20) * (2 * (5 + (21 * L + 10) * (2 * (L + 11) + 1)) + 1)) + 5)
    (PolyBounded.of_polynomiallyBounded
      (fun p : ℕ × List NnfTok => (encProd encUnary encNnfToks p).length)
      (bound := fun L =>
        3 * ((120 * L + 20) * (2 * (5 + (21 * L + 10) * (2 * (L + 11) + 1)) + 1)) + 5)
      (by fun_prop))
    fun p i hi => ?_).fst'
  set L := (encProd encUnary encNnfToks p).length with hL_def
  have hL2 : (encNnfToks p.2).length ≤ L := by rw [hL_def]; enc_len
  have hlen_p2 : p.2.length ≤ L :=
    (SizedListEncoding.length_le (encA := encNnfTok) (encL := encNnfToks) p.2).trans hL2
  have hlc_le : leafCountToks p.2 ≤ p.2.length := List.countP_le_length
  have hi_le : i ≤ 20 * L + 2 := by omega
  have htok_p2 : ∀ t ∈ p.2, (encNnfTok t).length ≤ L := fun t ht =>
    (SizedListEncoding.length_elem_le (encA := encNnfTok) (encL := encNnfToks) p.2 t ht).trans hL2
  obtain ⟨hsl, hsm⟩ := macroDecompStep_inv p.1 p.2 htok_p2 i
  set st := (macroDecompStep p.1)^[i] ([], [⟨0, p.2⟩])
  have hb_list (xs : List MacroTok) (hxl : xs.length ≤ 120 * L + 20)
      (hxm : ∀ m ∈ xs, m ∈ st.1 ++ st.2) :
      (encList encMacroTok xs).length ≤
        (120 * L + 20) * (2 * (5 + (21 * L + 10) * (2 * (L + 11) + 1)) + 1) := by
    refine length_encList_le_mul encMacroTok hxl fun m hm => ?_
    obtain ⟨ht, hc, hct⟩ := hsm m (hxm m hm)
    have hcl : (encNnfToks m.comp).length ≤ (21 * L + 10) * (2 * (L + 11) + 1) :=
      length_encList_le_mul encNnfTok (by omega) hct
    enc_len [encMacroTok_apply, encMacroTokFields]
  have e1 := hb_list st.1 (by omega) fun m hm => List.mem_append_left _ hm
  have e2 := hb_list st.2 (by omega) fun m hm => List.mem_append_right _ hm
  enc_len

@[fun_prop]
private theorem pt_macroLeafComps :
    ComputableInPolyTime macroLeafComps (encList encMacroTok) (encList encNnfToks) := by
  polytime [macroLeafComps]

private theorem pt_reassembleMacroTok_talK :
    ComputableInPolyTime
      (fun q : TableDec × MacroTok =>
        reassembleMacroTok (2 * talK q.1.n) q.1.table q.1.dec q.2)
      (encProd encTableDec encMacroTok) encNnfToks := by
  have hrest : ComputableInPolyTime
      (fun q : TableDec × MacroTok => restrictNnfToks q.1.dec q.2.comp)
      (encProd encTableDec encMacroTok) encNnfToks := by polytime
  have hcan : ComputableInPolyTime
      (fun q : TableDec × MacroTok =>
        canonWithTable (2 * talK q.1.n) q.1.table (restrictNnfToks q.1.dec q.2.comp))
      (encProd encTableDec encMacroTok) encNnfToks :=
    (pt_canonWithTable_talK.comp
      ((encRoundEnv_mk_polyTime (encTableDec_n_polyTime (fst _ _))
        (encTableDec_table_polyTime (fst _ _))).prod hrest)).of_enc_eq fun _ => rfl
  have hcond0 : ComputableInPolyTime (fun q : TableDec × MacroTok => decide (q.2.tag = 0))
      (encProd encTableDec encMacroTok) encBool := by polytime
  have hcond1 : ComputableInPolyTime (fun q : TableDec × MacroTok => decide (q.2.tag = 1))
      (encProd encTableDec encMacroTok) encBool := by polytime
  exact (hcond0.ite hcan (hcond1.ite (const [⟨4, 0⟩]) (const [⟨5, 0⟩]))).of_enc_eq fun q =>
    congrArg encNnfToks (by
      simp only [reassembleMacroTok]
      by_cases h0 : q.2.tag = 0
      · simp [h0]
      · by_cases h1 : q.2.tag = 1 <;> simp [h0, h1])

private theorem pt_reassembleMacroTree_talK :
    ComputableInPolyTime
      (fun p : TableDec × List MacroTok =>
        reassembleMacroTree (2 * talK p.1.n) p.1.table p.1.dec p.2)
      (encProd encTableDec (encList encMacroTok)) encNnfToks := by
  unfold reassembleMacroTree
  have harg : ComputableInPolyTime
      (fun q : (TableDec × List MacroTok) × MacroTok => (q.1.1, q.2))
      (encProd (encProd encTableDec (encList encMacroTok)) encMacroTok)
      (encProd encTableDec encMacroTok) := by polytime
  have htok : ComputableInPolyTime
      (fun q : (TableDec × List MacroTok) × MacroTok =>
        reassembleMacroTok (2 * talK q.1.1.n) q.1.1.table q.1.1.dec q.2)
      (encProd (encProd encTableDec (encList encMacroTok)) encMacroTok) encNnfToks :=
    pt_reassembleMacroTok_talK.comp harg
  exact pt_simplifyNnfToks.comp (flatMapWithInput (by polytime) htok)

/-! ### Conditional-expectation chooser and deterministic free-set selection -/

@[fun_prop]
private theorem pt_ternEnum_talK :
    ComputableInPolyTime (fun p : ℕ × ℕ => ternEnum (min p.1 (2 * talK p.2)))
      (encProd encUnary encUnary) (encList (encList encUnary)) := by
  let step : List (List ℕ) → List (List ℕ) :=
    fun l => l.flatMap fun s => [0 :: s, 1 :: s, 2 :: s]
  have hstep : ComputableInPolyTime step (encList (encList encUnary))
      (encList (encList encUnary)) := by
    polytime [step]
  have hit_eq (r : ℕ) : step^[r] [[]] = ternEnum r := by
    induction r with
    | zero => rfl
    | succ r ih => rw [Function.iterate_succ_apply', ih]; rfl
  have hlen_bound (r : ℕ) : (encList (encList encUnary) (ternEnum r)).length ≤
      3 ^ r * (2 * (r * 5) + 1) := by
    refine length_encList_le_mul (encList encUnary) (by rw [length_ternEnum]) fun t ht => ?_
    obtain ⟨htl, htc⟩ := mem_ternEnum_iff.1 ht
    exact length_encList_unary_le (b := 2) htl.le fun c hc => by
      rcases htc c hc with rfl | rfl | rfl <;> omega
  have h2k : ComputableInPolyTime (fun p : ℕ × ℕ => 2 * talK p.2)
      (encProd encUnary encUnary) encUnary := by polytime
  have hcnt : ComputableInPolyTime (fun p : ℕ × ℕ => min p.1 (2 * talK p.2))
      (encProd encUnary encUnary) encUnary :=
    unary_min.comp ((fst encUnary encUnary).prod h2k)
  have h := iterate (encIn := encProd encUnary encUnary)
    (count := fun p : ℕ × ℕ => min p.1 (2 * talK p.2))
    (init := fun _ => [[]]) (step := step) hcnt (const [[]]) hstep
    (bound := fun p => let L := (encProd encUnary encUnary p).length
      (L + 16) * (2 * ((2 * (L + 4)) * 5) + 1))
    (PolyBounded.of_polynomiallyBounded
      (fun p : ℕ × ℕ => (encProd encUnary encUnary p).length)
      (bound := fun L => (L + 16) * (2 * ((2 * (L + 4)) * 5) + 1)) (by fun_prop))
    fun p i hi => by
      rw [hit_eq]
      have h2k' : i ≤ 2 * talK p.2 := hi.trans (Nat.min_le_right _ _)
      have h3 : 3 ^ i ≤ p.2 + 16 :=
        (Nat.pow_le_pow_right (by decide) h2k').trans (three_pow_two_mul_talK_le p.2)
      have hp2 : p.2 ≤ (encProd encUnary encUnary p).length := by enc_len
      have hik : i ≤ 2 * (p.2 + 4) := h2k'.trans (by have := talK_le p.2; omega)
      exact (hlen_bound i).trans (Nat.mul_le_mul (by omega) (by omega))
  simpa only [hit_eq] using h

@[fun_prop]
private theorem pt_ternToPartial :
    ComputableInPolyTime (fun p : List ℕ × List ℕ => ternToPartial p.1 p.2)
      (encProd (encList encNat) (encList encUnary)) (encList (encProd encNat encBool)) := by
  polytime [ternToPartial]

@[fun_prop]
private theorem pt_coordWeight :
    ComputableInPolyTime
      (fun p : (ℕ × List (ℕ × Bool)) × (ℕ × ℕ) => coordWeight p.1.1 p.1.2 p.2.1 p.2.2)
      (encProd (encProd encUnary (encList (encProd encNat encBool))) (encProd encNat encUnary))
      encNat := by
  have heq : (fun p : (ℕ × List (ℕ × Bool)) × (ℕ × ℕ) => coordWeight p.1.1 p.1.2 p.2.1 p.2.2) =
      fun p =>
        (p.1.2.find? fun q => decide (q.1 = p.2.1)).elim
          (if p.2.2 = 0 then 2 else 2 ^ p.1.1 - 1)
          fun q =>
            if q.2 then (if p.2.2 = 0 then 2 ^ (p.1.1 + 1) else 0)
            else (if p.2.2 = 0 then 0 else 2 ^ p.1.1) := by
    funext ⟨⟨a, dec⟩, ⟨u, c⟩⟩
    dsimp only [coordWeight]
    cases dec.find? (fun q => decide (q.1 = u)) with
    | none => simp
    | some q => rcases q with ⟨_, b⟩; cases b <;> simp
  rw [heq]; polytime

@[fun_prop]
private theorem pt_ternWeight :
    ComputableInPolyTime
      (fun p : (ℕ × List (ℕ × Bool)) × (List ℕ × List ℕ) => ternWeight p.1.1 p.2.1 p.1.2 p.2.2)
      (encProd (encProd encUnary (encList (encProd encNat encBool)))
        (encProd (encList encNat) (encList encUnary)))
      encNat := by
  let encIn := encProd (encProd encUnary (encList (encProd encNat encBool)))
    (encProd (encList encNat) (encList encUnary))
  have hzip : ComputableInPolyTime
      (fun p : (ℕ × List (ℕ × Bool)) × (List ℕ × List ℕ) => p.2.1.zip p.2.2)
      encIn (encList (encProd encNat encUnary)) := by polytime
  have harg : ComputableInPolyTime
      (fun r : ((ℕ × List (ℕ × Bool)) × (List ℕ × List ℕ)) × (ℕ × ℕ) => (r.1.1, r.2))
      (encProd encIn (encProd encNat encUnary))
      (encProd (encProd encUnary (encList (encProd encNat encBool)))
        (encProd encNat encUnary)) := by polytime
  have hlist : ComputableInPolyTime
      (fun p : (ℕ × List (ℕ × Bool)) × (List ℕ × List ℕ) =>
        (p.2.1.zip p.2.2).map fun q => coordWeight p.1.1 p.1.2 q.1 q.2)
      encIn (encList encNat) :=
    mapWithInput hzip (pt_coordWeight.comp harg)
  have hcw (a : ℕ) (dec : List (ℕ × Bool)) (u c : ℕ) : coordWeight a dec u c ≤ 2 ^ (a + 1) := by
    have h1 : 2 ^ a ≤ 2 ^ (a + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : 2 ≤ 2 ^ (a + 1) := by
      simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 1 ≤ a + 1)
    unfold coordWeight
    cases dec.find? (fun q => decide (q.1 = u)) with
    | none =>
      dsimp only
      split_ifs <;> omega
    | some q =>
      rcases q with ⟨_, b⟩
      cases b <;> dsimp only <;> split_ifs <;> omega
  have hfold : ComputableInPolyTime
      (fun p : (ℕ × List (ℕ × Bool)) × (List ℕ × List ℕ) =>
        ((p.2.1.zip p.2.2).map fun q => coordWeight p.1.1 p.1.2 q.1 q.2).foldl (· * ·) 1)
      encIn encNat := by
    refine foldl' hlist (const 1) binary_mul
      (B := fun p => ((encIn p).length + 1) * ((encIn p).length + 1))
      (PolyBounded.of_polynomiallyBounded (fun p => (encIn p).length)
        (bound := fun L => (L + 1) * (L + 1)) (by fun_prop))
      fun p i _ => ?_
    set L := (encIn p).length with hL_def
    have ha_le : p.1.1 ≤ L := by
      rw [hL_def]
      enc_len [encIn]
    have hus_le : p.2.1.length ≤ L := by
      have h1 := SizedListEncoding.length_le (encA := encNat) (encL := encList encNat) p.2.1
      rw [hL_def]
      enc_len [encIn]
    set sub := ((p.2.1.zip p.2.2).map fun q => coordWeight p.1.1 p.1.2 q.1 q.2).take i
    have hval : sub.prod ≤ (2 ^ (p.1.1 + 1)) ^ p.2.1.length := by
      have h1 : sub.prod ≤ (2 ^ (p.1.1 + 1)) ^ sub.length :=
        List.prod_le_pow_length sub (2 ^ (p.1.1 + 1)) fun y hy => by
          obtain ⟨⟨u, c⟩, _, rfl⟩ := List.mem_map.1 (List.mem_of_mem_take hy)
          exact hcw p.1.1 p.1.2 u c
      exact h1.trans (Nat.pow_le_pow_right Nat.one_le_two_pow (by simp [sub]))
    rw [← List.prod_eq_foldl, encNat_apply, Nat.size_eq_bits_len]
    exact Nat.size_le.2 (lt_of_le_of_lt hval (by
      rw [← pow_mul]
      exact Nat.pow_lt_pow_right (by decide) (by nlinarith)))
  exact hfold.of_enc_eq fun _ => congrArg encNat List.prod_eq_foldl

@[fun_prop]
private theorem pt_compExpScaled_talK :
    ComputableInPolyTime
      (fun p : TableDec × List NnfTok =>
        compExpScaled (2 * talK p.1.n) p.1.table (talA p.1.n) p.1.dec p.2)
      (encProd encTableDec encNnfToks) encNat := by
  have heq : (fun p : TableDec × List NnfTok =>
      compExpScaled (2 * talK p.1.n) p.1.table (talA p.1.n) p.1.dec p.2) = fun p =>
      let us := (varsOfNnfToks p.2).take (2 * talK p.1.n)
      2 ^ ((talA p.1.n + 1) * (2 * talK p.1.n - us.length)) *
        ((ternEnum (min (varsOfNnfToks p.2).length (2 * talK p.1.n))).map fun t =>
          ternWeight (talA p.1.n) us p.1.dec t *
            canonLeafSize (2 * talK p.1.n) p.1.table
              (restrictNnfToks (ternToPartial us t) p.2)).sum := by
    funext ⟨td, toks⟩
    simp only [compExpScaled, List.length_take, Nat.min_comm]
  rw [heq]
  let encP := encProd encTableDec encNnfToks
  let encQ := encProd encP (encList encUnary)
  have htern : ComputableInPolyTime
      (fun p : TableDec × List NnfTok =>
        ternEnum (min (varsOfNnfToks p.2).length (2 * talK p.1.n)))
      encP (encList (encList encUnary)) :=
    pt_ternEnum_talK.comp
      (((length encNat).comp (pt_varsOfNnfToks.comp (snd _ _))).prod
        (encTableDec_n_polyTime (fst _ _)))
  have hrest : ComputableInPolyTime
      (fun q : (TableDec × List NnfTok) × List ℕ =>
        restrictNnfToks (ternToPartial ((varsOfNnfToks q.1.2).take (2 * talK q.1.1.n)) q.2) q.1.2)
      encQ encNnfToks := by polytime
  have hcl : ComputableInPolyTime
      (fun q : (TableDec × List NnfTok) × List ℕ =>
        canonLeafSize (2 * talK q.1.1.n) q.1.1.table
          (restrictNnfToks (ternToPartial ((varsOfNnfToks q.1.2).take (2 * talK q.1.1.n)) q.2)
            q.1.2))
      encQ encUnary :=
    (pt_canonLeafSize_talK.comp
      ((encRoundEnv_mk_polyTime (encTableDec_n_polyTime (fst _ _).fst')
        (encTableDec_table_polyTime (fst _ _).fst')).prod hrest)).of_enc_eq fun _ => rfl
  have hus : ComputableInPolyTime
      (fun q : (TableDec × List NnfTok) × List ℕ =>
        (varsOfNnfToks q.1.2).take (2 * talK q.1.1.n))
      encQ (encList encNat) := by polytime
  have htw : ComputableInPolyTime
      (fun q : (TableDec × List NnfTok) × List ℕ =>
        ternWeight (talA q.1.1.n) ((varsOfNnfToks q.1.2).take (2 * talK q.1.1.n)) q.1.1.dec q.2)
      encQ encNat :=
    pt_ternWeight.comp
      (((pt_talA.comp (encTableDec_n_polyTime (fst _ _).fst')).prod
        (encTableDec_dec_polyTime (fst _ _).fst')).prod (hus.prod (snd _ _)))
  have hterms : ComputableInPolyTime
      (fun p : TableDec × List NnfTok =>
        let us := (varsOfNnfToks p.2).take (2 * talK p.1.n)
        (ternEnum (min (varsOfNnfToks p.2).length (2 * talK p.1.n))).map fun t =>
          ternWeight (talA p.1.n) us p.1.dec t *
            canonLeafSize (2 * talK p.1.n) p.1.table
              (restrictNnfToks (ternToPartial us t) p.2))
      encP (encList encNat) :=
    mapWithInput htern (binary_mul' htw (unary_to_binary.comp hcl))
  exact binary_mul' (by polytime) (binary_sum.comp hterms)

@[fun_prop]
private theorem pt_totalExpScaled_talK :
    ComputableInPolyTime
      (fun p : TableDec × List (List NnfTok) =>
        totalExpScaled (2 * talK p.1.n) p.1.table (talA p.1.n) p.1.dec p.2)
      (encProd encTableDec (encList encNnfToks)) encNat := by
  unfold totalExpScaled
  have hsnd : ComputableInPolyTime (fun p : TableDec × List (List NnfTok) => p.2)
      (encProd encTableDec (encList encNnfToks)) (encList encNnfToks) := by polytime
  have harg : ComputableInPolyTime
      (fun q : (TableDec × List (List NnfTok)) × List NnfTok => (q.1.1, q.2))
      (encProd (encProd encTableDec (encList encNnfToks)) encNnfToks)
      (encProd encTableDec encNnfToks) := by polytime
  have hf : ComputableInPolyTime
      (fun q : (TableDec × List (List NnfTok)) × List NnfTok =>
        compExpScaled (2 * talK q.1.1.n) q.1.1.table (talA q.1.1.n) q.1.1.dec q.2)
      (encProd (encProd encTableDec (encList encNnfToks)) encNnfToks) encNat :=
    (pt_compExpScaled_talK.comp harg).of_enc_eq fun _ => rfl
  have hmap : ComputableInPolyTime
      (fun p : TableDec × List (List NnfTok) =>
        p.2.map fun t => compExpScaled (2 * talK p.1.n) p.1.table (talA p.1.n) p.1.dec t)
      (encProd encTableDec (encList encNnfToks)) (encList encNat) :=
    mapWithInput hsnd hf
  exact binary_sum.comp hmap

private theorem pt_binomRowStep :
    ComputableInPolyTime (fun p : ℕ × List ℕ => binomRowStep p.1 p.2)
      (encProd encUnary (encList encNat)) (encList encNat) := by
  polytime [binomRowStep]

@[fun_prop]
private theorem pt_binomRow :
    ComputableInPolyTime (fun p : ℕ × ℕ => binomRow p.1 p.2)
      (encProd encUnary encUnary) (encList encNat) := by
  unfold binomRow
  refine iterateWith (par := Prod.fst) (count := Prod.snd) (init := fun _ => [1])
    (step := binomRowStep) (fst _ _) (snd _ _) (const [1]) pt_binomRowStep
    (bound := fun p => let L := (encProd encUnary encUnary p).length
      (L + 1) * (2 * (L * L + 1) + 1))
    (PolyBounded.of_polynomiallyBounded (fun p => (encProd encUnary encUnary p).length)
      (bound := fun L => (L + 1) * (2 * (L * L + 1) + 1)) (by fun_prop))
    fun p i hi => ?_
  set L := (encProd encUnary encUnary p).length with hL_def
  have ha : p.1 ≤ L := by rw [hL_def]; enc_len
  have hr : p.2 ≤ L := by rw [hL_def]; enc_len
  change (encList encNat (binomRow p.1 i)).length ≤ _
  refine length_encList_le_mul encNat (by rw [length_binomRow]; omega) fun x hx => ?_
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hx
  have hget : (binomRow p.1 i)[j] = i.choose j * (2 ^ p.1 - 1) ^ (i - j) := by
    have := getD_binomRow p.1 i j
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some] at this
    exact this
  rw [hget, encNat_apply, Nat.size_eq_bits_len]
  have hsum : ∑ k ∈ Finset.range (i + 1), i.choose k * (2 ^ p.1 - 1) ^ (i - k) = (2 ^ p.1) ^ i := by
    have hbin := add_pow 1 (2 ^ p.1 - 1) i
    rw [show 1 + (2 ^ p.1 - 1) = 2 ^ p.1 by have := Nat.one_le_two_pow (n := p.1); omega] at hbin
    rw [hbin]
    exact Finset.sum_congr rfl fun k _ => by simp [Nat.mul_comm]
  have hle_sum : i.choose j * (2 ^ p.1 - 1) ^ (i - j) ≤ (2 ^ p.1) ^ i := by
    rw [← hsum]
    exact Finset.single_le_sum (f := fun k => i.choose k * (2 ^ p.1 - 1) ^ (i - k))
      (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (by rw [length_binomRow] at hj; exact hj))
  exact Nat.size_le.2 (lt_of_le_of_lt hle_sum (by
    rw [← pow_mul]
    exact Nat.pow_lt_pow_right (by decide) (by nlinarith)))

@[fun_prop]
private theorem pt_binomTailScaled :
    ComputableInPolyTime
      (fun p : BinomArgs => binomTailScaled p.a p.n' p.c p.r p.mLo)
      encBinomArgs encNat := by
  unfold binomTailScaled
  exact binary_mul' (by polytime) (binary_sum.comp (by polytime))

@[fun_prop]
private theorem pt_condPot_talK :
    ComputableInPolyTime
      (fun p : ChoosePar × ChooseFreeState =>
        condPot (2 * talK p.1.n) p.1.table (talA p.1.n)
          p.1.n' p.1.bX p.1.mLo p.1.comps p.2.dec p.2.freeCount p.2.rem)
      (encProd encChoosePar encChooseFreeState) encNat := by
  let encP := encProd encChoosePar encChooseFreeState
  have htot : ComputableInPolyTime
      (fun p : ChoosePar × ChooseFreeState =>
        totalExpScaled (2 * talK p.1.n) p.1.table (talA p.1.n) p.2.dec p.1.comps)
      encP encNat :=
    (pt_totalExpScaled_talK.comp
      ((encTableDec_mk_polyTime (encChoosePar_n_polyTime (fst _ _))
        (encChoosePar_table_polyTime (fst _ _))
        (encChooseFreeState_dec_polyTime (snd _ _))).prod
        (encChoosePar_comps_polyTime (fst _ _)))).of_enc_eq fun _ => rfl
  have hbt : ComputableInPolyTime
      (fun p : ChoosePar × ChooseFreeState =>
        binomTailScaled (talA p.1.n) p.1.n' p.2.freeCount p.2.rem p.1.mLo)
      encP encNat :=
    (pt_binomTailScaled.comp
      (encBinomArgs_mk_polyTime (pt_talA.comp (encChoosePar_n_polyTime (fst _ _)))
        (encChoosePar_n'_polyTime (fst _ _))
        (encChooseFreeState_freeCount_polyTime (snd _ _))
        (encChooseFreeState_rem_polyTime (snd _ _))
        (encChoosePar_mLo_polyTime (fst _ _)))).of_enc_eq fun _ => rfl
  unfold condPot
  exact binary_add' (binary_mul' htot (by polytime)) (binary_mul' (by polytime) hbt)

private theorem pt_chooseFreeStep_talK :
    ComputableInPolyTime
      (fun p : (ChoosePar × ChooseFreeState) × ℕ =>
        chooseFreeStep (2 * talK p.1.1.n) p.1.1.table (talA p.1.1.n)
          p.1.1.n' p.1.1.bX p.1.1.mLo p.1.1.comps p.1.2 p.2)
      (encProd (encProd encChoosePar encChooseFreeState) encNat) encChooseFreeState := by
  let encP := encProd (encProd encChoosePar encChooseFreeState) encNat
  have hstIn : ComputableInPolyTime
      (fun p : (ChoosePar × ChooseFreeState) × ℕ =>
        (⟨(p.2, true) :: p.1.2.dec, p.1.2.freeCount + 1, p.1.2.rem - 1⟩ : ChooseFreeState))
      encP encChooseFreeState := by polytime
  have hstOut : ComputableInPolyTime
      (fun p : (ChoosePar × ChooseFreeState) × ℕ =>
        (⟨(p.2, false) :: p.1.2.dec, p.1.2.freeCount, p.1.2.rem - 1⟩ : ChooseFreeState))
      encP encChooseFreeState := by polytime
  have hpIn := pt_condPot_talK.comp
    ((fst (encProd encChoosePar encChooseFreeState) encNat).fst'.prod hstIn)
  have hpOut := pt_condPot_talK.comp
    ((fst (encProd encChoosePar encChooseFreeState) encNat).fst'.prod hstOut)
  exact ((binary_le' hpIn hpOut).ite hstIn hstOut).of_enc_eq fun _ =>
    congrArg encChooseFreeState (by simp [chooseFreeStep])

private theorem not_contains_eq_not_any (J : List ℕ) (u : ℕ) :
    (!(J.contains u)) = (!(J.any fun v => decide (v = u))) := by
  congr 1
  rw [List.contains_eq_any_beq]
  exact List.any_congr rfl fun v => by
    by_cases h : v = u <;> simp [h, Ne.symm]

private theorem pt_notMemNat :
    ComputableInPolyTime
      (fun q : List ℕ × ℕ => !(q.1.contains q.2))
      (encProd (encList encNat) encNat) encBool := by
  have h : ComputableInPolyTime
      (fun q : List ℕ × ℕ => !(q.1.any fun v => decide (v = q.2)))
      (encProd (encList encNat) encNat) encBool := by
    polytime
  exact h.of_enc_eq fun ⟨J, u⟩ => congrArg encBool (not_contains_eq_not_any J u)

private theorem pt_chooseFreeSet_talK :
    ComputableInPolyTime
      (fun p : ChooseIn =>
        chooseFreeSet (2 * talK p.env.n) p.env.table (talA p.env.n) p.bX p.mLo p.vLight p.comps)
      encChooseIn (encProd (encList encNat) (encList encNat)) := by
  let parFn : ChooseIn → ChoosePar := fun p =>
    ⟨p.env.n, p.env.table, p.vLight.length, p.bX, p.mLo, p.comps⟩
  let stepFn : ChoosePar → ChooseFreeState → ℕ → ChooseFreeState := fun par st u =>
    chooseFreeStep (2 * talK par.n) par.table (talA par.n)
      par.n' par.bX par.mLo par.comps st u
  have hfold : ComputableInPolyTime
      (fun p : ChooseIn => p.vLight.foldl (stepFn (parFn p)) ⟨[], 0, p.vLight.length⟩)
      encChooseIn encChooseFreeState := by
    refine (foldlWith_spec (par := parFn) (list := ChooseIn.vLight)
      (init := fun p => ⟨[], 0, p.vLight.length⟩) (step := stepFn)
      (by polytime [parFn]) (by polytime) (by polytime) pt_chooseFreeStep_talK
      (fun p pre st => st.dec.length ≤ pre.length ∧ (∀ q ∈ st.dec, q.1 ∈ p.vLight) ∧
        st.freeCount ≤ pre.length ∧ st.rem ≤ p.vLight.length)
      (fun _ => ⟨by simp, fun _ h => by simp at h, by simp, le_rfl⟩)
      (fun p pre st u hpre hinv => ?_)
      (size := fun p => let L := (encChooseIn p).length
        3 * (L * (2 * (2 * L + 2) + 1)) + 3 * L + 5)
      (PolyBounded.of_polynomiallyBounded (fun p => (encChooseIn p).length)
        (bound := fun L => 3 * (L * (2 * (2 * L + 2) + 1)) + 3 * L + 5) (by fun_prop))
      fun p pre st hpre hinv => ?_).1
    · obtain ⟨h1, h2, h3, h4⟩ := hinv
      have hu : u ∈ p.vLight := hpre.subset (by simp)
      dsimp only [stepFn, chooseFreeStep]
      split_ifs <;> refine ⟨by simp; omega, fun q hq => ?_, by simp; omega, by simp; omega⟩ <;>
        (rcases List.mem_cons.1 hq with rfl | hq'
         · exact hu
         · exact h2 q hq')
    · set L := (encChooseIn p).length
      have hvL_le : (encList encNat p.vLight).length ≤ L := encChooseIn_vLight_length_le p
      have hvL_len : p.vLight.length ≤ L :=
        (SizedListEncoding.length_le (encA := encNat) (encL := encList encNat) _).trans hvL_le
      have hpre_len : pre.length ≤ p.vLight.length := hpre.length_le
      obtain ⟨h1, h2, h3, h4⟩ := hinv
      have hdec_len : (encList (encProd encNat encBool) st.dec).length ≤
          L * (2 * (2 * L + 2) + 1) := by
        refine length_encList_le_mul (encProd encNat encBool) (by omega) fun q hq => ?_
        have hq1 : (encNat q.1).length ≤ L :=
          (SizedListEncoding.length_elem_le (encA := encNat) (encL := encList encNat) p.vLight q.1
            (h2 q hq)).trans hvL_le
        enc_len
      enc_len [encChooseFreeState_apply, encChooseFreeStateFields]
  have hrawJ : ComputableInPolyTime
      (fun p : ChooseIn =>
        let res := p.vLight.foldl (stepFn (parFn p)) ⟨[], 0, p.vLight.length⟩
        p.vLight.filter fun u =>
          match res.dec.find? fun q => decide (q.1 = u) with
          | some (_, true) => true
          | _ => false)
      encChooseIn (encList encNat) := by
    have htest : ComputableInPolyTime
        (fun q : List (ℕ × Bool) × ℕ =>
          let o := q.1.find? fun r => decide (r.1 = q.2)
          o.isSome && (o.getD (0, false)).2)
        (encProd (encList (encProd encNat encBool)) encNat) encBool := by
      polytime
    exact (filterWith htest (encChooseFreeState_dec_polyTime hfold)
      (encChooseIn_vLight_polyTime id')).of_enc_eq fun p =>
      congrArg (encList encNat) (List.filter_congr fun u _ => by
        cases ((p.vLight.foldl (stepFn (parFn p)) ⟨[], 0, p.vLight.length⟩).dec.find?
          fun q => decide (q.1 = u)) with
        | none => rfl
        | some q => rcases q with ⟨_, b⟩; cases b <;> rfl)
  have hJ := listTakeWithInput hrawJ (encChooseIn_mLo_polyTime id')
  have hfix := filterWith pt_notMemNat hJ (encChooseIn_vLight_polyTime id')
  exact (hJ.prod hfix).of_enc_eq fun _ => rfl

/-! ### Stage step and round-header polynomial-time certificates -/

private theorem pt_branchWeightedStep :
    ComputableInPolyTime branchWeightedStep encWeightedNode (encList encWeightedNode) := by
  have heq : branchWeightedStep = fun p =>
      if p.vars.isEmpty then [p]
      else [⟨p.vars.tail, restrictNnfToks [(p.vars.headD 0, false)] p.toks, p.weight⟩,
            ⟨p.vars.tail, restrictNnfToks [(p.vars.headD 0, true)] p.toks, p.weight⟩] := by
    funext ⟨vs, toks, w⟩; cases vs <;> simp [branchWeightedStep]
  rw [heq]; polytime

@[fun_prop]
private theorem pt_varDegToks :
    ComputableInPolyTime (fun p : ℕ × List NnfTok => varDegToks p.1 p.2)
      (encProd encNat encNnfToks) encUnary := by
  polytime [varDegToks]

private theorem pt_splitHeavyNode :
    ComputableInPolyTime
      (fun p : HeavyPar × FormulaNode => splitHeavyNode p.1.hCnt p.1.dMax p.2)
      (encProd encHeavyPar encFormulaNode) encHeavyNode := by
  have hcand : ComputableInPolyTime
      (fun p : HeavyPar × FormulaNode =>
        p.2.vars.filter fun v => decide (p.1.dMax < varDegToks v p.2.toks))
      (encProd encHeavyPar encFormulaNode) (encList encNat) := by
    polytime
  have hheavy : ComputableInPolyTime
      (fun p : HeavyPar × FormulaNode =>
        (((p.2.vars.filter fun v => decide (p.1.dMax < varDegToks v p.2.toks)) ++
          p.2.vars).eraseDupsBy fun a b => decide (a = b)).take p.1.hCnt)
      (encProd encHeavyPar encFormulaNode) (encList encNat) :=
    listTakeWithInput
      (eraseDupsByWithInput (listAppend' hcand (encFormulaNode_vars_polyTime (snd _ _)))
        (by polytime))
      (encHeavyPar_hCnt_polyTime (fst _ _))
  have hvLight := filterWith pt_notMemNat hheavy (encFormulaNode_vars_polyTime (snd _ _))
  exact (encHeavyNode_mk_polyTime hheavy hvLight (encFormulaNode_toks_polyTime (snd _ _))).of_enc_eq
    fun _ => rfl

private theorem pt_heavyBranchStep :
    ComputableInPolyTime heavyBranchStep encHeavyNode (encList encHeavyNode) := by
  have heq : heavyBranchStep = fun p =>
      if p.heavyVars.isEmpty then [p]
      else [⟨p.heavyVars.tail, p.lightVars,
              restrictNnfToks [(p.heavyVars.headD 0, false)] p.toks⟩,
            ⟨p.heavyVars.tail, p.lightVars,
              restrictNnfToks [(p.heavyVars.headD 0, true)] p.toks⟩] := by
    funext ⟨hv, vL, toks⟩; cases hv <;> simp [heavyBranchStep]
  rw [heq]; polytime

private theorem pt_fixBranchStep :
    ComputableInPolyTime fixBranchStep encFixNode (encList encFixNode) := by
  have heq : fixBranchStep = fun p =>
      if p.fixVars.isEmpty then [p]
      else [⟨p.macroToks, p.freeVars, p.fixVars.tail, (p.fixVars.headD 0, false) :: p.rho⟩,
            ⟨p.macroToks, p.freeVars, p.fixVars.tail, (p.fixVars.headD 0, true) :: p.rho⟩] := by
    funext ⟨mt, fr, fv, acc⟩; cases fv <;> simp [fixBranchStep]
  rw [heq]; polytime

private theorem pt_decompAndChoose :
    ComputableInPolyTime
      (fun p : DecompPar × FormulaNode =>
        decompAndChoose p.1.env.n p.1.env.table p.1.bX p.1.mLo p.2)
      (encProd encDecompPar encFormulaNode) encFixNode := by
  have hmt : ComputableInPolyTime
      (fun p : DecompPar × FormulaNode => macroTreeDecompToks (talK p.1.env.n) p.2.toks)
      (encProd encDecompPar encFormulaNode) (encList encMacroTok) := by
    polytime
  have hcin : ComputableInPolyTime
      (fun p : DecompPar × FormulaNode =>
        (⟨p.1.env, p.1.bX, p.1.mLo, p.2.vars,
          macroLeafComps (macroTreeDecompToks (talK p.1.env.n) p.2.toks)⟩ : ChooseIn))
      (encProd encDecompPar encFormulaNode) encChooseIn := by
    polytime
  have hjf := pt_chooseFreeSet_talK.comp hcin
  exact (encFixNode_mk_polyTime hmt hjf.fst' hjf.snd' (const [])).of_enc_eq fun _ => rfl

private theorem pt_reassembleFixNode :
    ComputableInPolyTime
      (fun p : RoundEnv × FixNode =>
        (⟨p.2.freeVars,
          reassembleMacroTree (2 * talK p.1.n) p.1.table p.2.rho p.2.macroToks⟩ : FormulaNode))
      (encProd encRoundEnv encFixNode) encFormulaNode := by
  have harg : ComputableInPolyTime
      (fun p : RoundEnv × FixNode => ((⟨p.1.n, p.1.table, p.2.rho⟩ : TableDec), p.2.macroToks))
      (encProd encRoundEnv encFixNode) (encProd encTableDec (encList encMacroTok)) := by polytime
  have _ : ComputableInPolyTime
      (fun p : RoundEnv × FixNode =>
        reassembleMacroTree (2 * talK p.1.n) p.1.table p.2.rho p.2.macroToks)
      (encProd encRoundEnv encFixNode) encNnfToks :=
    (pt_reassembleMacroTree_talK.comp harg).of_enc_eq fun _ => rfl
  polytime

@[fun_prop]
private theorem pt_two_pow_talA_unary :
    ComputableInPolyTime (fun n : ℕ => 2 ^ talA n) encUnary encUnary := by
  have hle (n : ℕ) : 2 ^ talA n ≤ 2 * (n + 4) := by
    have ha : talA n ≤ 2 * talK n + 1 := by
      unfold talA
      have hlog : Nat.log 2 (talK n) ≤ talK n := Nat.log_le_self 2 (talK n)
      omega
    have := two_pow_two_mul_talK_le n
    exact (Nat.pow_le_pow_right (by decide) ha).trans (by rw [pow_succ']; omega)
  exact (binary_min_unary' (by polytime : ComputableInPolyTime (fun n => 2 * (n + 4))
    encUnary encUnary) (binary_two_pow.comp pt_talA)).of_enc_eq
    fun n => congrArg encUnary (Nat.min_eq_right (hle n)).symm

@[fun_prop]
private theorem pt_two_pow_eShrink_unary (q : ℕ) :
    ComputableInPolyTime (fun n : ℕ => 2 ^ (2 * talA n - (talA n / (2 * q) + 1)))
      encUnary encUnary := by
  have hle (n : ℕ) : 2 ^ (2 * talA n - (talA n / (2 * q) + 1)) ≤ 4 * (n + 4) ^ 2 := by
    have ha : talA n ≤ 2 * talK n + 1 := by
      unfold talA
      have hlog : Nat.log 2 (talK n) ≤ talK n := Nat.log_le_self 2 (talK n)
      omega
    have h1 := two_pow_two_mul_talK_le n
    have h2 : 2 ^ (2 * talA n) ≤ (2 * (n + 4)) ^ 2 := by
      rw [show 2 * talA n = talA n * 2 by ring, pow_mul]
      exact Nat.pow_le_pow_left ((Nat.pow_le_pow_right (by decide) ha).trans
        (by rw [pow_succ']; omega)) 2
    exact (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)).trans (by linarith [h2])
  have hbin : ComputableInPolyTime (fun n : ℕ => 2 ^ (2 * talA n - (talA n / (2 * q) + 1)))
      encUnary encNat := by
    polytime
  exact (binary_min_unary' (by polytime : ComputableInPolyTime (fun n => 4 * (n + 4) ^ 2)
    encUnary encUnary) hbin).of_enc_eq fun n => congrArg encUnary (Nat.min_eq_right (hle n)).symm

private theorem pt_roundHdrParams (q C_nat : ℕ) (hq : 1 ≤ q) :
    ComputableInPolyTime (roundStopFlag q) encRoundHdr encBool ∧
    ComputableInPolyTime (fun h : RoundHdr => h.nCur / 10) encRoundHdr encUnary ∧
    ComputableInPolyTime (fun h : RoundHdr => 10 * h.lCur / h.nCur) encRoundHdr encUnary ∧
    ComputableInPolyTime
      (fun h : RoundHdr =>
        (⟨h.env, roundBX q C_nat h, (h.nCur - h.nCur / 10) / (2 * 2 ^ talA h.env.n),
          (h.nCur - h.nCur / 10) - (h.nCur - h.nCur / 10) / (2 * 2 ^ talA h.env.n)⟩ : FixParam))
      encRoundHdr encFixParam ∧
    ComputableInPolyTime (fun h : RoundHdr => 2 * roundBX q C_nat h) encRoundHdr encUnary ∧
    ComputableInPolyTime
      (fun h : RoundHdr => (h.nCur - h.nCur / 10) / (2 * 2 ^ talA h.env.n)) encRoundHdr encNat ∧
    ComputableInPolyTime
      (fun h : RoundHdr => (h.nCur - h.nCur / 10) / (2 * 2 ^ talA h.env.n))
      encRoundHdr encUnary := by
  have pt_n : ComputableInPolyTime (fun h : RoundHdr => h.env.n) encRoundHdr encUnary :=
    encRoundEnv_n_polyTime (encRoundHdr_env_polyTime id')
  have pt_2a : ComputableInPolyTime (fun h : RoundHdr => 2 ^ talA h.env.n) encRoundHdr encUnary :=
    pt_two_pow_talA_unary.comp pt_n
  have pt_tS : ComputableInPolyTime (fun h : RoundHdr => talStop q h.env.n) encRoundHdr encUnary :=
    (pt_talStop q hq).comp pt_n
  have pt_2e : ComputableInPolyTime
      (fun h : RoundHdr => 2 ^ (2 * talA h.env.n - (talA h.env.n / (2 * q) + 1)))
      encRoundHdr encUnary := (pt_two_pow_eShrink_unary q).comp pt_n
  have pt_bX_u : ComputableInPolyTime (roundBX q C_nat) encRoundHdr encUnary := by
    polytime [roundBX]
  have pt_mLo : ComputableInPolyTime
      (fun h : RoundHdr => (h.nCur - h.nCur / 10) / (2 * 2 ^ talA h.env.n))
      encRoundHdr encUnary := by
    polytime
  exact ⟨by polytime [roundStopFlag], by polytime, by polytime,
    encFixParam_mk_polyTime (by polytime) (unary_to_binary.comp pt_bX_u) pt_mLo (by polytime),
    by polytime, unary_to_binary.comp pt_mLo, pt_mLo⟩

private theorem pt_toksKey : ComputableInPolyTime toksKey encNnfToks encBits :=
  bitsAppend (of_eq fun _ => rfl) (const [true])

private theorem pt_weightedToKeyTok :
    ComputableInPolyTime
      (fun q : WeightedNode =>
        (toksKey (renameNnfToks q.vars q.toks), renameNnfToks q.vars q.toks))
      encWeightedNode (encProd encBits encNnfToks) := by
  have _ := pt_toksKey
  polytime

/-! ### Streaming `MultiTapeTM` complexity certificates (`ComputableInO`) -/

private theorem list_filter_eq_flatMap_ite {α : Type*} (p : α → Bool) (l : List α) :
    l.filter p = l.flatMap (fun a => if p a then [a] else []) := by
  induction l with
  | nil => rfl
  | cons a xs ih => simp only [List.filter_cons, List.flatMap_cons, ih]; cases p a <;> rfl

private theorem length_flatMap_le_mul_two {α : Type*} (step : α → List α)
    (hstep : ∀ q, (step q).length ≤ 2) (L : List α) :
    (L.flatMap step).length ≤ L.length * 2 := by
  rw [List.length_flatMap]
  have hle := List.sum_le_length_nsmul (L.map fun q => (step q).length) 2 fun x hx => by
    obtain ⟨q, _, rfl⟩ := List.mem_map.1 hx; exact hstep q
  simp only [List.length_map, smul_eq_mul] at hle; omega

private theorem computableInO_streamPass {α : Type} {encA : α ↪ List Bool}
    {step : α → List α} (hstep : ComputableInPolyTime step encA (encList encA)) :
    ∃ dp, ComputableInO (fun L : List α => L.flatMap step) (encList encA) (encList encA)
      (fun L => (encList encA L).length +
        (L.length + 1) * (listMax (fun q => (encA q).length) L + 1) ^ dp)
      (fun L => (encList encA L).length +
        (L.length + 1) * (listMax (fun q => (encA q).length) L + 1) ^ dp) := by
  obtain ⟨dp, hpass⟩ := computableInO_streamFlatMapWith (encP := encUnit) (encA := encA)
    (encB := encA) (fun q : Unit × α => step q.2) (hstep.comp (snd encUnit encA))
  refine ⟨dp, ((hpass.comp (computableInO_pair_const_id ())).of_enc_eq fun _ => rfl).weaken
    ⟨4, fun L => ?_⟩ ⟨4, fun L => ?_⟩⟩
  all_goals
    dsimp only [Function.comp_apply, encStateStream]
    rw [length_encProd, encUnit_apply, List.length_nil]
    dsimp only; simp only [Nat.zero_add]; omega

private theorem computableInO_iterPass {γ α : Type} {encIn : γ ↪ List Bool} {encA : α ↪ List Bool}
    {cnt : γ → ℕ} {init : γ → List α} {pass : List α → List α} {Tc Sc Ti Si : γ → ℕ} {dp : ℕ}
    (hcnt : ComputableInO cnt encIn encNat Tc Sc)
    (hinit : ComputableInO init encIn (encList encA) Ti Si)
    (hpass : ComputableInO pass (encList encA) (encList encA)
      (fun L => (encList encA L).length +
        (L.length + 1) * (listMax (fun q => (encA q).length) L + 1) ^ dp)
      (fun L => (encList encA L).length +
        (L.length + 1) * (listMax (fun q => (encA q).length) L + 1) ^ dp))
    {N Bnd : γ → ℕ}
    (hinv : ∀ p k, k ≤ cnt p →
      (pass^[k] (init p)).length ≤ N p ∧
      ∀ q ∈ pass^[k] (init p), (encA q).length ≤ Bnd p) :
    ComputableInO (fun p => pass^[cnt p] (init p))
      encIn (encList encA)
      (fun p => Tc p + Ti p + (cnt p + 1) *
        (N p * (2 * Bnd p + 1) + (N p + 1) * (Bnd p + 1) ^ dp +
          N p * (2 * Bnd p + 1) + ((encNat (cnt p)).length + 1) ^ 2))
      (fun p => Sc p + Si p + (N p * (2 * Bnd p + 1) + (N p + 1) * (Bnd p + 1) ^ dp) +
        N p * (2 * Bnd p + 1) + (encNat (cnt p)).length) := by
  have hstep_le : ∀ p k, k ≤ cnt p →
      (encList encA (pass^[k] (init p))).length +
        ((pass^[k] (init p)).length + 1) *
          (listMax (fun q => (encA q).length) (pass^[k] (init p)) + 1) ^ dp ≤
        N p * (2 * Bnd p + 1) + (N p + 1) * (Bnd p + 1) ^ dp := fun p k hk => by
    obtain ⟨hl, hm⟩ := hinv p k hk
    exact Nat.add_le_add (length_encList_le_mul encA hl hm)
      (Nat.mul_le_mul (Nat.add_le_add_right hl 1)
        (Nat.pow_le_pow_left (Nat.add_le_add_right (listMax_le hm) 1) dp))
  exact ComputableInO.iterate hcnt hinit hpass hstep_le hstep_le fun p k hk => by
    obtain ⟨hl, hm⟩ := hinv p k hk
    exact length_encList_le_mul encA hl hm

private theorem quad_poly_bound (c d S : ℕ) :
    16 * (c * (5 * (S + 1)) ^ d + 12) ^ 2 ≤
      16 * (c + 12) ^ 2 * 5 ^ (2 * d) * (S + 1) ^ (2 * d) ∧
    16 * (c * (5 * (S + 1)) ^ d + 12) ^ 2 + S + 1 ≤
      (16 * (c + 13) ^ 2 * 5 ^ (2 * d) + 10) * (S + 1) ^ (2 * d + 1) := by
  have hpos : 1 ≤ 5 ^ d * (S + 1) ^ d :=
    Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.one_le_pow _ _ (Nat.succ_pos _))
  have hadd : c * (5 * (S + 1)) ^ d + 12 ≤ (c + 12) * 5 ^ d * (S + 1) ^ d := by
    rw [Nat.mul_pow]; nlinarith
  have hsq : 16 * (c * (5 * (S + 1)) ^ d + 12) ^ 2 ≤
      16 * (c + 12) ^ 2 * 5 ^ (2 * d) * (S + 1) ^ (2 * d) := by
    calc 16 * (c * (5 * (S + 1)) ^ d + 12) ^ 2
        ≤ 16 * ((c + 12) * 5 ^ d * (S + 1) ^ d) ^ 2 :=
          Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left hadd 2)
      _ = 16 * (c + 12) ^ 2 * 5 ^ (2 * d) * (S + 1) ^ (2 * d) := by
          rw [Nat.mul_pow, Nat.mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm d 2]; ring
  refine ⟨hsq, ?_⟩
  have hS1 : S + 1 ≤ (S + 1) ^ (2 * d + 1) := Nat.le_self_pow (by omega) _
  have hS2 : (S + 1) ^ (2 * d) ≤ (S + 1) ^ (2 * d + 1) :=
    Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)
  have hsq2 : (c + 12) ^ 2 ≤ (c + 13) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have h5p : 1 ≤ 5 ^ (2 * d) := Nat.one_le_pow _ _ (by decide)
  have hc_le : 16 * (c + 12) ^ 2 * 5 ^ (2 * d) + 1 ≤ 16 * (c + 13) ^ 2 * 5 ^ (2 * d) + 10 := by
    nlinarith
  calc 16 * (c * (5 * (S + 1)) ^ d + 12) ^ 2 + S + 1
      ≤ 16 * (c + 12) ^ 2 * 5 ^ (2 * d) * (S + 1) ^ (2 * d + 1) + (S + 1) ^ (2 * d + 1) := by
        have := hsq.trans (Nat.mul_le_mul_left _ hS2); omega
    _ = (16 * (c + 12) ^ 2 * 5 ^ (2 * d) + 1) * (S + 1) ^ (2 * d + 1) := by ring
    _ ≤ (16 * (c + 13) ^ 2 * 5 ^ (2 * d) + 10) * (S + 1) ^ (2 * d + 1) :=
        Nat.mul_le_mul_right _ hc_le

private theorem size_le_add_of_le_mul_two_pow {a b k : ℕ} (h : a ≤ b * 2 ^ k) :
    a.size ≤ b.size + k :=
  Nat.size_le.2 (lt_of_le_of_lt h (by
    rw [pow_add]; exact Nat.mul_lt_mul_of_pos_right (Nat.lt_size_self _) (Nat.two_pow_pos _)))

private theorem poly_pow_le {C S D E D' M e : ℕ} (hC : 1 ≤ C) (he : e ≤ E)
    (hD : D * E ≤ D') (hM : M ≤ C * (S + 1) ^ D) :
    M ^ e ≤ C ^ E * (S + 1) ^ D' := by
  have ha := Nat.pow_le_pow_left hM e
  rw [Nat.mul_pow, ← pow_mul] at ha
  exact ha.trans (Nat.mul_le_mul (Nat.pow_le_pow_right hC he)
    (Nat.pow_le_pow_right (Nat.succ_pos _) ((Nat.mul_le_mul_left D he).trans hD)))

private theorem poly_ws_pow {C S D E D' W N M e : ℕ} (hC : 1 ≤ C) (hN : N ≤ W) (he : e ≤ E)
    (hD : D * E + 1 ≤ D') (hM : M ≤ C * (S + 1) ^ D) :
    (S + 1) * ((N + 1) * M ^ e) ≤ C ^ E * ((W + 1) * (S + 1) ^ D') := by
  have h1 := poly_pow_le hC he (le_refl (D * E)) hM
  calc (S + 1) * ((N + 1) * M ^ e)
      ≤ (S + 1) * ((W + 1) * (C ^ E * (S + 1) ^ (D * E))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.add_le_add_right hN 1) h1)
    _ = C ^ E * ((W + 1) * (S + 1) ^ (D * E + 1)) := by rw [pow_succ]; ring
    _ ≤ C ^ E * ((W + 1) * (S + 1) ^ D') :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) hD))

private theorem poly_w_pow {C S D E D' W N M e : ℕ} (hC : 1 ≤ C) (hN : N ≤ W) (he : e ≤ E)
    (hD : D * E ≤ D') (hM : M ≤ C * (S + 1) ^ D) :
    (N + 1) * M ^ e ≤ C ^ E * ((W + 1) * (S + 1) ^ D') :=
  (Nat.mul_le_mul (Nat.add_le_add_right hN 1) (poly_pow_le hC he hD hM)).trans_eq (by ring)

private theorem poly_unit_pow {C S D E D' W M e : ℕ} (hC : 1 ≤ C) (he : e ≤ E)
    (hD : D * E ≤ D') (hM : M ≤ C * (S + 1) ^ D) :
    M ^ e ≤ C ^ E * ((W + 1) * (S + 1) ^ D') := by
  simpa only [Nat.zero_add, Nat.one_mul] using poly_w_pow hC (Nat.zero_le W) he hD hM

private theorem add_mul_le_twenty {c s a b : ℕ} (h : a + b ≤ 20) :
    a * c * s + b * c * s ≤ 20 * c * s := by
  rw [← Nat.add_mul, ← Nat.add_mul]
  exact Nat.mul_le_mul_right s (Nat.mul_le_mul_right c h)

private theorem poly_w_big {A C K S D D' W : ℕ} (hCK : C + 1 ≤ K) (hDD : D ≤ D')
    (hA : A ≤ C * (S + 1) ^ D) :
    W * (2 * A + 1) ≤ 2 * (K * ((W + 1) * (S + 1) ^ D')) := by
  have h1 : 1 ≤ (S + 1) ^ D := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have h2 : A + 1 ≤ (C + 1) * (S + 1) ^ D := by rw [Nat.add_mul, Nat.one_mul]; omega
  have h3 : 2 * A + 1 ≤ 2 * (K * (S + 1) ^ D') :=
    (show 2 * A + 1 ≤ 2 * (A + 1) by omega).trans
      (Nat.mul_le_mul_left 2 (h2.trans (Nat.mul_le_mul hCK
        (Nat.pow_le_pow_right (Nat.succ_pos _) hDD))))
  calc W * (2 * A + 1) ≤ (W + 1) * (2 * (K * (S + 1) ^ D')) := Nat.mul_le_mul (Nat.le_succ _) h3
    _ = 2 * (K * ((W + 1) * (S + 1) ^ D')) := by ring

private theorem poly_encList_le {α : Type} {enc : α ↪ List Bool} {L : List α}
    {A C K S D D' W : ℕ} (hlen : L.length ≤ W) (hel : ∀ x ∈ L, (enc x).length ≤ A)
    (hCK : C + 1 ≤ K) (hDD : D ≤ D') (hA : A ≤ C * (S + 1) ^ D) :
    (encList enc L).length ≤ 2 * (K * ((W + 1) * (S + 1) ^ D')) :=
  (length_encList_le_mul enc hlen hel).trans (poly_w_big hCK hDD hA)

private theorem poly_const_le {C S D E W X : ℕ} (hC : 1 ≤ C) (hE : 1 ≤ E)
    (hX : X ≤ C * (S + 1) ^ D) :
    X ≤ C ^ E * ((W + 1) * (S + 1) ^ (D * E + 2)) := by
  simpa only [pow_one] using poly_unit_pow (W := W) hC hE (Nat.le_add_right _ 2) hX

private theorem poly_linear_pow {C S D E W X e : ℕ} (hC : 6 ≤ C) (hD : 1 ≤ D) (he : e ≤ E)
    (hX : X ≤ 6 * (S + 1)) :
    X ^ e ≤ C ^ E * ((W + 1) * (S + 1) ^ (D * E + 2)) :=
  poly_unit_pow (W := W) (by omega) he (Nat.le_add_right _ 2)
    ((hX.trans (Nat.mul_le_mul_left 6 (Nat.le_self_pow (by omega) _))).trans
      (Nat.mul_le_mul_right _ hC))

private theorem poly_stage_w_pow {C S D E W N M e : ℕ} (hC : 1 ≤ C) (hN : N ≤ W) (he : e ≤ E)
    (hM : M ≤ C * (S + 1) ^ D) :
    (N + 1) * M ^ e ≤ C ^ E * ((W + 1) * (S + 1) ^ (D * E + 2)) :=
  poly_w_pow hC hN he (Nat.le_add_right _ 2) hM

private theorem poly_stage_ws_pow {C S D E W N M e : ℕ} (hC : 1 ≤ C) (hN : N ≤ W) (he : e ≤ E)
    (hM : M ≤ C * (S + 1) ^ D) :
    (S + 1) * ((N + 1) * M ^ e) ≤ C ^ E * ((W + 1) * (S + 1) ^ (D * E + 2)) :=
  poly_ws_pow hC hN he (Nat.add_le_add_left (by decide : 1 ≤ 2) _) hM

private theorem poly_stage_encList {α : Type} {enc : α ↪ List Bool} {L : List α}
    {A C1 C S D E W : ℕ} (hlen : L.length ≤ W) (hel : ∀ x ∈ L, (enc x).length ≤ A)
    (hC1 : C1 + 1 ≤ C) (hE : 1 ≤ E) (hA : A ≤ C1 * (S + 1) ^ D) :
    (encList enc L).length ≤ 2 * (C ^ E * ((W + 1) * (S + 1) ^ (D * E + 2))) :=
  poly_encList_le hlen hel (hC1.trans (Nat.le_self_pow (by omega) _))
    ((Nat.le_mul_of_pos_right D (by omega : 0 < E)).trans (Nat.le_add_right _ 2)) hA

private theorem poly_weaken_mul (k C a b : ℕ) :
    k * C * (a + b + 1) = k * (C * a) + k * (C * b) + k * C := by ring

private theorem computableInO_filterWithParam {α β : Type} {encP : α ↪ List Bool}
    {encA : β ↪ List Bool} (pred : α → β → Bool)
    (hpred : ComputableInPolyTime (fun p : α × β => pred p.1 p.2) (encProd encP encA) encBool) :
    ∃ d, ComputableInO (fun p : α × List β => p.2.filter (pred p.1))
      (encProd encP (encList encA)) (encList encA)
      (fun p => (encProd encP (encList encA) p).length +
        (p.2.length + 1) * ((encP p.1).length + listMax (fun a => (encA a).length) p.2 + 1) ^ d)
      (fun p => (encProd encP (encList encA) p).length +
        (p.2.length + 1) * ((encP p.1).length +
          listMax (fun a => (encA a).length) p.2 + 1) ^ d) := by
  have hstep : ComputableInPolyTime (fun p : α × β => if pred p.1 p.2 then [p.2] else [])
      (encProd encP encA) (encList encA) := by polytime
  obtain ⟨d, hio⟩ := computableInO_streamFlatMapWith _ hstep
  exact ⟨d, hio.of_enc_eq fun p => congrArg (encList encA) (list_filter_eq_flatMap_ite _ _)⟩

private theorem poly_iter_p1_bound {K c N SD X Y Z : ℕ}
    (hX : X ≤ 2 * (K * ((N + 1) * SD))) (hY : Y ≤ K * ((N + 1) * SD))
    (hZ : Z ≤ K * ((N + 1) * SD)) :
    K * ((N + 1) * SD) ≤ K * ((c + 1) * (N + 1) * SD) ∧
    (c + 1) * (X + Y + X + Z) ≤ 20 * (K * ((c + 1) * (N + 1) * SD)) := by
  have hle : K * ((N + 1) * SD) ≤ K * ((c + 1) * (N + 1) * SD) :=
    Nat.mul_le_mul_left _ (by
      calc (N + 1) * SD = 1 * ((N + 1) * SD) := (Nat.one_mul _).symm
        _ ≤ (c + 1) * ((N + 1) * SD) := Nat.mul_le_mul_right _ (Nat.succ_pos _)
        _ = (c + 1) * (N + 1) * SD := by ring)
  refine ⟨hle, ?_⟩
  calc (c + 1) * (X + Y + X + Z) ≤ (c + 1) * (20 * (K * ((N + 1) * SD))) :=
        Nat.mul_le_mul_left _ (by omega)
    _ = 20 * (K * ((c + 1) * (N + 1) * SD)) := by ring

private theorem restrictNnfToks_single_enc_le (v : ℕ) (b : Bool) (toks : List NnfTok) {B : ℕ}
    (ht : ∀ t ∈ toks, (encNnfTok t).length ≤ B) :
    (restrictNnfToks [(v, b)] toks).length ≤ max 1 toks.length ∧
    ∀ t ∈ restrictNnfToks [(v, b)] toks, (encNnfTok t).length ≤ max 11 B := by
  refine ⟨(length_simplifyNnfToks_le _).trans (by rw [List.length_map]), fun t ht' => ?_⟩
  have hmap : ∀ u ∈ toks.map (substTok [(v, b)]), (encNnfTok u).length ≤ max 11 B := by
    intro u hu
    obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.1 hu
    have h0 := ht t₀ ht₀
    unfold substTok
    by_cases htag : (t₀.tag = 0 || t₀.tag = 1) = true
    · simp only [htag, ↓reduceIte]
      cases ([(v, b)].find? fun q => decide (q.1 = t₀.varIdx)) with
      | none => exact h0.trans (le_max_right _ _)
      | some q =>
        by_cases hb : (q.2 == decide (t₀.tag = 1)) = true <;>
          simp only [hb, ↓reduceIte, Bool.false_eq_true, length_encNnfTok, Nat.size_zero] <;> omega
    · simp only [htag, Bool.false_eq_true, ↓reduceIte]
      exact h0.trans (le_max_right _ _)
  exact (mem_simplifyNnfToks_enc_le _ hmap t ht').trans (by omega)

private theorem length_encList_map_some {α : Type} (encA : α ↪ List Bool) (L : List α) :
    (encList (encOption encA) (L.map some)).length ≤ 3 * (encList encA L).length := by
  induction L with
  | nil => simp [encList_nil]
  | cons a xs ih => simp only [List.map_cons]; enc_len

private theorem computableInO_mapSome_append_none {α : Type} (encA : α ↪ List Bool) :
    ∃ dm, ComputableInO (fun L : List α => L.map some ++ [none]) (encList encA)
      (encList (encOption encA))
      (fun L => (encList encA L).length +
        (L.length + 1) * (listMax (fun x => (encA x).length) L + 1) ^ dm)
      (fun L => (encList encA L).length +
        (L.length + 1) * (listMax (fun x => (encA x).length) L + 1) ^ dm) := by
  obtain ⟨dm, hmap⟩ := ComputableInO.streamMap (f := (some : α → Option α)) (optionSome encA)
  have hc := ComputableInO.constZero (encIn := encList encA)
    (encMid := encList (encOption encA)) ([none] : List (Option α))
  exact ⟨dm, (hmap.append hc fun L => by rw [encList_append]).weaken
    ⟨2, fun _ => by dsimp only; omega⟩ ⟨1, fun _ => by dsimp only; omega⟩⟩

/-! ### Streaming sum and sorted run-length deduplication -/

private theorem computableInO_streamSum :
    ∃ d, ComputableInO List.sum (encList encNat) encNat
      (fun L => (encList encNat L).length +
        (L.length + 1) * (L.length.size + listMax (fun x => (encNat x).length) L + 1) ^ d)
      (fun L => (encList encNat L).length +
        (L.length + 1) * (L.length.size + listMax (fun x => (encNat x).length) L + 1) ^ d) := by
  let lMax : ℕ × List ℕ → ℕ := fun p =>
    (encNat p.1).length + p.2.length.size + listMax (fun x => (encNat x).length) p.2
  have hS : ∀ p : ℕ × List ℕ, ∀ j ≤ p.2.length,
      (encNat (streamState p.1 (fun q => q.1 + q.2) p.2 j)).length ≤ lMax p + 1 := by
    intro p j _
    have hfold : ∀ (xs : List ℕ) (a : ℕ), xs.foldl (· + ·) a = a + xs.sum := fun xs => by
      induction xs with
      | nil => intro _; simp
      | cons x xs ih => intro a; simp only [List.foldl_cons, List.sum_cons, ih]; omega
    have hval : streamState p.1 (fun q => q.1 + q.2) p.2 j = p.1 + (p.2.take j).sum :=
      hfold (p.2.take j) p.1
    have htake : (p.2.take j).sum ≤ p.2.sum := by
      conv_rhs => rw [← List.take_append_drop j p.2, List.sum_append]
      exact Nat.le_add_right _ _
    have hsum_sz : p.2.sum.size ≤ listMax (fun x => (encNat x).length) p.2 + p.2.length.size :=
      Nat.size_sum_le fun x hx => by
        have h := le_listMax (f := fun x => (encNat x).length) hx
        rwa [encNat_apply, Nat.size_eq_bits_len] at h
    rw [hval, encNat_apply, Nat.size_eq_bits_len]
    have h1 := (Nat.size_add_le p.1 (p.2.take j).sum).trans
      (Nat.add_le_add_right (Nat.add_le_add_left (Nat.size_le_size htake) _) 1)
    have hp1 : p.1.size = (encNat p.1).length := by rw [encNat_apply, Nat.size_eq_bits_len]
    dsimp only [lMax]; omega
  obtain ⟨df, hfold⟩ := ComputableInO.streamFold_pair_final
    (next := fun q : ℕ × ℕ => q.1 + q.2) (finish := id) binary_add id'
    (lMax := fun p => lMax p + 1) hS fun p j hj => by
      have := le_listMax (f := fun x => (encNat x).length) (List.getElem_mem hj)
      dsimp only [lMax]; omega
  have hcomp := (hfold.comp (computableInO_pair_const_id (encS := encNat) (encA := encNat) 0))
    |>.of_enc_eq fun L => congrArg encNat (by
      have hfold_eq : ∀ (xs : List ℕ) (a : ℕ), xs.foldl (· + ·) a = a + xs.sum := fun xs => by
        induction xs with
        | nil => intro _; simp
        | cons x xs ih => intro a; simp only [List.foldl_cons, List.sum_cons, ih]; omega
      simpa using (hfold_eq L 0).symm)
  refine ⟨df, hcomp.weaken ⟨2 ^ df + 2, fun L => ?_⟩ ⟨2 ^ df + 2, fun L => ?_⟩⟩
  all_goals
    dsimp only [Function.comp_apply, lMax]
    have h0 : (encNat 0).length = 0 := by simp [encNat_apply]
    rw [h0, Nat.zero_add]
    set S := L.length.size + listMax (fun x => (encNat x).length) L
    have hpow : (S + 1 + 1) ^ df ≤ 2 ^ df * (S + 1) ^ df := by
      calc (S + 1 + 1) ^ df ≤ (2 * (S + 1)) ^ df := Nat.pow_le_pow_left (by omega) df
        _ = 2 ^ df * (S + 1) ^ df := Nat.mul_pow _ _ _
    have hmul : (L.length + 1) * (S + 1 + 1) ^ df ≤ 2 ^ df * ((L.length + 1) * (S + 1) ^ df) :=
      (Nat.mul_le_mul_left _ hpow).trans_eq (by ring)
    have hpow2 : (S + 1 + 1) ^ df ≤ 2 ^ df * ((L.length + 1) * (S + 1) ^ df) :=
      hpow.trans (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))
    have h2pos : 1 ≤ 2 ^ df := Nat.one_le_two_pow
    have hdist : ∀ a b c : ℕ, (a + 2) * (b + c + 1) =
        a * b + a * c + 2 * b + 2 * c + a + 2 := fun _ _ _ => by ring
    rw [hdist]; omega

private theorem dedupNext_inv (L : List KeyTok) (xs : List (Option KeyTok)) (st : DedupSt)
    (hxs : ∀ o ∈ xs, ∀ kt, o = some kt → kt ∈ L)
    (hst : ∀ kt0 c, st = some (kt0, c) → kt0 ∈ L) :
    ∀ kt0 c, xs.foldl (fun s a => dedupNext (s, a)) st = some (kt0, c) →
      kt0 ∈ L ∧ c ≤ (match st with | none => 0 | some (_, c0) => c0) + xs.length := by
  induction xs generalizing st with
  | nil =>
    intro kt0 c hEq
    simp only [List.foldl_nil] at hEq
    subst hEq
    exact ⟨hst kt0 c rfl, by simp⟩
  | cons a xs ih =>
    intro kt0 c hEq
    have hxs' : ∀ o ∈ xs, ∀ kt, o = some kt → kt ∈ L := fun o ho =>
      hxs o (List.mem_cons_of_mem _ ho)
    rw [List.foldl_cons] at hEq
    cases a with
    | none =>
      obtain ⟨h1, h2⟩ := ih none hxs' (fun _ _ h => by cases h) kt0 c hEq
      exact ⟨h1, by simp only [List.length_cons] at h2 ⊢; omega⟩
    | some kt =>
      have hkt : kt ∈ L := hxs (some kt) (List.mem_cons_self ..) kt rfl
      cases st with
      | none =>
        obtain ⟨h1, h2⟩ := ih (some (kt, 1)) hxs' (fun _ _ h => by cases h; exact hkt) kt0 c hEq
        exact ⟨h1, by simp only [List.length_cons] at h2 ⊢; omega⟩
      | some q =>
        rcases q with ⟨kt1, c1⟩
        have hkt1 := hst kt1 c1 rfl
        dsimp only [dedupNext] at hEq
        split_ifs at hEq
        · obtain ⟨h1, h2⟩ := ih (some (kt1, c1 + 1)) hxs'
            (fun _ _ h => by cases h; exact hkt1) kt0 c hEq
          exact ⟨h1, by simp only [List.length_cons] at h2 ⊢; omega⟩
        · obtain ⟨h1, h2⟩ := ih (some (kt, 1)) hxs'
            (fun _ _ h => by cases h; exact hkt) kt0 c hEq
          exact ⟨h1, by simp only [List.length_cons] at h2 ⊢; omega⟩

private theorem pt_dedupNext :
    ComputableInPolyTime dedupNext
      (encProd (encOption (encProd (encProd encBits encNnfToks) encNat))
        (encOption (encProd encBits encNnfToks)))
      (encOption (encProd (encProd encBits encNnfToks) encNat)) := by
  have heq : dedupNext = fun p =>
      p.2.elim none fun kt =>
        p.1.elim (some (kt, 1)) fun q =>
          if kt.1 = q.1.1 then some (q.1, q.2 + 1) else some (kt, 1) := by
    funext ⟨st, o⟩; cases o <;> cases st <;> simp [dedupNext]
  rw [heq]; polytime

private theorem pt_dedupEmit :
    ComputableInPolyTime dedupEmit
      (encProd (encOption (encProd (encProd encBits encNnfToks) encNat))
        (encOption (encProd encBits encNnfToks)))
      (encList (encProd encNnfToks encNat)) := by
  have heq : dedupEmit = fun p =>
      p.2.elim (p.1.elim [] fun q => [(q.1.2, q.2)]) fun kt =>
        p.1.elim [] fun q => if kt.1 = q.1.1 then [] else [(q.1.2, q.2)] := by
    funext ⟨st, o⟩; cases o <;> cases st <;> simp [dedupEmit]
  rw [heq]; polytime

private theorem dedupStream_state_bounds (L : List KeyTok) :
    let encKT := encProd encBits encNnfToks
    let encSt := encOption (encProd encKT encNat)
    let encOut := encProd encNnfToks encNat
    let lMax := 4 * (L.length.size + listMax (fun p => (encKT p).length) L) + 10
    (∀ j ≤ (L.map some ++ [none]).length,
      (encSt (streamState none dedupNext (L.map some ++ [none]) j)).length ≤ lMax) ∧
    (∀ (j : ℕ) (hj : j < (L.map some ++ [none]).length),
      (encOption encKT (L.map some ++ [none])[j]).length ≤ lMax) ∧
    (encList encOut (dedupSorted L)).length ≤ (L.length + 1) * (2 * lMax + 1) := by
  intro encKT encSt encOut lMax
  refine ⟨fun j _ => ?_, fun j hj => ?_, ?_⟩
  · cases hst : streamState none dedupNext (L.map some ++ [none]) j with
    | none => simp [encSt, encOption_none]
    | some q =>
      rcases q with ⟨kt0, c⟩
      unfold streamState at hst
      have htake_mem : ∀ o ∈ (L.map some ++ [none]).take j, ∀ kt, o = some kt → kt ∈ L := by
        intro o ho kt rfl
        rcases List.mem_append.1 (List.mem_of_mem_take ho) with h1 | h2
        · obtain ⟨x, hx, heq⟩ := List.mem_map.1 h1; cases heq; exact hx
        · simp at h2
      obtain ⟨hkt, hc⟩ := dedupNext_inv L ((L.map some ++ [none]).take j) none htake_mem
        (fun _ _ h => by cases h) kt0 c hst
      have hkt_le := le_listMax (f := fun p => (encKT p).length) hkt
      have hc_le : c ≤ L.length + 1 := by
        have htl : ((L.map some ++ [none]).take j).length ≤ L.length + 1 := by
          simp only [List.length_take, List.length_append, List.length_map, List.length_singleton]
          omega
        simp only [Nat.zero_add] at hc; omega
      have hc_bits : (encNat c).length ≤ L.length.size + 1 := by
        rw [encNat_apply, Nat.size_eq_bits_len]
        exact (Nat.size_le_size hc_le).trans
          (Nat.size_le.2 (by have := Nat.lt_size_self L.length; rw [pow_succ]; omega))
      enc_len [encSt, lMax]
  · by_cases hjl : j < L.length
    · rw [List.getElem_append_left (by simp [hjl]), List.getElem_map, encOption_some,
        List.length_cons]
      have := le_listMax (f := fun p => (encKT p).length) (List.getElem_mem hjl)
      dsimp only [lMax]; omega
    · have hj_eq : j = L.length := by simp at hj; omega
      subst hj_eq
      rw [List.getElem_append_right (by simp)]
      simp [encOption_none]
  · refine length_encList_le_mul encOut ((length_dedupSorted_le L).trans (Nat.le_succ _))
      fun p hp => ?_
    obtain ⟨hm, hc⟩ := dedupSorted_mem_and_cnt L p hp
    obtain ⟨kt, hkt, hkt2⟩ := List.mem_map.1 hm
    have hkt_le := le_listMax (f := fun q => (encKT q).length) hkt
    have htok_le : (encNnfToks p.1).length ≤ (encKT kt).length := by
      rw [← hkt2]; enc_len [encKT]
    have hc_le : (encNat p.2).length ≤ L.length.size := by
      rw [encNat_apply, Nat.size_eq_bits_len]; exact Nat.size_le_size hc
    enc_len [encOut, lMax]

private theorem computableInO_dedupSorted :
    ∃ d, ComputableInO dedupSorted
      (encList (encProd encBits encNnfToks)) (encList (encProd encNnfToks encNat))
      (fun L => (encList (encProd encBits encNnfToks) L).length +
        (L.length + 1) *
          (L.length.size + listMax (fun p => (encProd encBits encNnfToks p).length) L + 1) ^ d)
      (fun L => (encList (encProd encBits encNnfToks) L).length +
        (L.length + 1) *
          (L.length.size +
            listMax (fun p => (encProd encBits encNnfToks p).length) L + 1) ^ d) := by
  let encKT := encProd encBits encNnfToks
  let encSt := encOption (encProd encKT encNat)
  let encOut := encProd encNnfToks encNat
  let encDedIn : List KeyTok ↪ List Bool :=
    ⟨fun L => encStateStream encSt (encOption encKT) (none, L.map some ++ [none]), fun L₁ L₂ h =>
      List.map_injective_iff.2 (Option.some_injective KeyTok)
        (List.append_inj_left' (congrArg Prod.snd ((encStateStream encSt _).injective h)) rfl)⟩
  let lMax : List KeyTok → ℕ := fun L =>
    4 * (L.length.size + listMax (fun p => (encKT p).length) L) + 10
  obtain ⟨df, hfold⟩ := ComputableInO.streamFold
    (encA := encOption encKT) (encS := encSt) (encB := encOut) (encIn := encDedIn)
    (init := fun _ : List KeyTok => (none : DedupSt))
    (elems := fun L : List KeyTok => L.map some ++ [none])
    (fun _ => rfl) pt_dedupNext pt_dedupEmit (g := dedupSorted)
    (fun L => encList_dedupRun none (L.map some ++ [none]))
    (lMax := lMax) (B := fun L => (L.length + 1) * (2 * lMax L + 1)) 1
    (fun L j hj => by
      dsimp only [lMax]
      simpa only [Nat.one_mul] using ((dedupStream_state_bounds L).1 j hj).trans (Nat.le_succ _))
    (fun L j hj => by
      dsimp only [lMax]
      simpa only [Nat.one_mul] using ((dedupStream_state_bounds L).2.1 j hj).trans (Nat.le_succ _))
    ⟨1, fun L => by
      dsimp only [lMax]; simpa only [Nat.one_mul] using
        ((dedupStream_state_bounds L).2.2).trans (Nat.le_succ _)⟩
  obtain ⟨dm, happ⟩ := computableInO_mapSome_append_none encKT
  have hprep : ComputableInO (id : List KeyTok → List KeyTok) (encList encKT) encDedIn _ _ :=
    ((computableInO_pair_const_id (encA := encOption encKT) (encS := encSt)
      (none : DedupSt)).comp_linear happ).of_enc_eq fun _ => rfl
  let D := max (max df dm) 1
  have hencDed (L : List KeyTok) : (encDedIn L).length ≤ 6 * (encList encKT L).length + 6 := by
    have hml := length_encList_map_some encKT L
    change (encProd encSt (encList (encOption encKT)) (none, L.map some ++ [none])).length ≤ _
    enc_len [encSt, encList_append]
  refine ⟨D, ((hfold.comp hprep).of_enc_eq fun _ => rfl).weaken
    ⟨20 * 16 ^ D, fun L => ?_⟩ ⟨20 * 16 ^ D, fun L => ?_⟩⟩
  all_goals
    dsimp only [Function.comp_apply, id_eq, lMax]
    set S := L.length.size + listMax (fun p => (encKT p).length) L
    have h1 : (listMax (fun a => (encKT a).length) L + 1) ^ dm ≤ (S + 1) ^ D :=
      (Nat.pow_le_pow_left (by omega) dm).trans
        (Nat.pow_le_pow_right (Nat.succ_pos _) ((le_max_right df dm).trans (le_max_left _ 1)))
    have h2 : (4 * S + 10 + 1) ^ df ≤ 16 ^ D * (S + 1) ^ D :=
      poly_pow_le (C := 16) (D := 1) (by decide)
        ((le_max_left df dm).trans (le_max_left _ 1)) (by omega) (by rw [pow_one]; omega)
    have hm1 := Nat.mul_le_mul_left (L.length + 1) h1
    have h16 : 1 ≤ 16 ^ D := Nat.one_le_pow _ _ (by decide)
    have h1_prod : 1 ≤ (L.length + 1) * (S + 1) ^ D :=
      Nat.mul_pos (Nat.succ_pos _) (Nat.one_le_pow _ _ (Nat.succ_pos _))
  · have h3 : (L.map some ++ [none]).length + 1 ≤ 2 * (L.length + 1) := by
      simp only [List.length_append, List.length_map, List.length_singleton]; omega
    have h4 := hencDed L
    have hm2 : ((L.map some ++ [none]).length + 1) * (4 * S + 10 + 1) ^ df ≤
        2 * 16 ^ D * ((L.length + 1) * (S + 1) ^ D) :=
      (Nat.mul_le_mul h3 h2).trans_eq (by ring)
    nlinarith
  · have hb : 16 * (S + 1) ≤ 16 ^ D * (S + 1) ^ D := by
      simpa only [pow_one] using poly_pow_le (C := 16) (D := 1) (by decide) (le_max_right _ 1)
        (by omega) (by rw [pow_one])
    have hm2 : 16 ^ D * (S + 1) ^ D ≤ 16 ^ D * ((L.length + 1) * (S + 1) ^ D) :=
      Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
    have hm3 : (L.length + 1) * (2 * (4 * S + 10) + 1) ≤
        2 * 16 ^ D * ((L.length + 1) * (S + 1) ^ D) :=
      (Nat.mul_le_mul_left _ (by omega : 2 * (4 * S + 10) + 1 ≤ 2 * (16 ^ D * (S + 1) ^ D)))
        |>.trans_eq (by ring)
    nlinarith

/-! ### `bruteForceWeighted`, `heavyStage`, and `fixStage` streaming bounds -/

private theorem branchWeightedPass_inv (L : List WeightedNode) (M B : ℕ)
    (hL : ∀ q ∈ L, q.vars.length ≤ M ∧ (∀ u ∈ q.vars, (encNat u).length ≤ M) ∧
      q.toks.length ≤ M ∧ (∀ t ∈ q.toks, (encNnfTok t).length ≤ B) ∧ (encNat q.weight).length ≤ M) :
    ∀ k : ℕ,
      (branchWeightedPass^[k] L).length ≤ L.length * 2 ^ k ∧
      ∀ q ∈ branchWeightedPass^[k] L,
        q.vars.length ≤ M ∧ (∀ u ∈ q.vars, (encNat u).length ≤ M) ∧
        q.toks.length ≤ max 1 M ∧ (∀ t ∈ q.toks, (encNnfTok t).length ≤ max 11 B) ∧
        (encNat q.weight).length ≤ M := by
  intro k
  induction k with
  | zero =>
    refine ⟨by simp, fun q hq => ?_⟩
    obtain ⟨h1, h2, h3, h4, h5⟩ := hL q hq
    exact ⟨h1, h2, by omega, fun t ht => (h4 t ht).trans (le_max_right _ _), h5⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨hlen, hall⟩ := ih
    have hlen' : (branchWeightedPass (branchWeightedPass^[k] L)).length ≤
        (branchWeightedPass^[k] L).length * 2 :=
      length_flatMap_le_mul_two branchWeightedStep
        (fun q => by cases h : q.vars <;> simp [branchWeightedStep, h]) _
    refine ⟨hlen'.trans (by rw [pow_succ]; nlinarith), fun q hq => ?_⟩
    obtain ⟨r, hr, hqr⟩ := List.mem_flatMap.1 hq
    obtain ⟨h1, h2, h3, h4, h5⟩ := hall r hr
    cases hvs : r.vars with
    | nil =>
      simp only [branchWeightedStep, hvs, List.mem_singleton] at hqr; subst hqr
      exact ⟨h1, h2, h3, h4, h5⟩
    | cons v vs =>
      simp only [branchWeightedStep, hvs, List.mem_cons, List.not_mem_nil, or_false] at hqr
      have hvs_len : vs.length ≤ M := by rw [hvs, List.length_cons] at h1; omega
      have hvs_enc : ∀ u ∈ vs, (encNat u).length ≤ M := fun u hu =>
        h2 u (by rw [hvs]; exact List.mem_cons_of_mem _ hu)
      rcases hqr with rfl | rfl <;>
        (obtain ⟨htl, hte⟩ := restrictNnfToks_single_enc_le v _ r.toks h4
         exact ⟨hvs_len, hvs_enc, htl.trans (by omega),
           fun t ht => (hte t ht).trans (by omega), h5⟩)

private theorem branchWeightedPass_enc_bound (L : List WeightedNode) (M k : ℕ)
    (hL : ∀ q ∈ L, (encWeightedNode q).length ≤ M) :
    (branchWeightedPass^[k] L).length ≤ L.length * 2 ^ k ∧
    ∀ q ∈ branchWeightedPass^[k] L, (encWeightedNode q).length ≤ 16 * (M + 12) ^ 2 := by
  have hinv : ∀ q ∈ L, q.vars.length ≤ M ∧ (∀ u ∈ q.vars, (encNat u).length ≤ M) ∧
      q.toks.length ≤ M ∧ (∀ t ∈ q.toks, (encNnfTok t).length ≤ M) ∧
      (encNat q.weight).length ≤ M := fun q hq => by
    have hqm := hL q hq
    have h1 := (encWeightedNode_vars_length_le q).trans hqm
    have h2 := (encWeightedNode_toks_length_le q).trans hqm
    exact ⟨(SizedListEncoding.length_le (encA := encNat) (encL := encList encNat) _).trans h1,
      fun u hu => (SizedListEncoding.length_elem_le (encA := encNat) (encL := encList encNat)
        _ u hu).trans h1,
      (SizedListEncoding.length_le (encA := encNnfTok) (encL := encNnfToks) _).trans h2,
      fun t ht => (SizedListEncoding.length_elem_le (encA := encNnfTok) (encL := encNnfToks)
        _ t ht).trans h2,
      (encWeightedNode_weight_length_le q).trans hqm⟩
  obtain ⟨hl, hall⟩ := branchWeightedPass_inv L M M hinv k
  refine ⟨hl, fun q hq => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := hall q hq
  have e1 := length_encList_le_mul encNat h1 h2
  have e2 := length_encList_le_mul encNnfTok (by omega : q.toks.length ≤ M + 1)
    fun t ht => (h4 t ht).trans (by omega : max 11 M ≤ M + 11)
  have hlen_w : (encWeightedNode q).length =
      2 * (encList encNat q.vars).length + 1 +
        (2 * (encNnfToks q.toks).length + 1 + (encNat q.weight).length) := by
    simp only [encWeightedNode_apply, encWeightedNodeFields, length_encProd]
  nlinarith

private theorem bruteForceWeighted_iter_enc (p : ℕ × List WeightedNode) (k : ℕ) (hk : k ≤ p.1) :
    let M := listMax (fun q => (encWeightedNode q).length) p.2
    (branchWeightedPass^[k] p.2).length ≤ p.2.length * 2 ^ p.1 ∧
    ∀ q ∈ branchWeightedPass^[k] p.2, (encWeightedNode q).length ≤ 16 * (M + 12) ^ 2 := by
  intro M
  obtain ⟨hl, hm⟩ := branchWeightedPass_enc_bound p.2 M k fun q hq =>
    le_listMax (f := fun r => (encWeightedNode r).length) hq
  exact ⟨hl.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hk)), hm⟩

theorem computableInO_bruteForceWeighted :
    ∃ d, ComputableInO (fun p : ℕ × List WeightedNode => bruteForceWeighted p.1 p.2)
      (encProd encNat (encList encWeightedNode)) encNat
      (fun p => (encProd encNat (encList encWeightedNode) p).length +
        (p.1 + 1) * (p.2.length * 2 ^ p.1 + 1) *
          (p.1 + p.2.length.size +
            listMax (fun q => (encWeightedNode q).length) p.2 + 1) ^ d)
      (fun p => (encProd encNat (encList encWeightedNode) p).length +
        (p.2.length * 2 ^ p.1 + 1) *
          (p.1 + p.2.length.size +
            listMax (fun q => (encWeightedNode q).length) p.2 + 1) ^ d) := by
  obtain ⟨dp, hstep⟩ := computableInO_streamPass pt_branchWeightedStep
  let Mfn : ℕ × List WeightedNode → ℕ :=
    fun p => listMax (fun q => (encWeightedNode q).length) p.2
  let Bnd : ℕ × List WeightedNode → ℕ := fun p => 16 * (Mfn p + 12) ^ 2
  have hiter := computableInO_iterPass (pass := branchWeightedPass)
    (ComputableInO.fst encNat (encList encWeightedNode))
    (ComputableInO.snd encNat (encList encWeightedNode)) hstep bruteForceWeighted_iter_enc
  have hev_pt : ComputableInPolyTime
      (fun q : WeightedNode => if evalNnfToks [] q.toks then q.weight else 0)
      encWeightedNode encNat := by polytime
  obtain ⟨de, hev⟩ := ComputableInO.streamMap hev_pt
  obtain ⟨ds, hsum⟩ := computableInO_streamSum
  have hcomp := hsum.comp (hev.comp hiter)
  let E := max (max dp de) ds + 2
  let D := 2 * E + 2
  let K := 3000 ^ E
  refine ⟨D, (hcomp.of_enc_eq fun _ => rfl).weaken
    ⟨40 * K, fun p => ?_⟩ ⟨40 * K, fun p => ?_⟩⟩
  all_goals
    dsimp only [Function.comp_apply, branchWeightedPass]
    set S := p.1 + p.2.length.size + Mfn p
    set N := p.2.length * 2 ^ p.1
    set P := K * ((N + 1) * (S + 1) ^ D)
    set P1 := K * ((p.1 + 1) * (N + 1) * (S + 1) ^ D)
    obtain ⟨hlf, hmf⟩ := bruteForceWeighted_iter_enc p p.1 le_rfl
    have hBnd_2900 : Bnd p + 1 ≤ 2900 * (S + 1) ^ 2 := by
      have h2 : (Mfn p + 12) ^ 2 ≤ 144 * (S + 1) ^ 2 :=
        (Nat.pow_le_pow_left (by omega : Mfn p + 12 ≤ 12 * (S + 1)) 2).trans_eq (by ring)
      have h3 : 1 ≤ (S + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos _)
      dsimp only [Bnd]
      omega
    have hK_ge : 2900 + 1 ≤ K :=
      (show 2901 ≤ 3000 ^ 2 by decide).trans (Nat.pow_le_pow_right (by decide) (by omega : 2 ≤ E))
    have hN2B : N * (2 * Bnd p + 1) ≤ 2 * P :=
      poly_w_big hK_ge (by dsimp only [D, E]; omega) (by omega : Bnd p ≤ 2900 * (S + 1) ^ 2)
    have hcnt2 : ((encNat p.1).length + 1) ^ 2 ≤ P :=
      poly_linear_pow (C := 3000) (D := 2) (by decide) (by decide) (by dsimp only [E]; omega) (by
        rw [encNat_apply, Nat.size_eq_bits_len]
        have := Nat.size_le_self p.1
        omega)
    have hsn_le : (encNat p.1).length ≤ P :=
      (Nat.le_succ _).trans ((Nat.le_self_pow two_ne_zero _).trans hcnt2)
    have hmul_dp : (N + 1) * (Bnd p + 1) ^ dp ≤ P :=
      poly_stage_w_pow (C := 3000) (D := 2) (by decide) le_rfl (by dsimp only [E]; omega) (by omega)
    obtain ⟨hP_le, hmul_p1⟩ := poly_iter_p1_bound (c := p.1) hN2B hmul_dp hcnt2
    have henc_f : (encList encWeightedNode (branchWeightedPass^[p.1] p.2)).length ≤ 2 * P :=
      poly_stage_encList hlf hmf (show 2900 + 1 ≤ 3000 by decide) (by dsimp only [E]; omega)
        (by omega : Bnd p ≤ 2900 * (S + 1) ^ 2)
    have hmul_de : ((branchWeightedPass^[p.1] p.2).length + 1) *
        (listMax (fun q => (encWeightedNode q).length)
          (branchWeightedPass^[p.1] p.2) + 1) ^ de ≤ P :=
      poly_stage_w_pow (C := 3000) (D := 2) (by decide) hlf (by dsimp only [E]; omega)
        (by
          have := listMax_le hmf
          dsimp only [Bnd, Mfn] at hBnd_2900 ⊢
          omega)
    let evL := (branchWeightedPass^[p.1] p.2).map fun q =>
      if evalNnfToks [] q.toks then q.weight else 0
    have hev_el : ∀ x ∈ evL, (encNat x).length ≤ Bnd p := fun x hx => by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
      split_ifs
      · exact (encWeightedNode_weight_length_le q).trans (hmf q hq)
      · simp [encNat_apply]
    have henc_ev : (encList encNat evL).length ≤ 2 * P :=
      poly_stage_encList (by simp only [evL, List.length_map]; exact hlf) hev_el
        (show 2900 + 1 ≤ 3000 by decide) (by dsimp only [E]; omega)
        (by omega : Bnd p ≤ 2900 * (S + 1) ^ 2)
    have hmul_ds : (evL.length + 1) * (evL.length.size +
        listMax (fun x => (encNat x).length) evL + 1) ^ ds ≤ P :=
      poly_stage_w_pow (C := 3000) (D := 2) (by decide)
        (by simp only [evL, List.length_map]; exact hlf) (by dsimp only [E]; omega) (by
          have h1 : (branchWeightedPass^[p.1] p.2).length.size ≤ S :=
            (size_le_add_of_le_mul_two_pow hlf).trans (by dsimp only [S]; omega)
          have h2 := listMax_le hev_el
          have h3 : S ≤ (S + 1) ^ 2 := (Nat.le_succ S).trans (Nat.le_self_pow two_ne_zero _)
          simp only [evL, List.length_map] at h2 ⊢
          omega)
    have hE : (encProd encNat (encList encWeightedNode) p).length ≤
        K * (encProd encNat (encList encWeightedNode) p).length :=
      Nat.le_mul_of_pos_left _ (Nat.one_le_pow _ _ (by decide))
    dsimp only [Bnd, evL, Mfn, P, P1, S] at hmul_p1 hN2B hmul_dp hsn_le henc_f hmul_de henc_ev
    dsimp only [Bnd, evL, Mfn, P, P1, S] at hmul_ds hP_le ⊢
    rw [poly_weaken_mul]
    omega

private theorem heavyBranchPass_inv (L : List HeavyNode) (M B : ℕ)
    (hL : ∀ q ∈ L, q.heavyVars.length ≤ M ∧ (∀ u ∈ q.heavyVars, (encNat u).length ≤ B) ∧
      q.lightVars.length ≤ M ∧ (∀ u ∈ q.lightVars, (encNat u).length ≤ B) ∧
      q.toks.length ≤ M ∧ (∀ t ∈ q.toks, (encNnfTok t).length ≤ B)) :
    ∀ k, (heavyBranchPass^[k] L).length ≤ L.length * 2 ^ k ∧
      ∀ q ∈ heavyBranchPass^[k] L,
        q.heavyVars.length ≤ M ∧ (∀ u ∈ q.heavyVars, (encNat u).length ≤ B) ∧
        q.lightVars.length ≤ M ∧ (∀ u ∈ q.lightVars, (encNat u).length ≤ B) ∧
        q.toks.length ≤ max 1 M ∧ (∀ t ∈ q.toks, (encNnfTok t).length ≤ max 11 B) := by
  intro k
  induction k with
  | zero =>
    refine ⟨by simp, fun q hq => ?_⟩
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hL q hq
    exact ⟨h1, h2, h3, h4, h5.trans (le_max_right _ _),
      fun t ht => (h6 t ht).trans (le_max_right _ _)⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨hl, hall⟩ := ih
    have hlen' : (heavyBranchPass (heavyBranchPass^[k] L)).length ≤
        (heavyBranchPass^[k] L).length * 2 :=
      length_flatMap_le_mul_two heavyBranchStep
        (fun q => by cases h : q.heavyVars <;> simp [heavyBranchStep, h]) _
    refine ⟨hlen'.trans (by rw [pow_succ]; nlinarith), fun q hq => ?_⟩
    obtain ⟨r, hr, hqr⟩ := List.mem_flatMap.1 hq
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hall r hr
    cases hhv : r.heavyVars with
    | nil =>
      simp only [heavyBranchStep, hhv, List.mem_singleton] at hqr; subst hqr
      exact ⟨h1, h2, h3, h4, h5, h6⟩
    | cons v vs =>
      simp only [heavyBranchStep, hhv, List.mem_cons, List.not_mem_nil, or_false] at hqr
      have hvs_len : vs.length ≤ M := by rw [hhv, List.length_cons] at h1; omega
      have hvs_enc : ∀ u ∈ vs, (encNat u).length ≤ B := fun u hu =>
        h2 u (by rw [hhv]; exact List.mem_cons_of_mem _ hu)
      rcases hqr with rfl | rfl <;>
        (obtain ⟨htl, hte⟩ := restrictNnfToks_single_enc_le v _ r.toks h6
         exact ⟨hvs_len, hvs_enc, h3, h4, htl.trans (by omega),
           fun t ht => (hte t ht).trans (by omega)⟩)

private theorem heavyStage_iter_enc {csp dsp : ℕ}
    (hcsp : ∀ q : HeavyPar × FormulaNode,
      (encHeavyNode (splitHeavyNode q.1.hCnt q.1.dMax q.2)).length ≤
        csp * ((encProd encHeavyPar encFormulaNode q).length + 1) ^ dsp)
    (p : HeavyStageIn) (k : ℕ) (hk : k ≤ p.hCnt) :
    let S := p.hCnt + p.dMax + listMax (fun r => (encFormulaNode r).length) p.nodes
    let M0 := csp * (5 * (S + 1)) ^ dsp
    (heavyBranchPass^[k] (p.nodes.map (splitHeavyNode p.hCnt p.dMax))).length ≤
      p.nodes.length * 2 ^ p.hCnt ∧
    ∀ q ∈ heavyBranchPass^[k] (p.nodes.map (splitHeavyNode p.hCnt p.dMax)),
      (encHeavyNode q).length ≤ 16 * (M0 + 12) ^ 2 ∧
      (encFormulaNode ⟨q.lightVars, q.toks⟩).length ≤ 16 * (M0 + 12) ^ 2 := by
  intro S M0
  have hL0 : ∀ q ∈ p.nodes.map (splitHeavyNode p.hCnt p.dMax), (encHeavyNode q).length ≤ M0 := by
    intro q hq
    obtain ⟨nd, hnd, rfl⟩ := List.mem_map.1 hq
    have hndm := le_listMax (f := fun r => (encFormulaNode r).length) hnd
    have hin : (encProd encHeavyPar encFormulaNode (⟨p.hCnt, p.dMax⟩, nd)).length + 1 ≤
        5 * (S + 1) := by enc_len [encHeavyPar_apply, encHeavyParFields]
    exact (hcsp (⟨p.hCnt, p.dMax⟩, nd)).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hin dsp))
  have hL : ∀ q ∈ p.nodes.map (splitHeavyNode p.hCnt p.dMax),
      q.heavyVars.length ≤ M0 ∧ (∀ u ∈ q.heavyVars, (encNat u).length ≤ M0) ∧
      q.lightVars.length ≤ M0 ∧ (∀ u ∈ q.lightVars, (encNat u).length ≤ M0) ∧
      q.toks.length ≤ M0 ∧ (∀ t ∈ q.toks, (encNnfTok t).length ≤ M0) := fun q hq => by
    have hqm := hL0 q hq
    have h1 := (encHeavyNode_heavyVars_length_le q).trans hqm
    have h2 := (encHeavyNode_lightVars_length_le q).trans hqm
    have h3 := (encHeavyNode_toks_length_le q).trans hqm
    exact ⟨(SizedListEncoding.length_le (encA := encNat) (encL := encList encNat) _).trans h1,
      fun u hu => (SizedListEncoding.length_elem_le (encA := encNat)
        (encL := encList encNat) _ u hu).trans h1,
      (SizedListEncoding.length_le (encA := encNat) (encL := encList encNat) _).trans h2,
      fun u hu => (SizedListEncoding.length_elem_le (encA := encNat)
        (encL := encList encNat) _ u hu).trans h2,
      (SizedListEncoding.length_le (encA := encNnfTok) (encL := encNnfToks) _).trans h3,
      fun t ht => (SizedListEncoding.length_elem_le (encA := encNnfTok)
        (encL := encNnfToks) _ t ht).trans h3⟩
  obtain ⟨hl, hall⟩ := heavyBranchPass_inv _ M0 M0 hL k
  rw [List.length_map] at hl
  refine ⟨hl.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hk)), fun q hq => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hall q hq
  have e1 := length_encList_le_mul encNat h1 h2
  have e2 := length_encList_le_mul encNat h3 h4
  have e3 := length_encList_le_mul encNnfTok (by omega : q.toks.length ≤ M0 + 1)
    fun t ht => (h6 t ht).trans (by omega : max 11 M0 ≤ M0 + 11)
  exact ⟨by simp only [encHeavyNode_apply, encHeavyNodeFields, length_encProd]; nlinarith,
    by simp only [encFormulaNode_apply, encFormulaNodeFields, length_encProd]; nlinarith⟩

private theorem heavyStage_bounds :
    ∃ c d, ∀ p : HeavyStageIn,
      (heavyStage p).length ≤ p.nodes.length * 2 ^ p.hCnt ∧
      ∀ q ∈ heavyStage p,
        (encFormulaNode q).length ≤
          c * (p.hCnt + p.dMax + listMax (fun r => (encFormulaNode r).length) p.nodes + 1) ^ d := by
  obtain ⟨csp, dsp, hcsp⟩ := pt_splitHeavyNode.polyBounded_length.exists_le
  refine ⟨16 * (csp + 12) ^ 2 * 5 ^ (2 * dsp), 2 * dsp, fun p => ?_⟩
  obtain ⟨hl, hall⟩ := heavyStage_iter_enc hcsp p p.hCnt le_rfl
  refine ⟨by unfold heavyStage; rw [List.length_map]; exact hl, fun q hq => ?_⟩
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hq
  exact (hall r hr).2.trans (quad_poly_bound csp dsp _).1

private theorem computableInO_heavyStage :
    ∃ D, ComputableInO heavyStage encHeavyStageIn (encList encFormulaNode)
      (fun p => (encHeavyStageIn p).length +
        (p.hCnt + 1) * (p.nodes.length * 2 ^ p.hCnt + 1) *
          (p.hCnt + p.dMax + listMax (fun r => (encFormulaNode r).length) p.nodes + 1) ^ D)
      (fun p => (encHeavyStageIn p).length +
        (p.nodes.length * 2 ^ p.hCnt + 1) *
          (p.hCnt + p.dMax + listMax (fun r => (encFormulaNode r).length) p.nodes + 1) ^ D) := by
  obtain ⟨csp, dsp, hcsp⟩ := pt_splitHeavyNode.polyBounded_length.exists_le
  obtain ⟨d0, hmap0⟩ := computableInO_streamFlatMapWith _
    (pt_splitHeavyNode.cons' (const []))
  have hprep0 : ComputableInO (fun p : HeavyStageIn => ((⟨p.hCnt, p.dMax⟩ : HeavyPar), p.nodes))
      encHeavyStageIn (encProd encHeavyPar (encList encFormulaNode))
      (fun p => (encHeavyStageIn p).length) (fun p => (encHeavyStageIn p).length) :=
    ((encHeavyPar_mk_inO encHeavyStageIn_hCnt_inO encHeavyStageIn_dMax_inO).prod
      encHeavyStageIn_nodes_inO).weaken
      ⟨3, fun _ => by
        dsimp only
        omega⟩
      ⟨3, fun _ => by
        dsimp only
        omega⟩
  have hmap0_eq : ComputableInO
      (fun p : HeavyStageIn => p.nodes.map (splitHeavyNode p.hCnt p.dMax))
      encHeavyStageIn (encList encHeavyNode) _ _ :=
    (hmap0.comp hprep0).of_enc_eq fun p => congrArg (encList encHeavyNode) (List.map_eq_flatMap ..)
  obtain ⟨dp, hpass⟩ := computableInO_streamPass pt_heavyBranchStep
  obtain ⟨dcnt, hcnt_raw⟩ := unary_to_binary.exists_computableInO_pow
  have hcnt : ComputableInO (fun p : HeavyStageIn => p.hCnt) encHeavyStageIn encNat
      (fun p => (encHeavyStageIn p).length + (p.hCnt + 1) ^ dcnt)
      (fun p => (encHeavyStageIn p).length + (p.hCnt + 1) ^ dcnt) := by
    refine (hcnt_raw.comp encHeavyStageIn_hCnt_inO).weaken ⟨2, fun p => ?_⟩ ⟨2, fun p => ?_⟩
    all_goals
      dsimp only [Function.comp_apply]
      simp only [encUnary_apply, List.length_replicate]
      omega
  let Sfn : HeavyStageIn → ℕ :=
    fun p => p.hCnt + p.dMax + listMax (fun r => (encFormulaNode r).length) p.nodes
  let Bnd : HeavyStageIn → ℕ := fun p => 16 * (csp * (5 * (Sfn p + 1)) ^ dsp + 12) ^ 2
  have hiter_enc (p : HeavyStageIn) (k : ℕ) (hk : k ≤ p.hCnt) :
      (heavyBranchPass^[k] (p.nodes.map (splitHeavyNode p.hCnt p.dMax))).length ≤
        p.nodes.length * 2 ^ p.hCnt ∧
      ∀ q ∈ heavyBranchPass^[k] (p.nodes.map (splitHeavyNode p.hCnt p.dMax)),
        (encHeavyNode q).length ≤ Bnd p :=
    let ⟨hl, hm⟩ := heavyStage_iter_enc hcsp p k hk; ⟨hl, fun q hq => (hm q hq).1⟩
  have hiter := computableInO_iterPass (pass := heavyBranchPass) hcnt hmap0_eq hpass hiter_enc
  obtain ⟨dm, hproj⟩ := ComputableInO.streamMap
    (f := fun q : HeavyNode => (⟨q.lightVars, q.toks⟩ : FormulaNode))
    (encFormulaNode_mk_polyTime (encHeavyNode_lightVars_polyTime id')
      (encHeavyNode_toks_polyTime id'))
  have hcomb := hproj.comp hiter
  let E := max (max (max d0 dp) dm) (max dcnt 2)
  let D := (2 * dsp + 1) * E + 2
  let C0 := 16 * (csp + 13) ^ 2 * 5 ^ (2 * dsp) + 10
  let K := C0 ^ E
  refine ⟨D, (hcomb.of_enc_eq fun _ => rfl).weaken ⟨40 * K, fun p => ?_⟩ ⟨40 * K, fun p => ?_⟩⟩
  all_goals
    dsimp only [Function.comp_apply, encStateStream]
    set N := p.nodes.length * 2 ^ p.hCnt
    set P := K * ((N + 1) * (Sfn p + 1) ^ D)
    set P1 := K * ((p.hCnt + 1) * (N + 1) * (Sfn p + 1) ^ D)
    obtain ⟨hlf, hmf⟩ := hiter_enc p p.hCnt le_rfl
    have hC0_pos : 10 ≤ C0 := Nat.le_add_left 10 _
    have hE_ge2 : 2 ≤ E := le_trans (le_max_right _ _) (le_max_right _ _)
    have hBnd_le : Bnd p + 1 ≤ C0 * (Sfn p + 1) ^ (2 * dsp + 1) := by
      have := (quad_poly_bound csp dsp (Sfn p)).2
      dsimp only [Bnd, C0]
      omega
    have hC0_K : C0 + 1 ≤ K :=
      (show C0 + 1 ≤ C0 ^ 2 by nlinarith).trans (Nat.pow_le_pow_right (by omega) hE_ge2)
    have hDD : 2 * dsp + 1 ≤ D :=
      (Nat.le_mul_of_pos_right _ (by omega : 0 < E)).trans (Nat.le_add_right _ 2)
    have hN2B : N * (2 * Bnd p + 1) ≤ 2 * P :=
      poly_w_big hC0_K hDD (by omega : Bnd p ≤ C0 * (Sfn p + 1) ^ (2 * dsp + 1))
    have h1 : (p.hCnt + 1) ^ dcnt ≤ P :=
      poly_linear_pow (C := C0) (D := 2 * dsp + 1) (by omega) (by omega)
        (le_trans (le_max_left _ _) (le_max_right _ _)) (by
          dsimp only [Sfn]
          omega)
    have h2 : (p.nodes.length + 1) * ((encHeavyPar ⟨p.hCnt, p.dMax⟩).length +
        listMax (fun r => (encFormulaNode r).length) p.nodes + 1) ^ d0 ≤ P :=
      poly_stage_w_pow (C := C0) (D := 2 * dsp + 1) (by omega)
        (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
        (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))
        ((show _ ≤ 3 * (Sfn p + 1) by
            dsimp only [Sfn]
            enc_len [encHeavyPar_apply, encHeavyParFields]).trans
          ((Nat.mul_le_mul_left 3 (Nat.le_self_pow (by omega) _)).trans
            (Nat.mul_le_mul_right _ (by omega))))
    have hcnt2 : ((encNat p.hCnt).length + 1) ^ 2 ≤ P :=
      poly_linear_pow (C := C0) (D := 2 * dsp + 1) (by omega) (by omega) hE_ge2 (by
        rw [encNat_apply, Nat.size_eq_bits_len]
        have := Nat.size_le_self p.hCnt
        dsimp only [Sfn]
        omega)
    have hsn_le : (encNat p.hCnt).length ≤ P :=
      (Nat.le_succ _).trans ((Nat.le_self_pow two_ne_zero _).trans hcnt2)
    have hmul_dp : (N + 1) * (Bnd p + 1) ^ dp ≤ P :=
      poly_stage_w_pow (C := C0) (D := 2 * dsp + 1) (by omega) le_rfl
        (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hBnd_le
    obtain ⟨hP_le, hmul_p1⟩ := poly_iter_p1_bound (c := p.hCnt) hN2B hmul_dp hcnt2
    have henc_f := poly_encList_le hlf hmf hC0_K hDD
      (by omega : Bnd p ≤ C0 * (Sfn p + 1) ^ (2 * dsp + 1))
    have hmul_dm : ((heavyBranchPass^[p.hCnt] (p.nodes.map (splitHeavyNode p.hCnt p.dMax))).length +
        1) * (listMax (fun q => (encHeavyNode q).length)
          (heavyBranchPass^[p.hCnt] (p.nodes.map (splitHeavyNode p.hCnt p.dMax))) + 1) ^ dm ≤ P :=
      poly_stage_w_pow (C := C0) (D := 2 * dsp + 1) (by omega) hlf
        (le_trans (le_max_right _ _) (le_max_left _ _))
        ((Nat.add_le_add_right (listMax_le hmf) 1).trans hBnd_le)
    have hE : (encHeavyStageIn p).length ≤ K * (encHeavyStageIn p).length :=
      Nat.le_mul_of_pos_left _ (Nat.one_le_pow _ _ (by omega))
    have hE2 : (encProd encHeavyPar (encList encFormulaNode)
        (⟨p.hCnt, p.dMax⟩, p.nodes)).length ≤ 2 * (encHeavyStageIn p).length + 1 := by
      enc_len [encHeavyStageIn_apply, encHeavyStageInFields, encHeavyPar_apply, encHeavyParFields]
    dsimp only [P, P1, N, Sfn] at h1 h2 hmul_p1 hN2B hmul_dp hsn_le henc_f hmul_dm hP_le ⊢
    rw [poly_weaken_mul]
    omega

private theorem fixBranchPass_inv (L : List FixNode) (M B : ℕ)
    (hL : ∀ q ∈ L, (encList encMacroTok q.macroToks).length ≤ M ∧
      (encList encNat q.freeVars).length ≤ M ∧
      q.fixVars.length + q.rho.length ≤ M ∧
      (∀ u ∈ q.fixVars, (encNat u).length ≤ B) ∧ (∀ a ∈ q.rho, (encNat a.1).length ≤ B)) :
    ∀ k, (fixBranchPass^[k] L).length ≤ L.length * 2 ^ k ∧
      ∀ q ∈ fixBranchPass^[k] L,
        (encList encMacroTok q.macroToks).length ≤ M ∧
        (encList encNat q.freeVars).length ≤ M ∧
        q.fixVars.length + q.rho.length ≤ M ∧
        (∀ u ∈ q.fixVars, (encNat u).length ≤ B) ∧ (∀ a ∈ q.rho, (encNat a.1).length ≤ B) := by
  intro k
  induction k with
  | zero => exact ⟨by simp, hL⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨hl, hall⟩ := ih
    have hlen' : (fixBranchPass (fixBranchPass^[k] L)).length ≤
        (fixBranchPass^[k] L).length * 2 :=
      length_flatMap_le_mul_two fixBranchStep
        (fun q => by cases h : q.fixVars <;> simp [fixBranchStep, h]) _
    refine ⟨hlen'.trans (by rw [pow_succ]; nlinarith), fun q hq => ?_⟩
    obtain ⟨r, hr, hqr⟩ := List.mem_flatMap.1 hq
    obtain ⟨h1a, h1b, h2, h3, h4⟩ := hall r hr
    cases hfv : r.fixVars with
    | nil =>
      simp only [fixBranchStep, hfv, List.mem_singleton] at hqr; subst hqr
      exact ⟨h1a, h1b, h2, h3, h4⟩
    | cons v vs =>
      simp only [fixBranchStep, hfv, List.mem_cons, List.not_mem_nil, or_false] at hqr
      have hv_enc : (encNat v).length ≤ B := h3 v (by rw [hfv]; exact List.mem_cons_self ..)
      have hvs_enc : ∀ u ∈ vs, (encNat u).length ≤ B := fun u hu =>
        h3 u (by rw [hfv]; exact List.mem_cons_of_mem _ hu)
      have hsum : vs.length + (r.rho.length + 1) ≤ M := by
        rw [hfv, List.length_cons] at h2; omega
      rcases hqr with rfl | rfl <;>
        (refine ⟨h1a, h1b, by simpa using hsum, hvs_enc, fun a ha => ?_⟩
         rcases List.mem_cons.1 ha with rfl | ha'
         · exact hv_enc
         · exact h4 a ha')

private theorem fixStage_iter_enc {cdc ddc : ℕ}
    (hcdc : ∀ q : DecompPar × FormulaNode,
      (encFixNode (decompAndChoose q.1.env.n q.1.env.table q.1.bX q.1.mLo q.2)).length ≤
        cdc * ((encProd encDecompPar encFormulaNode q).length + 1) ^ ddc)
    (p : FixStageIn) (k : ℕ) (hk : k ≤ p.param.fCnt) :
    let S := (encFixParam p.param).length + listMax (fun r => (encFormulaNode r).length) p.nodes
    let M0 := cdc * (5 * (S + 1)) ^ ddc
    (fixBranchPass^[k] (p.nodes.map
        (decompAndChoose p.param.env.n p.param.env.table p.param.bX p.param.mLo))).length ≤
      p.nodes.length * 2 ^ p.param.fCnt ∧
    ∀ q ∈ fixBranchPass^[k] (p.nodes.map
        (decompAndChoose p.param.env.n p.param.env.table p.param.bX p.param.mLo)),
      (encFixNode q).length ≤ 16 * (M0 + 12) ^ 2 := by
  intro S M0
  have hL0 : ∀ q ∈ p.nodes.map
      (decompAndChoose p.param.env.n p.param.env.table p.param.bX p.param.mLo),
      (encFixNode q).length ≤ M0 := by
    intro q hq
    obtain ⟨nd, hnd, rfl⟩ := List.mem_map.1 hq
    have hndm := le_listMax (f := fun r => (encFormulaNode r).length) hnd
    have hfp : (encDecompPar ⟨p.param.env, p.param.bX, p.param.mLo⟩).length ≤
        (encFixParam p.param).length := by
      enc_len [encDecompPar_apply, encDecompParFields, encFixParam_apply, encFixParamFields]
    have hin : (encProd encDecompPar encFormulaNode
        (⟨p.param.env, p.param.bX, p.param.mLo⟩, nd)).length + 1 ≤ 5 * (S + 1) := by enc_len
    exact (hcdc (⟨p.param.env, p.param.bX, p.param.mLo⟩, nd)).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hin ddc))
  have hL : ∀ q ∈ p.nodes.map
      (decompAndChoose p.param.env.n p.param.env.table p.param.bX p.param.mLo),
      (encList encMacroTok q.macroToks).length ≤ M0 ∧
      (encList encNat q.freeVars).length ≤ M0 ∧
      q.fixVars.length + q.rho.length ≤ M0 ∧
      (∀ u ∈ q.fixVars, (encNat u).length ≤ M0) ∧
      (∀ a ∈ q.rho, (encNat a.1).length ≤ M0) := fun q hq => by
    have hqm := hL0 q hq
    have h2 := (encFixNode_fixVars_length_le q).trans hqm
    have hq22 : q.rho = [] := by obtain ⟨_, _, heq⟩ := List.mem_map.1 hq; rw [← heq]; rfl
    refine ⟨(encFixNode_macroToks_length_le q).trans hqm,
      (encFixNode_freeVars_length_le q).trans hqm, ?_,
      fun u hu => (SizedListEncoding.length_elem_le (encA := encNat)
        (encL := encList encNat) _ u hu).trans h2,
      fun _ ha => by rw [hq22] at ha; simp at ha⟩
    rw [hq22, List.length_nil, Nat.add_zero]
    exact (SizedListEncoding.length_le (encA := encNat) (encL := encList encNat) _).trans h2
  obtain ⟨hl, hall⟩ := fixBranchPass_inv _ M0 M0 hL k
  rw [List.length_map] at hl
  refine ⟨hl.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hk)), fun q hq => ?_⟩
  obtain ⟨h1a, h1b, h2, h3, h4⟩ := hall q hq
  have e1 := length_encList_le_mul encNat (by omega : q.fixVars.length ≤ M0) h3
  have e2 := length_encList_le_mul (encProd encNat encBool) (by omega : q.rho.length ≤ M0)
    (b := 2 * M0 + 2) fun a ha => by have := h4 a ha; enc_len
  have hlf : (encFixNode q).length =
      2 * (encList encMacroTok q.macroToks).length + 1 +
        (2 * (encList encNat q.freeVars).length + 1 +
          (2 * (encList encNat q.fixVars).length + 1 +
            (encList (encProd encNat encBool) q.rho).length)) := by
    simp only [encFixNode_apply, encFixNodeFields, length_encProd]
  nlinarith

private theorem fixStage_bounds :
    ∃ c d, ∀ p : FixStageIn,
      (fixStage p).length ≤ p.nodes.length * 2 ^ p.param.fCnt ∧
      ∀ q ∈ fixStage p,
        (encFormulaNode q).length ≤
          c * ((encFixParam p.param).length +
            listMax (fun r => (encFormulaNode r).length) p.nodes + 1) ^ d := by
  obtain ⟨cdc, ddc, hcdc⟩ := pt_decompAndChoose.polyBounded_length.exists_le
  obtain ⟨cre, dre, hcre⟩ := pt_reassembleFixNode.polyBounded_length.exists_le
  let C1 := 16 * (cdc + 13) ^ 2 * 5 ^ (2 * ddc) + 10
  let C2 := cre * (5 * C1) ^ dre
  let D2 := (2 * ddc + 1) * dre
  refine ⟨C2, D2, fun p => ?_⟩
  let S := (encFixParam p.param).length + listMax (fun r => (encFormulaNode r).length) p.nodes
  obtain ⟨hl, hall⟩ := fixStage_iter_enc hcdc p p.param.fCnt le_rfl
  refine ⟨by unfold fixStage; rw [List.length_map]; exact hl, fun q hq => ?_⟩
  obtain ⟨fn, hfn, rfl⟩ := List.mem_map.1 hq
  have hfn_enc := hall fn hfn
  have henv_le : (encRoundEnv p.param.env).length ≤ S :=
    (encFixParam_env_length_le p.param).trans (Nat.le_add_right _ _)
  have hq_le := (quad_poly_bound cdc ddc S).2
  have hin : (encProd encRoundEnv encFixNode (p.param.env, fn)).length + 1 ≤
      5 * C1 * (S + 1) ^ (2 * ddc + 1) := by
    have hS1 : S + 1 ≤ (S + 1) ^ (2 * ddc + 1) := Nat.le_self_pow (by omega) _
    have hC1 : 10 ≤ C1 := by dsimp [C1]; omega
    have h1 := Nat.mul_le_mul (show 2 ≤ 2 * C1 by omega)
      (show (encRoundEnv p.param.env).length + 1 ≤ (S + 1) ^ (2 * ddc + 1) by omega)
    have hp := @length_encProd _ _ encRoundEnv encFixNode (p.param.env, fn)
    dsimp only at hp
    have hfn' : (encFixNode fn).length ≤ C1 * (S + 1) ^ (2 * ddc + 1) := by
      dsimp only [C1, S] at hfn hq_le ⊢; omega
    nlinarith
  exact (hcre (p.param.env, fn)).trans <|
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hin dre)).trans_eq <| by
      rw [Nat.mul_pow, ← pow_mul]; dsimp only [C2, D2]; ring

private theorem liftFixParam {α : Type} {enc : α ↪ List Bool} {f : FixParam → α}
    (hf : ComputableInO f encFixParam enc
      (fun q => (encFixParam q).length) (fun q => (encFixParam q).length)) :
    ComputableInO (fun p : FixStageIn => f p.param) encFixStageIn enc
      (fun p => (encFixStageIn p).length) (fun p => (encFixStageIn p).length) :=
  (hf.comp encFixStageIn_param_inO).weaken
    ⟨2, fun p => by dsimp only; have := encFixStageIn_param_length_le p; omega⟩
    ⟨2, fun p => by dsimp only; have := encFixStageIn_param_length_le p; omega⟩

private theorem computableInO_fixBranchIter :
    ∃ D, ComputableInO
      (fun p : FixStageIn =>
        fixBranchPass^[p.param.fCnt]
          (p.nodes.map (decompAndChoose p.param.env.n p.param.env.table p.param.bX p.param.mLo)))
      encFixStageIn (encList encFixNode)
      (fun p => (encFixStageIn p).length +
        (p.param.fCnt + 1) * (p.nodes.length * 2 ^ p.param.fCnt + 1) *
          ((encFixParam p.param).length +
            listMax (fun r => (encFormulaNode r).length) p.nodes + 1) ^ D)
      (fun p => (encFixStageIn p).length +
        (p.nodes.length * 2 ^ p.param.fCnt + 1) *
          ((encFixParam p.param).length +
            listMax (fun r => (encFormulaNode r).length) p.nodes + 1) ^ D) := by
  obtain ⟨cdc, ddc, hcdc⟩ := pt_decompAndChoose.polyBounded_length.exists_le
  obtain ⟨d0, hmap0⟩ := computableInO_streamFlatMapWith _ (pt_decompAndChoose.cons' (const []))
  have hprep0 : ComputableInO
      (fun p : FixStageIn => ((⟨p.param.env, p.param.bX, p.param.mLo⟩ : DecompPar), p.nodes))
      encFixStageIn (encProd encDecompPar (encList encFormulaNode))
      (fun p => (encFixStageIn p).length) (fun p => (encFixStageIn p).length) :=
    ((encDecompPar_mk_inO (liftFixParam encFixParam_env_inO)
      (liftFixParam encFixParam_bX_inO) (liftFixParam encFixParam_mLo_inO)).prod
      encFixStageIn_nodes_inO).weaken
      ⟨4, fun _ => by dsimp only; omega⟩ ⟨4, fun _ => by dsimp only; omega⟩
  have hfix0 : ComputableInO
      (fun p : FixStageIn =>
        p.nodes.map (decompAndChoose p.param.env.n p.param.env.table p.param.bX p.param.mLo))
      encFixStageIn (encList encFixNode) _ _ :=
    (hmap0.comp hprep0).of_enc_eq fun p => congrArg (encList encFixNode) (List.map_eq_flatMap ..)
  obtain ⟨dp, hpass⟩ := computableInO_streamPass pt_fixBranchStep
  obtain ⟨dcnt, hcnt_raw⟩ := unary_to_binary.exists_computableInO_pow
  have hcnt : ComputableInO (fun p : FixStageIn => p.param.fCnt) encFixStageIn encNat
      (fun p => (encFixStageIn p).length + ((encFixParam p.param).length + 1) ^ dcnt)
      (fun p => (encFixStageIn p).length + ((encFixParam p.param).length + 1) ^ dcnt) := by
    refine (hcnt_raw.comp (liftFixParam encFixParam_fCnt_inO)).weaken
      ⟨2, fun p => ?_⟩ ⟨2, fun p => ?_⟩
    all_goals
      dsimp only [Function.comp_apply]
      have := Nat.pow_le_pow_left
        (Nat.add_le_add_right (encFixParam_fCnt_length_le p.param) 1) dcnt
      omega
  let Sfn : FixStageIn → ℕ :=
    fun p => (encFixParam p.param).length + listMax (fun r => (encFormulaNode r).length) p.nodes
  let Bnd : FixStageIn → ℕ := fun p => 16 * (cdc * (5 * (Sfn p + 1)) ^ ddc + 12) ^ 2
  have hiter := computableInO_iterPass (pass := fixBranchPass) hcnt hfix0 hpass
    (fun p k hk => fixStage_iter_enc hcdc p k hk)
  let E := max (max d0 dp) (max dcnt 2)
  let D := (2 * ddc + 1) * E + 2
  let C0 := 16 * (cdc + 13) ^ 2 * 5 ^ (2 * ddc) + 10
  let K := C0 ^ E
  refine ⟨D, hiter.weaken ⟨40 * K, fun p => ?_⟩ ⟨40 * K, fun p => ?_⟩⟩
  all_goals
    dsimp only [Function.comp_apply, encStateStream]
    set N := p.nodes.length * 2 ^ p.param.fCnt
    set P := K * ((N + 1) * (Sfn p + 1) ^ D)
    set P1 := K * ((p.param.fCnt + 1) * (N + 1) * (Sfn p + 1) ^ D)
    have hC0_pos : 10 ≤ C0 := by dsimp only [C0]; omega
    have hE_ge2 : 2 ≤ E := le_trans (le_max_right _ _) (le_max_right _ _)
    have hBnd_le : Bnd p + Sfn p + 1 ≤ C0 * (Sfn p + 1) ^ (2 * ddc + 1) :=
      (quad_poly_bound cdc ddc (Sfn p)).2
    have hC0_K : C0 + 1 ≤ K :=
      (show C0 + 1 ≤ C0 ^ 2 by nlinarith).trans (Nat.pow_le_pow_right (by omega) hE_ge2)
    have hS1_le : Sfn p + 1 ≤ C0 * (Sfn p + 1) ^ (2 * ddc + 1) :=
      (Nat.le_self_pow (by omega) _).trans (Nat.le_mul_of_pos_left _ (by omega))
    have hD_ge : (2 * ddc + 1) * E ≤ D := Nat.le_add_right _ 2
    have hDD : 2 * ddc + 1 ≤ D := (Nat.le_mul_of_pos_right _ (by omega : 0 < E)).trans hD_ge
    have hN2B : N * (2 * Bnd p + 1) ≤ 2 * P :=
      poly_w_big hC0_K hDD (by omega : Bnd p ≤ C0 * (Sfn p + 1) ^ (2 * ddc + 1))
    have h1 : ((encFixParam p.param).length + 1) ^ dcnt ≤ P :=
      poly_unit_pow (by omega) (le_trans (le_max_left _ _) (le_max_right _ _)) hD_ge
        ((by dsimp only [Sfn]; omega : (encFixParam p.param).length + 1 ≤ Sfn p + 1).trans hS1_le)
    have hdp_le : (encDecompPar ⟨p.param.env, p.param.bX, p.param.mLo⟩).length ≤
        (encFixParam p.param).length := by
      enc_len [encDecompPar_apply, encDecompParFields, encFixParam_apply, encFixParamFields]
    have h2 : (p.nodes.length + 1) * ((encDecompPar ⟨p.param.env, p.param.bX, p.param.mLo⟩).length +
        listMax (fun r => (encFormulaNode r).length) p.nodes + 1) ^ d0 ≤ P :=
      poly_w_pow (by omega) (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
        (le_trans (le_max_left _ _) (le_max_left _ _))
        hD_ge ((by dsimp only [Sfn]; omega : _ ≤ Sfn p + 1).trans hS1_le)
    have hcnt2 : ((encNat p.param.fCnt).length + 1) ^ 2 ≤ P :=
      poly_unit_pow (by omega) hE_ge2 hD_ge (by
        have hf : p.param.fCnt ≤ (encFixParam p.param).length := by
          have := encFixParam_fCnt_length_le p.param
          simpa only [encUnary_apply, List.length_replicate] using this
        rw [encNat_apply, Nat.size_eq_bits_len]
        have := Nat.size_le_self p.param.fCnt
        exact (show p.param.fCnt.size + 1 ≤ Sfn p + 1 by dsimp only [Sfn]; omega).trans hS1_le)
    have hsn_le : (encNat p.param.fCnt).length ≤ P :=
      (Nat.le_succ _).trans ((Nat.le_self_pow two_ne_zero _).trans hcnt2)
    have hmul_dp : (N + 1) * (Bnd p + 1) ^ dp ≤ P :=
      poly_w_pow (by omega) le_rfl (le_trans (le_max_right _ _) (le_max_left _ _)) hD_ge (by omega)
    obtain ⟨hP_le, hmul_p1⟩ := poly_iter_p1_bound (c := p.param.fCnt) hN2B hmul_dp hcnt2
    have hE : (encFixStageIn p).length ≤ K * (encFixStageIn p).length :=
      Nat.le_mul_of_pos_left _ (Nat.one_le_pow _ _ (by omega))
    have hE2 : (encProd encDecompPar (encList encFormulaNode)
        (⟨p.param.env, p.param.bX, p.param.mLo⟩, p.nodes)).length ≤
        (encFixStageIn p).length := by
      have h3 := encFixStageIn_nodes_length_le p
      enc_len [encFixStageIn_apply, encFixStageInFields]
    have hdist : ∀ a b c : ℕ, 40 * a * (b + c + 1) = 40 * (a * b) + 40 * (a * c) + 40 * a :=
      fun _ _ _ => by ring
    dsimp only [P, P1, N, Bnd, Sfn] at h1 h2 hmul_p1 hN2B hmul_dp hsn_le hP_le ⊢
    rw [hdist]; omega

private theorem computableInO_fixStage :
    ∃ D, ComputableInO fixStage encFixStageIn (encList encFormulaNode)
      (fun p => (encFixStageIn p).length +
        (p.param.fCnt + 1) * (p.nodes.length * 2 ^ p.param.fCnt + 1) *
          ((encFixParam p.param).length +
            listMax (fun r => (encFormulaNode r).length) p.nodes + 1) ^ D)
      (fun p => (encFixStageIn p).length +
        (p.nodes.length * 2 ^ p.param.fCnt + 1) *
          ((encFixParam p.param).length +
            listMax (fun r => (encFormulaNode r).length) p.nodes + 1) ^ D) := by
  obtain ⟨cdc, ddc, hcdc⟩ := pt_decompAndChoose.polyBounded_length.exists_le
  obtain ⟨di, hiter⟩ := computableInO_fixBranchIter
  obtain ⟨dr, hreass⟩ := computableInO_streamFlatMapWith _ (pt_reassembleFixNode.cons' (const []))
  have hcomb : ComputableInO fixStage encFixStageIn (encList encFormulaNode) _ _ :=
    (hreass.comp ((liftFixParam encFixParam_env_inO).prod hiter)).of_enc_eq
      fun p => congrArg (encList encFormulaNode) (List.map_eq_flatMap ..)
  let E := max (max di dr) 2
  let D := (2 * ddc + 1) * E + 2
  let C0 := 16 * (cdc + 13) ^ 2 * 5 ^ (2 * ddc) + 10
  let K := C0 ^ E
  refine ⟨D, hcomb.weaken ⟨20 * K, fun p => ?_⟩ ⟨20 * K, fun p => ?_⟩⟩
  all_goals
    dsimp only [Function.comp_apply, encStateStream]
    set S := (encFixParam p.param).length + listMax (fun r => (encFormulaNode r).length) p.nodes
    set N := p.nodes.length * 2 ^ p.param.fCnt
    set P := K * ((N + 1) * (S + 1) ^ D)
    set P1 := K * ((p.param.fCnt + 1) * (N + 1) * (S + 1) ^ D)
    obtain ⟨hlf, hmf⟩ := fixStage_iter_enc hcdc p p.param.fCnt le_rfl
    have hC0_pos : 10 ≤ C0 := by dsimp only [C0]; omega
    have hE_ge2 : 2 ≤ E := le_max_right _ _
    have hBnd_le : 16 * (cdc * (5 * (S + 1)) ^ ddc + 12) ^ 2 + S + 1 ≤
        C0 * (S + 1) ^ (2 * ddc + 1) := (quad_poly_bound cdc ddc S).2
    have hC0_K : C0 + 1 ≤ K :=
      (show C0 + 1 ≤ C0 ^ 2 by nlinarith).trans (Nat.pow_le_pow_right (by omega) hE_ge2)
    have hD_ge : (2 * ddc + 1) * E ≤ D := Nat.le_add_right _ 2
    have hDD : 2 * ddc + 1 ≤ D := (Nat.le_mul_of_pos_right _ (by omega : 0 < E)).trans hD_ge
    have hdi_D : di ≤ D :=
      ((le_max_left di dr).trans (le_max_left _ 2)).trans
        ((Nat.le_mul_of_pos_left E (by omega : 0 < 2 * ddc + 1)).trans hD_ge)
    have henv_le : (encRoundEnv p.param.env).length ≤ S :=
      (encFixParam_env_length_le p.param).trans (Nat.le_add_right _ _)
    have hS1_le : S + 1 ≤ C0 * (S + 1) ^ (2 * ddc + 1) :=
      (Nat.le_self_pow (by omega) _).trans (Nat.le_mul_of_pos_left _ (by omega))
    have hS_P : (encRoundEnv p.param.env).length + 1 ≤ P := by
      simpa only [pow_one] using poly_unit_pow (W := N) (by omega) (show 1 ≤ E by omega)
        hD_ge ((by omega : _ ≤ S + 1).trans hS1_le)
    have henc_fn : (encList encFixNode (fixBranchPass^[p.param.fCnt] (p.nodes.map
        (decompAndChoose p.param.env.n p.param.env.table p.param.bX p.param.mLo)))).length ≤
        2 * P :=
      poly_encList_le hlf hmf hC0_K hDD (by dsimp only [S] at hBnd_le ⊢; omega)
    have hpair_len : (encProd encRoundEnv (encList encFixNode)
        (p.param.env, fixBranchPass^[p.param.fCnt] (p.nodes.map
          (decompAndChoose p.param.env.n p.param.env.table p.param.bX p.param.mLo)))).length ≤
        5 * P := by enc_len
    have hmul_dr : ((fixBranchPass^[p.param.fCnt] (p.nodes.map
        (decompAndChoose p.param.env.n p.param.env.table p.param.bX p.param.mLo))).length + 1) *
        ((encRoundEnv p.param.env).length + listMax (fun q => (encFixNode q).length)
          (fixBranchPass^[p.param.fCnt] (p.nodes.map
            (decompAndChoose p.param.env.n p.param.env.table p.param.bX p.param.mLo))) + 1) ^ dr ≤
        P :=
      poly_w_pow (by omega) hlf ((le_max_right di dr).trans (le_max_left _ 2))
        hD_ge (by have := listMax_le hmf; dsimp only [S] at hBnd_le henv_le ⊢; omega)
    have hiter_T : (p.param.fCnt + 1) * (N + 1) * (S + 1) ^ di ≤ P1 :=
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) hdi_D)).trans
        (Nat.le_mul_of_pos_left _ (Nat.one_le_pow _ _ (by omega)))
    have hiter_S : (N + 1) * (S + 1) ^ di ≤ P :=
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) hdi_D)).trans
        (Nat.le_mul_of_pos_left _ (Nat.one_le_pow _ _ (by omega)))
    have hP_P1 : P ≤ P1 :=
      Nat.mul_le_mul_left _ (by
        calc (N + 1) * (S + 1) ^ D = 1 * ((N + 1) * (S + 1) ^ D) := (Nat.one_mul _).symm
          _ ≤ (p.param.fCnt + 1) * ((N + 1) * (S + 1) ^ D) :=
              Nat.mul_le_mul_right _ (Nat.succ_pos _)
          _ = (p.param.fCnt + 1) * (N + 1) * (S + 1) ^ D := by ring)
    have hE : (encFixStageIn p).length ≤ K * (encFixStageIn p).length :=
      Nat.le_mul_of_pos_left _ (Nat.one_le_pow _ _ (by omega))
    have hdist : ∀ a b c : ℕ, 20 * a * (b + c + 1) = 20 * (a * b) + 20 * (a * c) + 20 * a :=
      fun _ _ _ => by ring
    dsimp only [P, P1, N, S] at hpair_len hmul_dr hiter_T hiter_S hP_P1 ⊢
    rw [hdist]; omega

/-! ### `shrinkRound` streaming bound -/

private def roundElseWork (q C_nat : ℕ) (st : RoundState) : ℕ :=
  let mLo := (st.nCur - st.nCur / 10) / (2 * 2 ^ talA st.env.n)
  let lNext := 2 * roundBX q C_nat (roundHdr st)
  let badN := (roundReassembled q C_nat st).filter fun p => decide (lNext < leafCountToks p.toks)
  st.good.length * 2 ^ (st.nCur - mLo) + badN.length * 2 ^ mLo

private theorem shrinkRoundElse_size_invs (q C_nat : ℕ)
    {cfpar dfpar_out cHS dHS_b cFS dFS_b : ℕ}
    (hcfpar : ∀ h : RoundHdr,
      (encFixParam ⟨h.env, roundBX q C_nat h, (h.nCur - h.nCur / 10) / (2 * 2 ^ talA h.env.n),
        (h.nCur - h.nCur / 10) - (h.nCur - h.nCur / 10) / (2 * 2 ^ talA h.env.n)⟩).length ≤
        cfpar * ((encRoundHdr h).length + 1) ^ dfpar_out)
    (hHS_b : ∀ p : HeavyStageIn, (heavyStage p).length ≤ p.nodes.length * 2 ^ p.hCnt ∧
      ∀ r ∈ heavyStage p, (encFormulaNode r).length ≤
        cHS * (p.hCnt + p.dMax + listMax (fun u => (encFormulaNode u).length) p.nodes + 1) ^ dHS_b)
    (hFS_b : ∀ p : FixStageIn, (fixStage p).length ≤ p.nodes.length * 2 ^ p.param.fCnt ∧
      ∀ r ∈ fixStage p, (encFormulaNode r).length ≤
        cFS * ((encFixParam p.param).length +
          listMax (fun u => (encFormulaNode u).length) p.nodes + 1) ^ dFS_b)
    (st : RoundState) :
    let H := (encRoundHdr (roundHdr st)).length
    let S := H + listMax (fun r => (encFormulaNode r).length) st.good +
      st.good.length.size + (encNat st.bad).length
    let W := roundElseWork q C_nat st
    let D1 := dHS_b + 1
    let D2 := dfpar_out + D1
    let D3 := D2 * (dFS_b + 1) + 2
    let C1 := cHS * 20 ^ D1 + 10
    let C2 := cfpar + C1 + 10
    let C3 := cFS * (2 * C2) ^ dFS_b + C2 + 10
    let hCnt := st.nCur / 10
    let dMax := 10 * st.lCur / st.nCur
    let mLo := (st.nCur - hCnt) / (2 * 2 ^ talA st.env.n)
    let fCnt := (st.nCur - hCnt) - mLo
    let lNext := 2 * roundBX q C_nat (roundHdr st)
    let fpar : FixParam := ⟨st.env, roundBX q C_nat (roundHdr st), mLo, fCnt⟩
    let light := heavyStage ⟨hCnt, dMax, st.good⟩
    let reass := fixStage ⟨fpar, light⟩
    let badN := reass.filter fun p => decide (lNext < leafCountToks p.toks)
    let badW := badN.map fun p => (⟨p.vars, p.toks, 1⟩ : WeightedNode)
    hCnt ≤ H ∧ dMax ≤ 10 * H ∧ mLo ≤ H ∧ fCnt ≤ H ∧ lNext ≤ (6 * C_nat + 32) * (H + 1) ∧
    st.good.length * 2 ^ hCnt ≤ W ∧ light.length ≤ W ∧ light.length * 2 ^ fCnt ≤ W ∧
    reass.length ≤ W ∧ badN.length ≤ W ∧ badW.length * 2 ^ mLo ≤ W ∧
    listMax (fun r => (encFormulaNode r).length) light ≤ C1 * (S + 1) ^ D1 ∧
    (encFixParam fpar).length ≤ cfpar * (S + 1) ^ D2 ∧
    (encFixParam fpar).length + listMax (fun r => (encFormulaNode r).length) light + 1 ≤
      C2 * (S + 1) ^ D2 ∧
    listMax (fun r => (encFormulaNode r).length) reass ≤ C3 * (S + 1) ^ D3 ∧
    listMax (fun r => (encFormulaNode r).length) badN ≤ C3 * (S + 1) ^ D3 ∧
    listMax (fun u => (encWeightedNode u).length) badW ≤ 3 * C3 * (S + 1) ^ D3 ∧
    badN.length.size ≤ st.good.length.size + H ∧
    (encNat (bruteForceWeighted mLo badW)).length ≤ st.good.length.size + 2 * H := by
  intro H S W D1 D2 D3 C1 C2 C3 hCnt dMax mLo fCnt lNext fpar light reass badN badW
  have hnH : st.nCur ≤ H := by
    have := encRoundHdr_nCur_length_le (roundHdr st)
    simpa only [H, roundHdr, encUnary_apply, List.length_replicate] using this
  have hlH : st.lCur ≤ H := by
    have := encRoundHdr_lCur_length_le (roundHdr st)
    simpa only [H, roundHdr, encUnary_apply, List.length_replicate] using this
  have hhH : hCnt ≤ H := (Nat.div_le_self _ _).trans hnH
  have hmH : mLo ≤ H := ((Nat.div_le_self _ _).trans (Nat.sub_le _ _)).trans hnH
  have hfH : fCnt ≤ H := ((Nat.sub_le _ _).trans (Nat.sub_le _ _)).trans hnH
  have hdMax : dMax ≤ 10 * H := (Nat.div_le_self _ _).trans (by omega)
  have hlNext : lNext ≤ (6 * C_nat + 32) * (H + 1) := by
    have hb : roundBX q C_nat (roundHdr st) ≤ 3 * C_nat * H + 16 :=
      Nat.add_le_add_right ((Nat.div_le_self _ _).trans (Nat.mul_le_mul_left _ hlH)) 16
    dsimp only [lNext]; nlinarith
  have hsum_hf : hCnt + fCnt = st.nCur - mLo := by
    have := Nat.div_le_self st.nCur 10
    have := Nat.div_le_self (st.nCur - st.nCur / 10) (2 * 2 ^ talA st.env.n)
    dsimp only [hCnt, fCnt, mLo]; omega
  obtain ⟨hlight_len, hlight_el⟩ := hHS_b ⟨hCnt, dMax, st.good⟩
  obtain ⟨hreass_len, hreass_el⟩ := hFS_b ⟨fpar, light⟩
  have hN_hs : st.good.length * 2 ^ hCnt ≤ W :=
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide)
      (by omega : hCnt ≤ st.nCur - mLo))).trans (Nat.le_add_right _ _)
  have hN_fs : light.length * 2 ^ fCnt ≤ W := by
    calc light.length * 2 ^ fCnt ≤ (st.good.length * 2 ^ hCnt) * 2 ^ fCnt :=
          Nat.mul_le_mul_right _ hlight_len
      _ = st.good.length * 2 ^ (st.nCur - mLo) := by rw [Nat.mul_assoc, ← pow_add, hsum_hf]
      _ ≤ W := Nat.le_add_right _ _
  have hreass_lenN : reass.length ≤ st.good.length * 2 ^ (st.nCur - mLo) :=
    hreass_len.trans
      ((Nat.mul_le_mul_right _ hlight_len).trans_eq (by rw [Nat.mul_assoc, ← pow_add, hsum_hf]))
  have hlight_max : listMax (fun r => (encFormulaNode r).length) light ≤ C1 * (S + 1) ^ D1 :=
    listMax_le fun r hr => (hlight_el r hr).trans <|
      (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left (by dsimp only [S]; omega : _ ≤ 20 * (S + 1)) _)).trans <| by
        rw [Nat.mul_pow, ← Nat.mul_assoc]
        exact Nat.mul_le_mul ((Nat.mul_le_mul_left cHS (Nat.pow_le_pow_right (by decide)
          (by dsimp only [D1]; omega))).trans (Nat.le_add_right _ _))
          (Nat.pow_le_pow_right (Nat.succ_pos _) (by dsimp only [D1]; omega))
  have hfpar_len : (encFixParam fpar).length ≤ cfpar * (S + 1) ^ D2 :=
    (hcfpar (roundHdr st)).trans (Nat.mul_le_mul_left _
      ((Nat.pow_le_pow_left (by dsimp only [S, H]; omega) _).trans
        (Nat.pow_le_pow_right (Nat.succ_pos _) (by dsimp only [D2]; omega))))
  have hFS_arg : (encFixParam fpar).length +
      listMax (fun r => (encFormulaNode r).length) light + 1 ≤ C2 * (S + 1) ^ D2 := by
    have h1 : listMax (fun r => (encFormulaNode r).length) light ≤ C1 * (S + 1) ^ D2 :=
      hlight_max.trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (by dsimp only [D2]; omega)))
    have h2 : 1 ≤ (S + 1) ^ D2 := Nat.one_le_pow _ _ (Nat.succ_pos _)
    dsimp only [C2]; nlinarith
  have hreass_max : listMax (fun r => (encFormulaNode r).length) reass ≤ C3 * (S + 1) ^ D3 :=
    listMax_le fun r hr => (hreass_el r hr).trans <|
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
        (hFS_arg.trans (Nat.mul_le_mul_right _ (by omega : C2 ≤ 2 * C2))) _)).trans <| by
        rw [Nat.mul_pow, ← pow_mul, ← Nat.mul_assoc]
        exact Nat.mul_le_mul (by dsimp only [C3]; omega)
          (Nat.pow_le_pow_right (Nat.succ_pos _) (by
            have : D2 * dFS_b ≤ D2 * (dFS_b + 1) := Nat.mul_le_mul_left _ (Nat.le_succ _)
            dsimp only [D3]; omega))
  have hbadN_max : listMax (fun r => (encFormulaNode r).length) badN ≤ C3 * (S + 1) ^ D3 :=
    (listMax_le fun r hr => le_listMax (f := fun r => (encFormulaNode r).length)
      (List.mem_filter.1 hr).1).trans hreass_max
  have hbadW_max : listMax (fun u => (encWeightedNode u).length) badW ≤ 3 * C3 * (S + 1) ^ D3 :=
    listMax_le fun u hu => by
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hu
      have hrm := (le_listMax (f := fun r => (encFormulaNode r).length) hr).trans hbadN_max
      have hC3p : 2 ≤ C3 * (S + 1) ^ D3 := by
        have := Nat.mul_le_mul (show 10 ≤ C3 by dsimp only [C3]; omega)
          (Nat.one_le_pow D3 (S + 1) (Nat.succ_pos _)); omega
      have h1 : (encWeightedNode ⟨r.vars, r.toks, 1⟩).length ≤
          2 * (encFormulaNode r).length + 2 := by
        enc_len [encWeightedNode_apply, encWeightedNodeFields, encFormulaNode_apply,
          encFormulaNodeFields, encNat_apply, Nat.size_eq_bits_len, Nat.size_one]
      nlinarith
  have hbadN_sz : badN.length.size ≤ st.good.length.size + H :=
    (size_le_add_of_le_mul_two_pow (((List.length_filter_le _ _).trans hreass_lenN).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))))).trans (by omega)
  have hbadSat_sz : (encNat (bruteForceWeighted mLo badW)).length ≤
      st.good.length.size + 2 * H := by
    rw [encNat_apply, Nat.size_eq_bits_len]
    have hsum1 : (badW.map (·.weight)).sum = badN.length := by
      dsimp only [badW]
      rw [List.map_map]
      simp [Function.comp_def]
    have hle := bruteForceWeighted_le_sum mLo badW
    rw [hsum1] at hle
    exact (size_le_add_of_le_mul_two_pow hle).trans (by omega)
  exact ⟨hhH, hdMax, hmH, hfH, hlNext, hN_hs, hlight_len.trans hN_hs, hN_fs,
    hreass_lenN.trans (Nat.le_add_right _ _),
    ((List.length_filter_le _ _).trans hreass_lenN).trans (Nat.le_add_right _ _),
    by simp only [badW, List.length_map]; exact Nat.le_add_left _ _,
    hlight_max, hfpar_len, hFS_arg, hreass_max, hbadN_max, hbadW_max, hbadN_sz, hbadSat_sz⟩

private theorem co_roundHdr :
    ComputableInO roundHdr encRoundState encRoundHdr
      (fun st => (encRoundState st).length) (fun st => (encRoundState st).length) :=
  (encRoundHdr_mk_inO encRoundState_env_inO encRoundState_nCur_inO
    encRoundState_lCur_inO).weaken
    ⟨3, fun _ => by dsimp only; omega⟩ ⟨3, fun _ => by dsimp only; omega⟩

private theorem computableInO_roundReassembled (q C_nat : ℕ) (hq : 1 ≤ q) :
    ∃ D, ComputableInO (roundReassembled q C_nat) encRoundState (encList encFormulaNode)
      (fun st => (encRoundState st).length +
        (roundElseWork q C_nat st + 1) *
          ((encRoundHdr (roundHdr st)).length +
            listMax (fun r => (encFormulaNode r).length) st.good +
            st.good.length.size + (encNat st.bad).length + 1) ^ D)
      (fun st => (encRoundState st).length +
        (roundElseWork q C_nat st + 1) *
          ((encRoundHdr (roundHdr st)).length +
            listMax (fun r => (encFormulaNode r).length) st.good +
            st.good.length.size + (encNat st.bad).length + 1) ^ D) := by
  obtain ⟨_, pt_hCnt, pt_dMax, pt_fixPar, _, _, _⟩ := pt_roundHdrParams q C_nat hq
  obtain ⟨dHCnt, io_hCnt⟩ := pt_hCnt.exists_computableInO_pow
  obtain ⟨dDMax, io_dMax⟩ := pt_dMax.exists_computableInO_pow
  obtain ⟨dFpar, io_fpar⟩ := pt_fixPar.exists_computableInO_pow
  obtain ⟨cfpar, dfpar_out, hcfpar⟩ := pt_fixPar.polyBounded_length.exists_le
  obtain ⟨dHS, io_HS⟩ := computableInO_heavyStage
  obtain ⟨cHS, dHS_b, hHS_b⟩ := heavyStage_bounds
  obtain ⟨dFS, io_FS⟩ := computableInO_fixStage
  obtain ⟨cFS, dFS_b, hFS_b⟩ := fixStage_bounds
  have co_light := io_HS.comp
    (encHeavyStageIn_mk_inO (io_hCnt.comp co_roundHdr) (io_dMax.comp co_roundHdr)
      encRoundState_good_inO)
  have co_reass : ComputableInO (roundReassembled q C_nat) encRoundState (encList encFormulaNode)
      _ _ :=
    (io_FS.comp (encFixStageIn_mk_inO (io_fpar.comp co_roundHdr) co_light)).of_enc_eq fun _ => rfl
  let E := dHCnt + dDMax + dFpar + dHS + dFS + 2
  let D1 := dHS_b + 1; let D2 := dfpar_out + D1; let D3 := D2 * (dFS_b + 1) + 2
  let D := D3 * E + 2
  let C1 := cHS * 20 ^ D1 + 10; let C2 := cfpar + C1 + 10
  let C3 := cFS * (2 * C2) ^ dFS_b + C2 + 10
  let CB := 20 * C3 + 20 * (3 * C_nat + 32) + 20
  let K := CB ^ E
  refine ⟨D, co_reass.weaken ⟨40 * K, fun st => ?_⟩ ⟨40 * K, fun st => ?_⟩⟩
  all_goals
    dsimp only [Function.comp_apply, encStateStream]
    set H := (encRoundHdr (roundHdr st)).length
    set M := listMax (fun r => (encFormulaNode r).length) st.good
    set S := H + M + st.good.length.size + (encNat st.bad).length
    set W := roundElseWork q C_nat st
    set P := K * ((W + 1) * (S + 1) ^ D)
    set hCnt := st.nCur / 10
    set dMax := 10 * st.lCur / st.nCur
    set mLo := (st.nCur - hCnt) / (2 * 2 ^ talA st.env.n)
    set fCnt := st.nCur - hCnt - mLo
    set fpar : FixParam := ⟨st.env, roundBX q C_nat (roundHdr st), mLo, fCnt⟩
    set hsIn : HeavyStageIn := ⟨hCnt, dMax, st.good⟩
    set light := heavyStage hsIn
    obtain ⟨hhH, hdMax, hmH, hfH, _, hN_hs, hlight_W, hN_fs, _, _, _,
      hlight_max, hfpar_len, hFS_arg, _, _, _, _, _⟩ :=
      shrinkRoundElse_size_invs q C_nat hcfpar hHS_b hFS_b st
    have hS1_D3 : S + 1 ≤ (S + 1) ^ D3 := Nat.le_self_pow (by dsimp only [D3]; omega) _
    have hD2_D3 : D2 ≤ D3 :=
      (Nat.le_mul_of_pos_right D2 (Nat.succ_pos _)).trans (Nat.le_add_right _ 2)
    have hCB_pos : 6 ≤ CB := by dsimp only [CB]; omega
    have hE_pos : 1 ≤ E := by dsimp only [E]; omega
    have hD3_pos : 1 ≤ D3 := by dsimp only [D3]; omega
    have hHS_in : (encHeavyStageIn hsIn).length ≤ 2 * (encRoundState st).length + 4 * P := by
      have hlist := encRoundState_good_length_le st
      have hhd_P : 24 * (S + 1) ^ D3 ≤ P :=
        poly_const_le (by omega) hE_pos (Nat.mul_le_mul_right _ (by dsimp only [CB]; omega))
      have hhd : 2 * hCnt + 2 * dMax + 2 ≤ 24 * (S + 1) ^ D3 :=
        (show _ ≤ 24 * (S + 1) by dsimp only [S]; omega).trans (Nat.mul_le_mul_left 24 hS1_D3)
      enc_len [hsIn, encHeavyStageIn_apply, encHeavyStageInFields]
    have hM_hs : hCnt + dMax + M + 1 ≤ CB * (S + 1) ^ D3 :=
      ((by dsimp only [S]; omega : _ ≤ 20 * (S + 1)).trans (Nat.mul_le_mul_left 20 hS1_D3)).trans
        (Nat.mul_le_mul_right _ (by dsimp only [CB]; omega))
    have hWS_hs : (hCnt + 1) * (st.good.length * 2 ^ hCnt + 1) *
        (hCnt + dMax + M + 1) ^ dHS ≤ P := by
      rw [Nat.mul_assoc]
      exact (Nat.mul_le_mul_right _ (by dsimp only [S]; omega : hCnt + 1 ≤ S + 1)).trans <|
        poly_stage_ws_pow (by omega) hN_hs (by dsimp only [E]; omega) hM_hs
    have hW0_hs : (st.good.length * 2 ^ hCnt + 1) * (hCnt + dMax + M + 1) ^ dHS ≤ P :=
      poly_stage_w_pow (C := CB) (D := D3) (by omega) hN_hs (by dsimp only [E]; omega) hM_hs
    have hFS_in : (encFixStageIn ⟨fpar, light⟩).length ≤ 10 * P := by
      have hfp_P : (encFixParam fpar).length ≤ P := poly_const_le (by omega) hE_pos
        (hfpar_len.trans (Nat.mul_le_mul (by dsimp only [CB, C3, C2, C1, D1]; omega)
          (Nat.pow_le_pow_right (Nat.succ_pos _) hD2_D3)))
      have hlight_enc : (encList encFormulaNode light).length ≤ 2 * P :=
        poly_stage_encList hlight_W
          (fun r hr => le_listMax (f := fun r => (encFormulaNode r).length) hr)
          (by dsimp only [CB]; omega : 3 * C3 + 1 ≤ CB) hE_pos
          (hlight_max.trans (Nat.mul_le_mul (by dsimp only [C3, C2, C1, D1]; omega)
            (Nat.pow_le_pow_right (Nat.succ_pos _)
              ((by dsimp only [D2]; omega : D1 ≤ D2).trans hD2_D3))))
      have h1P : 1 ≤ P := poly_const_le (by omega) hE_pos
        ((Nat.one_le_pow _ _ (Nat.succ_pos _)).trans (Nat.le_mul_of_pos_left _ (by omega)))
      enc_len [encFixStageIn_apply, encFixStageInFields]
    have hM_fs : (encFixParam fpar).length +
        listMax (fun r => (encFormulaNode r).length) light + 1 ≤ CB * (S + 1) ^ D3 :=
      hFS_arg.trans (Nat.mul_le_mul (by dsimp only [CB, C3, C2, C1, D1]; omega)
        (Nat.pow_le_pow_right (Nat.succ_pos _) hD2_D3))
    have hWS_fs : (fCnt + 1) * (light.length * 2 ^ fCnt + 1) * ((encFixParam fpar).length +
        listMax (fun r => (encFormulaNode r).length) light + 1) ^ dFS ≤ P := by
      rw [Nat.mul_assoc]
      exact (Nat.mul_le_mul_right _
        (by dsimp only [fCnt, mLo, hCnt, S]; omega : fCnt + 1 ≤ S + 1)).trans <|
        poly_stage_ws_pow (by omega) hN_fs (by dsimp only [E]; omega) hM_fs
    have hW0_fs : (light.length * 2 ^ fCnt + 1) * ((encFixParam fpar).length +
        listMax (fun r => (encFormulaNode r).length) light + 1) ^ dFS ≤ P :=
      poly_stage_w_pow (C := CB) (D := D3) (by omega) hN_fs (by dsimp only [E]; omega) hM_fs
    have hE : (encRoundState st).length ≤ K * (encRoundState st).length :=
      Nat.le_mul_of_pos_left _ (Nat.one_le_pow _ _ (by omega))
    have hH1 : (H + 1) ^ dHCnt ≤ P :=
      poly_linear_pow hCB_pos hD3_pos (by dsimp only [E]; omega) (by dsimp only [S]; omega)
    have hH2 : (H + 1) ^ dDMax ≤ P :=
      poly_linear_pow hCB_pos hD3_pos (by dsimp only [E]; omega) (by dsimp only [S]; omega)
    have hH3 : (H + 1) ^ dFpar ≤ P :=
      poly_linear_pow hCB_pos hD3_pos (by dsimp only [E]; omega) (by dsimp only [S]; omega)
    dsimp only [hsIn, fpar, light, hCnt, dMax, mLo, fCnt, P, W, S, H, M, roundHdr] at hHS_in hWS_hs
    dsimp only [hsIn, fpar, light, hCnt, dMax, mLo, fCnt, P, W, S, H, M, roundHdr] at hW0_hs hFS_in
    dsimp only [hsIn, fpar, light, hCnt, dMax, mLo, fCnt, P, W, S, H, M, roundHdr] at hWS_fs hW0_fs
    dsimp only [hsIn, fpar, light, hCnt, dMax, mLo, fCnt, P, W, S, H, M, roundHdr] at hH1 hH2 hH3 ⊢
    rw [poly_weaken_mul]
    omega

private theorem computableInO_shrinkRoundElse (q C_nat : ℕ) (hq : 1 ≤ q) :
    ∃ D, ComputableInO (shrinkRoundElse q C_nat) encRoundState encRoundState
      (fun st => (encRoundState st).length +
        (roundElseWork q C_nat st + 1) *
          ((encRoundHdr (roundHdr st)).length +
            listMax (fun r => (encFormulaNode r).length) st.good +
            st.good.length.size + (encNat st.bad).length + 1) ^ D)
      (fun st => (encRoundState st).length +
        (roundElseWork q C_nat st + 1) *
          ((encRoundHdr (roundHdr st)).length +
            listMax (fun r => (encFormulaNode r).length) st.good +
            st.good.length.size + (encNat st.bad).length + 1) ^ D) := by
  obtain ⟨_, _, _, pt_fixPar, pt_lNext, pt_mLo_b, pt_mLo_u⟩ := pt_roundHdrParams q C_nat hq
  obtain ⟨cfpar, dfpar_out, hcfpar⟩ := pt_fixPar.polyBounded_length.exists_le
  obtain ⟨dLNext, io_lNext⟩ := pt_lNext.exists_computableInO_pow
  obtain ⟨dMLo, io_mLo⟩ := pt_mLo_b.exists_computableInO_pow
  obtain ⟨dMLoU, io_mLoU⟩ := pt_mLo_u.exists_computableInO_pow
  obtain ⟨dReass, co_reass⟩ := computableInO_roundReassembled q C_nat hq
  obtain ⟨cHS, dHS_b, hHS_b⟩ := heavyStage_bounds
  obtain ⟨cFS, dFS_b, hFS_b⟩ := fixStage_bounds
  obtain ⟨dFG, io_fltG⟩ := computableInO_filterWithParam (encP := encUnary) (encA := encFormulaNode)
    (fun l (p : FormulaNode) => decide (leafCountToks p.toks ≤ l)) (by polytime)
  obtain ⟨dFB, io_fltB⟩ := computableInO_filterWithParam (encP := encUnary) (encA := encFormulaNode)
    (fun l (p : FormulaNode) => decide (l < leafCountToks p.toks)) (by polytime)
  obtain ⟨dAtt, io_att1⟩ := ComputableInO.streamMap
    (f := fun p : FormulaNode => (⟨p.vars, p.toks, 1⟩ : WeightedNode)) (by polytime)
  obtain ⟨dBF, io_BF⟩ := computableInO_bruteForceWeighted
  obtain ⟨dAdd, io_add⟩ := binary_add.exists_computableInO_pow
  have co_goodN := io_fltG.comp ((io_lNext.comp co_roundHdr).prod co_reass)
  have co_badN := io_fltB.comp ((io_lNext.comp co_roundHdr).prod co_reass)
  have co_badTot := io_add.comp (encRoundState_bad_inO.prod
    (io_BF.comp ((io_mLo.comp co_roundHdr).prod (io_att1.comp co_badN))))
  have co_else : ComputableInO (shrinkRoundElse q C_nat) encRoundState encRoundState _ _ :=
    (encRoundState_mk_inO encRoundState_env_inO (io_mLoU.comp co_roundHdr)
      (io_lNext.comp co_roundHdr) co_goodN co_badTot).of_enc_eq fun _ => rfl
  let E := dLNext + dMLo + dMLoU + dReass + dFG + dFB + dAtt + dBF + dAdd + 2
  let D1 := dHS_b + 1
  let D2 := dfpar_out + D1
  let D3 := D2 * (dFS_b + 1) + 2
  let D := D3 * E + 2
  let C1 := cHS * 20 ^ D1 + 10
  let C2 := cfpar + C1 + 10
  let C3 := cFS * (2 * C2) ^ dFS_b + C2 + 10
  let CB := 20 * C3 + 20 * (3 * C_nat + 32) + 20
  let K := CB ^ E
  refine ⟨D, co_else.weaken ⟨80 * K, fun st => ?_⟩ ⟨80 * K, fun st => ?_⟩⟩
  all_goals
    dsimp only [Function.comp_apply, encStateStream]
    set H := (encRoundHdr (roundHdr st)).length
    set M := listMax (fun r => (encFormulaNode r).length) st.good
    set S := H + M + st.good.length.size + (encNat st.bad).length
    set W := roundElseWork q C_nat st
    set P := K * ((W + 1) * (S + 1) ^ D)
    set mLo := (st.nCur - st.nCur / 10) / (2 * 2 ^ talA st.env.n)
    set lNext := 2 * roundBX q C_nat (roundHdr st)
    set reass := roundReassembled q C_nat st
    set badN := reass.filter fun p => decide (lNext < leafCountToks p.toks)
    set badW := badN.map fun p => (⟨p.vars, p.toks, 1⟩ : WeightedNode)
    obtain ⟨_, _, hmH, _, hlNext, _, _, _, hreass_W, hbadN_W, hN_bf,
      _, _, _, hreass_max, hbadN_max, hbadW_max, hbadN_sz, hbadSat_sz⟩ :=
      shrinkRoundElse_size_invs q C_nat hcfpar hHS_b hFS_b st
    have hreass_m : listMax (fun r => (encFormulaNode r).length) reass ≤ C3 * (S + 1) ^ D3 :=
      hreass_max
    have hbadN_m : listMax (fun r => (encFormulaNode r).length) badN ≤ C3 * (S + 1) ^ D3 :=
      hbadN_max
    have hbadW_m : listMax (fun u => (encWeightedNode u).length) badW ≤ 3 * C3 * (S + 1) ^ D3 :=
      hbadW_max
    have hS1_D3 : S + 1 ≤ (S + 1) ^ D3 := Nat.le_self_pow (by dsimp only [D3]; omega) _
    have hCB_pos : 6 ≤ CB := by dsimp only [CB]; omega
    have hE_pos : 1 ≤ E := by dsimp only [E]; omega
    have hD3_pos : 1 ≤ D3 := by dsimp only [D3]; omega
    have hC3_CB : 3 * C3 + 1 ≤ CB := by dsimp only [CB]; omega
    have hReass_P : (W + 1) * (S + 1) ^ dReass ≤ P :=
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _)
        ((show dReass ≤ E by dsimp only [E]; omega).trans
          ((Nat.le_mul_of_pos_left E hD3_pos).trans (Nat.le_add_right _ 2))))).trans
        (Nat.le_mul_of_pos_left _ (Nat.one_le_pow _ _ (by omega)))
    have hreass_enc : (encList encFormulaNode reass).length ≤ 2 * P :=
      poly_stage_encList hreass_W
        (fun r hr => le_listMax (f := fun r => (encFormulaNode r).length) hr)
        hC3_CB hE_pos (hreass_m.trans (Nat.mul_le_mul_right _ (by omega : C3 ≤ 3 * C3)))
    have hlNext_P : (encUnary lNext).length ≤ P := poly_const_le (by omega) hE_pos (by
      rw [encUnary_apply, List.length_replicate]
      exact (hlNext.trans (Nat.mul_le_mul_left _
        ((by dsimp only [S]; omega : H + 1 ≤ S + 1).trans hS1_D3))).trans
        (Nat.mul_le_mul_right _ (by dsimp only [CB]; omega)))
    have h1P : 1 ≤ P := poly_const_le (by omega) hE_pos
      ((Nat.one_le_pow _ _ (Nat.succ_pos _)).trans (Nat.le_mul_of_pos_left _ (by omega)))
    have hflt_in : (encProd encUnary (encList encFormulaNode) (lNext, reass)).length ≤ 10 * P := by
      enc_len [-encUnary_apply]
    have hM_flt : (encUnary lNext).length +
        listMax (fun r => (encFormulaNode r).length) reass + 1 ≤ CB * (S + 1) ^ D3 := by
      rw [encUnary_apply, List.length_replicate]
      have h1 : 1 ≤ (S + 1) ^ D3 := Nat.one_le_pow _ _ (Nat.succ_pos _)
      have h2 := hlNext.trans (Nat.mul_le_mul_left _
        ((by dsimp only [S]; omega : H + 1 ≤ S + 1).trans hS1_D3))
      have hsum : (6 * C_nat + 32 + C3 + 1) * (S + 1) ^ D3 ≤ CB * (S + 1) ^ D3 :=
        Nat.mul_le_mul_right _ (by dsimp only [CB]; omega)
      simp only [Nat.add_mul, Nat.one_mul] at h2 hsum
      omega
    have hFG_P : (reass.length + 1) * ((encUnary lNext).length +
        listMax (fun r => (encFormulaNode r).length) reass + 1) ^ dFG ≤ P :=
      poly_stage_w_pow (by omega) hreass_W (by dsimp only [E]; omega) hM_flt
    have hFB_P : (reass.length + 1) * ((encUnary lNext).length +
        listMax (fun r => (encFormulaNode r).length) reass + 1) ^ dFB ≤ P :=
      poly_stage_w_pow (by omega) hreass_W (by dsimp only [E]; omega) hM_flt
    have hbadN_enc : (encList encFormulaNode badN).length ≤ 2 * P :=
      poly_stage_encList hbadN_W
        (fun r hr => le_listMax (f := fun r => (encFormulaNode r).length) hr)
        hC3_CB hE_pos (hbadN_m.trans (Nat.mul_le_mul_right _ (by omega : C3 ≤ 3 * C3)))
    have hAtt_P : (badN.length + 1) *
        (listMax (fun r => (encFormulaNode r).length) badN + 1) ^ dAtt ≤ P :=
      poly_stage_w_pow (by omega) hbadN_W (by dsimp only [E]; omega) (by
        have h1 : 1 ≤ (S + 1) ^ D3 := Nat.one_le_pow _ _ (Nat.succ_pos _)
        have hsum : (C3 + 1) * (S + 1) ^ D3 ≤ CB * (S + 1) ^ D3 :=
          Nat.mul_le_mul_right _ (by dsimp only [CB]; omega)
        simp only [Nat.add_mul, Nat.one_mul] at hsum
        omega)
    have hbadW_enc : (encList encWeightedNode badW).length ≤ 2 * P :=
      poly_stage_encList (by rw [List.length_map]; exact hbadN_W)
        (fun u hu => le_listMax (f := fun u => (encWeightedNode u).length) hu) hC3_CB hE_pos hbadW_m
    have hm_P : (encNat mLo).length ≤ P := poly_const_le (by omega) hE_pos (by
      rw [encNat_apply, Nat.size_eq_bits_len]
      exact (((Nat.size_le_self _).trans (by dsimp only [S]; omega)).trans hS1_D3).trans
        (Nat.le_mul_of_pos_left _ (by omega)))
    have hBF_in : (encProd encNat (encList encWeightedNode) (mLo, badW)).length ≤ 10 * P := by
      enc_len
    have hM_bf : mLo + badW.length.size +
        listMax (fun u => (encWeightedNode u).length) badW + 1 ≤ CB * (S + 1) ^ D3 := by
      have hbl : badW.length = badN.length := List.length_map ..
      rw [hbl]
      have h0 : mLo + badN.length.size + 1 ≤ 4 * (S + 1) ^ D3 :=
        (show mLo + badN.length.size + 1 ≤ 4 * (S + 1) by
          dsimp only [mLo, badN, lNext, reass, roundReassembled, S] at hbadN_sz ⊢
          omega).trans (Nat.mul_le_mul_left 4 hS1_D3)
      have hsum : (4 + 3 * C3) * (S + 1) ^ D3 ≤ CB * (S + 1) ^ D3 :=
        Nat.mul_le_mul_right _ (by dsimp only [CB]; omega)
      rw [Nat.add_mul] at hsum
      omega
    have hWS_bf : (mLo + 1) * (badW.length * 2 ^ mLo + 1) * (mLo + badW.length.size +
        listMax (fun u => (encWeightedNode u).length) badW + 1) ^ dBF ≤ P := by
      rw [Nat.mul_assoc]
      exact (Nat.mul_le_mul_right _ (by dsimp only [mLo, S]; omega : mLo + 1 ≤ S + 1)).trans <|
        poly_stage_ws_pow (by omega) hN_bf (by dsimp only [E]; omega) hM_bf
    have hW0_bf : (badW.length * 2 ^ mLo + 1) * (mLo + badW.length.size +
        listMax (fun u => (encWeightedNode u).length) badW + 1) ^ dBF ≤ P :=
      poly_stage_w_pow (by omega) hN_bf (by dsimp only [E]; omega) hM_bf
    have hAdd_P :
        ((encProd encNat encNat (st.bad, bruteForceWeighted mLo badW)).length + 1) ^ dAdd ≤ P :=
      poly_linear_pow hCB_pos hD3_pos (by dsimp only [E]; omega) (by
        have hsat : (encNat (bruteForceWeighted mLo badW)).length ≤
            st.good.length.size + 2 * H := hbadSat_sz
        have : (encNat st.bad).length ≤ S := by dsimp only [S]; omega
        have : st.good.length.size + 2 * H ≤ 2 * S := by dsimp only [S]; omega
        enc_len)
    have hE : (encRoundState st).length ≤ K * (encRoundState st).length :=
      Nat.le_mul_of_pos_left _ (Nat.one_le_pow _ _ (by omega))
    have hH4 : (H + 1) ^ dLNext ≤ P :=
      poly_linear_pow hCB_pos hD3_pos (by dsimp only [E]; omega) (by dsimp only [S]; omega)
    have hH5 : (H + 1) ^ dMLo ≤ P :=
      poly_linear_pow hCB_pos hD3_pos (by dsimp only [E]; omega) (by dsimp only [S]; omega)
    have hH6 : (H + 1) ^ dMLoU ≤ P :=
      poly_linear_pow hCB_pos hD3_pos (by dsimp only [E]; omega) (by dsimp only [S]; omega)
    dsimp only [mLo, lNext, reass, badN, badW, P, W, S, H, M, roundHdr] at hReass_P hflt_in hFG_P
    dsimp only [mLo, lNext, reass, badN, badW, P, W, S, H, M, roundHdr] at hFB_P hbadN_enc hAtt_P
    dsimp only [mLo, lNext, reass, badN, badW, P, W, S, H, M, roundHdr] at hBF_in hWS_bf hW0_bf
    dsimp only [mLo, lNext, reass, badN, badW, P, W, S, H, M, roundHdr] at hAdd_P hH4 hH5 hH6 ⊢
    rw [poly_weaken_mul]
    omega

theorem computableInO_shrinkRound (q C_nat : ℕ) (hq : 1 ≤ q) :
    ∃ D, ComputableInO (shrinkRound q C_nat) encRoundState encRoundState
      (fun st => (encRoundState st).length +
        (roundWork q C_nat st + 1) *
          ((encRoundHdr (roundHdr st)).length +
            listMax (fun r => (encFormulaNode r).length) st.good +
            st.good.length.size + (encNat st.bad).length + 1) ^ D)
      (fun st => (encRoundState st).length +
        (roundWork q C_nat st + 1) *
          ((encRoundHdr (roundHdr st)).length +
            listMax (fun r => (encFormulaNode r).length) st.good +
            st.good.length.size + (encNat st.bad).length + 1) ^ D) := by
  obtain ⟨pt_stop, _, _, _, _, _, _⟩ := pt_roundHdrParams q C_nat hq
  obtain ⟨dStop, io_stop⟩ := pt_stop.exists_computableInO_pow
  obtain ⟨dElse, io_else⟩ := computableInO_shrinkRoundElse q C_nat hq
  have co_ite : ComputableInO (shrinkRound q C_nat) encRoundState encRoundState _ _ :=
    ((io_stop.comp co_roundHdr).ite (ComputableInO.of_eq fun _ => rfl) io_else).of_enc_eq
      fun _ => rfl
  let D := dStop + dElse
  refine ⟨D, co_ite.weaken ⟨4, fun st => ?_⟩ ⟨4, fun st => ?_⟩⟩
  all_goals
    dsimp only [Function.comp_apply]
    set S := (encRoundHdr (roundHdr st)).length +
      listMax (fun r => (encFormulaNode r).length) st.good +
      st.good.length.size + (encNat st.bad).length
    have hStop : ((encRoundHdr (roundHdr st)).length + 1) ^ dStop ≤
        (roundWork q C_nat st + 1) * (S + 1) ^ D :=
      ((Nat.pow_le_pow_left (by dsimp [S]; omega) dStop).trans
        (Nat.pow_le_pow_right (Nat.succ_pos _) (by dsimp [D]; omega))).trans
        (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
    by_cases hfl : roundStopFlag q (roundHdr st) = true
    · rw [ite_eq_left hfl]; omega
    · rw [ite_eq_right hfl]
      have hfl_f : roundStopFlag q (roundHdr st) = false := Bool.eq_false_iff.2 hfl
      have hW : roundElseWork q C_nat st = roundWork q C_nat st := by
        unfold roundWork roundElseWork roundBadNext
        rw [hfl_f]; simp only [Bool.false_eq_true, ↓reduceIte]
      have hpow : (S + 1) ^ dElse ≤ (S + 1) ^ D :=
        Nat.pow_le_pow_right (Nat.succ_pos _) (by dsimp only [D]; omega)
      have hmul := Nat.mul_le_mul_left (roundWork q C_nat st + 1) hpow
      rw [hW]; omega

/-! ### `talFinalStage` streaming bound -/

private theorem talFinalStage_leaves_enc (p : FinalIn) (k : ℕ) (hk : k ≤ p.state.nCur - p.m) :
    let M := listMax (fun r => (encFormulaNode r).length) p.state.good
    (branchWeightedPass^[k] (p.state.good.map fun q => ⟨q.vars, q.toks, 1⟩)).length ≤
      p.state.good.length * 2 ^ (p.state.nCur - p.m) ∧
    ∀ q ∈ branchWeightedPass^[k] (p.state.good.map fun q => ⟨q.vars, q.toks, 1⟩),
      (encWeightedNode q).length ≤ 16 * (2 * M + 14) ^ 2 := by
  intro M
  obtain ⟨hl, hm⟩ := branchWeightedPass_enc_bound
    (p.state.good.map fun r => (⟨r.vars, r.toks, 1⟩ : WeightedNode)) (2 * M + 2) k fun q hq => by
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hq
      have hrm := le_listMax (f := fun x => (encFormulaNode x).length) hr
      have hrm' : 2 * ((encList encNat) r.vars).length + 1 + (encNnfToks r.toks).length ≤
          (encFormulaNode r).length := by enc_len [encFormulaNode_apply, encFormulaNodeFields]
      dsimp only [M]
      enc_len [encWeightedNode_apply, encWeightedNodeFields, encNat_apply,
        Nat.size_eq_bits_len, Nat.size_one]
  rw [List.length_map] at hl
  exact ⟨hl.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hk)), hm⟩

private theorem talFinalStage_size_invs {cKey dKey_b : ℕ}
    (hcKey : ∀ q : WeightedNode,
      (encProd encBits encNnfToks
        (toksKey (renameNnfToks q.vars q.toks), renameNnfToks q.vars q.toks)).length ≤
        cKey * ((encWeightedNode q).length + 1) ^ dKey_b)
    (p : FinalIn) :
    let M := listMax (fun r => (encFormulaNode r).length) p.state.good
    let Bw := 16 * (2 * M + 14) ^ 2
    let Mk := cKey * (Bw + 1) ^ dKey_b
    let S := p.m + p.bKey + p.state.nCur + p.state.good.length.size +
      M + (encNat p.state.bad).length
    let Dk := 2 * dKey_b + 2
    let Ck := cKey * (16 * 16 ^ 2 + 2) ^ dKey_b + 16 * 16 ^ 2 + 10
    let leaves := branchWeightedPass^[p.state.nCur - p.m]
      (p.state.good.map fun q => ⟨q.vars, q.toks, 1⟩)
    let keyed := leaves.map fun q =>
      (toksKey (renameNnfToks q.vars q.toks), renameNnfToks q.vars q.toks)
    let sorted := radixSortLSB p.bKey keyed
    let uniq := dedupSorted sorted
    let wU := uniq.map fun q => (⟨List.range p.m, q.1, q.2⟩ : WeightedNode)
    Bw + 1 ≤ Ck * (S + 1) ^ Dk ∧
    Mk ≤ Ck * (S + 1) ^ Dk ∧
    (∀ kt ∈ keyed, (encProd encBits encNnfToks kt).length ≤ Mk) ∧
    sorted.length = leaves.length ∧
    (∀ kt ∈ sorted, (encProd encBits encNnfToks kt).length ≤ Mk) ∧
    sorted.length.size ≤ p.state.good.length.size + p.state.nCur ∧
    uniq.length ≤ leaves.length ∧
    uniq.length.size ≤ p.state.good.length.size + p.state.nCur ∧
    (∀ u ∈ uniq, (encProd encNnfToks encNat u).length ≤ 3 * Ck * (S + 1) ^ Dk) ∧
    (∀ q ∈ wU, (encWeightedNode q).length ≤ 10 * Ck * (S + 1) ^ Dk) ∧
    (encNat (bruteForceWeighted p.m wU)).length ≤
      p.state.good.length.size + p.state.nCur + p.m := by
  intro M Bw Mk S Dk Ck leaves keyed sorted uniq wU
  have hBw_le : Bw + 1 ≤ (16 * 16 ^ 2 + 2) * (S + 1) ^ 2 := by
    have h2 : (2 * M + 14) ^ 2 ≤ 16 ^ 2 * (S + 1) ^ 2 :=
      (Nat.pow_le_pow_left (by dsimp only [S]; omega : 2 * M + 14 ≤ 16 * (S + 1)) 2).trans_eq
        (by ring)
    have h3 : 1 ≤ (S + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos _)
    dsimp only [Bw]
    nlinarith
  have hMk_le : Mk ≤ Ck * (S + 1) ^ Dk := by
    have h1 := Nat.pow_le_pow_left hBw_le dKey_b
    rw [Nat.mul_pow, ← pow_mul] at h1
    exact (Nat.mul_le_mul_left cKey h1).trans <| by
      rw [← Nat.mul_assoc]
      exact Nat.mul_le_mul (by dsimp only [Ck]; omega)
        (Nat.pow_le_pow_right (Nat.succ_pos _) (by dsimp only [Dk]; omega))
  have hBw_Ck : Bw + 1 ≤ Ck * (S + 1) ^ Dk :=
    hBw_le.trans (Nat.mul_le_mul (by dsimp only [Ck]; omega)
      (Nat.pow_le_pow_right (Nat.succ_pos _) (by dsimp only [Dk]; omega)))
  obtain ⟨hlv_len, hlv_el⟩ := talFinalStage_leaves_enc p (p.state.nCur - p.m) le_rfl
  have hkey_el : ∀ kt ∈ keyed, (encProd encBits encNnfToks kt).length ≤ Mk := fun kt hkt => by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hkt
    exact (hcKey q).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      (by
        have := hlv_el q hq
        dsimp only [Bw, M]
        omega) _))
  have hsort_len : sorted.length = leaves.length :=
    ((perm_radixSortLSB p.bKey keyed).length_eq).trans (List.length_map ..)
  have hsort_el : ∀ kt ∈ sorted, (encProd encBits encNnfToks kt).length ≤ Mk :=
    fun kt hkt => hkey_el kt ((perm_radixSortLSB p.bKey keyed).mem_iff.1 hkt)
  have hsort_sz : sorted.length.size ≤ p.state.good.length.size + p.state.nCur := by
    rw [hsort_len]
    exact size_le_add_of_le_mul_two_pow (hlv_len.trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))))
  have huniq_len : uniq.length ≤ leaves.length := (length_dedupSorted_le sorted).trans_eq hsort_len
  have huniq_el : ∀ u ∈ uniq, (encProd encNnfToks encNat u).length ≤ 3 * Ck * (S + 1) ^ Dk := by
    intro u hu
    obtain ⟨hmem, hcnt⟩ := dedupSorted_mem_and_cnt sorted u hu
    obtain ⟨kt, hkt, hu1⟩ := List.mem_map.1 hmem
    have hktm := hsort_el kt hkt
    have htok_le : (encNnfToks u.1).length ≤ Mk := by
      rw [← hu1]
      have : (encNnfToks kt.2).length ≤ (encProd encBits encNnfToks kt).length := by enc_len
      omega
    have hcnt_le : (encNat u.2).length ≤ S := by
      rw [encNat_apply, Nat.size_eq_bits_len]
      have := (Nat.size_le_size hcnt).trans hsort_sz
      dsimp only [S]
      omega
    have hS_Ck : S + 1 ≤ Ck * (S + 1) ^ Dk :=
      (Nat.le_self_pow (by dsimp only [Dk]; omega) _).trans
        (Nat.le_mul_of_pos_left _ (by dsimp only [Ck]; omega))
    have hp := @length_encProd _ _ encNnfToks encNat u
    nlinarith
  have hwU_el : ∀ q ∈ wU, (encWeightedNode q).length ≤ 10 * Ck * (S + 1) ^ Dk := by
    intro q hq
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hq
    have hum := huniq_el u hu
    have hrange : (encList encNat (List.range p.m)).length ≤ 3 * (S + 1) ^ 2 := by
      have h1 : (encList encNat (List.range p.m)).length ≤ p.m * (2 * p.m + 1) :=
        length_encList_le_mul encNat (by rw [List.length_range]) fun v hv => by
          rw [encNat_apply, Nat.size_eq_bits_len]
          exact (Nat.size_le_self _).trans (List.mem_range.1 hv).le
      exact h1.trans ((Nat.mul_le_mul (by dsimp only [S]; omega : p.m ≤ S + 1)
        (by dsimp only [S]; omega : 2 * p.m + 1 ≤ 3 * (S + 1))).trans_eq (by ring))
    have hS2 : 3 * (S + 1) ^ 2 ≤ Ck * (S + 1) ^ Dk :=
      Nat.mul_le_mul (by dsimp only [Ck]; omega)
        (Nat.pow_le_pow_right (Nat.succ_pos _) (by dsimp only [Dk]; omega))
    have hCkp : 10 ≤ Ck * (S + 1) ^ Dk := by
      have := Nat.mul_le_mul (show 10 ≤ Ck by dsimp only [Ck]; omega)
        (Nat.one_le_pow Dk (S + 1) (Nat.succ_pos _))
      omega
    have h1 : (encWeightedNode ⟨List.range p.m, u.1, u.2⟩).length =
        2 * (encList encNat (List.range p.m)).length + 1 +
          (encProd encNnfToks encNat u).length := by
      simp only [encWeightedNode_apply, encWeightedNodeFields, length_encProd]
    nlinarith
  have hfSat_sz : (encNat (bruteForceWeighted p.m wU)).length ≤
      p.state.good.length.size + p.state.nCur + p.m := by
    rw [encNat_apply, Nat.size_eq_bits_len]
    have h1 := bruteForceWeighted_le_sum p.m wU
    have hsum_wU : (wU.map (·.weight)).sum = sorted.length := by
      have hmap : wU.map (·.weight) = uniq.map fun u => u.2 * 1 := by
        dsimp only [wU]
        rw [List.map_map]
        congr 1
        funext u
        simp
      rw [hmap]
      have hkey_inj : ∀ a ∈ sorted, ∀ b ∈ sorted, a.1 = b.1 → a.2 = b.2 := fun a ha b hb heq => by
        obtain ⟨_, _, rfl⟩ := List.mem_map.1 ((perm_radixSortLSB p.bKey keyed).mem_iff.1 ha)
        obtain ⟨_, _, rfl⟩ := List.mem_map.1 ((perm_radixSortLSB p.bKey keyed).mem_iff.1 hb)
        exact encNnfToks.injective (List.append_cancel_right heq)
      simpa [uniq] using dedupSorted_weighted_sum (fun _ => 1) sorted hkey_inj
    rw [hsum_wU] at h1
    exact (size_le_add_of_le_mul_two_pow h1).trans (by omega)
  exact ⟨hBw_Ck, hMk_le, hkey_el, hsort_len, hsort_el, hsort_sz, huniq_len,
    (Nat.size_le_size (length_dedupSorted_le sorted)).trans hsort_sz, huniq_el, hwU_el, hfSat_sz⟩

private theorem liftFinalState {α : Type} {enc : α ↪ List Bool} {f : RoundState → α}
    (hf : ComputableInO f encRoundState enc
      (fun st => (encRoundState st).length) (fun st => (encRoundState st).length)) :
    ComputableInO (fun p : FinalIn => f p.state) encFinalIn enc
      (fun p => (encFinalIn p).length) (fun p => (encFinalIn p).length) :=
  (hf.comp encFinalIn_state_inO).weaken
    ⟨2, fun p => by dsimp only; have := encFinalIn_state_length_le p; omega⟩
    ⟨2, fun p => by dsimp only; have := encFinalIn_state_length_le p; omega⟩

private theorem computableInO_talFinalUniq :
    ∃ D, ComputableInO (fun p : FinalIn => talFinalUniq p.m p.bKey p.state)
      encFinalIn (encList (encProd encNnfToks encNat))
      (fun p =>
        let L_len := p.state.good.length * 2 ^ (p.state.nCur - p.m)
        let S := p.m + p.bKey + p.state.nCur + p.state.good.length.size +
          listMax (fun r => (encFormulaNode r).length) p.state.good + (encNat p.state.bad).length
        (encFinalIn p).length + (L_len + 1) * (S + 1) ^ D)
      (fun p =>
        let L_len := p.state.good.length * 2 ^ (p.state.nCur - p.m)
        let S := p.m + p.bKey + p.state.nCur + p.state.good.length.size +
          listMax (fun r => (encFormulaNode r).length) p.state.good + (encNat p.state.bad).length
        (encFinalIn p).length + (L_len + 1) * (S + 1) ^ D) := by
  obtain ⟨dSub, io_sub⟩ := (unary_to_binary.comp unary_sub).exists_computableInO_pow
  obtain ⟨dAtt, io_att1⟩ := ComputableInO.streamMap
    (f := fun q : FormulaNode => (⟨q.vars, q.toks, 1⟩ : WeightedNode)) (by polytime)
  obtain ⟨dp, co_step⟩ := computableInO_streamPass pt_branchWeightedStep
  have co_leaves := computableInO_iterPass (pass := branchWeightedPass)
    (io_sub.comp ((liftFinalState encRoundState_nCur_inO).prod encFinalIn_m_inO))
    (io_att1.comp (liftFinalState encRoundState_good_inO)) co_step talFinalStage_leaves_enc
  obtain ⟨dKey, io_key⟩ := ComputableInO.streamMap pt_weightedToKeyTok
  obtain ⟨cKey, dKey_b, hcKey⟩ := pt_weightedToKeyTok.polyBounded_length.exists_le
  have co_keyed := io_key.comp co_leaves
  obtain ⟨dBin, io_u2b⟩ := unary_to_binary.exists_computableInO_pow
  let Mfn : FinalIn → ℕ := fun p => listMax (fun r => (encFormulaNode r).length) p.state.good
  let Bw : FinalIn → ℕ := fun p => 16 * (2 * Mfn p + 14) ^ 2
  let Mk : FinalIn → ℕ := fun p => cKey * (Bw p + 1) ^ dKey_b
  obtain ⟨dRS, io_rs⟩ := computableInO_radixSortLSB (encα := encNnfToks)
    (b := fun p : FinalIn => p.bKey)
    (L := fun p : FinalIn =>
      (branchWeightedPass^[p.state.nCur - p.m] (p.state.good.map fun q => ⟨q.vars, q.toks, 1⟩)).map
        fun q => (toksKey (renameNnfToks q.vars q.toks), renameNnfToks q.vars q.toks))
    (io_u2b.comp encFinalIn_bKey_inO) (co_keyed.of_enc_eq fun _ => rfl) (M := Mk) fun p kt hkt =>
      (talFinalStage_size_invs hcKey p).2.2.1 kt hkt
  obtain ⟨dDed, io_ded⟩ := computableInO_dedupSorted
  have co_uniq : ComputableInO (fun p : FinalIn => talFinalUniq p.m p.bKey p.state)
      encFinalIn (encList (encProd encNnfToks encNat)) _ _ :=
    (io_ded.comp io_rs).of_enc_eq fun _ => rfl
  let E := dSub + dAtt + dp + dKey + dBin + dRS + dDed + 2
  let Dk := 2 * dKey_b + 2
  let D := Dk * E + 2
  let Ck := cKey * (16 * 16 ^ 2 + 2) ^ dKey_b + 16 * 16 ^ 2 + 10
  let K := (20 * Ck) ^ E
  refine ⟨D, co_uniq.weaken ⟨60 * K, fun p => ?_⟩ ⟨60 * K, fun p => ?_⟩⟩
  all_goals
    dsimp only [Function.comp_apply, encStateStream]
    set L_len := p.state.good.length * 2 ^ (p.state.nCur - p.m)
    set S := p.m + p.bKey + p.state.nCur + p.state.good.length.size +
      Mfn p + (encNat p.state.bad).length
    set P := K * ((L_len + 1) * (S + 1) ^ D)
    set lv := branchWeightedPass^[p.state.nCur - p.m]
      (p.state.good.map fun q => (⟨q.vars, q.toks, 1⟩ : WeightedNode))
    set keyed := lv.map fun q =>
      (toksKey (renameNnfToks q.vars q.toks), renameNnfToks q.vars q.toks)
    set sorted := radixSortLSB p.bKey keyed
    obtain ⟨hBw_Ck, hMk_le, _, hsort_len, hsort_el, hsort_sz, _, _, _, _, _⟩ :=
      talFinalStage_size_invs hcKey p
    have hBw_Ck' : Bw p + 1 ≤ Ck * (S + 1) ^ Dk := hBw_Ck
    have hMk_le' : Mk p ≤ Ck * (S + 1) ^ Dk := hMk_le
    have hsort_el' : ∀ kt ∈ sorted, (encProd encBits encNnfToks kt).length ≤ Mk p := hsort_el
    obtain ⟨hlv_len, hlv_el⟩ := talFinalStage_leaves_enc p (p.state.nCur - p.m) le_rfl
    have hS1_Dk : S + 1 ≤ (S + 1) ^ Dk := Nat.le_self_pow (by dsimp only [Dk]; omega) _
    have hCk_pos : 6 ≤ 20 * Ck := by dsimp only [Ck]; omega
    have hE_pos : 1 ≤ E := by dsimp only [E]; omega
    have hDk_pos : 1 ≤ Dk := by dsimp only [Dk]; omega
    have h10Ck : 10 * Ck + 1 ≤ 20 * Ck := by dsimp only [Ck]; omega
    have hBw_10 : Bw p ≤ 10 * Ck * (S + 1) ^ Dk :=
      (Nat.le_succ _).trans
        (hBw_Ck'.trans (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left Ck (by decide))))
    have hBw_20 : Bw p + 1 ≤ 20 * Ck * (S + 1) ^ Dk :=
      hBw_Ck'.trans (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left Ck (by decide)))
    have hL2B : L_len * (2 * Bw p + 1) ≤ 2 * P :=
      poly_w_big (h10Ck.trans (Nat.le_self_pow (by omega) _))
        ((Nat.le_mul_of_pos_right Dk (by omega : 0 < E)).trans (Nat.le_add_right _ 2)) hBw_10
    have hL_dp : (L_len + 1) * (Bw p + 1) ^ dp ≤ P :=
      poly_stage_w_pow (W := L_len) (N := L_len) (by omega) le_rfl (by dsimp only [E]; omega) hBw_20
    have hsub_len : (encNat (p.state.nCur - p.m)).length ≤ S := by
      rw [encNat_apply, Nat.size_eq_bits_len]
      exact (Nat.size_le_self _).trans (by dsimp only [S]; omega)
    have hsub_P : (encNat (p.state.nCur - p.m)).length ≤ P :=
      (Nat.le_succ _).trans ((Nat.le_self_pow two_ne_zero _).trans
        (poly_linear_pow hCk_pos hDk_pos (by dsimp only [E]; omega) (by omega)))
    have hIterT : (p.state.nCur - p.m + 1) * (L_len * (2 * Bw p + 1) +
        (L_len + 1) * (Bw p + 1) ^ dp + L_len * (2 * Bw p + 1) +
        ((encNat (p.state.nCur - p.m)).length + 1) ^ 2) ≤ 20 * P := by
      have hA : (S + 1) * (L_len * (2 * Bw p + 1)) ≤ P := by
        have h1 : (S + 1) * ((L_len + 1) * (2 * Bw p + 1) ^ 1) ≤ P :=
          poly_stage_ws_pow (W := L_len) (N := L_len) (by omega) le_rfl hE_pos (by
            have h2b : 2 * Bw p + 1 ≤ 2 * (Ck * (S + 1) ^ Dk) := by omega
            exact (h2b.trans_eq (Nat.mul_assoc ..).symm).trans
              (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right Ck (by decide))))
        rw [pow_one] at h1
        exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.le_succ _))).trans h1
      have hB : (S + 1) * ((L_len + 1) * (Bw p + 1) ^ dp) ≤ P :=
        poly_stage_ws_pow (W := L_len) (N := L_len) (by omega) le_rfl (by dsimp only [E]; omega)
          hBw_20
      have hC : (S + 1) * ((encNat (p.state.nCur - p.m)).length + 1) ^ 2 ≤ P := by
        simpa only [Nat.zero_add, Nat.one_mul] using
          poly_stage_ws_pow (C := 20 * Ck) (D := Dk) (by omega) (Nat.zero_le L_len)
            (by dsimp only [E]; omega : 2 ≤ E)
            (((by omega : _ ≤ S + 1).trans hS1_Dk).trans (Nat.le_mul_of_pos_left _ (by omega)))
      refine (Nat.mul_le_mul_right _
        (by dsimp only [S]; omega : p.state.nCur - p.m + 1 ≤ S + 1)).trans ?_
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_add]
      omega
    have hlv_enc : (encList encWeightedNode lv).length ≤ 2 * P :=
      poly_stage_encList hlv_len hlv_el h10Ck hE_pos hBw_10
    have hKey_P : (lv.length + 1) * (listMax (fun q => (encWeightedNode q).length) lv + 1) ^ dKey ≤
        P :=
      poly_stage_w_pow (by omega) hlv_len (by dsimp only [E]; omega)
        ((Nat.add_le_add_right (listMax_le hlv_el) 1).trans hBw_20)
    have hM_rs : (encNat p.bKey).length + Mk p + 1 ≤ 20 * Ck * (S + 1) ^ Dk := by
      have hb : (encNat p.bKey).length + 1 ≤ Ck * (S + 1) ^ Dk := by
        rw [encNat_apply, Nat.size_eq_bits_len]
        have hs := Nat.size_le_self p.bKey
        exact ((show p.bKey.size + 1 ≤ S + 1 by dsimp only [S]; omega).trans hS1_Dk).trans
          (Nat.le_mul_of_pos_left _ (by dsimp only [Ck]; omega))
      have hsum := add_mul_le_twenty (c := Ck) (s := (S + 1) ^ Dk) (a := 1) (b := 1) (by decide)
      simp only [Nat.one_mul] at hsum
      omega
    have hRS_Tm : (p.bKey + 1) * ((keyed.length + 1) * ((encNat p.bKey).length + Mk p + 1) ^ dRS +
        1) ≤ 2 * P := by
      rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc]
      have hA : (p.bKey + 1) * (keyed.length + 1) *
          ((encNat p.bKey).length + Mk p + 1) ^ dRS ≤ P := by
        rw [Nat.mul_assoc]
        exact (Nat.mul_le_mul_right _ (by dsimp only [S]; omega : p.bKey + 1 ≤ S + 1)).trans <|
          poly_stage_ws_pow (by omega)
            (by dsimp only [keyed]; rw [List.length_map]; exact hlv_len)
            (by dsimp only [E]; omega) hM_rs
      have hB : p.bKey + 1 ≤ P := by
        simpa only [pow_one] using poly_linear_pow (W := L_len) hCk_pos hDk_pos hE_pos
          (by dsimp only [S]; omega : p.bKey + 1 ≤ 6 * (S + 1))
      omega
    have hRS_S1 : (keyed.length + 1) * (Mk p + 1) ≤ P := by
      simpa only [pow_one] using poly_stage_w_pow (C := 20 * Ck) (D := Dk) (by omega)
        (by dsimp only [keyed]; rw [List.length_map]; exact hlv_len) hE_pos (by
          have h1C : 1 ≤ Ck * (S + 1) ^ Dk :=
            (Nat.one_le_pow _ _ (Nat.succ_pos _)).trans
              (Nat.le_mul_of_pos_left _ (by dsimp only [Ck]; omega))
          have hsum := add_mul_le_twenty (c := Ck) (s := (S + 1) ^ Dk) (a := 1) (b := 1) (by decide)
          simp only [Nat.one_mul] at hsum
          omega)
    have hRS_S2 : ((encNat p.bKey).length + Mk p + 1) ^ dRS ≤ P :=
      poly_unit_pow (W := L_len) (by omega) (by dsimp only [E]; omega) (Nat.le_add_right _ 2) hM_rs
    have hsort_enc : (encList (encProd encBits encNnfToks) sorted).length ≤ 2 * P :=
      poly_stage_encList (hsort_len.trans_le hlv_len) hsort_el' h10Ck hE_pos
        (hMk_le'.trans (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left Ck (by decide))))
    have hDed_P : (sorted.length + 1) * (sorted.length.size +
        listMax (fun kt => (encProd encBits encNnfToks kt).length) sorted + 1) ^ dDed ≤ P :=
      poly_stage_w_pow (by omega) (hsort_len.trans_le hlv_len) (by dsimp only [E]; omega) (by
        have hSC : S + 1 ≤ Ck * (S + 1) ^ Dk :=
          hS1_Dk.trans (Nat.le_mul_of_pos_left _ (by dsimp only [Ck]; omega))
        have hlm := listMax_le hsort_el'
        have hsz : sorted.length.size + 1 ≤ S + 1 := by
          dsimp only [sorted, keyed, lv, S] at hsort_sz ⊢
          omega
        have hsum := add_mul_le_twenty (c := Ck) (s := (S + 1) ^ Dk) (a := 1) (b := 1) (by decide)
        simp only [Nat.one_mul] at hsum
        omega)
    have hSub_P : ((encProd encUnary encUnary (p.state.nCur, p.m)).length + 1) ^ dSub ≤ P :=
      poly_linear_pow hCk_pos hDk_pos (by dsimp only [E]; omega) (by dsimp only [S]; enc_len)
    have hBinB : ((encUnary p.bKey).length + 1) ^ dBin ≤ P :=
      poly_linear_pow hCk_pos hDk_pos (by dsimp only [E]; omega) (by dsimp only [S]; enc_len)
    have hAtt_P : (p.state.good.length + 1) * (Mfn p + 1) ^ dAtt ≤ P :=
      poly_stage_w_pow (by omega) (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
        (by dsimp only [E]; omega)
        (((by dsimp only [S]; omega : Mfn p + 1 ≤ S + 1).trans hS1_Dk).trans
          (Nat.le_mul_of_pos_left _ (by omega)))
    have hGood_le := (encRoundState_good_length_le p.state).trans (encFinalIn_state_length_le p)
    have hE : (encFinalIn p).length ≤ K * (encFinalIn p).length :=
      Nat.le_mul_of_pos_left _ (Nat.one_le_pow _ _ (by omega))
    dsimp only [lv, keyed, sorted, Bw, Mk, Mfn, P, S, L_len] at hL2B hL_dp hsub_P hIterT hlv_enc
    dsimp only [lv, keyed, sorted, Bw, Mk, Mfn, P, S, L_len] at hKey_P hRS_Tm hRS_S1 hRS_S2
    dsimp only [lv, keyed, sorted, Bw, Mk, Mfn, P, S, L_len] at hsort_enc hDed_P hSub_P hBinB
    dsimp only [lv, keyed, sorted, Bw, Mk, Mfn, P, S, L_len] at hAtt_P ⊢
    rw [poly_weaken_mul]
    omega

theorem computableInO_talFinalStage :
    ∃ D, ComputableInO (fun p : FinalIn => talFinalStage p.m p.bKey p.state) encFinalIn encNat
      (fun p =>
        let L_len := p.state.good.length * 2 ^ (p.state.nCur - p.m)
        let U_len := (talFinalUniq p.m p.bKey p.state).length
        let S := p.m + p.bKey + p.state.nCur + p.state.good.length.size +
          listMax (fun r => (encFormulaNode r).length) p.state.good + (encNat p.state.bad).length
        (encFinalIn p).length + (L_len + U_len * 2 ^ p.m + 1) * (S + 1) ^ D)
      (fun p =>
        let L_len := p.state.good.length * 2 ^ (p.state.nCur - p.m)
        let U_len := (talFinalUniq p.m p.bKey p.state).length
        let S := p.m + p.bKey + p.state.nCur + p.state.good.length.size +
          listMax (fun r => (encFormulaNode r).length) p.state.good + (encNat p.state.bad).length
        (encFinalIn p).length + (L_len + U_len * 2 ^ p.m + 1) * (S + 1) ^ D) := by
  obtain ⟨cKey, dKey_b, hcKey⟩ := pt_weightedToKeyTok.polyBounded_length.exists_le
  obtain ⟨dUniq, co_uniq⟩ := computableInO_talFinalUniq
  obtain ⟨dBin, io_u2b⟩ := unary_to_binary.exists_computableInO_pow
  have pt_attM : ComputableInPolyTime
      (fun q : ℕ × (List NnfTok × ℕ) => (⟨List.range q.1, q.2.1, q.2.2⟩ : WeightedNode))
      (encProd encUnary (encProd encNnfToks encNat)) encWeightedNode := by
    have _ : ComputableInPolyTime (fun q : ℕ × (List NnfTok × ℕ) => List.range q.1)
        (encProd encUnary (encProd encNnfToks encNat)) (encList encNat) :=
      (reencodeList range unary_to_binary).comp (fst _ _)
    polytime
  obtain ⟨dAttM, io_attM⟩ := computableInO_streamFlatMapWith _ (pt_attM.cons' (const []))
  have co_wU : ComputableInO (fun p : FinalIn =>
      (talFinalUniq p.m p.bKey p.state).map fun q => (⟨List.range p.m, q.1, q.2⟩ : WeightedNode))
      encFinalIn (encList encWeightedNode) _ _ :=
    (io_attM.comp (encFinalIn_m_inO.prod co_uniq)).of_enc_eq fun p =>
      congrArg (encList encWeightedNode) (List.map_eq_flatMap ..)
  obtain ⟨dBF, io_bf⟩ := computableInO_bruteForceWeighted
  obtain ⟨dAdd, io_add⟩ := binary_add.exists_computableInO_pow
  have co_tot : ComputableInO (fun p : FinalIn => talFinalStage p.m p.bKey p.state)
      encFinalIn encNat _ _ :=
    (io_add.comp ((liftFinalState encRoundState_bad_inO).prod
      (io_bf.comp ((io_u2b.comp encFinalIn_m_inO).prod co_wU)))).of_enc_eq fun _ => rfl
  let E := dUniq + dBin + dAttM + dBF + dAdd + 2
  let Dk := 2 * dKey_b + 2
  let D := Dk * E + 2
  let Ck := cKey * (16 * 16 ^ 2 + 2) ^ dKey_b + 16 * 16 ^ 2 + 10
  let K := (20 * Ck) ^ E
  refine ⟨D, co_tot.weaken ⟨40 * K, fun p => ?_⟩ ⟨40 * K, fun p => ?_⟩⟩
  all_goals
    dsimp only [Function.comp_apply, encStateStream]
    set L_len := p.state.good.length * 2 ^ (p.state.nCur - p.m)
    set uniq := talFinalUniq p.m p.bKey p.state
    set wU := uniq.map fun q => (⟨List.range p.m, q.1, q.2⟩ : WeightedNode)
    set W := L_len + uniq.length * 2 ^ p.m
    set S := p.m + p.bKey + p.state.nCur + p.state.good.length.size +
      listMax (fun r => (encFormulaNode r).length) p.state.good + (encNat p.state.bad).length
    set P := K * ((W + 1) * (S + 1) ^ D)
    obtain ⟨_, _, _, _, _, _, huniq_len, huniq_sz, huniq_el, hwU_el, hfSat_sz⟩ :=
      talFinalStage_size_invs hcKey p
    have huniq_el' : ∀ u ∈ uniq, (encProd encNnfToks encNat u).length ≤ 3 * Ck * (S + 1) ^ Dk :=
      huniq_el
    have hwU_el' : ∀ q ∈ wU, (encWeightedNode q).length ≤ 10 * Ck * (S + 1) ^ Dk := hwU_el
    obtain ⟨hlv_len, _⟩ := talFinalStage_leaves_enc p (p.state.nCur - p.m) le_rfl
    have hS1_Dk : S + 1 ≤ (S + 1) ^ Dk := Nat.le_self_pow (by dsimp only [Dk]; omega) _
    have hCk_pos : 6 ≤ 20 * Ck := by dsimp only [Ck]; omega
    have hE_pos : 1 ≤ E := by dsimp only [E]; omega
    have hDk_pos : 1 ≤ Dk := by dsimp only [Dk]; omega
    have h10Ck : 10 * Ck + 1 ≤ 20 * Ck := by dsimp only [Ck]; omega
    have hL_W : L_len ≤ W := Nat.le_add_right _ _
    have huniq_W : uniq.length ≤ W := (huniq_len.trans hlv_len).trans hL_W
    have hUniq_P : (L_len + 1) * (S + 1) ^ dUniq ≤ P :=
      (Nat.mul_le_mul (Nat.add_le_add_right hL_W 1) (Nat.pow_le_pow_right (Nat.succ_pos _)
        ((show dUniq ≤ E by dsimp only [E]; omega).trans
          ((Nat.le_mul_of_pos_left E hDk_pos).trans (Nat.le_add_right _ 2))))).trans
        (Nat.le_mul_of_pos_left _ (Nat.one_le_pow _ _ (by omega)))
    have huniq_enc : (encList (encProd encNnfToks encNat) uniq).length ≤ 2 * P :=
      poly_stage_encList huniq_W huniq_el' h10Ck hE_pos
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right Ck (by decide)))
    have hmU_P : (encUnary p.m).length ≤ P := by
      simpa only [pow_one] using poly_linear_pow (W := W) hCk_pos hDk_pos hE_pos
        (by dsimp only [S]; enc_len : (encUnary p.m).length ≤ 6 * (S + 1))
    have h1P : 1 ≤ P := poly_const_le (by omega) hE_pos
      ((Nat.one_le_pow _ _ (Nat.succ_pos _)).trans (Nat.le_mul_of_pos_left _ (by omega)))
    have hAttM_in : (encProd encUnary (encList (encProd encNnfToks encNat)) (p.m, uniq)).length ≤
        5 * P := by enc_len [-encUnary_apply]
    have hAttM_P : (uniq.length + 1) * ((encUnary p.m).length +
        listMax (fun u => (encProd encNnfToks encNat u).length) uniq + 1) ^ dAttM ≤ P :=
      poly_stage_w_pow (by omega) huniq_W (by dsimp only [E]; omega) (by
        rw [encUnary_apply, List.length_replicate]
        have hSC : p.m + 1 ≤ Ck * (S + 1) ^ Dk :=
          ((by dsimp only [S]; omega : p.m + 1 ≤ S + 1).trans hS1_Dk).trans
            (Nat.le_mul_of_pos_left _ (by dsimp only [Ck]; omega))
        have hlm := listMax_le huniq_el'
        have hsum := add_mul_le_twenty (c := Ck) (s := (S + 1) ^ Dk) (a := 1) (b := 3) (by decide)
        simp only [Nat.one_mul] at hsum
        omega)
    have hwU_enc : (encList encWeightedNode wU).length ≤ 2 * P :=
      poly_stage_encList (by dsimp only [wU]; rw [List.length_map]; exact huniq_W) hwU_el'
        h10Ck hE_pos le_rfl
    have hBF_in : (encProd encNat (encList encWeightedNode) (p.m, wU)).length ≤ 5 * P := by
      have hmN : (encNat p.m).length ≤ P := by
        simpa only [pow_one] using poly_linear_pow (W := W) hCk_pos hDk_pos hE_pos (by
          rw [encNat_apply, Nat.size_eq_bits_len]
          have := Nat.size_le_self p.m
          dsimp only [S]
          omega)
      enc_len
    have hM_bf : p.m + wU.length.size +
        listMax (fun q => (encWeightedNode q).length) wU + 1 ≤ 20 * Ck * (S + 1) ^ Dk := by
      have hwl : wU.length = uniq.length := List.length_map ..
      rw [hwl]
      have h0 : p.m + uniq.length.size + 1 ≤ 2 * Ck * (S + 1) ^ Dk :=
        ((show p.m + uniq.length.size + 1 ≤ 2 * (S + 1) by
          dsimp only [uniq, talFinalUniq, S] at huniq_sz ⊢
          omega).trans (Nat.mul_le_mul_left 2 hS1_Dk)).trans
          (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right 2 (by dsimp only [Ck]; omega)))
      have hlm := listMax_le hwU_el'
      have hsum := add_mul_le_twenty (c := Ck) (s := (S + 1) ^ Dk) (a := 2) (b := 10) (by decide)
      omega
    have hWS_bf : (p.m + 1) * (wU.length * 2 ^ p.m + 1) *
        (p.m + wU.length.size + listMax (fun q => (encWeightedNode q).length) wU + 1) ^ dBF ≤
        P := by
      rw [Nat.mul_assoc]
      exact (Nat.mul_le_mul_right _ (by dsimp only [S]; omega : p.m + 1 ≤ S + 1)).trans <|
        poly_stage_ws_pow (by omega)
          (by dsimp only [wU]; rw [List.length_map]; exact Nat.le_add_left _ _)
          (by dsimp only [E]; omega) hM_bf
    have hW0_bf : (wU.length * 2 ^ p.m + 1) * (p.m + wU.length.size +
        listMax (fun q => (encWeightedNode q).length) wU + 1) ^ dBF ≤ P :=
      poly_stage_w_pow (by omega)
        (by dsimp only [wU]; rw [List.length_map]; exact Nat.le_add_left _ _)
        (by dsimp only [E]; omega) hM_bf
    have hBinM : ((encUnary p.m).length + 1) ^ dBin ≤ P :=
      poly_linear_pow hCk_pos hDk_pos (by dsimp only [E]; omega) (by dsimp only [S]; enc_len)
    have hAdd_P : ((encProd encNat encNat
        (p.state.bad, bruteForceWeighted p.m wU)).length + 1) ^ dAdd ≤ P :=
      poly_linear_pow hCk_pos hDk_pos (by dsimp only [E]; omega) (by
        have hfb : (encNat (bruteForceWeighted p.m wU)).length ≤ S := by
          dsimp only [wU, uniq, talFinalUniq, S] at hfSat_sz ⊢
          omega
        enc_len)
    have hE : (encFinalIn p).length ≤ K * (encFinalIn p).length :=
      Nat.le_mul_of_pos_left _ (Nat.one_le_pow _ _ (by omega))
    dsimp only [uniq, wU, P, W, S, L_len] at hUniq_P hAttM_in hAttM_P hBF_in hWS_bf hW0_bf
    dsimp only [uniq, wU, P, W, S, L_len] at hBinM hAdd_P ⊢
    rw [poly_weaken_mul]
    omega

end Cslib.Circuits.Boolean.TalSubcubicSharpSAT
