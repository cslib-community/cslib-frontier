/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.Formula.TalSubcubicSharpSAT.ShrinkageTree
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTimePow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.NthRoot
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OCountedIteration
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Native `MultiTapeTM` polynomial-time and streaming complexity certificates for Tal `#FormulaSAT`

`ComputableInPolyTime` certificates for the token engine, small-subformula canonicalizer,
macro-tree decomposition, and integer conditional-expectation chooser, together with native
`ComputableInO` bounds for `streamSum`, `dedupSorted`, `bruteForceWeighted`, `shrinkRound`, and
`talFinalStage`.

## Main results

* `pt_encDeMorgan_n`, `pt_encDeMorgan_toks`, `pt_formulaToksToNnf`, `pt_simplifyNnfToks`,
  `pt_talGuardBool`, `pt_buildMinNnfTable_talK`, `pt_leafCountToks`, `pt_talM`: native
  polynomial-time certificates for the front-end token and canonicalizer stages.
* `computableInO_bruteForceWeighted`, `computableInO_shrinkRound`,
  `computableInO_talFinalStage`: native `MultiTapeTM` streaming `ComputableInO` bounds for the
  shrinking rounds and final stage.
-/

public section

namespace Cslib.Circuits.Boolean.TalSubcubicSharpSAT

open Cslib.BitString Cslib.Circuits Cslib.Circuits.Formula
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime Finset Function
open scoped BigOperators

theorem pt_encDeMorgan_n :
    ComputableInPolyTime (fun x : Σ n, Formula signature n => x.1)
      encTalFormula encUnary :=
  (fst encUnary (encList encFormulaTok)).comp
    (of_eq (f := fun x : Σ n, Formula signature n => (x.1, deMorganTokens x.2))
      (encIn := encTalFormula) (encOut := encProd encUnary (encList encFormulaTok))
      fun x => (encTalFormula_apply x).symm)

theorem pt_encDeMorgan_toks :
    ComputableInPolyTime (fun x : Σ n, Formula signature n => deMorganTokens x.2)
      encTalFormula (encList encFormulaTok) :=
  (snd encUnary (encList encFormulaTok)).comp
    (of_eq (f := fun x : Σ n, Formula signature n => (x.1, deMorganTokens x.2))
      (encIn := encTalFormula) (encOut := encProd encUnary (encList encFormulaTok))
      fun x => (encTalFormula_apply x).symm)

private theorem pt_formulaTok_tag :
    ComputableInPolyTime FormulaTok.tag encFormulaTok encUnary :=
  encFormulaTok_tag_polyTime id'

private theorem pt_formulaTok_varIdx :
    ComputableInPolyTime FormulaTok.varIdx encFormulaTok encNat :=
  encFormulaTok_varIdx_polyTime id'

private theorem pt_nnfTok_tag :
    ComputableInPolyTime NnfTok.tag encNnfTok encUnary :=
  encNnfTok_tag_polyTime id'

private theorem pt_nnfTok_varIdx :
    ComputableInPolyTime NnfTok.varIdx encNnfTok encNat :=
  encNnfTok_varIdx_polyTime id'

private theorem pt_nnfTok_mk {γ : Type} {encIn : γ ↪ List Bool} {f : γ → ℕ} {g : γ → ℕ}
    (hf : ComputableInPolyTime f encIn encUnary) (hg : ComputableInPolyTime g encIn encNat) :
    ComputableInPolyTime (fun x => (⟨f x, g x⟩ : NnfTok)) encIn encNnfTok :=
  encNnfTok_mk_polyTime hf hg

private theorem pt_minNnfEntry_tt :
    ComputableInPolyTime MinNnfEntry.tt encMinNnfEntry encBits :=
  encMinNnfEntry_tt_polyTime id'

private theorem pt_minNnfEntry_leafSz :
    ComputableInPolyTime MinNnfEntry.leafSz encMinNnfEntry encUnary :=
  encMinNnfEntry_leafSz_polyTime id'

private theorem pt_minNnfEntry_toks :
    ComputableInPolyTime MinNnfEntry.toks encMinNnfEntry encNnfToks :=
  encMinNnfEntry_toks_polyTime id'

private theorem pt_minNnfEntry_mk {γ : Type} {encIn : γ ↪ List Bool}
    {f : γ → List Bool} {g : γ → ℕ} {h : γ → List NnfTok}
    (hf : ComputableInPolyTime f encIn encBits)
    (hg : ComputableInPolyTime g encIn encUnary)
    (hh : ComputableInPolyTime h encIn encNnfToks) :
    ComputableInPolyTime (fun x => (⟨f x, g x, h x⟩ : MinNnfEntry)) encIn encMinNnfEntry :=
  encMinNnfEntry_mk_polyTime hf hg hh

private theorem pt_macroTok_tag :
    ComputableInPolyTime MacroTok.tag encMacroTok encUnary :=
  encMacroTok_tag_polyTime id'

private theorem pt_macroTok_comp :
    ComputableInPolyTime MacroTok.comp encMacroTok encNnfToks :=
  encMacroTok_comp_polyTime id'

private theorem pt_spineState_mk {γ : Type} {encIn : γ ↪ List Bool}
    {f1 f2 f3 : γ → Bool} {g1 g2 g3 g4 g5 : γ → List NnfTok}
    (h1 : ComputableInPolyTime f1 encIn encBool) (h2 : ComputableInPolyTime f2 encIn encBool)
    (h3 : ComputableInPolyTime f3 encIn encBool)
    (h4 : ComputableInPolyTime g1 encIn encNnfToks) (h5 : ComputableInPolyTime g2 encIn encNnfToks)
    (h6 : ComputableInPolyTime g3 encIn encNnfToks) (h7 : ComputableInPolyTime g4 encIn encNnfToks)
    (h8 : ComputableInPolyTime g5 encIn encNnfToks) :
    ComputableInPolyTime (fun x => (⟨f1 x, f2 x, f3 x, g1 x, g2 x, g3 x, g4 x, g5 x⟩ : SpineState))
      encIn encSpineState :=
  encSpineState_mk_polyTime h1 h2 h3 h4 h5 h6 h7 h8

attribute [local irreducible] encFormulaTok encNnfTok encMinNnfEntry encMacroTok encSpineState
  encNat encUnary

@[fun_prop]
private theorem pt_talK : ComputableInPolyTime talK encUnary encUnary := by
  unfold talK; fun_prop

@[fun_prop]
private theorem pt_talA : ComputableInPolyTime talA encUnary encUnary := by
  unfold talA; fun_prop

@[fun_prop]
theorem pt_talM (q : ℕ) (hq : 1 ≤ q) :
    ComputableInPolyTime (talM q) encUnary encUnary := by
  unfold talM
  have hroot : ComputableInPolyTime (Nat.nthRoot q) encUnary encUnary := by
    have hbin : ComputableInPolyTime (Nat.nthRoot q) encUnary encNat :=
      binary_nthRoot' (const q) unary_to_binary
    have hmin : ComputableInPolyTime (fun n : ℕ => min n (Nat.nthRoot q n)) encUnary encUnary :=
      binary_min_unary' id' hbin
    refine hmin.of_enc_eq fun n => congrArg encUnary ?_
    have hle : Nat.nthRoot q n ≤ n := by
      by_contra hgt
      have h1 : n + 1 ≤ Nat.nthRoot q n := by omega
      have hpow : (Nat.nthRoot q n) ^ q ≤ n := Nat.pow_nthRoot_le_iff.2 (Or.inl (by omega))
      have h2 : n + 1 ≤ (n + 1) ^ q := Nat.le_self_pow (by omega) _
      have h3 : (n + 1) ^ q ≤ (Nat.nthRoot q n) ^ q := Nat.pow_le_pow_left h1 q
      omega
    exact (Nat.min_eq_right hle).symm
  exact (unary_pow 2).comp hroot

@[fun_prop]
private theorem pt_talStop (q : ℕ) (hq : 1 ≤ q) :
    ComputableInPolyTime (talStop q) encUnary encUnary := by
  unfold talStop
  have := pt_talM q hq
  have h5 : ComputableInPolyTime (fun n => (talK n) ^ 5) encUnary encUnary :=
    (unary_pow 5).comp pt_talK
  fun_prop

/-- Negating a single `NnfTok` is computable in polynomial time. -/
@[fun_prop]
private theorem pt_negateNnfTok : ComputableInPolyTime negateNnfTok encNnfTok encNnfTok := by
  unfold negateNnfTok; fun_prop

/-- Negating an `NnfTok` stream is computable in polynomial time. -/
@[fun_prop]
private theorem pt_negateNnfToks : ComputableInPolyTime negateNnfToks encNnfToks encNnfToks := by
  unfold negateNnfToks; fun_prop

private theorem pt_toNnfStep :
    ComputableInPolyTime (fun p : List (List NnfTok) × FormulaTok => toNnfStep p.1 p.2)
      (encProd (encList encNnfToks) encFormulaTok) (encList encNnfToks) := by
  let encP := encProd (encList encNnfToks) encFormulaTok
  have hstk : ComputableInPolyTime (fun p : List (List NnfTok) × FormulaTok => p.1)
      encP (encList encNnfToks) := fst _ _
  have htag : ComputableInPolyTime (fun p : List (List NnfTok) × FormulaTok => p.2.tag)
      encP encUnary := pt_formulaTok_tag.comp (snd _ _)
  have hvar : ComputableInPolyTime (fun p : List (List NnfTok) × FormulaTok => p.2.varIdx)
      encP encNat := pt_formulaTok_varIdx.comp (snd _ _)
  have htail : ComputableInPolyTime (fun p : List (List NnfTok) × FormulaTok => p.1.tail)
      encP (encList encNnfToks) := (listTail encNnfToks).comp hstk
  have htail2 : ComputableInPolyTime (fun p : List (List NnfTok) × FormulaTok => p.1.tail.tail)
      encP (encList encNnfToks) := (listTail encNnfToks).comp htail
  have hh1 : ComputableInPolyTime (fun p : List (List NnfTok) × FormulaTok => p.1.headD [])
      encP encNnfToks := listHeadDWithInput hstk (const [])
  have hh2 : ComputableInPolyTime (fun p : List (List NnfTok) × FormulaTok => p.1.tail.headD [])
      encP encNnfToks := listHeadDWithInput htail (const [])
  have hemp : ComputableInPolyTime (fun p : List (List NnfTok) × FormulaTok => p.1.isEmpty)
      encP encBool := (listIsEmpty' encNnfToks).comp hstk
  have hshort : ComputableInPolyTime
      (fun p : List (List NnfTok) × FormulaTok => p.1.isEmpty || p.1.tail.isEmpty)
      encP encBool := bool_or' hemp ((listIsEmpty' encNnfToks).comp htail)
  have h0 : ComputableInPolyTime
      (fun p : List (List NnfTok) × FormulaTok => [⟨1, p.2.varIdx⟩] :: p.1)
      encP (encList encNnfToks) :=
    ((pt_nnfTok_mk (const 1) hvar).cons' (const [])).cons' hstk
  have h1 : ComputableInPolyTime
      (fun p : List (List NnfTok) × FormulaTok => [⟨2, 0⟩] :: p.1)
      encP (encList encNnfToks) := (const [⟨2, 0⟩]).cons' hstk
  have h2 : ComputableInPolyTime
      (fun p : List (List NnfTok) × FormulaTok => [⟨3, 0⟩] :: p.1)
      encP (encList encNnfToks) := (const [⟨3, 0⟩]).cons' hstk
  have h3 : ComputableInPolyTime
      (fun p : List (List NnfTok) × FormulaTok =>
        if p.1.isEmpty then p.1 else negateNnfToks (p.1.headD []) :: p.1.tail)
      encP (encList encNnfToks) :=
    hemp.ite hstk ((pt_negateNnfToks.comp hh1).cons' htail)
  have h4 : ComputableInPolyTime
      (fun p : List (List NnfTok) × FormulaTok =>
        if p.1.isEmpty || p.1.tail.isEmpty then p.1
        else (⟨4, 0⟩ :: p.1.headD [] ++ p.1.tail.headD []) :: p.1.tail.tail)
      encP (encList encNnfToks) :=
    hshort.ite hstk
      (((const (⟨4, 0⟩ : NnfTok)).cons' (listAppend' hh1 hh2)).cons' htail2)
  have h5 : ComputableInPolyTime
      (fun p : List (List NnfTok) × FormulaTok =>
        if p.1.isEmpty || p.1.tail.isEmpty then p.1
        else (⟨5, 0⟩ :: p.1.headD [] ++ p.1.tail.headD []) :: p.1.tail.tail)
      encP (encList encNnfToks) :=
    hshort.ite hstk
      (((const (⟨5, 0⟩ : NnfTok)).cons' (listAppend' hh1 hh2)).cons' htail2)
  have hall := (htag.decide_eq' (const 0)).ite h0
    ((htag.decide_eq' (const 1)).ite h1
      ((htag.decide_eq' (const 2)).ite h2
        ((htag.decide_eq' (const 3)).ite h3
          ((htag.decide_eq' (const 4)).ite h4 h5))))
  refine hall.of_enc_eq fun ⟨stk, tok⟩ => congrArg (encList encNnfToks) ?_
  dsimp only [toNnfStep]
  cases stk with
  | nil => simp
  | cons a r =>
    cases r with
    | nil => simp
    | cons b r' => simp

@[fun_prop]
theorem pt_formulaToksToNnf :
    ComputableInPolyTime formulaToksToNnf (encList encFormulaTok) encNnfToks := by
  have hinv : ∀ (l : List FormulaTok) (B : ℕ),
      (∀ f ∈ l, f.varIdx.size ≤ B) →
      ∀ (stk : List (List NnfTok)),
        (∀ a ∈ stk, ∀ t ∈ a, t.tag ≤ 5 ∧ t.varIdx.size ≤ B) →
        let res := l.foldl toNnfStep stk
        res.length ≤ stk.length + l.length ∧
        (res.map List.length).sum ≤ (stk.map List.length).sum + l.length ∧
        ∀ a ∈ res, ∀ t ∈ a, t.tag ≤ 5 ∧ t.varIdx.size ≤ B := by
    intro l B
    induction l with
    | nil => intro _ stk htok; exact ⟨le_rfl, le_rfl, htok⟩
    | cons f fs ih =>
      intro hf stk htok
      have hf0 := hf f (List.mem_cons_self ..)
      have hneg_len : ∀ a : List NnfTok, (negateNnfToks a).length = a.length := fun a => by
        simp [negateNnfToks]
      have hneg_tok : ∀ a ∈ stk, ∀ t ∈ negateNnfToks a, t.tag ≤ 5 ∧ t.varIdx.size ≤ B := by
        intro a ha t ht
        rw [negateNnfToks, List.mem_map] at ht
        obtain ⟨t₀, ht₀, rfl⟩ := ht
        obtain ⟨_, hv0⟩ := htok a ha t₀ ht₀
        unfold negateNnfTok
        split_ifs <;> exact ⟨by simp, by simp [hv0]⟩
      have hstep : (toNnfStep stk f).length ≤ stk.length + 1 ∧
          ((toNnfStep stk f).map List.length).sum ≤ (stk.map List.length).sum + 1 ∧
          ∀ a ∈ toNnfStep stk f, ∀ t ∈ a, t.tag ≤ 5 ∧ t.varIdx.size ≤ B := by
        unfold toNnfStep
        split_ifs
        · refine ⟨by simp, by simp; omega, fun a ha t ht => ?_⟩
          rcases List.mem_cons.1 ha with rfl | ha'
          · simp only [List.mem_singleton] at ht; subst ht
            exact ⟨by simp, hf0⟩
          · exact htok a ha' t ht
        · refine ⟨by simp, by simp; omega, fun a ha t ht => ?_⟩
          rcases List.mem_cons.1 ha with rfl | ha'
          · simp only [List.mem_singleton] at ht; subst ht
            exact ⟨by decide, by simp⟩
          · exact htok a ha' t ht
        · refine ⟨by simp, by simp; omega, fun a ha t ht => ?_⟩
          rcases List.mem_cons.1 ha with rfl | ha'
          · simp only [List.mem_singleton] at ht; subst ht
            exact ⟨by decide, by simp⟩
          · exact htok a ha' t ht
        · cases stk with
          | nil => exact ⟨Nat.le_succ _, Nat.le_succ _, htok⟩
          | cons a rest =>
            refine ⟨by simp, by simp [hneg_len], fun c hc t ht => ?_⟩
            rcases List.mem_cons.1 hc with rfl | hc'
            · exact hneg_tok a (List.mem_cons_self ..) t ht
            · exact htok c (List.mem_cons_of_mem _ hc') t ht
        · cases stk with
          | nil => exact ⟨Nat.le_succ _, Nat.le_succ _, htok⟩
          | cons a rest =>
            cases rest with
            | nil => exact ⟨Nat.le_succ _, Nat.le_succ _, htok⟩
            | cons b rest' =>
              refine ⟨by simp, by simp only [List.map_cons, List.sum_cons, List.length_cons,
                List.length_append]; omega, fun c hc t ht => ?_⟩
              rcases List.mem_cons.1 hc with rfl | hc'
              · simp only [List.cons_append, List.mem_cons, List.mem_append] at ht
                rcases ht with rfl | ht | ht
                · exact ⟨by decide, by simp⟩
                · exact htok a (List.mem_cons_self ..) t ht
                · exact htok b (List.mem_cons_of_mem _ (List.mem_cons_self ..)) t ht
              · exact htok c (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hc')) t ht
        · cases stk with
          | nil => exact ⟨Nat.le_succ _, Nat.le_succ _, htok⟩
          | cons a rest =>
            cases rest with
            | nil => exact ⟨Nat.le_succ _, Nat.le_succ _, htok⟩
            | cons b rest' =>
              refine ⟨by simp, by simp only [List.map_cons, List.sum_cons, List.length_cons,
                List.length_append]; omega, fun c hc t ht => ?_⟩
              rcases List.mem_cons.1 hc with rfl | hc'
              · simp only [List.cons_append, List.mem_cons, List.mem_append] at ht
                rcases ht with rfl | ht | ht
                · exact ⟨by decide, by simp⟩
                · exact htok a (List.mem_cons_self ..) t ht
                · exact htok b (List.mem_cons_of_mem _ (List.mem_cons_self ..)) t ht
              · exact htok c (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hc')) t ht
      obtain ⟨h1, h2, h3⟩ := ih (fun x hx => hf x (List.mem_cons_of_mem _ hx))
        (toNnfStep stk f) hstep.2.2
      exact ⟨by simp only [List.foldl_cons, List.length_cons]; omega,
        by simp only [List.foldl_cons, List.length_cons]; omega, h3⟩
  have hfold : ComputableInPolyTime (fun toks : List FormulaTok => toks.reverse.foldl toNnfStep [])
      (encList encFormulaTok) (encList encNnfToks) := by
    refine foldl' (listReverse encFormulaTok) (const []) pt_toNnfStep
      (B := fun toks => let L := (encList encFormulaTok toks).length
        L * (2 * (L * (2 * (L + 11) + 1)) + 1)) ?_ (fun toks i hi => ?_)
    · have hL : PolyBounded (fun toks : List FormulaTok => (encList encFormulaTok toks).length)
          (fun toks => (encList encFormulaTok toks).length) := .self
      exact hL.mul (((PolyBounded.const 2).mul
        (hL.mul (((PolyBounded.const 2).mul (hL.add (.const 11))).add (.const 1)))).add (.const 1))
    · set L := (encList encFormulaTok toks).length
      have hlen_le : toks.length ≤ L :=
        SizedListEncoding.length_le (encA := encFormulaTok) (encL := encList encFormulaTok) toks
      have hvar_le : ∀ f ∈ toks.reverse.take i, f.varIdx.size ≤ L := fun f hf => by
        have hf' : f ∈ toks := List.mem_reverse.1 (List.mem_of_mem_take hf)
        have h1 : (encFormulaTok f).length ≤ L :=
          SizedListEncoding.length_elem_le (encA := encFormulaTok) (encL := encList encFormulaTok)
            toks f hf'
        have h2 : f.varIdx.size ≤ (encFormulaTok f).length := by
          have henc : encFormulaTok f = encProd encUnary encNat (f.tag, f.varIdx) :=
            encFormulaTok_apply f
          rw [henc, length_encProd, encNat_apply, Nat.size_eq_bits_len]
          dsimp only; omega
        exact h2.trans h1
      obtain ⟨h1, h2, h3⟩ := hinv (toks.reverse.take i) L hvar_le [] (fun _ h => by simp at h)
      have hti : (toks.reverse.take i).length ≤ L := by
        simp only [List.length_take, List.length_reverse]; omega
      simp only [List.length_nil, List.map_nil, List.sum_nil, Nat.zero_add] at h1 h2
      refine encList_nnfToks_le_of_bound (M := L) (B := L + 11) (h2.trans hti) (h1.trans hti)
        fun a ha t ht => ?_
      obtain ⟨ht1, ht2⟩ := h3 a ha t ht
      rw [length_encNnfTok]; omega
  unfold formulaToksToNnf
  exact listHeadDWithInput hfold (const ([⟨2, 0⟩] : List NnfTok))

@[fun_prop]
theorem pt_leafCountToks : ComputableInPolyTime leafCountToks encNnfToks encUnary := by
  unfold leafCountToks; fun_prop

@[fun_prop]
theorem pt_talGuardBool (q : ℕ) :
    ComputableInPolyTime (talGuardBool q) encTalFormula encBool := by
  unfold talGuardBool
  have hn : ComputableInPolyTime (fun x : Σ n, Formula signature n => x.1)
      encTalFormula encNat := unary_to_binary.comp pt_encDeMorgan_n
  have hL : ComputableInPolyTime
      (fun x : Σ n, Formula signature n => leafCountToks (formulaToksToNnf (deMorganTokens x.2)))
      encTalFormula encNat :=
    unary_to_binary.comp (pt_leafCountToks.comp (pt_formulaToksToNnf.comp pt_encDeMorgan_toks))
  exact binary_le' (binary_pow' hL (const q)) (binary_pow' hn (const (3 * q - 16)))

@[fun_prop]
private theorem pt_mkAndNnfToks :
    ComputableInPolyTime (fun p : List NnfTok × List NnfTok => mkAndNnfToks p.1 p.2)
      (encProd encNnfToks encNnfToks) encNnfToks := by
  unfold mkAndNnfToks; fun_prop

@[fun_prop]
private theorem pt_mkOrNnfToks :
    ComputableInPolyTime (fun p : List NnfTok × List NnfTok => mkOrNnfToks p.1 p.2)
      (encProd encNnfToks encNnfToks) encNnfToks := by
  unfold mkOrNnfToks; fun_prop

private theorem pt_simplifyNnfStep :
    ComputableInPolyTime (fun p : List (List NnfTok) × NnfTok => simplifyNnfStep p.1 p.2)
      (encProd (encList encNnfToks) encNnfTok) (encList encNnfToks) := by
  let encP := encProd (encList encNnfToks) encNnfTok
  have hstk : ComputableInPolyTime (fun p : List (List NnfTok) × NnfTok => p.1)
      encP (encList encNnfToks) := fst _ _
  have htag : ComputableInPolyTime (fun p : List (List NnfTok) × NnfTok => p.2.tag)
      encP encUnary := pt_nnfTok_tag.comp (snd _ _)
  have htail : ComputableInPolyTime (fun p : List (List NnfTok) × NnfTok => p.1.tail)
      encP (encList encNnfToks) := (listTail encNnfToks).comp hstk
  have htail2 : ComputableInPolyTime (fun p : List (List NnfTok) × NnfTok => p.1.tail.tail)
      encP (encList encNnfToks) := (listTail encNnfToks).comp htail
  have hh1 : ComputableInPolyTime (fun p : List (List NnfTok) × NnfTok => p.1.headD [])
      encP encNnfToks := listHeadDWithInput hstk (const [])
  have hh2 : ComputableInPolyTime (fun p : List (List NnfTok) × NnfTok => p.1.tail.headD [])
      encP encNnfToks := listHeadDWithInput htail (const [])
  have hshort : ComputableInPolyTime
      (fun p : List (List NnfTok) × NnfTok => p.1.isEmpty || p.1.tail.isEmpty)
      encP encBool :=
    bool_or' ((listIsEmpty' encNnfToks).comp hstk) ((listIsEmpty' encNnfToks).comp htail)
  have h4 := hshort.ite hstk ((pt_mkAndNnfToks.comp (hh1.prod hh2)).cons' htail2)
  have h5 := hshort.ite hstk ((pt_mkOrNnfToks.comp (hh1.prod hh2)).cons' htail2)
  have hleaf := ((snd _ _).cons' (const [])).cons' hstk
  have hall := (htag.decide_eq' (const 4)).ite h4 ((htag.decide_eq' (const 5)).ite h5 hleaf)
  refine hall.of_enc_eq fun ⟨stk, tok⟩ => congrArg (encList encNnfToks) ?_
  dsimp only [simplifyNnfStep]
  cases stk with
  | nil => simp
  | cons a r =>
    cases r with
    | nil => simp
    | cons b r' => simp

@[fun_prop]
theorem pt_simplifyNnfToks :
    ComputableInPolyTime simplifyNnfToks encNnfToks encNnfToks := by
  have hfold :
      ComputableInPolyTime (fun toks : List NnfTok => toks.reverse.foldl simplifyNnfStep [])
        encNnfToks (encList encNnfToks) := by
    refine foldl' (listReverse encNnfTok) (const []) pt_simplifyNnfStep
      (B := fun toks => let L := (encNnfToks toks).length
        L * (2 * (L * (2 * (L + 11) + 1)) + 1)) ?_ (fun toks i hi => ?_)
    · have hL : PolyBounded (fun toks : List NnfTok => (encNnfToks toks).length)
          (fun toks => (encNnfToks toks).length) := .self
      exact hL.mul (((PolyBounded.const 2).mul
        (hL.mul (((PolyBounded.const 2).mul (hL.add (.const 11))).add (.const 1)))).add (.const 1))
    · set L := (encNnfToks toks).length
      have hlen_le : toks.length ≤ L :=
        SizedListEncoding.length_le (encA := encNnfTok) (encL := encNnfToks) toks
      have htok_le : ∀ t ∈ toks.reverse.take i, (encNnfTok t).length ≤ L := fun t ht =>
        SizedListEncoding.length_elem_le (encA := encNnfTok) (encL := encNnfToks) toks t
          (List.mem_reverse.1 (List.mem_of_mem_take ht))
      obtain ⟨h1, h2, h3⟩ := simplifyNnfStep_bounds (toks.reverse.take i) L htok_le []
        (fun _ h => by simp at h)
      have hti : (toks.reverse.take i).length ≤ L := by
        simp only [List.length_take, List.length_reverse]; omega
      simp only [List.length_nil, List.map_nil, List.sum_nil, Nat.zero_add] at h1 h2
      exact encList_nnfToks_le_of_bound (M := L) (B := L + 11) (h2.trans hti) (h1.trans hti) h3
  unfold simplifyNnfToks
  exact listHeadDWithInput hfold (const ([⟨2, 0⟩] : List NnfTok))

private theorem pt_evalNnfStep :
    ComputableInPolyTime (fun p : (List Bool × List Bool) × NnfTok => evalNnfStep p.1.1 p.1.2 p.2)
      (encProd (encProd encBits encBits) encNnfTok) encBits := by
  let encP := encProd (encProd encBits encBits) encNnfTok
  have hassign : ComputableInPolyTime (fun p : (List Bool × List Bool) × NnfTok => p.1.1)
      encP encBits := (fst _ _).fst'
  have hstk : ComputableInPolyTime (fun p : (List Bool × List Bool) × NnfTok => p.1.2)
      encP encBits := (fst _ _).snd'
  have hidx : ComputableInPolyTime
      (fun p : (List Bool × List Bool) × NnfTok => min p.1.1.length p.2.varIdx)
      encP encUnary :=
    binary_min_unary' ((length encBool).comp hassign) (pt_nnfTok_varIdx.comp (snd _ _))
  have hbit : ComputableInPolyTime
      (fun p : (List Bool × List Bool) × NnfTok => p.1.1.getD (min p.1.1.length p.2.varIdx) false)
      encP encBool :=
    bitsGetDWithInput hassign hidx false
  have hcons {f : (List Bool × List Bool) × NnfTok → Bool}
      {g : (List Bool × List Bool) × NnfTok → List Bool}
      (hf : ComputableInPolyTime f encP encBool)
      (hg : ComputableInPolyTime g encP encBits) :
      ComputableInPolyTime (fun p => f p :: g p) encP encBits :=
    (bitsAppend
      ((of_finite (fun b : Bool => [b]) (encIn := encBool) (encOut := encBits)).comp hf)
      hg).of_enc_eq fun _ => rfl
  have htail : ComputableInPolyTime (fun p : (List Bool × List Bool) × NnfTok => p.1.2.tail)
      encP encBits := (tail (encA := encBool)).comp hstk
  have htail2 : ComputableInPolyTime (fun p : (List Bool × List Bool) × NnfTok => p.1.2.tail.tail)
      encP encBits := (tail (encA := encBool)).comp htail
  have hh1 : ComputableInPolyTime (fun p : (List Bool × List Bool) × NnfTok => p.1.2.headD false)
      encP encBool := (headD false).comp hstk
  have hh2 : ComputableInPolyTime
      (fun p : (List Bool × List Bool) × NnfTok => p.1.2.tail.headD false)
      encP encBool := (headD false).comp htail
  have hshort : ComputableInPolyTime
      (fun p : (List Bool × List Bool) × NnfTok => p.1.2.isEmpty || p.1.2.tail.isEmpty)
      encP encBool :=
    bool_or' (bitsIsEmpty.comp hstk) (bitsIsEmpty.comp htail)
  have htag : ComputableInPolyTime (fun p : (List Bool × List Bool) × NnfTok => p.2.tag)
      encP encUnary := pt_nnfTok_tag.comp (snd _ _)
  have hall := (htag.decide_eq' (const 0)).ite (hcons (bool_not.comp hbit) hstk)
    ((htag.decide_eq' (const 1)).ite (hcons hbit hstk)
      ((htag.decide_eq' (const 2)).ite (hcons (const false) hstk)
        ((htag.decide_eq' (const 3)).ite (hcons (const true) hstk)
          ((htag.decide_eq' (const 4)).ite
            (hshort.ite hstk (hcons (bool_and' hh1 hh2) htail2))
            (hshort.ite hstk (hcons (bool_or' hh1 hh2) htail2))))))
  refine hall.of_enc_eq fun ⟨⟨assign, stk⟩, tok⟩ => congrArg encBits ?_
  have hget : assign.getD (min assign.length tok.varIdx) false = assign.getD tok.varIdx false := by
    by_cases h : tok.varIdx < assign.length
    · rw [Nat.min_eq_right h.le]
    · rw [Nat.min_eq_left (by omega), List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_eq_none le_rfl, List.getElem?_eq_none (by omega)]
  dsimp only [evalNnfStep]
  cases stk with
  | nil =>
    simp only [Function.comp_apply, List.isEmpty_nil, Bool.true_or, ↓reduceIte,
      decide_eq_true_eq, hget]
  | cons a r =>
    cases r with
    | nil =>
      simp only [Function.comp_apply, List.isEmpty_cons, List.tail_cons, List.isEmpty_nil,
        Bool.or_true, ↓reduceIte, decide_eq_true_eq, hget]
    | cons b r' =>
      simp only [Function.comp_apply, List.isEmpty_cons, List.tail_cons, Bool.or_self,
        Bool.false_eq_true, ↓reduceIte, List.headD_cons, decide_eq_true_eq, hget]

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
      (step := evalNnfStep) (fst _ _) ((listReverse encNnfTok).comp (snd _ _))
      (const []) pt_evalNnfStep (growth := fun _ => 1) (.const 1) fun p stk tok _ => ?_
    simp only [encBits_apply, evalNnfStep]
    split_ifs <;> (cases stk with | nil => simp | cons _ r => cases r <;> simp)
  exact (headD false).comp hfold

@[fun_prop]
private theorem pt_varsOfNnfToks :
    ComputableInPolyTime varsOfNnfToks encNnfToks (encList encNat) := by
  unfold varsOfNnfToks
  refine eraseDupsByWithInput ?_ (decide_eq' (fst _ _).snd' (snd _ _))
  fun_prop

/-- Applying a partial assignment association list to an `NnfTok` is polynomial-time. -/
@[fun_prop]
private theorem pt_substTok :
    ComputableInPolyTime (fun p : List (ℕ × Bool) × NnfTok => substTok p.1 p.2)
      (encProd (encList (encProd encNat encBool)) encNnfTok) encNnfTok := by
  let encP := encProd (encList (encProd encNat encBool)) encNnfTok
  have hcond : ComputableInPolyTime
      (fun p : List (ℕ × Bool) × NnfTok => decide (p.2.tag = 0) || decide (p.2.tag = 1))
      encP encBool :=
    bool_or' ((pt_nnfTok_tag.comp (snd _ _)).decide_eq' (const 0))
      ((pt_nnfTok_tag.comp (snd _ _)).decide_eq' (const 1))
  have hfind : ComputableInPolyTime
      (fun p : List (ℕ × Bool) × NnfTok => p.1.find? fun q => decide (q.1 = p.2.varIdx))
      encP (encOption (encProd encNat encBool)) :=
    findWithInput (fst _ _) (decide_eq' (snd _ _).fst' (pt_nnfTok_varIdx.comp (fst _ _).snd'))
  have hbody : ComputableInPolyTime
      (fun r : (List (ℕ × Bool) × NnfTok) × (ℕ × Bool) =>
        if (r.2.2 == decide (r.1.2.tag = 1)) then (⟨3, 0⟩ : NnfTok) else ⟨2, 0⟩)
      (encProd encP (encProd encNat encBool)) encNnfTok :=
    ((snd _ _).snd'.beq ((pt_nnfTok_tag.comp (fst _ _).snd').decide_eq' (const 1))).ite
      (const (⟨3, 0⟩ : NnfTok)) (const (⟨2, 0⟩ : NnfTok))
  have helim := optionElimWithInput
    (body := fun (p : List (ℕ × Bool) × NnfTok) (q : ℕ × Bool) =>
      if (q.2 == decide (p.2.tag = 1)) then (⟨3, 0⟩ : NnfTok) else ⟨2, 0⟩)
    hfind (snd _ _) hbody
  have hall := hcond.ite helim (snd _ _)
  refine hall.of_enc_eq fun ⟨rho, t⟩ => congrArg encNnfTok ?_
  dsimp only [substTok]
  by_cases h1 : (decide (t.tag = 0) || decide (t.tag = 1)) = true
  · simp only [h1, ↓reduceIte]
    cases rho.find? (fun p => decide (p.1 = t.varIdx)) <;> simp
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]

@[fun_prop]
private theorem pt_restrictNnfToks :
    ComputableInPolyTime (fun p : List (ℕ × Bool) × List NnfTok => restrictNnfToks p.1 p.2)
      (encProd (encList (encProd encNat encBool)) encNnfToks) encNnfToks := by
  unfold restrictNnfToks; fun_prop

@[fun_prop]
private theorem pt_renameNnfToks :
    ComputableInPolyTime (fun p : List ℕ × List NnfTok => renameNnfToks p.1 p.2)
      (encProd (encList encNat) encNnfToks) encNnfToks := by
  have htok : ComputableInPolyTime (fun p : List ℕ × NnfTok => renameTok p.1 p.2)
      (encProd (encList encNat) encNnfTok) encNnfTok := by
    unfold renameTok
    have hidx : ComputableInPolyTime (fun p : List ℕ × NnfTok => p.1.idxOf p.2.varIdx)
        (encProd (encList encNat) encNnfTok) encNat :=
      unary_to_binary.comp (idxOfWithInput (fst _ _) (by fun_prop))
    fun_prop
  unfold renameNnfToks
  exact mapWithInput (snd _ _) (htok.comp ((fst _ _).fst'.prod (snd _ _)))

@[fun_prop]
private theorem pt_unrenameNnfToks :
    ComputableInPolyTime (fun p : List ℕ × List NnfTok => unrenameNnfToks p.1 p.2)
      (encProd (encList encNat) encNnfToks) encNnfToks := by
  have htok : ComputableInPolyTime (fun p : List ℕ × NnfTok => unrenameTok p.1 p.2)
      (encProd (encList encNat) encNnfTok) encNnfTok := by
    unfold unrenameTok
    have hget : ComputableInPolyTime (fun p : List ℕ × NnfTok => p.1.getD p.2.varIdx 0)
        (encProd (encList encNat) encNnfTok) encNat :=
      listGetD_binary 0 (fst _ _) (pt_nnfTok_varIdx.comp (snd _ _))
    fun_prop
  unfold unrenameNnfToks
  exact mapWithInput (snd _ _) (htok.comp ((fst _ _).fst'.prod (snd _ _)))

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
  refine bitsEnumList (by fun_prop) (size := fun n => (n + 4) * (2 * (n + 4) + 1)) (by fun_prop)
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
  exact mapToBitsWithInput (pt_enumList_talK.comp (fst _ _))
    (pt_evalNnfToks.comp ((snd _ _).prod (fst _ _).snd'))

@[fun_prop]
private theorem pt_minNnfLevelCandidates :
    ComputableInPolyTime
      (fun p : List MinNnfEntry × ℕ => minNnfLevelCandidates p.1 p.2)
      (encProd (encList encMinNnfEntry) encUnary) (encList encMinNnfEntry) := by
  let encP := encProd (encList encMinNnfEntry) encUnary
  let encP1 := encProd encP encUnary
  let encP2 := encProd encP1 encMinNnfEntry
  let encP3 := encProd encP2 encMinNnfEntry
  have hpair : ComputableInPolyTime
      (fun q : ((List MinNnfEntry × ℕ) × ℕ) × MinNnfEntry × MinNnfEntry =>
        [({ tt := ttAnd q.2.1.tt q.2.2.tt, leafSz := q.1.1.2,
            toks := ⟨4, 0⟩ :: q.2.1.toks ++ q.2.2.toks } : MinNnfEntry),
         ⟨ttOr q.2.1.tt q.2.2.tt, q.1.1.2, ⟨5, 0⟩ :: q.2.1.toks ++ q.2.2.toks⟩])
      (encProd encP1 (encProd encMinNnfEntry encMinNnfEntry)) (encList encMinNnfEntry) := by
    have h1 : ComputableInPolyTime
        (fun q : ((List MinNnfEntry × ℕ) × ℕ) × MinNnfEntry × MinNnfEntry =>
          ({ tt := ttAnd q.2.1.tt q.2.2.tt, leafSz := q.1.1.2,
             toks := ⟨4, 0⟩ :: q.2.1.toks ++ q.2.2.toks } : MinNnfEntry))
        (encProd encP1 (encProd encMinNnfEntry encMinNnfEntry)) encMinNnfEntry :=
      pt_minNnfEntry_mk (by fun_prop) (by fun_prop) (by fun_prop)
    have h2 : ComputableInPolyTime
        (fun q : ((List MinNnfEntry × ℕ) × ℕ) × MinNnfEntry × MinNnfEntry =>
          ({ tt := ttOr q.2.1.tt q.2.2.tt, leafSz := q.1.1.2,
             toks := ⟨5, 0⟩ :: q.2.1.toks ++ q.2.2.toks } : MinNnfEntry))
        (encProd encP1 (encProd encMinNnfEntry encMinNnfEntry)) encMinNnfEntry :=
      pt_minNnfEntry_mk (by fun_prop) (by fun_prop) (by fun_prop)
    exact h1.cons' (h2.cons' (const []))
  have hinner : ComputableInPolyTime
      (fun q : (((List MinNnfEntry × ℕ) × ℕ) × MinNnfEntry) × MinNnfEntry =>
        [({ tt := ttAnd q.1.2.tt q.2.tt, leafSz := q.1.1.1.2,
            toks := ⟨4, 0⟩ :: q.1.2.toks ++ q.2.toks } : MinNnfEntry),
         ⟨ttOr q.1.2.tt q.2.tt, q.1.1.1.2, ⟨5, 0⟩ :: q.1.2.toks ++ q.2.toks⟩])
      encP3 (encList encMinNnfEntry) :=
    hpair.comp ((fst encP2 encMinNnfEntry).fst'.prod
      ((fst encP2 encMinNnfEntry).snd'.prod (snd encP2 encMinNnfEntry)))
  have hrights : ComputableInPolyTime
      (fun q : (List MinNnfEntry × ℕ) × ℕ =>
        q.1.1.filter fun e => decide (e.leafSz = q.1.2 - q.2))
      encP1 (encList encMinNnfEntry) :=
    filterWithInput (fst encP encUnary).fst' (by fun_prop)
  have hlefts : ComputableInPolyTime
      (fun q : (List MinNnfEntry × ℕ) × ℕ =>
        q.1.1.filter fun e => decide (e.leafSz = q.2))
      encP1 (encList encMinNnfEntry) :=
    filterWithInput (fst encP encUnary).fst' (by fun_prop)
  have hflatR : ComputableInPolyTime
      (fun q : ((List MinNnfEntry × ℕ) × ℕ) × MinNnfEntry =>
        (q.1.1.1.filter fun e => decide (e.leafSz = q.1.1.2 - q.1.2)).flatMap fun e₂ =>
          [⟨ttAnd q.2.tt e₂.tt, q.1.1.2, ⟨4, 0⟩ :: q.2.toks ++ e₂.toks⟩,
           ⟨ttOr q.2.tt e₂.tt, q.1.1.2, ⟨5, 0⟩ :: q.2.toks ++ e₂.toks⟩])
      encP2 (encList encMinNnfEntry) :=
    flatMapWithInput (hrights.comp (fst encP1 encMinNnfEntry)) hinner
  have hflatL : ComputableInPolyTime
      (fun q : (List MinNnfEntry × ℕ) × ℕ =>
        if q.2 = 0 then []
        else (q.1.1.filter fun e => decide (e.leafSz = q.2)).flatMap fun e₁ =>
          (q.1.1.filter fun e => decide (e.leafSz = q.1.2 - q.2)).flatMap fun e₂ =>
            [⟨ttAnd e₁.tt e₂.tt, q.1.2, ⟨4, 0⟩ :: e₁.toks ++ e₂.toks⟩,
             ⟨ttOr e₁.tt e₂.tt, q.1.2, ⟨5, 0⟩ :: e₁.toks ++ e₂.toks⟩])
      encP1 (encList encMinNnfEntry) :=
    (by fun_prop : ComputableInPolyTime (fun q : (List MinNnfEntry × ℕ) × ℕ => decide (q.2 = 0))
      encP1 encBool).ite_decide (const []) (flatMapWithInput hlefts hflatR)
  exact (flatMapWithInput (range.comp (snd (encList encMinNnfEntry) encUnary)) hflatL).of_enc_eq
    fun _ => rfl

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
    fun_prop
  have hdedup : ComputableInPolyTime
      (fun p : (ℕ × List MinNnfEntry) × ℕ =>
        ((minNnfLevelCandidates p.1.2 p.2).filter fun e =>
          !(p.1.2.any fun s => decide (s.tt = e.tt))).eraseDupsBy fun a b => decide (a.tt = b.tt))
      (encProd (encProd encUnary (encList encMinNnfEntry)) encUnary) (encList encMinNnfEntry) :=
    eraseDupsByWithInput hfresh (by fun_prop)
  exact listTakeWithInput (listAppend' (fst _ _).snd' hdedup) (fst _ _).fst'

@[fun_prop]
theorem pt_buildMinNnfTable_talK :
    ComputableInPolyTime (fun n : ℕ => buildMinNnfTable (2 * talK n) (n + 64))
      encUnary (encList encMinNnfEntry) := by
  have hpow : ComputableInPolyTime (fun n : ℕ => 2 ^ (2 * talK n)) encUnary encUnary := by
    have hlen : ComputableInPolyTime (fun n : ℕ => (BitString.enumList (2 * talK n)).length)
        encUnary encUnary := (length encBits).comp pt_enumList_talK
    exact hlen.of_enc_eq fun n => by simp [BitString.length_enumList]
  let base0Fn : ℕ → List MinNnfEntry := fun n =>
    [⟨List.replicate (2 ^ (2 * talK n)) false, 0, [⟨2, 0⟩]⟩,
     ⟨List.replicate (2 ^ (2 * talK n)) true, 0, [⟨3, 0⟩]⟩]
  let base1Fn : ℕ → List MinNnfEntry := fun n =>
    (List.range (2 * talK n)).flatMap fun j =>
      [⟨nnfTruthTable (2 * talK n) [⟨0, j⟩], 1, [⟨0, j⟩]⟩,
       ⟨nnfTruthTable (2 * talK n) [⟨1, j⟩], 1, [⟨1, j⟩]⟩]
  have hbase0 : ComputableInPolyTime base0Fn encUnary (encList encMinNnfEntry) := by
    have hr0 : ComputableInPolyTime (fun n => List.replicate (2 ^ (2 * talK n)) false)
        encUnary encBits := (bitsReplicate false).comp hpow
    have hr1 : ComputableInPolyTime (fun n => List.replicate (2 ^ (2 * talK n)) true)
        encUnary encBits := (bitsReplicate true).comp hpow
    dsimp only [base0Fn]
    fun_prop
  have hbase1 : ComputableInPolyTime base1Fn encUnary (encList encMinNnfEntry) := by
    dsimp only [base1Fn]
    refine flatMapWithInput (range.comp (by fun_prop)) ?_
    have hj : ComputableInPolyTime (fun p : ℕ × ℕ => p.2)
        (encProd encUnary encUnary) encNat := unary_to_binary.comp (snd _ _)
    have ht0 : ComputableInPolyTime (fun p : ℕ × ℕ => [⟨0, p.2⟩])
        (encProd encUnary encUnary) encNnfToks := by fun_prop
    have ht1 : ComputableInPolyTime (fun p : ℕ × ℕ => [⟨1, p.2⟩])
        (encProd encUnary encUnary) encNnfToks := by fun_prop
    have htt0 : ComputableInPolyTime (fun p : ℕ × ℕ => nnfTruthTable (2 * talK p.1) [⟨0, p.2⟩])
        (encProd encUnary encUnary) encBits := pt_nnfTruthTable_talK.comp ((fst _ _).prod ht0)
    have htt1 : ComputableInPolyTime (fun p : ℕ × ℕ => nnfTruthTable (2 * talK p.1) [⟨1, p.2⟩])
        (encProd encUnary encUnary) encBits := pt_nnfTruthTable_talK.comp ((fst _ _).prod ht1)
    fun_prop
  have hinit : ComputableInPolyTime
      (fun n : ℕ => ((base0Fn n ++ base1Fn n).eraseDupsBy fun a b => decide (a.tt = b.tt)).take
        (n + 64))
      encUnary (encList encMinNnfEntry) :=
    listTakeWithInput
      (eraseDupsByWithInput (listAppend' hbase0 hbase1)
        (decide_eq' (pt_minNnfEntry_tt.comp (fst _ _).snd') (pt_minNnfEntry_tt.comp (snd _ _))))
      (by fun_prop)
  -- Uniform syntactic bound on every entry produced by `minNnfStep (n + 64)`!
  have hentry_enc : ∀ (n : ℕ) (e : MinNnfEntry),
      e.tt.length ≤ n + 4 → e.leafSz ≤ n + 4 → e.toks.length ≤ 2 * (n + 4) + 1 →
      (∀ t ∈ e.toks, t.tag ≤ 5 ∧ t.varIdx ≤ n + 4) →
      (encMinNnfEntry e).length ≤ 10 * (n + 4) ^ 2 + 100 * (n + 4) + 100 := by
    intro n e htt hsz hlen htok
    have htl : (encNnfToks e.toks).length ≤ (2 * (n + 4) + 1) * (2 * (n + 15) + 1) := by
      refine (length_encList_le encNnfTok e.toks (b := n + 15) fun t ht => ?_).trans
        (Nat.mul_le_mul_right _ hlen)
      obtain ⟨h1, h2⟩ := htok t ht
      have hsz : t.varIdx.size ≤ t.varIdx := Nat.size_le_self _
      rw [length_encNnfTok]; omega
    have henc : (encMinNnfEntry e).length =
        (encProd encBits (encProd encUnary encNnfToks) (e.tt, (e.leafSz, e.toks))).length :=
      congrArg List.length (encMinNnfEntry_apply e)
    rw [henc]
    simp only [length_encProd, encBits_apply, encUnary_apply, List.length_replicate]
    nlinarith
  have hinv_step : ∀ (n ℓ : ℕ) (seen : List MinNnfEntry),
      ℓ ≤ 2 * talK n →
      (∀ e ∈ seen, e.tt.length ≤ n + 4 ∧ e.leafSz ≤ n + 4 ∧
        e.toks.length ≤ max 1 (2 * e.leafSz - 1) ∧ ∀ t ∈ e.toks, t.tag ≤ 5 ∧ t.varIdx ≤ n + 4) →
      (minNnfStep (n + 64) seen ℓ).length ≤ n + 64 ∧
      ∀ e ∈ minNnfStep (n + 64) seen ℓ,
        e.tt.length ≤ n + 4 ∧ e.leafSz ≤ n + 4 ∧
        e.toks.length ≤ max 1 (2 * e.leafSz - 1) ∧ ∀ t ∈ e.toks, t.tag ≤ 5 ∧ t.varIdx ≤ n + 4 := by
    intro n ℓ seen hℓ hseen
    have hk : 2 * talK n ≤ n + 4 := by
      have := two_pow_two_mul_talK_le n; have := @Nat.lt_two_pow_self (2 * talK n); omega
    refine ⟨by unfold minNnfStep; simp, fun e he => ?_⟩
    unfold minNnfStep at he
    have he' := List.mem_of_mem_take he
    rcases List.mem_append.1 he' with hs | hd
    · exact hseen e hs
    · have hcand : e ∈ minNnfLevelCandidates seen ℓ :=
        (List.mem_filter.1 (List.eraseDupsBy_sublist.subset hd)).1
      unfold minNnfLevelCandidates at hcand
      rw [List.mem_flatMap] at hcand
      obtain ⟨ℓ₁, hℓ₁r, hcand⟩ := hcand
      have hℓ₁_lt : ℓ₁ < ℓ := List.mem_range.1 hℓ₁r
      split_ifs at hcand with h0
      · simp at hcand
      · rw [List.mem_flatMap] at hcand
        obtain ⟨e₁, he₁, hcand⟩ := hcand
        rw [List.mem_flatMap] at hcand
        obtain ⟨e₂, he₂, hmem2⟩ := hcand
        have h1m := (List.mem_filter.1 he₁).1
        have h1s : e₁.leafSz = ℓ₁ := of_decide_eq_true (List.mem_filter.1 he₁).2
        have h2m := (List.mem_filter.1 he₂).1
        have h2s : e₂.leafSz = ℓ - ℓ₁ := of_decide_eq_true (List.mem_filter.1 he₂).2
        obtain ⟨h1t, _, h1l, h1k⟩ := hseen e₁ h1m
        obtain ⟨h2t, _, h2l, h2k⟩ := hseen e₂ h2m
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem2
        rcases hmem2 with rfl | rfl
        · refine ⟨by simp only [ttAnd, List.length_zipWith]; omega, by simp only; omega,
            by simp only [List.length_cons, List.length_append]; omega, fun t ht => ?_⟩
          simp only [List.cons_append, List.mem_cons, List.mem_append] at ht
          rcases ht with rfl | ht | ht
          · exact ⟨by simp, by simp⟩
          · exact h1k t ht
          · exact h2k t ht
        · refine ⟨by simp only [ttOr, List.length_zipWith]; omega, by simp only; omega,
            by simp only [List.length_cons, List.length_append]; omega, fun t ht => ?_⟩
          simp only [List.cons_append, List.mem_cons, List.mem_append] at ht
          rcases ht with rfl | ht | ht
          · exact ⟨by simp, by simp⟩
          · exact h1k t ht
          · exact h2k t ht
  unfold buildMinNnfTable
  refine foldlWith (par := fun n : ℕ => n + 64)
    (list := fun n : ℕ => (List.range (2 * talK n + 1)).drop 2)
    (step := minNnfStep) (by fun_prop) (by fun_prop) hinit pt_minNnfStep
    (B := fun n => (n + 64) * (2 * (10 * (n + 4) ^ 2 + 100 * (n + 4) + 100) + 1))
    ((PolyBounded.of_polynomiallyBounded (fun n : ℕ => (encUnary n).length)
      (bound := fun k => (k + 64) * (2 * (10 * (k + 4) ^ 2 + 100 * (k + 4) + 100) + 1))
      (by fun_prop)).mono fun n => by simp [encUnary_apply])
    fun n i hi => ?_
  have h2k : 2 * talK n ≤ n + 4 := by
    have := two_pow_two_mul_talK_le n; have := @Nat.lt_two_pow_self (2 * talK n); omega
  have hinit_inv :
      let init := ((base0Fn n ++ base1Fn n).eraseDupsBy fun a b => decide (a.tt = b.tt)).take
        (n + 64)
      init.length ≤ n + 64 ∧ ∀ e ∈ init,
        e.tt.length ≤ n + 4 ∧ e.leafSz ≤ n + 4 ∧
        e.toks.length ≤ max 1 (2 * e.leafSz - 1) ∧ ∀ t ∈ e.toks, t.tag ≤ 5 ∧ t.varIdx ≤ n + 4 := by
    refine ⟨by simp, fun e he => ?_⟩
    have he' := List.eraseDupsBy_sublist.subset (List.mem_of_mem_take he)
    rcases List.mem_append.1 he' with h0 | h1
    · simp only [base0Fn, List.mem_cons, List.not_mem_nil, or_false] at h0
      rcases h0 with rfl | rfl
      · exact ⟨by simp [two_pow_two_mul_talK_le], by simp, by simp,
          fun t ht => by simp only [List.mem_singleton] at ht; subst ht; exact ⟨by simp, by simp⟩⟩
      · exact ⟨by simp [two_pow_two_mul_talK_le], by simp, by simp,
          fun t ht => by simp only [List.mem_singleton] at ht; subst ht; exact ⟨by simp, by simp⟩⟩
    · simp only [base1Fn, List.mem_flatMap] at h1
      obtain ⟨j, hj, hmem⟩ := h1
      have hjlt : j < 2 * talK n := List.mem_range.1 hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl
      · exact ⟨by rw [length_nnfTruthTable]; exact two_pow_two_mul_talK_le n, by simp, by simp,
          fun t ht => by
            simp only [List.mem_singleton] at ht; subst ht; exact ⟨by simp, by simp; omega⟩⟩
      · exact ⟨by rw [length_nnfTruthTable]; exact two_pow_two_mul_talK_le n, by simp, by simp,
          fun t ht => by
            simp only [List.mem_singleton] at ht; subst ht; exact ⟨by simp, by simp; omega⟩⟩
  have hfold_inv : ∀ (ls : List ℕ) (acc : List MinNnfEntry),
      (∀ ℓ ∈ ls, ℓ ≤ 2 * talK n) →
      (acc.length ≤ n + 64 ∧ ∀ e ∈ acc, e.tt.length ≤ n + 4 ∧ e.leafSz ≤ n + 4 ∧
        e.toks.length ≤ max 1 (2 * e.leafSz - 1) ∧ ∀ t ∈ e.toks, t.tag ≤ 5 ∧ t.varIdx ≤ n + 4) →
      (ls.foldl (minNnfStep (n + 64)) acc).length ≤ n + 64 ∧
      ∀ e ∈ ls.foldl (minNnfStep (n + 64)) acc,
        e.tt.length ≤ n + 4 ∧ e.leafSz ≤ n + 4 ∧
        e.toks.length ≤ max 1 (2 * e.leafSz - 1) ∧ ∀ t ∈ e.toks, t.tag ≤ 5 ∧ t.varIdx ≤ n + 4 := by
    intro ls
    induction ls with
    | nil => intro acc _ h; exact h
    | cons ℓ ls ih =>
      intro acc hls hacc
      exact ih _ (fun x hx => hls x (List.mem_cons_of_mem _ hx))
        (hinv_step n ℓ acc (hls ℓ (List.mem_cons_self ..)) hacc.2)
  have hls : ∀ ℓ ∈ ((List.range (2 * talK n + 1)).drop 2).take i, ℓ ≤ 2 * talK n := fun ℓ hℓ => by
    have h1 := List.mem_of_mem_drop (List.mem_of_mem_take hℓ)
    have := List.mem_range.1 h1; omega
  obtain ⟨hlen, hall⟩ := hfold_inv _ _ hls hinit_inv
  refine (length_encList_le encMinNnfEntry _ (b := 10 * (n + 4) ^ 2 + 100 * (n + 4) + 100)
    fun e he => ?_).trans (Nat.mul_le_mul_right _ hlen)
  obtain ⟨h1, h2, h3, h4⟩ := hall e he
  exact hentry_enc n e h1 h2 (by omega) h4

private theorem pt_canonFind_talK :
    ComputableInPolyTime
      (fun p : (ℕ × List MinNnfEntry) × List NnfTok =>
        p.1.2.find? fun e =>
          decide (e.tt = nnfTruthTable (2 * talK p.1.1) (renameNnfToks (varsOfNnfToks p.2) p.2)))
      (encProd (encProd encUnary (encList encMinNnfEntry)) encNnfToks)
      (encOption encMinNnfEntry) := by
  let encP := encProd (encProd encUnary (encList encMinNnfEntry)) encNnfToks
  have hvs : ComputableInPolyTime
      (fun p : (ℕ × List MinNnfEntry) × List NnfTok => varsOfNnfToks p.2)
      encP (encList encNat) := pt_varsOfNnfToks.comp (snd _ _)
  have hloc : ComputableInPolyTime
      (fun p : (ℕ × List MinNnfEntry) × List NnfTok => renameNnfToks (varsOfNnfToks p.2) p.2)
      encP encNnfToks := pt_renameNnfToks.comp (hvs.prod (snd _ _))
  have htt : ComputableInPolyTime
      (fun p : (ℕ × List MinNnfEntry) × List NnfTok =>
        nnfTruthTable (2 * talK p.1.1) (renameNnfToks (varsOfNnfToks p.2) p.2))
      encP encBits := pt_nnfTruthTable_talK.comp ((fst _ _).fst'.prod hloc)
  exact findWithInput (fst _ _).snd'
    (decide_eq' (pt_minNnfEntry_tt.comp (snd _ _)) (htt.comp (fst _ _)))

@[fun_prop]
private theorem pt_canonWithTable_talK :
    ComputableInPolyTime
      (fun p : (ℕ × List MinNnfEntry) × List NnfTok =>
        canonWithTable (2 * talK p.1.1) p.1.2 p.2)
      (encProd (encProd encUnary (encList encMinNnfEntry)) encNnfToks) encNnfToks := by
  let encP := encProd (encProd encUnary (encList encMinNnfEntry)) encNnfToks
  have hbody : ComputableInPolyTime
      (fun r : ((ℕ × List MinNnfEntry) × List NnfTok) × MinNnfEntry =>
        unrenameNnfToks (varsOfNnfToks r.1.2) r.2.toks)
      (encProd encP encMinNnfEntry) encNnfToks :=
    pt_unrenameNnfToks.comp
      (((pt_varsOfNnfToks.comp (snd _ _)).comp (fst _ _)).prod (pt_minNnfEntry_toks.comp (snd _ _)))
  exact (optionElimWithInput
    (body := fun (p : (ℕ × List MinNnfEntry) × List NnfTok) (e : MinNnfEntry) =>
      unrenameNnfToks (varsOfNnfToks p.2) e.toks)
    pt_canonFind_talK (snd _ _) hbody).of_enc_eq fun ⟨⟨n, tab⟩, toks⟩ => by
    dsimp only [canonWithTable]
    cases tab.find? (fun e => decide (e.tt = nnfTruthTable (2 * talK n)
      (renameNnfToks (varsOfNnfToks toks) toks))) <;> simp

@[fun_prop]
private theorem pt_canonLeafSize_talK :
    ComputableInPolyTime
      (fun p : (ℕ × List MinNnfEntry) × List NnfTok =>
        canonLeafSize (2 * talK p.1.1) p.1.2 p.2)
      (encProd (encProd encUnary (encList encMinNnfEntry)) encNnfToks) encUnary := by
  exact (optionElimWithInput
    (body := fun (_ : (ℕ × List MinNnfEntry) × List NnfTok) (e : MinNnfEntry) => e.leafSz)
    pt_canonFind_talK (pt_leafCountToks.comp (snd _ _))
    (pt_minNnfEntry_leafSz.comp (snd _ _))).of_enc_eq fun ⟨⟨n, tab⟩, toks⟩ => by
    dsimp only [canonLeafSize]
    cases tab.find? (fun e => decide (e.tt = nnfTruthTable (2 * talK n)
      (renameNnfToks (varsOfNnfToks toks) toks))) <;> simp

@[fun_prop]
private theorem pt_prefixSpan :
    ComputableInPolyTime prefixSpan encNnfToks encUnary := by
  have hstep : ComputableInPolyTime (fun p : (ℕ × ℕ) × NnfTok => prefixSpanStep p.1 p.2)
      (encProd (encProd encUnary encUnary) encNnfTok) (encProd encUnary encUnary) := by
    unfold prefixSpanStep; fun_prop
  have hfold : ComputableInPolyTime (fun toks : List NnfTok => toks.foldl prefixSpanStep (1, 0))
      encNnfToks (encProd encUnary encUnary) := by
    refine foldl_of_bounded_growth (encA := encNnfTok) (encL := encNnfToks) (growth := 3)
      id' (const (1, 0)) hstep fun st tok => ?_
    unfold prefixSpanStep
    simp only [length_encProd, encUnary_apply, List.length_replicate]
    split_ifs <;> omega
  unfold prefixSpan
  exact hfold.snd'

private theorem pt_spineWalkStep :
    ComputableInPolyTime (fun p : ℕ × SpineState => spineWalkStep p.1 p.2)
      (encProd encUnary encSpineState) encSpineState := by
  have heq : (fun p : ℕ × SpineState => spineWalkStep p.1 p.2) =
      fun p =>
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
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases cur with
        | nil => simp
        | cons op rest =>
          simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.headD_cons,
            List.tail_cons]
          rfl
      · simp only [↓reduceIte]
  rw [heq]
  let encP := encProd encUnary encSpineState
  have hdone : ComputableInPolyTime (fun p : ℕ × SpineState => p.2.done) encP encBool := by fun_prop
  have hemp : ComputableInPolyTime (fun p : ℕ × SpineState => p.2.cur.isEmpty) encP encBool := by
    fun_prop
  have hop : ComputableInPolyTime (fun p : ℕ × SpineState => p.2.cur.headD ⟨0, 0⟩)
      encP encNnfTok := by fun_prop
  have hrest : ComputableInPolyTime (fun p : ℕ × SpineState => p.2.cur.tail)
      encP encNnfToks := by fun_prop
  have hsp : ComputableInPolyTime (fun p : ℕ × SpineState => prefixSpan p.2.cur.tail)
      encP encUnary := pt_prefixSpan.comp hrest
  have ha : ComputableInPolyTime
      (fun p : ℕ × SpineState => p.2.cur.tail.take (prefixSpan p.2.cur.tail))
      encP encNnfToks := listTakeWithInput hrest hsp
  have hb : ComputableInPolyTime
      (fun p : ℕ × SpineState => p.2.cur.tail.drop (prefixSpan p.2.cur.tail))
      encP encNnfToks := listDropWithInput hrest hsp
  have hla : ComputableInPolyTime
      (fun p : ℕ × SpineState => leafCountToks (p.2.cur.tail.take (prefixSpan p.2.cur.tail)))
      encP encUnary := pt_leafCountToks.comp ha
  have hlb : ComputableInPolyTime
      (fun p : ℕ × SpineState => leafCountToks (p.2.cur.tail.drop (prefixSpan p.2.cur.tail)))
      encP encUnary := pt_leafCountToks.comp hb
  have hlc : ComputableInPolyTime
      (fun p : ℕ × SpineState => leafCountToks p.2.ctxL + leafCountToks p.2.ctxR)
      encP encUnary := by fun_prop
  have hbr1 : ComputableInPolyTime
      (fun p : ℕ × SpineState => (⟨true, false, p.2.isOr, p.2.ctxL, p.2.ctxR, p.2.cur, [],
        p.2.u2⟩ : SpineState)) encP encSpineState := by fun_prop
  have hbrElse : ComputableInPolyTime
      (fun p : ℕ × SpineState => (⟨true, false, p.2.isOr, p.2.ctxL, p.2.ctxR, p.2.cur, p.2.cur,
        p.2.u2⟩ : SpineState)) encP encSpineState := by fun_prop
  have hbrBoth : ComputableInPolyTime
      (fun p : ℕ × SpineState => (⟨true, true, decide ((p.2.cur.headD ⟨0, 0⟩).tag = 5),
        p.2.ctxL, p.2.ctxR, p.2.cur,
        p.2.cur.tail.take (prefixSpan p.2.cur.tail),
        p.2.cur.tail.drop (prefixSpan p.2.cur.tail)⟩ : SpineState)) encP encSpineState :=
    pt_spineState_mk (const true) (const true) (by fun_prop) (by fun_prop) (by fun_prop)
      (by fun_prop) ha hb
  have hctxLa : ComputableInPolyTime
      (fun p : ℕ × SpineState =>
        p.2.ctxL ++ (p.2.cur.headD ⟨0, 0⟩ :: p.2.cur.tail.take (prefixSpan p.2.cur.tail)))
      encP encNnfToks := listAppend' (by fun_prop) (hop.cons' ha)
  have hbrA : ComputableInPolyTime
      (fun p : ℕ × SpineState =>
        let ctxL' := p.2.ctxL ++ (p.2.cur.headD ⟨0, 0⟩ ::
          p.2.cur.tail.take (prefixSpan p.2.cur.tail))
        if leafCountToks p.2.ctxL + leafCountToks p.2.ctxR +
            leafCountToks (p.2.cur.tail.take (prefixSpan p.2.cur.tail)) ≤ p.1 then
          (⟨p.2.done, p.2.isBranch, p.2.isOr, ctxL', p.2.ctxR,
            p.2.cur.tail.drop (prefixSpan p.2.cur.tail), p.2.u1, p.2.u2⟩ : SpineState)
        else ⟨true, false, p.2.isOr, ctxL', p.2.ctxR, p.2.cur,
          p.2.cur.tail.drop (prefixSpan p.2.cur.tail), p.2.u2⟩) encP encSpineState :=
    (unary_le.comp ((unary_add.comp (hlc.prod hla)).prod (fst _ _))).ite_decide
      (pt_spineState_mk (by fun_prop) (by fun_prop) (by fun_prop) hctxLa (by fun_prop) hb
        (by fun_prop) (by fun_prop))
      (pt_spineState_mk (const true) (const false) (by fun_prop) hctxLa (by fun_prop) (by fun_prop)
        hb (by fun_prop))
  have hctxLb : ComputableInPolyTime
      (fun p : ℕ × SpineState => p.2.ctxL ++ [p.2.cur.headD ⟨0, 0⟩]) encP encNnfToks :=
    listAppend' (by fun_prop) (hop.cons' (const []))
  have hctxRb : ComputableInPolyTime
      (fun p : ℕ × SpineState => p.2.cur.tail.drop (prefixSpan p.2.cur.tail) ++ p.2.ctxR)
      encP encNnfToks := listAppend' hb (by fun_prop)
  have hbrB : ComputableInPolyTime
      (fun p : ℕ × SpineState =>
        let ctxL' := p.2.ctxL ++ [p.2.cur.headD ⟨0, 0⟩]
        let ctxR' := p.2.cur.tail.drop (prefixSpan p.2.cur.tail) ++ p.2.ctxR
        if leafCountToks p.2.ctxL + leafCountToks p.2.ctxR +
            leafCountToks (p.2.cur.tail.drop (prefixSpan p.2.cur.tail)) ≤ p.1 then
          (⟨p.2.done, p.2.isBranch, p.2.isOr, ctxL', ctxR',
            p.2.cur.tail.take (prefixSpan p.2.cur.tail), p.2.u1, p.2.u2⟩ : SpineState)
        else ⟨true, false, p.2.isOr, ctxL', ctxR', p.2.cur,
          p.2.cur.tail.take (prefixSpan p.2.cur.tail), p.2.u2⟩) encP encSpineState :=
    (unary_le.comp ((unary_add.comp (hlc.prod hlb)).prod (fst _ _))).ite_decide
      (pt_spineState_mk (by fun_prop) (by fun_prop) (by fun_prop) hctxLb hctxRb ha
        (by fun_prop) (by fun_prop))
      (pt_spineState_mk (const true) (const false) (by fun_prop) hctxLb hctxRb (by fun_prop)
        ha (by fun_prop))
  have hcondBoth : ComputableInPolyTime
      (fun p : ℕ × SpineState =>
        (decide (p.1 < leafCountToks (p.2.cur.tail.take (prefixSpan p.2.cur.tail))) &&
          decide (p.1 < leafCountToks (p.2.cur.tail.drop (prefixSpan p.2.cur.tail)))))
      encP encBool :=
    bool_and' (unary_lt.comp ((fst _ _).prod hla)) (unary_lt.comp ((fst _ _).prod hlb))
  have hcondLa : ComputableInPolyTime
      (fun p : ℕ × SpineState =>
        decide (leafCountToks (p.2.cur.tail.take (prefixSpan p.2.cur.tail)) ≤ p.1))
      encP encBool :=
    unary_le.comp (hla.prod (fst _ _))
  have hcondOp : ComputableInPolyTime
      (fun p : ℕ × SpineState =>
        (decide ((p.2.cur.headD ⟨0, 0⟩).tag = 4) || decide ((p.2.cur.headD ⟨0, 0⟩).tag = 5)))
      encP encBool := by fun_prop
  exact (hdone.ite (snd _ _) (hemp.ite hbr1
    (hcondOp.ite (hcondBoth.ite hbrBoth (hcondLa.ite_decide hbrA hbrB)) hbrElse))).of_enc_eq
    fun _ => rfl

@[fun_prop]
private theorem pt_heavySpineToks :
    ComputableInPolyTime (fun p : ℕ × List NnfTok => heavySpineToks p.1 p.2)
      (encProd encUnary encNnfToks) encSpineState := by
  unfold heavySpineToks
  refine iterateWith (par := Prod.fst) (count := fun p => p.2.length)
    (init := fun p => ⟨false, false, false, [], [], p.2, [], []⟩)
    (step := spineWalkStep) (fst _ _) ((length encNnfTok).comp (snd _ _))
    (by fun_prop) pt_spineWalkStep
    (bound := fun p => let L := (encProd encUnary encNnfToks p).length
      20 + 20 * (L * (2 * L + 1))) ?_ fun p i _ => ?_
  · have hL : PolyBounded (fun p : ℕ × List NnfTok => (encProd encUnary encNnfToks p).length)
        (fun p => (encProd encUnary encNnfToks p).length) := .self
    exact (PolyBounded.const 20).add ((PolyBounded.const 20).mul
      (hL.mul (((PolyBounded.const 2).mul hL).add (.const 1))))
  · set L := (encProd encUnary encNnfToks p).length with hL_def
    have hL2 : (encNnfToks p.2).length ≤ L := by
      rw [hL_def, length_encProd]; omega
    have hlen_p2 : p.2.length ≤ L :=
      (SizedListEncoding.length_le (encA := encNnfTok) (encL := encNnfToks) p.2).trans hL2
    have htok_p2 : ∀ t ∈ p.2, (encNnfTok t).length ≤ L := fun t ht =>
      (SizedListEncoding.length_elem_le (encA := encNnfTok) (encL := encNnfToks) p.2 t ht).trans hL2
    obtain ⟨_, hLR, hcurLen, hu1, hu2, h1, h2, h3, h4, h5⟩ := spineWalkStep_bounds p.1 p.2 i
    set st := (spineWalkStep p.1)^[i] ⟨false, false, false, [], [], p.2, [], []⟩
    have hb : ∀ xs : List NnfTok, xs.length ≤ p.2.length → (∀ t ∈ xs, t ∈ p.2) →
        (encNnfToks xs).length ≤ L * (2 * L + 1) := fun xs hxl hxm =>
      (length_encList_le encNnfTok xs (b := L) fun t ht => htok_p2 t (hxm t ht)).trans
        (Nat.mul_le_mul_right _ (hxl.trans hlen_p2))
    have e1 := hb st.ctxL (by omega) h1
    have e2 := hb st.ctxR (by omega) h2
    have e3 := hb st.cur hcurLen h3
    have e4 := hb st.u1 hu1 h4
    have e5 := hb st.u2 hu2 h5
    have henc : (encSpineState st).length =
        2 * (encBool st.done).length + 1 +
          (2 * (encBool st.isBranch).length + 1 +
            (2 * (encBool st.isOr).length + 1 +
              (2 * (encNnfToks st.ctxL).length + 1 +
                (2 * (encNnfToks st.ctxR).length + 1 +
                  (2 * (encNnfToks st.cur).length + 1 +
                    (2 * (encNnfToks st.u1).length + 1 + (encNnfToks st.u2).length)))))) := by
      simp only [encSpineState_apply, encSpineStateFields, length_encProd]
    rw [henc]
    simp only [encBool_apply, List.length_singleton]
    omega

private theorem pt_macroDecompStep :
    ComputableInPolyTime
      (fun p : ℕ × (List MacroTok × List MacroTok) => macroDecompStep p.1 p.2)
      (encProd encUnary (encProd (encList encMacroTok) (encList encMacroTok)))
      (encProd (encList encMacroTok) (encList encMacroTok)) := by
  have heq : (fun p : ℕ × (List MacroTok × List MacroTok) => macroDecompStep p.1 p.2) =
      fun p =>
        let k := p.1; let st := p.2
        if st.2.isEmpty then st
        else
          let item := st.2.headD default
          let rest := st.2.tail
          if item.tag ≠ 0 || leafCountToks item.comp ≤ 2 * k then
            (st.1 ++ [item], rest)
          else
            let sp := heavySpineToks k item.comp
            let b0 := simplifyNnfToks (sp.ctxL ++ [⟨2, 0⟩] ++ sp.ctxR)
            let b1 := simplifyNnfToks (sp.ctxL ++ [⟨3, 0⟩] ++ sp.ctxR)
            if sp.isBranch then
              let opTok : MacroTok := if sp.isOr then ⟨2, []⟩ else ⟨1, []⟩
              (st.1, ⟨2, []⟩ :: ⟨1, []⟩ :: opTok :: ⟨0, sp.u1⟩ :: ⟨0, sp.u2⟩ ::
                ⟨0, b1⟩ :: ⟨0, b0⟩ :: rest)
            else
              (st.1, ⟨2, []⟩ :: ⟨1, []⟩ :: ⟨0, sp.u1⟩ :: ⟨0, b1⟩ :: ⟨0, b0⟩ :: rest) := by
    funext ⟨k, out, work⟩
    cases work <;> rfl
  rw [heq]; fun_prop

@[fun_prop]
private theorem pt_macroTreeDecompToks :
    ComputableInPolyTime (fun p : ℕ × List NnfTok => macroTreeDecompToks p.1 p.2)
      (encProd encUnary encNnfToks) (encList encMacroTok) := by
  have hinv : ∀ (k : ℕ) (toks : List NnfTok) (B : ℕ),
      (∀ t ∈ toks, (encNnfTok t).length ≤ B) →
      ∀ i : ℕ,
        let st := (macroDecompStep k)^[i] ([], [⟨0, toks⟩])
        st.1.length + st.2.length ≤ 1 + 6 * i ∧
        ∀ m ∈ st.1 ++ st.2, m.tag ≤ 2 ∧ m.comp.length ≤ max 1 toks.length + i ∧
          ∀ t ∈ m.comp, (encNnfTok t).length ≤ B + 11 := by
    intro k toks B hB i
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
        simp only [hwork]
        exact ⟨by simp [hwork] at hl ⊢; omega, fun m hmem => by
          obtain ⟨h1, h2, h3⟩ := hm m (by simpa [hwork] using hmem)
          exact ⟨h1, by omega, h3⟩⟩
      | cons item rest =>
        rw [hwork] at hl hm
        have hitem := hm item (List.mem_append_right _ (List.mem_cons_self ..))
        have hrest_m : ∀ m ∈ st.1 ++ rest, m.tag ≤ 2 ∧ m.comp.length ≤ max 1 toks.length + i ∧
            ∀ t ∈ m.comp, (encNnfTok t).length ≤ B + 11 := fun m hmem =>
          hm m (by
            rcases List.mem_append.1 hmem with h1 | h2
            · exact List.mem_append_left _ h1
            · exact List.mem_append_right _ (List.mem_cons_of_mem _ h2))
        by_cases hleaf : (item.tag ≠ 0 || leafCountToks item.comp ≤ 2 * k) = true
        · simp only [hleaf, ↓reduceIte]
          refine ⟨by simp at hl ⊢; omega, fun m hmem => ?_⟩
          simp only [List.append_assoc, List.singleton_append, List.mem_append,
            List.mem_cons] at hmem
          rcases hmem with h1 | rfl | h2
          · obtain ⟨a, b, c⟩ := hrest_m m (List.mem_append_left _ h1); exact ⟨a, by omega, c⟩
          · exact ⟨hitem.1, by omega, hitem.2.2⟩
          · obtain ⟨a, b, c⟩ := hrest_m m (List.mem_append_right _ h2); exact ⟨a, by omega, c⟩
        · simp only [hleaf, Bool.false_eq_true, ↓reduceIte]
          set sp := heavySpineToks k item.comp
          obtain ⟨_, hspLR, _, hspu1, hspu2, hspL, hspR, _, hspU1, hspU2⟩ :=
            spineWalkStep_bounds k item.comp item.comp.length
          have hspLR' : sp.ctxL.length + sp.ctxR.length ≤ item.comp.length := hspLR
          have hsp_b : ∀ (c : NnfTok), c.tag ≤ 5 → c.varIdx = 0 →
              let b := simplifyNnfToks (sp.ctxL ++ [c] ++ sp.ctxR)
              b.length ≤ max 1 toks.length + (i + 1) ∧
              ∀ t ∈ b, (encNnfTok t).length ≤ B + 11 := by
            intro c hc hv
            have hitemLen : item.comp.length ≤ max 1 toks.length + i := hitem.2.1
            have hl1 : (sp.ctxL ++ [c] ++ sp.ctxR).length ≤ item.comp.length + 1 := by
              simp only [List.length_append, List.length_singleton]; omega
            have hl2 : (simplifyNnfToks (sp.ctxL ++ [c] ++ sp.ctxR)).length ≤
                max 1 toks.length + (i + 1) :=
              (length_simplifyNnfToks_le (sp.ctxL ++ [c] ++ sp.ctxR)).trans (by omega)
            have ht_in : ∀ t ∈ sp.ctxL ++ [c] ++ sp.ctxR, (encNnfTok t).length ≤ B + 11 := by
              intro t ht
              simp only [List.mem_append, List.mem_singleton] at ht
              rcases ht with (ht | rfl) | ht
              · exact hitem.2.2 t (hspL t ht)
              · rw [length_encNnfTok, hv]; simp only [Nat.size_zero]; omega
              · exact hitem.2.2 t (hspR t ht)
            exact ⟨by omega,
              mem_simplifyNnfToks_enc_le_of_eleven _ (by omega) ht_in⟩
          obtain ⟨hb0l, hb0t⟩ := hsp_b ⟨2, 0⟩ (by decide) rfl
          obtain ⟨hb1l, hb1t⟩ := hsp_b ⟨3, 0⟩ (by decide) rfl
          have hspu1' : sp.u1.length ≤ item.comp.length := hspu1
          have hspu2' : sp.u2.length ≤ item.comp.length := hspu2
          by_cases hbr : sp.isBranch = true
          · simp only [hbr, ↓reduceIte]
            refine ⟨by simp at hl ⊢; omega, fun m hmem => ?_⟩
            rcases List.mem_append.1 hmem with h1 | h2
            · obtain ⟨a, b, c⟩ := hrest_m m (List.mem_append_left _ h1); exact ⟨a, by omega, c⟩
            · simp only [List.mem_cons] at h2
              rcases h2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | h2
              · exact ⟨by simp, by simp, fun _ h => by simp at h⟩
              · exact ⟨by simp, by simp, fun _ h => by simp at h⟩
              · by_cases hor : sp.isOr = true <;>
                  simp only [hor, ↓reduceIte, Bool.false_eq_true] <;>
                  exact ⟨by simp, by simp, fun _ h => by simp at h⟩
              · exact ⟨by simp, by simp only; omega, fun t ht => hitem.2.2 t (hspU1 t ht)⟩
              · exact ⟨by simp, by simp only; omega, fun t ht => hitem.2.2 t (hspU2 t ht)⟩
              · exact ⟨by simp, hb1l, hb1t⟩
              · exact ⟨by simp, hb0l, hb0t⟩
              · obtain ⟨a, b, c⟩ := hrest_m m (List.mem_append_right _ h2); exact ⟨a, by omega, c⟩
          · simp only [hbr, Bool.false_eq_true, ↓reduceIte]
            refine ⟨by simp at hl ⊢; omega, fun m hmem => ?_⟩
            rcases List.mem_append.1 hmem with h1 | h2
            · obtain ⟨a, b, c⟩ := hrest_m m (List.mem_append_left _ h1); exact ⟨a, by omega, c⟩
            · simp only [List.mem_cons] at h2
              rcases h2 with rfl | rfl | rfl | rfl | rfl | h2
              · exact ⟨by simp, by simp, fun _ h => by simp at h⟩
              · exact ⟨by simp, by simp, fun _ h => by simp at h⟩
              · exact ⟨by simp, by simp only; omega, fun t ht => hitem.2.2 t (hspU1 t ht)⟩
              · exact ⟨by simp, hb1l, hb1t⟩
              · exact ⟨by simp, hb0l, hb0t⟩
              · obtain ⟨a, b, c⟩ := hrest_m m (List.mem_append_right _ h2); exact ⟨a, by omega, c⟩
  unfold macroTreeDecompToks
  refine (iterateWith (par := Prod.fst) (count := fun p => 20 * leafCountToks p.2 + 2)
    (init := fun p => ([], [⟨0, p.2⟩])) (step := macroDecompStep)
    (fst _ _) (by fun_prop) (by fun_prop) pt_macroDecompStep
    (bound := fun p => let L := (encProd encUnary encNnfToks p).length
      3 * ((120 * L + 20) * (2 * (5 + (21 * L + 10) * (2 * (L + 11) + 1)) + 1)) + 5)
    (PolyBounded.of_polynomiallyBounded
      (fun p : ℕ × List NnfTok => (encProd encUnary encNnfToks p).length)
      (bound := fun L =>
        3 * ((120 * L + 20) * (2 * (5 + (21 * L + 10) * (2 * (L + 11) + 1)) + 1)) + 5)
      (by fun_prop))
    fun p i hi => ?_).fst'
  set L := (encProd encUnary encNnfToks p).length with hL_def
  have hL2 : (encNnfToks p.2).length ≤ L := by rw [hL_def, length_encProd]; omega
  have hlen_p2 : p.2.length ≤ L :=
    (SizedListEncoding.length_le (encA := encNnfTok) (encL := encNnfToks) p.2).trans hL2
  have hlc_le : leafCountToks p.2 ≤ p.2.length := List.countP_le_length
  have hi_le : i ≤ 20 * L + 2 := by omega
  have htok_p2 : ∀ t ∈ p.2, (encNnfTok t).length ≤ L := fun t ht =>
    (SizedListEncoding.length_elem_le (encA := encNnfTok) (encL := encNnfToks) p.2 t ht).trans hL2
  obtain ⟨hsl, hsm⟩ := hinv p.1 p.2 L htok_p2 i
  set st := (macroDecompStep p.1)^[i] ([], [⟨0, p.2⟩])
  have hb_list : ∀ xs : List MacroTok, xs.length ≤ 120 * L + 20 →
      (∀ m ∈ xs, m ∈ st.1 ++ st.2) →
      (encList encMacroTok xs).length ≤
        (120 * L + 20) * (2 * (5 + (21 * L + 10) * (2 * (L + 11) + 1)) + 1) := by
    intro xs hxl hxm
    refine (length_encList_le encMacroTok xs
      (b := 5 + (21 * L + 10) * (2 * (L + 11) + 1)) fun m hm => ?_).trans
      (Nat.mul_le_mul_right _ hxl)
    obtain ⟨ht, hc, hct⟩ := hsm m (hxm m hm)
    have hcl : (encNnfToks m.comp).length ≤ (21 * L + 10) * (2 * (L + 11) + 1) :=
      (length_encList_le encNnfTok m.comp (b := L + 11) hct).trans
        (Nat.mul_le_mul_right _ (by omega))
    have hencm : (encMacroTok m).length = (encProd encUnary encNnfToks (m.tag, m.comp)).length :=
      congrArg List.length (encMacroTok_apply m)
    rw [hencm, length_encProd, encUnary_apply, List.length_replicate]
    dsimp only; omega
  have e1 := hb_list st.1 (by omega) fun m hm => List.mem_append_left _ hm
  have e2 := hb_list st.2 (by omega) fun m hm => List.mem_append_right _ hm
  rw [length_encProd]
  change 2 * (encList encMacroTok st.1).length + 1 + (encList encMacroTok st.2).length ≤
    3 * ((120 * L + 20) * (2 * (5 + (21 * L + 10) * (2 * (L + 11) + 1)) + 1)) + 5
  omega

@[fun_prop]
private theorem pt_macroLeafComps :
    ComputableInPolyTime macroLeafComps (encList encMacroTok) (encList encNnfToks) := by
  unfold macroLeafComps; fun_prop

private theorem pt_ite_nnfToks :
    ComputableInPolyTime
      (fun p : (Bool × List NnfTok) × List NnfTok => if p.1.1 then p.1.2 else p.2)
      (encProd (encProd encBool encNnfToks) encNnfToks) encNnfToks :=
  ((fst (encProd encBool encNnfToks) encNnfToks).fst').ite
    ((fst (encProd encBool encNnfToks) encNnfToks).snd')
    (snd (encProd encBool encNnfToks) encNnfToks)

private theorem pt_reassembleMacroCanon_talK :
    ComputableInPolyTime
      (fun q : ((ℕ × List MinNnfEntry) × List (ℕ × Bool)) × MacroTok =>
        canonWithTable (2 * talK q.1.1.1) q.1.1.2 (restrictNnfToks q.1.2 q.2.comp))
      (encProd (encProd (encProd encUnary (encList encMinNnfEntry))
        (encList (encProd encNat encBool))) encMacroTok)
      encNnfToks := by
  let encEnv := encProd (encProd encUnary (encList encMinNnfEntry))
    (encList (encProd encNat encBool))
  have h1 := fst encEnv encMacroTok
  have h2 := snd encEnv encMacroTok
  have hrest := pt_restrictNnfToks.comp (h1.snd'.prod (pt_macroTok_comp.comp h2))
  exact (pt_canonWithTable_talK.comp (h1.fst'.prod hrest)).of_enc_eq fun q =>
    congrArg encNnfToks (by simp only [Function.comp_apply])

private theorem pt_reassembleMacroTok_talK :
    ComputableInPolyTime
      (fun q : ((ℕ × List MinNnfEntry) × List (ℕ × Bool)) × MacroTok =>
        reassembleMacroTok (2 * talK q.1.1.1) q.1.1.2 q.1.2 q.2)
      (encProd (encProd (encProd encUnary (encList encMinNnfEntry))
        (encList (encProd encNat encBool))) encMacroTok)
      encNnfToks := by
  let encEnv := encProd (encProd encUnary (encList encMinNnfEntry))
    (encList (encProd encNat encBool))
  have hcond0 : ComputableInPolyTime
      (fun t : MacroTok => decide (t.tag = 0)) encMacroTok encBool :=
    pt_macroTok_tag.decide_eq'
      (ComputableInPolyTime.const (encIn := encMacroTok) (encOut := encUnary) 0)
  have helse_tok : ComputableInPolyTime
      (fun t : MacroTok => if decide (t.tag = 1) then ([⟨4, 0⟩] : List NnfTok) else [⟨5, 0⟩])
      encMacroTok encNnfToks :=
    (pt_macroTok_tag.decide_eq'
      (ComputableInPolyTime.const (encIn := encMacroTok) (encOut := encUnary) 1)).ite
      (ComputableInPolyTime.const (encIn := encMacroTok) (encOut := encNnfToks) [⟨4, 0⟩])
      (ComputableInPolyTime.const (encIn := encMacroTok) (encOut := encNnfToks) [⟨5, 0⟩])
  have hbody := pt_ite_nnfToks.comp
    (((hcond0.comp (snd encEnv encMacroTok)).prod pt_reassembleMacroCanon_talK).prod
      (helse_tok.comp (snd encEnv encMacroTok)))
  refine hbody.of_enc_eq fun q => congrArg encNnfToks ?_
  simp only [reassembleMacroTok, Function.comp_apply]
  by_cases h0 : q.2.tag = 0
  · simp [h0]
  · by_cases h1 : q.2.tag = 1
    · simp [h1]
    · simp [h0, h1]

private theorem pt_reassembleMacroTree_talK :
    ComputableInPolyTime
      (fun p : ((ℕ × List MinNnfEntry) × List (ℕ × Bool)) × List MacroTok =>
        reassembleMacroTree (2 * talK p.1.1.1) p.1.1.2 p.1.2 p.2)
      (encProd (encProd (encProd encUnary (encList encMinNnfEntry))
        (encList (encProd encNat encBool))) (encList encMacroTok))
      encNnfToks := by
  let encEnv := encProd (encProd encUnary (encList encMinNnfEntry))
    (encList (encProd encNat encBool))
  have hfm := flatMapWith pt_reassembleMacroTok_talK
    (fst encEnv (encList encMacroTok)) (snd encEnv (encList encMacroTok))
  exact (pt_simplifyNnfToks.comp hfm).of_enc_eq fun p =>
    congrArg encNnfToks (congrArg simplifyNnfToks (by rfl))

@[fun_prop]
private theorem pt_ternEnum_talK :
    ComputableInPolyTime (fun p : ℕ × ℕ => ternEnum (min p.1 (2 * talK p.2)))
      (encProd encUnary encUnary) (encList (encList encUnary)) := by
  let step : List (List ℕ) → List (List ℕ) :=
    fun l => l.flatMap fun s => [0 :: s, 1 :: s, 2 :: s]
  have hstep : ComputableInPolyTime step (encList (encList encUnary))
      (encList (encList encUnary)) := by
    unfold step; fun_prop
  have hit_eq : ∀ r : ℕ, step^[r] [[]] = ternEnum r := fun r => by
    induction r with
    | zero => rfl
    | succ r ih => rw [Function.iterate_succ_apply', ih]; rfl
  have hlen_bound : ∀ r : ℕ, (encList (encList encUnary) (ternEnum r)).length ≤
      3 ^ r * (2 * (r * 5) + 1) := fun r => by
    refine (length_encList_le (encList encUnary) (ternEnum r) (b := r * 5) fun t ht => ?_).trans
      (by rw [length_ternEnum])
    obtain ⟨htl, htc⟩ := mem_ternEnum_iff.1 ht
    refine (length_encList_le encUnary t (b := 2) fun c hc => ?_).trans (by rw [htl])
    simp only [encUnary_apply, List.length_replicate]
    rcases htc c hc with rfl | rfl | rfl <;> omega
  have h2k : ComputableInPolyTime (fun p : ℕ × ℕ => 2 * talK p.2)
      (encProd encUnary encUnary) encUnary :=
    unary_mul.comp ((ComputableInPolyTime.const 2).prod (pt_talK.comp (snd encUnary encUnary)))
  have hcnt : ComputableInPolyTime (fun p : ℕ × ℕ => min p.1 (2 * talK p.2))
      (encProd encUnary encUnary) encUnary :=
    unary_min.comp ((fst encUnary encUnary).prod h2k)
  have h := iterate (encIn := encProd encUnary encUnary)
    (count := fun p : ℕ × ℕ => min p.1 (2 * talK p.2))
    (init := fun _ => [[]]) (step := step) hcnt (ComputableInPolyTime.const [[]]) hstep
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
      have hp2 : p.2 ≤ (encProd encUnary encUnary p).length := by
        simp only [length_encProd, encUnary_apply, List.length_replicate]; omega
      have hik : i ≤ 2 * (p.2 + 4) := h2k'.trans (by have := talK_le p.2; omega)
      refine (hlen_bound i).trans (Nat.mul_le_mul (by omega) (by omega))
  simpa only [hit_eq] using h

@[fun_prop]
private theorem pt_ternToPartial :
    ComputableInPolyTime (fun p : List ℕ × List ℕ => ternToPartial p.1 p.2)
      (encProd (encList encNat) (encList encUnary)) (encList (encProd encNat encBool)) := by
  unfold ternToPartial; fun_prop

@[fun_prop]
private theorem pt_coordWeight :
    ComputableInPolyTime
      (fun p : ((ℕ × List (ℕ × Bool)) × ℕ) × ℕ => coordWeight p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encProd (encProd (encProd encUnary (encList (encProd encNat encBool))) encNat) encUnary)
      encNat := by
  let encP :=
    encProd (encProd (encProd encUnary (encList (encProd encNat encBool))) encNat) encUnary
  have ha : ComputableInPolyTime
      (fun p : ((ℕ × List (ℕ × Bool)) × ℕ) × ℕ => p.1.1.1) encP encUnary :=
    (fst _ _).fst'.fst'
  have h2a : ComputableInPolyTime
      (fun p : ((ℕ × List (ℕ × Bool)) × ℕ) × ℕ => 2 ^ p.1.1.1) encP encNat :=
    binary_two_pow.comp ha
  have h2am1 : ComputableInPolyTime
      (fun p : ((ℕ × List (ℕ × Bool)) × ℕ) × ℕ => 2 ^ p.1.1.1 - 1) encP encNat :=
    binary_sub' h2a (const 1)
  have ho : ComputableInPolyTime
      (fun p : ((ℕ × List (ℕ × Bool)) × ℕ) × ℕ => p.1.1.2.find? fun q => decide (q.1 = p.1.2))
      encP (encOption (encProd encNat encBool)) :=
    findWithInput (fst _ _).fst'.snd' (decide_eq' (snd _ _).fst' (fst _ _).fst'.snd')
  have hc0 : ComputableInPolyTime
      (fun p : ((ℕ × List (ℕ × Bool)) × ℕ) × ℕ => decide (p.2 = 0)) encP encBool :=
    (snd _ _).decide_eq' (const 0)
  have hbody : ComputableInPolyTime
      (fun r : (((ℕ × List (ℕ × Bool)) × ℕ) × ℕ) × (ℕ × Bool) =>
        if r.2.2 then (if decide (r.1.2 = 0) then 2 ^ (r.1.1.1.1 + 1) else 0)
        else (if decide (r.1.2 = 0) then 0 else 2 ^ r.1.1.1.1))
      (encProd encP (encProd encNat encBool)) encNat := by
    have ha' : ComputableInPolyTime
        (fun r : (((ℕ × List (ℕ × Bool)) × ℕ) × ℕ) × (ℕ × Bool) => r.1.1.1.1)
        (encProd encP (encProd encNat encBool)) encUnary := ha.comp (fst _ _)
    have h2a' := binary_two_pow.comp ha'
    have h2a1' := binary_two_pow.comp (unary_add.comp (ha'.prod (const 1)))
    have hc0' : ComputableInPolyTime
        (fun r : (((ℕ × List (ℕ × Bool)) × ℕ) × ℕ) × (ℕ × Bool) => decide (r.1.2 = 0))
        (encProd encP (encProd encNat encBool)) encBool := hc0.comp (fst _ _)
    exact (snd _ _).snd'.ite (hc0'.ite h2a1' (const 0)) (hc0'.ite (const 0) h2a')
  exact (optionElimWithInput
    (body := fun (p : ((ℕ × List (ℕ × Bool)) × ℕ) × ℕ) (q : ℕ × Bool) =>
      if q.2 then (if decide (p.2 = 0) then 2 ^ (p.1.1.1 + 1) else 0)
      else (if decide (p.2 = 0) then 0 else 2 ^ p.1.1.1))
    ho (hc0.ite (const 2) h2am1) hbody).of_enc_eq
    fun ⟨⟨⟨a, dec⟩, u⟩, c⟩ => by
      dsimp only [coordWeight]
      cases dec.find? (fun q => decide (q.1 = u)) with
      | none => simp
      | some q => rcases q with ⟨_, b⟩; cases b <;> simp

@[fun_prop]
private theorem pt_ternWeight :
    ComputableInPolyTime
      (fun p : (ℕ × List (ℕ × Bool)) × (List ℕ × List ℕ) => ternWeight p.1.1 p.2.1 p.1.2 p.2.2)
      (encProd (encProd encUnary (encList (encProd encNat encBool)))
        (encProd (encList encNat) (encList encUnary)))
      encNat := by
  have hprod_eq : ∀ (l : List ℕ), l.prod = l.foldl (· * ·) 1 := fun l => by
    have haux : ∀ (xs : List ℕ) (acc : ℕ), xs.foldl (· * ·) acc = acc * xs.prod := by
      intro xs
      induction xs with
      | nil => intro acc; simp
      | cons a xs ih => intro acc; simp [ih, Nat.mul_assoc]
    simpa using (haux l 1).symm
  have hlist : ComputableInPolyTime
      (fun p : (ℕ × List (ℕ × Bool)) × (List ℕ × List ℕ) =>
        (p.2.1.zip p.2.2).map fun q => coordWeight p.1.1 p.1.2 q.1 q.2)
      (encProd (encProd encUnary (encList (encProd encNat encBool)))
        (encProd (encList encNat) (encList encUnary)))
      (encList encNat) := by
    refine mapWithInput (zip encNat encUnary |>.comp (snd _ _)) ?_
    exact pt_coordWeight.comp ((((fst _ _).fst').prod (snd _ _).fst').prod (snd _ _).snd')
  have hfold : ComputableInPolyTime
      (fun p : (ℕ × List (ℕ × Bool)) × (List ℕ × List ℕ) =>
        ((p.2.1.zip p.2.2).map fun q => coordWeight p.1.1 p.1.2 q.1 q.2).foldl (· * ·) 1)
      (encProd (encProd encUnary (encList (encProd encNat encBool)))
        (encProd (encList encNat) (encList encUnary)))
      encNat := by
    refine foldl' hlist (const 1) binary_mul
      (B := fun p => let L := (encProd (encProd encUnary (encList (encProd encNat encBool)))
        (encProd (encList encNat) (encList encUnary)) p).length
        (L + 1) * (L + 1))
      (PolyBounded.of_polynomiallyBounded
        (fun p => (encProd (encProd encUnary (encList (encProd encNat encBool)))
          (encProd (encList encNat) (encList encUnary)) p).length)
        (bound := fun L => (L + 1) * (L + 1)) (by fun_prop))
      fun p i _ => ?_
    set L := (encProd (encProd encUnary (encList (encProd encNat encBool)))
      (encProd (encList encNat) (encList encUnary)) p).length with hL_def
    have ha_le : p.1.1 ≤ L := by
      rw [hL_def]; simp only [length_encProd, encUnary_apply, List.length_replicate]; omega
    have hus_le : p.2.1.length ≤ L := by
      have h1 := SizedListEncoding.length_le (encA := encNat) (encL := encList encNat) p.2.1
      rw [hL_def]; simp only [length_encProd]; omega
    have hcw : ∀ u c, coordWeight p.1.1 p.1.2 u c ≤ 2 ^ (p.1.1 + 1) := fun u c => by
      unfold coordWeight
      have h1 : 2 ^ p.1.1 ≤ 2 ^ (p.1.1 + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      have h2 : 2 ≤ 2 ^ (p.1.1 + 1) := by
        simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 1 ≤ p.1.1 + 1)
      cases h : p.1.2.find? (fun q => decide (q.1 = u)) with
      | none => simp only; split_ifs <;> omega
      | some q => rcases q with ⟨_, b⟩; cases b <;> simp only <;> split_ifs <;> omega
    have hval : (((p.2.1.zip p.2.2).map fun q => coordWeight p.1.1 p.1.2 q.1 q.2).take i).foldl
        (· * ·) 1 ≤ (2 ^ (p.1.1 + 1)) ^ p.2.1.length := by
      rw [← hprod_eq]
      have hsub : ∀ xs : List ℕ, (∀ y ∈ xs, y ≤ 2 ^ (p.1.1 + 1)) →
          xs.prod ≤ (2 ^ (p.1.1 + 1)) ^ xs.length := by
        intro xs
        induction xs with
        | nil => intro _; simp
        | cons y ys ih =>
          intro hy
          rw [List.prod_cons, List.length_cons, pow_succ']
          exact Nat.mul_le_mul (hy y (List.mem_cons_self ..))
            (ih fun z hz => hy z (List.mem_cons_of_mem _ hz))
      set sub := ((p.2.1.zip p.2.2).map fun q => coordWeight p.1.1 p.1.2 q.1 q.2).take i
      have h1 : sub.prod ≤ (2 ^ (p.1.1 + 1)) ^ sub.length := hsub sub fun y hy => by
        have hm : y ∈ (p.2.1.zip p.2.2).map (fun q => coordWeight p.1.1 p.1.2 q.1 q.2) :=
          List.mem_of_mem_take hy
        obtain ⟨⟨u, c⟩, _, rfl⟩ := List.mem_map.1 hm
        exact hcw u c
      have hlen : sub.length ≤ p.2.1.length := by simp [sub]
      exact h1.trans (Nat.pow_le_pow_right (Nat.one_le_two_pow) hlen)
    rw [encNat_apply, Nat.size_eq_bits_len]
    have hlt : (((p.2.1.zip p.2.2).map fun q => coordWeight p.1.1 p.1.2 q.1 q.2).take i).foldl
        (· * ·) 1 < 2 ^ ((L + 1) * (L + 1)) := by
      refine lt_of_le_of_lt hval ?_
      rw [← pow_mul]
      have hexp : (p.1.1 + 1) * p.2.1.length < (L + 1) * (L + 1) := by nlinarith
      exact Nat.pow_lt_pow_right (by decide) hexp
    exact Nat.size_le.2 hlt
  exact hfold.of_enc_eq fun p => congrArg encNat (by unfold ternWeight; exact hprod_eq _)

@[fun_prop]
private theorem pt_compExpScaledCap_talK :
    ComputableInPolyTime
      (fun p : ((ℕ × List MinNnfEntry) × List (ℕ × Bool)) × List NnfTok =>
        compExpScaledCap (2 * talK p.1.1.1) p.1.1.2 (talA p.1.1.1) p.1.2 p.2)
      (encProd (encProd (encProd encUnary (encList encMinNnfEntry))
        (encList (encProd encNat encBool))) encNnfToks)
      encNat := by
  unfold compExpScaledCap
  let encP := encProd (encProd (encProd encUnary (encList encMinNnfEntry))
    (encList (encProd encNat encBool))) encNnfToks
  have hn : ComputableInPolyTime
      (fun p : ((ℕ × List MinNnfEntry) × List (ℕ × Bool)) × List NnfTok => p.1.1.1)
      encP encUnary := (fst _ _).fst'.fst'
  have hus : ComputableInPolyTime
      (fun p : ((ℕ × List MinNnfEntry) × List (ℕ × Bool)) × List NnfTok => varsOfNnfToks p.2)
      encP (encList encNat) := pt_varsOfNnfToks.comp (snd _ _)
  have husLen : ComputableInPolyTime
      (fun p : ((ℕ × List MinNnfEntry) × List (ℕ × Bool)) × List NnfTok =>
        (varsOfNnfToks p.2).length) encP encUnary := (length encNat).comp hus
  have ha1 : ComputableInPolyTime
      (fun p : ((ℕ × List MinNnfEntry) × List (ℕ × Bool)) × List NnfTok => talA p.1.1.1 + 1)
      encP encUnary := unary_add.comp ((pt_talA.comp hn).prod (ComputableInPolyTime.const 1))
  have h2k : ComputableInPolyTime
      (fun p : ((ℕ × List MinNnfEntry) × List (ℕ × Bool)) × List NnfTok => 2 * talK p.1.1.1)
      encP encUnary := unary_mul.comp ((ComputableInPolyTime.const 2).prod (pt_talK.comp hn))
  have hscale : ComputableInPolyTime
      (fun p : ((ℕ × List MinNnfEntry) × List (ℕ × Bool)) × List NnfTok =>
        2 ^ ((talA p.1.1.1 + 1) * (2 * talK p.1.1.1 - (varsOfNnfToks p.2).length)))
      encP encNat :=
    binary_two_pow.comp (unary_mul.comp (ha1.prod (unary_sub.comp (h2k.prod husLen))))
  have htern : ComputableInPolyTime
      (fun p : ((ℕ × List MinNnfEntry) × List (ℕ × Bool)) × List NnfTok =>
        ternEnum (min (varsOfNnfToks p.2).length (2 * talK p.1.1.1)))
      encP (encList (encList encUnary)) :=
    pt_ternEnum_talK.comp (husLen.prod hn)
  have hterms : ComputableInPolyTime
      (fun p : ((ℕ × List MinNnfEntry) × List (ℕ × Bool)) × List NnfTok =>
        (ternEnum (min (varsOfNnfToks p.2).length (2 * talK p.1.1.1))).map fun t =>
          ternWeight (talA p.1.1.1) (varsOfNnfToks p.2) p.1.2 t *
            canonLeafSize (2 * talK p.1.1.1) p.1.1.2
              (restrictNnfToks (ternToPartial (varsOfNnfToks p.2) t) p.2))
      encP (encList encNat) := by
    refine mapWithInput (encIn := encP) (encA := encList encUnary) (encB := encNat) htern ?_
    let encQ := encProd encP (encList encUnary)
    have hq1 : ComputableInPolyTime
        (fun q : (((ℕ × List MinNnfEntry) × List (ℕ × Bool)) × List NnfTok) × List ℕ => q.1)
        encQ encP := fst encP (encList encUnary)
    have hus' := hus.comp hq1
    have hntab' : ComputableInPolyTime
        (fun q : (((ℕ × List MinNnfEntry) × List (ℕ × Bool)) × List NnfTok) × List ℕ => q.1.1.1)
        encQ (encProd encUnary (encList encMinNnfEntry)) := hq1.fst'.fst'
    have hdec' : ComputableInPolyTime
        (fun q : (((ℕ × List MinNnfEntry) × List (ℕ × Bool)) × List NnfTok) × List ℕ => q.1.1.2)
        encQ (encList (encProd encNat encBool)) := hq1.fst'.snd'
    have htoks' : ComputableInPolyTime
        (fun q : (((ℕ × List MinNnfEntry) × List (ℕ × Bool)) × List NnfTok) × List ℕ => q.1.2)
        encQ encNnfToks := hq1.snd'
    have hqt : ComputableInPolyTime
        (fun q : (((ℕ × List MinNnfEntry) × List (ℕ × Bool)) × List NnfTok) × List ℕ => q.2)
        encQ (encList encUnary) := snd encP (encList encUnary)
    have hw := pt_ternWeight.comp (((pt_talA.comp hntab'.fst').prod hdec').prod (hus'.prod hqt))
    have hcl := unary_to_binary.comp (pt_canonLeafSize_talK.comp
      (hntab'.prod (pt_restrictNnfToks.comp
        ((pt_ternToPartial.comp (hus'.prod hqt)).prod htoks'))))
    exact binary_mul' hw hcl
  exact binary_mul' hscale (binary_sum.comp hterms)

private theorem pt_totalExpScaledCap_talK :
    ComputableInPolyTime
      (fun p : ((ℕ × List MinNnfEntry) × List (ℕ × Bool)) × List (List NnfTok) =>
        totalExpScaledCap (2 * talK p.1.1.1) p.1.1.2 (talA p.1.1.1) p.1.2 p.2)
      (encProd (encProd (encProd encUnary (encList encMinNnfEntry))
        (encList (encProd encNat encBool))) (encList encNnfToks))
      encNat := by
  let encEnv := encProd (encProd encUnary (encList encMinNnfEntry))
    (encList (encProd encNat encBool))
  have hmap := mapWith pt_compExpScaledCap_talK
    (fst encEnv (encList encNnfToks)) (snd encEnv (encList encNnfToks))
  exact (binary_sum.comp hmap).of_enc_eq fun _ => rfl

private theorem pt_binomRowStep :
    ComputableInPolyTime (fun p : ℕ × List ℕ => binomRowStep p.1 p.2)
      (encProd encUnary (encList encNat)) (encList encNat) := by
  unfold binomRowStep
  let encP := encProd encUnary (encList encNat)
  have hlen : ComputableInPolyTime (fun p : ℕ × List ℕ => p.2.length + 1) encP encUnary :=
    unary_add.comp (((length encNat).comp (snd _ _)).prod (const 1))
  refine mapWithInput (range.comp hlen) ?_
  let encQ := encProd encP encUnary
  have hget1 : ComputableInPolyTime (fun q : (ℕ × List ℕ) × ℕ => q.1.2.getD (q.2 - 1) 0)
      encQ encNat :=
    (listGetD 0).comp ((fst _ _).snd'.prod (unary_sub.comp ((snd _ _).prod (const 1))))
  have hget2 : ComputableInPolyTime (fun q : (ℕ × List ℕ) × ℕ => q.1.2.getD q.2 0)
      encQ encNat :=
    (listGetD 0).comp ((fst _ _).snd'.prod (snd _ _))
  have hcoef : ComputableInPolyTime (fun q : (ℕ × List ℕ) × ℕ => 2 ^ q.1.1 - 1)
      encQ encNat :=
    binary_sub' (binary_two_pow.comp (fst _ _).fst') (const 1)
  exact (binary_add' ((decide_eq' (snd _ _) (const 0)).ite (const 0) hget1)
    (binary_mul' hcoef hget2)).of_enc_eq fun q => by simp

@[fun_prop]
private theorem pt_binomRow :
    ComputableInPolyTime (fun p : ℕ × ℕ => binomRow p.1 p.2)
      (encProd encUnary encUnary) (encList encNat) := by
  unfold binomRow
  refine iterateWith (par := Prod.fst) (count := Prod.snd) (init := fun _ => [1])
    (step := binomRowStep) (fst _ _) (snd _ _) (const [1]) pt_binomRowStep
    (bound := fun p => let L := (encProd encUnary encUnary p).length
      (L + 1) * (2 * (L * L + 1) + 1))
    (by
      have hL : PolyBounded (fun p : ℕ × ℕ => (encProd encUnary encUnary p).length)
          (fun p => (encProd encUnary encUnary p).length) := .self
      exact (hL.add (.const 1)).mul
        (((PolyBounded.const 2).mul ((hL.mul hL).add (.const 1))).add (.const 1)))
    fun p i hi => ?_
  set L := (encProd encUnary encUnary p).length with hL_def
  have ha : p.1 ≤ L := by
    rw [hL_def]; simp only [length_encProd, encUnary_apply, List.length_replicate]; omega
  have hr : p.2 ≤ L := by
    rw [hL_def]; simp only [length_encProd, encUnary_apply, List.length_replicate]; omega
  change (encList encNat (binomRow p.1 i)).length ≤ _
  refine (length_encList_le encNat (binomRow p.1 i) (b := L * L + 1) fun x hx => ?_).trans
    (by rw [length_binomRow]; exact Nat.mul_le_mul_right _ (by omega))
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hx
  have hget : (binomRow p.1 i)[j] = i.choose j * (2 ^ p.1 - 1) ^ (i - j) := by
    have := getD_binomRow p.1 i j
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some] at this
    exact this
  rw [hget, encNat_apply, Nat.size_eq_bits_len]
  have hlt : i.choose j * (2 ^ p.1 - 1) ^ (i - j) < 2 ^ (L * L + 1) := by
    have hsum :
        ∑ k ∈ Finset.range (i + 1), i.choose k * (2 ^ p.1 - 1) ^ (i - k) = (2 ^ p.1) ^ i := by
      have hbin := add_pow 1 (2 ^ p.1 - 1) i
      have h1 : 1 + (2 ^ p.1 - 1) = 2 ^ p.1 := by have := Nat.one_le_two_pow (n := p.1); omega
      rw [h1] at hbin
      rw [hbin]
      refine Finset.sum_congr rfl fun k _ => by
        simp only [one_pow, one_mul, Nat.cast_id, Nat.mul_comm]
    have hle_sum : i.choose j * (2 ^ p.1 - 1) ^ (i - j) ≤ (2 ^ p.1) ^ i := by
      rw [← hsum]
      exact Finset.single_le_sum (f := fun k => i.choose k * (2 ^ p.1 - 1) ^ (i - k))
        (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.2 (by rw [length_binomRow] at hj; exact hj))
    refine lt_of_le_of_lt hle_sum ?_
    rw [← pow_mul]
    have hexp : p.1 * i < L * L + 1 := by nlinarith
    exact Nat.pow_lt_pow_right (by decide) hexp
  exact Nat.size_le.2 hlt

@[fun_prop]
private theorem pt_binomTailScaled :
    ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ => binomTailScaled p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2)
      (encProd (encProd (encProd encUnary encUnary) (encProd encUnary encUnary)) encUnary)
      encNat := by
  unfold binomTailScaled
  let encP := encProd (encProd (encProd encUnary encUnary) (encProd encUnary encUnary)) encUnary
  have ha : ComputableInPolyTime (fun p : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ => p.1.1.1) encP encUnary :=
    (fst _ _).fst'.fst'
  have hn' : ComputableInPolyTime (fun p : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ => p.1.1.2) encP encUnary :=
    (fst _ _).fst'.snd'
  have hc : ComputableInPolyTime (fun p : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ => p.1.2.1) encP encUnary :=
    (fst _ _).snd'.fst'
  have hr : ComputableInPolyTime (fun p : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ => p.1.2.2) encP encUnary :=
    (fst _ _).snd'.snd'
  have hm : ComputableInPolyTime (fun p : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ => p.2) encP encUnary :=
    snd _ _
  have hpow : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ => 2 ^ (p.1.1.1 * (p.1.1.2 - p.1.2.2))) encP encNat :=
    binary_two_pow.comp (unary_mul.comp (ha.prod (unary_sub.comp (hn'.prod hr))))
  have hrow : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ => (binomRow p.1.1.1 p.1.2.2).take (p.2 - p.1.2.1))
      encP (encList encNat) :=
    listTakeWithInput (pt_binomRow.comp (ha.prod hr)) (unary_sub.comp (hm.prod hc))
  exact binary_mul' hpow (binary_sum.comp hrow)

private abbrev ChoosePar :=
  (((ℕ × List MinNnfEntry) × (ℕ × ℕ × ℕ)) × List (List NnfTok))

private abbrev encChoosePar : ChoosePar ↪ List Bool :=
  encProd
    (encProd (encProd encUnary (encList encMinNnfEntry))
      (encProd encUnary (encProd encNat encUnary)))
    (encList encNnfToks)

private abbrev ChooseState := List (ℕ × Bool) × ℕ × ℕ

private abbrev encChooseState : ChooseState ↪ List Bool :=
  encProd (encList (encProd encNat encBool)) (encProd encUnary encUnary)

private theorem pt_condPotCap_talK :
    ComputableInPolyTime
      (fun p : ChoosePar × ChooseState =>
        condPotCap (2 * talK p.1.1.1.1) p.1.1.1.2 (talA p.1.1.1.1)
          p.1.1.2.1 p.1.1.2.2.1 p.1.1.2.2.2 p.1.2 p.2.1 p.2.2.1 p.2.2.2)
      (encProd encChoosePar encChooseState) encNat := by
  unfold condPotCap
  let encP := encProd encChoosePar encChooseState
  have hntab : ComputableInPolyTime (fun p : ChoosePar × ChooseState => p.1.1.1)
      encP (encProd encUnary (encList encMinNnfEntry)) :=
    (fst encChoosePar encChooseState).fst'.fst'
  have hn : ComputableInPolyTime (fun p : ChoosePar × ChooseState => p.1.1.1.1)
      encP encUnary := hntab.fst'
  have hn' : ComputableInPolyTime (fun p : ChoosePar × ChooseState => p.1.1.2.1)
      encP encUnary := (fst encChoosePar encChooseState).fst'.snd'.fst'
  have hBX : ComputableInPolyTime (fun p : ChoosePar × ChooseState => p.1.1.2.2.1)
      encP encNat := (fst encChoosePar encChooseState).fst'.snd'.snd'.fst'
  have hmLo : ComputableInPolyTime (fun p : ChoosePar × ChooseState => p.1.1.2.2.2)
      encP encUnary := (fst encChoosePar encChooseState).fst'.snd'.snd'.snd'
  have hcomps : ComputableInPolyTime (fun p : ChoosePar × ChooseState => p.1.2)
      encP (encList encNnfToks) := (fst encChoosePar encChooseState).snd'
  have hdec : ComputableInPolyTime (fun p : ChoosePar × ChooseState => p.2.1)
      encP (encList (encProd encNat encBool)) := (snd encChoosePar encChooseState).fst'
  have hc : ComputableInPolyTime (fun p : ChoosePar × ChooseState => p.2.2.1)
      encP encUnary := (snd encChoosePar encChooseState).snd'.fst'
  have hrem : ComputableInPolyTime (fun p : ChoosePar × ChooseState => p.2.2.2)
      encP encUnary := (snd encChoosePar encChooseState).snd'.snd'
  have ha := pt_talA.comp hn
  have htot := pt_totalExpScaledCap_talK.comp ((hntab.prod hdec).prod hcomps)
  have hde := binary_two_pow.comp (unary_mul.comp (ha.prod hn'))
  have hdx := binary_two_pow.comp (unary_mul.comp
    ((unary_add.comp (ha.prod (ComputableInPolyTime.const 1))).prod
      (unary_mul.comp ((ComputableInPolyTime.const 2).prod (pt_talK.comp hn)))))
  have hbx := binary_mul' (ComputableInPolyTime.const 2) hBX
  have hbt := pt_binomTailScaled.comp (((ha.prod hn').prod (hc.prod hrem)).prod hmLo)
  exact binary_add' (binary_mul' htot hde) (binary_mul' (binary_mul' hbx hdx) hbt)

private theorem pt_chooseFreeStepCap_talK :
    ComputableInPolyTime
      (fun p : (ChoosePar × ChooseState) × ℕ =>
        chooseFreeStepCap (2 * talK p.1.1.1.1.1) p.1.1.1.1.2 (talA p.1.1.1.1.1)
          p.1.1.1.2.1 p.1.1.1.2.2.1 p.1.1.1.2.2.2 p.1.1.2 p.1.2 p.2)
      (encProd (encProd encChoosePar encChooseState) encNat) encChooseState := by
  unfold chooseFreeStepCap
  let encP := encProd (encProd encChoosePar encChooseState) encNat
  have hpar : ComputableInPolyTime (fun p : (ChoosePar × ChooseState) × ℕ => p.1.1)
      encP encChoosePar := (fst (encProd encChoosePar encChooseState) encNat).fst'
  have hst : ComputableInPolyTime (fun p : (ChoosePar × ChooseState) × ℕ => p.1.2)
      encP encChooseState := (fst (encProd encChoosePar encChooseState) encNat).snd'
  have hdec : ComputableInPolyTime (fun p : (ChoosePar × ChooseState) × ℕ => p.1.2.1)
      encP (encList (encProd encNat encBool)) := hst.fst'
  have hc : ComputableInPolyTime (fun p : (ChoosePar × ChooseState) × ℕ => p.1.2.2.1)
      encP encUnary := hst.snd'.fst'
  have hrem : ComputableInPolyTime (fun p : (ChoosePar × ChooseState) × ℕ => p.1.2.2.2)
      encP encUnary := hst.snd'.snd'
  have hu : ComputableInPolyTime (fun p : (ChoosePar × ChooseState) × ℕ => p.2)
      encP encNat := snd (encProd encChoosePar encChooseState) encNat
  have hrem' := unary_sub.comp (hrem.prod (ComputableInPolyTime.const 1))
  have hstIn : ComputableInPolyTime
      (fun p : (ChoosePar × ChooseState) × ℕ =>
        ((p.2, true) :: p.1.2.1, p.1.2.2.1 + 1, p.1.2.2.2 - 1))
      encP encChooseState :=
    ((hu.prod (ComputableInPolyTime.const true)).cons' hdec).prod
      ((unary_add.comp (hc.prod (ComputableInPolyTime.const 1))).prod hrem')
  have hstOut : ComputableInPolyTime
      (fun p : (ChoosePar × ChooseState) × ℕ =>
        ((p.2, false) :: p.1.2.1, p.1.2.2.1, p.1.2.2.2 - 1))
      encP encChooseState :=
    ((hu.prod (ComputableInPolyTime.const false)).cons' hdec).prod (hc.prod hrem')
  have hpIn := pt_condPotCap_talK.comp (hpar.prod hstIn)
  have hpOut := pt_condPotCap_talK.comp (hpar.prod hstOut)
  exact ((binary_le' hpIn hpOut).ite hstIn hstOut).of_enc_eq fun p => by simp

private theorem pt_chooseFreeSetCap_talK :
    ComputableInPolyTime
      (fun p : ((ℕ × List MinNnfEntry) × (ℕ × ℕ)) × (List ℕ × List (List NnfTok)) =>
        chooseFreeSetCap (2 * talK p.1.1.1) p.1.1.2 (talA p.1.1.1) p.1.2.1 p.1.2.2 p.2.1 p.2.2)
      (encProd (encProd (encProd encUnary (encList encMinNnfEntry)) (encProd encNat encUnary))
        (encProd (encList encNat) (encList encNnfToks)))
      (encProd (encList encNat) (encList encNat)) := by
  unfold chooseFreeSetCap
  let encLhs := encProd (encProd encUnary (encList encMinNnfEntry)) (encProd encNat encUnary)
  let encRhs := encProd (encList encNat) (encList encNnfToks)
  let encP := encProd encLhs encRhs
  have hvL : ComputableInPolyTime
      (fun p : ((ℕ × List MinNnfEntry) × (ℕ × ℕ)) × (List ℕ × List (List NnfTok)) => p.2.1)
      encP (encList encNat) := (snd encLhs encRhs).fst'
  have hvL_len_fn : ComputableInPolyTime
      (fun p : ((ℕ × List MinNnfEntry) × (ℕ × ℕ)) × (List ℕ × List (List NnfTok)) => p.2.1.length)
      encP encUnary := (length encNat).comp hvL
  let parFn : ((ℕ × List MinNnfEntry) × (ℕ × ℕ)) × (List ℕ × List (List NnfTok)) → ChoosePar :=
    fun p => ((p.1.1, (p.2.1.length, p.1.2.1, p.1.2.2)), p.2.2)
  have hpar : ComputableInPolyTime parFn encP encChoosePar :=
    (((fst encLhs encRhs).fst'.prod
      (hvL_len_fn.prod ((fst encLhs encRhs).snd'.fst'.prod (fst encLhs encRhs).snd'.snd'))).prod
      (snd encLhs encRhs).snd')
  have hinit_st : ComputableInPolyTime
      (fun p : ((ℕ × List MinNnfEntry) × (ℕ × ℕ)) × (List ℕ × List (List NnfTok)) =>
        (([], 0, p.2.1.length) : ChooseState))
      encP encChooseState :=
    (ComputableInPolyTime.const []).prod ((ComputableInPolyTime.const 0).prod hvL_len_fn)
  let stepFn : ChoosePar → ChooseState → ℕ → ChooseState := fun par st u =>
    chooseFreeStepCap (2 * talK par.1.1.1) par.1.1.2 (talA par.1.1.1)
      par.1.2.1 par.1.2.2.1 par.1.2.2.2 par.2 st u
  have hfold : ComputableInPolyTime
      (fun p : ((ℕ × List MinNnfEntry) × (ℕ × ℕ)) × (List ℕ × List (List NnfTok)) =>
        p.2.1.foldl (stepFn (parFn p)) ([], 0, p.2.1.length))
      encP encChooseState := by
    refine foldlWith (encIn := encP) (encA := encNat) (encB := encChooseState)
      (encL := encList encNat) (encP := encChoosePar)
      (par := parFn) (list := fun p => p.2.1) (init := fun p => ([], 0, p.2.1.length))
      (step := stepFn) hpar hvL hinit_st pt_chooseFreeStepCap_talK
      (B := fun p => let L := (encP p).length
        3 * (L * (2 * (2 * L + 2) + 1)) + 3 * L + 5)
      (PolyBounded.of_polynomiallyBounded (fun p => (encP p).length)
        (bound := fun L => 3 * (L * (2 * (2 * L + 2) + 1)) + 3 * L + 5) (by fun_prop))
      fun p i _ => ?_
    set L := (encProd (encProd (encProd encUnary (encList encMinNnfEntry))
      (encProd encNat encUnary)) (encProd (encList encNat) (encList encNnfToks)) p).length
      with hL_def
    have hvL_le : (encList encNat p.2.1).length ≤ L := by
      rw [hL_def]; simp only [length_encProd]; omega
    have hvL_len : p.2.1.length ≤ L :=
      (SizedListEncoding.length_le (encA := encNat) (encL := encList encNat) p.2.1).trans hvL_le
    have hstep_inv : ∀ (ls : List ℕ) (st : ChooseState),
        (∀ u ∈ ls, u ∈ p.2.1) →
        st.1.length + ls.length ≤ p.2.1.length →
        (∀ q ∈ st.1, q.1 ∈ p.2.1) → st.2.1 + ls.length ≤ p.2.1.length → st.2.2 ≤ p.2.1.length →
        let r := ls.foldl (chooseFreeStepCap (2 * talK p.1.1.1) p.1.1.2 (talA p.1.1.1)
          p.2.1.length p.1.2.1 p.1.2.2 p.2.2) st
        r.1.length ≤ p.2.1.length ∧ (∀ q ∈ r.1, q.1 ∈ p.2.1) ∧
        r.2.1 ≤ p.2.1.length ∧ r.2.2 ≤ p.2.1.length := by
      intro ls
      induction ls with
      | nil =>
        intro st _ h1 h2 h3 h4
        simp only [List.length_nil, Nat.add_zero] at h1 h3
        exact ⟨h1, h2, h3, h4⟩
      | cons u ls ih =>
        intro st hls h1 h2 h3 h4
        rcases st with ⟨dec, c, rem⟩
        dsimp only at h1 h2 h3 h4
        simp only [List.length_cons] at h1 h3
        apply ih _ (fun x hx => hls x (List.mem_cons_of_mem _ hx))
        · unfold chooseFreeStepCap; dsimp only; split_ifs <;> simp <;> omega
        · intro q hq; unfold chooseFreeStepCap at hq; dsimp only at hq
          split_ifs at hq <;> rcases List.mem_cons.1 hq with rfl | hq'
          · exact hls u (List.mem_cons_self ..)
          · exact h2 q hq'
          · exact hls u (List.mem_cons_self ..)
          · exact h2 q hq'
        · unfold chooseFreeStepCap; dsimp only; split_ifs <;> simp <;> omega
        · unfold chooseFreeStepCap; dsimp only; split_ifs <;> simp <;> omega
    have hti : (p.2.1.take i).length ≤ p.2.1.length := by simp
    obtain ⟨h1, h2, h3, h4⟩ := hstep_inv (p.2.1.take i) ([], 0, p.2.1.length)
      (fun u hu => List.mem_of_mem_take hu) (by simp) (fun _ h => by simp at h) (by simp) le_rfl
    set st := (p.2.1.take i).foldl (chooseFreeStepCap (2 * talK p.1.1.1) p.1.1.2 (talA p.1.1.1)
      p.2.1.length p.1.2.1 p.1.2.2 p.2.2) ([], 0, p.2.1.length)
    have hdec_len : (encList (encProd encNat encBool) st.1).length ≤
        L * (2 * (2 * L + 2) + 1) := by
      refine (length_encList_le (encProd encNat encBool) st.1 (b := 2 * L + 2) fun q hq => ?_).trans
        (Nat.mul_le_mul_right _ (h1.trans hvL_len))
      have hq1 : (encNat q.1).length ≤ L :=
        (SizedListEncoding.length_elem_le (encA := encNat) (encL := encList encNat) p.2.1 q.1
          (h2 q hq)).trans hvL_le
      simp only [length_encProd, encBool_apply, List.length_singleton]; omega
    change (encProd (encList (encProd encNat encBool)) (encProd encUnary encUnary) st).length ≤ _
    simp only [length_encProd, encUnary_apply, List.length_replicate]
    omega
  have hrawJ : ComputableInPolyTime
      (fun p : ((ℕ × List MinNnfEntry) × (ℕ × ℕ)) × (List ℕ × List (List NnfTok)) =>
        let res := p.2.1.foldl (chooseFreeStepCap (2 * talK p.1.1.1) p.1.1.2 (talA p.1.1.1)
          p.2.1.length p.1.2.1 p.1.2.2 p.2.2) ([], 0, p.2.1.length)
        p.2.1.filter fun u =>
          match res.1.find? fun q => decide (q.1 = u) with
          | some (_, true) => true
          | _ => false)
      encP (encList encNat) := by
    have htest : ComputableInPolyTime
        (fun q : List (ℕ × Bool) × ℕ =>
          let o := q.1.find? fun r => decide (r.1 = q.2)
          o.isSome && (o.getD (0, false)).2)
        (encProd (encList (encProd encNat encBool)) encNat) encBool := by
      let encQ := encProd (encList (encProd encNat encBool)) encNat
      have ho : ComputableInPolyTime
          (fun q : List (ℕ × Bool) × ℕ => q.1.find? fun r => decide (r.1 = q.2))
          encQ (encOption (encProd encNat encBool)) :=
        findWithInput (encIn := encQ) (encA := encProd encNat encBool)
          (fst (encList (encProd encNat encBool)) encNat)
          (decide_eq' (snd encQ (encProd encNat encBool)).fst'
            ((fst encQ (encProd encNat encBool)).snd'))
      exact bool_and' (optionIsSome ho)
        (optionGetDWithInput ho (ComputableInPolyTime.const (0, false))).snd'
    have hfilt := filterWith htest hfold.fst' hvL
    exact hfilt.of_enc_eq fun p => congrArg (encList encNat) (List.filter_congr fun u _ => by
      set dec0 := (p.2.1.foldl (chooseFreeStepCap (2 * talK p.1.1.1) p.1.1.2 (talA p.1.1.1)
        p.2.1.length p.1.2.1 p.1.2.2 p.2.2) ([], 0, p.2.1.length)).1
      cases dec0.find? (fun q => decide (q.1 = u)) with
      | none => rfl
      | some q => rcases q with ⟨_, b⟩; cases b <;> rfl)
  have hJ : ComputableInPolyTime
      (fun p : ((ℕ × List MinNnfEntry) × (ℕ × ℕ)) × (List ℕ × List (List NnfTok)) =>
        (let res := p.2.1.foldl (chooseFreeStepCap (2 * talK p.1.1.1) p.1.1.2 (talA p.1.1.1)
          p.2.1.length p.1.2.1 p.1.2.2 p.2.2) ([], 0, p.2.1.length)
        p.2.1.filter fun u =>
          match res.1.find? fun q => decide (q.1 = u) with
          | some (_, true) => true
          | _ => false).take p.1.2.2)
      encP (encList encNat) := listTakeWithInput hrawJ (fst encLhs encRhs).snd'.snd'
  have hfix : ComputableInPolyTime
      (fun p : ((ℕ × List MinNnfEntry) × (ℕ × ℕ)) × (List ℕ × List (List NnfTok)) =>
        let J := (let res := p.2.1.foldl (chooseFreeStepCap (2 * talK p.1.1.1) p.1.1.2
            (talA p.1.1.1) p.2.1.length p.1.2.1 p.1.2.2 p.2.2) ([], 0, p.2.1.length)
          p.2.1.filter fun u =>
            match res.1.find? fun q => decide (q.1 = u) with
            | some (_, true) => true
            | _ => false).take p.1.2.2
        p.2.1.filter fun u => !(J.contains u))
      encP (encList encNat) := by
    have heq_cont : ∀ (J : List ℕ) (u : ℕ),
        (!(J.contains u)) = (!(J.any fun v => decide (v = u))) :=
      fun J u => by
        congr 1
        induction J with
        | nil => rfl
        | cons x xs ih =>
          simp only [List.contains_cons, List.any_cons, ih]
          by_cases h : x = u
          · subst h; simp
          · simp [h, show u ≠ x from Ne.symm h]
    have hnotMem : ComputableInPolyTime
        (fun q : List ℕ × ℕ => !(q.1.any fun v => decide (v = q.2)))
        (encProd (encList encNat) encNat) encBool :=
      bool_not.comp (anyWithInput (encIn := encProd (encList encNat) encNat) (encA := encNat)
        (fst (encList encNat) encNat)
        (decide_eq' (snd (encProd (encList encNat) encNat) encNat)
          ((fst (encProd (encList encNat) encNat) encNat).snd')))
    exact (filterWith hnotMem hJ hvL).of_enc_eq fun p =>
      congrArg (encList encNat) (List.filter_congr fun u _ => heq_cont _ u)
  exact hJ.prod hfix

/-! ### Streaming `MultiTapeTM` complexity certificates (`ComputableInO`) -/

private theorem list_filter_eq_flatMap_ite {α : Type*} (p : α → Bool) (l : List α) :
    l.filter p = l.flatMap (fun a => if p a then [a] else []) := by
  induction l with
  | nil => rfl
  | cons a xs ih => simp only [List.filter_cons, List.flatMap_cons, ih]; cases p a <;> rfl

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
    exact Nat.add_le_add
      ((length_encList_le encA _ (b := Bnd p) hm).trans (Nat.mul_le_mul_right _ hl))
      (Nat.mul_le_mul (Nat.add_le_add_right hl 1)
        (Nat.pow_le_pow_left (Nat.add_le_add_right (listMax_le hm) 1) dp))
  exact ComputableInO.iterate hcnt hinit hpass hstep_le hstep_le fun p k hk => by
    obtain ⟨hl, hm⟩ := hinv p k hk
    exact (length_encList_le encA _ (b := Bnd p) hm).trans (Nat.mul_le_mul_right _ hl)

private theorem quad_poly_bound (c d S : ℕ) :
    16 * (c * (5 * (S + 1)) ^ d + 12) ^ 2 ≤
      16 * (c + 12) ^ 2 * 5 ^ (2 * d) * (S + 1) ^ (2 * d) ∧
    16 * (c * (5 * (S + 1)) ^ d + 12) ^ 2 + S + 1 ≤
      (16 * (c + 13) ^ 2 * 5 ^ (2 * d) + 10) * (S + 1) ^ (2 * d + 1) := by
  have hpos : 1 ≤ 5 ^ d * (S + 1) ^ d :=
    Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.one_le_pow _ _ (Nat.succ_pos _))
  have hadd : c * (5 * (S + 1)) ^ d + 12 ≤ (c + 12) * 5 ^ d * (S + 1) ^ d := by
    rw [Nat.mul_pow]
    calc c * (5 ^ d * (S + 1) ^ d) + 12
        ≤ c * (5 ^ d * (S + 1) ^ d) + 12 * (5 ^ d * (S + 1) ^ d) := by nlinarith
      _ = (c + 12) * 5 ^ d * (S + 1) ^ d := by ring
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

private theorem poly_ws_pow {C S D E D' W N M e : ℕ} (hC : 1 ≤ C) (hN : N ≤ W) (he : e ≤ E)
    (hD : D * E + 1 ≤ D') (hM : M ≤ C * (S + 1) ^ D) :
    (S + 1) * ((N + 1) * M ^ e) ≤ C ^ E * ((W + 1) * (S + 1) ^ D') := by
  have h1 : M ^ e ≤ C ^ E * (S + 1) ^ (D * E) := by
    have ha := Nat.pow_le_pow_left hM e
    rw [Nat.mul_pow, ← pow_mul] at ha
    exact ha.trans (Nat.mul_le_mul (Nat.pow_le_pow_right hC he)
      (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.mul_le_mul_left D he)))
  have hre : ∀ a b c d : ℕ, a * (b * (c * d)) = c * (b * (d * a)) := fun _ _ _ _ => by ring
  calc (S + 1) * ((N + 1) * M ^ e)
      ≤ (S + 1) * ((W + 1) * (C ^ E * (S + 1) ^ (D * E))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.add_le_add_right hN 1) h1)
    _ = C ^ E * ((W + 1) * (S + 1) ^ (D * E + 1)) := by rw [pow_succ, hre]
    _ ≤ C ^ E * ((W + 1) * (S + 1) ^ D') :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) hD))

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
        2 * (branchWeightedPass^[k] L).length := by
      change (List.flatMap branchWeightedStep (branchWeightedPass^[k] L)).length ≤ _
      rw [List.length_flatMap]
      have hle := List.sum_le_length_nsmul
        ((branchWeightedPass^[k] L).map fun p => (branchWeightedStep p).length) 2 fun x hx => by
          obtain ⟨q, _, rfl⟩ := List.mem_map.1 hx; exact (branchWeightedStep_bounds q).1
      simp only [List.length_map, smul_eq_mul] at hle; omega
    refine ⟨hlen'.trans (by rw [pow_succ]; nlinarith), fun q hq => ?_⟩
    obtain ⟨r, hr, hqr⟩ := List.mem_flatMap.1 hq
    obtain ⟨h1, h2, h3, h4, h5⟩ := hall r hr
    obtain ⟨b1, b2, b3, _, b5⟩ := (branchWeightedStep_bounds r).2 q hqr
    have hb_tok : ∀ t ∈ q.toks, (encNnfTok t).length ≤ max 11 B := by
      cases hvs : r.vars with
      | nil => simp only [branchWeightedStep, hvs, List.mem_singleton] at hqr; subst hqr; exact h4
      | cons v vs =>
        simp only [branchWeightedStep, hvs, List.mem_cons, List.not_mem_nil, or_false] at hqr
        have hsub : ∀ b : Bool, ∀ t ∈ restrictNnfToks [(v, b)] r.toks,
            (encNnfTok t).length ≤ max 11 B := fun b =>
          mem_simplifyNnfToks_enc_le_of_eleven _ (le_max_left _ _) fun t ht => by
            obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.1 ht
            have h0 := h4 t₀ ht₀
            unfold substTok
            by_cases htag : (t₀.tag = 0 || t₀.tag = 1) = true
            · simp only [htag, ↓reduceIte]
              cases ([(v, b)].find? fun q => decide (q.1 = t₀.varIdx)) with
              | none => exact h0
              | some q =>
                by_cases hb : (q.2 == decide (t₀.tag = 1)) = true <;>
                  simp only [hb, ↓reduceIte, Bool.false_eq_true, length_encNnfTok,
                    Nat.size_zero] <;> omega
            · simp only [htag, Bool.false_eq_true, ↓reduceIte]; exact h0
        rcases hqr with rfl | rfl
        · exact hsub false
        · exact hsub true
    exact ⟨b1.trans h1, fun u hu => h2 u (b2 u hu), b3.trans (by omega), hb_tok, b5 ▸ h5⟩

private theorem length_encList_map_some {α : Type} (encA : α ↪ List Bool) (L : List α) :
    (encList (encOption encA) (L.map some)).length ≤ 3 * (encList encA L).length := by
  induction L with
  | nil => simp [encList_nil]
  | cons a xs ih =>
    simp only [List.map_cons, encList_cons, List.length_append, length_delimit, encOption_some,
      List.length_cons]; omega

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

private theorem computableInO_streamSum :
    ∃ d, ComputableInO List.sum (encList encNat) encNat
      (fun L => (encList encNat L).length +
        (L.length + 1) * (L.length.size + listMax (fun x => (encNat x).length) L + 1) ^ d)
      (fun L => (encList encNat L).length +
        (L.length + 1) * (L.length.size + listMax (fun x => (encNat x).length) L + 1) ^ d) := by
  have hnext : ComputableInPolyTime streamSumNext (encProd encNat (encOption encNat)) encNat := by
    refine (optionElimWithInput (body := fun (p : ℕ × Option ℕ) (x : ℕ) => p.1 + x)
      (snd encNat (encOption encNat)) (fst encNat (encOption encNat))
      (binary_add' (fst _ _).fst' (snd _ _))).of_enc_eq fun ⟨a, o⟩ => ?_
    cases o <;> simp [streamSumNext]
  have hemit : ComputableInPolyTime streamSumEmit (encProd encNat (encOption encNat))
      (encList encNat) := by
    refine (optionElimWithInput (body := fun (_ : ℕ × Option ℕ) (_ : ℕ) => ([] : List ℕ))
      (snd encNat (encOption encNat))
      ((fst encNat (encOption encNat)).cons' (ComputableInPolyTime.const []))
      (ComputableInPolyTime.const [])).of_enc_eq fun ⟨a, o⟩ => ?_
    cases o <;> simp [streamSumEmit]
  let encSumIn : List ℕ ↪ List Bool :=
    ⟨fun L => encStateStream encNat (encOption encNat) (0, L.map some ++ [none]), by
      intro L₁ L₂ h
      have h1 := (encStateStream encNat (encOption encNat)).injective h
      have h2 := congrArg Prod.snd h1
      exact List.map_injective_iff.2 (Option.some_injective ℕ) (List.append_inj_left' h2 rfl)⟩
  have hsum_size : ∀ L : List ℕ, (encNat L.sum).length ≤
      listMax (fun x => (encNat x).length) L + L.length.size := fun L => by
    rw [encNat_apply, Nat.size_eq_bits_len]
    exact Nat.size_sum_le fun x hx => by
      have h1 := le_listMax (f := fun x => (encNat x).length) hx
      rwa [encNat_apply, Nat.size_eq_bits_len] at h1
  let lMax : List ℕ → ℕ := fun L => L.length.size + listMax (fun x => (encNat x).length) L + 4
  have hS : ∀ L j, j ≤ (L.map some ++ [none]).length →
      (encNat (streamState 0 streamSumNext (L.map some ++ [none]) j)).length ≤ lMax L := by
    intro L j hj
    have hval : streamState 0 streamSumNext (L.map some ++ [none]) j = (L.take j).sum := by
      by_cases hjl : j ≤ L.length
      · have ht : (L.map some ++ [none]).take j = (L.map some).take j :=
          List.take_append_of_le_length (by simp [hjl])
        unfold streamState
        rw [ht]
        have := streamState_streamSumNext_some L 0 j
        simpa [streamState] using this
      · have hj_eq : j = L.length + 1 := by simp at hj; omega
        subst hj_eq
        have ht : (L.map some ++ [none]).take (L.length + 1) = L.map some ++ [none] :=
          List.take_of_length_le (by simp)
        unfold streamState
        rw [ht, List.foldl_append]
        have h1 := streamState_streamSumNext_some L 0 L.length
        unfold streamState at h1
        rw [List.take_of_length_le (by simp), List.take_length, Nat.zero_add] at h1
        rw [h1, List.foldl_cons, List.foldl_nil, streamSumNext, List.take_of_length_le (by omega)]
    rw [hval]
    have hle : (L.take j).sum ≤ L.sum := by
      have hsplit : L = L.take j ++ L.drop j := (List.take_append_drop j L).symm
      conv_rhs => rw [hsplit, List.sum_append]
      exact Nat.le_add_right _ _
    exact (length_encNat_mono hle).trans ((hsum_size L).trans (by dsimp [lMax]; omega))
  have hA : ∀ L j (hj : j < (L.map some ++ [none]).length),
      (encOption encNat (L.map some ++ [none])[j]).length ≤ lMax L := by
    intro L j hj
    by_cases hjl : j < L.length
    · rw [List.getElem_append_left (by simp [hjl]), List.getElem_map, encOption_some,
        List.length_cons]
      have h1 := le_listMax (f := fun x => (encNat x).length) (List.getElem_mem hjl)
      dsimp only [lMax]; omega
    · have hj_eq : j = L.length := by simp at hj; omega
      subst hj_eq
      rw [List.getElem_append_right (by simp)]
      simp only [List.length_map, Nat.sub_self, List.getElem_cons_zero, encOption_none,
        List.length_nil]
      exact Nat.zero_le _
  obtain ⟨df, hfold⟩ := ComputableInO.streamFold
    (encA := encOption encNat) (encS := encNat) (encB := encNat) (encIn := encSumIn)
    (init := fun _ : List ℕ => (0 : ℕ)) (elems := fun L : List ℕ => L.map some ++ [none])
    (fun _ => rfl) hnext hemit (g := fun L => [L.sum]) streamEmit_streamSum_eq
    (lMax := lMax) (B := lMax) 1
    (fun L j hj => (hS L j hj).trans (by omega))
    (fun L j hj => (hA L j hj).trans (by omega))
    ⟨4, fun L => by
      simp only [encList_cons, encList_nil, List.append_nil, length_delimit]
      have h1 := hsum_size L
      dsimp only [lMax]; omega⟩
  obtain ⟨dm, happ⟩ := computableInO_mapSome_append_none encNat
  have hprep : ComputableInO (id : List ℕ → List ℕ) (encList encNat) encSumIn
      (fun L => (encList encNat L).length +
        (L.length + 1) * (listMax (fun x => (encNat x).length) L + 1) ^ dm)
      (fun L => (encList encNat L).length +
        (L.length + 1) * (listMax (fun x => (encNat x).length) L + 1) ^ dm) :=
    ((computableInO_pair_const_id (encA := encOption encNat) (encS := encNat) (0 : ℕ)).comp_linear
      happ).of_enc_eq fun _ => rfl
  have hhead : ComputableInO (fun l : List ℕ => l.headD 0) (encList encNat) encNat
      (fun l => (encList encNat l).length) (fun l => (encList encNat l).length) :=
    (ListEncoding.headD (enc₁ := encNat) (enc := encList encNat) 0).inO_one
  have hcomb := hhead.comp_linear (hfold.comp hprep)
  let D := max (max df dm) 1
  have hencSum : ∀ L : List ℕ,
      (encSumIn L).length ≤ 6 * (encList encNat L).length + 6 := fun L => by
    have hmap_len := length_encList_map_some encNat L
    change (encProd encNat (encList (encOption encNat)) (0, L.map some ++ [none])).length ≤ _
    simp only [length_encProd, encList_append, List.length_append, encNat_apply, Nat.zero_bits,
      List.length_nil, encList_cons, encList_nil, length_delimit, encOption_none]
    omega
  refine ⟨D, (hcomb.of_enc_eq fun L => by simp).weaken
    ⟨20 * 5 ^ D, fun L => ?_⟩ ⟨20 * 5 ^ D, fun L => ?_⟩⟩
  · dsimp only [Function.comp_apply, id_eq, lMax]
    set S := L.length.size + listMax (fun x => (encNat x).length) L
    have hdfD : df ≤ D := (le_max_left df dm).trans (le_max_left _ 1)
    have h1 : (listMax (fun x => (encNat x).length) L + 1) ^ dm ≤ (S + 1) ^ D :=
      (Nat.pow_le_pow_left (by omega) dm).trans
        (Nat.pow_le_pow_right (Nat.succ_pos _) ((le_max_right df dm).trans (le_max_left _ 1)))
    have h2 : (S + 4 + 1) ^ df ≤ 5 ^ D * (S + 1) ^ D :=
      (pow_shift_le (x := S) (k := 5) (d := df) (D := D) (by decide) hdfD).trans
        (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hdfD))
    have h3 : (L.length + 1 + 1) ≤ 2 * (L.length + 1) := by omega
    have h4 := hencSum L
    have hmul1 := Nat.mul_le_mul_left (L.length + 1) h1
    have hmul2 : ((L.map some ++ [none]).length + 1) * (S + 4 + 1) ^ df ≤
        2 * 5 ^ D * ((L.length + 1) * (S + 1) ^ D) := by
      simp only [List.length_append, List.length_map, List.length_singleton]
      calc (L.length + 1 + 1) * (S + 4 + 1) ^ df
          ≤ (2 * (L.length + 1)) * (5 ^ D * (S + 1) ^ D) := Nat.mul_le_mul h3 h2
        _ = 2 * 5 ^ D * ((L.length + 1) * (S + 1) ^ D) := by ring
    have h5p : 1 ≤ 5 ^ D := Nat.one_le_pow _ _ (by decide)
    have hL1 : 1 ≤ L.length + 1 := Nat.succ_pos _
    have hSD : 1 ≤ (S + 1) ^ D := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have h1_prod : 1 ≤ (L.length + 1) * (S + 1) ^ D := Nat.mul_pos hL1 hSD
    nlinarith
  · dsimp only [Function.comp_apply, id_eq, lMax]
    set S := L.length.size + listMax (fun x => (encNat x).length) L
    have hdfD : df ≤ D := (le_max_left df dm).trans (le_max_left _ 1)
    have h1 : (listMax (fun x => (encNat x).length) L + 1) ^ dm ≤ (S + 1) ^ D :=
      (Nat.pow_le_pow_left (by omega) dm).trans
        (Nat.pow_le_pow_right (Nat.succ_pos _) ((le_max_right df dm).trans (le_max_left _ 1)))
    have h2 : (S + 4 + 1) ^ df ≤ 5 ^ D * (S + 1) ^ D :=
      (pow_shift_le (x := S) (k := 5) (d := df) (D := D) (by decide) hdfD).trans
        (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hdfD))
    have hS_le : S + 4 ≤ 5 ^ D * (S + 1) ^ D := by
      have hle1 : S + 4 ≤ (S + 5) ^ 1 := by simp only [pow_one]; omega
      have hle2 : (S + 5) ^ 1 ≤ (S + 5) ^ D :=
        Nat.pow_le_pow_right (by omega) (le_max_right _ 1)
      have hle3 : (S + 5) ^ D ≤ 5 ^ D * (S + 1) ^ D :=
        pow_shift_le (x := S) (k := 5) (d := D) (D := D) (by decide) le_rfl
      exact hle1.trans (hle2.trans hle3)
    have hmul1 := Nat.mul_le_mul_left (L.length + 1) h1
    have hmul2 : 5 ^ D * (S + 1) ^ D ≤ 5 ^ D * ((L.length + 1) * (S + 1) ^ D) :=
      Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
    have h5p : 1 ≤ 5 ^ D := Nat.one_le_pow _ _ (by decide)
    have hL1 : 1 ≤ L.length + 1 := Nat.succ_pos _
    have hSD : 1 ≤ (S + 1) ^ D := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have h1_prod : 1 ≤ (L.length + 1) * (S + 1) ^ D := Nat.mul_pos hL1 hSD
    nlinarith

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
  have hnext : ComputableInPolyTime dedupNext (encProd encSt (encOption encKT)) encSt := by
    let encP := encProd encSt (encOption encKT)
    have hbody1 : ComputableInPolyTime
        (fun r : (DedupSt × Option KeyTok) × KeyTok =>
          match r.1.1 with
          | none => some (r.2, 1)
          | some (kt0, c) => if r.2.1 = kt0.1 then some (kt0, c + 1) else some (r.2, 1))
        (encProd encP encKT) encSt := by
      let encQ := encProd encP encKT
      have hkt := snd encP encKT
      have hbody2 : ComputableInPolyTime
          (fun w : ((DedupSt × Option KeyTok) × KeyTok) × (KeyTok × ℕ) =>
            if decide (w.1.2.1 = w.2.1.1) then some (w.2.1, w.2.2 + 1) else some (w.1.2, 1))
          (encProd encQ (encProd encKT encNat)) encSt := by
        let encW := encProd encQ (encProd encKT encNat)
        have hcmp := decide_eq' ((snd encP encKT).comp (fst encQ (encProd encKT encNat))).fst'
          (snd encQ (encProd encKT encNat)).fst'.fst'
        have hinc := (optionSome (encProd encKT encNat)).comp
          ((snd encQ (encProd encKT encNat)).fst'.prod
            (binary_add' (snd encQ (encProd encKT encNat)).snd' (ComputableInPolyTime.const 1)))
        have hnew := (optionSome (encProd encKT encNat)).comp
          (((snd encP encKT).comp (fst encQ (encProd encKT encNat))).prod
            (ComputableInPolyTime.const 1))
        exact hcmp.ite hinc hnew
      refine (optionElimWithInput
        (body := fun (r : (DedupSt × Option KeyTok) × KeyTok) (s : KeyTok × ℕ) =>
          if decide (r.2.1 = s.1.1) then some (s.1, s.2 + 1) else some (r.2, 1))
        ((fst encP encKT).fst')
        ((optionSome (encProd encKT encNat)).comp (hkt.prod (ComputableInPolyTime.const 1)))
        hbody2).of_enc_eq fun ⟨⟨st, o⟩, kt⟩ => congrArg encSt ?_
      cases st with
      | none => simp
      | some q => rcases q with ⟨kt0, c⟩; simp [decide_eq_true_eq]
    refine (optionElimWithInput
      (body := fun (p : DedupSt × Option KeyTok) (kt : KeyTok) =>
        match p.1 with
        | none => some (kt, 1)
        | some (kt0, c) => if kt.1 = kt0.1 then some (kt0, c + 1) else some (kt, 1))
      (snd encSt (encOption encKT)) (ComputableInPolyTime.const none) hbody1).of_enc_eq
      fun ⟨st, o⟩ => by cases o <;> cases st <;> simp [dedupNext]
  have hemit : ComputableInPolyTime dedupEmit
      (encProd encSt (encOption encKT)) (encList encOut) := by
    let encP := encProd encSt (encOption encKT)
    have hnone : ComputableInPolyTime
        (fun p : DedupSt × Option KeyTok =>
          match p.1 with | none => ([] : List (List NnfTok × ℕ)) | some (kt0, c) => [(kt0.2, c)])
        encP (encList encOut) := by
      have hb : ComputableInPolyTime
          (fun w : (DedupSt × Option KeyTok) × (KeyTok × ℕ) => [(w.2.1.2, w.2.2)])
          (encProd encP (encProd encKT encNat)) (encList encOut) :=
        (((snd encP (encProd encKT encNat)).fst'.snd').prod
          (snd encP (encProd encKT encNat)).snd').cons' (ComputableInPolyTime.const [])
      refine (optionElimWithInput
        (body := fun (_ : DedupSt × Option KeyTok) (s : KeyTok × ℕ) => [(s.1.2, s.2)])
        (fst encSt (encOption encKT)) (ComputableInPolyTime.const []) hb).of_enc_eq
        fun ⟨st, o⟩ => ?_
      cases st with
      | none => simp
      | some q => rcases q with ⟨kt0, c⟩; simp
    have hsome : ComputableInPolyTime
        (fun r : (DedupSt × Option KeyTok) × KeyTok =>
          match r.1.1 with
          | none => ([] : List (List NnfTok × ℕ))
          | some (kt0, c) => if r.2.1 = kt0.1 then [] else [(kt0.2, c)])
        (encProd encP encKT) (encList encOut) := by
      let encQ := encProd encP encKT
      have hb2 : ComputableInPolyTime
          (fun w : ((DedupSt × Option KeyTok) × KeyTok) × (KeyTok × ℕ) =>
            if decide (w.1.2.1 = w.2.1.1) then ([] : List (List NnfTok × ℕ))
            else [(w.2.1.2, w.2.2)])
          (encProd encQ (encProd encKT encNat)) (encList encOut) := by
        have hcmp := decide_eq' ((snd encP encKT).comp (fst encQ (encProd encKT encNat))).fst'
          (snd encQ (encProd encKT encNat)).fst'.fst'
        have hem := (((snd encQ (encProd encKT encNat)).fst'.snd').prod
          (snd encQ (encProd encKT encNat)).snd').cons' (ComputableInPolyTime.const [])
        exact hcmp.ite (ComputableInPolyTime.const []) hem
      refine (optionElimWithInput
        (body := fun (r : (DedupSt × Option KeyTok) × KeyTok) (s : KeyTok × ℕ) =>
          if decide (r.2.1 = s.1.1) then [] else [(s.1.2, s.2)])
        ((fst encP encKT).fst') (ComputableInPolyTime.const []) hb2).of_enc_eq
        fun ⟨⟨st, o⟩, kt⟩ => ?_
      cases st with
      | none => simp
      | some q => rcases q with ⟨kt0, c⟩; simp
    refine (optionElimWithInput
      (body := fun (p : DedupSt × Option KeyTok) (kt : KeyTok) =>
        match p.1 with
        | none => []
        | some (kt0, c) => if kt.1 = kt0.1 then [] else [(kt0.2, c)])
      (snd encSt (encOption encKT)) hnone hsome).of_enc_eq fun ⟨st, o⟩ => by
      cases o <;> cases st <;> simp [dedupEmit]
  let encDedIn : List KeyTok ↪ List Bool :=
    ⟨fun L => encStateStream encSt (encOption encKT) (none, L.map some ++ [none]), by
      intro L₁ L₂ h
      have h1 := (encStateStream encSt (encOption encKT)).injective h
      have h2 := congrArg Prod.snd h1
      exact List.map_injective_iff.2 (Option.some_injective KeyTok) (List.append_inj_left' h2 rfl)⟩
  let lMax : List KeyTok → ℕ := fun L =>
    4 * (L.length.size + listMax (fun p => (encKT p).length) L) + 10
  have hst_inv : ∀ (L : List KeyTok) (xs : List (Option KeyTok)) (st : DedupSt),
      (∀ o ∈ xs, ∀ kt, o = some kt → kt ∈ L) →
      (∀ kt0 c, st = some (kt0, c) → kt0 ∈ L) →
      ∀ kt0 c, xs.foldl (fun s a => dedupNext (s, a)) st = some (kt0, c) →
        kt0 ∈ L ∧ c ≤ (match st with | none => 0 | some (_, c0) => c0) + xs.length := by
    intro L xs
    induction xs with
    | nil =>
      intro st _ hst kt0 c hEq
      simp only [List.foldl_nil] at hEq
      exact ⟨hst kt0 c hEq, by rw [hEq]; simp⟩
    | cons a xs ih =>
      intro st hxs hst kt0 c hEq
      have ha : ∀ kt, a = some kt → kt ∈ L := hxs a (List.mem_cons_self ..)
      have hxs' : ∀ o ∈ xs, ∀ kt, o = some kt → kt ∈ L := fun o ho =>
        hxs o (List.mem_cons_of_mem _ ho)
      cases a with
      | none =>
        rw [List.foldl_cons] at hEq
        obtain ⟨h1, h2⟩ := ih none hxs' (fun _ _ h => by cases h) kt0 c hEq
        exact ⟨h1, by simp only [List.length_cons] at h2 ⊢; omega⟩
      | some kt =>
        have hkt : kt ∈ L := ha kt rfl
        cases st with
        | none =>
          rw [List.foldl_cons] at hEq
          obtain ⟨h1, h2⟩ := ih (some (kt, 1)) hxs' (fun _ _ h => by cases h; exact hkt) kt0 c hEq
          exact ⟨h1, by simp only [List.length_cons] at h2 ⊢; omega⟩
        | some q =>
          rcases q with ⟨kt1, c1⟩
          have hkt1 := hst kt1 c1 rfl
          rw [List.foldl_cons] at hEq
          dsimp only [dedupNext] at hEq
          by_cases hk : kt.1 = kt1.1
          · simp only [hk, ↓reduceIte] at hEq
            obtain ⟨h1, h2⟩ := ih (some (kt1, c1 + 1)) hxs'
              (fun _ _ h => by cases h; exact hkt1) kt0 c hEq
            exact ⟨h1, by simp only [List.length_cons] at h2 ⊢; omega⟩
          · simp only [hk, ↓reduceIte] at hEq
            obtain ⟨h1, h2⟩ := ih (some (kt, 1)) hxs'
              (fun _ _ h => by cases h; exact hkt) kt0 c hEq
            exact ⟨h1, by simp only [List.length_cons] at h2 ⊢; omega⟩
  have hS : ∀ L j, j ≤ (L.map some ++ [none]).length →
      (encSt (streamState none dedupNext (L.map some ++ [none]) j)).length ≤ lMax L := by
    intro L j hj
    cases hst : streamState none dedupNext (L.map some ++ [none]) j with
    | none => simp [encSt, encOption_none]
    | some q =>
      rcases q with ⟨kt0, c⟩
      unfold streamState at hst
      have htake_mem : ∀ o ∈ (L.map some ++ [none]).take j, ∀ kt, o = some kt → kt ∈ L := by
        intro o ho kt rfl
        have hm := List.mem_of_mem_take ho
        rcases List.mem_append.1 hm with h1 | h2
        · obtain ⟨x, hx, heq⟩ := List.mem_map.1 h1
          cases heq; exact hx
        · simp at h2
      obtain ⟨hkt, hc⟩ := hst_inv L ((L.map some ++ [none]).take j) none htake_mem
        (fun _ _ h => by cases h) kt0 c hst
      have hkt_le : (encKT kt0).length ≤ listMax (fun p => (encKT p).length) L :=
        le_listMax (f := fun p => (encKT p).length) hkt
      have hc_le : c ≤ L.length + 1 := by
        have htl : ((L.map some ++ [none]).take j).length ≤ L.length + 1 := by
          simp only [List.length_take, List.length_append, List.length_map, List.length_singleton]
          omega
        simp only [Nat.zero_add] at hc; omega
      have hc_bits : (encNat c).length ≤ L.length.size + 1 := by
        have h1 : (encNat c).length ≤ (encNat (L.length + 1)).length := length_encNat_mono hc_le
        have h2 : (L.length + 1).size ≤ L.length.size + 1 := by
          refine Nat.size_le.2 ?_
          have := Nat.lt_size_self L.length
          rw [pow_succ]; omega
        rw [encNat_apply, encNat_apply, Nat.size_eq_bits_len, Nat.size_eq_bits_len] at h1
        rw [encNat_apply, Nat.size_eq_bits_len]
        exact h1.trans h2
      simp only [encSt, encOption_some, List.length_cons, length_encProd, lMax]
      omega
  have hA : ∀ L j (hj : j < (L.map some ++ [none]).length),
      (encOption encKT (L.map some ++ [none])[j]).length ≤ lMax L := by
    intro L j hj
    by_cases hjl : j < L.length
    · rw [List.getElem_append_left (by simp [hjl]), List.getElem_map, encOption_some,
        List.length_cons]
      have h1 := le_listMax (f := fun p => (encKT p).length) (List.getElem_mem hjl)
      dsimp only [lMax]; omega
    · have hj_eq : j = L.length := by simp at hj; omega
      subst hj_eq
      rw [List.getElem_append_right (by simp)]
      simp only [List.length_map, Nat.sub_self, List.getElem_cons_zero, encOption_none,
        List.length_nil]
      exact Nat.zero_le _
  have hout_len : ∀ L : List KeyTok,
      (encList encOut (dedupSorted L)).length ≤
        (L.length + 1) * (2 * lMax L + 1) := fun L => by
    have hlen : (dedupSorted L).length ≤ L.length + 1 := by
      have hrun_le : ∀ (st : DedupSt) (xs : List (Option KeyTok)),
          (dedupRun st xs).length ≤ (if st.isSome then 1 else 0) + xs.length := by
        intro st xs
        induction xs generalizing st with
        | nil => simp [dedupRun]
        | cons a xs ih =>
          simp only [dedupRun, List.length_append, List.length_cons]
          cases a with
          | none =>
            have h1 := ih none
            cases st with
            | none => simp [dedupEmit, dedupNext] at h1 ⊢; omega
            | some q => rcases q with ⟨kt0, c⟩; simp [dedupEmit, dedupNext] at h1 ⊢; omega
          | some kt =>
            cases st with
            | none =>
              have h1 := ih (some (kt, 1))
              simp [dedupEmit, dedupNext] at h1 ⊢; omega
            | some q =>
              rcases q with ⟨kt0, c⟩
              by_cases hk : kt.1 = kt0.1
              · have h1 := ih (some (kt0, c + 1))
                simp [dedupEmit, dedupNext, hk] at h1 ⊢; omega
              · have h1 := ih (some (kt, 1))
                simp [dedupEmit, dedupNext, hk] at h1 ⊢; omega
      have h1 := hrun_le none (L.map some ++ [none])
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Nat.zero_add,
        List.length_append, List.length_map, List.length_singleton] at h1
      exact h1
    refine (length_encList_le encOut (dedupSorted L) (b := lMax L) fun p hp => ?_).trans
      (Nat.mul_le_mul_right _ hlen)
    obtain ⟨hm, hc⟩ := dedupSorted_mem_and_cnt L p hp
    obtain ⟨kt, hkt, hkt2⟩ := List.mem_map.1 hm
    have hkt_le : (encKT kt).length ≤ listMax (fun q => (encKT q).length) L :=
      le_listMax (f := fun q => (encKT q).length) hkt
    have htok_le : (encNnfToks p.1).length ≤ (encKT kt).length := by
      rw [← hkt2]; simp only [encKT, length_encProd]; omega
    have hc_le : (encNat p.2).length ≤ L.length.size := by
      rw [encNat_apply, Nat.size_eq_bits_len]
      exact Nat.size_le_size hc
    simp only [encOut, length_encProd, lMax]; omega
  obtain ⟨df, hfold⟩ := ComputableInO.streamFold
    (encA := encOption encKT) (encS := encSt) (encB := encOut) (encIn := encDedIn)
    (init := fun _ : List KeyTok => (none : DedupSt))
    (elems := fun L : List KeyTok => L.map some ++ [none])
    (fun _ => rfl) hnext hemit (g := dedupSorted)
    (fun L => encList_dedupRun none (L.map some ++ [none]))
    (lMax := lMax) (B := fun L => (L.length + 1) * (2 * lMax L + 1)) 1
    (fun L j hj => (hS L j hj).trans (by omega))
    (fun L j hj => (hA L j hj).trans (by omega))
    ⟨1, fun L => (hout_len L).trans (by dsimp only; omega)⟩
  obtain ⟨dm, happ⟩ := computableInO_mapSome_append_none encKT
  have hprep : ComputableInO (id : List KeyTok → List KeyTok) (encList encKT) encDedIn
      (fun L => (encList encKT L).length +
        (L.length + 1) * (listMax (fun a => (encKT a).length) L + 1) ^ dm)
      (fun L => (encList encKT L).length +
        (L.length + 1) * (listMax (fun a => (encKT a).length) L + 1) ^ dm) :=
    ((computableInO_pair_const_id (encA := encOption encKT) (encS := encSt)
      (none : DedupSt)).comp_linear happ).of_enc_eq fun _ => rfl
  let D := max (max df dm) 1
  have hencDed : ∀ L : List KeyTok, (encDedIn L).length ≤ 6 * (encList encKT L).length + 6 := by
    intro L
    have hml := length_encList_map_some encKT L
    change (encProd encSt (encList (encOption encKT)) (none, L.map some ++ [none])).length ≤ _
    simp only [length_encProd, encList_append, List.length_append, encSt, encOption_none,
      List.length_nil, encList_cons, encList_nil, length_delimit]
    omega
  refine ⟨D, ((hfold.comp hprep).of_enc_eq fun _ => rfl).weaken
    ⟨20 * 16 ^ D, fun L => ?_⟩ ⟨20 * 16 ^ D, fun L => ?_⟩⟩
  all_goals
    dsimp only [Function.comp_apply, id_eq, lMax]
    set S := L.length.size + listMax (fun p => (encKT p).length) L
    have h1 : (listMax (fun a => (encKT a).length) L + 1) ^ dm ≤ (S + 1) ^ D :=
      (Nat.pow_le_pow_left (by omega) dm).trans
        (Nat.pow_le_pow_right (Nat.succ_pos _) ((le_max_right df dm).trans (le_max_left _ 1)))
    have h2 : (4 * S + 10 + 1) ^ df ≤ 16 ^ D * (S + 1) ^ D := by
      calc (4 * S + 10 + 1) ^ df ≤ (16 * (S + 1)) ^ df := Nat.pow_le_pow_left (by omega) df
        _ = 16 ^ df * (S + 1) ^ df := Nat.mul_pow _ _ _
        _ ≤ 16 ^ D * (S + 1) ^ D := Nat.mul_le_mul
            (Nat.pow_le_pow_right (by decide) ((le_max_left df dm).trans (le_max_left _ 1)))
            (Nat.pow_le_pow_right (Nat.succ_pos _) ((le_max_left df dm).trans (le_max_left _ 1)))
    have hm1 := Nat.mul_le_mul_left (L.length + 1) h1
    have h16 : 1 ≤ 16 ^ D := Nat.one_le_pow _ _ (by decide)
    have h1_prod : 1 ≤ (L.length + 1) * (S + 1) ^ D :=
      Nat.mul_pos (Nat.succ_pos _) (Nat.one_le_pow _ _ (Nat.succ_pos _))
  · have h3 : (L.map some ++ [none]).length + 1 ≤ 2 * (L.length + 1) := by
      simp only [List.length_append, List.length_map, List.length_singleton]; omega
    have h4 := hencDed L
    have hm2 : ((L.map some ++ [none]).length + 1) * (4 * S + 10 + 1) ^ df ≤
        2 * 16 ^ D * ((L.length + 1) * (S + 1) ^ D) := by
      calc _ ≤ (2 * (L.length + 1)) * (16 ^ D * (S + 1) ^ D) := Nat.mul_le_mul h3 h2
        _ = 2 * 16 ^ D * ((L.length + 1) * (S + 1) ^ D) := by ring
    nlinarith
  · have h3 : 2 * (4 * S + 10) + 1 ≤ 2 * 16 ^ D * (S + 1) ^ D := by
      have hb : 16 * (S + 1) ≤ 16 ^ D * (S + 1) ^ D := by
        simpa only [pow_one, Nat.mul_pow] using
          Nat.pow_le_pow_right (by omega : 0 < 16 * (S + 1)) (le_max_right _ 1 : 1 ≤ D)
      calc 2 * (4 * S + 10) + 1 ≤ 2 * (16 * (S + 1)) := by omega
        _ ≤ 2 * (16 ^ D * (S + 1) ^ D) := Nat.mul_le_mul_left 2 hb
        _ = 2 * 16 ^ D * (S + 1) ^ D := by ring
    have hm2 : 16 ^ D * (S + 1) ^ D ≤ 16 ^ D * ((L.length + 1) * (S + 1) ^ D) :=
      Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
    have hm3 : (L.length + 1) * (2 * (4 * S + 10) + 1) ≤
        2 * 16 ^ D * ((L.length + 1) * (S + 1) ^ D) := by
      calc _ ≤ (L.length + 1) * (2 * 16 ^ D * (S + 1) ^ D) := Nat.mul_le_mul_left _ h3
        _ = 2 * 16 ^ D * ((L.length + 1) * (S + 1) ^ D) := by ring
    nlinarith

private theorem pt_branchWeightedStep :
    ComputableInPolyTime branchWeightedStep encWeightedNode (encList encWeightedNode) := by
  have hvs : ComputableInPolyTime (fun p : WeightedNode => p.vars)
      encWeightedNode (encList encNat) := encWeightedNode_vars_polyTime id'
  have htoks : ComputableInPolyTime (fun p : WeightedNode => p.toks) encWeightedNode encNnfToks :=
    encWeightedNode_toks_polyTime id'
  have hw : ComputableInPolyTime (fun p : WeightedNode => p.weight) encWeightedNode encNat :=
    encWeightedNode_weight_polyTime id'
  have hemp : ComputableInPolyTime (fun p : WeightedNode => p.vars.isEmpty)
      encWeightedNode encBool := (listIsEmpty' encNat).comp hvs
  have hhd : ComputableInPolyTime (fun p : WeightedNode => p.vars.headD 0) encWeightedNode encNat :=
    listHeadDWithInput hvs (ComputableInPolyTime.const 0)
  have htl : ComputableInPolyTime (fun p : WeightedNode => p.vars.tail) encWeightedNode
      (encList encNat) := (listTail encNat).comp hvs
  have mkB (b : Bool) : ComputableInPolyTime
      (fun p : WeightedNode =>
        (⟨p.vars.tail, restrictNnfToks [(p.vars.headD 0, b)] p.toks, p.weight⟩ : WeightedNode))
      encWeightedNode encWeightedNode :=
    encWeightedNode_mk_polyTime htl (pt_restrictNnfToks.comp
      (((hhd.prod (ComputableInPolyTime.const b)).cons' (ComputableInPolyTime.const [])).prod
        htoks)) hw
  have hcons := hemp.ite (id'.cons' (ComputableInPolyTime.const []))
    ((mkB false).cons' ((mkB true).cons' (ComputableInPolyTime.const [])))
  exact hcons.of_enc_eq fun ⟨vs, toks, w⟩ => by cases vs <;> simp [branchWeightedStep]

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
  have hiter_enc : ∀ (p : ℕ × List WeightedNode) (k : ℕ), k ≤ p.1 →
      (branchWeightedPass^[k] p.2).length ≤ p.2.length * 2 ^ p.1 ∧
      ∀ q ∈ branchWeightedPass^[k] p.2, (encWeightedNode q).length ≤ Bnd p := by
    intro p k hk
    have hL : ∀ q ∈ p.2, q.vars.length ≤ Mfn p ∧ (∀ u ∈ q.vars, (encNat u).length ≤ Mfn p) ∧
        q.toks.length ≤ Mfn p ∧ (∀ t ∈ q.toks, (encNnfTok t).length ≤ Mfn p) ∧
        (encNat q.weight).length ≤ Mfn p := by
      intro q hq
      have hqm : (encWeightedNode q).length ≤ Mfn p :=
        le_listMax (f := fun r => (encWeightedNode r).length) hq
      have h1 : (encList encNat q.vars).length ≤ Mfn p :=
        (encWeightedNode_vars_length_le q).trans hqm
      have h2 : (encNnfToks q.toks).length ≤ Mfn p :=
        (encWeightedNode_toks_length_le q).trans hqm
      have h3 : (encNat q.weight).length ≤ Mfn p :=
        (encWeightedNode_weight_length_le q).trans hqm
      exact ⟨(SizedListEncoding.length_le (encA := encNat) (encL := encList encNat) _).trans h1,
        fun u hu => (SizedListEncoding.length_elem_le (encA := encNat) (encL := encList encNat)
          _ u hu).trans h1,
        (SizedListEncoding.length_le (encA := encNnfTok) (encL := encNnfToks) _).trans h2,
        fun t ht => (SizedListEncoding.length_elem_le (encA := encNnfTok) (encL := encNnfToks)
          _ t ht).trans h2, h3⟩
    obtain ⟨hl, hall⟩ := branchWeightedPass_inv p.2 (Mfn p) (Mfn p) hL k
    refine ⟨hl.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hk)), fun q hq => ?_⟩
    obtain ⟨h1, h2, h3, h4, h5⟩ := hall q hq
    have e1 : (encList encNat q.vars).length ≤ Mfn p * (2 * Mfn p + 1) :=
      (length_encList_le encNat q.vars (b := Mfn p) h2).trans (Nat.mul_le_mul_right _ h1)
    have e2 : (encNnfToks q.toks).length ≤ (Mfn p + 1) * (2 * (Mfn p + 11) + 1) :=
      (length_encList_le encNnfTok q.toks (b := Mfn p + 11) fun t ht =>
        (h4 t ht).trans (by omega)).trans (Nat.mul_le_mul_right _ (by omega))
    have hlen_w : (encWeightedNode q).length =
        2 * (encList encNat q.vars).length + 1 +
          (2 * (encNnfToks q.toks).length + 1 + (encNat q.weight).length) := by
      simp only [encWeightedNode_apply, encWeightedNodeFields, length_encProd]
    rw [hlen_w]; dsimp only [Bnd]; nlinarith
  have hiter := computableInO_iterPass (pass := branchWeightedPass)
    (ComputableInO.fst encNat (encList encWeightedNode))
    (ComputableInO.snd encNat (encList encWeightedNode)) hstep hiter_enc
  have hev_pt : ComputableInPolyTime
      (fun q : WeightedNode => if evalNnfToks [] q.toks then q.weight else 0)
      encWeightedNode encNat :=
    (pt_evalNnfToks.comp ((ComputableInPolyTime.const ([] : List Bool)).prod
      (encWeightedNode_toks_polyTime id'))).ite (encWeightedNode_weight_polyTime id')
      (ComputableInPolyTime.const 0)
  obtain ⟨de, hev⟩ := ComputableInO.streamMap hev_pt
  obtain ⟨ds, hsum⟩ := computableInO_streamSum
  have hcomp := hsum.comp (hev.comp hiter)
  let D := 2 * (max (max dp de) ds + 2)
  have hmain : ∀ p : ℕ × List WeightedNode,
      let S := p.1 + p.2.length.size + Mfn p
      let N := p.2.length * 2 ^ p.1
      let P := 3000 ^ D * ((N + 1) * (S + 1) ^ D)
      let P1 := 3000 ^ D * ((p.1 + 1) * (N + 1) * (S + 1) ^ D)
      (p.1 + 1) * (N * (2 * Bnd p + 1) + (N + 1) * (Bnd p + 1) ^ dp +
          N * (2 * Bnd p + 1) + ((encNat p.1).length + 1) ^ 2) ≤ 20 * P1 ∧
      N * (2 * Bnd p + 1) ≤ 2 * P ∧
      (N + 1) * (Bnd p + 1) ^ dp ≤ P ∧
      (encNat p.1).length ≤ P ∧
      (encList encWeightedNode (branchWeightedPass^[p.1] p.2)).length ≤ 2 * P ∧
      ((branchWeightedPass^[p.1] p.2).length + 1) *
          (listMax (fun q => (encWeightedNode q).length) (branchWeightedPass^[p.1] p.2) + 1) ^ de ≤
        P ∧
      (encList encNat ((branchWeightedPass^[p.1] p.2).map
          fun q => if evalNnfToks [] q.toks then q.weight else 0)).length ≤ 2 * P ∧
      (((branchWeightedPass^[p.1] p.2).map
          fun q => if evalNnfToks [] q.toks then q.weight else 0).length + 1) *
        (((branchWeightedPass^[p.1] p.2).map
          fun q => if evalNnfToks [] q.toks then q.weight else 0).length.size +
          listMax (fun x => (encNat x).length)
            ((branchWeightedPass^[p.1] p.2).map
              fun q => if evalNnfToks [] q.toks then q.weight else 0) + 1) ^ ds ≤ P ∧
      P ≤ P1 := by
    intro p S N P P1
    obtain ⟨hlf, hmf⟩ := hiter_enc p p.1 le_rfl
    have hBnd_2900 : Bnd p + 1 ≤ 2900 * (S + 1) ^ 2 := by
      dsimp only [Bnd]
      have h2 : (Mfn p + 12) ^ 2 ≤ 144 * (S + 1) ^ 2 :=
        (Nat.pow_le_pow_left (by dsimp [S]; omega : Mfn p + 12 ≤ 12 * (S + 1)) 2).trans
          (by ring_nf; exact le_rfl)
      have h3 : 1 ≤ (S + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos _)
      omega
    have hBnd_le : Bnd p + 1 ≤ 3000 * (S + 1) ^ 2 :=
      hBnd_2900.trans (Nat.mul_le_mul_right _ (by omega))
    have hBnd_pow : ∀ {X e}, X ≤ 3000 * (S + 1) ^ 2 → e ≤ max (max dp de) ds →
        X ^ e ≤ 3000 ^ D * (S + 1) ^ D := fun {X e} hX he =>
      (Nat.pow_le_pow_left hX e).trans (by
        rw [Nat.mul_pow, ← pow_mul]
        exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by dsimp [D]; omega))
          (Nat.pow_le_pow_right (Nat.succ_pos _) (by dsimp [D]; omega)))
    have hN2B : N * (2 * Bnd p + 1) ≤ 2 * P :=
      poly_w_big (C := 3000) (D := 2)
        ((show 3000 + 1 ≤ 3000 ^ 2 by decide).trans
          (Nat.pow_le_pow_right (by decide) (by dsimp [D]; omega)))
        (by dsimp [D]; omega) (by omega : Bnd p ≤ 3000 * (S + 1) ^ 2)
    have hcnt2 : ((encNat p.1).length + 1) ^ 2 ≤ P := by
      have hlen_nat : (encNat p.1).length ≤ S := by
        rw [encNat_apply, Nat.size_eq_bits_len]; have := Nat.size_le_self p.1; dsimp [S]; omega
      exact ((Nat.pow_le_pow_left (by omega : (encNat p.1).length + 1 ≤ S + 1) 2).trans
        (Nat.pow_le_pow_right (Nat.succ_pos _) (by dsimp [D]; omega))).trans
        ((Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans
          (Nat.le_mul_of_pos_left _ (Nat.one_le_pow _ _ (by decide))))
    have hsn_le : (encNat p.1).length ≤ P :=
      (Nat.le_succ _).trans ((Nat.le_self_pow two_ne_zero _).trans hcnt2)
    have hmul_dp : (N + 1) * (Bnd p + 1) ^ dp ≤ P := by
      calc _ ≤ (N + 1) * (3000 ^ D * (S + 1) ^ D) :=
            Nat.mul_le_mul_left _ (hBnd_pow hBnd_le (le_trans (le_max_left _ _) (le_max_left _ _)))
        _ = P := by dsimp [P]; ring
    have hP_le : P ≤ P1 := by
      dsimp only [P, P1]
      exact Nat.mul_le_mul_left _ (by
        calc (N + 1) * (S + 1) ^ D = 1 * ((N + 1) * (S + 1) ^ D) := (Nat.one_mul _).symm
          _ ≤ (p.1 + 1) * ((N + 1) * (S + 1) ^ D) := Nat.mul_le_mul_right _ (Nat.succ_pos _)
          _ = (p.1 + 1) * (N + 1) * (S + 1) ^ D := by ring)
    have hmul_p1 : (p.1 + 1) * (N * (2 * Bnd p + 1) + (N + 1) * (Bnd p + 1) ^ dp +
        N * (2 * Bnd p + 1) + ((encNat p.1).length + 1) ^ 2) ≤ 20 * P1 := by
      calc _ ≤ (p.1 + 1) * (20 * P) := Nat.mul_le_mul_left _ (by omega)
        _ = 20 * P1 := by dsimp [P, P1]; ring
    have henc_f : (encList encWeightedNode (branchWeightedPass^[p.1] p.2)).length ≤ 2 * P :=
      ((length_encList_le encWeightedNode _ (b := Bnd p) hmf).trans
        (Nat.mul_le_mul_right _ hlf)).trans hN2B
    have hmul_de : ((branchWeightedPass^[p.1] p.2).length + 1) *
        (listMax (fun q => (encWeightedNode q).length) (branchWeightedPass^[p.1] p.2) + 1) ^ de ≤
        P := by
      calc _ ≤ (N + 1) * (Bnd p + 1) ^ de :=
            Nat.mul_le_mul (Nat.add_le_add_right hlf 1)
              (Nat.pow_le_pow_left (Nat.add_le_add_right (listMax_le hmf) 1) de)
        _ ≤ (N + 1) * (3000 ^ D * (S + 1) ^ D) :=
            Nat.mul_le_mul_left _ (hBnd_pow hBnd_le (le_trans (le_max_right _ _) (le_max_left _ _)))
        _ = P := by dsimp [P]; ring
    have hlm_ev : listMax (fun x => (encNat x).length)
        ((branchWeightedPass^[p.1] p.2).map
          fun q => if evalNnfToks [] q.toks then q.weight else 0) ≤
        Bnd p := listMax_le fun x hx => by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
      have hqm := hmf q hq; dsimp only [Bnd] at hqm ⊢; split_ifs
      · exact (encWeightedNode_weight_length_le q).trans hqm
      · simp [encNat_apply]
    have henc_ev : (encList encNat ((branchWeightedPass^[p.1] p.2).map
        fun q => if evalNnfToks [] q.toks then q.weight else 0)).length ≤ 2 * P :=
      ((length_encList_le encNat _ (b := Bnd p) fun x hx =>
        (le_listMax (f := fun x => (encNat x).length) hx).trans hlm_ev).trans
        (by rw [List.length_map]; exact Nat.mul_le_mul_right _ hlf)).trans hN2B
    have hN_size := size_le_add_of_le_mul_two_pow hlf
    have hmul_ds : (((branchWeightedPass^[p.1] p.2).map
        fun q => if evalNnfToks [] q.toks then q.weight else 0).length + 1) *
        (((branchWeightedPass^[p.1] p.2).map
          fun q => if evalNnfToks [] q.toks then q.weight else 0).length.size +
          listMax (fun x => (encNat x).length)
            ((branchWeightedPass^[p.1] p.2).map
              fun q => if evalNnfToks [] q.toks then q.weight else 0) + 1) ^ ds ≤ P := by
      have hbase : ((branchWeightedPass^[p.1] p.2).map
          fun q => if evalNnfToks [] q.toks then q.weight else 0).length.size +
          listMax (fun x => (encNat x).length)
            ((branchWeightedPass^[p.1] p.2).map
              fun q => if evalNnfToks [] q.toks then q.weight else 0) + 1 ≤
          3000 * (S + 1) ^ 2 := by
        rw [List.length_map]
        have h2 : S ≤ (S + 1) ^ 2 := (Nat.le_succ S).trans (Nat.le_self_pow two_ne_zero _)
        dsimp only [S] at hBnd_2900 h2 ⊢; omega
      calc _ ≤ (N + 1) * (3000 ^ D * (S + 1) ^ D) :=
            Nat.mul_le_mul (by rw [List.length_map]; exact Nat.add_le_add_right hlf 1)
              (hBnd_pow hbase (le_max_right _ _))
        _ = P := by dsimp [P]; ring
    exact ⟨hmul_p1, hN2B, hmul_dp, hsn_le, henc_f, hmul_de, henc_ev, hmul_ds, hP_le⟩
  refine ⟨D, (hcomp.of_enc_eq fun _ => rfl).weaken
    ⟨40 * 3000 ^ D, fun p => ?_⟩ ⟨40 * 3000 ^ D, fun p => ?_⟩⟩
  all_goals
    dsimp only [Function.comp_apply]
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hmain p
    dsimp only [branchWeightedPass, Mfn] at h1 h2 h3 h4 h5 h6 h7 h8 h9
    have hE : (encProd encNat (encList encWeightedNode) p).length ≤
        3000 ^ D * (encProd encNat (encList encWeightedNode) p).length :=
      Nat.le_mul_of_pos_left _ (Nat.one_le_pow _ _ (by decide))
    have hdist : ∀ a b c : ℕ, 40 * a * (b + c + 1) = 40 * (a * b) + 40 * (a * c) + 40 * a :=
      fun _ _ _ => by ring
    rw [hdist]; omega

private theorem pt_varDegToks :
    ComputableInPolyTime (fun p : ℕ × List NnfTok => varDegToks p.1 p.2)
      (encProd encNat encNnfToks) encUnary := by
  unfold varDegToks
  refine countPWith (encIn := encProd encNat encNnfToks) (encP := encNat) (encA := encNnfTok)
    (test := fun q : ℕ × NnfTok =>
      (decide (q.2.tag = 0) || decide (q.2.tag = 1)) && decide (q.2.varIdx = q.1))
    ?_ (fst encNat encNnfToks) (snd encNat encNnfToks)
  have ht := pt_nnfTok_tag.comp (snd encNat encNnfTok)
  have hv := pt_nnfTok_varIdx.comp (snd encNat encNnfTok)
  exact bool_and'
    (bool_or' (ht.decide_eq' (ComputableInPolyTime.const 0))
      (ht.decide_eq' (ComputableInPolyTime.const 1)))
    (hv.decide_eq' (fst encNat encNnfTok))

private theorem pt_splitHeavyNode :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × FormulaNode => splitHeavyNode p.1.1 p.1.2 p.2)
      (encProd (encProd encUnary encUnary) encFormulaNode) encHeavyNode := by
  let encP := encProd (encProd encUnary encUnary) encFormulaNode
  have hhCnt : ComputableInPolyTime (fun p : (ℕ × ℕ) × FormulaNode => p.1.1) encP encUnary :=
    (fst (encProd encUnary encUnary) encFormulaNode).fst'
  have hdMax : ComputableInPolyTime (fun p : (ℕ × ℕ) × FormulaNode => p.1.2) encP encUnary :=
    (fst (encProd encUnary encUnary) encFormulaNode).snd'
  have hvars : ComputableInPolyTime (fun p : (ℕ × ℕ) × FormulaNode => p.2.vars)
      encP (encList encNat) :=
    encFormulaNode_vars_polyTime (snd (encProd encUnary encUnary) encFormulaNode)
  have htoks : ComputableInPolyTime (fun p : (ℕ × ℕ) × FormulaNode => p.2.toks)
      encP encNnfToks :=
    encFormulaNode_toks_polyTime (snd (encProd encUnary encUnary) encFormulaNode)
  have htestH : ComputableInPolyTime
      (fun q : (ℕ × List NnfTok) × ℕ => decide (q.1.1 < varDegToks q.2 q.1.2))
      (encProd (encProd encUnary encNnfToks) encNat) encBool :=
    (unary_lt.comp ((fst (encProd encUnary encNnfToks) encNat).fst'.prod
      (pt_varDegToks.comp ((snd (encProd encUnary encNnfToks) encNat).prod
        (fst (encProd encUnary encNnfToks) encNat).snd')))).of_enc_eq fun _ =>
      congrArg encBool (by simp only [Function.comp_apply])
  have hcand : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × FormulaNode =>
        p.2.vars.filter fun v => decide (p.1.2 < varDegToks v p.2.toks))
      encP (encList encNat) := filterWith htestH (hdMax.prod htoks) hvars
  have hdedup : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × FormulaNode =>
        ((p.2.vars.filter fun v => decide (p.1.2 < varDegToks v p.2.toks)) ++
          p.2.vars).eraseDupsBy fun a b => decide (a = b))
      encP (encList encNat) :=
    eraseDupsByWithInput (listAppend' hcand hvars)
      (decide_eq' (fst (encProd encP encNat) encNat).snd' (snd (encProd encP encNat) encNat))
  have hheavy : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × FormulaNode =>
        (((p.2.vars.filter fun v => decide (p.1.2 < varDegToks v p.2.toks)) ++
          p.2.vars).eraseDupsBy fun a b => decide (a = b)).take p.1.1)
      encP (encList encNat) := listTakeWithInput hdedup hhCnt
  have hnotMem : ComputableInPolyTime
      (fun q : List ℕ × ℕ => !(q.1.any fun v => decide (v = q.2)))
      (encProd (encList encNat) encNat) encBool :=
    bool_not.comp (anyWithInput (encIn := encProd (encList encNat) encNat) (encA := encNat)
      (fst (encList encNat) encNat)
      (decide_eq' (snd (encProd (encList encNat) encNat) encNat)
        ((fst (encProd (encList encNat) encNat) encNat).snd')))
  have hvLight : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × FormulaNode =>
        let hv := (((p.2.vars.filter fun v => decide (p.1.2 < varDegToks v p.2.toks)) ++
          p.2.vars).eraseDupsBy fun a b => decide (a = b)).take p.1.1
        p.2.vars.filter fun v => !(hv.contains v))
      encP (encList encNat) := by
    have heq_cont : ∀ (J : List ℕ) (u : ℕ),
        (!(J.contains u)) = (!(J.any fun v => decide (v = u))) := fun J u => by
      congr 1
      induction J with
      | nil => rfl
      | cons x xs ih =>
        simp only [List.contains_cons, List.any_cons, ih]
        by_cases h : x = u
        · subst h; simp
        · simp [h, show u ≠ x from Ne.symm h]
    exact (filterWith hnotMem hheavy hvars).of_enc_eq fun p =>
      congrArg (encList encNat) (List.filter_congr fun u _ => heq_cont _ u)
  exact (encHeavyNode_mk_polyTime hheavy hvLight htoks).of_enc_eq fun _ => rfl

private theorem pt_heavyBranchStep :
    ComputableInPolyTime heavyBranchStep encHeavyNode (encList encHeavyNode) := by
  have hhv : ComputableInPolyTime (fun p : HeavyNode => p.heavyVars)
      encHeavyNode (encList encNat) := encHeavyNode_heavyVars_polyTime id'
  have hvL : ComputableInPolyTime (fun p : HeavyNode => p.lightVars)
      encHeavyNode (encList encNat) := encHeavyNode_lightVars_polyTime id'
  have htoks : ComputableInPolyTime (fun p : HeavyNode => p.toks) encHeavyNode encNnfToks :=
    encHeavyNode_toks_polyTime id'
  have hemp := (listIsEmpty' encNat).comp hhv
  have hhd := listHeadDWithInput hhv (ComputableInPolyTime.const 0)
  have htl := (listTail encNat).comp hhv
  have mkB (b : Bool) : ComputableInPolyTime
      (fun p : HeavyNode =>
        (⟨p.heavyVars.tail, p.lightVars,
          restrictNnfToks [(p.heavyVars.headD 0, b)] p.toks⟩ : HeavyNode))
      encHeavyNode encHeavyNode :=
    encHeavyNode_mk_polyTime htl hvL (pt_restrictNnfToks.comp
      (((hhd.prod (ComputableInPolyTime.const b)).cons' (ComputableInPolyTime.const [])).prod
        htoks))
  exact (hemp.ite (id'.cons' (ComputableInPolyTime.const []))
    ((mkB false).cons' ((mkB true).cons' (ComputableInPolyTime.const [])))).of_enc_eq
    fun ⟨hv, vL, toks⟩ => by cases hv <;> simp [heavyBranchStep]

private theorem pt_fixBranchStep :
    ComputableInPolyTime fixBranchStep encFixNode (encList encFixNode) := by
  have hmt : ComputableInPolyTime (fun p : FixNode => p.macroToks) encFixNode
      (encList encMacroTok) := encFixNode_macroToks_polyTime id'
  have hfree : ComputableInPolyTime (fun p : FixNode => p.freeVars) encFixNode (encList encNat) :=
    encFixNode_freeVars_polyTime id'
  have hfv : ComputableInPolyTime (fun p : FixNode => p.fixVars) encFixNode (encList encNat) :=
    encFixNode_fixVars_polyTime id'
  have hacc : ComputableInPolyTime (fun p : FixNode => p.rho) encFixNode
      (encList (encProd encNat encBool)) := encFixNode_rho_polyTime id'
  have hemp := (listIsEmpty' encNat).comp hfv
  have hhd := listHeadDWithInput hfv (ComputableInPolyTime.const 0)
  have htl := (listTail encNat).comp hfv
  have mkB (b : Bool) : ComputableInPolyTime
      (fun p : FixNode =>
        (⟨p.macroToks, p.freeVars, p.fixVars.tail,
          (p.fixVars.headD 0, b) :: p.rho⟩ : FixNode))
      encFixNode encFixNode :=
    encFixNode_mk_polyTime hmt hfree htl ((hhd.prod (ComputableInPolyTime.const b)).cons' hacc)
  exact (hemp.ite (id'.cons' (ComputableInPolyTime.const []))
    ((mkB false).cons' ((mkB true).cons' (ComputableInPolyTime.const [])))).of_enc_eq
    fun ⟨mt, fr, fv, acc⟩ => by cases fv <;> simp [fixBranchStep]

private theorem pt_decompAndChoose :
    ComputableInPolyTime
      (fun p : (RoundEnv × (ℕ × ℕ)) × FormulaNode =>
        decompAndChoose p.1.1.n p.1.1.table p.1.2.1 p.1.2.2 p.2)
      (encProd (encProd encRoundEnv (encProd encNat encUnary)) encFormulaNode)
      encFixNode := by
  let encLhs := encProd encRoundEnv (encProd encNat encUnary)
  let encP := encProd encLhs encFormulaNode
  have hn : ComputableInPolyTime (fun p : (RoundEnv × (ℕ × ℕ)) × FormulaNode => p.1.1.n)
      encP encUnary := encRoundEnv_n_polyTime (fst encLhs encFormulaNode).fst'
  have htab : ComputableInPolyTime (fun p : (RoundEnv × (ℕ × ℕ)) × FormulaNode => p.1.1.table)
      encP (encList encMinNnfEntry) := encRoundEnv_table_polyTime (fst encLhs encFormulaNode).fst'
  have hvL : ComputableInPolyTime (fun p : (RoundEnv × (ℕ × ℕ)) × FormulaNode => p.2.vars)
      encP (encList encNat) := encFormulaNode_vars_polyTime (snd encLhs encFormulaNode)
  have htoks : ComputableInPolyTime (fun p : (RoundEnv × (ℕ × ℕ)) × FormulaNode => p.2.toks)
      encP encNnfToks := encFormulaNode_toks_polyTime (snd encLhs encFormulaNode)
  have hmt : ComputableInPolyTime
      (fun p : (RoundEnv × (ℕ × ℕ)) × FormulaNode => macroTreeDecompToks (talK p.1.1.n) p.2.toks)
      encP (encList encMacroTok) :=
    (pt_macroTreeDecompToks.comp ((pt_talK.comp hn).prod htoks)).of_enc_eq fun _ =>
      congrArg (encList encMacroTok) (by simp only [Function.comp_apply])
  have hcomps : ComputableInPolyTime
      (fun p : (RoundEnv × (ℕ × ℕ)) × FormulaNode =>
        macroLeafComps (macroTreeDecompToks (talK p.1.1.n) p.2.toks))
      encP (encList encNnfToks) :=
    (pt_macroLeafComps.comp hmt).of_enc_eq fun _ =>
      congrArg (encList encNnfToks) (by simp only [Function.comp_apply])
  have hjf : ComputableInPolyTime
      (fun p : (RoundEnv × (ℕ × ℕ)) × FormulaNode =>
        chooseFreeSetCap (2 * talK p.1.1.n) p.1.1.table (talA p.1.1.n) p.1.2.1 p.1.2.2 p.2.vars
          (macroLeafComps (macroTreeDecompToks (talK p.1.1.n) p.2.toks)))
      encP (encProd (encList encNat) (encList encNat)) :=
    (pt_chooseFreeSetCap_talK.comp
      (((hn.prod htab).prod (fst encLhs encFormulaNode).snd').prod (hvL.prod hcomps))).of_enc_eq
      fun _ => congrArg (encProd (encList encNat) (encList encNat))
        (by simp only [Function.comp_apply])
  exact (encFixNode_mk_polyTime hmt hjf.fst' hjf.snd' (ComputableInPolyTime.const [])).of_enc_eq
    fun _ => rfl

private theorem length_flatMap_le_mul_two {α : Type*} (step : α → List α)
    (hstep : ∀ q, (step q).length ≤ 2) (L : List α) :
    (L.flatMap step).length ≤ L.length * 2 := by
  rw [List.length_flatMap]
  have hle := List.sum_le_length_nsmul (L.map fun q => (step q).length) 2 fun x hx => by
    obtain ⟨q, _, rfl⟩ := List.mem_map.1 hx; exact hstep q
  simp only [List.length_map, smul_eq_mul] at hle; omega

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
      have hsub : ∀ b : Bool,
          (restrictNnfToks [(v, b)] r.toks).length ≤ max 1 M ∧
          (∀ t ∈ restrictNnfToks [(v, b)] r.toks, (encNnfTok t).length ≤ max 11 B) := fun b => by
        refine ⟨((length_simplifyNnfToks_le _).trans (by rw [List.length_map])).trans (by omega),
          mem_simplifyNnfToks_enc_le_of_eleven _ (le_max_left _ _) fun t ht => ?_⟩
        obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.1 ht
        have h0 := h6 t₀ ht₀
        unfold substTok
        by_cases htag : (t₀.tag = 0 || t₀.tag = 1) = true
        · simp only [htag, ↓reduceIte]
          cases ([(v, b)].find? fun p => decide (p.1 = t₀.varIdx)) with
          | none => exact h0
          | some p =>
            by_cases hb : (p.2 == decide (t₀.tag = 1)) = true <;>
              simp only [hb, ↓reduceIte, Bool.false_eq_true, length_encNnfTok,
                Nat.size_zero] <;> omega
        · simp only [htag, Bool.false_eq_true, ↓reduceIte]; exact h0
      have hvs_len : vs.length ≤ M := by rw [hhv, List.length_cons] at h1; omega
      have hvs_enc : ∀ u ∈ vs, (encNat u).length ≤ B := fun u hu =>
        h2 u (by rw [hhv]; exact List.mem_cons_of_mem _ hu)
      rcases hqr with rfl | rfl
      · exact ⟨hvs_len, hvs_enc, h3, h4, (hsub false).1, (hsub false).2⟩
      · exact ⟨hvs_len, hvs_enc, h3, h4, (hsub true).1, (hsub true).2⟩

private theorem heavyStage_iter_enc {csp dsp : ℕ}
    (hcsp : ∀ q : (ℕ × ℕ) × FormulaNode,
      (encHeavyNode (splitHeavyNode q.1.1 q.1.2 q.2)).length ≤
        csp * ((encProd (encProd encUnary encUnary) encFormulaNode q).length + 1) ^ dsp)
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
    have hin : (encProd (encProd encUnary encUnary) encFormulaNode ((p.hCnt, p.dMax), nd)).length +
        1 ≤ 5 * (S + 1) := by
      rw [length_encProd, length_encProd, encUnary_apply, encUnary_apply, List.length_replicate,
        List.length_replicate]; dsimp only [S]; omega
    exact (hcsp ((p.hCnt, p.dMax), nd)).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hin dsp))
  have hL : ∀ q ∈ p.nodes.map (splitHeavyNode p.hCnt p.dMax),
      q.heavyVars.length ≤ M0 ∧ (∀ u ∈ q.heavyVars, (encNat u).length ≤ M0) ∧
      q.lightVars.length ≤ M0 ∧ (∀ u ∈ q.lightVars, (encNat u).length ≤ M0) ∧
      q.toks.length ≤ M0 ∧ (∀ t ∈ q.toks, (encNnfTok t).length ≤ M0) := fun q hq => by
    have hqm := hL0 q hq
    have h1 : (encList encNat q.heavyVars).length ≤ M0 :=
      (encHeavyNode_heavyVars_length_le q).trans hqm
    have h2 : (encList encNat q.lightVars).length ≤ M0 :=
      (encHeavyNode_lightVars_length_le q).trans hqm
    have h3 : (encNnfToks q.toks).length ≤ M0 :=
      (encHeavyNode_toks_length_le q).trans hqm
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
  have e1 : (encList encNat q.heavyVars).length ≤ M0 * (2 * M0 + 1) :=
    (length_encList_le encNat q.heavyVars (b := M0) h2).trans (Nat.mul_le_mul_right _ h1)
  have e2 : (encList encNat q.lightVars).length ≤ M0 * (2 * M0 + 1) :=
    (length_encList_le encNat q.lightVars (b := M0) h4).trans (Nat.mul_le_mul_right _ h3)
  have e3 : (encNnfToks q.toks).length ≤ (M0 + 1) * (2 * (M0 + 11) + 1) :=
    (length_encList_le encNnfTok q.toks (b := M0 + 11) fun t ht => (h6 t ht).trans (by omega)).trans
      (Nat.mul_le_mul_right _ (by omega))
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
    (pt_splitHeavyNode.cons' (ComputableInPolyTime.const []))
  have hprep0 : ComputableInO (fun p : HeavyStageIn => ((p.hCnt, p.dMax), p.nodes))
      encHeavyStageIn (encProd (encProd encUnary encUnary) (encList encFormulaNode))
      (fun p => (encHeavyStageIn p).length) (fun p => (encHeavyStageIn p).length) :=
    ((encHeavyStageIn_hCnt_inO.prod encHeavyStageIn_dMax_inO).prod
      encHeavyStageIn_nodes_inO).weaken
      ⟨3, fun _ => by dsimp only; omega⟩ ⟨3, fun _ => by dsimp only; omega⟩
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
      simp only [encUnary_apply, List.length_replicate]; omega
  let Sfn : HeavyStageIn → ℕ :=
    fun p => p.hCnt + p.dMax + listMax (fun r => (encFormulaNode r).length) p.nodes
  let Bnd : HeavyStageIn → ℕ := fun p => 16 * (csp * (5 * (Sfn p + 1)) ^ dsp + 12) ^ 2
  have hiter_enc : ∀ p k, k ≤ p.hCnt →
      (heavyBranchPass^[k] (p.nodes.map (splitHeavyNode p.hCnt p.dMax))).length ≤
        p.nodes.length * 2 ^ p.hCnt ∧
      ∀ q ∈ heavyBranchPass^[k] (p.nodes.map (splitHeavyNode p.hCnt p.dMax)),
        (encHeavyNode q).length ≤ Bnd p :=
    fun p k hk => let ⟨hl, hm⟩ := heavyStage_iter_enc hcsp p k hk; ⟨hl, fun q hq => (hm q hq).1⟩
  have hiter := computableInO_iterPass (pass := heavyBranchPass) hcnt hmap0_eq hpass hiter_enc
  obtain ⟨dm, hproj⟩ := ComputableInO.streamMap
    (f := fun q : HeavyNode => (⟨q.lightVars, q.toks⟩ : FormulaNode))
    (encFormulaNode_mk_polyTime (encHeavyNode_lightVars_polyTime id')
      (encHeavyNode_toks_polyTime id'))
  have hcomb := hproj.comp hiter
  let E := max (max (max d0 dp) dm) (max dcnt 2)
  let D := 2 * (dsp + 1) * E + 2
  let K := (16 * (csp + 13) ^ 2 * 5 ^ (2 * dsp) + 10) ^ E
  have hmain : ∀ p : HeavyStageIn,
      let N := p.nodes.length * 2 ^ p.hCnt
      let P := K * ((N + 1) * (Sfn p + 1) ^ D)
      let P1 := K * ((p.hCnt + 1) * (N + 1) * (Sfn p + 1) ^ D)
      (p.hCnt + 1) ^ dcnt ≤ P ∧
      (p.nodes.length + 1) * ((encProd encUnary encUnary (p.hCnt, p.dMax)).length +
        listMax (fun r => (encFormulaNode r).length) p.nodes + 1) ^ d0 ≤ P ∧
      (p.hCnt + 1) * (N * (2 * Bnd p + 1) + (N + 1) * (Bnd p + 1) ^ dp +
        N * (2 * Bnd p + 1) + ((encNat p.hCnt).length + 1) ^ 2) ≤ 20 * P1 ∧
      N * (2 * Bnd p + 1) ≤ 2 * P ∧
      (N + 1) * (Bnd p + 1) ^ dp ≤ P ∧
      (encNat p.hCnt).length ≤ P ∧
      (encList encHeavyNode
        (heavyBranchPass^[p.hCnt] (p.nodes.map (splitHeavyNode p.hCnt p.dMax)))).length ≤ 2 * P ∧
      ((heavyBranchPass^[p.hCnt] (p.nodes.map (splitHeavyNode p.hCnt p.dMax))).length + 1) *
        (listMax (fun q => (encHeavyNode q).length)
          (heavyBranchPass^[p.hCnt] (p.nodes.map (splitHeavyNode p.hCnt p.dMax))) + 1) ^ dm ≤ P ∧
      P ≤ P1 := by
    intro p N P P1
    obtain ⟨hlf, hmf⟩ := hiter_enc p p.hCnt le_rfl
    let C0 := 16 * (csp + 13) ^ 2 * 5 ^ (2 * dsp) + 10
    have hC0_pos : 10 ≤ C0 := by dsimp [C0]; omega
    have hE_ge2 : 2 ≤ E := le_trans (le_max_right _ _) (le_max_right _ _)
    have hBnd_le : Bnd p + 1 ≤ C0 * (Sfn p + 1) ^ (2 * dsp + 1) := by
      have := (quad_poly_bound csp dsp (Sfn p)).2; dsimp only [Bnd, C0]; omega
    have hpowE : ∀ {X e}, X ≤ C0 * (Sfn p + 1) ^ (2 * dsp + 1) → e ≤ E →
        X ^ e ≤ K * (Sfn p + 1) ^ D := fun {X e} hX he =>
      (Nat.pow_le_pow_left hX e).trans (by
        rw [Nat.mul_pow, ← pow_mul]
        have : (2 * dsp + 1) * e ≤ 2 * (dsp + 1) * E := Nat.mul_le_mul (by omega) he
        exact Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) he)
          (Nat.pow_le_pow_right (Nat.succ_pos _) (by dsimp [D]; omega)))
    have hmulP : ∀ {A}, A ≤ K * (Sfn p + 1) ^ D → A ≤ P := fun hA =>
      hA.trans (by dsimp only [P]; exact Nat.mul_le_mul_left _ (by
        calc (Sfn p + 1) ^ D = 1 * (Sfn p + 1) ^ D := (Nat.one_mul _).symm
          _ ≤ (N + 1) * (Sfn p + 1) ^ D := Nat.mul_le_mul_right _ (Nat.succ_pos _)))
    have hsmall : ∀ {X e}, X ≤ 3 * (Sfn p + 1) → e ≤ E → X ^ e ≤ K * (Sfn p + 1) ^ D :=
      fun {X e} hX he => hpowE (hX.trans (Nat.mul_le_mul (by omega)
        (Nat.le_self_pow (by omega) _))) he
    have hN2B : N * (2 * Bnd p + 1) ≤ 2 * P :=
      poly_w_big (C := C0) (D := 2 * dsp + 1)
        ((show C0 + 1 ≤ C0 ^ 2 by nlinarith).trans (Nat.pow_le_pow_right (by omega) hE_ge2))
        (by dsimp [D]; nlinarith) (by omega : Bnd p ≤ C0 * (Sfn p + 1) ^ (2 * dsp + 1))
    have h1 : (p.hCnt + 1) ^ dcnt ≤ P :=
      hmulP (hsmall (by dsimp [Sfn]; omega) (le_trans (le_max_left _ _) (le_max_right _ _)))
    have h2 : (p.nodes.length + 1) * ((encProd encUnary encUnary (p.hCnt, p.dMax)).length +
        listMax (fun r => (encFormulaNode r).length) p.nodes + 1) ^ d0 ≤ P := by
      have ha : (encProd encUnary encUnary (p.hCnt, p.dMax)).length +
          listMax (fun r => (encFormulaNode r).length) p.nodes + 1 ≤ 3 * (Sfn p + 1) := by
        rw [length_encProd, encUnary_apply, encUnary_apply, List.length_replicate,
          List.length_replicate]; dsimp only [Sfn]; omega
      calc _ ≤ (N + 1) * (K * (Sfn p + 1) ^ D) := Nat.mul_le_mul
            (Nat.add_le_add_right (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)) 1)
            (hsmall ha (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))))
        _ = P := by dsimp [P]; ring
    have hcnt2 : ((encNat p.hCnt).length + 1) ^ 2 ≤ P := by
      have hn : (encNat p.hCnt).length ≤ Sfn p := by
        rw [encNat_apply, Nat.size_eq_bits_len]; have := Nat.size_le_self p.hCnt; dsimp [Sfn]; omega
      exact hmulP (hsmall (by omega) hE_ge2)
    have hsn_le : (encNat p.hCnt).length ≤ P :=
      (Nat.le_succ _).trans ((Nat.le_self_pow two_ne_zero _).trans hcnt2)
    have hmul_dp : (N + 1) * (Bnd p + 1) ^ dp ≤ P := by
      calc _ ≤ (N + 1) * (K * (Sfn p + 1) ^ D) := Nat.mul_le_mul_left _
            (hpowE hBnd_le (le_trans (le_max_right _ _)
              (le_trans (le_max_left _ _) (le_max_left _ _))))
        _ = P := by dsimp [P]; ring
    obtain ⟨hP_le, hmul_p1⟩ := poly_iter_p1_bound (c := p.hCnt) hN2B hmul_dp hcnt2
    have henc_f : (encList encHeavyNode (heavyBranchPass^[p.hCnt]
        (p.nodes.map (splitHeavyNode p.hCnt p.dMax)))).length ≤ 2 * P :=
      ((length_encList_le encHeavyNode _ (b := Bnd p) hmf).trans
        (Nat.mul_le_mul_right _ hlf)).trans hN2B
    have hmul_dm : ((heavyBranchPass^[p.hCnt]
        (p.nodes.map (splitHeavyNode p.hCnt p.dMax))).length + 1) *
        (listMax (fun q => (encHeavyNode q).length)
          (heavyBranchPass^[p.hCnt]
            (p.nodes.map (splitHeavyNode p.hCnt p.dMax))) + 1) ^ dm ≤ P := by
      calc _ ≤ (N + 1) * (Bnd p + 1) ^ dm := Nat.mul_le_mul (Nat.add_le_add_right hlf 1)
            (Nat.pow_le_pow_left (Nat.add_le_add_right (listMax_le hmf) 1) dm)
        _ ≤ (N + 1) * (K * (Sfn p + 1) ^ D) :=
            Nat.mul_le_mul_left _ (hpowE hBnd_le (le_trans (le_max_right _ _) (le_max_left _ _)))
        _ = P := by dsimp [P]; ring
    exact ⟨h1, h2, hmul_p1, hN2B, hmul_dp, hsn_le, henc_f, hmul_dm, hP_le⟩
  have hdist : ∀ a b c : ℕ, 40 * a * (b + c + 1) = 40 * (a * b) + 40 * (a * c) + 40 * a :=
    fun _ _ _ => by ring
  refine ⟨D, (hcomb.of_enc_eq fun _ => rfl).weaken ⟨40 * K, fun p => ?_⟩ ⟨40 * K, fun p => ?_⟩⟩
  all_goals
    dsimp only [Function.comp_apply, encStateStream]
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hmain p
    have hK1 : 1 ≤ K := Nat.one_le_pow _ _ (by omega)
    have hE : (encHeavyStageIn p).length ≤ K * (encHeavyStageIn p).length :=
      Nat.le_mul_of_pos_left _ hK1
    have hE2 : (encProd (encProd encUnary encUnary) (encList encFormulaNode)
        ((p.hCnt, p.dMax), p.nodes)).length ≤ 2 * (encHeavyStageIn p).length + 1 := by
      have hp1 : (encHeavyStageIn p).length =
          2 * (encUnary p.hCnt).length + 1 +
            (2 * (encUnary p.dMax).length + 1 + (encList encFormulaNode p.nodes).length) := by
        simp only [encHeavyStageIn_apply, encHeavyStageInFields, length_encProd]
      have hp2 : (encProd (encProd encUnary encUnary) (encList encFormulaNode)
          ((p.hCnt, p.dMax), p.nodes)).length =
          2 * (2 * (encUnary p.hCnt).length + 1 + (encUnary p.dMax).length) + 1 +
            (encList encFormulaNode p.nodes).length := by
        simp only [length_encProd]
      omega
    rw [hdist]; dsimp only [Sfn] at h1 h2 h3 h4 h5 h6 h7 h8 h9; omega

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
      rcases hqr with rfl | rfl
      · refine ⟨h1a, h1b, by simpa using hsum, hvs_enc, fun a ha => ?_⟩
        rcases List.mem_cons.1 ha with rfl | ha'
        · exact hv_enc
        · exact h4 a ha'
      · refine ⟨h1a, h1b, by simpa using hsum, hvs_enc, fun a ha => ?_⟩
        rcases List.mem_cons.1 ha with rfl | ha'
        · exact hv_enc
        · exact h4 a ha'

private theorem pt_reassembleFixNode :
    ComputableInPolyTime
      (fun p : RoundEnv × FixNode =>
        (⟨p.2.freeVars,
          reassembleMacroTree (2 * talK p.1.n) p.1.table p.2.rho p.2.macroToks⟩ : FormulaNode))
      (encProd encRoundEnv encFixNode) encFormulaNode := by
  let encP := encProd encRoundEnv encFixNode
  have hn : ComputableInPolyTime (fun p : RoundEnv × FixNode => p.1.n) encP encUnary :=
    encRoundEnv_n_polyTime (fst encRoundEnv encFixNode)
  have htab : ComputableInPolyTime (fun p : RoundEnv × FixNode => p.1.table)
      encP (encList encMinNnfEntry) := encRoundEnv_table_polyTime (fst encRoundEnv encFixNode)
  have hJ : ComputableInPolyTime (fun p : RoundEnv × FixNode => p.2.freeVars)
      encP (encList encNat) := encFixNode_freeVars_polyTime (snd encRoundEnv encFixNode)
  have hrho : ComputableInPolyTime (fun p : RoundEnv × FixNode => p.2.rho)
      encP (encList (encProd encNat encBool)) :=
    encFixNode_rho_polyTime (snd encRoundEnv encFixNode)
  have hmt : ComputableInPolyTime (fun p : RoundEnv × FixNode => p.2.macroToks)
      encP (encList encMacroTok) := encFixNode_macroToks_polyTime (snd encRoundEnv encFixNode)
  have hreass : ComputableInPolyTime
      (fun p : RoundEnv × FixNode =>
        reassembleMacroTree (2 * talK p.1.n) p.1.table p.2.rho p.2.macroToks)
      encP encNnfToks :=
    (pt_reassembleMacroTree_talK.comp (((hn.prod htab).prod hrho).prod hmt)).of_enc_eq fun _ =>
      congrArg encNnfToks (by simp only [Function.comp_apply])
  exact encFormulaNode_mk_polyTime hJ hreass

private theorem length_encFixParam (q : FixParam) :
    (encFixParam q).length = 2 * (encRoundEnv q.env).length + 1 +
      (2 * (encNat q.bX).length + 1 +
        (2 * (encUnary q.mLo).length + 1 + (encUnary q.fCnt).length)) := by
  simp only [encFixParam_apply, encFixParamFields, length_encProd]

private theorem length_encFixNode (q : FixNode) :
    (encFixNode q).length =
      2 * (encList encMacroTok q.macroToks).length + 1 +
        (2 * (encList encNat q.freeVars).length + 1 +
          (2 * (encList encNat q.fixVars).length + 1 +
            (encList (encProd encNat encBool) q.rho).length)) := by
  simp only [encFixNode_apply, encFixNodeFields, length_encProd]

private theorem fixStage_iter_enc {cdc ddc : ℕ}
    (hcdc : ∀ q : (RoundEnv × (ℕ × ℕ)) × FormulaNode,
      (encFixNode (decompAndChoose q.1.1.n q.1.1.table q.1.2.1 q.1.2.2 q.2)).length ≤
        cdc * ((encProd (encProd encRoundEnv (encProd encNat encUnary))
          encFormulaNode q).length + 1) ^ ddc)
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
    have hfp : (encProd encRoundEnv (encProd encNat encUnary)
        (p.param.env, (p.param.bX, p.param.mLo))).length ≤ (encFixParam p.param).length := by
      have h1 : (encProd encRoundEnv (encProd encNat encUnary)
          (p.param.env, (p.param.bX, p.param.mLo))).length =
          2 * (encRoundEnv p.param.env).length + 1 +
            (2 * (encNat p.param.bX).length + 1 + (encUnary p.param.mLo).length) := by
        simp only [length_encProd]
      have h2 := length_encFixParam p.param; omega
    have hin : (encProd (encProd encRoundEnv (encProd encNat encUnary)) encFormulaNode
        ((p.param.env, (p.param.bX, p.param.mLo)), nd)).length + 1 ≤ 5 * (S + 1) := by
      have h1 := @length_encProd _ _ (encProd encRoundEnv (encProd encNat encUnary)) encFormulaNode
        ((p.param.env, (p.param.bX, p.param.mLo)), nd)
      dsimp only [S] at h1 ⊢; omega
    exact (hcdc ((p.param.env, (p.param.bX, p.param.mLo)), nd)).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hin ddc))
  have hL : ∀ q ∈ p.nodes.map
      (decompAndChoose p.param.env.n p.param.env.table p.param.bX p.param.mLo),
      (encList encMacroTok q.macroToks).length ≤ M0 ∧
      (encList encNat q.freeVars).length ≤ M0 ∧
      q.fixVars.length + q.rho.length ≤ M0 ∧
      (∀ u ∈ q.fixVars, (encNat u).length ≤ M0) ∧
      (∀ a ∈ q.rho, (encNat a.1).length ≤ M0) := fun q hq => by
    have hqm := hL0 q hq; have hfn := length_encFixNode q
    have h1a : (encList encMacroTok q.macroToks).length ≤ M0 := by omega
    have h1b : (encList encNat q.freeVars).length ≤ M0 := by omega
    have h2 : (encList encNat q.fixVars).length ≤ M0 := by omega
    have hq22 : q.rho = [] := by obtain ⟨nd, _, heq⟩ := List.mem_map.1 hq; rw [← heq]; rfl
    refine ⟨h1a, h1b, ?_, fun u hu => (SizedListEncoding.length_elem_le (encA := encNat)
        (encL := encList encNat) _ u hu).trans h2, fun a ha => by rw [hq22] at ha; simp at ha⟩
    rw [hq22, List.length_nil, Nat.add_zero]
    exact (SizedListEncoding.length_le (encA := encNat) (encL := encList encNat) _).trans h2
  obtain ⟨hl, hall⟩ := fixBranchPass_inv _ M0 M0 hL k
  rw [List.length_map] at hl
  refine ⟨hl.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hk)), fun q hq => ?_⟩
  obtain ⟨h1a, h1b, h2, h3, h4⟩ := hall q hq
  have e1 : (encList encNat q.fixVars).length ≤ M0 * (2 * M0 + 1) :=
    (length_encList_le encNat q.fixVars (b := M0) h3).trans (Nat.mul_le_mul_right _ (by omega))
  have e2 : (encList (encProd encNat encBool) q.rho).length ≤ M0 * (2 * (2 * M0 + 2) + 1) :=
    (length_encList_le (encProd encNat encBool) q.rho (b := 2 * M0 + 2) fun a ha => by
      have := h4 a ha
      simp only [length_encProd, encBool_apply, List.length_singleton]; omega).trans
      (Nat.mul_le_mul_right _ (by omega))
  have hlf := length_encFixNode q; nlinarith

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
  let D2 := 2 * ddc * dre + dre
  refine ⟨C2, D2, fun p => ?_⟩
  let S := (encFixParam p.param).length + listMax (fun r => (encFormulaNode r).length) p.nodes
  obtain ⟨hl, hall⟩ := fixStage_iter_enc hcdc p p.param.fCnt le_rfl
  refine ⟨by unfold fixStage; rw [List.length_map]; exact hl, fun q hq => ?_⟩
  obtain ⟨fn, hfn, rfl⟩ := List.mem_map.1 hq
  have hfn_enc : (encFixNode fn).length ≤ 16 * (cdc * (5 * (S + 1)) ^ ddc + 12) ^ 2 := hall fn hfn
  have henv_le : (encRoundEnv p.param.env).length ≤ S := by
    have := length_encFixParam p.param; dsimp only [S]; omega
  have hq_le := (quad_poly_bound cdc ddc S).2
  have hin : (encProd encRoundEnv encFixNode (p.param.env, fn)).length + 1 ≤
      5 * C1 * (S + 1) ^ (2 * ddc + 1) := by
    have hS1 : S + 1 ≤ (S + 1) ^ (2 * ddc + 1) := Nat.le_self_pow (by omega) _
    have hC1 : 10 ≤ C1 := by dsimp [C1]; omega
    have hpair := @length_encProd _ _ encRoundEnv encFixNode (p.param.env, fn)
    dsimp only at hpair
    have h1 := Nat.mul_le_mul (show 2 ≤ 2 * C1 by omega)
      (show (encRoundEnv p.param.env).length + 1 ≤ (S + 1) ^ (2 * ddc + 1) by omega)
    have h5 : 5 * C1 * (S + 1) ^ (2 * ddc + 1) =
        2 * (C1 * (S + 1) ^ (2 * ddc + 1)) + C1 * (S + 1) ^ (2 * ddc + 1) +
        2 * (C1 * (S + 1) ^ (2 * ddc + 1)) := by ring
    have h2' : 2 * C1 * (S + 1) ^ (2 * ddc + 1) = 2 * (C1 * (S + 1) ^ (2 * ddc + 1)) := by ring
    rw [h2'] at h1
    dsimp only [C1] at h1 hq_le h5 h2' ⊢; omega
  calc (encFormulaNode ⟨fn.freeVars,
      reassembleMacroTree (2 * talK p.param.env.n) p.param.env.table fn.rho fn.macroToks⟩).length
      ≤ cre * ((encProd encRoundEnv encFixNode (p.param.env, fn)).length + 1) ^ dre :=
        hcre (p.param.env, fn)
    _ ≤ cre * (5 * C1 * (S + 1) ^ (2 * ddc + 1)) ^ dre :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hin dre)
    _ = C2 * (S + 1) ^ D2 := by
        rw [Nat.mul_pow, ← pow_mul]
        have heq : (2 * ddc + 1) * dre = D2 := by dsimp [D2]; ring
        rw [heq]; dsimp [C2]; ring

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
  obtain ⟨d0, hmap0⟩ := computableInO_streamFlatMapWith _
    (pt_decompAndChoose.cons' (ComputableInPolyTime.const []))
  have co_env : ComputableInO (fun p : FixStageIn => p.param.env) encFixStageIn encRoundEnv
      (fun p => (encFixStageIn p).length) (fun p => (encFixStageIn p).length) :=
    (encFixParam_env_inO.comp encFixStageIn_param_inO).weaken
      ⟨2, fun p => by dsimp only; have := encFixStageIn_param_length_le p; omega⟩
      ⟨2, fun p => by dsimp only; have := encFixStageIn_param_length_le p; omega⟩
  have co_bX : ComputableInO (fun p : FixStageIn => p.param.bX) encFixStageIn encNat
      (fun p => (encFixStageIn p).length) (fun p => (encFixStageIn p).length) :=
    (encFixParam_bX_inO.comp encFixStageIn_param_inO).weaken
      ⟨2, fun p => by dsimp only; have := encFixStageIn_param_length_le p; omega⟩
      ⟨2, fun p => by dsimp only; have := encFixStageIn_param_length_le p; omega⟩
  have co_mLo : ComputableInO (fun p : FixStageIn => p.param.mLo) encFixStageIn encUnary
      (fun p => (encFixStageIn p).length) (fun p => (encFixStageIn p).length) :=
    (encFixParam_mLo_inO.comp encFixStageIn_param_inO).weaken
      ⟨2, fun p => by dsimp only; have := encFixStageIn_param_length_le p; omega⟩
      ⟨2, fun p => by dsimp only; have := encFixStageIn_param_length_le p; omega⟩
  have co_fCnt : ComputableInO (fun p : FixStageIn => p.param.fCnt) encFixStageIn encUnary
      (fun p => (encFixStageIn p).length) (fun p => (encFixStageIn p).length) :=
    (encFixParam_fCnt_inO.comp encFixStageIn_param_inO).weaken
      ⟨2, fun p => by dsimp only; have := encFixStageIn_param_length_le p; omega⟩
      ⟨2, fun p => by dsimp only; have := encFixStageIn_param_length_le p; omega⟩
  have hprep0 : ComputableInO
      (fun p : FixStageIn => ((p.param.env, (p.param.bX, p.param.mLo)), p.nodes))
      encFixStageIn
      (encProd (encProd encRoundEnv (encProd encNat encUnary)) (encList encFormulaNode))
      (fun p => (encFixStageIn p).length) (fun p => (encFixStageIn p).length) :=
    ((co_env.prod (co_bX.prod co_mLo)).prod encFixStageIn_nodes_inO).weaken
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
    refine (hcnt_raw.comp co_fCnt).weaken ⟨2, fun p => ?_⟩ ⟨2, fun p => ?_⟩
    all_goals
      dsimp only [Function.comp_apply]
      have hf : (encUnary p.param.fCnt).length ≤ (encFixParam p.param).length :=
        encFixParam_fCnt_length_le p.param
      have hp := Nat.pow_le_pow_left (by omega : (encUnary p.param.fCnt).length + 1 ≤
        (encFixParam p.param).length + 1) dcnt
      omega
  let Sfn : FixStageIn → ℕ :=
    fun p => (encFixParam p.param).length + listMax (fun r => (encFormulaNode r).length) p.nodes
  let Bnd : FixStageIn → ℕ :=
    fun p => 16 * (cdc * (5 * (Sfn p + 1)) ^ ddc + 12) ^ 2
  have hiter_enc : ∀ p k, k ≤ p.param.fCnt →
      (fixBranchPass^[k] (p.nodes.map
          (decompAndChoose p.param.env.n p.param.env.table p.param.bX p.param.mLo))).length ≤
        p.nodes.length * 2 ^ p.param.fCnt ∧
      ∀ q ∈ fixBranchPass^[k] (p.nodes.map
          (decompAndChoose p.param.env.n p.param.env.table p.param.bX p.param.mLo)),
        (encFixNode q).length ≤ Bnd p := fun p k hk => fixStage_iter_enc hcdc p k hk
  have hiter := computableInO_iterPass (pass := fixBranchPass) hcnt hfix0 hpass hiter_enc
  obtain ⟨dr, hreass⟩ := computableInO_streamFlatMapWith _
    (pt_reassembleFixNode.cons' (ComputableInPolyTime.const []))
  have hcomb : ComputableInO fixStage encFixStageIn (encList encFormulaNode) _ _ :=
    (hreass.comp (co_env.prod hiter)).of_enc_eq
      fun p => congrArg (encList encFormulaNode) (List.map_eq_flatMap ..)
  let E := max (max (max d0 dp) dr) (max dcnt 2)
  let D := 2 * (ddc + 1) * E + 2
  let K := (16 * (cdc + 13) ^ 2 * 5 ^ (2 * ddc) + 10) ^ E
  have hmain : ∀ p : FixStageIn,
      let N := p.nodes.length * 2 ^ p.param.fCnt
      let P := K * ((N + 1) * (Sfn p + 1) ^ D)
      let P1 := K * ((p.param.fCnt + 1) * (N + 1) * (Sfn p + 1) ^ D)
      ((encFixParam p.param).length + 1) ^ dcnt ≤ P ∧
      (p.nodes.length + 1) *
        ((encProd encRoundEnv (encProd encNat encUnary)
          (p.param.env, (p.param.bX, p.param.mLo))).length +
          listMax (fun r => (encFormulaNode r).length) p.nodes + 1) ^ d0 ≤ P ∧
      (p.param.fCnt + 1) * (N * (2 * Bnd p + 1) + (N + 1) * (Bnd p + 1) ^ dp +
        N * (2 * Bnd p + 1) + ((encNat p.param.fCnt).length + 1) ^ 2) ≤ 20 * P1 ∧
      N * (2 * Bnd p + 1) ≤ 2 * P ∧
      (N + 1) * (Bnd p + 1) ^ dp ≤ P ∧
      (encNat p.param.fCnt).length ≤ P ∧
      (encProd encRoundEnv (encList encFixNode)
        (p.param.env, fixBranchPass^[p.param.fCnt]
          (p.nodes.map
            (decompAndChoose p.param.env.n p.param.env.table p.param.bX p.param.mLo)))).length ≤
        5 * P ∧
      ((fixBranchPass^[p.param.fCnt]
          (p.nodes.map
            (decompAndChoose p.param.env.n p.param.env.table p.param.bX p.param.mLo))).length + 1) *
        ((encRoundEnv p.param.env).length + listMax (fun q => (encFixNode q).length)
          (fixBranchPass^[p.param.fCnt]
            (p.nodes.map
              (decompAndChoose p.param.env.n p.param.env.table p.param.bX p.param.mLo))) + 1) ^ dr ≤
        P ∧
      P ≤ P1 := by
    intro p N P P1
    obtain ⟨hlf, hmf⟩ := hiter_enc p p.param.fCnt le_rfl
    let C0 := 16 * (cdc + 13) ^ 2 * 5 ^ (2 * ddc) + 10
    have hC0_pos : 10 ≤ C0 := by dsimp [C0]; omega
    have hE_ge2 : 2 ≤ E := le_trans (le_max_right _ _) (le_max_right _ _)
    have hBnd_le : Bnd p + Sfn p + 1 ≤ C0 * (Sfn p + 1) ^ (2 * ddc + 1) :=
      (quad_poly_bound cdc ddc (Sfn p)).2
    have hpowE : ∀ {X e}, X ≤ C0 * (Sfn p + 1) ^ (2 * ddc + 1) → e ≤ E →
        X ^ e ≤ K * (Sfn p + 1) ^ D := fun {X e} hX he =>
      (Nat.pow_le_pow_left hX e).trans (by
        rw [Nat.mul_pow, ← pow_mul]
        have : (2 * ddc + 1) * e ≤ 2 * (ddc + 1) * E := Nat.mul_le_mul (by omega) he
        exact Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) he)
          (Nat.pow_le_pow_right (Nat.succ_pos _) (by dsimp [D]; omega)))
    have hmulP : ∀ {A}, A ≤ K * (Sfn p + 1) ^ D → A ≤ P := fun hA =>
      hA.trans (by dsimp only [P]; exact Nat.mul_le_mul_left _ (by
        calc (Sfn p + 1) ^ D = 1 * (Sfn p + 1) ^ D := (Nat.one_mul _).symm
          _ ≤ (N + 1) * (Sfn p + 1) ^ D := Nat.mul_le_mul_right _ (Nat.succ_pos _)))
    have hsmall : ∀ {X e}, X ≤ Sfn p + 1 → e ≤ E → X ^ e ≤ K * (Sfn p + 1) ^ D :=
      fun {X e} hX he => hpowE (hX.trans ((Nat.le_self_pow (by omega) _).trans
        (Nat.le_mul_of_pos_left _ (by omega)))) he
    have hN2B : N * (2 * Bnd p + 1) ≤ 2 * P :=
      poly_w_big (C := C0) (D := 2 * ddc + 1)
        ((show C0 + 1 ≤ C0 ^ 2 by nlinarith).trans (Nat.pow_le_pow_right (by omega) hE_ge2))
        (by dsimp [D]; nlinarith) (by omega : Bnd p ≤ C0 * (Sfn p + 1) ^ (2 * ddc + 1))
    have h1 : ((encFixParam p.param).length + 1) ^ dcnt ≤ P :=
      hmulP (hsmall (by dsimp [Sfn]; omega) (le_trans (le_max_left _ _) (le_max_right _ _)))
    have h2 : (p.nodes.length + 1) *
        ((encProd encRoundEnv (encProd encNat encUnary)
          (p.param.env, (p.param.bX, p.param.mLo))).length +
          listMax (fun r => (encFormulaNode r).length) p.nodes + 1) ^ d0 ≤ P := by
      have ha : (encProd encRoundEnv (encProd encNat encUnary)
          (p.param.env, (p.param.bX, p.param.mLo))).length +
          listMax (fun r => (encFormulaNode r).length) p.nodes + 1 ≤ Sfn p + 1 := by
        have hfp := length_encFixParam p.param
        simp only [length_encProd, Sfn] at hfp ⊢; omega
      calc _ ≤ (N + 1) * (K * (Sfn p + 1) ^ D) := Nat.mul_le_mul
            (Nat.add_le_add_right (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)) 1)
            (hsmall ha (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))))
        _ = P := by dsimp [P]; ring
    have hcnt2 : ((encNat p.param.fCnt).length + 1) ^ 2 ≤ P := by
      have hn : (encNat p.param.fCnt).length ≤ Sfn p := by
        rw [encNat_apply, Nat.size_eq_bits_len]
        have : p.param.fCnt ≤ (encFixParam p.param).length := by
          have := encFixParam_fCnt_length_le p.param
          simp only [encUnary_apply, List.length_replicate] at this; exact this
        exact (Nat.size_le_self _).trans (by dsimp only [Sfn]; omega)
      exact hmulP (hsmall (by omega) hE_ge2)
    have hsn_le : (encNat p.param.fCnt).length ≤ P :=
      (Nat.le_succ _).trans ((Nat.le_self_pow two_ne_zero _).trans hcnt2)
    have hmul_dp : (N + 1) * (Bnd p + 1) ^ dp ≤ P := by
      calc _ ≤ (N + 1) * (K * (Sfn p + 1) ^ D) := Nat.mul_le_mul_left _
            (hpowE (by omega) (le_trans (le_max_right _ _)
              (le_trans (le_max_left _ _) (le_max_left _ _))))
        _ = P := by dsimp [P]; ring
    obtain ⟨hP_le, hmul_p1⟩ := poly_iter_p1_bound (c := p.param.fCnt) hN2B hmul_dp hcnt2
    have henc_env : (encRoundEnv p.param.env).length ≤ Sfn p := by
      have := encFixParam_env_length_le p.param; dsimp only [Sfn]; omega
    have hS_le_P : Sfn p + 1 ≤ P := by
      simpa only [pow_one] using hmulP (hsmall le_rfl (show 1 ≤ E by omega))
    have henc_f : (encProd encRoundEnv (encList encFixNode)
        (p.param.env, fixBranchPass^[p.param.fCnt]
          (p.nodes.map
            (decompAndChoose p.param.env.n p.param.env.table p.param.bX p.param.mLo)))).length ≤
        5 * P := by
      have hf2 := ((length_encList_le encFixNode _ (b := Bnd p) hmf).trans
        (Nat.mul_le_mul_right _ hlf)).trans hN2B
      have hpair := @length_encProd _ _ encRoundEnv (encList encFixNode)
        (p.param.env, fixBranchPass^[p.param.fCnt]
          (p.nodes.map
            (decompAndChoose p.param.env.n p.param.env.table p.param.bX p.param.mLo)))
      dsimp only at hpair; omega
    have hmul_dr : ((fixBranchPass^[p.param.fCnt]
          (p.nodes.map
            (decompAndChoose p.param.env.n p.param.env.table p.param.bX p.param.mLo))).length + 1) *
        ((encRoundEnv p.param.env).length + listMax (fun q => (encFixNode q).length)
          (fixBranchPass^[p.param.fCnt]
            (p.nodes.map
              (decompAndChoose p.param.env.n p.param.env.table p.param.bX p.param.mLo))) + 1) ^ dr ≤
        P := by
      have hlm := listMax_le hmf
      calc _ ≤ (N + 1) * (K * (Sfn p + 1) ^ D) := Nat.mul_le_mul (Nat.add_le_add_right hlf 1)
            (hpowE (by omega) (le_trans (le_max_right _ _) (le_max_left _ _)))
        _ = P := by dsimp [P]; ring
    exact ⟨h1, h2, hmul_p1, hN2B, hmul_dp, hsn_le, henc_f, hmul_dr, hP_le⟩
  have hdist : ∀ a b c : ℕ, 40 * a * (b + c + 1) = 40 * (a * b) + 40 * (a * c) + 40 * a :=
    fun _ _ _ => by ring
  refine ⟨D, hcomb.weaken ⟨40 * K, fun p => ?_⟩ ⟨40 * K, fun p => ?_⟩⟩
  all_goals
    dsimp only [Function.comp_apply, encStateStream]
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hmain p
    have hE : (encFixStageIn p).length ≤ K * (encFixStageIn p).length :=
      Nat.le_mul_of_pos_left _ (Nat.one_le_pow _ _ (by omega))
    have hE2 : (encProd (encProd encRoundEnv (encProd encNat encUnary)) (encList encFormulaNode)
        ((p.param.env, (p.param.bX, p.param.mLo)), p.nodes)).length ≤
        (encFixStageIn p).length := by
      have ha : (encProd (encProd encRoundEnv (encProd encNat encUnary)) (encList encFormulaNode)
          ((p.param.env, (p.param.bX, p.param.mLo)), p.nodes)).length =
          2 * (2 * (encRoundEnv p.param.env).length + 1 +
            (2 * (encNat p.param.bX).length + 1 + (encUnary p.param.mLo).length)) + 1 +
            (encList encFormulaNode p.nodes).length := by
        simp only [length_encProd]
      have hc : (encFixStageIn p).length =
          2 * (encFixParam p.param).length + 1 + (encList encFormulaNode p.nodes).length := by
        simp only [encFixStageIn_apply, encFixStageInFields, length_encProd]
      have hd := length_encFixParam p.param; omega
    rw [hdist]; dsimp only [fixBranchPass, Sfn] at h1 h2 h3 h4 h5 h6 h7 h8 h9; omega

private theorem pt_two_pow_talA_unary :
    ComputableInPolyTime (fun n : ℕ => 2 ^ talA n) encUnary encUnary := by
  have hbin : ComputableInPolyTime (fun n : ℕ => 2 ^ talA n) encUnary encNat :=
    (binary_two_pow.comp pt_talA).of_enc_eq fun _ =>
      congrArg encNat (by simp only [Function.comp_apply])
  have hcap : ComputableInPolyTime (fun n : ℕ => 2 * (n + 4)) encUnary encUnary := by fun_prop
  refine (binary_min_unary' hcap hbin).of_enc_eq fun n => congrArg encUnary ?_
  have h1 : 2 ^ talA n ≤ 2 * (n + 4) := (two_pow_talA_le n).trans (by have := talK_le n; omega)
  exact (Nat.min_eq_right h1).symm

private theorem pt_two_pow_eShrink_unary (q : ℕ) :
    ComputableInPolyTime (fun n : ℕ => 2 ^ (2 * talA n - (talA n / (2 * q) + 1)))
      encUnary encUnary := by
  have he : ComputableInPolyTime (fun n : ℕ => 2 * talA n - (talA n / (2 * q) + 1))
      encUnary encUnary := by
    have := pt_talA; fun_prop
  have hbin : ComputableInPolyTime (fun n : ℕ => 2 ^ (2 * talA n - (talA n / (2 * q) + 1)))
      encUnary encNat :=
    (binary_two_pow.comp he).of_enc_eq fun _ =>
      congrArg encNat (by simp only [Function.comp_apply])
  have hcap : ComputableInPolyTime (fun n : ℕ => (2 * (n + 4)) ^ 2) encUnary encUnary := by
    have h1 : ComputableInPolyTime (fun n : ℕ => 2 * (n + 4)) encUnary encUnary := by fun_prop
    exact (unary_pow 2).comp h1
  refine (binary_min_unary' hcap hbin).of_enc_eq fun n => congrArg encUnary ?_
  have h1 : 2 ^ (2 * talA n - (talA n / (2 * q) + 1)) ≤ (2 * (n + 4)) ^ 2 := by
    calc 2 ^ (2 * talA n - (talA n / (2 * q) + 1))
        ≤ 2 ^ (2 * talA n) := Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)
      _ = (2 ^ talA n) ^ 2 := by rw [Nat.mul_comm, pow_mul]
      _ ≤ (2 * (n + 4)) ^ 2 := Nat.pow_le_pow_left
          ((two_pow_talA_le n).trans (by have := talK_le n; omega)) 2
  exact (Nat.min_eq_right h1).symm

private theorem pt_roundHdrParams (q C_nat : ℕ) (hq : 1 ≤ q) :
    ComputableInPolyTime (roundStopFlag q) encRoundHdr encBool ∧
    ComputableInPolyTime (fun h : RoundHdr => h.nCur / 10) encRoundHdr encUnary ∧
    ComputableInPolyTime (fun h : RoundHdr => 10 * h.lCur / h.nCur) encRoundHdr encUnary ∧
    ComputableInPolyTime
      (fun h : RoundHdr =>
        (⟨h.env,
          3 * C_nat * h.lCur / 2 ^ (2 * talA h.env.n - (talA h.env.n / (2 * q) + 1)) + 16,
          (h.nCur - h.nCur / 10) / (2 * 2 ^ talA h.env.n),
          (h.nCur - h.nCur / 10) - (h.nCur - h.nCur / 10) / (2 * 2 ^ talA h.env.n)⟩ : FixParam))
      encRoundHdr encFixParam ∧
    ComputableInPolyTime
      (fun h : RoundHdr =>
        2 * (3 * C_nat * h.lCur / 2 ^ (2 * talA h.env.n - (talA h.env.n / (2 * q) + 1)) + 16))
      encRoundHdr encUnary ∧
    ComputableInPolyTime
      (fun h : RoundHdr => (h.nCur - h.nCur / 10) / (2 * 2 ^ talA h.env.n))
      encRoundHdr encNat ∧
    ComputableInPolyTime
      (fun h : RoundHdr => (h.nCur - h.nCur / 10) / (2 * 2 ^ talA h.env.n))
      encRoundHdr encUnary := by
  have pt_env : ComputableInPolyTime (fun h : RoundHdr => h.env) encRoundHdr encRoundEnv :=
    encRoundHdr_env_polyTime id'
  have pt_n : ComputableInPolyTime (fun h : RoundHdr => h.env.n) encRoundHdr encUnary :=
    encRoundEnv_n_polyTime pt_env
  have pt_nCur : ComputableInPolyTime (fun h : RoundHdr => h.nCur) encRoundHdr encUnary :=
    encRoundHdr_nCur_polyTime id'
  have pt_lCur : ComputableInPolyTime (fun h : RoundHdr => h.lCur) encRoundHdr encUnary :=
    encRoundHdr_lCur_polyTime id'
  have pt_2a : ComputableInPolyTime (fun h : RoundHdr => 2 ^ talA h.env.n) encRoundHdr encUnary :=
    (pt_two_pow_talA_unary.comp pt_n).of_enc_eq fun _ =>
      congrArg encUnary (by simp only [Function.comp_apply])
  have pt_stop : ComputableInPolyTime (roundStopFlag q) encRoundHdr encBool := by
    have htS : ComputableInPolyTime (fun h : RoundHdr => talStop q h.env.n) encRoundHdr encUnary :=
      ((pt_talStop q hq).comp pt_n).of_enc_eq fun _ =>
        congrArg encUnary (by simp only [Function.comp_apply])
    have hthr : ComputableInPolyTime
        (fun h : RoundHdr => 8 * 2 ^ talA h.env.n * talStop q h.env.n) encRoundHdr encUnary :=
      unary_mul.comp ((unary_mul.comp ((ComputableInPolyTime.const 8).prod pt_2a)).prod htS)
    exact (bool_or' (unary_lt.comp (pt_nCur.prod hthr))
      (unary_lt.comp (pt_nCur.prod (ComputableInPolyTime.const 20)))).of_enc_eq fun _ =>
        congrArg encBool (by simp only [roundStopFlag, Function.comp_apply])
  have pt_hCnt : ComputableInPolyTime (fun h : RoundHdr => h.nCur / 10) encRoundHdr encUnary :=
    (unary_div_const 10).comp pt_nCur
  have pt_n' : ComputableInPolyTime (fun h : RoundHdr => h.nCur - h.nCur / 10)
      encRoundHdr encUnary := unary_sub.comp (pt_nCur.prod pt_hCnt)
  have pt_mLo : ComputableInPolyTime
      (fun h : RoundHdr => (h.nCur - h.nCur / 10) / (2 * 2 ^ talA h.env.n))
      encRoundHdr encUnary :=
    unary_div.comp (pt_n'.prod (unary_mul.comp ((ComputableInPolyTime.const 2).prod pt_2a)))
  have pt_fCnt : ComputableInPolyTime
      (fun h : RoundHdr => (h.nCur - h.nCur / 10) - (h.nCur - h.nCur / 10) / (2 * 2 ^ talA h.env.n))
      encRoundHdr encUnary := unary_sub.comp (pt_n'.prod pt_mLo)
  have pt_dMax : ComputableInPolyTime (fun h : RoundHdr => 10 * h.lCur / h.nCur)
      encRoundHdr encUnary :=
    unary_div.comp ((unary_mul.comp ((ComputableInPolyTime.const 10).prod pt_lCur)).prod pt_nCur)
  have pt_2e : ComputableInPolyTime
      (fun h : RoundHdr => 2 ^ (2 * talA h.env.n - (talA h.env.n / (2 * q) + 1)))
      encRoundHdr encUnary :=
    ((pt_two_pow_eShrink_unary q).comp pt_n).of_enc_eq fun _ =>
      congrArg encUnary (by simp only [Function.comp_apply])
  have pt_bX_u : ComputableInPolyTime
      (fun h : RoundHdr =>
        3 * C_nat * h.lCur / 2 ^ (2 * talA h.env.n - (talA h.env.n / (2 * q) + 1)) + 16)
      encRoundHdr encUnary :=
    unary_add.comp
      ((unary_div.comp
        ((unary_mul.comp ((ComputableInPolyTime.const (3 * C_nat)).prod pt_lCur)).prod pt_2e)).prod
        (ComputableInPolyTime.const 16))
  have pt_bX_b : ComputableInPolyTime
      (fun h : RoundHdr =>
        3 * C_nat * h.lCur / 2 ^ (2 * talA h.env.n - (talA h.env.n / (2 * q) + 1)) + 16)
      encRoundHdr encNat :=
    (unary_to_binary.comp pt_bX_u).of_enc_eq fun _ =>
      congrArg encNat (by simp only [Function.comp_apply])
  have pt_lNext : ComputableInPolyTime
      (fun h : RoundHdr =>
        2 * (3 * C_nat * h.lCur / 2 ^ (2 * talA h.env.n - (talA h.env.n / (2 * q) + 1)) + 16))
      encRoundHdr encUnary :=
    unary_mul.comp ((ComputableInPolyTime.const 2).prod pt_bX_u)
  have pt_mLo_b : ComputableInPolyTime
      (fun h : RoundHdr => (h.nCur - h.nCur / 10) / (2 * 2 ^ talA h.env.n))
      encRoundHdr encNat :=
    (unary_to_binary.comp pt_mLo).of_enc_eq fun _ =>
      congrArg encNat (by simp only [Function.comp_apply])
  exact ⟨pt_stop, pt_hCnt, pt_dMax,
    encFixParam_mk_polyTime pt_env pt_bX_b pt_mLo pt_fCnt,
    pt_lNext, pt_mLo_b, pt_mLo⟩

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
  have co_env : ComputableInO (fun st : RoundState => st.env) encRoundState encRoundEnv
      (fun st => (encRoundState st).length) (fun st => (encRoundState st).length) :=
    encRoundState_env_inO
  have co_hdr : ComputableInO roundHdr encRoundState encRoundHdr
      (fun st => (encRoundState st).length) (fun st => (encRoundState st).length) :=
    (encRoundHdr_mk_inO encRoundState_env_inO encRoundState_nCur_inO
      encRoundState_lCur_inO).weaken
      ⟨3, fun _ => by dsimp only; omega⟩ ⟨3, fun _ => by dsimp only; omega⟩
  have co_good : ComputableInO (fun st : RoundState => st.good) encRoundState
      (encList encFormulaNode)
      (fun st => (encRoundState st).length) (fun st => (encRoundState st).length) :=
    encRoundState_good_inO
  have co_bad : ComputableInO (fun st : RoundState => st.bad) encRoundState encNat
      (fun st => (encRoundState st).length) (fun st => (encRoundState st).length) :=
    encRoundState_bad_inO
  obtain ⟨_, pt_hCnt, pt_dMax, pt_fixPar, pt_lNext, pt_mLo_b, pt_mLo_u⟩ :=
    pt_roundHdrParams q C_nat hq
  obtain ⟨dHCnt, io_hCnt⟩ := pt_hCnt.exists_computableInO_pow
  obtain ⟨dDMax, io_dMax⟩ := pt_dMax.exists_computableInO_pow
  obtain ⟨dFpar, io_fpar⟩ := pt_fixPar.exists_computableInO_pow
  obtain ⟨cfpar, dfpar_out, hcfpar⟩ := pt_fixPar.polyBounded_length.exists_le
  obtain ⟨dLNext, io_lNext⟩ := pt_lNext.exists_computableInO_pow
  obtain ⟨dMLo, io_mLo⟩ := pt_mLo_b.exists_computableInO_pow
  obtain ⟨dMLoU, io_mLoU⟩ := pt_mLo_u.exists_computableInO_pow
  obtain ⟨dHS, io_HS⟩ := computableInO_heavyStage
  obtain ⟨cHS, dHS_b, hHS_b⟩ := heavyStage_bounds
  obtain ⟨dFS, io_FS⟩ := computableInO_fixStage
  obtain ⟨cFS, dFS_b, hFS_b⟩ := fixStage_bounds
  have pt_fltG : ComputableInPolyTime
      (fun p : ℕ × FormulaNode => if decide (leafCountToks p.2.toks ≤ p.1) then [p.2] else [])
      (encProd encUnary encFormulaNode) (encList encFormulaNode) :=
    (unary_le.comp ((pt_leafCountToks.comp
      (encFormulaNode_toks_polyTime (snd encUnary encFormulaNode))).prod
      (fst encUnary encFormulaNode))).ite
      ((snd encUnary encFormulaNode).cons' (ComputableInPolyTime.const []))
      (ComputableInPolyTime.const [])
  have pt_fltB : ComputableInPolyTime
      (fun p : ℕ × FormulaNode => if decide (p.1 < leafCountToks p.2.toks) then [p.2] else [])
      (encProd encUnary encFormulaNode) (encList encFormulaNode) :=
    (unary_lt.comp ((fst encUnary encFormulaNode).prod
      (pt_leafCountToks.comp (encFormulaNode_toks_polyTime (snd encUnary encFormulaNode))))).ite
      ((snd encUnary encFormulaNode).cons' (ComputableInPolyTime.const []))
      (ComputableInPolyTime.const [])
  obtain ⟨dFG, io_fltG⟩ := computableInO_streamFlatMapWith _ pt_fltG
  obtain ⟨dFB, io_fltB⟩ := computableInO_streamFlatMapWith _ pt_fltB
  have pt_att1 : ComputableInPolyTime
      (fun p : FormulaNode => (⟨p.vars, p.toks, 1⟩ : WeightedNode))
      encFormulaNode encWeightedNode :=
    encWeightedNode_mk_polyTime (encFormulaNode_vars_polyTime id')
      (encFormulaNode_toks_polyTime id') (ComputableInPolyTime.const 1)
  obtain ⟨dAtt, io_att1⟩ := ComputableInO.streamMap pt_att1
  obtain ⟨dBF, io_BF⟩ := computableInO_bruteForceWeighted
  obtain ⟨dAdd, io_add⟩ := binary_add.exists_computableInO_pow
  have co_light := io_HS.comp
    (encHeavyStageIn_mk_inO (io_hCnt.comp co_hdr) (io_dMax.comp co_hdr) co_good)
  have co_reass := io_FS.comp (encFixStageIn_mk_inO (io_fpar.comp co_hdr) co_light)
  have co_goodN := (io_fltG.comp ((io_lNext.comp co_hdr).prod co_reass)).of_enc_eq fun st =>
    congrArg (encList encFormulaNode) (by
      simp only [Function.comp_apply, roundHdr]
      exact list_filter_eq_flatMap_ite _ _)
  have co_badN := (io_fltB.comp ((io_lNext.comp co_hdr).prod co_reass)).of_enc_eq fun st =>
    congrArg (encList encFormulaNode) (by
      simp only [Function.comp_apply, roundHdr]
      exact list_filter_eq_flatMap_ite _ _)
  have co_badSat := io_BF.comp ((io_mLo.comp co_hdr).prod (io_att1.comp co_badN))
  have co_badTot := io_add.comp (co_bad.prod co_badSat)
  have co_else : ComputableInO (shrinkRoundElse q C_nat) encRoundState encRoundState _ _ :=
    (encRoundState_mk_inO co_env (io_mLoU.comp co_hdr) (io_lNext.comp co_hdr)
      co_goodN co_badTot).of_enc_eq fun _ => rfl
  let E := dHCnt + dDMax + dFpar + dLNext + dMLo + dMLoU + dHS + dFS + dFG + dFB +
    dAtt + dBF + dAdd + 2
  let D1 := dHS_b + 1
  let D2 := dfpar_out + D1
  let D3 := D2 * (dFS_b + 1) + 2
  let D := D3 * E + 2
  let C1 := cHS * 20 ^ D1 + 10
  let C2 := cfpar + C1 + 10
  let C3 := cFS * (2 * C2) ^ dFS_b + C2 + 10
  let K := (20 * C3 + 20 * (3 * C_nat + 32) + 20) ^ E
  have hbounds : ∀ st : RoundState,
      let H := (encRoundHdr (roundHdr st)).length
      let M := listMax (fun r => (encFormulaNode r).length) st.good
      let S := H + M + st.good.length.size + (encNat st.bad).length
      let W := roundElseWork q C_nat st
      let P := K * ((W + 1) * (S + 1) ^ D)
      let nCur := st.nCur
      let lCur := st.lCur
      let hCnt := nCur / 10
      let dMax := 10 * lCur / nCur
      let mLo := (nCur - hCnt) / (2 * 2 ^ talA st.env.n)
      let fCnt := (nCur - hCnt) - mLo
      let bX := 3 * C_nat * lCur / 2 ^ (2 * talA st.env.n - (talA st.env.n / (2 * q) + 1)) + 16
      let lNext := 2 * bX
      let fpar : FixParam := ⟨st.env, bX, mLo, fCnt⟩
      let light := heavyStage ⟨hCnt, dMax, st.good⟩
      let reass := fixStage ⟨fpar, light⟩
      let badN := reass.filter fun p => decide (lNext < leafCountToks p.toks)
      let badW := badN.map fun p => (⟨p.vars, p.toks, 1⟩ : WeightedNode)
      let badSat := bruteForceWeighted mLo badW
      (H + 1) ^ dHCnt ≤ P ∧
      (H + 1) ^ dDMax ≤ P ∧
      (H + 1) ^ dFpar ≤ P ∧
      (H + 1) ^ dLNext ≤ P ∧
      (H + 1) ^ dMLo ≤ P ∧
      (H + 1) ^ dMLoU ≤ P ∧
      (encHeavyStageIn ⟨hCnt, dMax, st.good⟩).length ≤ 2 * (encRoundState st).length + 4 * P ∧
      (hCnt + 1) * (st.good.length * 2 ^ hCnt + 1) * (hCnt + dMax + M + 1) ^ dHS ≤ P ∧
      (st.good.length * 2 ^ hCnt + 1) * (hCnt + dMax + M + 1) ^ dHS ≤ P ∧
      (encFixStageIn ⟨fpar, light⟩).length ≤ 10 * P ∧
      (fCnt + 1) * (light.length * 2 ^ fCnt + 1) *
        ((encFixParam fpar).length +
          listMax (fun r => (encFormulaNode r).length) light + 1) ^ dFS ≤ P ∧
      (light.length * 2 ^ fCnt + 1) *
        ((encFixParam fpar).length +
          listMax (fun r => (encFormulaNode r).length) light + 1) ^ dFS ≤ P ∧
      (encProd encUnary (encList encFormulaNode) (lNext, reass)).length ≤ 10 * P ∧
      (reass.length + 1) * ((encUnary lNext).length +
        listMax (fun r => (encFormulaNode r).length) reass + 1) ^ dFG ≤ P ∧
      (reass.length + 1) * ((encUnary lNext).length +
        listMax (fun r => (encFormulaNode r).length) reass + 1) ^ dFB ≤ P ∧
      (encList encFormulaNode badN).length ≤ 5 * P ∧
      (badN.length + 1) * (listMax (fun r => (encFormulaNode r).length) badN + 1) ^ dAtt ≤ P ∧
      (encProd encNat (encList encWeightedNode) (mLo, badW)).length ≤ 10 * P ∧
      (mLo + 1) * (badW.length * 2 ^ mLo + 1) *
        (mLo + badW.length.size +
          listMax (fun q => (encWeightedNode q).length) badW + 1) ^ dBF ≤ P ∧
      (badW.length * 2 ^ mLo + 1) *
        (mLo + badW.length.size +
          listMax (fun q => (encWeightedNode q).length) badW + 1) ^ dBF ≤ P ∧
      ((encProd encNat encNat (st.bad, badSat)).length + 1) ^ dAdd ≤ P := by
    intro st H M S W P nCur lCur hCnt dMax mLo fCnt bX lNext fpar light reass badN badW badSat
    have hE2 : 2 ≤ E := by dsimp [E]; omega
    have hD3_ge2 : 2 ≤ D3 := by dsimp [D3]; omega
    have hK_base : 20 * C3 + 20 * (3 * C_nat + 32) + 20 ≥ 20 := by omega
    have hK_pos : 1 ≤ K := Nat.one_le_pow _ _ (by omega)
    have hbase_le : ∀ {X e : ℕ}, e ≤ E → X ≤ (20 * C3 + 20 * (3 * C_nat + 32) + 20) * (S + 1) ^ D3 →
        X ^ e ≤ K * (S + 1) ^ D := fun {X e} he hX => by
      have h1 := Nat.pow_le_pow_left hX e
      rw [Nat.mul_pow, ← pow_mul] at h1
      have h2 : D3 * e ≤ D := by dsimp [D]; have := Nat.mul_le_mul_left D3 he; omega
      exact h1.trans (Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) he)
        (Nat.pow_le_pow_right (Nat.succ_pos _) h2))
    have hmulP : ∀ {A : ℕ}, A ≤ K * (S + 1) ^ D → A ≤ P := fun {A} hA =>
      hA.trans (by
        dsimp only [P]
        calc K * (S + 1) ^ D = K * (1 * (S + 1) ^ D) := by rw [Nat.one_mul]
          _ ≤ K * ((W + 1) * (S + 1) ^ D) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.succ_pos _)))
    have hH_pow : ∀ e ≤ E, (H + 1) ^ e ≤ P := fun e he => hmulP (hbase_le he (by
      have h1 : S + 1 ≤ (S + 1) ^ D3 := Nat.le_self_pow (by omega) _
      have h2 : H + 1 ≤ S + 1 := by dsimp [S]; omega
      exact (h2.trans h1).trans (Nat.le_mul_of_pos_left _ (by omega))))
    have hW_eq : W = st.good.length * 2 ^ (nCur - mLo) + badN.length * 2 ^ mLo := rfl
    have hH_len : H = 2 * (encRoundEnv st.env).length + 1 +
        (2 * (encUnary nCur).length + 1 + (encUnary lCur).length) := by
      simp only [H, nCur, lCur, roundHdr, encRoundHdr_apply, encRoundHdrFields, length_encProd]
    have hnCur_le_H : nCur ≤ H := by
      have : (encUnary nCur).length ≤ H := by omega
      simpa only [encUnary_apply, List.length_replicate] using this
    have hlCur_le_H : lCur ≤ H := by
      have : (encUnary lCur).length ≤ H := by omega
      simpa only [encUnary_apply, List.length_replicate] using this
    have hhCnt_le_H : hCnt ≤ H := (Nat.div_le_self _ _).trans hnCur_le_H
    have hmLo_le_H : mLo ≤ H := ((Nat.div_le_self _ _).trans (Nat.sub_le _ _)).trans hnCur_le_H
    have hfCnt_le_H : fCnt ≤ H := ((Nat.sub_le _ _).trans (Nat.sub_le _ _)).trans hnCur_le_H
    have hdMax_le : dMax ≤ 10 * H := (Nat.div_le_self _ _).trans (by omega)
    have hbX_le : bX ≤ 3 * C_nat * H + 16 :=
      Nat.add_le_add_right ((Nat.div_le_self _ _).trans
        (Nat.mul_le_mul_left (3 * C_nat) hlCur_le_H)) 16
    have hlNext_le : lNext ≤ (6 * C_nat + 32) * (H + 1) := by
      dsimp only [lNext]
      have h1 : (6 * C_nat + 32) * (H + 1) = 6 * C_nat * H + 6 * C_nat + 32 * H + 32 := by ring
      have h2 : 2 * (3 * C_nat * H) = 6 * C_nat * H := by ring
      omega
    have hsum_hf : hCnt + fCnt = nCur - mLo := by
      dsimp only [hCnt, fCnt, mLo]
      have h1 : nCur / 10 ≤ nCur := Nat.div_le_self _ _
      have h2 : (nCur - nCur / 10) / (2 * 2 ^ talA st.env.n) ≤ nCur - nCur / 10 :=
        Nat.div_le_self _ _
      omega
    obtain ⟨hlight_len, hlight_el⟩ := hHS_b ⟨hCnt, dMax, st.good⟩
    have hlight_lenW : light.length ≤ W := by
      rw [hW_eq]
      exact hlight_len.trans ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide)
        (by omega : hCnt ≤ nCur - mLo))).trans (Nat.le_add_right _ _))
    have hlight_max : listMax (fun r => (encFormulaNode r).length) light ≤ C1 * (S + 1) ^ D1 := by
      refine listMax_le fun r hr => ?_
      have h1 := hlight_el r hr
      have hbase : hCnt + dMax + M + 1 ≤ 20 * (S + 1) := by dsimp [S]; omega
      calc (encFormulaNode r).length
          ≤ cHS * (hCnt + dMax + M + 1) ^ dHS_b := h1
        _ ≤ cHS * (20 * (S + 1)) ^ dHS_b := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbase _)
        _ = cHS * 20 ^ dHS_b * (S + 1) ^ dHS_b := by rw [Nat.mul_pow, Nat.mul_assoc]
        _ ≤ C1 * (S + 1) ^ D1 := Nat.mul_le_mul
            ((Nat.mul_le_mul_left cHS
              (Nat.pow_le_pow_right (by decide) (by dsimp [D1]; omega))).trans
              (Nat.le_add_right _ _))
            (Nat.pow_le_pow_right (Nat.succ_pos _) (by dsimp [D1]; omega))
    have hfpar_len : (encFixParam fpar).length ≤ cfpar * (S + 1) ^ D2 := by
      have h1 := hcfpar (roundHdr st)
      have h2 : H + 1 ≤ S + 1 := by dsimp [S]; omega
      calc (encFixParam fpar).length ≤ cfpar * (H + 1) ^ dfpar_out := h1
        _ ≤ cfpar * (S + 1) ^ D2 := Nat.mul_le_mul_left _
            ((Nat.pow_le_pow_left h2 _).trans
              (Nat.pow_le_pow_right (Nat.succ_pos _) (by dsimp [D2]; omega)))
    have hFS_arg : (encFixParam fpar).length +
        listMax (fun r => (encFormulaNode r).length) light + 1 ≤ C2 * (S + 1) ^ D2 := by
      have h1 : (S + 1) ^ D1 ≤ (S + 1) ^ D2 :=
        Nat.pow_le_pow_right (Nat.succ_pos _) (by dsimp [D2]; omega)
      have h2 : 1 ≤ (S + 1) ^ D2 := Nat.one_le_pow _ _ (Nat.succ_pos _)
      have h3 : listMax (fun r => (encFormulaNode r).length) light ≤ C1 * (S + 1) ^ D2 :=
        hlight_max.trans (Nat.mul_le_mul_left _ h1)
      have hadd : C2 * (S + 1) ^ D2 =
          cfpar * (S + 1) ^ D2 + C1 * (S + 1) ^ D2 + 10 * (S + 1) ^ D2 := by
        dsimp only [C2]; rw [Nat.add_mul, Nat.add_mul]
      omega
    obtain ⟨hreass_len, hreass_el⟩ := hFS_b ⟨fpar, light⟩
    have hreass_lenN : reass.length ≤ st.good.length * 2 ^ (nCur - mLo) := by
      calc reass.length ≤ light.length * 2 ^ fCnt := hreass_len
        _ ≤ (st.good.length * 2 ^ hCnt) * 2 ^ fCnt := Nat.mul_le_mul_right _ hlight_len
        _ = st.good.length * (2 ^ hCnt * 2 ^ fCnt) := Nat.mul_assoc _ _ _
        _ = st.good.length * 2 ^ (nCur - mLo) := by rw [← pow_add, hsum_hf]
    have hreass_lenW : reass.length ≤ W := by
      rw [hW_eq]; exact hreass_lenN.trans (Nat.le_add_right _ _)
    have hreass_max : listMax (fun r => (encFormulaNode r).length) reass ≤ C3 * (S + 1) ^ D3 := by
      refine listMax_le fun r hr => ?_
      have h1 := hreass_el r hr
      have h2 : (encFixParam fpar).length + listMax (fun r => (encFormulaNode r).length) light + 1 ≤
          2 * C2 * (S + 1) ^ D2 :=
        hFS_arg.trans (Nat.mul_le_mul_right _ (by omega))
      calc (encFormulaNode r).length
          ≤ cFS * (2 * C2 * (S + 1) ^ D2) ^ dFS_b :=
            h1.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2 _))
        _ = cFS * (2 * C2) ^ dFS_b * (S + 1) ^ (D2 * dFS_b) := by
            rw [Nat.mul_pow, ← pow_mul, Nat.mul_assoc]
        _ ≤ C3 * (S + 1) ^ D3 := Nat.mul_le_mul (by dsimp [C3]; omega)
            (Nat.pow_le_pow_right (Nat.succ_pos _) (by
              have : D2 * dFS_b ≤ D2 * (dFS_b + 1) := Nat.mul_le_mul_left _ (Nat.le_succ _)
              dsimp only [D3]; omega))
    have hbadN_len : badN.length ≤ reass.length := List.length_filter_le _ _
    have hbadN_lenW : badN.length ≤ W := hbadN_len.trans hreass_lenW
    have hbadN_max : listMax (fun r => (encFormulaNode r).length) badN ≤ C3 * (S + 1) ^ D3 :=
      (listMax_le fun r hr =>
        le_listMax (f := fun r => (encFormulaNode r).length) (List.mem_filter.1 hr).1).trans
        hreass_max
    have hbadW_len : badW.length = badN.length := List.length_map ..
    have hbadW_max : listMax (fun q => (encWeightedNode q).length) badW ≤
        3 * C3 * (S + 1) ^ D3 := by
      refine listMax_le fun q hq => ?_
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hq
      have hrm : (encFormulaNode r).length ≤ C3 * (S + 1) ^ D3 :=
        (le_listMax (f := fun r => (encFormulaNode r).length) hr).trans hbadN_max
      have h1 : 1 ≤ (S + 1) ^ D3 := Nat.one_le_pow _ _ (Nat.succ_pos _)
      have hC3 : 10 ≤ C3 := by dsimp [C3]; omega
      have hC3_pos : 2 ≤ C3 * (S + 1) ^ D3 := by
        have := Nat.mul_le_mul hC3 h1; omega
      have hp1 : (encWeightedNode ⟨r.vars, r.toks, 1⟩).length =
          2 * (encList encNat r.vars).length + 1 +
            (2 * (encNnfToks r.toks).length + 1 + (encNat 1).length) := by
        simp only [encWeightedNode_apply, encWeightedNodeFields, length_encProd]
      have hp2 : (encFormulaNode r).length =
          2 * (encList encNat r.vars).length + 1 + (encNnfToks r.toks).length := by
        simp only [encFormulaNode_apply, encFormulaNodeFields, length_encProd]
      rw [encNat_apply, Nat.size_eq_bits_len, Nat.size_one] at hp1
      have h3m : 3 * C3 * (S + 1) ^ D3 = 2 * (C3 * (S + 1) ^ D3) + C3 * (S + 1) ^ D3 := by
        rw [Nat.mul_assoc]; omega
      omega
    have hbadN_size : badN.length.size ≤ st.good.length.size + nCur :=
      size_le_add_of_le_mul_two_pow ((hbadN_len.trans hreass_lenN).trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))))
    have hbadSat_size : (encNat badSat).length ≤ st.good.length.size + nCur + mLo := by
      rw [encNat_apply, Nat.size_eq_bits_len]
      have : badSat.size ≤ badN.length.size + mLo :=
        size_le_add_of_le_mul_two_pow (bruteForceWeighted_le_unit mLo badN)
      omega
    have hS1_D3 : S + 1 ≤ (S + 1) ^ D3 := Nat.le_self_pow (by omega) _
    have h1_D3 : 1 ≤ (S + 1) ^ D3 := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have hD_sub : D3 * E + 1 ≤ D := by dsimp [D]; omega
    have hWS_pow : ∀ {M1 N1 e : ℕ}, N1 ≤ W → e ≤ E →
        M1 ≤ (20 * C3 + 20 * (3 * C_nat + 32) + 20) * (S + 1) ^ D3 →
        (S + 1) * ((N1 + 1) * M1 ^ e) ≤ P := fun hN1 he hM1 =>
      poly_ws_pow (by omega) hN1 he hD_sub hM1
    have hWS_pow0 : ∀ {M1 N1 e : ℕ}, N1 ≤ W → e ≤ E →
        M1 ≤ (20 * C3 + 20 * (3 * C_nat + 32) + 20) * (S + 1) ^ D3 →
        (N1 + 1) * M1 ^ e ≤ P := fun hN1 he hM1 =>
      (Nat.le_mul_of_pos_left _ (Nat.succ_pos S)).trans (hWS_pow hN1 he hM1)
    have hW_big : ∀ {A : ℕ}, A ≤ 3 * C3 * (S + 1) ^ D3 → W * (2 * A + 1) ≤ 2 * P := fun hA =>
      poly_w_big ((show 3 * C3 + 1 ≤ 20 * C3 + 20 * (3 * C_nat + 32) + 20 by omega).trans
          (Nat.le_self_pow (by omega) _))
        (by have : D3 ≤ D3 * E := Nat.le_mul_of_pos_right D3 (by omega); dsimp [D]; omega) hA
    have hB_le_P : ∀ {X : ℕ}, X ≤ (20 * C3 + 20 * (3 * C_nat + 32) + 20) * (S + 1) ^ D3 →
        X ≤ P := fun hX => by
      have h1 := hbase_le (show 1 ≤ E by omega) hX; rw [pow_one] at h1; exact hmulP h1
    have hD2_D3 : D2 ≤ D3 := by
      have : D2 ≤ D2 * (dFS_b + 1) := Nat.le_mul_of_pos_right D2 (Nat.succ_pos _)
      dsimp only [D3]; omega
    have h1P : 1 ≤ P := hB_le_P (h1_D3.trans (Nat.le_mul_of_pos_left _ (by omega)))
    have hmulB : ∀ a : ℕ, a ≤ 20 * C3 + 20 * (3 * C_nat + 32) + 20 →
        a * (S + 1) ^ D3 ≤ (20 * C3 + 20 * (3 * C_nat + 32) + 20) * (S + 1) ^ D3 :=
      fun _ ha => Nat.mul_le_mul_right _ ha
    have hN_hs : st.good.length * 2 ^ hCnt ≤ W := by
      rw [hW_eq]
      exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide)
        (by omega : hCnt ≤ nCur - mLo))).trans (Nat.le_add_right _ _)
    have hM_hs : hCnt + dMax + M + 1 ≤ (20 * C3 + 20 * (3 * C_nat + 32) + 20) * (S + 1) ^ D3 :=
      ((show hCnt + dMax + M + 1 ≤ 20 * (S + 1) by dsimp [S]; omega).trans
        (Nat.mul_le_mul_left 20 hS1_D3)).trans (hmulB 20 (by omega))
    have hN_fs : light.length * 2 ^ fCnt ≤ W := by
      rw [hW_eq]
      calc light.length * 2 ^ fCnt ≤ (st.good.length * 2 ^ hCnt) * 2 ^ fCnt :=
            Nat.mul_le_mul_right _ hlight_len
        _ = st.good.length * 2 ^ (nCur - mLo) := by rw [Nat.mul_assoc, ← pow_add, hsum_hf]
        _ ≤ _ := Nat.le_add_right _ _
    have hM_fs : (encFixParam fpar).length +
        listMax (fun r => (encFormulaNode r).length) light + 1 ≤
        (20 * C3 + 20 * (3 * C_nat + 32) + 20) * (S + 1) ^ D3 :=
      (hFS_arg.trans (Nat.mul_le_mul (by dsimp [C3]; omega)
        (Nat.pow_le_pow_right (Nat.succ_pos _) hD2_D3))).trans (hmulB C3 (by omega))
    have hM_flt : (encUnary lNext).length + listMax (fun r => (encFormulaNode r).length) reass + 1 ≤
        (20 * C3 + 20 * (3 * C_nat + 32) + 20) * (S + 1) ^ D3 := by
      rw [encUnary_apply, List.length_replicate]
      have h2 := hlNext_le.trans (Nat.mul_le_mul_left _
        ((by dsimp [S]; omega : H + 1 ≤ S + 1).trans hS1_D3))
      have hadd : (6 * C_nat + 32 + C3 + 1) * (S + 1) ^ D3 =
          (6 * C_nat + 32) * (S + 1) ^ D3 + C3 * (S + 1) ^ D3 + (S + 1) ^ D3 := by
        rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
      exact (by omega : lNext + listMax (fun r => (encFormulaNode r).length) reass + 1 ≤
        (6 * C_nat + 32 + C3 + 1) * (S + 1) ^ D3).trans (hmulB _ (by omega))
    have hN_bf : badW.length * 2 ^ mLo ≤ W := by rw [hbadW_len, hW_eq]; exact Nat.le_add_left _ _
    have hM_bf : mLo + badW.length.size + listMax (fun q => (encWeightedNode q).length) badW + 1 ≤
        (20 * C3 + 20 * (3 * C_nat + 32) + 20) * (S + 1) ^ D3 := by
      rw [hbadW_len]
      have h0 : mLo + badN.length.size + 1 ≤ 4 * (S + 1) ^ D3 :=
        (show mLo + badN.length.size + 1 ≤ 4 * (S + 1) by dsimp [S]; omega).trans
          (Nat.mul_le_mul_left 4 hS1_D3)
      have hadd : (3 * C3 + 4) * (S + 1) ^ D3 = 3 * C3 * (S + 1) ^ D3 + 4 * (S + 1) ^ D3 := by
        rw [Nat.add_mul]
      exact (by omega : mLo + badN.length.size +
        listMax (fun q => (encWeightedNode q).length) badW + 1 ≤
        (3 * C3 + 4) * (S + 1) ^ D3).trans (hmulB _ (by omega))
    refine ⟨hH_pow dHCnt (by dsimp [E]; omega), hH_pow dDMax (by dsimp [E]; omega),
      hH_pow dFpar (by dsimp [E]; omega),
      hH_pow dLNext (by dsimp [E]; omega), hH_pow dMLo (by dsimp [E]; omega),
      hH_pow dMLoU (by dsimp [E]; omega), ?_,
      (by rw [Nat.mul_assoc]
          exact (Nat.mul_le_mul_right _ (by dsimp [S]; omega : hCnt + 1 ≤ S + 1)).trans
            (hWS_pow hN_hs (by dsimp [E]; omega) hM_hs)),
      hWS_pow0 hN_hs (by dsimp [E]; omega) hM_hs, ?_,
      (by rw [Nat.mul_assoc]
          exact (Nat.mul_le_mul_right _ (by dsimp [S]; omega : fCnt + 1 ≤ S + 1)).trans
            (hWS_pow hN_fs (by dsimp [E]; omega) hM_fs)),
      hWS_pow0 hN_fs (by dsimp [E]; omega) hM_fs, ?_,
      hWS_pow0 hreass_lenW (by dsimp [E]; omega) hM_flt,
      hWS_pow0 hreass_lenW (by dsimp [E]; omega) hM_flt, ?_, ?_, ?_,
      (by rw [Nat.mul_assoc]
          exact (Nat.mul_le_mul_right _ (by dsimp [S]; omega : mLo + 1 ≤ S + 1)).trans
            (hWS_pow hN_bf (by dsimp [E]; omega) hM_bf)),
      hWS_pow0 hN_bf (by dsimp [E]; omega) hM_bf, ?_⟩
    · have hlist : (encList encFormulaNode st.good).length ≤ (encRoundState st).length :=
        encRoundState_good_length_le st
      have hhd_le : 2 * hCnt + 2 * dMax + 2 ≤ 24 * (S + 1) ^ D3 :=
        (show 2 * hCnt + 2 * dMax + 2 ≤ 24 * (S + 1) by dsimp [S]; omega).trans
          (Nat.mul_le_mul_left 24 hS1_D3)
      have hP1 : 24 * (S + 1) ^ D3 ≤ P := hB_le_P (hmulB 24 (by omega))
      have hhs : (encHeavyStageIn ⟨hCnt, dMax, st.good⟩).length =
          2 * hCnt + 1 + (2 * dMax + 1 + (encList encFormulaNode st.good).length) := by
        simp only [encHeavyStageIn_apply, encHeavyStageInFields, length_encProd,
          encUnary_apply, List.length_replicate]
      omega
    · have hfp_P : (encFixParam fpar).length ≤ P := hB_le_P
        ((hfpar_len.trans (Nat.mul_le_mul (by dsimp [C3, C2]; omega)
          (Nat.pow_le_pow_right (Nat.succ_pos _) hD2_D3))).trans (hmulB C3 (by omega)))
      have hlight_enc : (encList encFormulaNode light).length ≤ 2 * P := by
        have hlm : listMax (fun r => (encFormulaNode r).length) light ≤ 3 * C3 * (S + 1) ^ D3 :=
          (hlight_max.trans (Nat.mul_le_mul (show C1 ≤ C3 by dsimp [C3, C2]; omega)
            (Nat.pow_le_pow_right (Nat.succ_pos _) (le_trans (by dsimp [D2]; omega) hD2_D3)))).trans
            (Nat.mul_le_mul_right _ (by omega))
        exact ((length_encList_le encFormulaNode light
          (b := listMax (fun r => (encFormulaNode r).length) light) fun r hr =>
          le_listMax (f := fun r => (encFormulaNode r).length) hr).trans
          (Nat.mul_le_mul_right _ hlight_lenW)).trans (hW_big hlm)
      have hfs : (encFixStageIn ⟨fpar, light⟩).length =
          2 * (encFixParam fpar).length + 1 + (encList encFormulaNode light).length := by
        simp only [encFixStageIn_apply, encFixStageInFields, length_encProd]
      omega
    · have hlN_P : (encUnary lNext).length ≤ P := hB_le_P (by
        rw [encUnary_apply, List.length_replicate]
        exact (hlNext_le.trans (Nat.mul_le_mul_left _
          ((by dsimp [S]; omega : H + 1 ≤ S + 1).trans hS1_D3))).trans
          (hmulB (6 * C_nat + 32) (by omega)))
      have hre_enc : (encList encFormulaNode reass).length ≤ 2 * P :=
        ((length_encList_le encFormulaNode reass
          (b := listMax (fun r => (encFormulaNode r).length) reass) fun r hr =>
          le_listMax (f := fun r => (encFormulaNode r).length) hr).trans
          (Nat.mul_le_mul_right _ hreass_lenW)).trans
          (hW_big (hreass_max.trans (Nat.mul_le_mul_right _ (by omega))))
      have hpair := @length_encProd _ _ encUnary (encList encFormulaNode) (lNext, reass)
      dsimp only at hpair; omega
    · exact (((length_encList_le encFormulaNode badN
        (b := listMax (fun r => (encFormulaNode r).length) badN) fun r hr =>
        le_listMax (f := fun r => (encFormulaNode r).length) hr).trans
        (Nat.mul_le_mul_right _ hbadN_lenW)).trans
        (hW_big (hbadN_max.trans (Nat.mul_le_mul_right _ (by omega))))).trans (by omega)
    · have hadd : (C3 + 1) * (S + 1) ^ D3 = C3 * (S + 1) ^ D3 + (S + 1) ^ D3 := by
        rw [Nat.add_mul, Nat.one_mul]
      exact hWS_pow0 hbadN_lenW (by dsimp [E]; omega)
        ((by omega : listMax (fun r => (encFormulaNode r).length) badN + 1 ≤
          (C3 + 1) * (S + 1) ^ D3).trans (hmulB _ (by omega)))
    · have hm_P : (encNat mLo).length ≤ P := hB_le_P (by
        rw [encNat_apply, Nat.size_eq_bits_len]
        exact (((Nat.size_le_self _).trans (by dsimp [S]; omega)).trans hS1_D3).trans
          (Nat.le_mul_of_pos_left _ (by omega)))
      have hbw_enc : (encList encWeightedNode badW).length ≤ 2 * P :=
        ((length_encList_le encWeightedNode badW
          (b := listMax (fun q => (encWeightedNode q).length) badW) fun q hq =>
          le_listMax (f := fun q => (encWeightedNode q).length) hq).trans
          (by rw [hbadW_len]; exact Nat.mul_le_mul_right _ hbadN_lenW)).trans (hW_big hbadW_max)
      have hpair := @length_encProd _ _ encNat (encList encWeightedNode) (mLo, badW)
      dsimp only at hpair; omega
    · have hpair := @length_encProd _ _ encNat encNat (st.bad, badSat)
      dsimp only at hpair
      have h0 : (encProd encNat encNat (st.bad, badSat)).length + 1 ≤ 6 * (S + 1) := by
        have hbs : (encNat badSat).length ≤ st.good.length.size + 2 * H := by omega
        dsimp only [S]; omega
      exact hmulP (hbase_le (by dsimp [E]; omega)
        ((h0.trans (Nat.mul_le_mul_left 6 hS1_D3)).trans (hmulB 6 (by omega))))
  have hdist : ∀ a b c : ℕ, 100 * a * (b + c + 1) = 100 * (a * b) + 100 * (a * c) + 100 * a :=
    fun _ _ _ => by ring
  refine ⟨D, co_else.weaken ⟨100 * K, fun st => ?_⟩ ⟨100 * K, fun st => ?_⟩⟩
  all_goals
    dsimp only [Function.comp_apply, encStateStream, roundHdr]
    obtain ⟨h1a, h1b, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17,
      h18, h19, h20⟩ := hbounds st
    dsimp only [roundHdr] at h1a h1b h2 h3 h4 h5 h6 h7 h8 h9 h10
    dsimp only [roundHdr] at h11 h12 h13 h14 h15 h16 h17 h18 h19 h20
    have hE : (encRoundState st).length ≤ K * (encRoundState st).length :=
      Nat.le_mul_of_pos_left _ (Nat.one_le_pow _ _ (by omega))
    rw [hdist]; omega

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
  have co_hdr : ComputableInO roundHdr encRoundState encRoundHdr
      (fun st => (encRoundState st).length) (fun st => (encRoundState st).length) :=
    (encRoundHdr_mk_inO encRoundState_env_inO encRoundState_nCur_inO
      encRoundState_lCur_inO).weaken
      ⟨3, fun _ => by dsimp only; omega⟩ ⟨3, fun _ => by dsimp only; omega⟩
  obtain ⟨pt_stop, _, _, _, _, _, _⟩ := pt_roundHdrParams q C_nat hq
  obtain ⟨dStop, io_stop⟩ := pt_stop.exists_computableInO_pow
  obtain ⟨dElse, io_else⟩ := computableInO_shrinkRoundElse q C_nat hq
  have co_ite : ComputableInO (shrinkRound q C_nat) encRoundState encRoundState _ _ :=
    ((io_stop.comp co_hdr).ite (ComputableInO.of_eq fun _ => rfl) io_else).of_enc_eq fun _ => rfl
  let D := dStop + dElse
  refine ⟨D, co_ite.weaken ⟨4, fun st => ?_⟩ ⟨4, fun st => ?_⟩⟩
  all_goals
    dsimp only [Function.comp_apply]
    set S := (encRoundHdr (roundHdr st)).length +
      listMax (fun r => (encFormulaNode r).length) st.good +
      st.good.length.size + (encNat st.bad).length
    have hStop : ((encRoundHdr (roundHdr st)).length + 1) ^ dStop ≤
        (roundWork q C_nat st + 1) * (S + 1) ^ D := by
      have h1 : ((encRoundHdr (roundHdr st)).length + 1) ^ dStop ≤ (S + 1) ^ D :=
        (Nat.pow_le_pow_left (by dsimp [S]; omega) dStop).trans
          (Nat.pow_le_pow_right (Nat.succ_pos _) (by dsimp [D]; omega))
      exact h1.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
    by_cases hfl : roundStopFlag q (roundHdr st) = true
    · rw [ite_eq_left hfl]; omega
    · rw [ite_eq_right hfl]
      have hfl_f : roundStopFlag q (roundHdr st) = false := Bool.eq_false_iff.2 hfl
      have hW : roundElseWork q C_nat st = roundWork q C_nat st := by
        unfold roundWork roundElseWork roundBadNext
        rw [hfl_f]; simp only [Bool.false_eq_true, ↓reduceIte]
      have hpow : (S + 1) ^ dElse ≤ (S + 1) ^ D :=
        Nat.pow_le_pow_right (Nat.succ_pos _) (by dsimp [D]; omega)
      have hmul := Nat.mul_le_mul_left (roundWork q C_nat st + 1) hpow
      rw [hW]; omega

private theorem pt_toksKey : ComputableInPolyTime toksKey encNnfToks encBits :=
  bitsAppend (of_eq fun _ => rfl) (ComputableInPolyTime.const [true])

private theorem pt_weightedToKeyTok :
    ComputableInPolyTime
      (fun q : WeightedNode =>
        (toksKey (renameNnfToks q.vars q.toks), renameNnfToks q.vars q.toks))
      encWeightedNode (encProd encBits encNnfToks) := by
  have hrt : ComputableInPolyTime (fun q : WeightedNode => renameNnfToks q.vars q.toks)
      encWeightedNode encNnfToks :=
    (pt_renameNnfToks.comp
      ((encWeightedNode_vars_polyTime id').prod (encWeightedNode_toks_polyTime id'))).of_enc_eq
      fun _ => congrArg encNnfToks (by simp only [Function.comp_apply])
  exact ((pt_toksKey.comp hrt).of_enc_eq fun _ =>
    congrArg encBits (by simp only [Function.comp_apply])).prod hrt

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
  -- Extract inputs in linear `ComputableInO`:
  have co_m : ComputableInO (fun p : FinalIn => p.m) encFinalIn encUnary
      (fun p => (encFinalIn p).length) (fun p => (encFinalIn p).length) := encFinalIn_m_inO
  have co_bKey : ComputableInO (fun p : FinalIn => p.bKey) encFinalIn encUnary
      (fun p => (encFinalIn p).length) (fun p => (encFinalIn p).length) := encFinalIn_bKey_inO
  have co_nT : ComputableInO (fun p : FinalIn => p.state.nCur) encFinalIn encUnary
      (fun p => (encFinalIn p).length) (fun p => (encFinalIn p).length) :=
    (encRoundState_nCur_inO.comp encFinalIn_state_inO).weaken
      ⟨2, fun p => by dsimp only [Function.comp_apply]; have := encFinalIn_state_length_le p; omega⟩
      ⟨2, fun p => by dsimp only [Function.comp_apply]; have := encFinalIn_state_length_le p; omega⟩
  have co_good : ComputableInO (fun p : FinalIn => p.state.good) encFinalIn (encList encFormulaNode)
      (fun p => (encFinalIn p).length) (fun p => (encFinalIn p).length) :=
    (encRoundState_good_inO.comp encFinalIn_state_inO).weaken
      ⟨2, fun p => by dsimp only [Function.comp_apply]; have := encFinalIn_state_length_le p; omega⟩
      ⟨2, fun p => by dsimp only [Function.comp_apply]; have := encFinalIn_state_length_le p; omega⟩
  have co_bad : ComputableInO (fun p : FinalIn => p.state.bad) encFinalIn encNat
      (fun p => (encFinalIn p).length) (fun p => (encFinalIn p).length) :=
    (encRoundState_bad_inO.comp encFinalIn_state_inO).weaken
      ⟨2, fun p => by dsimp only [Function.comp_apply]; have := encFinalIn_state_length_le p; omega⟩
      ⟨2, fun p => by dsimp only [Function.comp_apply]; have := encFinalIn_state_length_le p; omega⟩
  -- Step 1: `leaves := branchWeightedPass^[nT - m] (goodT.map fun p => ⟨p.vars, p.toks, 1⟩)`
  obtain ⟨dSub, io_sub⟩ := (unary_to_binary.comp unary_sub).exists_computableInO_pow
  have co_cnt := io_sub.comp (co_nT.prod co_m)
  have pt_att1 : ComputableInPolyTime
      (fun q : FormulaNode => (⟨q.vars, q.toks, 1⟩ : WeightedNode))
      encFormulaNode encWeightedNode :=
    encWeightedNode_mk_polyTime (encFormulaNode_vars_polyTime id')
      (encFormulaNode_toks_polyTime id') (ComputableInPolyTime.const 1)
  obtain ⟨dAtt, io_att1⟩ := ComputableInO.streamMap pt_att1
  have co_init := io_att1.comp co_good
  obtain ⟨dp, co_step⟩ := computableInO_streamPass pt_branchWeightedStep
  -- Size invariant on `branchWeightedPass^[k] (goodT.map fun q => ⟨q.vars, q.toks, 1⟩)`:
  let Mfn : FinalIn → ℕ := fun p => listMax (fun r => (encFormulaNode r).length) p.state.good
  let Bw : FinalIn → ℕ := fun p => 16 * (2 * Mfn p + 14) ^ 2
  have hleaves_enc : ∀ (p : FinalIn) (k : ℕ), k ≤ p.state.nCur - p.m →
      (branchWeightedPass^[k] (p.state.good.map fun q => ⟨q.vars, q.toks, 1⟩)).length ≤
        p.state.good.length * 2 ^ (p.state.nCur - p.m) ∧
      ∀ q ∈ branchWeightedPass^[k] (p.state.good.map fun q => ⟨q.vars, q.toks, 1⟩),
        (encWeightedNode q).length ≤ Bw p := by
    intro p k hk
    have hL : ∀ q ∈ p.state.good.map (fun r => (⟨r.vars, r.toks, 1⟩ : WeightedNode)),
        q.vars.length ≤ Mfn p + 1 ∧ (∀ u ∈ q.vars, (encNat u).length ≤ Mfn p + 1) ∧
        q.toks.length ≤ Mfn p + 1 ∧ (∀ t ∈ q.toks, (encNnfTok t).length ≤ Mfn p + 1) ∧
        (encNat q.weight).length ≤ Mfn p + 1 := by
      intro q hq
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hq
      have hrm : (encFormulaNode r).length ≤ Mfn p :=
        le_listMax (f := fun x => (encFormulaNode x).length) hr
      have h1 : (encList encNat r.vars).length ≤ Mfn p :=
        (encFormulaNode_vars_length_le r).trans hrm
      have h2 : (encNnfToks r.toks).length ≤ Mfn p :=
        (encFormulaNode_toks_length_le r).trans hrm
      exact ⟨((SizedListEncoding.length_le (encA := encNat) (encL := encList encNat) _).trans
          h1).trans (Nat.le_succ _),
        fun u hu => ((SizedListEncoding.length_elem_le (encA := encNat) (encL := encList encNat)
          _ u hu).trans h1).trans (Nat.le_succ _),
        ((SizedListEncoding.length_le (encA := encNnfTok) (encL := encNnfToks) _).trans h2).trans
          (Nat.le_succ _),
        fun t ht => ((SizedListEncoding.length_elem_le (encA := encNnfTok) (encL := encNnfToks)
          _ t ht).trans h2).trans (Nat.le_succ _),
        by rw [encNat_apply, Nat.size_eq_bits_len, Nat.size_one]; omega⟩
    obtain ⟨hl, hall⟩ := branchWeightedPass_inv _ (Mfn p + 1) (Mfn p + 1) hL k
    rw [List.length_map] at hl
    refine ⟨hl.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hk)), fun q hq => ?_⟩
    obtain ⟨h1, h2, h3, h4, h5⟩ := hall q hq
    have e1 : (encList encNat q.vars).length ≤ (Mfn p + 1) * (2 * (Mfn p + 1) + 1) :=
      (length_encList_le encNat q.vars (b := Mfn p + 1) h2).trans (Nat.mul_le_mul_right _ h1)
    have e2 : (encNnfToks q.toks).length ≤ (Mfn p + 2) * (2 * (Mfn p + 12) + 1) :=
      (length_encList_le encNnfTok q.toks (b := Mfn p + 12) fun t ht =>
        (h4 t ht).trans (by omega)).trans (Nat.mul_le_mul_right _ (by omega))
    have hp1 : (encWeightedNode q).length =
        2 * (encList encNat q.vars).length + 1 +
          (2 * (encNnfToks q.toks).length + 1 + (encNat q.weight).length) := by
      simp only [encWeightedNode_apply, encWeightedNodeFields, length_encProd]
    dsimp only [Bw]
    nlinarith only [hp1, e1, e2, h5]
  have co_leaves : ComputableInO
      (fun p : FinalIn =>
        branchWeightedPass^[p.state.nCur - p.m] (p.state.good.map fun q => ⟨q.vars, q.toks, 1⟩))
      encFinalIn (encList encWeightedNode) _ _ :=
    (computableInO_iterPass (pass := branchWeightedPass) co_cnt co_init co_step
      hleaves_enc).of_enc_eq fun _ => rfl
  -- Step 2: `keyed := leaves.map (rename + toksKey)`
  obtain ⟨dKey, io_key⟩ := ComputableInO.streamMap pt_weightedToKeyTok
  obtain ⟨cKey, dKey_b, hcKey⟩ := pt_weightedToKeyTok.polyBounded_length.exists_le
  have co_keyed := io_key.comp co_leaves
  -- Step 3: `sorted := radixSortLSB bKey keyed`
  obtain ⟨dBin, io_bin⟩ := unary_to_binary.exists_computableInO_pow
  have co_bKey_b := io_bin.comp co_bKey
  let Mk : FinalIn → ℕ := fun p => cKey * (Bw p + 1) ^ dKey_b
  obtain ⟨dRS, co_sorted⟩ := computableInO_radixSortLSB co_bKey_b co_keyed (M := Mk)
    fun p kt hkt => by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hkt
      have hqm := (hleaves_enc p (p.state.nCur - p.m) le_rfl).2 q hq
      exact (hcKey q).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
  -- Step 4: `uniq := dedupSorted sorted`
  obtain ⟨dDed, io_ded⟩ := computableInO_dedupSorted
  have co_uniq : ComputableInO (fun p : FinalIn => talFinalUniq p.m p.bKey p.state)
      encFinalIn (encList (encProd encNnfToks encNat)) _ _ :=
    (io_ded.comp co_sorted).of_enc_eq fun _ => rfl
  -- Step 5: attach `List.range m` to every element of `uniq`
  have pt_attM : ComputableInPolyTime
      (fun q : ℕ × (List NnfTok × ℕ) => [(⟨List.range q.1, q.2.1, q.2.2⟩ : WeightedNode)])
      (encProd encUnary (encProd encNnfToks encNat)) (encList encWeightedNode) :=
    (encWeightedNode_mk_polyTime ((reencodeList range unary_to_binary).comp (fst encUnary _))
      (snd encUnary _).fst' (snd encUnary _).snd').cons' (ComputableInPolyTime.const [])
  obtain ⟨dAttM, io_attM⟩ := computableInO_streamFlatMapWith _ pt_attM
  have co_wU : ComputableInO
      (fun p : FinalIn =>
        (talFinalUniq p.m p.bKey p.state).map fun u => (⟨List.range p.m, u.1, u.2⟩ : WeightedNode))
      encFinalIn (encList encWeightedNode) _ _ :=
    (io_attM.comp (co_m.prod co_uniq)).of_enc_eq fun p => congrArg (encList encWeightedNode)
      (List.map_eq_flatMap ..)
  -- Step 6: `bruteForceWeighted m wU` + add `badAcc`
  have co_m_b := io_bin.comp co_m
  obtain ⟨dBF, io_bf⟩ := computableInO_bruteForceWeighted
  have co_bf := io_bf.comp (co_m_b.prod co_wU)
  obtain ⟨dAdd, io_add⟩ := binary_add.exists_computableInO_pow
  have co_tot : ComputableInO (fun p : FinalIn => talFinalStage p.m p.bKey p.state)
      encFinalIn encNat _ _ :=
    (io_add.comp (co_bad.prod co_bf)).of_enc_eq fun _ => rfl
  -- Uniform polynomial exponent absorbing all steps:
  let E := dSub + dAtt + dp + dKey + dBin + dRS + dDed + dAttM + dBF + dAdd + 2
  let Dk := 2 * dKey_b + 3
  let D := Dk * E + 2
  let Ck := cKey * (16 * 16 ^ 2 + 2) ^ dKey_b + 5000
  let K := (20 * Ck) ^ E
  have hmain : ∀ p : FinalIn,
      let L_len := p.state.good.length * 2 ^ (p.state.nCur - p.m)
      let U_len := (talFinalUniq p.m p.bKey p.state).length
      let S := p.m + p.bKey + p.state.nCur + p.state.good.length.size +
        Mfn p + (encNat p.state.bad).length
      let W := L_len + U_len * 2 ^ p.m
      let P := K * ((W + 1) * (S + 1) ^ D)
      let leaves := branchWeightedPass^[p.state.nCur - p.m]
        (p.state.good.map fun q => ⟨q.vars, q.toks, 1⟩)
      let keyed := leaves.map fun q =>
        (toksKey (renameNnfToks q.vars q.toks), renameNnfToks q.vars q.toks)
      let sorted := radixSortLSB p.bKey keyed
      let uniq := talFinalUniq p.m p.bKey p.state
      let wU := uniq.map fun u => (⟨List.range p.m, u.1, u.2⟩ : WeightedNode)
      let fSat := bruteForceWeighted p.m wU
      ((encProd encUnary encUnary (p.state.nCur, p.m)).length + 1) ^ dSub ≤ P ∧
      (encList encFormulaNode p.state.good).length ≤ (encFinalIn p).length ∧
      (p.state.good.length + 1) * (Mfn p + 1) ^ dAtt ≤ P ∧
      (p.state.nCur - p.m + 1) * (L_len * (2 * Bw p + 1) + (L_len + 1) * (Bw p + 1) ^ dp +
        L_len * (2 * Bw p + 1) + ((encNat (p.state.nCur - p.m)).length + 1) ^ 2) ≤ 20 * P ∧
      L_len * (2 * Bw p + 1) ≤ 2 * P ∧
      (L_len + 1) * (Bw p + 1) ^ dp ≤ P ∧
      (encNat (p.state.nCur - p.m)).length ≤ P ∧
      (encList encWeightedNode leaves).length ≤ 2 * P ∧
      (leaves.length + 1) * (listMax (fun q => (encWeightedNode q).length) leaves + 1) ^ dKey ≤ P ∧
      ((encUnary p.bKey).length + 1) ^ dBin ≤ P ∧
      ((encUnary p.m).length + 1) ^ dBin ≤ P ∧
      (p.bKey + 1) * ((keyed.length + 1) * ((encNat p.bKey).length + Mk p + 1) ^ dRS + 1) ≤ 2 * P ∧
      (keyed.length + 1) * (Mk p + 1) ≤ P ∧
      ((encNat p.bKey).length + Mk p + 1) ^ dRS ≤ P ∧
      (encList (encProd encBits encNnfToks) sorted).length ≤ 2 * P ∧
      (sorted.length + 1) * (sorted.length.size +
        listMax (fun q => (encProd encBits encNnfToks q).length) sorted + 1) ^ dDed ≤ P ∧
      (encProd encUnary (encList (encProd encNnfToks encNat)) (p.m, uniq)).length ≤ 5 * P ∧
      (uniq.length + 1) * ((encUnary p.m).length +
        listMax (fun q => (encProd encNnfToks encNat q).length) uniq + 1) ^ dAttM ≤ P ∧
      (encProd encNat (encList encWeightedNode) (p.m, wU)).length ≤ 5 * P ∧
      (p.m + 1) * (wU.length * 2 ^ p.m + 1) *
        (p.m + wU.length.size + listMax (fun q => (encWeightedNode q).length) wU + 1) ^ dBF ≤ P ∧
      (wU.length * 2 ^ p.m + 1) *
        (p.m + wU.length.size + listMax (fun q => (encWeightedNode q).length) wU + 1) ^ dBF ≤ P ∧
      ((encProd encNat encNat (p.state.bad, fSat)).length + 1) ^ dAdd ≤ P := by
    intro p L_len U_len S W P leaves keyed sorted uniq wU fSat
    have hE2 : 2 ≤ E := by dsimp [E]; omega
    have hDk3 : 3 ≤ Dk := by dsimp [Dk]; omega
    have hCk : 100 ≤ Ck := by dsimp [Ck]; omega
    have hK_pos : 1 ≤ K := Nat.one_le_pow _ _ (by omega)
    have hS1_Dk : S + 1 ≤ (S + 1) ^ Dk := Nat.le_self_pow (by omega) _
    have h1_Dk : 1 ≤ (S + 1) ^ Dk := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have hD_sub : Dk * E + 1 ≤ D := by dsimp [D]; omega
    have hbase_le : ∀ {X e : ℕ}, e ≤ E → X ≤ 20 * Ck * (S + 1) ^ Dk →
        X ^ e ≤ K * (S + 1) ^ D := fun {X e} he hX => by
      have h1 := Nat.pow_le_pow_left hX e
      rw [Nat.mul_pow, ← pow_mul] at h1
      exact h1.trans (Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) he)
        (Nat.pow_le_pow_right (Nat.succ_pos _) (by
          have := Nat.mul_le_mul_left Dk he; dsimp [D]; omega)))
    have hmulP : ∀ {A : ℕ}, A ≤ K * (S + 1) ^ D → A ≤ P := fun {A} hA =>
      hA.trans (by
        dsimp only [P]
        calc K * (S + 1) ^ D = K * (1 * (S + 1) ^ D) := by rw [Nat.one_mul]
          _ ≤ K * ((W + 1) * (S + 1) ^ D) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.succ_pos _)))
    have hWS_pow : ∀ {M1 N1 e : ℕ}, N1 ≤ W → e ≤ E → M1 ≤ 20 * Ck * (S + 1) ^ Dk →
        (S + 1) * ((N1 + 1) * M1 ^ e) ≤ P := fun hN1 he hM1 =>
      poly_ws_pow (by omega) hN1 he hD_sub hM1
    have hWS_pow0 : ∀ {M1 N1 e : ℕ}, N1 ≤ W → e ≤ E → M1 ≤ 20 * Ck * (S + 1) ^ Dk →
        (N1 + 1) * M1 ^ e ≤ P := fun hN1 he hM1 =>
      (Nat.le_mul_of_pos_left _ (Nat.succ_pos S)).trans (hWS_pow hN1 he hM1)
    have hW_big : ∀ {A : ℕ}, A ≤ 10 * Ck * (S + 1) ^ Dk → W * (2 * A + 1) ≤ 2 * P := fun hA =>
      poly_w_big ((show 10 * Ck + 1 ≤ 20 * Ck by omega).trans (Nat.le_self_pow (by omega) _))
        (by have : Dk ≤ Dk * E := Nat.le_mul_of_pos_right Dk (by omega); dsimp [D]; omega) hA
    have hBw_le : Bw p + 1 ≤ (16 * 16 ^ 2 + 2) * (S + 1) ^ 2 := by
      dsimp only [Bw]
      have h1 : 2 * Mfn p + 14 ≤ 16 * (S + 1) := by dsimp [S]; omega
      have h2 : (2 * Mfn p + 14) ^ 2 ≤ 16 ^ 2 * (S + 1) ^ 2 := by
        calc (2 * Mfn p + 14) ^ 2 ≤ (16 * (S + 1)) ^ 2 := Nat.pow_le_pow_left h1 2
          _ = 16 ^ 2 * (S + 1) ^ 2 := Nat.mul_pow _ _ _
      have h3 : 1 ≤ (S + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos _)
      have h4 : (16 * 16 ^ 2 + 2) * (S + 1) ^ 2 =
          16 * (16 ^ 2 * (S + 1) ^ 2) + 2 * (S + 1) ^ 2 := by ring
      omega
    have hMk_le : Mk p ≤ Ck * (S + 1) ^ Dk := by
      dsimp only [Mk]
      have h1 := Nat.pow_le_pow_left hBw_le dKey_b
      rw [Nat.mul_pow, ← pow_mul] at h1
      have h2 : 2 * dKey_b ≤ Dk := by dsimp [Dk]; omega
      calc cKey * (Bw p + 1) ^ dKey_b
          ≤ cKey * ((16 * 16 ^ 2 + 2) ^ dKey_b * (S + 1) ^ (2 * dKey_b)) :=
            Nat.mul_le_mul_left _ h1
        _ = cKey * (16 * 16 ^ 2 + 2) ^ dKey_b * (S + 1) ^ (2 * dKey_b) := (Nat.mul_assoc _ _ _).symm
        _ ≤ Ck * (S + 1) ^ Dk := Nat.mul_le_mul (by dsimp [Ck]; omega)
            (Nat.pow_le_pow_right (Nat.succ_pos _) h2)
    have hBw_Ck : Bw p + 1 ≤ Ck * (S + 1) ^ Dk :=
      hBw_le.trans (Nat.mul_le_mul (by dsimp [Ck]; omega)
        (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)))
    have hB_le_P : ∀ {X : ℕ}, X ≤ 20 * Ck * (S + 1) ^ Dk → X ≤ P := fun {X} hX => by
      have h1 := hbase_le (show 1 ≤ E by omega) hX
      rw [pow_one] at h1; exact hmulP h1
    have hmulB : ∀ a : ℕ, a ≤ 20 * Ck → a * (S + 1) ^ Dk ≤ 20 * Ck * (S + 1) ^ Dk :=
      fun _ ha => Nat.mul_le_mul_right _ ha
    have h1P : 1 ≤ P := hB_le_P (h1_Dk.trans (Nat.le_mul_of_pos_left _ (by omega)))
    have hL_le_W : L_len ≤ W := Nat.le_add_right _ _
    obtain ⟨hlv_len, hlv_el⟩ := hleaves_enc p (p.state.nCur - p.m) le_rfl
    have hlv_lenW : leaves.length ≤ W := hlv_len.trans hL_le_W
    have hlv_max : listMax (fun q => (encWeightedNode q).length) leaves ≤ Bw p := listMax_le hlv_el
    have hkey_len : keyed.length = leaves.length := List.length_map ..
    have hkey_el : ∀ kt ∈ keyed, (encProd encBits encNnfToks kt).length ≤ Mk p := by
      intro kt hkt
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hkt
      exact (hcKey q).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by
        have := hlv_el q hq; omega) _))
    have hsort_len : sorted.length = leaves.length :=
      ((perm_radixSortLSB p.bKey keyed).length_eq).trans hkey_len
    have hsort_el : ∀ kt ∈ sorted, (encProd encBits encNnfToks kt).length ≤ Mk p :=
      fun kt hkt => hkey_el kt ((perm_radixSortLSB p.bKey keyed).mem_iff.1 hkt)
    have hsort_max : listMax (fun q => (encProd encBits encNnfToks q).length) sorted ≤ Mk p :=
      listMax_le hsort_el
    have hsort_size : sorted.length.size ≤ p.state.good.length.size + p.state.nCur := by
      rw [hsort_len]
      exact size_le_add_of_le_mul_two_pow (hlv_len.trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))))
    have huniq_len : uniq.length ≤ sorted.length := length_dedupSorted_le sorted
    have huniq_lenW : uniq.length ≤ W := huniq_len.trans (by rw [hsort_len]; exact hlv_lenW)
    have huniq_size : uniq.length.size ≤ p.state.good.length.size + p.state.nCur :=
      (Nat.size_le_size huniq_len).trans hsort_size
    have huniq_el : ∀ u ∈ uniq, (encProd encNnfToks encNat u).length ≤
        3 * Ck * (S + 1) ^ Dk := by
      intro u hu
      obtain ⟨hmem, hcnt⟩ := dedupSorted_mem_and_cnt sorted u hu
      obtain ⟨kt, hkt, hu1⟩ := List.mem_map.1 hmem
      have hktm := hsort_el kt hkt
      have htok_le : (encNnfToks u.1).length ≤ Mk p := by
        rw [← hu1]
        have hp := @length_encProd _ _ encBits encNnfToks kt; omega
      have hcnt_le : (encNat u.2).length ≤ S := by
        rw [encNat_apply, Nat.size_eq_bits_len]
        have := (Nat.size_le_size hcnt).trans hsort_size
        dsimp only [S]; omega
      have hp := @length_encProd _ _ encNnfToks encNat u
      have hadd : 3 * Ck * (S + 1) ^ Dk =
          2 * (Ck * (S + 1) ^ Dk) + Ck * (S + 1) ^ Dk := by rw [Nat.mul_assoc]; omega
      have hS_Ck : S + 1 ≤ Ck * (S + 1) ^ Dk :=
        hS1_Dk.trans (Nat.le_mul_of_pos_left _ (by omega))
      omega
    have huniq_max : listMax (fun q => (encProd encNnfToks encNat q).length) uniq ≤
        3 * Ck * (S + 1) ^ Dk := listMax_le huniq_el
    have hrange_len : (encList encNat (List.range p.m)).length ≤ 3 * (S + 1) ^ 2 := by
      have h1 : (encList encNat (List.range p.m)).length ≤ p.m * (2 * p.m + 1) := by
        refine (length_encList_le encNat (List.range p.m) (b := p.m) fun u hu => ?_).trans
          (by rw [List.length_range])
        rw [encNat_apply, Nat.size_eq_bits_len]
        have := List.mem_range.1 hu
        exact (Nat.size_le_self _).trans this.le
      have h2 : p.m ≤ S + 1 := by dsimp [S]; omega
      have h3 : 2 * p.m + 1 ≤ 3 * (S + 1) := by dsimp [S]; omega
      calc (encList encNat (List.range p.m)).length
          ≤ p.m * (2 * p.m + 1) := h1
        _ ≤ (S + 1) * (3 * (S + 1)) := Nat.mul_le_mul h2 h3
        _ = 3 * (S + 1) ^ 2 := by ring
    have hwU_len : wU.length = U_len := List.length_map ..
    have hwU_el : ∀ q ∈ wU, (encWeightedNode q).length ≤ 10 * Ck * (S + 1) ^ Dk := by
      intro q hq
      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hq
      have hum := huniq_el u hu
      have hp_u := @length_encProd _ _ encNnfToks encNat u
      have hp1 : (encWeightedNode ⟨List.range p.m, u.1, u.2⟩).length =
          2 * (encList encNat (List.range p.m)).length + 1 +
            (2 * (encNnfToks u.1).length + 1 + (encNat u.2).length) := by
        simp only [encWeightedNode_apply, encWeightedNodeFields, length_encProd]
      have hS2_Dk : 3 * (S + 1) ^ 2 ≤ Ck * (S + 1) ^ Dk :=
        Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega))
      have h10m : 10 * Ck * (S + 1) ^ Dk =
          4 * (Ck * (S + 1) ^ Dk) + 2 * (3 * Ck * (S + 1) ^ Dk) := by
        have h : ∀ a b : ℕ, 10 * a * b = 4 * (a * b) + 2 * (3 * a * b) := fun _ _ => by ring
        exact h Ck ((S + 1) ^ Dk)
      have hCk_pos : 10 ≤ Ck * (S + 1) ^ Dk := by
        have := Nat.mul_le_mul hCk h1_Dk; omega
      have h3l : 3 * Ck * (S + 1) ^ Dk = 3 * (Ck * (S + 1) ^ Dk) := Nat.mul_assoc _ _ _
      rw [hp_u] at hum
      rw [hp1]; clear hp1 hp_u; omega
    have hwU_max : listMax (fun q => (encWeightedNode q).length) wU ≤ 10 * Ck * (S + 1) ^ Dk :=
      listMax_le hwU_el
    have hfSat_size : (encNat fSat).length ≤ p.state.good.length.size + p.state.nCur + p.m := by
      rw [encNat_apply, Nat.size_eq_bits_len]
      have h1 : fSat ≤ (wU.map (·.weight)).sum * 2 ^ p.m := bruteForceWeighted_le_sum p.m wU
      have hsum_wU : (wU.map (·.weight)).sum = sorted.length := by
        have hmap : wU.map (·.weight) = uniq.map fun u => u.2 * 1 := by
          dsimp only [wU]; rw [List.map_map]; congr 1; funext u; simp
        rw [hmap]
        have hkey_inj : ∀ a ∈ sorted, ∀ b ∈ sorted, a.1 = b.1 → a.2 = b.2 := by
          intro a ha b hb heq
          have ha' := (perm_radixSortLSB p.bKey keyed).mem_iff.1 ha
          have hb' := (perm_radixSortLSB p.bKey keyed).mem_iff.1 hb
          obtain ⟨qa, _, rfl⟩ := List.mem_map.1 ha'
          obtain ⟨qb, _, rfl⟩ := List.mem_map.1 hb'
          exact encNnfToks.injective (List.append_cancel_right heq)
        have hded := dedupSorted_weighted_sum (fun _ => 1) sorted hkey_inj
        simpa [uniq, talFinalUniq] using hded
      rw [hsum_wU] at h1
      have hsz : fSat.size ≤ sorted.length.size + p.m := Nat.size_le.2 (lt_of_le_of_lt h1 (by
        rw [pow_add]
        exact Nat.mul_lt_mul_of_pos_right (Nat.lt_size_self _) (Nat.two_pow_pos _)))
      omega
    have hL2B : L_len * (2 * Bw p + 1) ≤ 2 * P :=
      (Nat.mul_le_mul_right _ hL_le_W).trans (hW_big (by
        have h10 : Ck * (S + 1) ^ Dk ≤ 10 * Ck * (S + 1) ^ Dk :=
          Nat.mul_le_mul_right _ (by omega)
        omega))
    have hL_dp : (L_len + 1) * (Bw p + 1) ^ dp ≤ P :=
      hWS_pow0 hL_le_W (by dsimp [E]; omega) (hBw_Ck.trans (hmulB Ck (by omega)))
    have hsub_len : (encNat (p.state.nCur - p.m)).length ≤ S := by
      rw [encNat_apply, Nat.size_eq_bits_len]
      exact (Nat.size_le_self _).trans (by dsimp [S]; omega)
    have hsub2_P : ((encNat (p.state.nCur - p.m)).length + 1) ^ 2 ≤ P :=
      hmulP (hbase_le hE2
        ((show (encNat (p.state.nCur - p.m)).length + 1 ≤ S + 1 by omega).trans
          (hS1_Dk.trans (Nat.le_mul_of_pos_left _ (by omega)))))
    have hsub_P : (encNat (p.state.nCur - p.m)).length ≤ P :=
      (Nat.le_succ _).trans ((Nat.le_self_pow two_ne_zero _).trans hsub2_P)
    have hM_rs : (encNat p.bKey).length + Mk p + 1 ≤ 20 * Ck * (S + 1) ^ Dk := by
      have hb_len : (encNat p.bKey).length ≤ S := by
        rw [encNat_apply, Nat.size_eq_bits_len]
        exact (Nat.size_le_self _).trans (by dsimp [S]; omega)
      have hS_Ck : S + 1 ≤ Ck * (S + 1) ^ Dk := hS1_Dk.trans (Nat.le_mul_of_pos_left _ (by omega))
      have h2 : 2 * Ck * (S + 1) ^ Dk = Ck * (S + 1) ^ Dk + Ck * (S + 1) ^ Dk := by
        rw [Nat.mul_assoc]; omega
      exact (by omega : (encNat p.bKey).length + Mk p + 1 ≤ 2 * Ck * (S + 1) ^ Dk).trans
        (hmulB (2 * Ck) (by omega))
    have hM_bf : p.m + wU.length.size + listMax (fun q => (encWeightedNode q).length) wU + 1 ≤
        20 * Ck * (S + 1) ^ Dk := by
      rw [hwU_len]
      have h0 : p.m + U_len.size + 1 ≤ 2 * (S + 1) ^ Dk :=
        (show p.m + U_len.size + 1 ≤ 2 * (S + 1) by
          dsimp only [U_len, uniq, S] at huniq_size ⊢; omega).trans (Nat.mul_le_mul_left 2 hS1_Dk)
      have h10 : (10 * Ck + 2) * (S + 1) ^ Dk = 10 * Ck * (S + 1) ^ Dk + 2 * (S + 1) ^ Dk := by
        rw [Nat.add_mul]
      exact (by omega : p.m + U_len.size + listMax (fun q => (encWeightedNode q).length) wU + 1 ≤
        (10 * Ck + 2) * (S + 1) ^ Dk).trans (hmulB _ (by omega))
    have hN_bf : wU.length * 2 ^ p.m ≤ W := by rw [hwU_len]; exact Nat.le_add_left _ _
    refine ⟨?_, ?_, ?_, ?_, hL2B, hL_dp, hsub_P, ?_, ?_, ?_, ?_, ?_, ?_,
      hmulP (hbase_le (by dsimp [E]; omega) hM_rs), ?_, ?_, ?_, ?_, ?_,
      (by rw [Nat.mul_assoc]
          exact (Nat.mul_le_mul_right _ (by dsimp [S]; omega : p.m + 1 ≤ S + 1)).trans
            (hWS_pow hN_bf (by dsimp [E]; omega) hM_bf)),
      hWS_pow0 hN_bf (by dsimp [E]; omega) hM_bf, ?_⟩
    · -- `dSub`
      have hp := @length_encProd _ _ encUnary encUnary (p.state.nCur, p.m)
      dsimp only at hp; simp only [encUnary_apply, List.length_replicate] at hp
      have h3 : (encProd encUnary encUnary (p.state.nCur, p.m)).length + 1 ≤ 4 * (S + 1) := by
        rw [hp]; dsimp only [S]; omega
      exact hmulP (hbase_le (by dsimp [E]; omega)
        ((h3.trans (Nat.mul_le_mul_left 4 hS1_Dk)).trans (hmulB 4 (by omega))))
    · -- `(encList encFormulaNode goodT).length ≤ (encFinalIn p).length`
      exact (encRoundState_good_length_le p.state).trans (encFinalIn_state_length_le p)
    · -- `dAtt`
      have hN1 : p.state.good.length ≤ W :=
        (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)).trans hL_le_W
      have h3 : Mfn p + 1 ≤ 20 * Ck * (S + 1) ^ Dk :=
        ((show Mfn p + 1 ≤ S + 1 by dsimp [S]; omega).trans hS1_Dk).trans
          (Nat.le_mul_of_pos_left _ (by omega))
      exact hWS_pow0 hN1 (by dsimp [E]; omega) h3
    · -- `iterate` time
      have hcnt_le : p.state.nCur - p.m + 1 ≤ S + 1 := by dsimp [S]; omega
      have h2B_part : (S + 1) * (L_len * (2 * Bw p + 1)) ≤ 2 * P := by
        have h1 : 2 * Bw p + 1 ≤ 2 * Ck * (S + 1) ^ Dk := by
          have : 2 * Ck * (S + 1) ^ Dk = 2 * (Ck * (S + 1) ^ Dk) := Nat.mul_assoc _ _ _
          omega
        have h2 := hWS_pow hL_le_W (show 1 ≤ E by omega) (h1.trans (hmulB (2 * Ck) (by omega)))
        rw [pow_one] at h2
        have h3 : (S + 1) * (L_len * (2 * Bw p + 1)) ≤ (S + 1) * ((L_len + 1) * (2 * Bw p + 1)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.le_succ _))
        omega
      have hdp_part : (S + 1) * ((L_len + 1) * (Bw p + 1) ^ dp) ≤ P :=
        hWS_pow hL_le_W (by dsimp [E]; omega) (hBw_Ck.trans (hmulB Ck (by omega)))
      have hsub_part : (S + 1) * ((encNat (p.state.nCur - p.m)).length + 1) ^ 2 ≤ P := by
        have h1 := hWS_pow (Nat.zero_le W) hE2
          ((show (encNat (p.state.nCur - p.m)).length + 1 ≤ S + 1 by omega).trans
            (hS1_Dk.trans (Nat.le_mul_of_pos_left _ (by omega))))
        simp only [Nat.zero_add, Nat.one_mul] at h1
        exact h1
      have hdist4 : ∀ a x y z : ℕ, a * (x + y + x + z) = 2 * (a * x) + a * y + a * z :=
        fun _ _ _ _ => by ring
      calc (p.state.nCur - p.m + 1) * (L_len * (2 * Bw p + 1) + (L_len + 1) * (Bw p + 1) ^ dp +
              L_len * (2 * Bw p + 1) + ((encNat (p.state.nCur - p.m)).length + 1) ^ 2)
          ≤ (S + 1) * (L_len * (2 * Bw p + 1) + (L_len + 1) * (Bw p + 1) ^ dp +
              L_len * (2 * Bw p + 1) + ((encNat (p.state.nCur - p.m)).length + 1) ^ 2) :=
            Nat.mul_le_mul_right _ hcnt_le
        _ = 2 * ((S + 1) * (L_len * (2 * Bw p + 1))) +
              (S + 1) * ((L_len + 1) * (Bw p + 1) ^ dp) +
              (S + 1) * ((encNat (p.state.nCur - p.m)).length + 1) ^ 2 := hdist4 _ _ _ _
        _ ≤ 20 * P := by omega
    · -- `(encList encWeightedNode leaves).length`
      exact ((length_encList_le encWeightedNode leaves (b := Bw p) hlv_el).trans
        (Nat.mul_le_mul_right _ hlv_len)).trans hL2B
    · -- `dKey`
      have h3 : listMax (fun q => (encWeightedNode q).length) leaves + 1 ≤ 20 * Ck * (S + 1) ^ Dk :=
        ((Nat.add_le_add_right hlv_max 1).trans hBw_Ck).trans (hmulB Ck (by omega))
      exact hWS_pow0 hlv_lenW (by dsimp [E]; omega) h3
    · -- `dBin` for `bKey`
      rw [encUnary_apply, List.length_replicate]
      exact hmulP (hbase_le (by dsimp [E]; omega)
        (((show p.bKey + 1 ≤ S + 1 by dsimp [S]; omega).trans hS1_Dk).trans
          (Nat.le_mul_of_pos_left _ (by omega))))
    · -- `dBin` for `m`
      rw [encUnary_apply, List.length_replicate]
      exact hmulP (hbase_le (by dsimp [E]; omega)
        (((show p.m + 1 ≤ S + 1 by dsimp [S]; omega).trans hS1_Dk).trans
          (Nat.le_mul_of_pos_left _ (by omega))))
    · -- `radixSortLSB` time
      have hA := hWS_pow (N1 := keyed.length) (e := dRS) (by rw [hkey_len]; exact hlv_lenW)
        (by dsimp [E]; omega) hM_rs
      have hB : S + 1 ≤ P := hB_le_P (hS1_Dk.trans (Nat.le_mul_of_pos_left _ (by omega)))
      calc (p.bKey + 1) * ((keyed.length + 1) * ((encNat p.bKey).length + Mk p + 1) ^ dRS + 1)
          ≤ (S + 1) * ((keyed.length + 1) * ((encNat p.bKey).length + Mk p + 1) ^ dRS + 1) :=
            Nat.mul_le_mul_right _ (by dsimp [S]; omega)
        _ = (S + 1) * ((keyed.length + 1) * ((encNat p.bKey).length + Mk p + 1) ^ dRS) +
            (S + 1) := by rw [Nat.mul_add, Nat.mul_one]
        _ ≤ 2 * P := by omega
    · -- `radixSortLSB` space 1
      have h2 : (Ck + 1) * (S + 1) ^ Dk = Ck * (S + 1) ^ Dk + (S + 1) ^ Dk := by
        rw [Nat.add_mul, Nat.one_mul]
      simpa only [pow_one] using hWS_pow0 (N1 := keyed.length) (by rw [hkey_len]; exact hlv_lenW)
        (show 1 ≤ E by omega) ((by omega : Mk p + 1 ≤ (Ck + 1) * (S + 1) ^ Dk).trans
          (hmulB (Ck + 1) (by omega)))
    · -- `(encList _ sorted).length`
      exact ((length_encList_le (encProd encBits encNnfToks) sorted (b := Mk p) hsort_el).trans
        (by rw [hsort_len]; exact Nat.mul_le_mul_right _ hlv_lenW)).trans
        (hW_big (hMk_le.trans (Nat.mul_le_mul_right _ (by omega))))
    · -- `dDed`
      have h3 : sorted.length.size +
          listMax (fun q => (encProd encBits encNnfToks q).length) sorted + 1 ≤
          20 * Ck * (S + 1) ^ Dk := by
        have hsz : sorted.length.size + 1 ≤ Ck * (S + 1) ^ Dk :=
          ((show sorted.length.size + 1 ≤ S + 1 by dsimp [S]; omega).trans hS1_Dk).trans
            (Nat.le_mul_of_pos_left _ (by omega))
        have h2 : 2 * Ck * (S + 1) ^ Dk = Ck * (S + 1) ^ Dk + Ck * (S + 1) ^ Dk := by
          rw [Nat.mul_assoc]; omega
        exact (by omega : sorted.length.size +
          listMax (fun q => (encProd encBits encNnfToks q).length) sorted + 1 ≤
          2 * Ck * (S + 1) ^ Dk).trans (hmulB (2 * Ck) (by omega))
      exact hWS_pow0 (by rw [hsort_len]; exact hlv_lenW) (by dsimp [E]; omega) h3
    · -- `(encProd encUnary _ (p.m, uniq)).length`
      have hm_P : (encUnary p.m).length ≤ P := hB_le_P (by
        rw [encUnary_apply, List.length_replicate]
        exact ((show p.m ≤ S + 1 by dsimp [S]; omega).trans hS1_Dk).trans
          (Nat.le_mul_of_pos_left _ (by omega)))
      have hu_enc : (encList (encProd encNnfToks encNat) uniq).length ≤ 2 * P :=
        ((length_encList_le (encProd encNnfToks encNat) uniq (b := 3 * Ck * (S + 1) ^ Dk)
          huniq_el).trans (Nat.mul_le_mul_right _ huniq_lenW)).trans
          (hW_big (Nat.mul_le_mul_right _ (by omega)))
      have hp := @length_encProd _ _ encUnary (encList (encProd encNnfToks encNat)) (p.m, uniq)
      dsimp only at hp; omega
    · -- `dAttM`
      have h3 : (encUnary p.m).length +
          listMax (fun q => (encProd encNnfToks encNat q).length) uniq + 1 ≤
          20 * Ck * (S + 1) ^ Dk := by
        rw [encUnary_apply, List.length_replicate]
        have hS_Ck : p.m + 1 ≤ Ck * (S + 1) ^ Dk :=
          ((show p.m + 1 ≤ S + 1 by dsimp [S]; omega).trans hS1_Dk).trans
            (Nat.le_mul_of_pos_left _ (by omega))
        have h4 : 4 * Ck * (S + 1) ^ Dk = 3 * Ck * (S + 1) ^ Dk + Ck * (S + 1) ^ Dk := by
          have h : ∀ a b : ℕ, 4 * a * b = 3 * a * b + a * b := fun _ _ => by ring
          exact h Ck ((S + 1) ^ Dk)
        exact (by omega : p.m + listMax (fun q => (encProd encNnfToks encNat q).length) uniq + 1 ≤
          4 * Ck * (S + 1) ^ Dk).trans (hmulB (4 * Ck) (by omega))
      exact hWS_pow0 huniq_lenW (by dsimp [E]; omega) h3
    · -- `(encProd encNat (encList encWeightedNode) (p.m, wU)).length`
      have hm_P : (encNat p.m).length ≤ P := hB_le_P (by
        rw [encNat_apply, Nat.size_eq_bits_len]
        exact (((Nat.size_le_self _).trans (by dsimp [S]; omega)).trans hS1_Dk).trans
          (Nat.le_mul_of_pos_left _ (by omega)))
      have hw_enc : (encList encWeightedNode wU).length ≤ 2 * P :=
        ((length_encList_le encWeightedNode wU (b := 10 * Ck * (S + 1) ^ Dk) hwU_el).trans
          (by rw [hwU_len]; exact Nat.mul_le_mul_right _ huniq_lenW)).trans (hW_big le_rfl)
      have hp := @length_encProd _ _ encNat (encList encWeightedNode) (p.m, wU)
      dsimp only at hp; omega
    · -- `dAdd`
      have hp := @length_encProd _ _ encNat encNat (p.state.bad, fSat)
      dsimp only at hp
      have h0 : (encProd encNat encNat (p.state.bad, fSat)).length + 1 ≤ 6 * (S + 1) := by
        rw [hp]; dsimp only [S]; omega
      exact hmulP (hbase_le (by dsimp [E]; omega)
        ((h0.trans (Nat.mul_le_mul_left 6 hS1_Dk)).trans (hmulB 6 (by omega))))
  have hdist : ∀ a b c : ℕ, 100 * a * (b + c + 1) = 100 * (a * b) + 100 * (a * c) + 100 * a :=
    fun a b c => by ring
  refine ⟨D, co_tot.weaken ⟨100 * K, fun p => ?_⟩ ⟨100 * K, fun p => ?_⟩⟩
  all_goals
    dsimp only [Function.comp_apply, encStateStream]
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
      h19, h20, h21, h22⟩ := hmain p
    dsimp only [talFinalUniq, Mfn] at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
    dsimp only [talFinalUniq, Mfn] at h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 ⊢
    have hK1 : 1 ≤ K := Nat.one_le_pow _ _ (by omega)
    have hE : (encFinalIn p).length ≤ K * (encFinalIn p).length :=
      Nat.le_mul_of_pos_left _ hK1
    rw [hdist]
    omega

end Cslib.Circuits.Boolean.TalSubcubicSharpSAT
