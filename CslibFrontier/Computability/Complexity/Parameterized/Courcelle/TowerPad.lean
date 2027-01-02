/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Parameterized
public import CslibFrontier.Computability.Complexity.Problems.Graph
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Foundations.Data.BitString.Counter
public import CslibFrontier.Foundations.Data.Nat.IterLog
public import CslibFrontier.Logics.SecondOrder.GraphMSO.Basic
public import CslibFrontier.Logics.SecondOrder.GraphMSO.Interpret
public import CslibFrontier.Logics.SecondOrder.GraphMSO.ParseTree
public import CslibFrontier.Logics.SecondOrder.TreeMSO.Basic
public import CslibFrontier.Logics.SecondOrder.TreeMSO.Compile
public import CslibFrontier.Logics.SecondOrder.TreeMSO.FlatDFTA
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString.LsbValue
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryTestBit
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.OptionBind
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeTermination
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD

/-!
# Elementary-Tower Padding, Wire Encodings, and Padded `MSO₂` Compiler

Intermediate infrastructure for Courcelle's theorem in native `Cslib.Complexity.FPT` (background
context: [Courcelle1990], [CourcelleEngelfriet2012], [Kreutzer2011]): multi-tape TM
elementary-tower padding (`Nat.iterPow2`), framed wire encodings for graph MSO instances, flat
binary DFTAs, and serialized parse trees, polynomial-time bottom-up DFTA evaluation, and a
unary-padded `MSO₂`-to-`FlatBinaryDFTA` compiler with primitive operator soundness lemmas. This
module supplies padding, wire, and compiler utilities only; parse-tree conversion soundness and the
end-to-end FPT / Word-RAM Courcelle theorems are proved in downstream modules.

## Main definitions

* Encodings: `SyntaxToken`, `encSyntaxToken`, `mso1Tokens`, `encMSO1Formula`, `mso2Tokens`,
  `encMSO2Formula`, `MSO1ModelCheckingInstance`, `encMSO1Instance`, `MSO2ModelCheckingInstance`,
  `encMSO2Instance`, `encFlatBinaryDFTA`, `ParseTreeToken`, `encParseTreeToken`, `FlatParseTree`,
  `encParseTree`, `parseTreeTokensOfRTree`, `FlatParseTree.ofRTree`.
* Bottom-up evaluation and padded compiler: `evalDFTAStep`, `evalFlatBinaryDFTA`, `MSO2Env`,
  `encMSO2Env`, `annotateMSO2Tokens`, `parseAlphaNumSym1`, `compileMSO2Step`, `compileMSO2Padded`,
  `Courcelle.CoreFit`.

## Main results

* Elementary-tower padding: `computableInFPTTime_towerPad`,
  `exists_computableInFPTTime_of_computableInPolyTime_towerPad`.
* Bottom-up DFTA evaluation: `evalFlatBinaryDFTA_ofRTree`,
  `computableInPolyTime_evalFlatBinaryDFTA`.
* Unary-padded `MSO₂` compilation and primitive soundness: `computableInPolyTime_compileMSO2Padded`,
  `Courcelle.coreFit_imp`, `Courcelle.coreFit_ex`, `Courcelle.coreFit_exSet`, `Courcelle.flatEq_eq`,
  `Courcelle.flatMem_eq`, `Courcelle.flatFalse_eq`, `Courcelle.flatImp_eq`, `Courcelle.flatAnd_eq`,
  `Courcelle.flatEx_eq`, `Courcelle.flatExSet_eq`, `Courcelle.flatAll_eq`,
  `Courcelle.flatIsForget_eq`, `Courcelle.flatIsIntroEdge_eq`, `Courcelle.flatIncDFTA_eq`.

## References

* Background context for the target meta-theorem: [B. Courcelle, *The Monadic Second-Order Logic of
  Graphs. I*][Courcelle1990], [B. Courcelle, J. Engelfriet, *Graph Structure and Monadic
  Second-Order Logic*][CourcelleEngelfriet2012], [S. Kreutzer, *Algorithmic
  Meta-Theorems*][Kreutzer2011].
* Direct in-repo imports with collaborator authorship: Christian Reitwiessner
  (`CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure`,
  `CslibFrontier.Foundations.Data.Nat.IterLog`,
  `CslibFrontier.Logics.SecondOrder.GraphMSO.Interpret`,
  `CslibFrontier.Logics.SecondOrder.TreeMSO.Basic`,
  `CslibFrontier.Logics.SecondOrder.TreeMSO.Compile`,
  `CslibFrontier.Logics.SecondOrder.TreeMSO.FlatDFTA`, `CslibFrontier.Tactic.EncLen`),
  Edward Lockhart (`CslibFrontier.Logics.SecondOrder.GraphMSO.ParseTree`), Erik Demaine
  (`CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation`),
  Chris Wood
  (`CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.OptionBind`),
  Renfei Zhou (`CslibFrontier.Foundations.Data.BitString.Binary`,
  `CslibFrontier.Foundations.Data.Nat.IterLog`), vvauted
  (`CslibFrontier.Foundations.Data.Nat.IterLog`), and Samuel Schlesinger across these and all
  remaining direct imports.
-/

public section
namespace Cslib.Complexity
open Turing.MultiTapeTM ComputableInPolyTime Cslib.SimpleGraph Cslib.Logic
open Cslib.Automata.Tree Cslib.Logic.GraphMSO Cslib.Logic.TreeMSO

/-! ### Section 1: Elementary-tower padding theorem -/
namespace Courcelle
private def towerStepSome (st : (ℕ × ℕ) × ℕ) : Option ((ℕ × ℕ) × ℕ) :=
  if 0 < st.1.2 then some ((st.1.1, st.1.2 - 1), 2 * st.2)
  else if 0 < st.1.1 then some ((st.1.1 - 1, st.2), 1)
  else none
private def towerStep {α : Type} (o : Option (α × ((ℕ × ℕ) × ℕ))) : Option (α × ((ℕ × ℕ) × ℕ)) :=
  o.bind fun p => (towerStepSome p.2).bind fun st' => some (p.1, st')
private def towerSteps : ℕ → ℕ → ℕ
  | 0, _ => 0
  | h + 1, b => towerSteps h b + 1 + Nat.iterPow2 h b
private theorem towerSteps_le : ∀ h b, towerSteps h b ≤ h * (Nat.iterPow2 h b + 1)
  | 0, _ => Nat.zero_le _
  | h + 1, b => by
    nlinarith [towerSteps_le h b,
      show Nat.iterPow2 h b ≤ Nat.iterPow2 (h + 1) b from Nat.lt_two_pow_self.le,
      show towerSteps (h + 1) b = towerSteps h b + 1 + Nat.iterPow2 h b from rfl]
private theorem towerStep_exp {α : Type} (a : α) (r e : ℕ) :
    ∀ t ≤ e, towerStep^[t] (some (a, ((r, e), 1))) = some (a, ((r, e - t), 2 ^ t))
  | 0, _ => by simp
  | t + 1, ht => by
    rw [Function.iterate_succ_apply', towerStep_exp a r e t (Nat.le_of_succ_le ht)]
    simp [towerStep, towerStepSome, show 0 < e - t by omega, pow_succ',
      show e - t - 1 = e - (t + 1) by omega]
private theorem towerStep_traj {α : Type} (a : α) : ∀ h b r : ℕ,
    (∀ t ≤ towerSteps h b, ∃ st, towerStep^[t] (some (a, ((h + r, 0), b))) = some (a, st) ∧
      st.1.1 ≤ h + r ∧ st.1.2 ≤ Nat.iterPow2 h b ∧ st.2 ≤ Nat.iterPow2 h b) ∧
    towerStep^[towerSteps h b] (some (a, ((h + r, 0), b))) =
      some (a, ((r, 0), Nat.iterPow2 h b))
  | 0, b, r => ⟨fun t ht => ⟨((r, 0), b), by simp [Nat.eq_zero_of_le_zero ht], by simp,
      Nat.zero_le _, le_rfl⟩, by simp [towerSteps]⟩
  | h + 1, b, r => by
    have hprev := (show h + (r + 1) = h + 1 + r by omega) ▸ towerStep_traj a h b (r + 1)
    have hstart : towerStep^[towerSteps h b + 1] (some (a, ((h + 1 + r, 0), b))) =
        some (a, ((r, Nat.iterPow2 h b), 1)) := by
      simp [Function.iterate_succ_apply', hprev.2, towerStep, towerStepSome]
    have hm : Nat.iterPow2 h b ≤ Nat.iterPow2 (h + 1) b := Nat.lt_two_pow_self.le
    refine ⟨fun t ht => if hle : t ≤ towerSteps h b then
        let ⟨st, hst, h1, h2, h3⟩ := hprev.1 t hle
        ⟨st, hst, h1, h2.trans hm, h3.trans hm⟩
      else by
        have hk : t - (towerSteps h b + 1) ≤ Nat.iterPow2 h b :=
          Nat.sub_le_iff_le_add'.mpr (by simpa [towerSteps, Nat.add_assoc] using ht)
        rw [show t = (t - (towerSteps h b + 1)) + (towerSteps h b + 1) by omega,
          Function.iterate_add_apply, hstart, towerStep_exp a r _ _ hk]
        exact ⟨_, rfl, Nat.le_add_left _ _, (Nat.sub_le _ _).trans hm,
          Nat.pow_le_pow_right Nat.two_pos hk⟩, by
      simp [towerSteps, Nat.add_comm (towerSteps h b + 1), Function.iterate_add_apply, hstart,
        towerStep_exp a r _ _ le_rfl]⟩
private theorem computableInPolyTime_towerStep {α : Type} (encA : α ↪ List Bool) :
    ComputableInPolyTime (towerStep (α := α))
      (encSilentOption (encProd encA (encProd (encProd encUnary encUnary) encUnary)))
      (encSilentOption (encProd encA (encProd (encProd encUnary encUnary) encUnary))) :=
  optionBind id' (optionBindWithInput ((by polytime [towerStepSome] :
      ComputableInPolyTime towerStepSome (encProd (encProd encUnary encUnary) encUnary)
        (encSilentOption (encProd (encProd encUnary encUnary) encUnary))).comp
    (snd _ _)) ((optionSome _).comp (((fst encA _).comp (fst _ _)).prod (snd _ _))))
end Courcelle

/-- Multi-tape TM FPT computation of `(a, Nat.iterPow2 (h a) (b a))` with unary tower output. -/
theorem computableInFPTTime_towerPad {α : Type} {encA : α ↪ List Bool} {κ : α → ℕ}
    {h b : α → ℕ} {H B : ℕ → ℕ}
    (hh : ComputableInPolyTime h encA encUnary) (hb : ComputableInPolyTime b encA encUnary)
    (hH : ∀ a, h a ≤ H (κ a)) (hB : ∀ a, b a ≤ B (κ a)) :
    ComputableInFPTTime (fun a => (a, Nat.iterPow2 (h a) (b a)))
      encA (encProd encA encUnary) κ := by
  by_cases hne : Nonempty α
  · obtain ⟨a₀⟩ := hne
    let encP := encProd encA (encProd (encProd encUnary encUnary) encUnary)
    let T (k : ℕ) := Nat.iterPow2 (H k) (B k)
    have hTle (a : α) : Nat.iterPow2 (h a) (b a) ≤ T (κ a) :=
      (Nat.sub_add_cancel (hH a) ▸ Nat.iterPow2_add _ (h a) (b a) ▸
        Nat.le_iterPow2 (H (κ a) - h a) (Nat.iterPow2 (h a) (b a))).trans
        (Nat.iterPow2_mono (H (κ a)) (hB a))
    have htraj (a : α) := Nat.add_zero (h a) ▸ Courcelle.towerStep_traj a (h a) (b a) 0
    obtain ⟨c, d, hcomp⟩ := exists_computableInTimeAndSpace_iterateWhile
      (((optionSome encP).comp (id'.prod ((hh.prod (const 0)).prod hb))).of_enc_eq
        (g := fun a => some (a, ((h a, 0), b a))) fun _ => rfl)
      (Courcelle.computableInPolyTime_towerStep encA)
      ((id' (encIn := encSilentOption encP)).optionElimWithInput (body := fun _ p => (p.1, p.2.2))
        (const (a₀, 0)) (((fst _ _).prod ((snd _ _).comp (snd _ _))).comp (snd _ _)))
      (r := fun a => Courcelle.towerSteps (h a) (b a))
      (l := fun a => 2 * (encA a).length + 4 * H (κ a) + 6 * T (κ a) + 5)
      (fun a t ht => by
        obtain ⟨st, hst, h1, h2, h3⟩ := (htraj a).1 t ht
        have : (encSilentOption encP (some (a, st))).length ≤
            2 * (encA a).length + 4 * st.1.1 + 2 * st.1.2 + st.2 + 5 := by enc_len [encP]
        have _ : h a ≤ H (κ a) ∧ Nat.iterPow2 (h a) (b a) ≤ T (κ a) := ⟨hH a, hTle a⟩
        rw [hst]
        omega)
      (fun a t ht => by
        obtain ⟨_, hst, -⟩ := (htraj a).1 (t + 1) (Nat.succ_le_of_lt ht)
        simp [hst, encSilentOption])
      (fun a => by
        simp [Function.iterate_succ_apply', (htraj a).2, Courcelle.towerStep,
          Courcelle.towerStepSome, encSilentOption])
    rw [show (fun a => (Courcelle.towerStep^[Courcelle.towerSteps (h a) (b a)]
        (some (a, ((h a, 0), b a)))).elim (a₀, 0) fun p => (p.1, p.2.2)) =
        fun a => (a, Nat.iterPow2 (h a) (b a)) from funext fun a => by simp [(htraj a).2]] at hcomp
    refine (hcomp.mono (fun a => (Nat.mul_le_mul (Nat.mul_le_mul_left c (Nat.add_le_add_right
        ((Courcelle.towerSteps_le (h a) (b a)).trans
          (Nat.mul_le_mul (hH a) (Nat.add_le_add_right (hTle a) 1))) 1))
        ((Nat.pow_le_pow_left (show 2 * (encA a).length + 4 * H (κ a) + 6 * T (κ a) + 5 +
            (encA a).length + 1 ≤ (4 * H (κ a) + 6 * T (κ a) + 8) * ((encA a).length + 1) by
              nlinarith) d).trans_eq (mul_pow _ _ d))).trans_eq (by ring))
      fun _ => le_rfl).computableInFPTTime
      (F := fun k => c * (H k * (T k + 1) + 1) * (4 * H k + 6 * T k + 8) ^ d) (c := d)
  · exact (((id' (encIn := encA)).prod (const (encOut := encUnary) 0)).of_enc_eq fun a =>
      False.elim (hne ⟨a⟩)).computableInFPTTime κ

/-- **Elementary-tower padding:** poly-time with unary tower padding implies native `FPT`. -/
theorem exists_computableInFPTTime_of_computableInPolyTime_towerPad
    {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool} {κ : α → ℕ}
    {f : α → β} {g : α × ℕ → β} {h b : α → ℕ} {H B : ℕ → ℕ}
    (hh : ComputableInPolyTime h encA encUnary) (hb : ComputableInPolyTime b encA encUnary)
    (hH : ∀ a, h a ≤ H (κ a)) (hB : ∀ a, b a ≤ B (κ a))
    (hg : ComputableInPolyTime g (encProd encA encUnary) encB)
    (heq : ∀ a, g (a, Nat.iterPow2 (h a) (b a)) = f a) :
    ComputableInFPTTime f encA encB κ :=
  (funext heq : g ∘ (fun a => (a, Nat.iterPow2 (h a) (b a))) = f) ▸
    (hg.computableInFPTTime (fun _ => 0)).comp
      (computableInFPTTime_towerPad (κ := κ) hh hb hH hB) (h := fun _ => 0) fun _ => le_rfl

/-! ### Section 2: Wire encodings for `MSO₁`, `MSO₂`, `FlatBinaryDFTA`, and parse trees -/
/-- Flat preorder syntax-tree token `(tag, arg1, arg2)` for `MSO₁` and `MSO₂` formulas. -/
structure SyntaxToken where
  /-- Constructor tag. -/
  tag : ℕ
  /-- First operand (`0` if unused). -/
  arg1 : ℕ
  /-- Second operand (`0` if unused). -/
  arg2 : ℕ
  deriving DecidableEq, Repr, Inhabited
/-- Framed binary encoding of `SyntaxToken` as `(tag, arg1, arg2)` under `encNat`. -/
enc_structure encSyntaxToken : SyntaxToken where
  tag : encNat, arg1 : encNat, arg2 : encNat
/-- Preorder serialization of `MSO1.Formula` (`tag = 0..6`). -/
@[expose] def mso1Tokens : {m n : ℕ} → MSO1.Formula m n → List SyntaxToken
  | _, _, .adj x y => [⟨0, x.val, y.val⟩]
  | _, _, .eq x y => [⟨1, x.val, y.val⟩]
  | _, _, .mem x X => [⟨2, x.val, X.val⟩]
  | _, _, .falsum => [⟨3, 0, 0⟩]
  | _, _, .imp φ ψ => ⟨4, 0, 0⟩ :: (mso1Tokens φ ++ mso1Tokens ψ)
  | _, _, .ex φ => ⟨5, 0, 0⟩ :: mso1Tokens φ
  | _, _, .exSet φ => ⟨6, 0, 0⟩ :: mso1Tokens φ
/-- The preorder token list of an `MSO1.Formula` has length equal to `φ.size`. -/
@[simp, scoped grind =] theorem length_mso1Tokens {m n : ℕ} (φ : MSO1.Formula m n) :
    (mso1Tokens φ).length = φ.size := by
  induction φ <;> simp [mso1Tokens, MSO1.Formula.size, *] <;> omega
/-- Prefix-free injectivity of `mso1Tokens`. -/
theorem mso1Tokens_injective_aux {m n : ℕ} (φ ψ : MSO1.Formula m n) (r₁ r₂ : List SyntaxToken)
    (h : mso1Tokens φ ++ r₁ = mso1Tokens ψ ++ r₂) : φ = ψ ∧ r₁ = r₂ := by
  induction φ generalizing r₁ r₂ with
  | imp _ _ ih₁ ih₂ =>
    cases ψ <;> simp only [mso1Tokens, List.cons_append, List.cons.injEq, SyntaxToken.mk.injEq,
      List.append_assoc, Nat.reduceEqDiff, false_and, true_and] at h
    obtain ⟨rfl, h'⟩ := ih₁ _ _ _ h
    exact (ih₂ _ r₁ r₂ h').imp_left (congrArg _)
  | ex _ ih | exSet _ ih =>
    cases ψ <;> simp only [mso1Tokens, List.cons_append, List.cons.injEq, SyntaxToken.mk.injEq,
      Nat.reduceEqDiff, false_and, true_and] at h
    exact (ih _ r₁ r₂ h).imp_left (congrArg _)
  | _ =>
    cases ψ <;> simp only [mso1Tokens, List.cons_append, List.nil_append, List.cons.injEq,
      SyntaxToken.mk.injEq, Nat.reduceEqDiff, false_and, true_and] at h
    first | exact ⟨rfl, h⟩ | exact ⟨congrArg₂ _ (Fin.ext h.1.1) (Fin.ext h.1.2), h.2⟩
/-- Wire encoding of `MSO1.Sentence` as `encList encSyntaxToken (mso1Tokens φ)`. -/
@[expose] def encMSO1Formula : MSO1.Sentence ↪ List Bool where
  toFun φ := encList encSyntaxToken (mso1Tokens φ)
  inj' := fun _ _ h => (mso1Tokens_injective_aux _ _ [] []
    (by simpa using (encList encSyntaxToken).injective h)).1
/-- Preorder serialization of `MSO2.Formula` (`tag = 0..10`). -/
@[expose] def mso2Tokens : {mV mE nV nE : ℕ} → MSO2.Formula mV mE nV nE → List SyntaxToken
  | _, _, _, _, .inc e x => [⟨0, e.val, x.val⟩]
  | _, _, _, _, .eqV x y => [⟨1, x.val, y.val⟩]
  | _, _, _, _, .eqE e₁ e₂ => [⟨2, e₁.val, e₂.val⟩]
  | _, _, _, _, .memV x X => [⟨3, x.val, X.val⟩]
  | _, _, _, _, .memE e Y => [⟨4, e.val, Y.val⟩]
  | _, _, _, _, .falsum => [⟨5, 0, 0⟩]
  | _, _, _, _, .imp φ ψ => ⟨6, 0, 0⟩ :: (mso2Tokens φ ++ mso2Tokens ψ)
  | _, _, _, _, .exV φ => ⟨7, 0, 0⟩ :: mso2Tokens φ
  | _, _, _, _, .exE φ => ⟨8, 0, 0⟩ :: mso2Tokens φ
  | _, _, _, _, .exVSet φ => ⟨9, 0, 0⟩ :: mso2Tokens φ
  | _, _, _, _, .exESet φ => ⟨10, 0, 0⟩ :: mso2Tokens φ
/-- The preorder token list of an `MSO2.Formula` has length equal to `φ.size`. -/
@[simp, scoped grind =] theorem length_mso2Tokens {mV mE nV nE : ℕ} (φ : MSO2.Formula mV mE nV nE) :
    (mso2Tokens φ).length = φ.size := by
  induction φ <;> simp [mso2Tokens, MSO2.Formula.size, *] <;> omega
/-- Prefix-free injectivity of `mso2Tokens`. -/
theorem mso2Tokens_injective_aux {mV mE nV nE : ℕ} (φ ψ : MSO2.Formula mV mE nV nE)
    (r₁ r₂ : List SyntaxToken) (h : mso2Tokens φ ++ r₁ = mso2Tokens ψ ++ r₂) : φ = ψ ∧ r₁ = r₂ := by
  induction φ generalizing r₁ r₂ with
  | imp _ _ ih₁ ih₂ =>
    cases ψ <;> simp only [mso2Tokens, List.cons_append, List.cons.injEq, SyntaxToken.mk.injEq,
      List.append_assoc, Nat.reduceEqDiff, false_and, true_and] at h
    obtain ⟨rfl, h'⟩ := ih₁ _ _ _ h
    exact (ih₂ _ r₁ r₂ h').imp_left (congrArg _)
  | exV _ ih | exE _ ih | exVSet _ ih | exESet _ ih =>
    cases ψ <;> simp only [mso2Tokens, List.cons_append, List.cons.injEq, SyntaxToken.mk.injEq,
      Nat.reduceEqDiff, false_and, true_and] at h
    exact (ih _ r₁ r₂ h).imp_left (congrArg _)
  | _ =>
    cases ψ <;> simp only [mso2Tokens, List.cons_append, List.nil_append, List.cons.injEq,
      SyntaxToken.mk.injEq, Nat.reduceEqDiff, false_and, true_and] at h
    first | exact ⟨rfl, h⟩ | exact ⟨congrArg₂ _ (Fin.ext h.1.1) (Fin.ext h.1.2), h.2⟩
/-- Wire encoding of `MSO2.Sentence` as `encList encSyntaxToken (mso2Tokens φ)`. -/
@[expose] def encMSO2Formula : MSO2.Sentence ↪ List Bool where
  toFun φ := encList encSyntaxToken (mso2Tokens φ)
  inj' := fun _ _ h => (mso2Tokens_injective_aux _ _ [] []
    (by simpa using (encList encSyntaxToken).injective h)).1
/-- Extracting `mso1Tokens` from `encMSO1Formula` is polynomial-time. -/
@[fun_prop] theorem computableInPolyTime_mso1Tokens :
    ComputableInPolyTime (mso1Tokens (m := 0) (n := 0)) encMSO1Formula (encList encSyntaxToken) :=
  id'.of_enc_eq fun _ => rfl
/-- Extracting `mso2Tokens` from `encMSO2Formula` is polynomial-time. -/
@[fun_prop] theorem computableInPolyTime_mso2Tokens :
    ComputableInPolyTime (mso2Tokens (mV := 0) (mE := 0) (nV := 0) (nE := 0))
      encMSO2Formula (encList encSyntaxToken) := id'.of_enc_eq fun _ => rfl
/-- Computing `φ.size` in unary from `encMSO2Formula φ` is polynomial-time. -/
@[fun_prop] theorem computableInPolyTime_mso2Size :
    ComputableInPolyTime (MSO2.Formula.size (mV := 0) (mE := 0) (nV := 0) (nE := 0))
      encMSO2Formula encUnary :=
  ((length_list encSyntaxToken).comp computableInPolyTime_mso2Tokens).of_enc_eq fun φ =>
    congrArg encUnary (length_mso2Tokens φ).symm
/-- Instance of `MSO₁` graph model checking (general graph + `MSO₁` sentence). -/
@[ext] structure MSO1ModelCheckingInstance where
  /-- Input graph encoded by declared vertices and edges. -/
  graph : Graph
  /-- `MSO₁` sentence to check on `graph.induced`. -/
  formula : MSO1.Sentence
  deriving DecidableEq, Repr
/-- Framed encoding of `MSO1ModelCheckingInstance` as `(graph, formula)`. -/
enc_structure encMSO1Instance : MSO1ModelCheckingInstance where
  graph : encGraph, formula : encMSO1Formula
/-- Instance of `MSO₂` graph model checking (general graph + `MSO₂` sentence). -/
@[ext] structure MSO2ModelCheckingInstance where
  /-- Input graph encoded by declared vertices and edges. -/
  graph : Graph
  /-- `MSO₂` sentence to check on `graph.induced`. -/
  formula : MSO2.Sentence
  deriving DecidableEq, Repr
/-- Framed encoding of `MSO2ModelCheckingInstance` as `(graph, formula)`. -/
enc_structure encMSO2Instance : MSO2ModelCheckingInstance where
  graph : encGraph, formula : encMSO2Formula
/-- Framed wire encoding of `FlatBinaryDFTA`: unary counts, binary tables, raw `accept` bits. -/
enc_structure encFlatBinaryDFTA : FlatBinaryDFTA where
  numStates : encUnary, numSym0 : encUnary, numSym1 : encUnary, numSym2 : encUnary,
  delta0 : (encList encNat), delta1 : (encList encNat), delta2 : (encList encNat),
  accept : encBits
/-- One preorder node token `(arity, sym)` in a flat serialized binary ranked tree. -/
structure ParseTreeToken where
  /-- Arity of the symbol (`0`, `1`, or `2`). -/
  arity : ℕ
  /-- Per-arity symbol index (`EnumRankedAlphabet.symIdx`). -/
  sym : ℕ
  deriving DecidableEq, Repr, Inhabited
/-- Framed binary encoding of `ParseTreeToken` as `(arity, sym)` under `encNat`. -/
enc_structure encParseTreeToken : ParseTreeToken where
  arity : encNat, sym : encNat
/-- Flat preorder representation of a width-`w` boundaried graph parse tree. -/
structure FlatParseTree where
  /-- Width bound `w` (slots `0 .. w`). -/
  width : ℕ
  /-- Preorder list of `(arity, symIdx)` tokens. -/
  tokens : List ParseTreeToken
  deriving DecidableEq, Repr, Inhabited
/-- Framed wire encoding of `FlatParseTree` as unary `width` and framed token list. -/
enc_structure encParseTree : FlatParseTree where
  width : encUnary, tokens : (encList encParseTreeToken)

attribute [fun_prop] encSyntaxToken_tag_polyTime encSyntaxToken_arg1_polyTime
  encSyntaxToken_arg2_polyTime encSyntaxToken_mk_polyTime encMSO1Instance_graph_polyTime
  encMSO1Instance_formula_polyTime encMSO1Instance_mk_polyTime encMSO2Instance_graph_polyTime
  encMSO2Instance_formula_polyTime encMSO2Instance_mk_polyTime encFlatBinaryDFTA_numStates_polyTime
  encFlatBinaryDFTA_numSym0_polyTime encFlatBinaryDFTA_numSym1_polyTime
  encFlatBinaryDFTA_numSym2_polyTime encFlatBinaryDFTA_delta0_polyTime
  encFlatBinaryDFTA_delta1_polyTime encFlatBinaryDFTA_delta2_polyTime
  encFlatBinaryDFTA_accept_polyTime encFlatBinaryDFTA_mk_polyTime encParseTreeToken_arity_polyTime
  encParseTreeToken_sym_polyTime encParseTreeToken_mk_polyTime encParseTree_width_polyTime
  encParseTree_tokens_polyTime encParseTree_mk_polyTime
/-- Preorder token serialization of any binary ranked tree `RTree A`. -/
@[expose] def parseTreeTokensOfRTree {A : RankedAlphabet.{0}} [EnumRankedAlphabet A] :
    RTree A → List ParseTreeToken
  | .node f ch => match h : A.rank f with
    | 0 => [⟨0, EnumRankedAlphabet.symIdx f⟩]
    | 1 => ⟨1, EnumRankedAlphabet.symIdx f⟩ :: parseTreeTokensOfRTree (ch ⟨0, by omega⟩)
    | 2 => ⟨2, EnumRankedAlphabet.symIdx f⟩ :: (parseTreeTokensOfRTree (ch ⟨0, by omega⟩) ++
        parseTreeTokensOfRTree (ch ⟨1, by omega⟩))
    | _ + 3 => [⟨0, EnumRankedAlphabet.symIdx f⟩]
/-- Serialize a width-`w` boundaried parse tree `RTree (ParseAlpha w)` into a `FlatParseTree`. -/
@[expose] def FlatParseTree.ofRTree {w : ℕ} (t : RTree (ParseAlpha w)) : FlatParseTree :=
  { width := w, tokens := parseTreeTokensOfRTree t }
private example : encMSO1Formula (.falsum : MSO1.Sentence) = encList encSyntaxToken [⟨3, 0, 0⟩] :=
  rfl
private example : encMSO2Formula (.falsum : MSO2.Sentence) = encList encSyntaxToken [⟨5, 0, 0⟩] :=
  rfl
private example : encParseTree (FlatParseTree.ofRTree (w := 0) (.node .leaf Fin.elim0)) =
    [false, true, false, false] := by decide

/-! ### Section 3: Bottom-up `FlatBinaryDFTA` evaluation on `FlatParseTree` -/
/-- One reverse-preorder stack step evaluating a `FlatBinaryDFTA` on a `ParseTreeToken`. -/
@[expose] def evalDFTAStep (M : FlatBinaryDFTA) (st : List ℕ) (tok : ParseTreeToken) : List ℕ :=
  if tok.arity = 0 then M.step0 tok.sym :: st
  else if tok.arity = 1 then M.step1 tok.sym (st.headD 0) :: st.tail
  else M.step2 tok.sym (st.headD 0) (st.tail.headD 0) :: st.tail.tail
/-- Bottom-up evaluation of a `FlatBinaryDFTA` on a preorder `FlatParseTree`. -/
@[expose] def evalFlatBinaryDFTA (M : FlatBinaryDFTA) (T : FlatParseTree) : Bool :=
  M.isAccept ((T.tokens.reverse.foldl (evalDFTAStep M) []).headD 0)
private theorem evalDFTAStep_parseTreeTokens {A : RankedAlphabet.{0}} [EnumRankedAlphabet A]
    (M : FlatBinaryDFTA) (t : RTree A) (st : List ℕ) :
    (parseTreeTokensOfRTree t).reverse.foldl (evalDFTAStep M) st = M.evalState t :: st := by
  induction t generalizing st with
  | node f ch ih =>
    have := EnumRankedAlphabet.rank_le_two f
    rw [parseTreeTokensOfRTree]
    split <;> first
      | simp [M.evalState_node_zero ch ‹_›, evalDFTAStep]
      | simp [M.evalState_node_one ch ‹_›, ih, evalDFTAStep]
      | simp [M.evalState_node_two ch ‹_›, ih, evalDFTAStep]
      | omega
/-- `evalFlatBinaryDFTA` agrees identically with `FlatBinaryDFTA.eval` on every `RTree`. -/
@[simp, scoped grind =] theorem evalFlatBinaryDFTA_ofRTree {w : ℕ} (M : FlatBinaryDFTA)
    (t : RTree (ParseAlpha w)) : evalFlatBinaryDFTA M (FlatParseTree.ofRTree t) = M.eval t := by
  rw [evalFlatBinaryDFTA, FlatParseTree.ofRTree, evalDFTAStep_parseTreeTokens]
  rfl
private theorem evalDFTAStep_inv (M : FlatBinaryDFTA) (st : List ℕ) (tok : ParseTreeToken)
    (hq : ∀ q ∈ st, (encNat q).length ≤ (encFlatBinaryDFTA M).length) :
    (evalDFTAStep M st tok).length ≤ st.length + 1 ∧
      ∀ q ∈ evalDFTAStep M st tok, (encNat q).length ≤ (encFlatBinaryDFTA M).length := by
  have hget : ∀ l : List ℕ, (encList encNat l).length ≤ (encFlatBinaryDFTA M).length →
      ∀ i, (encNat (l.getD i 0)).length ≤ (encFlatBinaryDFTA M).length := fun l hl i =>
    if hi : i < l.length then
      List.getD_eq_getElem _ _ hi ▸ (length_le_encList_of_mem encNat (List.getElem_mem hi)).trans hl
    else List.getD_eq_default _ _ (Nat.le_of_not_lt hi) ▸ by simp
  dsimp only [evalDFTAStep]
  split_ifs <;> exact ⟨by simp only [List.length_cons, List.length_tail]
                          omega,
    List.forall_mem_cons.mpr ⟨hget _ (by enc_len [encFlatBinaryDFTA_apply]) _, fun q h =>
      hq q (by first | exact h | exact List.mem_of_mem_tail h
                     | exact List.mem_of_mem_tail (List.mem_of_mem_tail h))⟩⟩
/-- Bottom-up `FlatBinaryDFTA` evaluation on a `FlatParseTree` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_evalFlatBinaryDFTA :
    ComputableInPolyTime (fun p : FlatBinaryDFTA × FlatParseTree => evalFlatBinaryDFTA p.1 p.2)
      (encProd encFlatBinaryDFTA encParseTree) encBool := by
  let encIn := encProd encFlatBinaryDFTA encParseTree
  have hacc := encFlatBinaryDFTA_accept_polyTime (fst encFlatBinaryDFTA encParseTree)
  refine (bitsGetDWithInput hacc (binary_min_unary' (length_bits.comp hacc) (listHeadDWithInput
    (foldlWith_spec (encIn := encIn) (encB := encList encNat) (par := Prod.fst)
      (list := fun p => p.2.tokens.reverse) (init := fun _ => []) (step := evalDFTAStep)
      (fst _ _) (by polytime) (const [])
      (by polytime [evalDFTAStep, FlatBinaryDFTA.step0, FlatBinaryDFTA.step1, FlatBinaryDFTA.step2])
      (fun p pre st => st.length ≤ pre.length ∧
        ∀ q ∈ st, (encNat q).length ≤ (encFlatBinaryDFTA p.1).length) (fun _ => ⟨le_rfl, by simp⟩)
      (fun p _ st tok _ ⟨hl, hq⟩ => let ⟨h1, h2⟩ := evalDFTAStep_inv p.1 st tok hq
        ⟨by simpa using (Nat.add_le_add_right hl 1).trans' h1, h2⟩)
      (size := fun p => (encIn p).length * (2 * (encIn p).length + 1)) (by growth_poly)
      (fun p pre st hpre ⟨hl, hq⟩ => length_encList_le_mul encNat
        (hl.trans ((by simpa using hpre.length_le : pre.length ≤ p.2.tokens.length).trans
          ((length_le_length_encList encParseTreeToken p.2.tokens).trans
            (by enc_len [encIn, encParseTree_apply]))))
        fun q hmem => (hq q hmem).trans (by enc_len [encIn]))).1 (const 0))) false).of_enc_eq
    fun p => congrArg encBool (by
      dsimp only [Function.comp_apply, evalFlatBinaryDFTA, FlatBinaryDFTA.isAccept]
      generalize (p.2.tokens.reverse.foldl (evalDFTAStep p.1) []).headD 0 = idx
      if h : idx < p.1.accept.length then rw [Nat.min_eq_right h.le]
      else rw [Nat.min_eq_left (by omega), List.getD_eq_default _ _ (by omega),
        List.getD_eq_default _ _ le_rfl])

/-! ### Section 4: Unary-padded `TreeMSO` translation and `FlatBinaryDFTA` compiler -/
/-- Variable-remapping environment for top-down `MSO₂` token annotation. -/
structure MSO2Env where
  /-- Maps `MSO₂` vertex variables to `TreeMSO` first-order indices. -/
  rhoV : List ℕ
  /-- Maps `MSO₂` edge variables to `TreeMSO` first-order indices. -/
  rhoE : List ℕ
  /-- Maps `MSO₂` vertex-set variables to `TreeMSO` set indices. -/
  sigV : List ℕ
  /-- Maps `MSO₂` edge-set variables to `TreeMSO` set indices. -/
  sigE : List ℕ
  /-- Current number of bound position variables `m`. -/
  m : ℕ
  /-- Current number of bound set variables `n`. -/
  n : ℕ
  deriving DecidableEq, Repr, Inhabited
/-- Framed binary encoding of `MSO2Env` (`rhoV`, `rhoE`, `sigV`, `sigE`, `m`, `n`). -/
enc_structure encMSO2Env : MSO2Env where
  rhoV : (encList encNat), rhoE : (encList encNat),
  sigV : (encList encNat), sigE : (encList encNat), m : encNat, n : encNat
attribute [fun_prop] encMSO2Env_rhoV_polyTime encMSO2Env_rhoE_polyTime
  encMSO2Env_sigV_polyTime encMSO2Env_sigE_polyTime encMSO2Env_m_polyTime
  encMSO2Env_n_polyTime encMSO2Env_mk_polyTime
/-- One top-down `MSO₂` annotation step pushing `(tok, env)` in reverse preorder. -/
@[expose] def annotateMSO2Step (st : List MSO2Env × List (SyntaxToken × MSO2Env))
    (tok : SyntaxToken) : List MSO2Env × List (SyntaxToken × MSO2Env) :=
  let env := st.1.headD default
  let rest := st.1.tail
  (if tok.tag ≤ 5 then rest
    else if tok.tag = 6 then env :: env :: rest
    else if tok.tag = 7 then { env with rhoV := env.rhoV ++ [env.m], m := env.m + 1 } :: rest
    else if tok.tag = 8 then { env with rhoE := env.rhoE ++ [env.m], m := env.m + 1 } :: rest
    else if tok.tag = 9 then { env with sigV := env.sigV ++ [env.n], n := env.n + 1 } :: rest
    else { env with sigE := env.sigE ++ [env.n], n := env.n + 1 } :: rest,
   (tok, env) :: st.2)
/-- Annotate preorder `MSO₂` tokens with their active `MSO2Env`s, returned in reverse preorder. -/
@[expose] def annotateMSO2Tokens (toks : List SyntaxToken) : List (SyntaxToken × MSO2Env) :=
  (toks.foldl annotateMSO2Step ([default], [])).2
/-- Number of rank-`1` symbols of `ParseAlpha w`. -/
@[expose] def parseAlphaNumSym1 (w : ℕ) : ℕ := (w + 1) + (w + 1) * (w + 1) + (w + 1)
/-- Capped power of two `min (N + 1) (2 ^ k)` computable in unary polynomial time. -/
@[expose] def boundedTwoPow (k N : ℕ) : ℕ :=
  (List.range (min k (N + 1))).foldl (fun acc _ => min (N + 1) (2 * acc)) 1
private theorem boundedTwoPow_eq_min (k N : ℕ) : boundedTwoPow k N = min (N + 1) (2 ^ k) := by
  have haux (t : ℕ) :
      (List.range t).foldl (fun acc _ => min (N + 1) (2 * acc)) 1 = min (N + 1) (2 ^ t) := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih, pow_succ']
      omega
  rw [boundedTwoPow, haux]
  have hlt : N + 1 ≤ 2 ^ (N + 1) := Nat.lt_two_pow_self.le
  if hk : k ≤ N + 1 then rw [Nat.min_eq_left hk]
  else rw [Nat.min_eq_right (Nat.le_of_not_le hk), Nat.min_eq_left hlt,
    Nat.min_eq_left (hlt.trans (Nat.pow_le_pow_right Nat.two_pos (Nat.le_of_not_le hk)))]
/-- Degenerate `0`-state fallback `FlatBinaryDFTA` when the padding budget `N` is exceeded. -/
@[expose] def emptyDFTA : FlatBinaryDFTA := ⟨0, 0, 0, 0, [], [], [], []⟩
/-- Little-endian bitmask over `0 .. Q - 1` indicating membership in `qs`. -/
@[expose] def flatMaskOf (Q : ℕ) (qs : List ℕ) : ℕ :=
  Cslib.BitString.lsbValue ((List.range Q).map fun q => qs.any (· == q))
/-- Shared row-major table builder for `FlatBinaryDFTA` from index transition functions. -/
@[expose] def mkFlatDFTA (Q ns0 ns1 ns2 : ℕ) (d0 : ℕ → ℕ) (d1 : ℕ → ℕ → ℕ)
    (d2 : ℕ → ℕ → ℕ → ℕ) (acc : ℕ → Bool) : FlatBinaryDFTA :=
  ⟨Q, ns0, ns1, ns2, (List.range ns0).map d0,
    (List.range ns1).flatMap fun s => (List.range Q).map fun q => d1 s q,
    (List.range ns2).flatMap fun s => (List.range Q).flatMap fun q₀ =>
      (List.range Q).map fun q₁ => d2 s q₀ q₁,
    (List.range Q).map acc⟩
/-- Label predicate for `TreeMSO` atomic label automata (`0=sym`, `1=eq`, `2=mem`, `4=exUnique`). -/
@[expose] def labelPred (kind a b r s iv is : ℕ) : Bool :=
  if kind = 0 then !(iv.testBit a) || (r == 1 && s == b)
  else if kind = 1 then iv.testBit a == iv.testBit b
  else if kind = 2 then !(iv.testBit a) || is.testBit b
  else iv.testBit a
/-- Label `FlatBinaryDFTA` over `extAlphabet (ParseAlpha w) m n`, guarded by unary budget `N`. -/
@[expose] def flatLabelDFTA (w N m n kind a b : ℕ) : FlatBinaryDFTA :=
  let (p2m, p2n) := (boundedTwoPow m N, boundedTwoPow n N)
  let (p2mn, Q) := (p2m * p2n, if kind = 3 then 1 else if kind = 4 then 3 else 2)
  if decide (p2m ≤ N) && decide (p2n ≤ N) && decide (p2mn ≤ N) && decide (Q ≤ N) then
    mkFlatDFTA Q p2mn (parseAlphaNumSym1 w * p2mn) p2mn
      (fun i => if kind = 3 then 0
        else if labelPred kind a b 0 (i / p2mn) ((i / p2n) % p2m) (i % p2n) then 1 else 0)
      (fun i q₀ => let p := labelPred kind a b 1 (i / p2mn) ((i / p2n) % p2m) (i % p2n)
        if kind = 3 then 0 else if kind = 4 then min 2 ((if p then 1 else 0) + q₀)
        else if p && (q₀ == 1) then 1 else 0)
      (fun i q₀ q₁ => let p := labelPred kind a b 2 (i / p2mn) ((i / p2n) % p2m) (i % p2n)
        if kind = 3 then 0 else if kind = 4 then min 2 ((if p then 1 else 0) + q₀ + q₁)
        else if p && (q₀ == 1) && (q₁ == 1) then 1 else 0)
      (fun q => if kind = 3 then false else q == 1)
  else emptyDFTA
/-- 4-state `existsChildDFTA` over `extAlphabet (ParseAlpha w) m n`, guarded by unary budget `N`. -/
@[expose] def flatChildDFTA (w N m n k x y : ℕ) : FlatBinaryDFTA :=
  let (m2, n2) := (boundedTwoPow m N, boundedTwoPow n N)
  let mn := m2 * n2
  if decide (m2 ≤ N) && decide (n2 ≤ N) && decide (mn ≤ N) && decide (4 ≤ N) then
    mkFlatDFTA 4 mn (parseAlphaNumSym1 w * mn) mn
      (fun i => if ((i / n2) % m2).testBit y then 1 else 0)
      (fun i s₀ => let iv := (i / n2) % m2
        (if decide (2 ≤ s₀) || (iv.testBit x && (k == 0) && (s₀ % 2 == 1)) then 2 else 0) +
          (if iv.testBit y then 1 else 0))
      (fun i s₀ s₁ => let iv := (i / n2) % m2
        (if decide (2 ≤ s₀) || decide (2 ≤ s₁) ||
            (iv.testBit x && (((k == 0) && (s₀ % 2 == 1)) || ((k == 1) && (s₁ % 2 == 1))))
          then 2 else 0) + (if iv.testBit y then 1 else 0))
      (fun s => decide (2 ≤ s))
  else emptyDFTA
/-- Product of two `FlatBinaryDFTA`s (`isAnd = false`: `imp`, `true`: `and`), guarded by `N`. -/
@[expose] def flatProd (N : ℕ) (isAnd : Bool) (M₁ M₂ : FlatBinaryDFTA) : FlatBinaryDFTA :=
  let (Q, Q₂) := (M₁.numStates * M₂.numStates, M₂.numStates)
  if decide (0 < M₁.numStates) && decide (0 < M₂.numStates) && decide (Q ≤ N) then
    mkFlatDFTA Q M₁.numSym0 M₁.numSym1 M₁.numSym2
      (fun s => M₁.step0 s * Q₂ + M₂.step0 s)
      (fun s st => M₁.step1 s (st / Q₂) * Q₂ + M₂.step1 s (st % Q₂))
      (fun s s₀ s₁ => M₁.step2 s (s₀ / Q₂) (s₁ / Q₂) * Q₂ + M₂.step2 s (s₀ % Q₂) (s₁ % Q₂))
      (fun st => if isAnd then M₁.isAccept (st / Q₂) && M₂.isAccept (st % Q₂)
        else !M₁.isAccept (st / Q₂) || M₂.isAccept (st % Q₂))
  else emptyDFTA
/-- 1-step projection + powerset determinization over `extAlphabet (ParseAlpha w) m n`. -/
@[expose] def flatProject (w N m n : ℕ) (isVar : Bool) (M : FlatBinaryDFTA) : FlatBinaryDFTA :=
  let (p2m, p2n, Q) := (boundedTwoPow m N, boundedTwoPow n N, M.numStates)
  let (p2mn, Q') := (p2m * p2n, boundedTwoPow Q N)
  if decide (0 < Q) && decide (Q ≤ N) &&
      decide (p2m ≤ N) && decide (p2n ≤ N) && decide (p2mn ≤ N) && decide (Q' ≤ N) then
    let pre0 (i : ℕ) := if isVar then ((i / p2mn) * (2 * p2m) + (i / p2n) % p2m) * p2n + i % p2n
      else ((i / p2mn) * p2m + (i / p2n) % p2m) * (2 * p2n) + i % p2n
    let pre1 (i : ℕ) :=
      if isVar then ((i / p2mn) * (2 * p2m) + ((i / p2n) % p2m + p2m)) * p2n + i % p2n
      else ((i / p2mn) * p2m + (i / p2n) % p2m) * (2 * p2n) + (i % p2n + p2n)
    mkFlatDFTA Q' p2mn (parseAlphaNumSym1 w * p2mn) p2mn
      (fun i => flatMaskOf Q [M.step0 (pre0 i), M.step0 (pre1 i)])
      (fun i m₀ => flatMaskOf Q ([pre0 i, pre1 i].flatMap fun f =>
        ((List.range Q).filter fun q₀ => m₀.testBit q₀).map fun q₀ => M.step1 f q₀))
      (fun i m₀ m₁ => flatMaskOf Q ([pre0 i, pre1 i].flatMap fun f =>
        ((List.range Q).filter fun q₀ => m₀.testBit q₀).flatMap fun q₀ =>
          ((List.range Q).filter fun q₁ => m₁.testBit q₁).map fun q₁ => M.step2 f q₀ q₁))
      (fun mask => (List.range Q).any fun q => mask.testBit q && M.isAccept q)
  else emptyDFTA
/-- Boolean size-bound check guarding intermediate `FlatBinaryDFTA`s under padding budget `N`. -/
@[expose] def isBoundedDFTA (w N : ℕ) (M : FlatBinaryDFTA) : Bool :=
  let B := parseAlphaNumSym1 w
  decide (M.numStates ≤ N) && decide (M.numSym0 ≤ N) && decide (M.numSym1 ≤ B * N) &&
  decide (M.numSym2 ≤ N) && decide (M.delta0.length ≤ N) && decide (M.delta1.length ≤ B * N * N) &&
  decide (M.delta2.length ≤ N * N * N) && decide (M.accept.length ≤ N) &&
  M.delta0.all (· ≤ N) && M.delta1.all (· ≤ N) && M.delta2.all (· ≤ N)
/-- Guard a `FlatBinaryDFTA` by `isBoundedDFTA w N`, falling back to `emptyDFTA`. -/
@[expose] def capDFTA (w N : ℕ) (M : FlatBinaryDFTA) : FlatBinaryDFTA :=
  if isBoundedDFTA w N M then M else emptyDFTA
/-- Capped `compileCore .falsum` DFTA. -/
@[expose] def flatFalse (w N m n : ℕ) : FlatBinaryDFTA := capDFTA w N (flatLabelDFTA w N m n 3 0 0)
/-- Capped `compileCore (.imp φ ψ)` DFTA. -/
@[expose] def flatImp (w N : ℕ) (M₁ M₂ : FlatBinaryDFTA) : FlatBinaryDFTA :=
  capDFTA w N (flatProd N false M₁ M₂)
/-- Capped `compileCore (.not φ)` DFTA. -/
@[expose] def flatNot (w N m n : ℕ) (M : FlatBinaryDFTA) : FlatBinaryDFTA :=
  flatImp w N M (flatFalse w N m n)
/-- Capped `compileCore (.and φ ψ)` DFTA. -/
@[expose] def flatAnd (w N m n : ℕ) (M₁ M₂ : FlatBinaryDFTA) : FlatBinaryDFTA :=
  flatNot w N m n (flatImp w N M₁ (flatNot w N m n M₂))
/-- Capped `compileCore (.or φ ψ)` DFTA. -/
@[expose] def flatOr (w N m n : ℕ) (M₁ M₂ : FlatBinaryDFTA) : FlatBinaryDFTA :=
  flatImp w N (flatNot w N m n M₁) M₂
/-- Capped `compileCore (.ex φ)` DFTA. -/
@[expose] def flatEx (w N m n : ℕ) (M : FlatBinaryDFTA) : FlatBinaryDFTA :=
  capDFTA w N (flatProject w N m n true
    (capDFTA w N (flatProd N true (flatLabelDFTA w N (m + 1) n 4 m 0) M)))
/-- Capped `compileCore (.exSet φ)` DFTA. -/
@[expose] def flatExSet (w N m n : ℕ) (M : FlatBinaryDFTA) : FlatBinaryDFTA :=
  capDFTA w N (flatProject w N m n false M)
/-- Capped `compileCore (.all φ)` DFTA. -/
@[expose] def flatAll (w N m n : ℕ) (M : FlatBinaryDFTA) : FlatBinaryDFTA :=
  flatNot w N m n (flatEx w N m n (flatNot w N (m + 1) n M))
/-- Capped `compileCore (.allSet φ)` DFTA. -/
@[expose] def flatAllSet (w N m n : ℕ) (M : FlatBinaryDFTA) : FlatBinaryDFTA :=
  flatNot w N m n (flatExSet w N m n (flatNot w N m (n + 1) M))
/-- Capped `compileCore (iSupList ls)` DFTA. -/
@[expose] def flatISup (w N m n : ℕ) (Ms : List FlatBinaryDFTA) : FlatBinaryDFTA :=
  Ms.reverse.foldl (fun acc M => flatOr w N m n M acc) (flatFalse w N m n)
/-- Capped `compileCore (isPrefix x y)` DFTA over `ParseAlpha w`. -/
@[expose] def flatIsPrefix (w N m n x y : ℕ) : FlatBinaryDFTA :=
  let ch := flatOr w N (m + 2) (n + 1) (capDFTA w N (flatChildDFTA w N (m + 2) (n + 1) 0 m (m + 1)))
    (flatOr w N (m + 2) (n + 1) (capDFTA w N (flatChildDFTA w N (m + 2) (n + 1) 1 m (m + 1)))
      (flatFalse w N (m + 2) (n + 1)))
  let step := flatImp w N
    (flatAnd w N (m + 2) (n + 1) (capDFTA w N (flatLabelDFTA w N (m + 2) (n + 1) 2 m n)) ch)
    (capDFTA w N (flatLabelDFTA w N (m + 2) (n + 1) 2 (m + 1) n))
  flatAllSet w N m n (flatImp w N
    (flatAnd w N m (n + 1) (capDFTA w N (flatLabelDFTA w N m (n + 1) 2 x n))
      (flatAll w N m (n + 1) (flatAll w N (m + 1) (n + 1) step)))
    (capDFTA w N (flatLabelDFTA w N m (n + 1) 2 y n)))
/-- Capped `compileCore (isForgetFormula w x)` DFTA. -/
@[expose] def flatIsForget (w N m n x : ℕ) : FlatBinaryDFTA :=
  flatISup w N m n ((List.range (w + 1)).map fun c =>
    capDFTA w N (flatLabelDFTA w N m n 0 x ((w + 1) + (w + 1) * (w + 1) + c)))
/-- Capped `compileCore (isIntroEdgeFormula w x)` DFTA. -/
@[expose] def flatIsIntroEdge (w N m n x : ℕ) : FlatBinaryDFTA :=
  flatISup w N m n ((List.range (w + 1)).flatMap fun a => (List.range (w + 1)).map fun b =>
    capDFTA w N (flatLabelDFTA w N m n 0 x ((w + 1) + (a * (w + 1) + b))))
/-- Capped `compileCore (incFormula w e x)` DFTA. -/
@[expose] def flatIncDFTA (w N m n e x : ℕ) : FlatBinaryDFTA :=
  let fgLo := (w + 1) + (w + 1) * (w + 1)
  flatISup w N m n ((List.range (w + 1)).map fun c =>
    let hasSlot := flatISup w N m n ((List.range (w + 1)).map fun b =>
      flatOr w N m n (capDFTA w N (flatLabelDFTA w N m n 0 e ((w + 1) + (c * (w + 1) + b))))
        (capDFTA w N (flatLabelDFTA w N m n 0 e ((w + 1) + (b * (w + 1) + c)))))
    let noMid := flatAll w N m n (flatImp w N
      (flatAnd w N (m + 1) n (flatIsPrefix w N (m + 1) n x m)
        (flatAnd w N (m + 1) n (flatIsPrefix w N (m + 1) n m e)
          (flatAnd w N (m + 1) n
            (flatNot w N (m + 1) n (capDFTA w N (flatLabelDFTA w N (m + 1) n 1 m x)))
            (flatNot w N (m + 1) n (capDFTA w N (flatLabelDFTA w N (m + 1) n 1 m e))))))
      (flatNot w N (m + 1) n (capDFTA w N (flatLabelDFTA w N (m + 1) n 0 m (fgLo + c)))))
    let lowFg := flatAnd w N m n (capDFTA w N (flatLabelDFTA w N m n 0 x (fgLo + c)))
      (flatAnd w N m n (flatIsPrefix w N m n x e)
        (flatAnd w N m n (flatNot w N m n (capDFTA w N (flatLabelDFTA w N m n 1 x e))) noMid))
    flatAnd w N m n hasSlot lowFg)
/-- One bottom-up step compiling an annotated `MSO₂` token to `compileCore (translateMSO2Aux)`. -/
@[expose] def compileMSO2Step (w N : ℕ) (st : List FlatBinaryDFTA)
    (it : SyntaxToken × MSO2Env) : List FlatBinaryDFTA :=
  let (tok, e) := it
  let (m, n, top) := (e.m, e.n, st.headD emptyDFTA)
  if tok.tag = 0 then flatIncDFTA w N m n (e.rhoE.getD tok.arg1 0) (e.rhoV.getD tok.arg2 0) :: st
  else if tok.tag = 1 then
    capDFTA w N (flatLabelDFTA w N m n 1 (e.rhoV.getD tok.arg1 0) (e.rhoV.getD tok.arg2 0)) :: st
  else if tok.tag = 2 then
    capDFTA w N (flatLabelDFTA w N m n 1 (e.rhoE.getD tok.arg1 0) (e.rhoE.getD tok.arg2 0)) :: st
  else if tok.tag = 3 then
    capDFTA w N (flatLabelDFTA w N m n 2 (e.rhoV.getD tok.arg1 0) (e.sigV.getD tok.arg2 0)) :: st
  else if tok.tag = 4 then
    capDFTA w N (flatLabelDFTA w N m n 2 (e.rhoE.getD tok.arg1 0) (e.sigE.getD tok.arg2 0)) :: st
  else if tok.tag = 5 then flatFalse w N m n :: st
  else if tok.tag = 6 then flatImp w N top (st.tail.headD emptyDFTA) :: st.tail.tail
  else if tok.tag = 7 then
    flatEx w N m n (flatAnd w N (m + 1) n (flatIsForget w N (m + 1) n m) top) :: st.tail
  else if tok.tag = 8 then
    flatEx w N m n (flatAnd w N (m + 1) n (flatIsIntroEdge w N (m + 1) n m) top) :: st.tail
  else if tok.tag = 9 then
    flatExSet w N m n (flatAnd w N m (n + 1) (flatAll w N m (n + 1) (flatImp w N
      (capDFTA w N (flatLabelDFTA w N (m + 1) (n + 1) 2 m n))
      (flatIsForget w N (m + 1) (n + 1) m))) top) :: st.tail
  else
    flatExSet w N m n (flatAnd w N m (n + 1) (flatAll w N m (n + 1) (flatImp w N
      (capDFTA w N (flatLabelDFTA w N (m + 1) (n + 1) 2 m n))
      (flatIsIntroEdge w N (m + 1) (n + 1) m))) top) :: st.tail
/-- Unary-padded `MSO₂` compiler matching `compileMSO2DFTA w φ` above the tower threshold. -/
@[expose] def compileMSO2Padded (p : (ℕ × MSO2.Sentence) × ℕ) : FlatBinaryDFTA :=
  let ((w, φ), N) := p
  ((annotateMSO2Tokens (mso2Tokens φ)).foldl (compileMSO2Step w N) []).headD emptyDFTA

namespace Courcelle
attribute [local fun_prop] binary_testBit_binary
attribute [local program_certificate] encMSO2Env_mk_polyTime encFlatBinaryDFTA_mk_polyTime
@[local fun_prop] private theorem bits_of_encList_bool {α : Type} {enc : α ↪ List Bool}
    {f : α → List Bool} (hf : ComputableInPolyTime f enc (encList encBool)) :
    ComputableInPolyTime f enc encBits := (bits_encList_polyTime encBool).2.comp hf
@[local fun_prop] private theorem computableInPolyTime_flatMaskOf {α : Type} {enc : α ↪ List Bool}
    {Q : α → ℕ} {qs : α → List ℕ} (hQ : ComputableInPolyTime Q enc encUnary)
    (hqs : ComputableInPolyTime qs enc (encList encNat)) :
    ComputableInPolyTime (fun x => flatMaskOf (Q x) (qs x)) enc encNat :=
  bitsLsbValue ((bits_encList_polyTime encBool).2.comp (by polytime))
private def EnvBound (k : ℕ) (e : MSO2Env) : Prop :=
  e.m ≤ k ∧ e.n ≤ k ∧ e.rhoV.length ≤ k ∧ e.rhoE.length ≤ k ∧
  e.sigV.length ≤ k ∧ e.sigE.length ≤ k ∧ ∀ x ∈ e.rhoV ++ e.rhoE ++ e.sigV ++ e.sigE, x ≤ k
private theorem envBound_le {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) {e : MSO2Env} (h : EnvBound k₁ e) :
    EnvBound k₂ e :=
  ⟨h.1.trans hk, h.2.1.trans hk, h.2.2.1.trans hk, h.2.2.2.1.trans hk, h.2.2.2.2.1.trans hk,
    h.2.2.2.2.2.1.trans hk, fun x hx => (h.2.2.2.2.2.2 x hx).trans hk⟩
private theorem encMSO2Env_le {L : ℕ} {e : MSO2Env} (h : EnvBound L e) :
    (encMSO2Env e).length ≤ 8 * (L * (2 * L + 1)) + 3 * L + 12 := by
  have hl {l : List ℕ} (h1 : l.length ≤ L) (h2 : ∀ x ∈ l, x ≤ L) :=
    length_encList_le_mul encNat h1 fun x hx => (length_encNat_le_self x).trans (h2 x hx)
  have := hl h.2.2.1 fun _ hx => h.2.2.2.2.2.2 _ (by simp [hx])
  have := hl h.2.2.2.1 fun _ hx => h.2.2.2.2.2.2 _ (by simp [hx])
  have := hl h.2.2.2.2.1 fun _ hx => h.2.2.2.2.2.2 _ (by simp [hx])
  have := hl h.2.2.2.2.2.1 fun _ hx => h.2.2.2.2.2.2 _ (by simp [hx])
  have := (length_encNat_le_self e.m).trans h.1
  have := (length_encNat_le_self e.n).trans h.2.1
  enc_len [encMSO2Env_apply]
private theorem annotateMSO2Step_inv {toks : List SyntaxToken} {k : ℕ}
    {st : List MSO2Env × List (SyntaxToken × MSO2Env)} {tok : SyntaxToken} (ht : tok ∈ toks)
    (hl1 : st.1.length ≤ k + 1) (hl2 : st.2.length = k)
    (he1 : ∀ e ∈ st.1, EnvBound k e) (he2 : ∀ p ∈ st.2, p.1 ∈ toks ∧ EnvBound k p.2) :
    let st' := annotateMSO2Step st tok
    st'.1.length ≤ k + 1 + 1 ∧ st'.2.length = k + 1 ∧ (∀ e ∈ st'.1, EnvBound (k + 1) e) ∧
      ∀ p ∈ st'.2, p.1 ∈ toks ∧ EnvBound (k + 1) p.2 := by
  dsimp only [annotateMSO2Step]
  set e := st.1.headD default
  have hhd : EnvBound k e := match hs : st.1 with
    | [] => (show e = default by simp [e, hs]) ▸
        ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _,
          fun _ h => by cases h⟩
    | x :: _ => (show e = x by simp [e, hs]) ▸ he1 x (hs ▸ List.mem_cons_self)
  have hrest := fun x h => envBound_le (Nat.le_succ k) (he1 x (List.mem_of_mem_tail h))
  have htl : st.1.tail.length ≤ k := List.length_tail.symm ▸ Nat.sub_le_of_le_add hl1
  have hhd1 := envBound_le (Nat.le_succ k) hhd
  have he2' : ∀ p ∈ (tok, e) :: st.2, p.1 ∈ toks ∧ EnvBound (k + 1) p.2 :=
    List.forall_mem_cons.mpr ⟨⟨ht, hhd1⟩, fun p hp =>
      ⟨(he2 p hp).1, envBound_le (Nat.le_succ k) (he2 p hp).2⟩⟩
  obtain ⟨hm, hn, h1, h2, h3, h4, hall⟩ := hhd
  have hmem {x} (hx : x ∈ e.rhoV ∨ x ∈ e.rhoE ∨ x ∈ e.sigV ∨ x ∈ e.sigE ∨ x = e.m ∨ x = e.n) :
      x ≤ k + 1 := by
    rcases hx with h | h | h | h | rfl | rfl <;>
      first | exact (hall x (by simp [h])).trans (Nat.le_succ _) | omega
  split_ifs
  · exact ⟨by omega, by simp [hl2], hrest, he2'⟩
  · exact ⟨Nat.add_le_add_right htl 2, by simp [hl2],
      List.forall_mem_cons.mpr ⟨hhd1, List.forall_mem_cons.mpr ⟨hhd1, hrest⟩⟩, he2'⟩
  all_goals
    refine ⟨Nat.le_succ_of_le (Nat.add_le_add_right htl 1), by simp [hl2],
      List.forall_mem_cons.mpr ⟨?_, hrest⟩, he2'⟩
    simp only [EnvBound, List.length_append, List.length_singleton]
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, fun x hx => hmem (by
      simp only [List.mem_append, List.mem_singleton] at hx
      tauto)⟩
/-- Top-down `MSO₂` token annotation is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_annotateMSO2Tokens :
    ComputableInPolyTime annotateMSO2Tokens (encList encSyntaxToken)
      (encList (encProd encSyntaxToken encMSO2Env)) := by
  let encIn := encList encSyntaxToken
  exact (snd _ _).comp (foldl_spec (encIn := encIn)
    (encB := encProd (encList encMSO2Env) (encList (encProd encSyntaxToken encMSO2Env)))
    (list := fun x => x) (init := fun _ => ([default], [])) (step := annotateMSO2Step)
    id' (const ([default], [])) (by polytime [annotateMSO2Step])
    (fun toks pre st => st.1.length ≤ pre.length + 1 ∧ st.2.length = pre.length ∧
      (∀ e ∈ st.1, EnvBound pre.length e) ∧ ∀ p ∈ st.2, p.1 ∈ toks ∧ EnvBound pre.length p.2)
    (fun _ => ⟨le_rfl, rfl, fun _ h => List.mem_singleton.mp h ▸
      ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _,
        fun _ hx => by cases hx⟩, by simp⟩)
    (fun _ _ _ _ hpre ⟨h1, h2, h3, h4⟩ => by
      simpa only [List.length_append, List.length_singleton] using
        annotateMSO2Step_inv (hpre.subset (by simp)) h1 h2 h3 h4)
    (size := fun toks =>
      let L := (encIn toks).length
      let eB := 8 * (L * (2 * L + 1)) + 3 * L + 12
      2 * ((L + 1) * (2 * eB + 1)) + L * (2 * (2 * L + eB + 1) + 1) + 3) (by growth_poly)
    (fun toks pre st hpre ⟨hl1, hl2, he1, he2⟩ => by
      dsimp only
      set L := (encIn toks).length
      have hpl : pre.length ≤ L :=
        hpre.length_le.trans (length_le_length_encList encSyntaxToken toks)
      have := length_encList_le_mul encMSO2Env (show st.1.length ≤ L + 1 by omega)
        (b := 8 * (L * (2 * L + 1)) + 3 * L + 12) fun e he =>
          encMSO2Env_le (envBound_le hpl (he1 e he))
      have := length_encList_le_mul (encProd encSyntaxToken encMSO2Env)
        (show st.2.length ≤ L by omega) (b := 2 * L + (8 * (L * (2 * L + 1)) + 3 * L + 12) + 1)
        fun p hp => by
          have : (encSyntaxToken p.1).length ≤ L :=
            length_le_encList_of_mem encSyntaxToken (he2 p hp).1
          have := encMSO2Env_le (envBound_le hpl (he2 p hp).2)
          enc_len
      enc_len)).1
@[local fun_prop] private theorem beq_unary_binary {α : Type} {enc : α ↪ List Bool}
    {f g : α → ℕ} (hf : ComputableInPolyTime f enc encUnary)
    (hg : ComputableInPolyTime g enc encNat) :
    ComputableInPolyTime (fun x => f x == g x) enc encBool :=
  (by polytime : ComputableInPolyTime (fun p : ℕ × ℕ => p.1 == p.2)
    (encProd encNat encNat) encBool).comp ((unary_to_binary.comp hf).prod hg)
@[local fun_prop] private theorem computableInPolyTime_boundedTwoPow :
    ComputableInPolyTime (fun p : ℕ × ℕ => boundedTwoPow p.1 p.2)
      (encProd encNat encUnary) encUnary := by
  let encIn := encProd encNat encUnary
  exact (foldlWith_spec (encIn := encIn) (encA := encUnary) (encB := encUnary) (par := Prod.snd)
    (list := fun p => List.range (min p.1 (p.2 + 1))) (init := fun _ => 1)
    (step := fun N acc _ => min (N + 1) (2 * acc)) (snd _ _)
    (range.comp ((binary_min_unary' (unary_add' (snd encNat encUnary) (const 1))
      (fst encNat encUnary)).of_enc_eq fun p => congrArg encUnary (Nat.min_comm _ _)))
    (const 1) (by polytime) (fun p _ acc => acc ≤ p.2 + 1) (fun _ => Nat.le_add_left 1 _)
    (fun _ _ _ _ _ _ => Nat.min_le_left _ _) (size := fun p => (encIn p).length + 1)
    (by growth_poly) (fun p _ acc _ hacc => by
      have : (encUnary p.2).length ≤ (encIn p).length := by enc_len [encIn]
      simp only [encUnary_apply, List.length_replicate] at this ⊢
      omega)).1
private abbrev DFTA := FlatBinaryDFTA
private abbrev encDFTA := encFlatBinaryDFTA
private abbrev W2N2 := ((ℕ × ℕ) × ℕ) × ℕ
private abbrev W2N2N2 := (W2N2 × ℕ) × ℕ
private abbrev encW2 := encProd encUnary encUnary
private abbrev encW2N2 := encProd (encProd encW2 encNat) encNat
private abbrev encW2N2M := encProd encW2N2 encDFTA
private abbrev encW2N2N2 := encProd (encProd encW2N2 encNat) encNat
private abbrev encW2M := encProd encW2 encDFTA
private abbrev dftaLenBound (L : ℕ) : ℕ :=
  let B := (L + 1) + (L + 1) * (L + 1) + (L + 1)
  2 * (L + L + B * L + L) + 2 * (L * (2 * L + 1)) +
    2 * (B * L * L * (2 * L + 1)) + 2 * (L * L * L * (2 * L + 1)) + L + 20
@[local fun_prop] private theorem computableInPolyTime_flatLabelDFTA :
    ComputableInPolyTime (fun p : W2N2N2 × ℕ => flatLabelDFTA p.1.1.1.1.1.1 p.1.1.1.1.1.2
      p.1.1.1.1.2 p.1.1.1.2 p.1.1.2 p.1.2 p.2) (encProd encW2N2N2 encNat) encDFTA := by
  polytime [flatLabelDFTA, mkFlatDFTA, labelPred, parseAlphaNumSym1, emptyDFTA]
@[local fun_prop] private theorem computableInPolyTime_flatChildDFTA :
    ComputableInPolyTime (fun p : W2N2N2 × ℕ => flatChildDFTA p.1.1.1.1.1.1 p.1.1.1.1.1.2
      p.1.1.1.1.2 p.1.1.1.2 p.1.1.2 p.1.2 p.2) (encProd encW2N2N2 encNat) encDFTA := by
  polytime [flatChildDFTA, mkFlatDFTA, parseAlphaNumSym1, emptyDFTA]
@[local fun_prop] private theorem computableInPolyTime_flatProd :
    ComputableInPolyTime (fun p : ((ℕ × Bool) × DFTA) × DFTA => flatProd p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encProd (encProd (encProd encUnary encBool) encDFTA) encDFTA) encDFTA := by
  polytime [flatProd, mkFlatDFTA, emptyDFTA, FlatBinaryDFTA.step0, FlatBinaryDFTA.step1,
    FlatBinaryDFTA.step2, FlatBinaryDFTA.isAccept]
@[local fun_prop] private theorem computableInPolyTime_flatProject :
    ComputableInPolyTime (fun p : (W2N2 × Bool) × DFTA => flatProject p.1.1.1.1.1 p.1.1.1.1.2
      p.1.1.1.2 p.1.1.2 p.1.2 p.2) (encProd (encProd encW2N2 encBool) encDFTA) encDFTA := by
  polytime [flatProject, mkFlatDFTA, parseAlphaNumSym1, emptyDFTA, FlatBinaryDFTA.step0,
    FlatBinaryDFTA.step1, FlatBinaryDFTA.step2, FlatBinaryDFTA.isAccept]
@[local fun_prop] private theorem computableInPolyTime_capDFTA :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × DFTA => capDFTA p.1.1 p.1.2 p.2) encW2M encDFTA := by
  polytime [capDFTA, isBoundedDFTA, parseAlphaNumSym1, emptyDFTA]
@[local fun_prop] private theorem computableInPolyTime_flatFalse :
    ComputableInPolyTime (fun p : W2N2 => flatFalse p.1.1.1 p.1.1.2 p.1.2 p.2) encW2N2 encDFTA := by
  polytime [flatFalse]
@[local fun_prop] private theorem computableInPolyTime_flatImp :
    ComputableInPolyTime (fun p : ((ℕ × ℕ) × DFTA) × DFTA => flatImp p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encProd encW2M encDFTA) encDFTA := by polytime [flatImp]
@[local fun_prop] private theorem computableInPolyTime_flatAnd :
    ComputableInPolyTime (fun p : (W2N2 × DFTA) × DFTA => flatAnd p.1.1.1.1.1 p.1.1.1.1.2
      p.1.1.1.2 p.1.1.2 p.1.2 p.2) (encProd encW2N2M encDFTA) encDFTA := by
  polytime [flatAnd, flatNot]
@[local fun_prop] private theorem computableInPolyTime_flatOr :
    ComputableInPolyTime (fun p : (W2N2 × DFTA) × DFTA => flatOr p.1.1.1.1.1 p.1.1.1.1.2
      p.1.1.1.2 p.1.1.2 p.1.2 p.2) (encProd encW2N2M encDFTA) encDFTA := by
  polytime [flatOr, flatNot]
@[local fun_prop] private theorem computableInPolyTime_flatEx :
    ComputableInPolyTime (fun p : W2N2 × DFTA => flatEx p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2)
      encW2N2M encDFTA := by polytime [flatEx]
@[local fun_prop] private theorem computableInPolyTime_flatExSet :
    ComputableInPolyTime (fun p : W2N2 × DFTA => flatExSet p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2)
      encW2N2M encDFTA := by polytime [flatExSet]
private theorem isBoundedDFTA_cap (w N : ℕ) (M : DFTA) :
    isBoundedDFTA w N (capDFTA w N M) = true := by
  unfold capDFTA
  split_ifs with h <;> first | exact h | simp [isBoundedDFTA, emptyDFTA]
private theorem encFlatBinaryDFTA_le_of_isBounded {w N L : ℕ} {M : DFTA}
    (hw : w ≤ L) (hN : N ≤ L) (hb : isBoundedDFTA w N M = true) :
    (encDFTA M).length ≤ dftaLenBound L := by
  simp only [isBoundedDFTA, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hb
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hQ, hs0⟩, hs1⟩, hs2⟩, hd0⟩, hd1⟩, hd2⟩, hacc⟩, hq0⟩, hq1⟩, hq2⟩ := hb
  have hB : parseAlphaNumSym1 w ≤ (L + 1) + (L + 1) * (L + 1) + (L + 1) := by
    unfold parseAlphaNumSym1
    nlinarith
  have hl {l : List ℕ} {B : ℕ} (h1 : l.length ≤ B) (h2 : ∀ q ∈ l, q ≤ N) :=
    length_encList_le_mul encNat h1 fun q hq => (length_encNat_le_self q).trans ((h2 q hq).trans hN)
  have _ : M.numStates ≤ L ∧ M.numSym0 ≤ L ∧
      M.numSym1 ≤ ((L + 1) + (L + 1) * (L + 1) + (L + 1)) * L ∧
      M.numSym2 ≤ L ∧ M.accept.length ≤ L ∧ (encList encNat M.delta0).length ≤ L * (2 * L + 1) ∧
      (encList encNat M.delta1).length ≤
        (((L + 1) + (L + 1) * (L + 1) + (L + 1)) * L * L) * (2 * L + 1) ∧
      (encList encNat M.delta2).length ≤ (L * L * L) * (2 * L + 1) :=
    ⟨hQ.trans hN, hs0.trans hN, hs1.trans (Nat.mul_le_mul hB hN), hs2.trans hN, hacc.trans hN,
     hl (hd0.trans hN) hq0, hl (hd1.trans (Nat.mul_le_mul (Nat.mul_le_mul hB hN) hN)) hq1,
     hl (hd2.trans (Nat.mul_le_mul (Nat.mul_le_mul hN hN) hN)) hq2⟩
  enc_len [encFlatBinaryDFTA_apply, dftaLenBound]
@[local fun_prop] private theorem computableInPolyTime_flatISup :
    ComputableInPolyTime (fun p : W2N2 × List DFTA => flatISup p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2
      p.2) (encProd encW2N2 (encList encDFTA)) encDFTA := by
  let encIn := encProd encW2N2 (encList encDFTA)
  exact (foldlWith_spec (encIn := encIn) (encB := encDFTA) (par := Prod.fst)
    (list := fun p => p.2.reverse) (init := fun p => flatFalse p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2)
    (step := fun par acc M => flatOr par.1.1.1 par.1.1.2 par.1.2 par.2 M acc) (fst _ _)
    (by polytime) (by polytime) (by polytime)
    (fun p _ acc => isBoundedDFTA p.1.1.1.1 p.1.1.1.2 acc = true) (fun _ => isBoundedDFTA_cap ..)
    (fun _ _ _ _ _ _ => isBoundedDFTA_cap ..) (size := fun p => dftaLenBound (encIn p).length)
    (by growth_poly) (fun p _ _ _ hM => encFlatBinaryDFTA_le_of_isBounded
      (by enc_len [encIn]) (by enc_len [encIn]) hM)).1
@[local fun_prop] private theorem computableInPolyTime_flatIsPrefix :
    ComputableInPolyTime (fun p : W2N2N2 => flatIsPrefix p.1.1.1.1.1 p.1.1.1.1.2 p.1.1.1.2 p.1.1.2
      p.1.2 p.2) encW2N2N2 encDFTA := by polytime [flatIsPrefix, flatAllSet, flatAll, flatNot]
@[local fun_prop] private theorem computableInPolyTime_flatIncDFTA :
    ComputableInPolyTime (fun p : W2N2N2 => flatIncDFTA p.1.1.1.1.1 p.1.1.1.1.2 p.1.1.1.2 p.1.1.2
      p.1.2 p.2) encW2N2N2 encDFTA := by polytime [flatIncDFTA, flatAll, flatNot]
private theorem compileMSO2Step_inv {w N : ℕ} {st : List DFTA} {it : SyntaxToken × MSO2Env}
    (hM : ∀ M ∈ st, isBoundedDFTA w N M = true) :
    (compileMSO2Step w N st it).length ≤ st.length + 1 ∧
      ∀ M ∈ compileMSO2Step w N st it, isBoundedDFTA w N M = true := by
  have hfold (m n : ℕ) (l : List DFTA) (acc : DFTA) (h : isBoundedDFTA w N acc = true) :
      isBoundedDFTA w N (l.foldl (fun a M => flatOr w N m n M a) acc) = true := by
    induction l generalizing acc with
    | nil => exact h | cons _ _ ih => exact ih _ (isBoundedDFTA_cap ..)
  have htl := fun M h => hM M (List.mem_of_mem_tail h)
  have htl1 : st.tail.length ≤ st.length := List.length_tail ▸ Nat.sub_le _ 1
  have hcons {M l} (hb : isBoundedDFTA w N M = true) (h2 : ∀ x ∈ l, isBoundedDFTA w N x = true)
      (h3 : l.length ≤ st.length) :
      (M :: l).length ≤ st.length + 1 ∧ ∀ x ∈ M :: l, isBoundedDFTA w N x = true :=
    ⟨Nat.add_le_add_right h3 1, List.forall_mem_cons.mpr ⟨hb, h2⟩⟩
  suffices ∀ l, l = compileMSO2Step w N st it → l.length ≤ st.length + 1 ∧
      ∀ M ∈ l, isBoundedDFTA w N M = true from this _ rfl
  intro l hl
  dsimp only [compileMSO2Step] at hl
  split_ifs at hl <;> subst hl
  · exact hcons (hfold _ _ _ _ (isBoundedDFTA_cap ..)) hM le_rfl
  all_goals first
    | exact hcons (isBoundedDFTA_cap ..) hM le_rfl | exact hcons (isBoundedDFTA_cap ..) htl htl1
    | exact hcons (isBoundedDFTA_cap ..) (fun M h => htl M (List.mem_of_mem_tail h))
        ((List.length_tail (l := st.tail) ▸ Nat.sub_le _ 1).trans htl1)
/-- Unary-padded compilation of annotated `MSO₂` tokens is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_compileAnnotatedMSO2 :
    ComputableInPolyTime (fun p : (ℕ × List (SyntaxToken × MSO2Env)) × ℕ =>
        (p.1.2.foldl (compileMSO2Step p.1.1 p.2) []).headD emptyDFTA)
      (encProd (encProd encUnary (encList (encProd encSyntaxToken encMSO2Env))) encUnary)
      encFlatBinaryDFTA := by
  let encTokE := encProd encSyntaxToken encMSO2Env
  let encIn := encProd (encProd encUnary (encList encTokE)) encUnary
  exact listHeadDWithInput (foldlWith_spec (encIn := encIn) (encB := encList encDFTA)
      (par := fun p => (p.1.1, p.2)) (list := fun p => p.1.2) (init := fun _ => [])
      (step := fun par st it => compileMSO2Step par.1 par.2 st it) (by polytime) (by polytime)
      (const []) (by polytime [compileMSO2Step, flatIsForget, flatIsIntroEdge, flatAll, flatEx,
        flatExSet, flatNot, flatImp, flatFalse, emptyDFTA])
      (fun p pre st => st.length ≤ pre.length ∧ ∀ M ∈ st, isBoundedDFTA p.1.1 p.2 M = true)
      (fun _ => ⟨le_rfl, by simp⟩)
      (fun _ _ _ _ _ ⟨hl, hM⟩ => let ⟨h1, h2⟩ := compileMSO2Step_inv hM
        ⟨by simpa using h1.trans (Nat.add_le_add_right hl 1), h2⟩)
      (size := fun p => (encIn p).length * (2 * dftaLenBound (encIn p).length + 1)) (by growth_poly)
      (fun p pre st hpre ⟨hl, hM⟩ => length_encList_le_mul encDFTA
        (hl.trans (hpre.length_le.trans ((length_le_length_encList encTokE p.1.2).trans
          (by enc_len [encIn])))) fun M hMm => encFlatBinaryDFTA_le_of_isBounded
            (by enc_len [encIn]) (by enc_len [encIn]) (hM M hMm))).1 (const emptyDFTA)
end Courcelle

/-- Unary-padded `MSO₂` compilation `compileMSO2Padded` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_compileMSO2Padded :
    ComputableInPolyTime compileMSO2Padded
      (encProd (encProd encUnary encMSO2Formula) encUnary) encFlatBinaryDFTA := by
  polytime [compileMSO2Padded]

/-! ### Section 5: Primitive soundness of flat `TreeMSO` compiler operators -/
namespace Courcelle
section FlatSoundness
open EnumRankedAlphabet Cslib.BitString GraphMSO
variable {w N m n : ℕ}
private abbrev extA (w m n : ℕ) := extAlphabet (ParseAlpha w) m n
private abbrev PForm (w m n : ℕ) := TreeMSO.Formula (ParseAlpha w) m n
private def ExtSymDecode (r : ℕ) (L : List (extA w m n).Symbol) (baseLen : ℕ) : Prop :=
  L.length = baseLen * (2 ^ m * 2 ^ n) ∧ ∀ (i : ℕ) (hi : i < L.length),
    let e := L[i]
    e.symbol.rank = r ∧ parseSymIdx e.symbol = i / (2 ^ m * 2 ^ n) ∧
    (equivFin m e.vars).val = (i / 2 ^ n) % 2 ^ m ∧ (equivFin n e.sets).val = i % 2 ^ n ∧
    symIdx (A := extA w m n) e = i
private theorem val_equivFin_testBit {k a : ℕ} (ha : a < 2 ^ k) :
    (equivFin k (fun j : Fin k => a.testBit j.val)).val = a :=
  Nat.eq_of_testBit_eq fun i => if hi : i < k then testBit_equivFin _ ⟨i, hi⟩ else by
    rw [Nat.testBit_lt_two_pow ((equivFin k _).isLt.trans_le
        (Nat.pow_le_pow_right Nat.two_pos (Nat.le_of_not_lt hi))),
      Nat.testBit_lt_two_pow (ha.trans_le (Nat.pow_le_pow_right Nat.two_pos (Nat.le_of_not_lt hi)))]
private theorem extSymDecode_of_surj {r baseLen : ℕ} {L : List (extA w m n).Symbol}
    (hlen : L.length = baseLen * (2 ^ m * 2 ^ n))
    (hget : ∀ e : (extA w m n).Symbol, e.symbol.rank = r → L[symIdx (A := extA w m n) e]? = some e)
    (hsurj : ∀ k < baseLen, ∃ s : ParseSym w, s.rank = r ∧ parseSymIdx s = k) :
    ExtSymDecode r L baseLen := ⟨hlen, fun i hi => by
  obtain ⟨s, hsr, hsi⟩ := hsurj (i / (2 ^ m * 2 ^ n))
    (Nat.div_lt_of_lt_mul (Nat.mul_comm _ _ ▸ hlen ▸ hi))
  let e : (extA w m n).Symbol :=
    ⟨s, fun j => ((i / 2 ^ n) % 2 ^ m).testBit j.val, fun j => (i % 2 ^ n).testBit j.val⟩
  have hv := val_equivFin_testBit (Nat.mod_lt (i / 2 ^ n) (Nat.pow_pos Nat.two_pos : 0 < 2 ^ m))
  have hs := val_equivFin_testBit (Nat.mod_lt i (Nat.pow_pos Nat.two_pos : 0 < 2 ^ n))
  have hidx : symIdx (A := extA w m n) e = i := by
    have h1 := Nat.div_add_mod (i / 2 ^ n) (2 ^ m)
    rw [Nat.div_div_eq_div_mul, Nat.mul_comm (2 ^ n) (2 ^ m)] at h1
    change (parseSymIdx s * 2 ^ m + _) * 2 ^ n + _ = i
    rw [hsi, hv, hs, Nat.mul_comm (i / _), h1, Nat.mul_comm _ (2 ^ n), Nat.div_add_mod]
  have heq : L[i] = e := Option.some.inj ((List.getElem?_eq_getElem hi).symm.trans
    (hidx ▸ hget e hsr))
  exact ⟨heq ▸ hsr, heq ▸ hsi, heq ▸ hv, heq ▸ hs, heq ▸ hidx⟩⟩
private theorem extSyms_all (w m n : ℕ) : ExtSymDecode 0 (syms0 (A := extA w m n)) 1 ∧
    ExtSymDecode 1 (syms1 (A := extA w m n)) (parseAlphaNumSym1 w) ∧
    ExtSymDecode 2 (syms2 (A := extA w m n)) 1 := by
  have hlen (l : List (ParseSym w)) :
      (extSyms (A := ParseAlpha w) l m n).length = l.length * (2 ^ m * 2 ^ n) := by
    simp [extSyms, List.length_flatMap, List.sum_replicate]
  refine ⟨extSymDecode_of_surj (hlen _) (fun e hr => getElem?_syms0 e hr)
      (fun k hk => ⟨.leaf, rfl, (Nat.lt_one_iff.mp hk).symm⟩),
    extSymDecode_of_surj ((hlen _).trans (congrArg (· * _) (show (parseSyms1 w).length =
        parseAlphaNumSym1 w by simp [parseSyms1, parseAlphaNumSym1, List.length_flatMap,
          List.sum_replicate, Nat.add_assoc]))) (fun e hr => getElem?_syms1 e hr) fun k hk => ?_,
    extSymDecode_of_surj (hlen _) (fun e hr => getElem?_syms2 e hr)
      (fun k hk => ⟨.join, rfl, (Nat.lt_one_iff.mp hk).symm⟩)⟩
  unfold parseAlphaNumSym1 at hk
  if h1 : k < w + 1 then exact ⟨.introVertex ⟨k, h1⟩, rfl, rfl⟩
  else if h2 : k < (w + 1) + (w + 1) * (w + 1) then
    have _ := Nat.mul_comm (w + 1) ((k - (w + 1)) / (w + 1)) ▸ Nat.div_add_mod (k - (w + 1)) (w + 1)
    exact ⟨.introEdge ⟨(k - (w + 1)) / (w + 1), Nat.div_lt_of_lt_mul (by omega)⟩
      ⟨(k - (w + 1)) % (w + 1), Nat.mod_lt _ (Nat.succ_pos w)⟩, rfl, by
        dsimp [parseSymIdx]
        omega⟩
  else exact ⟨.forget ⟨k - ((w + 1) + (w + 1) * (w + 1)), by omega⟩, rfl, by
    dsimp [parseSymIdx]
    omega⟩
private theorem mkFlatDFTA_eq_ofRules {Q f0 f1 f2 acc d0 d1 d2}
    (h0 : ∀ (i) (hi : i < (syms0 (A := extA w m n)).length), f0 i = d0 (syms0 (A := extA w m n))[i])
    (h1 : ∀ (i) (hi : i < (syms1 (A := extA w m n)).length),
      ∀ q₀ < Q, f1 i q₀ = d1 (syms1 (A := extA w m n))[i] q₀)
    (h2 : ∀ (i) (hi : i < (syms2 (A := extA w m n)).length),
      ∀ q₀ < Q, ∀ q₁ < Q, f2 i q₀ q₁ = d2 (syms2 (A := extA w m n))[i] q₀ q₁) :
    mkFlatDFTA Q (2 ^ m * 2 ^ n) (parseAlphaNumSym1 w * (2 ^ m * 2 ^ n)) (2 ^ m * 2 ^ n)
        f0 f1 f2 acc = FlatBinaryDFTA.ofRules (extA w m n) Q d0 d1 d2 acc := by
  obtain ⟨⟨hl0, -⟩, ⟨hl1, -⟩, ⟨hl2, -⟩⟩ := extSyms_all w m n
  have hfm {α β : Type} (l : List α) (g : ℕ → List β) (k : α → List β)
      (h : ∀ (i) (hi : i < l.length), g i = k l[i]) : (List.range l.length).flatMap g =
      l.flatMap k := List.flatMap_def .. ▸ List.flatMap_def .. ▸ congrArg List.flatten
    (List.ext_getElem (by simp) fun i hi _ => by simp [h i (by simpa using hi)])
  rw [Nat.one_mul] at hl0 hl2
  unfold mkFlatDFTA FlatBinaryDFTA.ofRules
  exact congr (congr (congr (congr (congr (congr (congrArg (FlatBinaryDFTA.mk Q) hl0.symm) hl1.symm)
      hl2.symm) (hl0 ▸ List.ext_getElem (by simp) fun i hi _ => by simp [h0 i (by simpa using hi)]))
    (hl1 ▸ hfm _ _ _ fun i hi => List.ext_getElem (by simp) fun q hq _ => by
      simp [h1 i hi q (by simpa using hq)]))
    (hl2 ▸ hfm _ _ _ fun i hi => List.flatMap_congr fun q₀ hq₀ =>
      List.ext_getElem (by simp) fun q₁ hq₁ _ => by
        simp [h2 i hi q₀ (List.mem_range.mp hq₀) q₁ (by simpa using hq₁)])) rfl
private theorem flatMaskOf_eq_foldl_mask {Q : ℕ} {qs : List ℕ} (hqs : ∀ q ∈ qs, q < Q) :
    flatMaskOf Q qs = qs.foldl (fun acc r => acc ||| (1 <<< r)) 0 := by
  have hbit (l : List ℕ) (init k : ℕ) :
      (l.foldl (fun acc r => acc ||| (1 <<< r)) init).testBit k = true ↔
        init.testBit k = true ∨ k ∈ l := by
    induction l generalizing init with
    | nil => simp
    | cons _ _ ih =>
      rw [List.foldl_cons, ih, Nat.testBit_or, Bool.or_eq_true, Nat.shiftLeft_eq, Nat.one_mul,
        Nat.testBit_two_pow]
      simp only [decide_eq_true_eq, List.mem_cons]
      tauto
  refine Nat.eq_of_testBit_eq fun k => Bool.eq_iff_iff.mpr ?_
  rw [flatMaskOf, testBit_lsbValue, hbit qs 0 k]
  simp only [Nat.zero_testBit, Bool.false_eq_true, false_or, List.getD_eq_getElem?_getD,
    List.getElem?_map]
  if hk : k < Q then simp [List.getElem?_eq_getElem (show k < (List.range Q).length by simpa)]
  else simpa [List.getElem?_eq_none (show (List.range Q).length ≤ k by
      simpa using Nat.le_of_not_lt hk)] using fun hmem => hk (hqs k hmem)
private theorem val_equivFin_snoc (bs : Fin m → Bool) (b : Bool) :
    (equivFin (m + 1) (Fin.snoc bs b)).val = (equivFin m bs).val + if b then 2 ^ m else 0 := by
  rw [← lsbValue_ofFn, ← lsbValue_ofFn, List.ofFn_succ', Fin.snoc_last, List.concat_eq_append]
  cases b <;> simp [lsbValue_append, lsbValue_singleton]
private theorem boundedTwoPow_of_mul_le (hN : 2 ^ m * 2 ^ n ≤ N) :
    boundedTwoPow m N = 2 ^ m ∧ boundedTwoPow n N = 2 ^ n ∧ 2 ^ m ≤ N ∧ 2 ^ n ≤ N :=
  have hm := (Nat.le_mul_of_pos_right _ (Nat.pow_pos Nat.two_pos)).trans hN
  have hn := (Nat.le_mul_of_pos_left _ (Nat.pow_pos Nat.two_pos)).trans hN
  ⟨by rw [boundedTwoPow_eq_min, Nat.min_eq_right (by omega)],
   by rw [boundedTwoPow_eq_min, Nat.min_eq_right (by omega)], hm, hn⟩
private theorem capDFTA_of_validFor {M : FlatBinaryDFTA} (hV : M.ValidFor (extA w m n))
    (hQ : M.numStates ≤ N) (hmn : 2 ^ m * 2 ^ n ≤ N) : capDFTA w N M = M := by
  obtain ⟨⟨hl0, -⟩, ⟨hl1, -⟩, ⟨hl2, -⟩⟩ := extSyms_all w m n
  obtain ⟨⟨-, h0, h1, h2, ha, hs0, hs1, hs2⟩, hr0, hr1, hr2⟩ := hV
  rw [Nat.one_mul] at hl0 hl2
  suffices isBoundedDFTA w N M = true by simp [capDFTA, this]
  simp only [isBoundedDFTA, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    h0, h1, h2, ha, hr0, hr1, hr2, hl0, hl1, hl2]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hQ, hmn⟩, Nat.mul_le_mul_left _ hmn⟩, hmn⟩, hmn⟩,
      Nat.mul_le_mul (Nat.mul_le_mul_left _ hmn) hQ⟩,
      Nat.mul_le_mul (Nat.mul_le_mul hmn hQ) hQ⟩, hQ⟩, fun q hq => (hs0 q hq).le.trans hQ⟩,
      fun q hq => (hs1 q hq).le.trans hQ⟩, fun q hq => (hs2 q hq).le.trans hQ⟩
private theorem flatLabelDFTA_eq {kind a b : ℕ} (hN : 2 ^ m * 2 ^ n ≤ N)
    (hQ : (if kind = 3 then 1 else if kind = 4 then 3 else 2) ≤ N)
    (p : (extA w m n).Symbol → Bool) (hp : kind ≠ 3 → ∀ f : (extA w m n).Symbol,
      labelPred kind a b f.symbol.rank (parseSymIdx f.symbol)
        (equivFin m f.vars).val (equivFin n f.sets).val = p f) :
    flatLabelDFTA w N m n kind a b =
      if kind = 3 then FlatBinaryDFTA.constDFTA (extA w m n) false
      else if kind = 4 then FlatBinaryDFTA.existsUniqueLabelDFTA (extA w m n) p
      else FlatBinaryDFTA.forallLabelDFTA (extA w m n) p := by
  obtain ⟨hbm, hbn, hm, hn⟩ := boundedTwoPow_of_mul_le hN
  obtain ⟨hd0, hd1, hd2⟩ := extSyms_all w m n
  simp only [flatLabelDFTA, hbm, hbn, decide_eq_true hm, decide_eq_true hn, decide_eq_true hN,
    decide_eq_true hQ, Bool.and_self, ↓reduceIte]
  if h3 : kind = 3 then
    subst h3
    exact mkFlatDFTA_eq_ofRules (fun _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ _ _ _ => rfl)
  else
    have hpr {r bLen} {L : List (extA w m n).Symbol} (hd : ExtSymDecode r L bLen) (i)
        (hi : i < L.length) : labelPred kind a b r (i / (2 ^ m * 2 ^ n)) ((i / 2 ^ n) % 2 ^ m)
          (i % 2 ^ n) = p L[i] := let ⟨hr, h1, h2, h3', _⟩ := hd.2 i hi
      hr ▸ h1 ▸ h2 ▸ h3' ▸ hp h3 L[i]
    simp only [h3, ↓reduceIte]
    split_ifs <;> exact mkFlatDFTA_eq_ofRules (fun i hi => by simp [hpr hd0 i hi])
      (fun i hi _ _ => by simp [hpr hd1 i hi]) (fun i hi _ _ _ _ => by simp [hpr hd2 i hi])
private theorem flatChildDFTA_eq {k : ℕ} (x y : Fin m) (hN : 2 ^ m * 2 ^ n ≤ N) (h4 : 4 ≤ N) :
    flatChildDFTA w N m n k x.val y.val =
      FlatBinaryDFTA.existsChildDFTA (extA w m n) k (·.vars x) (·.vars y) := by
  obtain ⟨hbm, hbn, hm, hn⟩ := boundedTwoPow_of_mul_le hN
  obtain ⟨⟨-, ha0⟩, ⟨-, ha1⟩, ⟨-, ha2⟩⟩ := extSyms_all w m n
  simp only [flatChildDFTA, hbm, hbn, decide_eq_true hm, decide_eq_true hn, decide_eq_true hN,
    decide_eq_true h4, Bool.and_self, ↓reduceIte, FlatBinaryDFTA.existsChildDFTA]
  exact mkFlatDFTA_eq_ofRules (fun i hi => by simp [← (ha0 i hi).2.2.1, testBit_equivFin])
    (fun i hi _ _ => by simp [← (ha1 i hi).2.2.1, testBit_equivFin])
    (fun i hi _ _ _ _ => by simp [← (ha2 i hi).2.2.1, testBit_equivFin])
private theorem flatProd_eq {isAnd : Bool} {M₁ M₂ : FlatBinaryDFTA}
    (h₁ : M₁.ValidFor (extA w m n)) (h₂ : M₂.ValidFor (extA w m n))
    (hN : M₁.numStates * M₂.numStates ≤ N) : flatProd N isAnd M₁ M₂ =
      FlatBinaryDFTA.prod (extA w m n) M₁ M₂ (if isAnd then (· && ·) else fun a b => !a || b) := by
  obtain ⟨⟨hl0, ha0⟩, ⟨hl1, ha1⟩, ⟨hl2, ha2⟩⟩ := extSyms_all w m n
  rw [Nat.one_mul] at hl0 hl2
  simp only [flatProd, FlatBinaryDFTA.prod, decide_eq_true h₁.1.1, decide_eq_true h₂.1.1,
    decide_eq_true hN, Bool.and_self, ↓reduceIte, h₁.2.1, h₁.2.2.1, h₁.2.2.2, hl0, hl1, hl2]
  cases isAnd <;> exact mkFlatDFTA_eq_ofRules (fun i hi => by rw [(ha0 i hi).2.2.2.2])
    (fun i hi _ _ => by rw [(ha1 i hi).2.2.2.2]) (fun i hi _ _ _ _ => by rw [(ha2 i hi).2.2.2.2])
private theorem flatProject_eq (isVar : Bool) {M : FlatBinaryDFTA}
    (hM : M.ValidFor (extA w (if isVar then m + 1 else m) (if isVar then n else n + 1)))
    (hQN : M.numStates ≤ N) (h2Q : 2 ^ M.numStates ≤ N) (hmn : 2 ^ m * 2 ^ n ≤ N) :
    flatProject w N m n isVar M = if isVar then
        M.projectPowerset (A := extA w (m + 1) n) (B := extA w m n) fun e =>
          [⟨e.symbol, Fin.snoc e.vars false, e.sets⟩, ⟨e.symbol, Fin.snoc e.vars true, e.sets⟩]
      else M.projectPowerset (A := extA w m (n + 1)) (B := extA w m n) fun e =>
          [⟨e.symbol, e.vars, Fin.snoc e.sets false⟩,
            ⟨e.symbol, e.vars, Fin.snoc e.sets true⟩] := by
  have hbm := boundedTwoPow_of_mul_le hmn
  obtain ⟨⟨-, ha0⟩, ⟨-, ha1⟩, ⟨-, ha2⟩⟩ := extSyms_all w m n
  simp only [flatProject, hbm.1, hbm.2.1, boundedTwoPow_eq_min M.numStates N ▸
    Nat.min_eq_right (by omega), decide_eq_true hM.1.1, decide_eq_true hQN,
    decide_eq_true hbm.2.2.1, decide_eq_true hbm.2.2.2, decide_eq_true hmn, decide_eq_true h2Q,
    Bool.and_self, ↓reduceIte]
  cases isVar <;> simp only [Bool.false_eq_true, ↓reduceIte]
  all_goals
    rw [FlatBinaryDFTA.projectPowerset]
    exact mkFlatDFTA_eq_ofRules
      (fun i hi => by
        rw [flatMaskOf_eq_foldl_mask fun _ h => by
          rcases (by simpa using h : _ = _ ∨ _ = _) with rfl | rfl <;> exact M.step0_lt hM.1 _]
        refine congrArg (List.foldl _ 0) ?_
        change [M.step0 _, M.step0 _] = [M.step0 _, M.step0 _]
        simp [symIdx, extSymIdx, (ha0 i hi).2.1, (ha0 i hi).2.2.1, (ha0 i hi).2.2.2.1,
          val_equivFin_snoc, Nat.pow_succ'])
      (fun i hi _ _ => by
        rw [flatMaskOf_eq_foldl_mask fun _ h => by
          rcases (by simpa using h : (∃ q, _) ∨ ∃ q, _) with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;>
            exact M.step1_lt hM.1 _ _]
        refine congrArg (List.foldl _ 0) ?_
        change _ ++ (_ ++ []) = _ ++ (_ ++ [])
        simp [symIdx, extSymIdx, (ha1 i hi).2.1, (ha1 i hi).2.2.1, (ha1 i hi).2.2.2.1,
          val_equivFin_snoc, Nat.pow_succ'])
      fun i hi _ _ _ _ => by
        rw [flatMaskOf_eq_foldl_mask fun _ h => by
          rcases (by simpa using h : (∃ q, _) ∨ ∃ q, _) with
            ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;> exact M.step2_lt hM.1 _ _ _]
        refine congrArg (List.foldl _ 0) ?_
        change _ ++ (_ ++ []) = _ ++ (_ ++ [])
        simp [symIdx, extSymIdx, (ha2 i hi).2.1, (ha2 i hi).2.2.1, (ha2 i hi).2.2.2.1,
          val_equivFin_snoc, Nat.pow_succ']
/-- Padding-budget predicate ensuring `compileCore ψ` and its symbol tables fit below `N`. -/
@[expose] def CoreFit (w N m n : ℕ) (ψ : TreeMSO.Formula (ParseAlpha w) m n) : Prop :=
  2 ^ (m + n + ψ.qdepth) ≤ N ∧ Nat.iterPow2 (ψ.qdepth + 1) (4 * ψ.size) ≤ N
private theorem coreFit_le {m' n'} {ψ₁ : PForm w m n} {ψ₂ : PForm w m' n'} (h : CoreFit w N m n ψ₁)
    (hmn : m' + n' + ψ₂.qdepth ≤ m + n + ψ₁.qdepth) (hq : ψ₂.qdepth ≤ ψ₁.qdepth)
    (hs : ψ₂.size ≤ ψ₁.size) : CoreFit w N m' n' ψ₂ :=
  ⟨(Nat.pow_le_pow_right Nat.two_pos hmn).trans h.1,
    ((Nat.sub_add_cancel (Nat.add_le_add_right hq 1) ▸
      Nat.iterPow2_add _ (ψ₂.qdepth + 1) (4 * ψ₂.size) ▸
      Nat.le_iterPow2 (ψ₁.qdepth + 1 - (ψ₂.qdepth + 1))
        (Nat.iterPow2 (ψ₂.qdepth + 1) (4 * ψ₂.size))).trans
      (Nat.iterPow2_mono _ (Nat.mul_le_mul_left 4 hs))).trans h.2⟩
/-- `CoreFit` descends to both sides of an implication. -/
theorem coreFit_imp {φ ψ : TreeMSO.Formula (ParseAlpha w) m n} (h : CoreFit w N m n (.imp φ ψ)) :
    CoreFit w N m n φ ∧ CoreFit w N m n ψ :=
  ⟨coreFit_le h (Nat.add_le_add_left (le_max_left _ _) _) (le_max_left _ _)
      (Nat.le_trans (Nat.le_add_left φ.size 1) (Nat.le_add_right _ _)),
   coreFit_le h (Nat.add_le_add_left (le_max_right _ _) _) (le_max_right _ _) (Nat.le_add_left _ _)⟩
/-- `CoreFit` descends through a first-order existential quantifier. -/
theorem coreFit_ex {φ : TreeMSO.Formula (ParseAlpha w) (m + 1) n} (h : CoreFit w N m n (.ex φ)) :
    CoreFit w N (m + 1) n φ :=
  coreFit_le h (Formula.qdepth_ex φ ▸ Nat.le_of_eq (by omega)) (Nat.le_succ _) (Nat.le_add_left _ _)
/-- `CoreFit` descends through a second-order existential quantifier. -/
theorem coreFit_exSet {φ : TreeMSO.Formula (ParseAlpha w) m (n + 1)}
    (h : CoreFit w N m n (.exSet φ)) : CoreFit w N m (n + 1) φ :=
  coreFit_le h (Formula.qdepth_exSet φ ▸ Nat.le_of_eq (by omega))
    (Nat.le_succ _) (Nat.le_add_left _ _)
private theorem coreFit_aux {ψ : PForm w m n} (h : CoreFit w N m n ψ) :
    2 ^ m * 2 ^ n ≤ N ∧ 4 ≤ N ∧ (compileCore ψ).numStates ≤ N :=
  have := ψ.size_pos
  ⟨(Nat.pow_add 2 m n ▸ Nat.pow_le_pow_right Nat.two_pos (Nat.le_add_right (m + n) ψ.qdepth)).trans
    h.1, ((by omega : 4 ≤ 4 * ψ.size).trans (Nat.le_iterPow2 _ _)).trans h.2,
    (numStates_compileCore_le ψ).trans h.2⟩
private theorem capLabel_eq {kind a b : ℕ} {φ : PForm w m n} (h : CoreFit w N m n φ) (p)
    (hp : kind ≠ 3 → ∀ f : (extA w m n).Symbol, labelPred kind a b f.symbol.rank
      (parseSymIdx f.symbol) (equivFin m f.vars).val (equivFin n f.sets).val = p f)
    (heq : (if kind = 3 then FlatBinaryDFTA.constDFTA (extA w m n) false
      else if kind = 4 then FlatBinaryDFTA.existsUniqueLabelDFTA (extA w m n) p
      else FlatBinaryDFTA.forallLabelDFTA (extA w m n) p) = compileCore φ) :
    capDFTA w N (flatLabelDFTA w N m n kind a b) = compileCore φ := by
  obtain ⟨hmn, h4, hQ⟩ := coreFit_aux h
  rw [flatLabelDFTA_eq hmn (by split_ifs <;> omega) p hp, heq]
  exact capDFTA_of_validFor (validFor_compileCore φ) hQ hmn
private theorem flatSym_eq {s : ParseSym w} (hs : s.rank = 1) (x : Fin m)
    (h : CoreFit w N m n (.symbol s x)) :
    capDFTA w N (flatLabelDFTA w N m n 0 x.val (parseSymIdx s)) =
      compileCore (A := ParseAlpha w) (n := n) (.symbol s x) :=
  capLabel_eq h (fun f => !f.vars x || decide (f.symbol = s)) (fun _ f => by
    simp only [labelPred, ↓reduceIte, testBit_equivFin]
    congr 1
    refine Bool.eq_iff_iff.mpr ⟨fun h1 => ?_, fun h1 => by simpa [of_decide_eq_true h1] using hs⟩
    obtain ⟨hr, hidx⟩ := Bool.and_eq_true _ _ |>.mp h1
    exact decide_eq_true (Option.some.inj ((getElem?_syms1 (A := ParseAlpha w) f.symbol
      (beq_iff_eq.mp hr)).symm.trans ((beq_iff_eq.mp hidx :
        symIdx (A := ParseAlpha w) f.symbol = symIdx (A := ParseAlpha w) s) ▸
          getElem?_syms1 (A := ParseAlpha w) s hs)))) rfl
private theorem flatChild_eq (k : Fin (ParseAlpha w).maxRank) (x y : Fin m)
    (h : CoreFit w N m n (.child k x y)) : capDFTA w N (flatChildDFTA w N m n k.val x.val y.val) =
      compileCore (A := ParseAlpha w) (n := n) (.child k x y) :=
  flatChildDFTA_eq x y (coreFit_aux h).1 (coreFit_aux h).2.1 ▸
    capDFTA_of_validFor (validFor_compileCore (.child k x y)) (coreFit_aux h).2.2 (coreFit_aux h).1
/-- Soundness of capped equality label compilation under `CoreFit`. -/
theorem flatEq_eq (x y : Fin m) (h : CoreFit w N m n (.eq x y)) :
    capDFTA w N (flatLabelDFTA w N m n 1 x.val y.val) =
      compileCore (A := ParseAlpha w) (n := n) (.eq x y) :=
  capLabel_eq h (fun f => f.vars x == f.vars y)
    (fun _ f => by simp [labelPred, testBit_equivFin]) rfl
/-- Soundness of capped set-membership label compilation under `CoreFit`. -/
theorem flatMem_eq (x : Fin m) (X : Fin n) (h : CoreFit w N m n (.mem x X)) :
    capDFTA w N (flatLabelDFTA w N m n 2 x.val X.val) =
      compileCore (A := ParseAlpha w) (.mem x X) :=
  capLabel_eq h (fun f => !f.vars x || f.sets X)
    (fun _ f => by simp [labelPred, testBit_equivFin]) rfl
/-- Soundness of `flatFalse` under `CoreFit`. -/
theorem flatFalse_eq (h : CoreFit w N m n .falsum) :
    flatFalse w N m n = compileCore (A := ParseAlpha w) (m := m) (n := n) .falsum :=
  capLabel_eq h (fun _ => false) (fun h3 => absurd rfl h3) rfl
/-- Soundness of `flatImp` under `CoreFit`. -/
theorem flatImp_eq {φ ψ : TreeMSO.Formula (ParseAlpha w) m n} {M₁ M₂}
    (h : CoreFit w N m n (.imp φ ψ)) (h₁ : CoreFit w N m n φ → M₁ = compileCore φ)
    (h₂ : CoreFit w N m n ψ → M₂ = compileCore ψ) : flatImp w N M₁ M₂ = compileCore (.imp φ ψ) := by
  obtain ⟨hmn, _, hQ⟩ := coreFit_aux h
  rw [h₁ (coreFit_imp h).1, h₂ (coreFit_imp h).2, flatImp,
    flatProd_eq (isAnd := false) (validFor_compileCore φ) (validFor_compileCore ψ) hQ]
  exact capDFTA_of_validFor (validFor_compileCore (.imp φ ψ)) hQ hmn
private theorem flatNot_eq {φ : PForm w m n} {M} (h : CoreFit w N m n (.not φ))
    (hM : CoreFit w N m n φ → M = compileCore φ) : flatNot w N m n M = compileCore (.not φ) :=
  flatImp_eq h hM flatFalse_eq
/-- Soundness of `flatAnd` under `CoreFit`. -/
theorem flatAnd_eq {φ ψ : TreeMSO.Formula (ParseAlpha w) m n} {M₁ M₂}
    (h : CoreFit w N m n (.and φ ψ)) (h₁ : CoreFit w N m n φ → M₁ = compileCore φ)
    (h₂ : CoreFit w N m n ψ → M₂ = compileCore ψ) :
    flatAnd w N m n M₁ M₂ = compileCore (.and φ ψ) :=
  flatNot_eq h fun h' => flatImp_eq h' h₁ fun h'' => flatNot_eq h'' h₂
private theorem flatOr_eq {φ ψ : PForm w m n} {M₁ M₂} (h : CoreFit w N m n (.or φ ψ))
    (h₁ : CoreFit w N m n φ → M₁ = compileCore φ) (h₂ : CoreFit w N m n ψ → M₂ = compileCore ψ) :
    flatOr w N m n M₁ M₂ = compileCore (.or φ ψ) := flatImp_eq h (fun h' => flatNot_eq h' h₁) h₂
/-- Soundness of `flatEx` under `CoreFit`. -/
theorem flatEx_eq {φ : TreeMSO.Formula (ParseAlpha w) (m + 1) n} {M}
    (h : CoreFit w N m n (.ex φ)) (hM : CoreFit w N (m + 1) n φ → M = compileCore φ) :
    flatEx w N m n M = compileCore (.ex φ) := by
  obtain ⟨hmn, h4, hQ⟩ := coreFit_aux h
  have hφ := coreFit_ex h
  have hU := flatLabelDFTA_eq (w := w) (N := N) (m := m + 1) (n := n) (kind := 4) (a := m) (b := 0)
    (coreFit_aux hφ).1 (Nat.le_trans (by decide) h4) (fun f => f.vars (Fin.last m)) fun _ f => by
      simpa [labelPred] using testBit_equivFin f.vars (Fin.last m)
  simp only [Nat.reduceEqDiff, ↓reduceIte] at hU
  have hVu := FlatBinaryDFTA.validFor_existsUniqueLabelDFTA (extA w (m + 1) n) (·.vars (Fin.last m))
  have h3Q : 3 * (compileCore φ).numStates ≤ N := Nat.lt_two_pow_self.le.trans hQ
  have hVp := FlatBinaryDFTA.validFor_prod (A := extA w (m + 1) n) hVu.1
    (validFor_compileCore φ).1 (· && ·)
  rw [flatEx, hM hφ, hU, flatProd_eq (isAnd := true) hVu (validFor_compileCore φ) h3Q,
    ite_eq_left rfl, capDFTA_of_validFor hVp h3Q (coreFit_aux hφ).1,
    flatProject_eq true hVp h3Q hQ hmn, ite_eq_left rfl]
  exact capDFTA_of_validFor (validFor_compileCore (.ex φ)) hQ hmn
/-- Soundness of `flatExSet` under `CoreFit`. -/
theorem flatExSet_eq {φ : TreeMSO.Formula (ParseAlpha w) m (n + 1)} {M}
    (h : CoreFit w N m n (.exSet φ)) (hM : CoreFit w N m (n + 1) φ → M = compileCore φ) :
    flatExSet w N m n M = compileCore (.exSet φ) := by
  obtain ⟨hmn, _, hQ⟩ := coreFit_aux h
  rw [flatExSet, hM (coreFit_exSet h),
    flatProject_eq false (validFor_compileCore φ) (Nat.lt_two_pow_self.le.trans hQ) hQ hmn]
  exact capDFTA_of_validFor (validFor_compileCore (.exSet φ)) hQ hmn
/-- Soundness of `flatAll` under `CoreFit`. -/
theorem flatAll_eq {φ : TreeMSO.Formula (ParseAlpha w) (m + 1) n} {M}
    (h : CoreFit w N m n (.all φ)) (hM : CoreFit w N (m + 1) n φ → M = compileCore φ) :
    flatAll w N m n M = compileCore (.all φ) :=
  flatNot_eq h fun h' => flatEx_eq h' fun h'' => flatNot_eq h'' hM
private theorem flatAllSet_eq {φ : PForm w m (n + 1)} {M} (h : CoreFit w N m n (.allSet φ))
    (hM : CoreFit w N m (n + 1) φ → M = compileCore φ) : flatAllSet w N m n M =
      compileCore (.allSet φ) := flatNot_eq h fun h' => flatExSet_eq h' fun h'' => flatNot_eq h'' hM
private theorem flatISup_eq {α : Type*} (xs : List α) (fFlat : α → FlatBinaryDFTA)
    (fForm : α → PForm w m n) (h : CoreFit w N m n (Formula.iSupList (xs.map fForm)))
    (heq : ∀ a ∈ xs, CoreFit w N m n (fForm a) → fFlat a = compileCore (fForm a)) :
    flatISup w N m n (xs.map fFlat) = compileCore (Formula.iSupList (xs.map fForm)) := by
  rw [flatISup, List.foldl_reverse]
  induction xs with
  | nil => exact flatFalse_eq h
  | cons a rest ih =>
    simp only [List.map_cons, List.foldr_cons, Formula.iSupList_cons] at h ⊢
    exact flatOr_eq h (heq a List.mem_cons_self) fun hr =>
      ih hr fun b hb => heq b (List.mem_cons_of_mem _ hb)
private theorem flatIsPrefix_eq (x y : Fin m) (h : CoreFit w N m n (Formula.isPrefix x y)) :
    flatIsPrefix w N m n x.val y.val =
      compileCore (A := ParseAlpha w) (n := n) (Formula.isPrefix x y) := by
  have hfr : List.finRange (ParseAlpha w).maxRank =
      [⟨0, maxRank_parseAlpha w ▸ Nat.zero_lt_two⟩, ⟨1, maxRank_parseAlpha w ▸ Nat.one_lt_two⟩] :=
    List.ext_getElem (by simp [maxRank_parseAlpha]) fun i hi _ => by
      simp only [List.length_finRange, maxRank_parseAlpha] at hi
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> simp
  simp only [Formula.isPrefix, hfr, List.map_cons, List.map_nil, Formula.iSupList_cons,
    Formula.iSupList_nil] at h ⊢
  simpa only [flatIsPrefix, Fin.val_last, Fin.val_castSucc] using
    flatAllSet_eq h fun h => flatImp_eq h (fun h => flatAnd_eq h (flatMem_eq x (Fin.last n))
      fun h => flatAll_eq h fun h => flatAll_eq h fun h => flatImp_eq h
        (fun h => flatAnd_eq h (flatMem_eq (Fin.castSucc (Fin.last m)) (Fin.last n))
          fun h => flatOr_eq h (flatChild_eq ⟨0, maxRank_parseAlpha w ▸ Nat.zero_lt_two⟩
              (Fin.castSucc (Fin.last m)) (Fin.last (m + 1)))
            fun h => flatOr_eq h (flatChild_eq ⟨1, maxRank_parseAlpha w ▸ Nat.one_lt_two⟩
                (Fin.castSucc (Fin.last m)) (Fin.last (m + 1))) flatFalse_eq)
        (flatMem_eq (Fin.last (m + 1)) (Fin.last n))) (flatMem_eq y (Fin.last n))
private theorem map_range_eq_map_finRange {α : Type*} (k : ℕ) (f : ℕ → α) :
    (List.range k).map f = (List.finRange k).map fun i => f i.val := by
  rw [← List.map_coe_finRange_eq_range, List.map_map]
  rfl
/-- Soundness of `flatIsForget` under `CoreFit`. -/
theorem flatIsForget_eq (x : Fin m) (h : CoreFit w N m n (isForgetFormula w x)) :
    flatIsForget w N m n x.val = compileCore (A := ParseAlpha w) (n := n)
      (isForgetFormula w x) := by
  rw [flatIsForget, map_range_eq_map_finRange]
  exact flatISup_eq (List.finRange (w + 1)) _ _ h fun c _ => flatSym_eq (s := .forget c) rfl x
/-- Soundness of `flatIsIntroEdge` under `CoreFit`. -/
theorem flatIsIntroEdge_eq (x : Fin m) (h : CoreFit w N m n (isIntroEdgeFormula w x)) :
    flatIsIntroEdge w N m n x.val = compileCore (A := ParseAlpha w) (n := n)
      (isIntroEdgeFormula w x) := by
  let ps := (List.finRange (w + 1)).flatMap fun a => (List.finRange (w + 1)).map (a, ·)
  have hf : isIntroEdgeFormula (n := n) w x =
      Formula.iSupList (ps.map fun p => Formula.symbol (ParseSym.introEdge p.1 p.2) x) := by
    simp [isIntroEdgeFormula, ps, List.map_flatMap, List.map_map, Function.comp_def]
  rw [flatIsIntroEdge, show ((List.range (w + 1)).flatMap fun a => (List.range (w + 1)).map fun b =>
      capDFTA w N (flatLabelDFTA w N m n 0 x.val ((w + 1) + (a * (w + 1) + b)))) = ps.map fun p =>
      capDFTA w N (flatLabelDFTA w N m n 0 x.val ((w + 1) + (p.1.val * (w + 1) + p.2.val))) by
    simp only [ps, ← List.map_coe_finRange_eq_range, List.map_flatMap, List.flatMap_map,
      List.map_map, Function.comp_def], hf]
  exact flatISup_eq ps _ _ (hf ▸ h) fun p _ => flatSym_eq (s := .introEdge p.1 p.2) rfl x
/-- Soundness of `flatIncDFTA` under `CoreFit`. -/
theorem flatIncDFTA_eq (e x : Fin m) (h : CoreFit w N m n (incFormula w e x)) :
    flatIncDFTA w N m n e.val x.val =
      compileCore (A := ParseAlpha w) (n := n) (incFormula w e x) := by
  dsimp only [flatIncDFTA, incFormula] at h ⊢
  rw [map_range_eq_map_finRange (w + 1) (fun c => flatAnd w N m n _ _)]
  refine flatISup_eq (List.finRange (w + 1)) _ _ h fun c _ hc => flatAnd_eq hc (fun hs => by
      rw [edgeHasSlotFormula] at hs ⊢
      rw [map_range_eq_map_finRange]
      exact flatISup_eq (List.finRange (w + 1)) _ _ hs fun b _ ho =>
        flatOr_eq ho (flatSym_eq (s := .introEdge c b) rfl e)
          (flatSym_eq (s := .introEdge b c) rfl e)) fun hl => by
    rw [isLowestStrictPrefixForgetFormula] at hl ⊢
    exact flatAnd_eq hl (flatSym_eq (s := .forget c) rfl x) fun h1 =>
      flatAnd_eq h1 (flatIsPrefix_eq x e) fun h2 =>
      flatAnd_eq h2 (fun h3 => flatNot_eq h3 (flatEq_eq x e)) fun h4 =>
      flatAll_eq h4 fun h5 => flatImp_eq h5 (fun h6 =>
        flatAnd_eq h6 (flatIsPrefix_eq x.castSucc (Fin.last m)) fun h7 =>
        flatAnd_eq h7 (flatIsPrefix_eq (Fin.last m) e.castSucc) fun h8 =>
        flatAnd_eq h8 (fun h9 => flatNot_eq h9 (flatEq_eq (Fin.last m) x.castSucc))
          fun h9 => flatNot_eq h9 (flatEq_eq (Fin.last m) e.castSucc))
        fun h6 => flatNot_eq h6 (flatSym_eq (s := .forget c) rfl (Fin.last m))
end FlatSoundness
end Courcelle
end Cslib.Complexity
