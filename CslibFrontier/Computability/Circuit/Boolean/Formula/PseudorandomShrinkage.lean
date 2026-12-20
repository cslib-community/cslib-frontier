/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.Formula.Subbotovskaya
public import CslibFrontier.Probability.KWiseIndependent
public import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Block decomposition for limited-independence formula shrinkage

A De Morgan formula can be decomposed into small blocks whose connections use at most one
occurrence of a distinguished variable in each unary block. Such a block is unate in that
variable, so its restricted size can be paid for by the sizes of its two cofactors and the
size of the connected subtree, counted once. Each cofactor uses at most the block's original
leaf budget. Consequently limited independence preserves the expected cost of each block.
This is the block-decomposition strategy of [HiraharaSanthanam2017, Section 4.1], following
[ImpagliazzoMekaZuckerman2012].

## Main definitions

* `Cslib.Circuits.Boolean.BlockTree` is a tree of bounded-leaf blocks joined by unary
  substitutions and binary gates.

## Main results

* `Cslib.Circuits.Boolean.BlockTree.exists_blockTree_decomp` decomposes each formula into
  blocks with parameter `B ≥ 1` and bounds their number.
* `Cslib.Circuits.Boolean.BlockTree.formulaSize_restrict_le_sum` bounds restricted formula size
  by the total block cost.
* `Cslib.Circuits.Boolean.BlockTree.expect_restrictedCost_comp_hash_eq` transfers the
  block-cost expectation from limited-independence sampling to independent decoding.
-/

public section

namespace Cslib.Circuits

open Boolean BitString Finset Function
open scoped BigOperators

namespace Formula

variable {n : ℕ}

@[simp] private theorem leafSizeIn_last_lift (G : Formula signature n) :
    G.lift.leafSizeIn {Fin.last n} = 0 := by
  induction G with
  | input i => simp [lift, rename, Fin.castSucc_ne_last]
  | gate op args ih =>
    simp only [lift, rename, gate_bind, leafSizeIn_gate] at ih ⊢
    exact Finset.sum_eq_zero fun j _ => ih j

@[simp] private theorem leafSizeIn_compl_lift (G : Formula signature n) :
    G.lift.leafSizeIn ({Fin.last n}ᶜ) = G.leafSize := by
  have h := G.lift.leafSizeIn_add_leafSizeIn_compl {Fin.last n}
  rw [leafSizeIn_last_lift, leafSize_lift, zero_add] at h
  exact h

/-- Substituting a constant for the last input leaves only the remaining input leaves. -/
@[simp] theorem leafSize_substLast_const (F : Formula signature (n + 1)) (b : Bool) :
    (F.substLast (const b)).leafSize = F.leafSizeIn ({Fin.last n}ᶜ) := by
  induction F with
  | input i =>
    refine Fin.lastCases ?_ ?_ i <;> simp [Fin.castSucc_ne_last]
  | gate op args ih =>
    simp only [gate_substLast, leafSize_gate, leafSizeIn_gate, ih]

private def LastUnate (f : BooleanFunction (n + 1)) : Prop :=
  (∀ x, f (Fin.snoc x false) ≤ f (Fin.snoc x true)) ∨
    (∀ x, f (Fin.snoc x true) ≤ f (Fin.snoc x false))

private theorem eval_last_eq_of_leafSizeIn_eq_zero (F : Formula signature (n + 1))
    (hF : F.leafSizeIn {Fin.last n} = 0) (x : BitString n) :
    F.eval interpretation (Fin.snoc x false) = F.eval interpretation (Fin.snoc x true) := by
  refine dependsOn_eval_of_leafSizeIn_eq_zero hF interpretation fun j hj => ?_
  refine Fin.lastCases ?_ ?_ j hj
  · simp
  · intro i _
    simp

private theorem lastUnate_bin (op : Bool → Bool → Bool)
    (hop : ∀ a b c d, a ≤ b → c ≤ d → op a c ≤ op b d)
    (F G : Formula signature (n + 1))
    (hF : LastUnate (F.eval interpretation)) (hG : LastUnate (G.eval interpretation))
    (h : F.leafSizeIn {Fin.last n} = 0 ∨ G.leafSizeIn {Fin.last n} = 0) :
    LastUnate (fun x => op (F.eval interpretation x) (G.eval interpretation x)) := by
  rcases h with h | h
  · have he := eval_last_eq_of_leafSizeIn_eq_zero F h
    rcases hG with hG | hG
    · exact Or.inl fun x => hop _ _ _ _ (he x).le (hG x)
    · exact Or.inr fun x => hop _ _ _ _ (he x).symm.le (hG x)
  · have he := eval_last_eq_of_leafSizeIn_eq_zero G h
    rcases hF with hF | hF
    · exact Or.inl fun x => hop _ _ _ _ (hF x) (he x).le
    · exact Or.inr fun x => hop _ _ _ _ (hF x) (he x).symm.le

private theorem lastUnate_eval (F : Formula signature (n + 1))
    (hF : F.leafSizeIn {Fin.last n} ≤ 1) : LastUnate (F.eval interpretation) := by
  induction F with
  | input i =>
    refine Fin.lastCases ?_ ?_ i
    · exact Or.inl fun x => by simp
    · intro j
      exact Or.inl fun x => by simp
  | gate op args ih =>
    cases op with
    | const b => exact Or.inl fun _ => le_rfl
    | not =>
      rw [gate_not_eq] at hF ⊢
      have h := ih 0 (by simpa using hF)
      have hn : ∀ a b : Bool, a ≤ b → (!b) ≤ (!a) := by decide
      rcases h with h | h
      · exact Or.inr fun x => hn _ _ (h x)
      · exact Or.inl fun x => hn _ _ (h x)
    | and =>
      rw [gate_and_eq] at hF ⊢
      simp only [leafSizeIn_and] at hF
      simpa only [LastUnate, eval_and] using
        lastUnate_bin (· && ·) (by decide) (args 0) (args 1)
          (ih 0 (by omega)) (ih 1 (by omega)) (by omega)
    | or =>
      rw [gate_or_eq] at hF ⊢
      simp only [leafSizeIn_or] at hF
      simpa only [LastUnate, eval_or] using
        lastUnate_bin (· || ·) (by decide) (args 0) (args 1)
          (ih 0 (by omega)) (ih 1 (by omega)) (by omega)

end Formula

namespace Boolean

open Formula

/-! ### `BlockTree` `B`-decomposition -/

/-- Tree of bounded-leaf formula blocks connected via single-leaf-in-`★` unary blocks and binary
De Morgan gates. -/
inductive BlockTree (N : ℕ) : Type
  | leaf (C : Formula signature N)
  | unary (C : Formula signature (N + 1)) (t : BlockTree N)
  | binary (isOr : Bool) (t₁ t₂ : BlockTree N)

namespace BlockTree

variable {N : ℕ}

/-- Boolean evaluation of a `BlockTree`. -/
@[expose] def eval : BlockTree N → BitString N → Bool
  | leaf C, x => C.eval interpretation x
  | unary C t, x => C.eval interpretation (Fin.snoc (α := fun _ => Bool) x (t.eval x))
  | binary isOr t₁ t₂, x => if isOr then t₁.eval x || t₂.eval x else t₁.eval x && t₂.eval x

/-- Total original input leaves across all blocks of a `BlockTree`. -/
@[expose] def origLeaves : BlockTree N → ℕ
  | leaf C => C.leafSize
  | unary C t => C.leafSizeIn ({Fin.last N}ᶜ) + t.origLeaves
  | binary _ t₁ t₂ => t₁.origLeaves + t₂.origLeaves

/-- Number of blocks (both `leaf` and `unary`) in a `BlockTree`. -/
@[expose] def numBlocks : BlockTree N → ℕ
  | leaf _ => 1
  | unary _ t => 1 + t.numBlocks
  | binary _ t₁ t₂ => t₁.numBlocks + t₂.numBlocks

/-- Validity of a `BlockTree` with block leaf cap `B`. -/
@[expose] def IsValid (B : ℕ) : BlockTree N → Prop
  | leaf C => C.leafSize ≤ B
  | unary C t => C.leafSizeIn {Fin.last N} ≤ 1 ∧ C.leafSizeIn ({Fin.last N}ᶜ) ≤ B ∧ t.IsValid B
  | binary _ t₁ t₂ => t₁.IsValid B ∧ t₂.IsValid B

private def uHead : BlockTree N → ℕ
  | unary _ _ => 1
  | _ => 0

private theorem mul_numBlocks_le (T : BlockTree N) (B : ℕ) :
    B * T.numBlocks ≤ B * (T.numBlocks - T.uHead) + B := by
  cases T <;> simp [uHead, numBlocks, mul_add, add_comm]

private def hSize : BlockTree N → ℕ
  | unary C _ => C.leafSizeIn ({Fin.last N}ᶜ)
  | _ => 0

private def mkOp {M : ℕ} (isOr : Bool) (A B : Formula signature M) : Formula signature M :=
  if isOr then A.or B else A.and B

@[simp] private theorem eval_mkOp {M : ℕ} (isOr : Bool) (A B : Formula signature M)
    (x : BitString M) :
    (mkOp isOr A B).eval interpretation x =
      (if isOr then A.eval interpretation x || B.eval interpretation x
       else A.eval interpretation x && B.eval interpretation x) := by
  cases isOr <;> simp [mkOp]

@[simp] private theorem leafSize_mkOp {M : ℕ} (isOr : Bool) (A B : Formula signature M) :
    (mkOp isOr A B).leafSize = A.leafSize + B.leafSize := by
  cases isOr <;> simp [mkOp]

@[simp] private theorem leafSizeIn_mkOp {M : ℕ} (isOr : Bool) (A B : Formula signature M)
    (Y : Finset (Fin M)) :
    (mkOp isOr A B).leafSizeIn Y = A.leafSizeIn Y + B.leafSizeIn Y := by
  cases isOr <;> simp [mkOp]

private theorem decomp_small_big {B : ℕ} (isOr : Bool) (G : Formula signature N)
    (hGLe : G.leafSize ≤ B) (TH : BlockTree N) (LH : ℕ)
    (hTHv : TH.IsValid B) (hTHo : TH.origLeaves = LH)
    (hTHb : B * (TH.numBlocks - TH.uHead) + 2 * TH.hSize + 2 * B ≤ 4 * LH) :
    ∃ T : BlockTree N, T.IsValid B ∧
      (∀ x, T.eval x =
        (if isOr then G.eval interpretation x || TH.eval x
         else G.eval interpretation x && TH.eval x)) ∧
      T.origLeaves = G.leafSize + LH ∧
      B * (T.numBlocks - T.uHead) + 2 * T.hSize + 2 * B ≤ 4 * (G.leafSize + LH) := by
  by_cases hu : TH.uHead = 0
  · have hs : TH.hSize = 0 := by cases TH <;> simp_all [uHead, hSize]
    refine ⟨unary (mkOp isOr G.lift (input (Fin.last N))) TH,
      ⟨by simp, by simpa using hGLe, hTHv⟩, fun x => ?_, ?_, ?_⟩
    · cases isOr <;> simp [mkOp, eval]
    · simp [origLeaves, hTHo]
    · simp only [numBlocks, uHead, hSize, leafSizeIn_mkOp, leafSizeIn_compl_lift,
        leafSizeIn_input, Finset.mem_compl, Finset.mem_singleton, not_true_eq_false, ↓reduceIte,
        Nat.add_zero, Nat.add_sub_cancel_left] at ⊢
      simp only [hu, hs, Nat.sub_zero, Nat.mul_zero, Nat.add_zero] at hTHb
      omega
  · cases TH with
    | unary C t =>
      by_cases hMerge : G.leafSize + C.leafSizeIn ({Fin.last N}ᶜ) ≤ B
      · refine ⟨unary (mkOp isOr G.lift C) t,
          ⟨by simp [hTHv.1], by simpa using hMerge, hTHv.2.2⟩, fun x => ?_, ?_, ?_⟩
        · cases isOr <;> simp [mkOp, eval]
        · simp only [origLeaves, leafSizeIn_mkOp, leafSizeIn_compl_lift] at hTHo ⊢
          omega
        · simp only [numBlocks, uHead, hSize, leafSizeIn_mkOp, leafSizeIn_compl_lift] at hTHb ⊢
          omega
      · refine ⟨unary (mkOp isOr G.lift (input (Fin.last N))) (unary C t),
          ⟨by simp, by simpa using hGLe, hTHv⟩, fun x => ?_, ?_, ?_⟩
        · cases isOr <;> simp [mkOp, eval]
        · simp only [origLeaves, leafSizeIn_mkOp, leafSizeIn_compl_lift,
            leafSizeIn_input, Finset.mem_compl, Finset.mem_singleton, not_true_eq_false,
            ↓reduceIte, Nat.add_zero] at hTHo ⊢
          omega
        · have hGt : B < G.leafSize + C.leafSizeIn ({Fin.last N}ᶜ) := Nat.lt_of_not_ge hMerge
          simp only [numBlocks, uHead, hSize, leafSizeIn_mkOp, leafSizeIn_compl_lift,
            leafSizeIn_input, Finset.mem_compl, Finset.mem_singleton, not_true_eq_false,
            ↓reduceIte, Nat.add_zero, Nat.add_sub_cancel_left] at hTHb ⊢
          have hMul : B * (1 + t.numBlocks) = B * t.numBlocks + B := by ring
          omega
    | leaf _ | binary _ _ _ => exact (hu rfl).elim

private theorem decomp_binary {B : ℕ} (isOr : Bool) {G H : Formula signature N}
    (ihG : G.leafSize ≤ B ∨ ∃ TG : BlockTree N, TG.IsValid B ∧
      (∀ x, TG.eval x = G.eval interpretation x) ∧ TG.origLeaves = G.leafSize ∧
      B * (TG.numBlocks - TG.uHead) + 2 * TG.hSize + 2 * B ≤ 4 * G.leafSize)
    (ihH : H.leafSize ≤ B ∨ ∃ TH : BlockTree N, TH.IsValid B ∧
      (∀ x, TH.eval x = H.eval interpretation x) ∧ TH.origLeaves = H.leafSize ∧
      B * (TH.numBlocks - TH.uHead) + 2 * TH.hSize + 2 * B ≤ 4 * H.leafSize) :
    (mkOp isOr G H).leafSize ≤ B ∨
      ∃ T : BlockTree N, T.IsValid B ∧
        (∀ x, T.eval x = (mkOp isOr G H).eval interpretation x) ∧
        T.origLeaves = (mkOp isOr G H).leafSize ∧
        B * (T.numBlocks - T.uHead) + 2 * T.hSize + 2 * B ≤ 4 * (mkOp isOr G H).leafSize := by
  by_cases hAll : G.leafSize + H.leafSize ≤ B
  · exact Or.inl (by simpa using hAll)
  · refine Or.inr ?_
    have hGtB : B < G.leafSize + H.leafSize := Nat.lt_of_not_ge hAll
    rcases ihG with hGLe | ⟨TG, hTGv, hTGe, hTGo, hTGb⟩ <;>
      rcases ihH with hHLe | ⟨TH, hTHv, hTHe, hTHo, hTHb⟩
    · exact ⟨binary isOr (leaf G) (leaf H), ⟨hGLe, hHLe⟩,
        fun x => by cases isOr <;> simp [eval, mkOp],
        by simp [origLeaves], by simp [numBlocks, uHead, hSize]; omega⟩
    · obtain ⟨T, hV, hE, hO, hBound⟩ :=
        decomp_small_big isOr G hGLe TH H.leafSize hTHv hTHo hTHb
      refine ⟨T, hV, fun x => ?_, by simpa using hO, by simpa using hBound⟩
      rw [hE x]
      cases isOr <;> simp [mkOp, hTHe x]
    · obtain ⟨T, hV, hE, hO, hBound⟩ :=
        decomp_small_big isOr H hHLe TG G.leafSize hTGv hTGo hTGb
      refine ⟨T, hV, fun x => ?_, by simpa [Nat.add_comm] using hO,
        by simpa [Nat.add_comm] using hBound⟩
      rw [hE x]
      cases isOr <;> simp [mkOp, hTGe x, Bool.or_comm, Bool.and_comm]
    · refine ⟨binary isOr TG TH, ⟨hTGv, hTHv⟩,
        fun x => by cases isOr <;> simp [eval, mkOp, hTGe x, hTHe x],
        by simp [origLeaves, hTGo, hTHo], ?_⟩
      have hG' := TG.mul_numBlocks_le B
      have hH' := TH.mul_numBlocks_le B
      simp only [numBlocks, uHead, hSize, leafSize_mkOp, Nat.sub_zero, Nat.mul_zero, Nat.add_zero]
      rw [Nat.mul_add]
      omega

private theorem decomp_aux (B : ℕ) (hB : 1 ≤ B) (F : Formula signature N) :
    (F.leafSize ≤ B) ∨
      ∃ T : BlockTree N, T.IsValid B ∧ (∀ x, T.eval x = F.eval interpretation x) ∧
        T.origLeaves = F.leafSize ∧
        B * (T.numBlocks - T.uHead) + 2 * T.hSize + 2 * B ≤ 4 * F.leafSize := by
  induction F with
  | input i => exact Or.inl (by simpa using hB)
  | gate op args ih =>
    cases op with
    | const c => exact Or.inl (by simp)
    | not =>
      rw [gate_not_eq]
      rcases ih 0 with hLe | ⟨TG, hTGv, hTGe, hTGo, hTGb⟩
      · exact Or.inl (by simpa [leafSize_not] using hLe)
      · refine Or.inr ?_
        by_cases hu : TG.uHead = 0
        · have hs : TG.hSize = 0 := by cases TG <;> simp_all [uHead, hSize]
          simp only [hu, hs, Nat.sub_zero, Nat.mul_zero, Nat.add_zero] at hTGb
          exact ⟨unary (input (Fin.last N)).not TG, ⟨by simp, by simp, hTGv⟩,
            fun x => by simp [eval, ← hTGe x], by simpa [origLeaves] using hTGo,
            by simpa [numBlocks, uHead, hSize, leafSize_not] using hTGb⟩
        · cases TG with
          | unary C t =>
            exact ⟨unary C.not t, by simpa [IsValid] using hTGv,
              fun x => by simpa [eval] using hTGe x,
              by simpa [origLeaves] using hTGo,
              by simpa [numBlocks, uHead, hSize, leafSize_not] using hTGb⟩
          | leaf _ | binary _ _ _ => exact (hu rfl).elim
    | and =>
      rw [gate_and_eq]
      simpa [mkOp] using decomp_binary false (ih 0) (ih 1)
    | or =>
      rw [gate_or_eq]
      simpa [mkOp] using decomp_binary true (ih 0) (ih 1)

/-- **Block-tree decomposition**: for any `B ≥ 1`, every De Morgan formula `F` decomposes into
a valid `BlockTree` `T` computing the same function with `T.origLeaves = F.leafSize` and
`B * T.numBlocks ≤ 4 * F.leafSize + B`. -/
theorem exists_blockTree_decomp {B : ℕ} (hB : 1 ≤ B) (F : Formula signature N) :
    ∃ T : BlockTree N, T.IsValid B ∧ (∀ x, T.eval x = F.eval interpretation x) ∧
      T.origLeaves = F.leafSize ∧ B * T.numBlocks ≤ 4 * F.leafSize + B := by
  rcases decomp_aux B hB F with hLe | ⟨T, hV, hE, hO, hBound⟩
  · exact ⟨leaf F, hLe, fun _ => rfl, rfl, by simp [numBlocks]⟩
  · refine ⟨T, hV, hE, hO, ?_⟩
    have hMul := T.mul_numBlocks_le B
    omega

/-- Sum of restricted formula sizes of ordinary blocks and of both cofactors of unary
blocks. Each connected subtree is charged once. -/
@[expose] noncomputable def restrictedCost (ρ : PartialAssignment (Fin N)) : BlockTree N → ℕ
  | leaf C => formulaSize (C.eval interpretation ∘ ρ.fill)
  | unary C t =>
      formulaSize ((C.substLast (const false)).eval interpretation ∘ ρ.fill) +
        formulaSize ((C.substLast (const true)).eval interpretation ∘ ρ.fill) +
        t.restrictedCost ρ
  | binary _ t₁ t₂ => t₁.restrictedCost ρ + t₂.restrictedCost ρ

/-- Under any partial assignment `ρ`, the formula size of `(T.eval ∘ ρ.fill)` is at most
`T.restrictedCost ρ`. -/
theorem formulaSize_restrict_le_sum {B : ℕ} (T : BlockTree N) (hT : T.IsValid B)
    (ρ : PartialAssignment (Fin N)) :
    formulaSize (T.eval ∘ ρ.fill) ≤ T.restrictedCost ρ := by
  induction T with
  | leaf C => exact le_rfl
  | unary C t ih =>
    obtain ⟨hStar, _, htv⟩ := hT
    let g (b : Bool) := (C.substLast (const b)).eval interpretation ∘ ρ.fill
    choose F hF hL using fun b => exists_computes_leafSize_eq (g b)
    obtain ⟨H, hH, hHL⟩ := exists_computes_leafSize_eq (t.eval ∘ ρ.fill)
    have htarget (x : BitString N) :
        (unary C t).eval (ρ.fill x) = if t.eval (ρ.fill x) then g true x else g false x := by
      cases hb : t.eval (ρ.fill x) <;> simp [eval, g, hb]
    have hselect : ∀ a b c : Bool, a ≤ b → (a || (c && b)) = (if c then b else a) := by decide
    have hresult : formulaSize ((unary C t).eval ∘ ρ.fill) ≤
        formulaSize (g false) + formulaSize (g true) + H.leafSize := by
      rcases lastUnate_eval C hStar with hu | hu
      · have hc : ((F false).or (H.and (F true))).Computes interpretation
            ((unary C t).eval ∘ ρ.fill) := fun x => by
          simp only [eval_or, eval_and, hF _ x, hH x, Function.comp_apply, htarget]
          exact hselect _ _ _ (by simpa [g] using hu (ρ.fill x))
        simpa [hL, Nat.add_left_comm, Nat.add_comm, Nat.add_assoc] using formulaSize_le hc
      · have hc : ((F true).or (H.not.and (F false))).Computes interpretation
            ((unary C t).eval ∘ ρ.fill) := fun x => by
          simp only [eval_or, eval_and, eval_not, hF _ x, hH x, Function.comp_apply, htarget]
          have hselect' : ∀ a b c : Bool, b ≤ a →
              (b || (!c && a)) = (if c then b else a) := by decide
          exact hselect' _ _ _ (by simpa [g] using hu (ρ.fill x))
        simpa [hL, Nat.add_left_comm, Nat.add_comm, Nat.add_assoc] using formulaSize_le hc
    change _ ≤ formulaSize (g false) + formulaSize (g true) + t.restrictedCost ρ
    rw [hHL] at hresult
    exact hresult.trans (Nat.add_le_add_left (ih htv) _)
  | binary isOr t₁ t₂ ih₁ ih₂ =>
    obtain ⟨h1, h2⟩ := hT
    obtain ⟨F₁, hF₁c, hF₁L⟩ := exists_computes_leafSize_eq (t₁.eval ∘ ρ.fill)
    obtain ⟨F₂, hF₂c, hF₂L⟩ := exists_computes_leafSize_eq (t₂.eval ∘ ρ.fill)
    have hComp : (if isOr then F₁.or F₂ else F₁.and F₂).Computes interpretation
        ((binary isOr t₁ t₂).eval ∘ ρ.fill) := fun x => by
      cases isOr <;> simp [eval, hF₁c x, hF₂c x]
    have hLe := formulaSize_le hComp
    have hLeaf : (if isOr then F₁.or F₂ else F₁.and F₂).leafSize = F₁.leafSize + F₂.leafSize := by
      cases isOr <;> simp
    have ih₁' := ih₁ h1
    have ih₂' := ih₂ h2
    simp only [restrictedCost]
    omega

end BlockTree

section LimitedIndependence

variable {n : ℕ} {ι Y : Type*} [Fintype ι] [Fintype Y] [DecidableEq Y] [Nonempty Y]
  {d : ℕ} {h : ι → Fin n → Y}

private theorem expect_hash_eq_of_dependsOn
    (hh : Probability.IsKWiseIndependentHash d h) {S : Finset (Fin n)} (hS : #S ≤ d)
    {cost : (Fin n → Y) → ℚ≥0} (hcost : DependsOn cost S) :
    (𝔼 i, cost (h i)) = 𝔼 y : Fin n → Y, cost y := by
  classical
  let extend (q : S → Y) (j : Fin n) : Y :=
    if hj : j ∈ S then q ⟨j, hj⟩ else Classical.choice (inferInstance : Nonempty Y)
  let localized (q : S → Y) := cost (extend q)
  have heq (y : Fin n → Y) : localized (S.restrict y) = cost y :=
    hcost fun j hj => by
      have hj' : j ∈ S := hj
      simp [extend, Finset.restrict, hj']
  calc (𝔼 i, cost (h i)) = 𝔼 i, localized (S.restrict (h i)) := by simp only [heq]
    _ = 𝔼 q, localized q := hh.expect_restrict hS localized
    _ = 𝔼 y : Fin n → Y, cost y := by
      simpa only [id_eq, heq] using
        ((Probability.isKWiseIndependentHash_id d).expect_restrict hS localized).symm

/-- After decoding each hash word to a restriction value, the average size of a restricted
block is the same under a limited-independence hash family and a fully independent family,
provided the block has at most as many leaves as the independence order. -/
private theorem expect_formulaSize_comp_hashFill_eq
    (hh : Probability.IsKWiseIndependentHash d h) (decode : Y → Option Bool)
    (F : Formula signature n) (hF : F.leafSize ≤ d) :
    (𝔼 i, (formulaSize (F.eval interpretation ∘
      PartialAssignment.fill (fun j => decode (h i j))) : ℚ≥0)) =
    𝔼 y : Fin n → Y, (formulaSize (F.eval interpretation ∘
      PartialAssignment.fill (fun j => decode (y j))) : ℚ≥0) := by
  let S := (Finset.univ : Finset (Fin n)).filter fun j => 0 < F.leafSizeIn {j}
  have hcard : #S ≤ d := by
    calc #S = ∑ _j ∈ S, (1 : ℕ) := by simp
      _ ≤ ∑ j ∈ S, F.leafSizeIn {j} :=
        Finset.sum_le_sum fun j hj => (Finset.mem_filter.mp hj).2
      _ ≤ F.leafSize := (sum_leafSizeIn_singleton S F).le.trans (leafSizeIn_le_leafSize _ _)
      _ ≤ d := hF
  have hzero : F.leafSizeIn Sᶜ = 0 := by
    rw [← sum_leafSizeIn_singleton]
    apply Finset.sum_eq_zero
    intro j hj
    have := Finset.mem_compl.mp hj
    simpa [S] using this
  have hdep : DependsOn (F.eval interpretation) S := by
    simpa using dependsOn_eval_of_leafSizeIn_eq_zero hzero interpretation
  let restrict (y : Fin n → Y) : BooleanFunction n :=
    F.eval interpretation ∘ PartialAssignment.fill (fun j => decode (y j))
  change (𝔼 i, (formulaSize (restrict (h i)) : ℚ≥0)) =
    𝔼 y, (formulaSize (restrict y) : ℚ≥0)
  refine expect_hash_eq_of_dependsOn hh hcard
    (cost := fun y => (formulaSize (restrict y) : ℚ≥0)) ?_
  intro x y hxy
  have heq : restrict x = restrict y := by
    funext z
    apply hdep
    intro j hj
    change (decode (x j)).getD (z j) = (decode (y j)).getD (z j)
    rw [hxy j hj]
  exact congrArg (fun f => (formulaSize f : ℚ≥0)) heq

/-- Each block in the sum uses at most `d` sampled inputs, so its expected cost can be evaluated
under fully independent sampling. This equality combines those block averages. -/
theorem BlockTree.expect_restrictedCost_comp_hash_eq
    (hh : Probability.IsKWiseIndependentHash d h) (decode : Y → Option Bool)
    (T : BlockTree n) (hT : T.IsValid d) :
    (𝔼 i, (T.restrictedCost (fun j => decode (h i j)) : ℚ≥0)) =
    𝔼 y : Fin n → Y, (T.restrictedCost (fun j => decode (y j)) : ℚ≥0) := by
  induction T with
  | leaf F =>
    exact expect_formulaSize_comp_hashFill_eq hh decode F hT
  | unary F t ih =>
    obtain ⟨_, hF, ht⟩ := hT
    simp only [BlockTree.restrictedCost, Nat.cast_add, Finset.expect_add_distrib]
    have he (b) := expect_formulaSize_comp_hashFill_eq hh decode (F.substLast (const b))
      (by simpa using hF)
    rw [he false, he true, ih ht]
  | binary _ t₁ t₂ ih₁ ih₂ =>
    simp only [BlockTree.restrictedCost, Nat.cast_add, Finset.expect_add_distrib]
    rw [ih₁ hT.1, ih₂ hT.2]

/-- Express the expectation of `cost (draw y)` as a fiber sum over all values in `α`. -/
theorem expect_comp_eq_sum_fiber {α Y R : Type*} [Fintype α] [DecidableEq α] [Fintype Y]
    [Semifield R] [CharZero R] (draw : Y → α) (cost : α → R) :
    (𝔼 y, cost (draw y)) = ∑ ρ, (𝔼 y, if draw y = ρ then (1 : R) else 0) * cost ρ := by
  classical
  have h (y : Y) : cost (draw y) = ∑ ρ, (if draw y = ρ then (1 : R) else 0) * cost ρ := by
    simp [ite_mul]
  simp_rw [h]
  rw [Finset.expect_sum_comm]
  simp_rw [Finset.expect_mul]

/-- Factor the fiber probability of a product-independent decoding map into a coordinate product. -/
theorem expect_decode_fiber_eq_prod {n : ℕ} {Y R : Type*} [Fintype Y]
    [Semifield R] [CharZero R] (decode : Y → Option Bool) (ρ : PartialAssignment (Fin n)) :
    (𝔼 y : Fin n → Y, if (fun j => decode (y j)) = ρ then (1 : R) else 0) =
      ∏ j, (𝔼 y, if decode y = ρ j then (1 : R) else 0) := by
  classical
  by_cases hY : Nonempty Y
  · have hpoint (y : Fin n → Y) :
        (if (fun j => decode (y j)) = ρ then (1 : R) else 0) =
          ∏ j, if decode (y j) = ρ j then (1 : R) else 0 := by
      by_cases h : (fun j => decode (y j)) = ρ
      · simp [congrFun h]
      · simp only [h, ite_false]
        obtain ⟨j, hj⟩ := not_forall.mp fun hall => h (funext hall)
        exact (Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])).symm
    simp_rw [hpoint]
    exact (Probability.isKWiseIndependentHash_id (X := Fin n) (Y := Y) n).expect_prod
      (T := Finset.univ) (by simp) (fun j y => if decode y = ρ j then (1 : R) else 0)
  · have : IsEmpty Y := not_nonempty_iff.mp hY
    cases n with
    | zero =>
      have hfun : ∀ y : Fin 0 → Y, (fun j => decode (y j)) = ρ :=
        fun _ => funext fun j => Fin.elim0 j
      simp [hfun]
    | succ k =>
      have : IsEmpty (Fin (k + 1) → Y) := ⟨fun f => IsEmpty.false (f 0)⟩
      simp

private theorem BlockTree.expect_restrictedCost_le_of_independent {n : ℕ} {Y : Type*}
    [Fintype Y] (decode : Y → Option Bool) {c : ℝ} (hc : 0 ≤ c)
    (hind : ∀ G : Formula signature n,
      (𝔼 y : Fin n → Y, (formulaSize (G.eval interpretation ∘
        PartialAssignment.fill (fun j => decode (y j))) : ℝ)) ≤
        c * (G.leafSize : ℝ) + 1)
    (T : BlockTree n) :
    (𝔼 y : Fin n → Y, (T.restrictedCost (fun j => decode (y j)) : ℝ)) ≤
      2 * c * (T.origLeaves : ℝ) + 2 * (T.numBlocks : ℝ) := by
  induction T with
  | leaf F =>
    simp only [BlockTree.restrictedCost, BlockTree.origLeaves, BlockTree.numBlocks,
      Nat.cast_one, mul_one]
    refine (hind F).trans ?_
    nlinarith [Nat.cast_nonneg (α := ℝ) F.leafSize]
  | unary F t ih =>
    simp only [BlockTree.restrictedCost, BlockTree.origLeaves, BlockTree.numBlocks,
      Nat.cast_add, Nat.cast_one, Finset.expect_add_distrib]
    have hF (b : Bool) := hind (F.substLast (Formula.const b))
    simp only [Formula.leafSize_substLast_const] at hF
    linarith [hF false, hF true, ih]
  | binary _ t₁ t₂ ih₁ ih₂ =>
    simp only [BlockTree.restrictedCost, BlockTree.origLeaves, BlockTree.numBlocks,
      Nat.cast_add, Finset.expect_add_distrib]
    linarith [ih₁, ih₂]

/-- Transfer any independent-sampling block shrinkage bound `c * G.leafSize + 1` through
`BlockTree.exists_blockTree_decomp` to a `d`-wise independent restriction (`1 ≤ d`). -/
theorem expect_formulaSize_comp_hashFill_le_of_independent {n : ℕ} {ι Y : Type*}
    [Fintype ι] [Fintype Y] [DecidableEq Y] [Nonempty Y]
    {h : ι → Fin n → Y} {d : ℕ} (hd : 1 ≤ d)
    (hh : Probability.IsKWiseIndependentHash d h) (decode : Y → Option Bool) {c : ℝ}
    (hind : ∀ G : Formula signature n,
      (𝔼 y : Fin n → Y, (formulaSize (G.eval interpretation ∘
        PartialAssignment.fill (fun j => decode (y j))) : ℝ)) ≤
        c * (G.leafSize : ℝ) + 1)
    (f : BooleanFunction n) :
    ((𝔼 i, (formulaSize (f ∘ PartialAssignment.fill (fun j => decode (h i j))) : ℚ≥0) : ℚ≥0) :
        ℝ) ≤
      (2 * c + 8 / (d : ℝ)) * (formulaSize f : ℝ) + 2 := by
  by_cases hn : n = 0
  · subst hn
    have hconst : f = fun _ => f (fun i => Fin.elim0 i) :=
      funext fun _ => congrArg f (funext fun j => Fin.elim0 j)
    have hf0 : formulaSize f = 0 := by rw [hconst, formulaSize_const]
    have hcomp0 : ∀ i : ι,
        formulaSize (f ∘ PartialAssignment.fill (fun j => decode (h i j))) = 0 := by
      intro i
      have hfi : (f ∘ PartialAssignment.fill (fun j => decode (h i j))) =
          fun _ => f (fun j => Fin.elim0 j) :=
        funext fun _ => congrArg f (funext fun j => Fin.elim0 j)
      rw [hfi, formulaSize_const]
    simp [hf0, hcomp0]
  have hc : 0 ≤ c := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    let witness : ℕ → Formula signature (m + 1) :=
      Nat.rec (Formula.input 0) fun _ acc => acc.and (Formula.input 0)
    have hleaf : ∀ k : ℕ, (witness k).leafSize = k + 1 := by
      intro k
      induction k with
      | zero => simp [witness, Formula.leafSize_input]
      | succ k ih =>
        change ((witness k).and (Formula.input 0)).leafSize = k + 1 + 1
        simp [Formula.leafSize_and, ih, Formula.leafSize_input]
    by_contra! hc_neg
    obtain ⟨k, hk⟩ := exists_nat_gt (-1 / c)
    have h0 : (0 : ℝ) ≤ 𝔼 y : Fin (m + 1) → Y,
        (formulaSize ((witness k).eval interpretation ∘
          PartialAssignment.fill (fun j => decode (y j))) : ℝ) :=
      Finset.expect_nonneg fun _ _ => Nat.cast_nonneg _
    have hle := h0.trans (hind (witness k))
    rw [hleaf k] at hle
    push_cast at hle
    have hk1 : -1 / c < (k : ℝ) + 1 := by linarith
    have hc_mul : ((k : ℝ) + 1) * c < (-1 / c) * c :=
      mul_lt_mul_of_neg_right hk1 hc_neg
    have h1 : (-1 / c) * c = -1 := by rw [neg_div, one_div, neg_mul, inv_mul_cancel₀ hc_neg.ne]
    linarith
  obtain ⟨F, hF, hsize⟩ := exists_computes_leafSize_eq f
  obtain ⟨T, ht, he, hl, hblocks⟩ := BlockTree.exists_blockTree_decomp hd F
  have heval : T.eval = f := funext fun x => (he x).trans (hF x)
  have htreeQ :
      (𝔼 i, (formulaSize (f ∘ PartialAssignment.fill (fun j => decode (h i j))) : ℚ≥0)) ≤
        (𝔼 y : Fin n → Y, (T.restrictedCost (fun j => decode (y j)) : ℚ≥0)) := by
    rw [← heval, ← T.expect_restrictedCost_comp_hash_eq hh decode ht]
    refine Finset.expect_le_expect fun i _ => ?_
    exact_mod_cast T.formulaSize_restrict_le_sum ht _
  have hcast :
      ((𝔼 y : Fin n → Y, (T.restrictedCost (fun j => decode (y j)) : ℚ≥0) : ℚ≥0) : ℝ) =
        𝔼 y : Fin n → Y, (T.restrictedCost (fun j => decode (y j)) : ℝ) := by
    simp only [Fintype.expect_eq_sum_div_card, ← Nat.cast_sum, NNRat.cast_div, NNRat.cast_natCast]
  have htreeR :
      ((𝔼 i, (formulaSize (f ∘ PartialAssignment.fill (fun j => decode (h i j))) : ℚ≥0) : ℚ≥0) :
          ℝ) ≤
        2 * c * (formulaSize f : ℝ) + 2 * (T.numBlocks : ℝ) := by
    have h1 :
        ((𝔼 i, (formulaSize (f ∘ PartialAssignment.fill (fun j => decode (h i j))) : ℚ≥0) : ℚ≥0) :
            ℝ) ≤
          (𝔼 y : Fin n → Y, (T.restrictedCost (fun j => decode (y j)) : ℝ)) := by
      rw [← hcast]
      exact_mod_cast htreeQ
    simpa [hl, hsize] using h1.trans (T.expect_restrictedCost_le_of_independent decode hc hind)
  have hcount : (d : ℝ) * (T.numBlocks : ℝ) ≤ 4 * (formulaSize f : ℝ) + (d : ℝ) := by
    rw [hsize] at hblocks
    exact_mod_cast hblocks
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hB : (T.numBlocks : ℝ) ≤ 4 * (formulaSize f : ℝ) / (d : ℝ) + 1 := by
    rw [← div_self hdR.ne', ← add_div]
    exact (le_div_iff₀ hdR).mpr (by linarith)
  linarith [htreeR, hB, show (2 * c + 8 / (d : ℝ)) * (formulaSize f : ℝ) + 2 =
    2 * c * (formulaSize f : ℝ) + 2 * (4 * (formulaSize f : ℝ) / (d : ℝ) + 1) by ring]

end LimitedIndependence

end Boolean

end Cslib.Circuits
