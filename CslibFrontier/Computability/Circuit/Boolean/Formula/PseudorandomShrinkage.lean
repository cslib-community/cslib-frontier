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

* `Cslib.Circuits.Formula.lastCofactor` substitutes a constant for the last input.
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

/-- The leaf count of an `(n + 1)`-variable formula on all coordinates except the designated
extra coordinate `Fin.last n`. -/
def origLeafSize (F : Formula signature (n + 1)) : ℕ :=
  F.leafSizeIn (Finset.univ.erase (Fin.last n))

@[simp] private theorem origLeafSize_input_last :
    (input (Fin.last n) : Formula signature (n + 1)).origLeafSize = 0 := by
  simp [origLeafSize]

@[simp] private theorem origLeafSize_input_castSucc (i : Fin n) :
    (input i.castSucc : Formula signature (n + 1)).origLeafSize = 1 := by
  simp [origLeafSize, Fin.castSucc_ne_last]

@[simp] private theorem origLeafSize_const (c : Bool) :
    (const c : Formula signature (n + 1)).origLeafSize = 0 := by
  simp [origLeafSize]

@[simp] private theorem origLeafSize_not (F : Formula signature (n + 1)) :
    F.not.origLeafSize = F.origLeafSize := by
  simp [origLeafSize]

@[simp] private theorem origLeafSize_and (F G : Formula signature (n + 1)) :
    (F.and G).origLeafSize = F.origLeafSize + G.origLeafSize := by
  simp [origLeafSize]

@[simp] private theorem origLeafSize_or (F G : Formula signature (n + 1)) :
    (F.or G).origLeafSize = F.origLeafSize + G.origLeafSize := by
  simp [origLeafSize]

private theorem origLeafSize_add_star (F : Formula signature (n + 1)) :
    F.origLeafSize + F.leafSizeIn {Fin.last n} = F.leafSize := by
  have hCompl : ({Fin.last n} : Finset (Fin (n + 1)))ᶜ = Finset.univ.erase (Fin.last n) := by
    ext i; simp [Finset.mem_erase]
  have h := F.leafSizeIn_add_leafSizeIn_compl {Fin.last n}
  rw [hCompl, Nat.add_comm] at h
  exact h

/-- Lift an `N`-variable formula into `N + 1` variables without mentioning `Fin.last N`. -/
private def liftNoStar (G : Formula signature n) : Formula signature (n + 1) :=
  G.bind (fun i => input i.castSucc)

@[simp] private theorem eval_liftNoStar (G : Formula signature n) (x : BitString (n + 1)) :
    (liftNoStar G).eval interpretation x = G.eval interpretation (Fin.init x) := by
  simp only [liftNoStar, eval_bind, eval_input]
  rfl

@[simp] private theorem leafSize_liftNoStar (G : Formula signature n) :
    (liftNoStar G).leafSize = G.leafSize := by
  induction G with
  | input i => simp [liftNoStar]
  | gate op args ih =>
    simp only [liftNoStar, gate_bind, leafSize_gate]
    exact Finset.sum_congr rfl fun j _ => ih j

@[simp] private theorem leafSizeIn_star_liftNoStar (G : Formula signature n) :
    (liftNoStar G).leafSizeIn {Fin.last n} = 0 := by
  induction G with
  | input i => simp [liftNoStar, Fin.castSucc_ne_last]
  | gate op args ih =>
    simp only [liftNoStar, gate_bind, leafSizeIn_gate]
    exact Finset.sum_eq_zero fun j _ => ih j

@[simp] private theorem origLeafSize_liftNoStar (G : Formula signature n) :
    (liftNoStar G).origLeafSize = G.leafSize := by
  have h := (liftNoStar G).origLeafSize_add_star
  rw [leafSizeIn_star_liftNoStar, leafSize_liftNoStar] at h
  omega

private theorem leafSize_bind_snoc (F : Formula signature (n + 1)) (H : Formula signature n) :
    (F.bind (Fin.snoc (α := fun _ => Formula signature n) (fun i => input i) H)).leafSize =
      F.origLeafSize + F.leafSizeIn {Fin.last n} * H.leafSize := by
  induction F with
  | input i =>
    refine Fin.lastCases ?_ ?_ i
    · simp [origLeafSize]
    · intro j
      simp [origLeafSize, Fin.castSucc_ne_last]
  | gate op args ih =>
    simp only [gate_bind, leafSize_gate, origLeafSize, leafSizeIn_gate]
    rw [Finset.sum_congr rfl fun j _ => ih j, Finset.sum_add_distrib, Finset.sum_mul]
    rfl

/-- The cofactor obtained by substituting the constant `b` for the last input. -/
def lastCofactor (F : Formula signature (n + 1)) (b : Bool) : Formula signature n :=
  F.bind (Fin.snoc (α := fun _ => Formula signature n) (fun i => input i) (const b))

@[simp] theorem eval_lastCofactor (F : Formula signature (n + 1)) (b : Bool) (x : BitString n) :
    (F.lastCofactor b).eval interpretation x = F.eval interpretation (Fin.snoc x b) := by
  rw [lastCofactor, eval_bind]
  congr 1
  funext i
  refine Fin.lastCases ?_ ?_ i
  · simp
  · intro j
    simp

@[simp] theorem leafSize_lastCofactor (F : Formula signature (n + 1)) (b : Bool) :
    (F.lastCofactor b).leafSize = F.origLeafSize := by
  rw [lastCofactor, leafSize_bind_snoc, leafSize_const, Nat.mul_zero, Nat.add_zero]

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
  | unary C t => C.origLeafSize + t.origLeaves
  | binary _ t₁ t₂ => t₁.origLeaves + t₂.origLeaves

/-- Number of blocks (both `leaf` and `unary`) in a `BlockTree`. -/
@[expose] def numBlocks : BlockTree N → ℕ
  | leaf _ => 1
  | unary _ t => 1 + t.numBlocks
  | binary _ t₁ t₂ => t₁.numBlocks + t₂.numBlocks

/-- Validity of a `BlockTree` with block leaf cap `B`. -/
@[expose] def IsValid (B : ℕ) : BlockTree N → Prop
  | leaf C => C.leafSize ≤ B
  | unary C t => C.leafSizeIn {Fin.last N} ≤ 1 ∧ C.origLeafSize ≤ B ∧ t.IsValid B
  | binary _ t₁ t₂ => t₁.IsValid B ∧ t₂.IsValid B

private def uHead : BlockTree N → ℕ
  | unary _ _ => 1
  | _ => 0

private theorem mul_numBlocks_le (T : BlockTree N) (B : ℕ) :
    B * T.numBlocks ≤ B * (T.numBlocks - T.uHead) + B := by
  cases T <;> simp [uHead, numBlocks, mul_add, add_comm]

private def hSize : BlockTree N → ℕ
  | unary C _ => C.origLeafSize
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

@[simp] private theorem origLeafSize_mkOp (isOr : Bool) (A B : Formula signature (N + 1)) :
    (mkOp isOr A B).origLeafSize = A.origLeafSize + B.origLeafSize := by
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
    refine ⟨unary (mkOp isOr (liftNoStar G) (input (Fin.last N))) TH,
      ⟨by simp, by simpa using hGLe, hTHv⟩, fun x => ?_, ?_, ?_⟩
    · cases isOr <;> simp [mkOp, eval]
    · simp [origLeaves, hTHo]
    · simp only [numBlocks, uHead, hSize, origLeafSize_mkOp, origLeafSize_liftNoStar,
        origLeafSize_input_last, Nat.add_zero, Nat.add_sub_cancel_left] at ⊢
      simp only [hu, hs, Nat.sub_zero, Nat.mul_zero, Nat.add_zero] at hTHb
      omega
  · cases TH with
    | unary C t =>
      by_cases hMerge : G.leafSize + C.origLeafSize ≤ B
      · refine ⟨unary (mkOp isOr (liftNoStar G) C) t,
          ⟨by simp [hTHv.1], by simpa using hMerge, hTHv.2.2⟩, fun x => ?_, ?_, ?_⟩
        · cases isOr <;> simp [mkOp, eval]
        · simp only [origLeaves, origLeafSize_mkOp, origLeafSize_liftNoStar] at hTHo ⊢
          omega
        · simp only [numBlocks, uHead, hSize, origLeafSize_mkOp, origLeafSize_liftNoStar] at hTHb ⊢
          omega
      · refine ⟨unary (mkOp isOr (liftNoStar G) (input (Fin.last N))) (unary C t),
          ⟨by simp, by simpa using hGLe, hTHv⟩, fun x => ?_, ?_, ?_⟩
        · cases isOr <;> simp [mkOp, eval]
        · simp only [origLeaves, origLeafSize_mkOp, origLeafSize_liftNoStar,
            origLeafSize_input_last, Nat.add_zero] at hTHo ⊢
          omega
        · have hGt : B < G.leafSize + C.origLeafSize := Nat.lt_of_not_ge hMerge
          simp only [numBlocks, uHead, hSize, origLeafSize_mkOp, origLeafSize_liftNoStar,
            origLeafSize_input_last, Nat.add_zero, Nat.add_sub_cancel_left] at hTHb ⊢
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
      formulaSize ((C.lastCofactor false).eval interpretation ∘ ρ.fill) +
        formulaSize ((C.lastCofactor true).eval interpretation ∘ ρ.fill) + t.restrictedCost ρ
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
    let g (b : Bool) := (C.lastCofactor b).eval interpretation ∘ ρ.fill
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
    have he (b) := expect_formulaSize_comp_hashFill_eq hh decode (F.lastCofactor b)
      (by simpa using hF)
    rw [he false, he true, ih ht]
  | binary _ t₁ t₂ ih₁ ih₂ =>
    simp only [BlockTree.restrictedCost, Nat.cast_add, Finset.expect_add_distrib]
    rw [ih₁ hT.1, ih₂ hT.2]

end LimitedIndependence

end Boolean

end Cslib.Circuits
