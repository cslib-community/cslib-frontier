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
# Block decomposition and read-once shrinkage of De Morgan formulas

This module formalizes two ingredients of the limited-independence shrinkage argument in
[HiraharaSanthanam2017, Section 4.1, proof of Lemma 27], following
[ImpagliazzoMekaZuckerman2012]. It uses the library's Subbotovskaya bound with exponent `3/2`
for the ordinary blocks, and develops a corresponding fixed-free-count estimate for unary
blocks with a designated input occurring at most once.

## Main definitions

* `Cslib.Circuits.Boolean.readOnceFormulaSize` is the minimum leaf size with at most one
  occurrence of the designated input `Fin.last n`.
* `Cslib.Circuits.Boolean.BlockTree` is a tree of bounded-leaf blocks joined by unary
  substitutions and binary gates.

## Main results

* `Cslib.Circuits.Boolean.BlockTree.exists_blockTree_decomp` decomposes each formula into
  blocks with parameter `B ≥ 2` and bounds their number.
* `Cslib.Circuits.Boolean.sum_extensions_readOnceFormulaSize_sub_sq_le` bounds the sum of
  minimum read-once leaf sizes over extensions with a fixed positive number of free inputs.
* `Cslib.Circuits.Boolean.BlockTree.expect_restrictedCost_comp_hash_eq` transfers the
  block-cost expectation from limited-independence sampling to independent decoding.
-/

@[expose] public section

namespace Cslib.Circuits

open Boolean BitString Finset Function
open scoped BigOperators

namespace Formula

variable {n : ℕ}

/-- The leaf count of an `(n + 1)`-variable formula on all coordinates except the designated
extra coordinate `Fin.last n`. -/
def origLeafSize (F : Formula signature (n + 1)) : ℕ :=
  F.leafSizeIn (Finset.univ.erase (Fin.last n))

@[simp] theorem origLeafSize_input_last :
    (input (Fin.last n) : Formula signature (n + 1)).origLeafSize = 0 := by
  simp [origLeafSize]

@[simp] theorem origLeafSize_input_castSucc (i : Fin n) :
    (input i.castSucc : Formula signature (n + 1)).origLeafSize = 1 := by
  simp [origLeafSize, Fin.castSucc_ne_last]

@[simp] theorem origLeafSize_const (c : Bool) :
    (const c : Formula signature (n + 1)).origLeafSize = 0 := by
  simp [origLeafSize]

@[simp] theorem origLeafSize_not (F : Formula signature (n + 1)) :
    F.not.origLeafSize = F.origLeafSize := by
  simp [origLeafSize]

@[simp] theorem origLeafSize_and (F G : Formula signature (n + 1)) :
    (F.and G).origLeafSize = F.origLeafSize + G.origLeafSize := by
  simp [origLeafSize]

@[simp] theorem origLeafSize_or (F G : Formula signature (n + 1)) :
    (F.or G).origLeafSize = F.origLeafSize + G.origLeafSize := by
  simp [origLeafSize]

theorem origLeafSize_add_star (F : Formula signature (n + 1)) :
    F.origLeafSize + F.leafSizeIn {Fin.last n} = F.leafSize := by
  have hCompl : ({Fin.last n} : Finset (Fin (n + 1)))ᶜ = Finset.univ.erase (Fin.last n) := by
    ext i; simp [Finset.mem_erase]
  have h := F.leafSizeIn_add_leafSizeIn_compl {Fin.last n}
  rw [hCompl, Nat.add_comm] at h
  exact h

theorem origLeafSize_le_leafSize (F : Formula signature (n + 1)) :
    F.origLeafSize ≤ F.leafSize := by
  have := F.origLeafSize_add_star
  omega

/-- Lift an `N`-variable formula into `N + 1` variables without mentioning `Fin.last N`. -/
def liftNoStar (G : Formula signature n) : Formula signature (n + 1) :=
  G.bind (fun i => input i.castSucc)

@[simp] theorem eval_liftNoStar (G : Formula signature n) (x : BitString (n + 1)) :
    (liftNoStar G).eval interpretation x = G.eval interpretation (Fin.init x) := by
  simp only [liftNoStar, eval_bind, eval_input]
  rfl

@[simp] theorem leafSize_liftNoStar (G : Formula signature n) :
    (liftNoStar G).leafSize = G.leafSize := by
  induction G with
  | input i => simp [liftNoStar]
  | gate op args ih =>
    simp only [liftNoStar, gate_bind, leafSize_gate]
    exact Finset.sum_congr rfl fun j _ => ih j

@[simp] theorem leafSizeIn_star_liftNoStar (G : Formula signature n) :
    (liftNoStar G).leafSizeIn {Fin.last n} = 0 := by
  induction G with
  | input i => simp [liftNoStar, Fin.castSucc_ne_last]
  | gate op args ih =>
    simp only [liftNoStar, gate_bind, leafSizeIn_gate]
    exact Finset.sum_eq_zero fun j _ => ih j

@[simp] theorem origLeafSize_liftNoStar (G : Formula signature n) :
    (liftNoStar G).origLeafSize = G.leafSize := by
  have h := (liftNoStar G).origLeafSize_add_star
  rw [leafSizeIn_star_liftNoStar, leafSize_liftNoStar] at h
  omega

private theorem leafSizeIn_mkNot_le (F : Formula signature n) (Y : Finset (Fin n)) :
    (mkNot F).leafSizeIn Y ≤ F.leafSizeIn Y := by
  unfold mkNot
  split <;> simp

private theorem leafSizeIn_mkAnd_le (F G : Formula signature n) (Y : Finset (Fin n)) :
    (mkAnd F G).leafSizeIn Y ≤ F.leafSizeIn Y + G.leafSizeIn Y := by
  unfold mkAnd
  split <;> simp

private theorem leafSizeIn_mkOr_le (F G : Formula signature n) (Y : Finset (Fin n)) :
    (mkOr F G).leafSizeIn Y ≤ F.leafSizeIn Y + G.leafSizeIn Y := by
  unfold mkOr
  split <;> simp

theorem leafSizeIn_restrict_le (ρ : PartialAssignment (Fin n)) (Y : Finset (Fin n))
    (F : Formula signature n) :
    (F.restrict ρ).leafSizeIn Y ≤ F.leafSizeIn Y := by
  induction F with
  | input i =>
    cases h : ρ i with
    | none => simp [restrict, h]
    | some b => simp [restrict, h]
  | gate op args ih =>
    cases op with
    | const c => simp [restrict]
    | not =>
      rw [gate_not_eq]
      simpa [restrict_not] using (leafSizeIn_mkNot_le _ Y).trans (ih 0)
    | and =>
      rw [gate_and_eq]
      simpa [restrict_and, leafSizeIn_and] using
        (leafSizeIn_mkAnd_le _ _ Y).trans (Nat.add_le_add (ih 0) (ih 1))
    | or =>
      rw [gate_or_eq]
      simpa [restrict_or, leafSizeIn_or] using
        (leafSizeIn_mkOr_le _ _ Y).trans (Nat.add_le_add (ih 0) (ih 1))

theorem leafSize_bind_snoc (F : Formula signature (n + 1)) (H : Formula signature n) :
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

end Formula

namespace Boolean

open Formula BitString

/-! ### Read-once-in-`★` formula size -/

section ReadOnce

variable {n : ℕ}

/-- `f : BooleanFunction (n + 1)` has a De Morgan formula using `Fin.last n` at most once. -/
def HasReadOnceFormula (f : BooleanFunction (n + 1)) : Prop :=
  ∃ F : Formula signature (n + 1), F.Computes interpretation f ∧ F.leafSizeIn {Fin.last n} ≤ 1

/-- Minimum leaf size of formulas computing `f` with at most one leaf at `Fin.last n`. -/
noncomputable def readOnceFormulaSize (f : BooleanFunction (n + 1)) : ℕ :=
  sInf {L | ∃ F : Formula signature (n + 1),
    F.Computes interpretation f ∧ F.leafSizeIn {Fin.last n} ≤ 1 ∧ F.leafSize = L}

theorem readOnceFormulaSize_le {f : BooleanFunction (n + 1)} {F : Formula signature (n + 1)}
    (hF : F.Computes interpretation f) (hStar : F.leafSizeIn {Fin.last n} ≤ 1) :
    readOnceFormulaSize f ≤ F.leafSize :=
  Nat.sInf_le ⟨F, hF, hStar, rfl⟩

theorem exists_readOnce_computes_leafSize_eq {f : BooleanFunction (n + 1)}
    (hf : HasReadOnceFormula f) :
    ∃ F : Formula signature (n + 1),
      F.Computes interpretation f ∧ F.leafSizeIn {Fin.last n} ≤ 1 ∧
        F.leafSize = readOnceFormulaSize f := by
  obtain ⟨F, hF, hStar⟩ := hf
  exact Nat.sInf_mem (s := {L | ∃ G : Formula signature (n + 1),
    G.Computes interpretation f ∧ G.leafSizeIn {Fin.last n} ≤ 1 ∧ G.leafSize = L})
    ⟨_, F, hF, hStar, rfl⟩

theorem hasReadOnceFormula_comp_fill {f : BooleanFunction (n + 1)} (hf : HasReadOnceFormula f)
    (ρ : PartialAssignment (Fin (n + 1))) :
    HasReadOnceFormula (f ∘ ρ.fill) := by
  obtain ⟨F, hF, hStar⟩ := hf
  refine ⟨F.restrict ρ, fun x => by simp [hF _], ?_⟩
  exact (leafSizeIn_restrict_le ρ {Fin.last n} F).trans hStar

@[simp] theorem readOnceFormulaSize_const (b : Bool) :
    readOnceFormulaSize (fun _ : BitString (n + 1) => b) = 0 :=
  Nat.le_zero.1 (readOnceFormulaSize_le (F := const b) (fun _ => rfl) (by simp))

/-- Extending a `(Fin n)` partial assignment with `none` at `Fin.last n`. -/
def snocNone (ρ : PartialAssignment (Fin n)) : PartialAssignment (Fin (n + 1)) :=
  Fin.snoc (α := fun _ => Option Bool) ρ none

@[simp] theorem snocNone_castSucc (ρ : PartialAssignment (Fin n)) (i : Fin n) :
    snocNone ρ i.castSucc = ρ i := by
  simp [snocNone]

@[simp] theorem snocNone_last (ρ : PartialAssignment (Fin n)) :
    snocNone ρ (Fin.last n) = none := by
  simp [snocNone]

theorem fill_snocNone (ρ : PartialAssignment (Fin n)) (z : BitString (n + 1)) :
    (snocNone ρ).fill z =
      Fin.snoc (α := fun _ => Bool) (ρ.fill (Fin.init z)) (z (Fin.last n)) := by
  ext i
  refine Fin.lastCases ?_ ?_ i
  · simp [PartialAssignment.fill, snocNone_last]
  · intro j
    simp only [PartialAssignment.fill, snocNone_castSucc, Fin.snoc_castSucc]
    cases ρ j <;> rfl

theorem snocNone_update (ρ : PartialAssignment (Fin n)) (i : Fin n) (v : Option Bool) :
    snocNone (update ρ i v) = update (snocNone ρ) i.castSucc v := by
  ext j
  refine Fin.lastCases ?_ ?_ j
  · rw [snocNone_last, update_of_ne (Fin.castSucc_ne_last i).symm, snocNone_last]
  · intro k
    rcases eq_or_ne k i with rfl | hki
    · simp [snocNone]
    · rw [snocNone_castSucc, update_of_ne hki, update_of_ne (Fin.castSucc_inj.not.mpr hki),
        snocNone_castSucc]

end ReadOnce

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
def eval : BlockTree N → BitString N → Bool
  | leaf C, x => C.eval interpretation x
  | unary C t, x => C.eval interpretation (Fin.snoc (α := fun _ => Bool) x (t.eval x))
  | binary isOr t₁ t₂, x => if isOr then t₁.eval x || t₂.eval x else t₁.eval x && t₂.eval x

/-- Total original input leaves across all blocks of a `BlockTree`. -/
def origLeaves : BlockTree N → ℕ
  | leaf C => C.leafSize
  | unary C t => C.origLeafSize + t.origLeaves
  | binary _ t₁ t₂ => t₁.origLeaves + t₂.origLeaves

/-- Number of blocks (both `leaf` and `unary`) in a `BlockTree`. -/
def numBlocks : BlockTree N → ℕ
  | leaf _ => 1
  | unary _ t => 1 + t.numBlocks
  | binary _ t₁ t₂ => t₁.numBlocks + t₂.numBlocks

theorem one_le_numBlocks (T : BlockTree N) : 1 ≤ T.numBlocks := by
  induction T with
  | leaf _ => simp [numBlocks]
  | unary _ _ ih => simp [numBlocks]
  | binary _ _ _ ih _ => simp [numBlocks]; omega

/-- Validity of a `BlockTree` with block leaf cap `B`. -/
def IsValid (B : ℕ) : BlockTree N → Prop
  | leaf C => C.leafSize ≤ B
  | unary C t => C.leafSizeIn {Fin.last N} ≤ 1 ∧ C.origLeafSize ≤ B ∧ t.IsValid B
  | binary _ t₁ t₂ => t₁.IsValid B ∧ t₂.IsValid B

private def uHead : BlockTree N → ℕ
  | unary _ _ => 1
  | _ => 0

private theorem uHead_le_one (T : BlockTree N) : T.uHead ≤ 1 := by
  cases T with
  | leaf _ => simp [uHead]
  | unary _ _ => simp [uHead]
  | binary _ _ _ => simp [uHead]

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
  cases TH with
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
  | leaf C =>
    refine ⟨unary (mkOp isOr (liftNoStar G) (input (Fin.last N))) (leaf C),
      ⟨by simp, by simpa using hGLe, hTHv⟩, fun x => ?_, ?_, ?_⟩
    · cases isOr <;> simp [mkOp, eval]
    · simp only [origLeaves, origLeafSize_mkOp, origLeafSize_liftNoStar,
        origLeafSize_input_last, Nat.add_zero] at hTHo ⊢
      omega
    · simp only [numBlocks, uHead, hSize, origLeafSize_mkOp, origLeafSize_liftNoStar,
        origLeafSize_input_last, Nat.add_zero, Nat.sub_zero, Nat.mul_zero,
        Nat.add_sub_cancel_left] at hTHb ⊢
      omega
  | binary isOr' t₁ t₂ =>
    refine ⟨unary (mkOp isOr (liftNoStar G) (input (Fin.last N))) (binary isOr' t₁ t₂),
      ⟨by simp, by simpa using hGLe, hTHv⟩, fun x => ?_, ?_, ?_⟩
    · cases isOr <;> simp [mkOp, eval]
    · simp only [origLeaves, origLeafSize_mkOp, origLeafSize_liftNoStar,
        origLeafSize_input_last, Nat.add_zero] at hTHo ⊢
      omega
    · simp only [numBlocks, uHead, hSize, origLeafSize_mkOp, origLeafSize_liftNoStar,
        origLeafSize_input_last, Nat.add_zero, Nat.sub_zero, Nat.mul_zero,
        Nat.add_sub_cancel_left] at hTHb ⊢
      omega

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
      have hG' : B * TG.numBlocks ≤ B * (TG.numBlocks - TG.uHead) + B := by
        have hUG := TG.uHead_le_one
        have h1G := TG.one_le_numBlocks
        rcases Nat.eq_zero_or_pos TG.uHead with h0 | _
        · simp [h0]
        · have hU1 : TG.uHead = 1 := by omega
          rw [hU1, Nat.mul_sub_left_distrib, Nat.mul_one]
          have : B ≤ B * TG.numBlocks := Nat.le_mul_of_pos_right B h1G
          omega
      have hH' : B * TH.numBlocks ≤ B * (TH.numBlocks - TH.uHead) + B := by
        have hUH := TH.uHead_le_one
        have h1H := TH.one_le_numBlocks
        rcases Nat.eq_zero_or_pos TH.uHead with h0 | _
        · simp [h0]
        · have hU1 : TH.uHead = 1 := by omega
          rw [hU1, Nat.mul_sub_left_distrib, Nat.mul_one]
          have : B ≤ B * TH.numBlocks := Nat.le_mul_of_pos_right B h1H
          omega
      simp only [numBlocks, uHead, hSize, leafSize_mkOp, Nat.sub_zero, Nat.mul_zero, Nat.add_zero]
      rw [Nat.mul_add]
      omega

private theorem decomp_aux (B : ℕ) (hB : 2 ≤ B) (F : Formula signature N) :
    (F.leafSize ≤ B) ∨
      ∃ T : BlockTree N, T.IsValid B ∧ (∀ x, T.eval x = F.eval interpretation x) ∧
        T.origLeaves = F.leafSize ∧
        B * (T.numBlocks - T.uHead) + 2 * T.hSize + 2 * B ≤ 4 * F.leafSize := by
  induction F with
  | input i => exact Or.inl (by simp; omega)
  | gate op args ih =>
    cases op with
    | const c => exact Or.inl (by simp)
    | not =>
      rw [gate_not_eq]
      rcases ih 0 with hLe | ⟨TG, hTGv, hTGe, hTGo, hTGb⟩
      · exact Or.inl (by simpa [leafSize_not] using hLe)
      · refine Or.inr ?_
        cases TG with
        | unary C t =>
          exact ⟨unary C.not t, by simpa [IsValid] using hTGv,
            fun x => by simpa [eval] using hTGe x,
            by simpa [origLeaves] using hTGo,
            by simpa [numBlocks, uHead, hSize, leafSize_not] using hTGb⟩
        | leaf C =>
          exact ⟨unary (input (Fin.last N)).not (leaf C), ⟨by simp, by simp, hTGv⟩,
            fun x => by simp [eval, ← hTGe x], by simpa [origLeaves] using hTGo,
            by simpa [numBlocks, uHead, hSize, leafSize_not] using hTGb⟩
        | binary isOr t₁ t₂ =>
          exact ⟨unary (input (Fin.last N)).not (binary isOr t₁ t₂),
            ⟨by simp, by simp, hTGv⟩,
            fun x => by simp [eval, ← hTGe x], by simpa [origLeaves] using hTGo,
            by simpa [numBlocks, uHead, hSize, leafSize_not] using hTGb⟩
    | and =>
      rw [gate_and_eq]
      simpa [mkOp] using decomp_binary false (ih 0) (ih 1)
    | or =>
      rw [gate_or_eq]
      simpa [mkOp] using decomp_binary true (ih 0) (ih 1)

/-- **Block-tree decomposition**: for any `B ≥ 2`, every De Morgan formula `F` decomposes into
a valid `BlockTree` `T` computing the same function with `T.origLeaves = F.leafSize` and
`B * T.numBlocks ≤ 4 * F.leafSize + B`. -/
theorem exists_blockTree_decomp {B : ℕ} (hB : 2 ≤ B) (F : Formula signature N) :
    ∃ T : BlockTree N, T.IsValid B ∧ (∀ x, T.eval x = F.eval interpretation x) ∧
      T.origLeaves = F.leafSize ∧ B * T.numBlocks ≤ 4 * F.leafSize + B := by
  rcases decomp_aux B hB F with hLe | ⟨T, hV, hE, hO, hBound⟩
  · exact ⟨leaf F, hLe, fun _ => rfl, rfl, by simp [numBlocks]⟩
  · refine ⟨T, hV, hE, hO, ?_⟩
    have hU := T.uHead_le_one
    have h1 := T.one_le_numBlocks
    have hMul : B * T.numBlocks ≤ B * (T.numBlocks - T.uHead) + B := by
      rcases Nat.eq_zero_or_pos T.uHead with h0 | _
      · simp [h0]
      · have hU1 : T.uHead = 1 := by omega
        rw [hU1, Nat.mul_sub_left_distrib, Nat.mul_one]
        have : B ≤ B * T.numBlocks := Nat.le_mul_of_pos_right B h1
        omega
    omega

/-- Sum of restricted block formula sizes (ordinary `formulaSize` for `leaf`, `readOnceFormulaSize`
for `unary`) under a partial assignment `ρ : PartialAssignment (Fin N)`. -/
noncomputable def restrictedCost (ρ : PartialAssignment (Fin N)) : BlockTree N → ℕ
  | leaf C => formulaSize (C.eval interpretation ∘ ρ.fill)
  | unary C t =>
      readOnceFormulaSize (C.eval interpretation ∘ (snocNone ρ).fill) + t.restrictedCost ρ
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
    obtain ⟨H, hHc, hHL⟩ := exists_computes_leafSize_eq (t.eval ∘ ρ.fill)
    have hHas : HasReadOnceFormula (C.eval interpretation ∘ (snocNone ρ).fill) :=
      ⟨C.restrict (snocNone ρ), fun z => by simp,
        (leafSizeIn_restrict_le (snocNone ρ) {Fin.last N} C).trans hStar⟩
    obtain ⟨C', hC'c, hC'star, hC'L⟩ := exists_readOnce_computes_leafSize_eq hHas
    set G := C'.bind (Fin.snoc (α := fun _ => Formula signature N) (fun i => input i) H)
    have hGc : G.Computes interpretation (C.eval interpretation ∘
        fun x => Fin.snoc (ρ.fill x) (t.eval (ρ.fill x))) := fun x => by
      simp only [G, eval_bind, Function.comp_apply]
      have hsub : (fun i =>
          (Fin.snoc (α := fun _ => Formula signature N) (fun i => input i) H i).eval
            interpretation x) =
          Fin.snoc x (t.eval (ρ.fill x)) := by
        ext i
        refine Fin.lastCases ?_ ?_ i
        · simp [hHc x]
        · intro j; simp
      rw [hsub, hC'c, Function.comp_apply, fill_snocNone]
      simp [Fin.init_snoc]
    have hLe : formulaSize ((unary C t).eval ∘ ρ.fill) ≤ G.leafSize :=
      formulaSize_le fun x => hGc x
    have hBind : G.leafSize = C'.origLeafSize + C'.leafSizeIn {Fin.last N} * H.leafSize :=
      leafSize_bind_snoc C' H
    have hC'orig : C'.origLeafSize ≤ C'.leafSize := C'.origLeafSize_le_leafSize
    have iht := ih htv
    simp only [restrictedCost]
    have hMul : C'.leafSizeIn {Fin.last N} * H.leafSize ≤ H.leafSize :=
      Nat.le_trans (Nat.mul_le_mul_right H.leafSize hC'star) (by simp)
    omega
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

end Boolean

/-! ### Single-step and fixed-`k` Subbotovskaya shrinkage for read-once-in-`★` formulas -/

namespace Formula

variable {n : ℕ}

private theorem leafSizeIn_pair_le_leafSize (F : Formula signature n) {a b : Fin n}
    (hab : a ≠ b) : F.leafSizeIn {a} + F.leafSizeIn {b} ≤ F.leafSize := by
  have hPD : (({{a}, {b}} : Finset (Finset (Fin n))) : Set (Finset (Fin n))).PairwiseDisjoint
      id := by
    intro s hs t ht hst
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hs ht
    rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
    · exact absurd rfl hst
    · exact Finset.disjoint_singleton.2 hab
    · exact Finset.disjoint_singleton.2 hab.symm
    · exact absurd rfl hst
  have hSum := F.sum_leafSizeIn_le_leafSize (s := {{a}, {b}}) (Y := id) hPD
  rwa [Finset.sum_pair (Finset.singleton_injective.ne hab)] at hSum

/-- A `(n + 1)`-variable formula is *read-once minimal* when it uses `Fin.last n` at most once
and has the least leaf size among all such formulas computing the same Boolean function. -/
def IsReadOnceMinimal (F : Formula signature (n + 1)) : Prop :=
  F.leafSizeIn {Fin.last n} ≤ 1 ∧
    ∀ G : Formula signature (n + 1), G.leafSizeIn {Fin.last n} ≤ 1 →
      G.Computes interpretation (F.eval interpretation) → F.leafSize ≤ G.leafSize

theorem isReadOnceMinimal_iff_leafSize_eq {F : Formula signature (n + 1)} :
    F.IsReadOnceMinimal ↔
      F.leafSizeIn {Fin.last n} ≤ 1 ∧ F.leafSize = readOnceFormulaSize (F.eval interpretation) := by
  constructor
  · rintro ⟨hStar, hmin⟩
    refine ⟨hStar, le_antisymm ?_ (readOnceFormulaSize_le (fun _ => rfl) hStar)⟩
    rw [← (exists_readOnce_computes_leafSize_eq ⟨F, fun _ => rfl, hStar⟩).choose_spec.2.2]
    have hex := exists_readOnce_computes_leafSize_eq (f := F.eval interpretation)
      ⟨F, fun _ => rfl, hStar⟩
    exact hmin hex.choose hex.choose_spec.2.1 hex.choose_spec.1
  · rintro ⟨hStar, hEq⟩
    exact ⟨hStar, fun G hGstar hGc => hEq ▸ readOnceFormulaSize_le hGc hGstar⟩

theorem leafSizeIn_restrictAt_singleton_eq_zero (F : Formula signature n) (i : Fin n) (b : Bool) :
    (F.restrictAt i b).leafSizeIn {i} = 0 := by
  induction F with
  | input j =>
    rcases eq_or_ne j i with rfl | hj
    · simp [restrictAt_input_self]
    · simp [restrictAt_input_of_ne hj, hj]
  | gate op args ih =>
    cases op with
    | const c => simp [restrictAt, Formula.restrict]
    | not =>
      rw [gate_not_eq, restrictAt_not]
      exact Nat.le_zero.1 ((leafSizeIn_mkNot_le _ _).trans (by simpa using ih 0))
    | and =>
      rw [gate_and_eq, restrictAt_and]
      exact Nat.le_zero.1 ((leafSizeIn_mkAnd_le _ _ _).trans
        (by simp [ih 0, ih 1]))
    | or =>
      rw [gate_or_eq, restrictAt_or]
      exact Nat.le_zero.1 ((leafSizeIn_mkOr_le _ _ _).trans
        (by simp [ih 0, ih 1]))

/-- Restricting a formula at `i` never increases leaves in any set `{j}`. -/
theorem leafSizeIn_restrictAt_le (F : Formula signature n) (i j : Fin n) (b : Bool) :
    (F.restrictAt i b).leafSizeIn {j} ≤ F.leafSizeIn {j} :=
  leafSizeIn_restrict_le _ _ F

theorem IsReadOnceMinimal.isLeafMinimal_of_star_eq_zero {F : Formula signature (n + 1)}
    (hF : F.IsReadOnceMinimal) (h0 : F.leafSizeIn {Fin.last n} = 0) :
    F.IsLeafMinimal := by
  intro G hGc
  set G₀ : Formula signature (n + 1) := G.restrictAt (Fin.last n) false
  have hG₀star : G₀.leafSizeIn {Fin.last n} = 0 :=
    leafSizeIn_restrictAt_singleton_eq_zero G (Fin.last n) false
  have hDep : DependsOn (F.eval interpretation) ({Fin.last n} : Finset (Fin (n + 1)))ᶜ := by
    simpa using F.dependsOn_eval_of_leafSizeIn_eq_zero h0 interpretation
  have hG₀c : G₀.Computes interpretation (F.eval interpretation) := fun x => by
    have h1 := eval_restrictAt (Fin.last n) false G x
    have h2 := hGc (update x (Fin.last n) false)
    have h3 : F.eval interpretation (update x (Fin.last n) false) = F.eval interpretation x :=
      hDep fun j hj => by
        simp only [Finset.coe_singleton, Set.mem_compl_iff, Set.mem_singleton_iff] at hj
        exact update_of_ne hj false x
    exact h1.trans (h2.trans h3)
  have hle := hF.2 G₀ (by omega) hG₀c
  have hL : G₀.leafSize ≤ G.leafSize := by
    have := leafSize_restrictAt_add_leafSizeIn_le G (Fin.last n) false
    dsimp [G₀]
    omega
  exact hle.trans hL

theorem IsReadOnceMinimal.arg_of_star_eq_zero {op : Op}
    {args : Fin (signature.Arity op) → Formula signature (n + 1)}
    (hF : (gate op args).IsReadOnceMinimal) (j : Fin (signature.Arity op))
    (hj0 : (args j).leafSizeIn {Fin.last n} = 0) :
    (args j).IsLeafMinimal := by
  intro G hGc
  set G₀ : Formula signature (n + 1) := G.restrictAt (Fin.last n) false
  have hG₀star : G₀.leafSizeIn {Fin.last n} = 0 :=
    leafSizeIn_restrictAt_singleton_eq_zero G (Fin.last n) false
  have hDep :
      DependsOn ((args j).eval interpretation) ({Fin.last n} : Finset (Fin (n + 1)))ᶜ := by
    simpa using (args j).dependsOn_eval_of_leafSizeIn_eq_zero hj0 interpretation
  have hG₀c : G₀.Computes interpretation ((args j).eval interpretation) := fun x => by
    have h1 := eval_restrictAt (Fin.last n) false G x
    have h2 := hGc (update x (Fin.last n) false)
    have h3 : (args j).eval interpretation (update x (Fin.last n) false) =
        (args j).eval interpretation x :=
      hDep fun k hk => by
        simp only [Finset.coe_singleton, Set.mem_compl_iff, Set.mem_singleton_iff] at hk
        exact update_of_ne hk false x
    exact h1.trans (h2.trans h3)
  have hUpdStar : (gate op (update args j G₀)).leafSizeIn {Fin.last n} ≤ 1 := by
    have hFstar := hF.1
    simp only [leafSizeIn_gate] at hFstar ⊢
    have hSum1 : ∑ k : Fin (signature.Arity op), (args k).leafSizeIn {Fin.last n} =
        ∑ k ∈ Finset.univ.erase j, (args k).leafSizeIn {Fin.last n} := by
      rw [← Finset.add_sum_erase Finset.univ (fun k => (args k).leafSizeIn {Fin.last n})
        (Finset.mem_univ j), hj0, Nat.zero_add]
    have hSum2 : ∑ k : Fin (signature.Arity op), (update args j G₀ k).leafSizeIn {Fin.last n} =
        ∑ k ∈ Finset.univ.erase j, (args k).leafSizeIn {Fin.last n} := by
      rw [← Finset.add_sum_erase Finset.univ
        (fun k => (update args j G₀ k).leafSizeIn {Fin.last n}) (Finset.mem_univ j),
        update_self, hG₀star, Nat.zero_add]
      exact Finset.sum_congr rfl fun k hk => by rw [update_of_ne (Finset.ne_of_mem_erase hk)]
    rw [hSum2, ← hSum1]
    exact hFstar
  have hle := hF.2 (gate op (update args j G₀)) hUpdStar fun x => by
    simp only [eval_gate]
    congr 1 with k : 1
    rcases eq_or_ne k j with rfl | hk
    · simpa using hG₀c x
    · simp [hk]
  simp only [leafSize_gate] at hle
  rw [← Finset.add_sum_erase Finset.univ (fun k => (args k).leafSize) (Finset.mem_univ j),
    ← Finset.add_sum_erase Finset.univ (fun k => (update args j G₀ k).leafSize) (Finset.mem_univ j),
    update_self, Finset.sum_congr rfl fun k hk => congrArg leafSize
      (update_of_ne (β := fun _ => Formula signature (n + 1))
        (Finset.ne_of_mem_erase hk) G₀ args)] at hle
  have hL : G₀.leafSize ≤ G.leafSize := by
    have := leafSize_restrictAt_add_leafSizeIn_le G (Fin.last n) false
    dsimp [G₀]
    omega
  omega

theorem IsReadOnceMinimal.arg_of_other_star_eq_zero {op : Op}
    {args : Fin (signature.Arity op) → Formula signature (n + 1)}
    (hF : (gate op args).IsReadOnceMinimal) (j : Fin (signature.Arity op))
    (hOther : ∀ k ≠ j, (args k).leafSizeIn {Fin.last n} = 0) :
    (args j).IsReadOnceMinimal := by
  refine ⟨?_, fun G hGstar hGc => ?_⟩
  · have hFstar := hF.1
    simp only [leafSizeIn_gate] at hFstar
    exact (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans hFstar
  · have hUpdStar : (gate op (update args j G)).leafSizeIn {Fin.last n} ≤ 1 := by
      simp only [leafSizeIn_gate]
      rw [← Finset.add_sum_erase Finset.univ
          (fun k => (update args j G k).leafSizeIn {Fin.last n}) (Finset.mem_univ j),
        update_self]
      have hsum0 :
          ∑ k ∈ Finset.univ.erase j, (update args j G k).leafSizeIn {Fin.last n} = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        have hne : k ≠ j := Finset.ne_of_mem_erase hk
        rw [update_of_ne hne]
        exact hOther k hne
      rw [hsum0, Nat.add_zero]
      exact hGstar
    have hle := hF.2 (gate op (update args j G)) hUpdStar fun x => by
      simp only [eval_gate]
      congr 1 with k : 1
      rcases eq_or_ne k j with rfl | hk
      · simpa using hGc x
      · simp [hk]
    simp only [leafSize_gate] at hle
    rw [← Finset.add_sum_erase Finset.univ (fun k => (args k).leafSize) (Finset.mem_univ j),
      ← Finset.add_sum_erase Finset.univ (fun k => (update args j G k).leafSize)
        (Finset.mem_univ j),
      update_self, Finset.sum_congr rfl fun k hk => congrArg leafSize
        (update_of_ne (β := fun _ => Formula signature (n + 1))
          (Finset.ne_of_mem_erase hk) G args)] at hle
    omega

private theorem exists_restrictAt_const_of_unit {G : Formula signature n}
    (hG : G.IsLeafMinimal) {i : Fin n} (hGL : G.leafSize = 1) (hGi : G.leafSizeIn {i} = 1)
    (a : Bool) :
    ∃ b₀ : Bool, G.restrictAt i b₀ = Formula.const a ∧
      G.restrictAt i (!b₀) = Formula.const (!a) ∧
      ∀ x, G.eval interpretation x = if x i = b₀ then a else !a := by
  have hleaf (b : Bool) : (G.restrictAt i b).leafSize = 0 := by
    have := leafSize_restrictAt_add_leafSizeIn_le G i b
    omega
  obtain ⟨c₀, hc₀ : G.restrictAt i false = Formula.const c₀⟩ :=
    exists_restrict_eq_const _ (hleaf false)
  obtain ⟨c₁, hc₁ : G.restrictAt i true = Formula.const c₁⟩ :=
    exists_restrict_eq_const _ (hleaf true)
  have heval (x : BitString n) : G.eval interpretation x = if x i then c₁ else c₀ := by
    conv_lhs => rw [← update_eq_self i x, ← eval_restrictAt]
    cases x i <;> simp [hc₀, hc₁]
  have hne : c₀ ≠ c₁ := fun h => by
    have := hG (const c₀) fun x => ((heval x).trans (by cases x i <;> simp [h])).symm
    simp [leafSize_const, hGL] at this
  obtain rfl : c₁ = !c₀ := by cases c₀ <;> cases c₁ <;> simp_all
  obtain rfl | rfl : c₀ = a ∨ c₀ = !a := by cases c₀ <;> cases a <;> decide
  · exact ⟨false, hc₀, hc₁, fun x => (heval x).trans (by cases x i <;> rfl)⟩
  · exact ⟨true, by simpa using hc₁, by simpa using hc₀,
      fun x => (heval x).trans (by cases x i <;> simp)⟩

private theorem leafSize_readOnce_restrictAt_binary_of_unit
    (F G H : Formula signature (n + 1)) {i : Fin (n + 1)}
    (hF : F.IsReadOnceMinimal) (hG : G.IsLeafMinimal) (hGL : G.leafSize = 1)
    (hGi : G.leafSizeIn {i} = 1) (hFL : F.leafSize = G.leafSize + H.leafSize)
    (hFi : F.leafSizeIn {i} = G.leafSizeIn {i} + H.leafSizeIn {i})
    (hnu : ¬ (F.leafSize = 1 ∧ F.leafSizeIn {i} = 1)) (a : Bool)
    (h0 : ∀ b, G.restrictAt i b = Formula.const a → (F.restrictAt i b).leafSize = 0)
    (h1 : ∀ b, G.restrictAt i b = Formula.const (!a) →
      (F.restrictAt i b).leafSize ≤ (H.restrictAt i b).leafSize)
    (hrepl : ∀ b₀, (∀ x, G.eval interpretation x = if x i = b₀ then a else !a) →
      ∃ F' : Formula signature (n + 1), F'.leafSizeIn {Fin.last n} ≤ 1 ∧
        F'.Computes interpretation (F.eval interpretation) ∧
        F'.leafSize = G.leafSize + (H.restrictAt i (!b₀)).leafSize) :
    (F.restrictAt i false).leafSize + (F.restrictAt i true).leafSize + 3 * F.leafSizeIn {i} ≤
      2 * F.leafSize := by
  obtain ⟨b₀, hb₀, hb₁, hevalG⟩ := exists_restrictAt_const_of_unit hG hGL hGi a
  obtain ⟨F', hF'star, hF'comp, hF'L⟩ := hrepl b₀ hevalG
  have hle := hF.2 F' hF'star hF'comp
  have hH := leafSize_restrictAt_add_leafSizeIn_le H i (!b₀)
  have hF₀ := h0 b₀ hb₀
  have hF₁ := h1 (!b₀) hb₁
  have hsum : (F.restrictAt i false).leafSize + (F.restrictAt i true).leafSize =
      (F.restrictAt i b₀).leafSize + (F.restrictAt i (!b₀)).leafSize := by
    cases b₀ <;> simp [Nat.add_comm]
  omega

private theorem update_not_eq_self_of_ne' {i : Fin n} {b₀ : Bool} {x : BitString n}
    (hx : x i ≠ b₀) : update x i (!b₀) = x := by
  have hxb : x i = !b₀ := by cases hxi : x i <;> cases b₀ <;> simp [hxi] at hx ⊢
  rw [← hxb, update_eq_self]

theorem IsReadOnceMinimal.leafSize_restrictAt_false_add_true_le {F : Formula signature (n + 1)}
    (hF : F.IsReadOnceMinimal) {i : Fin (n + 1)} (hi : i ≠ Fin.last n)
    (hnu : ¬ (F.leafSize = 1 ∧ F.leafSizeIn {i} = 1)) :
    (F.restrictAt i false).leafSize + (F.restrictAt i true).leafSize + 3 * F.leafSizeIn {i} ≤
      2 * F.leafSize := by
  by_cases hStar0 : F.leafSizeIn {Fin.last n} = 0
  · exact (hF.isLeafMinimal_of_star_eq_zero hStar0).leafSize_restrictAt_false_add_true_le i hnu
  · induction F with
    | input j =>
      rcases eq_or_ne j i with rfl | hj
      · exact absurd ⟨rfl, by simp⟩ hnu
      · simp [restrictAt_input_of_ne hj, hj]
    | gate op args ih =>
      have hFstar : (gate op args).leafSizeIn {Fin.last n} ≤ 1 := hF.1
      cases op with
      | const c => simp [restrictAt, Formula.restrict]
      | not =>
        rw [gate_not_eq] at hF hnu hFstar hStar0 ⊢
        have hG0 : (args 0).IsReadOnceMinimal := hF.arg_of_other_star_eq_zero 0 (by simp)
        have hStar0' : (args 0).leafSizeIn {Fin.last n} ≠ 0 := by simpa using hStar0
        simpa only [restrictAt_not, leafSize_mkNot, leafSize_not, leafSizeIn_not] using
          ih 0 hG0 (by simpa only [leafSize_not, leafSizeIn_not] using hnu) hStar0'
      | and =>
        rw [gate_and_eq] at hF hnu hFstar hStar0 ⊢
        simp only [leafSizeIn_and] at hFstar hStar0
        have hStar00 : (args 0).leafSizeIn {Fin.last n} = 0 ∨
            (args 1).leafSizeIn {Fin.last n} = 0 := by omega
        by_cases hGu : (args 0).leafSize = 1 ∧ (args 0).leafSizeIn {i} = 1
        · have hGstar0 : (args 0).leafSizeIn {Fin.last n} = 0 := by
            have := leafSizeIn_pair_le_leafSize (args 0) hi
            rw [hGu.1, hGu.2] at this
            omega
          refine leafSize_readOnce_restrictAt_binary_of_unit ((args 0).and (args 1))
            (args 0) (args 1) hF (hF.arg_of_star_eq_zero 0 hGstar0) hGu.1 hGu.2
            (leafSize_and _ _) (leafSizeIn_and _ _ _) hnu false
            (fun b hb => by simp [restrictAt_and, hb])
            (fun b hb => by simp [restrictAt_and, hb])
            (fun b₀ hb => ⟨(args 0).and ((args 1).restrictAt i (!b₀)), ?_,
              fun x => ?_, leafSize_and _ _⟩)
          · simp only [leafSizeIn_and, hGstar0, Nat.zero_add]
            exact (leafSizeIn_restrictAt_le (args 1) i (Fin.last n) (!b₀)).trans (by omega)
          · by_cases hx : x i = b₀ <;> simp [hb x, hx, update_not_eq_self_of_ne']
        · by_cases hHu : (args 1).leafSize = 1 ∧ (args 1).leafSizeIn {i} = 1
          · have hHstar0 : (args 1).leafSizeIn {Fin.last n} = 0 := by
              have := leafSizeIn_pair_le_leafSize (args 1) hi
              rw [hHu.1, hHu.2] at this
              omega
            refine leafSize_readOnce_restrictAt_binary_of_unit ((args 0).and (args 1))
              (args 1) (args 0) hF (hF.arg_of_star_eq_zero 1 hHstar0) hHu.1 hHu.2
              (by rw [leafSize_and, add_comm]) (by rw [leafSizeIn_and, add_comm]) hnu false
              (fun b hb => by simp [restrictAt_and, hb])
              (fun b hb => by simp [restrictAt_and, hb])
              (fun b₀ hb => ⟨((args 0).restrictAt i (!b₀)).and (args 1), ?_,
                fun x => ?_, by rw [leafSize_and]; omega⟩)
            · simp only [leafSizeIn_and, hHstar0, Nat.add_zero]
              exact (leafSizeIn_restrictAt_le (args 0) i (Fin.last n) (!b₀)).trans (by omega)
            · by_cases hx : x i = b₀ <;> simp [hb x, hx, update_not_eq_self_of_ne']
          · have hShrink0 : ((args 0).restrictAt i false).leafSize +
                ((args 0).restrictAt i true).leafSize + 3 * (args 0).leafSizeIn {i} ≤
                2 * (args 0).leafSize := by
              rcases eq_or_ne ((args 0).leafSizeIn {Fin.last n}) 0 with h0 | hne0
              · exact (hF.arg_of_star_eq_zero 0 h0).leafSize_restrictAt_false_add_true_le i hGu
              · have h1 : (args 1).leafSizeIn {Fin.last n} = 0 := by omega
                exact ih 0 (hF.arg_of_other_star_eq_zero 0 fun k hk => by
                  have hlt : k.val < 2 := k.isLt
                  have hne : k.val ≠ 0 := fun h => hk (Fin.ext h)
                  have : k = 1 := Fin.ext (by change k.val = 1; omega)
                  subst this; exact h1) hGu hne0
            have hShrink1 : ((args 1).restrictAt i false).leafSize +
                ((args 1).restrictAt i true).leafSize + 3 * (args 1).leafSizeIn {i} ≤
                2 * (args 1).leafSize := by
              rcases eq_or_ne ((args 1).leafSizeIn {Fin.last n}) 0 with h0 | hne0
              · exact (hF.arg_of_star_eq_zero 1 h0).leafSize_restrictAt_false_add_true_le i hHu
              · have h0' : (args 0).leafSizeIn {Fin.last n} = 0 := by omega
                exact ih 1 (hF.arg_of_other_star_eq_zero 1 fun k hk => by
                  have hlt : k.val < 2 := k.isLt
                  have hne : k.val ≠ 1 := fun h => hk (Fin.ext h)
                  have : k = 0 := Fin.ext (by change k.val = 0; omega)
                  subst this; exact h0') hHu hne0
            have hm0 :=
              leafSize_mkAnd_le ((args 0).restrictAt i false) ((args 1).restrictAt i false)
            have hm1 := leafSize_mkAnd_le ((args 0).restrictAt i true) ((args 1).restrictAt i true)
            simp only [restrictAt_and, leafSize_and, leafSizeIn_and]
            omega
      | or =>
        rw [gate_or_eq] at hF hnu hFstar hStar0 ⊢
        simp only [leafSizeIn_or] at hFstar hStar0
        have hStar00 : (args 0).leafSizeIn {Fin.last n} = 0 ∨
            (args 1).leafSizeIn {Fin.last n} = 0 := by omega
        by_cases hGu : (args 0).leafSize = 1 ∧ (args 0).leafSizeIn {i} = 1
        · have hGstar0 : (args 0).leafSizeIn {Fin.last n} = 0 := by
            have := leafSizeIn_pair_le_leafSize (args 0) hi
            rw [hGu.1, hGu.2] at this
            omega
          refine leafSize_readOnce_restrictAt_binary_of_unit ((args 0).or (args 1))
            (args 0) (args 1) hF (hF.arg_of_star_eq_zero 0 hGstar0) hGu.1 hGu.2
            (leafSize_or _ _) (leafSizeIn_or _ _ _) hnu true
            (fun b hb => by simp [restrictAt_or, hb])
            (fun b hb => by simp [restrictAt_or, hb])
            (fun b₀ hb => ⟨(args 0).or ((args 1).restrictAt i (!b₀)), ?_,
              fun x => ?_, leafSize_or _ _⟩)
          · simp only [leafSizeIn_or, hGstar0, Nat.zero_add]
            exact (leafSizeIn_restrictAt_le (args 1) i (Fin.last n) (!b₀)).trans (by omega)
          · by_cases hx : x i = b₀ <;> simp [hb x, hx, update_not_eq_self_of_ne']
        · by_cases hHu : (args 1).leafSize = 1 ∧ (args 1).leafSizeIn {i} = 1
          · have hHstar0 : (args 1).leafSizeIn {Fin.last n} = 0 := by
              have := leafSizeIn_pair_le_leafSize (args 1) hi
              rw [hHu.1, hHu.2] at this
              omega
            refine leafSize_readOnce_restrictAt_binary_of_unit ((args 0).or (args 1))
              (args 1) (args 0) hF (hF.arg_of_star_eq_zero 1 hHstar0) hHu.1 hHu.2
              (by rw [leafSize_or, add_comm]) (by rw [leafSizeIn_or, add_comm]) hnu true
              (fun b hb => by simp [restrictAt_or, hb])
              (fun b hb => by simp [restrictAt_or, hb])
              (fun b₀ hb => ⟨((args 0).restrictAt i (!b₀)).or (args 1), ?_,
                fun x => ?_, by rw [leafSize_or]; omega⟩)
            · simp only [leafSizeIn_or, hHstar0, Nat.add_zero]
              exact (leafSizeIn_restrictAt_le (args 0) i (Fin.last n) (!b₀)).trans (by omega)
            · by_cases hx : x i = b₀ <;> simp [hb x, hx, update_not_eq_self_of_ne']
          · have hShrink0 : ((args 0).restrictAt i false).leafSize +
                ((args 0).restrictAt i true).leafSize + 3 * (args 0).leafSizeIn {i} ≤
                2 * (args 0).leafSize := by
              rcases eq_or_ne ((args 0).leafSizeIn {Fin.last n}) 0 with h0 | hne0
              · exact (hF.arg_of_star_eq_zero 0 h0).leafSize_restrictAt_false_add_true_le i hGu
              · have h1 : (args 1).leafSizeIn {Fin.last n} = 0 := by omega
                exact ih 0 (hF.arg_of_other_star_eq_zero 0 fun k hk => by
                  have hlt : k.val < 2 := k.isLt
                  have hne : k.val ≠ 0 := fun h => hk (Fin.ext h)
                  have : k = 1 := Fin.ext (by change k.val = 1; omega)
                  subst this; exact h1) hGu hne0
            have hShrink1 : ((args 1).restrictAt i false).leafSize +
                ((args 1).restrictAt i true).leafSize + 3 * (args 1).leafSizeIn {i} ≤
                2 * (args 1).leafSize := by
              rcases eq_or_ne ((args 1).leafSizeIn {Fin.last n}) 0 with h0 | hne0
              · exact (hF.arg_of_star_eq_zero 1 h0).leafSize_restrictAt_false_add_true_le i hHu
              · have h0' : (args 0).leafSizeIn {Fin.last n} = 0 := by omega
                exact ih 1 (hF.arg_of_other_star_eq_zero 1 fun k hk => by
                  have hlt : k.val < 2 := k.isLt
                  have hne : k.val ≠ 1 := fun h => hk (Fin.ext h)
                  have : k = 0 := Fin.ext (by change k.val = 0; omega)
                  subst this; exact h0') hHu hne0
            have hm0 := leafSize_mkOr_le ((args 0).restrictAt i false) ((args 1).restrictAt i false)
            have hm1 := leafSize_mkOr_le ((args 0).restrictAt i true) ((args 1).restrictAt i true)
            simp only [restrictAt_or, leafSize_or, leafSizeIn_or]
            omega

end Formula

namespace Boolean

open Formula BitString

variable {n : ℕ}

theorem sum_readOnceFormulaSize_restrict_update_le (f : BooleanFunction (n + 1))
    (hf : HasReadOnceFormula f) (ρ : PartialAssignment (Fin n)) :
    ∑ i ∈ ρ.free,
        (readOnceFormulaSize (f ∘ (snocNone (update ρ i (some false))).fill) +
          readOnceFormulaSize (f ∘ (snocNone (update ρ i (some true))).fill)) ≤
      (2 * #ρ.free - 3) * readOnceFormulaSize (f ∘ (snocNone ρ).fill) + 3 := by
  set g := f ∘ (snocNone ρ).fill
  have hgHas : HasReadOnceFormula g := hasReadOnceFormula_comp_fill hf (snocNone ρ)
  obtain ⟨F, hF, hFstar, hL⟩ := exists_readOnce_computes_leafSize_eq hgHas
  have hFg : F.eval interpretation = g := funext hF
  have hmin : F.IsReadOnceMinimal :=
    (isReadOnceMinimal_iff_leafSize_eq).2 ⟨hFstar, hFg ▸ hL⟩
  have hdep : DependsOn g (snocNone ρ).free :=
    PartialAssignment.dependsOn_comp_fill_free f (snocNone ρ)
  have hS_full : F.leafSizeIn (snocNone ρ).free = F.leafSize := by
    refine le_antisymm (leafSizeIn_le_leafSize _ F) ?_
    let ρ' := PartialAssignment.outside (snocNone ρ).free fun _ => false
    have hComp : (F.restrict ρ').Computes interpretation g := fun x => by
      simp only [eval_restrict, hF _]
      exact hdep fun j hj => by
        simp [ρ', PartialAssignment.fill_outside, Finset.piecewise_eq_of_mem _ _ _ hj]
    have hStar' : (F.restrict ρ').leafSizeIn {Fin.last n} ≤ 1 :=
      (leafSizeIn_restrict_le ρ' {Fin.last n} F).trans hFstar
    have hMin' : F.leafSize ≤ (F.restrict ρ').leafSize := by
      rw [hL]; exact readOnceFormulaSize_le hComp hStar'
    exact hMin'.trans (by simpa [ρ'] using leafSize_restrict_le ρ' F)
  have hFreeSnoc : (snocNone ρ).free = insert (Fin.last n) (ρ.free.map Fin.castSuccEmb) := by
    ext j
    refine Fin.lastCases ?_ ?_ j
    · simp [PartialAssignment.free, snocNone_last]
    · intro k
      simp [PartialAssignment.free, snocNone_castSucc, Fin.castSucc_ne_last]
  have hDisj : Fin.last n ∉ ρ.free.map Fin.castSuccEmb := by
    simp [Fin.castSucc_ne_last]
  have hSumFree : F.leafSizeIn (snocNone ρ).free =
      F.leafSizeIn {Fin.last n} + ∑ i ∈ ρ.free, F.leafSizeIn {i.castSucc} := by
    rw [← sum_leafSizeIn_singleton, hFreeSnoc, Finset.sum_insert hDisj, Finset.sum_map]
    rfl
  have hle_i (i : Fin n) (hi : i ∈ ρ.free) (b : Bool) :
      readOnceFormulaSize (f ∘ (snocNone (update ρ i (some b))).fill) ≤
        (F.restrictAt i.castSucc b).leafSize := by
    have hComp : (F.restrictAt i.castSucc b).Computes interpretation
        (f ∘ (snocNone (update ρ i (some b))).fill) := fun x => by
      have hiSnoc : i.castSucc ∈ (snocNone ρ).free := by
        simp only [PartialAssignment.mem_free, snocNone_castSucc] at hi ⊢
        exact hi
      rw [snocNone_update, ← PartialAssignment.comp_fill_update_empty_of_mem_free hiSnoc]
      simp only [eval_restrictAt, Function.comp_apply, PartialAssignment.fill_update_empty]
      exact hF _
    have hStar' : (F.restrictAt i.castSucc b).leafSizeIn {Fin.last n} ≤ 1 :=
      (leafSizeIn_restrictAt_le F i.castSucc (Fin.last n) b).trans hFstar
    exact readOnceFormulaSize_le hComp hStar'
  rcases Nat.lt_or_ge (#ρ.free) 2 with hs | hs
  · rcases Nat.eq_zero_or_pos (#ρ.free) with h0 | h1
    · rw [Finset.card_eq_zero.1 h0, Finset.sum_empty]
      omega
    · have hCard1 : #ρ.free = 1 := by omega
      obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.1 hCard1
      rw [hi₀, Finset.sum_singleton]
      have hsub : (F.restrictAt i₀.castSucc false).leafSize ≤
          F.leafSize - F.leafSizeIn {i₀.castSucc} := by
        have := leafSize_restrictAt_add_leafSizeIn_le F i₀.castSucc false
        omega
      have hsub1 : (F.restrictAt i₀.castSucc true).leafSize ≤
          F.leafSize - F.leafSizeIn {i₀.castSucc} := by
        have := leafSize_restrictAt_add_leafSizeIn_le F i₀.castSucc true
        omega
      have hLeafEq : F.leafSize = F.leafSizeIn {Fin.last n} + F.leafSizeIn {i₀.castSucc} := by
        rw [← hS_full, hSumFree, hi₀, Finset.sum_singleton]
      have h₀ := hle_i i₀ (hi₀ ▸ Finset.mem_singleton_self _) false
      have h₁ := hle_i i₀ (hi₀ ▸ Finset.mem_singleton_self _) true
      have hS1 : F.leafSizeIn {i₀.castSucc} ≤ F.leafSize := leafSizeIn_le_leafSize _ F
      rw [← hi₀, hCard1]
      omega
  · by_cases hL1 : F.leafSize = 1 ∧ F.leafSizeIn {Fin.last n} = 0
    · have hsum_i : ∑ i ∈ ρ.free, F.leafSizeIn {i.castSucc} = 1 := by
        rw [hS_full, hL1.1, hL1.2, Nat.zero_add] at hSumFree
        exact hSumFree.symm
      obtain ⟨i₀, hi₀, hne0⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hsum_i.trans_ne one_ne_zero)
      have hi₀_eq : F.leafSizeIn {i₀.castSucc} = 1 := by
        have := Finset.single_le_sum (fun i _ => Nat.zero_le (F.leafSizeIn {i.castSucc})) hi₀
        omega
      have h0 : readOnceFormulaSize (f ∘ (snocNone (update ρ i₀ (some false))).fill) = 0 := by
        have hR := leafSize_restrictAt_add_leafSizeIn_le F i₀.castSucc false
        have hle := hle_i i₀ hi₀ false
        rw [hL1.1, hi₀_eq] at hR
        omega
      have h1 : readOnceFormulaSize (f ∘ (snocNone (update ρ i₀ (some true))).fill) = 0 := by
        have hR := leafSize_restrictAt_add_leafSizeIn_le F i₀.castSucc true
        have hle := hle_i i₀ hi₀ true
        rw [hL1.1, hi₀_eq] at hR
        omega
      have hterm (i : Fin n) (hi : i ∈ ρ.free) :
          readOnceFormulaSize (f ∘ (snocNone (update ρ i (some false))).fill) +
            readOnceFormulaSize (f ∘ (snocNone (update ρ i (some true))).fill) ≤ 2 := by
        rcases eq_or_ne i i₀ with rfl | hne
        · rw [h0, h1]; omega
        · have hle0 := ((hle_i i hi false).trans (leafSize_restrict_le _ _)).trans
            (leafSizeIn_le_leafSize _ F)
          have hle1 := ((hle_i i hi true).trans (leafSize_restrict_le _ _)).trans
            (leafSizeIn_le_leafSize _ F)
          omega
      have hSumLe : ∑ i ∈ ρ.free,
            (readOnceFormulaSize (f ∘ (snocNone (update ρ i (some false))).fill) +
              readOnceFormulaSize (f ∘ (snocNone (update ρ i (some true))).fill)) ≤
          2 * (#ρ.free - 1) := by
        rw [← Finset.add_sum_erase ρ.free _ hi₀, h0, h1]
        simp only [Nat.zero_add]
        calc ∑ i ∈ ρ.free.erase i₀, _ ≤ ∑ _ ∈ ρ.free.erase i₀, 2 :=
              Finset.sum_le_sum fun i hi => hterm i (Finset.mem_of_mem_erase hi)
          _ = 2 * (#ρ.free - 1) := by
              rw [Finset.sum_const, Finset.card_erase_of_mem hi₀, smul_eq_mul, mul_comm]
      rw [← hL, hL1.1]
      omega
    · have hNoUnit (i : Fin n) (hi : i ∈ ρ.free) :
          ¬ (F.leafSize = 1 ∧ F.leafSizeIn {i.castSucc} = 1) := by
        rintro ⟨hFL1, hFi1⟩
        have hStar0 : F.leafSizeIn {Fin.last n} = 0 := by
          have := leafSizeIn_pair_le_leafSize F (Fin.castSucc_ne_last i)
          simp [hFL1, hFi1] at this
          omega
        exact hL1 ⟨hFL1, hStar0⟩
      have hStepSum := Finset.sum_le_sum fun i (hi : i ∈ ρ.free) =>
        calc readOnceFormulaSize (f ∘ (snocNone (update ρ i (some false))).fill) +
              readOnceFormulaSize (f ∘ (snocNone (update ρ i (some true))).fill) +
                3 * F.leafSizeIn {i.castSucc}
            ≤ (F.restrictAt i.castSucc false).leafSize + (F.restrictAt i.castSucc true).leafSize +
                3 * F.leafSizeIn {i.castSucc} :=
              Nat.add_le_add_right (Nat.add_le_add (hle_i i hi false) (hle_i i hi true)) _
          _ ≤ 2 * F.leafSize :=
              hmin.leafSize_restrictAt_false_add_true_le (Fin.castSucc_ne_last i) (hNoUnit i hi)
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, ← Finset.mul_sum] at hStepSum
      have hSumS : ∑ i ∈ ρ.free, F.leafSizeIn {i.castSucc} + F.leafSizeIn {Fin.last n} =
          F.leafSize := by
        rw [← hS_full, hSumFree, Nat.add_comm]
      rw [← hL, Nat.sub_mul]
      rw [show #ρ.free * (2 * F.leafSize) = 2 * #ρ.free * F.leafSize by ring] at hStepSum
      omega

theorem readOnceFormulaSize_le_one_of_free_eq_zero (f : BooleanFunction (n + 1))
    (hf : HasReadOnceFormula f) {ρ : PartialAssignment (Fin n)} (hρ : #ρ.free = 0) :
    readOnceFormulaSize (f ∘ (snocNone ρ).fill) ≤ 1 := by
  have hgHas : HasReadOnceFormula (f ∘ (snocNone ρ).fill) :=
    hasReadOnceFormula_comp_fill hf (snocNone ρ)
  have hFree : (snocNone ρ).free = {Fin.last n} := by
    ext j
    refine Fin.lastCases ?_ ?_ j
    · simp [PartialAssignment.free, snocNone_last]
    · intro k
      have hk : k ∉ ρ.free := by rw [Finset.card_eq_zero.1 hρ]; simp
      simp only [PartialAssignment.mem_free, snocNone_castSucc, Finset.mem_singleton,
        Fin.castSucc_ne_last, iff_false, ne_eq] at hk ⊢
      exact hk
  have hDep : DependsOn (f ∘ (snocNone ρ).fill) {Fin.last n} := by
    simpa [hFree] using PartialAssignment.dependsOn_comp_fill_free f (snocNone ρ)
  let g0 := f ((snocNone ρ).fill (fun _ => false))
  let g1 := f ((snocNone ρ).fill (fun _ => true))
  have hEq : (f ∘ (snocNone ρ).fill) = fun z =>
      if z (Fin.last n) then g1 else g0 := by
    funext z
    cases hz : z (Fin.last n)
    · simpa [g0] using hDep fun j hj => by
        simp only [Set.mem_singleton_iff] at hj; subst hj; exact hz
    · simpa [g1] using hDep fun j hj => by
        simp only [Set.mem_singleton_iff] at hj; subst hj; exact hz
  rw [hEq]
  cases g0 <;> cases g1
  · simp
  · refine readOnceFormulaSize_le (F := input (Fin.last n))
      (fun z => by cases hz : z (Fin.last n) <;> simp [hz]) (by simp)
  · refine readOnceFormulaSize_le (F := (input (Fin.last n)).not)
      (fun z => by cases hz : z (Fin.last n) <;> simp [hz]) (by simp)
  · simp

theorem sum_extensions_readOnceFormulaSize_sub_sq_le (f : BooleanFunction (n + 1))
    (hf : HasReadOnceFormula f) (ρ₀ : PartialAssignment (Fin n)) {k : ℕ}
    (hk1 : 1 ≤ k) (hk : k ≤ #ρ₀.free) :
    (∑ ρ ∈ ρ₀.extensions k, readOnceFormulaSize (f ∘ (snocNone ρ).fill) -
        #(ρ₀.extensions k)) ^ 2 * (#ρ₀.free) ^ 3 ≤
      (readOnceFormulaSize (f ∘ (snocNone ρ₀).fill) - 1) ^ 2 * k ^ 3 *
        (#(ρ₀.extensions k)) ^ 2 := by
  set s := #ρ₀.free
  set L₀ := readOnceFormulaSize (f ∘ (snocNone ρ₀).fill)
  obtain ⟨d, hd⟩ : ∃ d, s = k + d := ⟨s - k, by omega⟩
  induction d generalizing k with
  | zero =>
    obtain rfl : k = s := by omega
    have hexts : ρ₀.extensions s = {ρ₀} := by
      ext ρ
      simp only [PartialAssignment.mem_extensions, Finset.mem_singleton]
      refine ⟨fun ⟨hext, hfree⟩ => ?_, fun h => h.symm ▸ (⟨.refl ρ₀, rfl⟩ : _ ∧ _)⟩
      have hsub : ρ.free = ρ₀.free :=
        Finset.eq_of_subset_of_card_le hext.free_subset (by rw [hfree])
      funext i
      by_cases hi : i ∈ ρ₀.free
      · rw [PartialAssignment.mem_free.1 hi,
          PartialAssignment.mem_free.1 (hsub ▸ hi : i ∈ ρ.free)]
      · cases hc : ρ₀ i with
        | none => exact absurd (PartialAssignment.mem_free.2 hc) hi
        | some c => exact hext i c hc
    rw [hexts, Finset.sum_singleton, Finset.card_singleton, one_pow, mul_one]
  | succ d ih =>
    set t := k + 1
    have hih := ih (k := t) (by omega) (by omega) (by omega)
    set S_t := ∑ ρ ∈ ρ₀.extensions t, readOnceFormulaSize (f ∘ (snocNone ρ).fill)
    set N_t := #(ρ₀.extensions t)
    set S_k := ∑ ρ ∈ ρ₀.extensions k, readOnceFormulaSize (f ∘ (snocNone ρ).fill)
    set N_k := #(ρ₀.extensions k)
    have hstep_rec : (s - k) * S_k ≤ (2 * t - 3) * S_t + 3 * N_t := by
      dsimp only [S_k]
      rw [← Nat.add_sub_cancel k 1,
        ← PartialAssignment.sum_extensions_update ρ₀ (by omega : 1 ≤ t)
          (fun ρ => readOnceFormulaSize (f ∘ (snocNone ρ).fill))]
      calc ∑ ρ ∈ ρ₀.extensions t, ∑ i ∈ ρ.free,
            (readOnceFormulaSize (f ∘ (snocNone (update ρ i (some false))).fill) +
              readOnceFormulaSize (f ∘ (snocNone (update ρ i (some true))).fill))
          ≤ ∑ ρ ∈ ρ₀.extensions t,
            ((2 * #ρ.free - 3) * readOnceFormulaSize (f ∘ (snocNone ρ).fill) + 3) :=
            Finset.sum_le_sum fun ρ _ => sum_readOnceFormulaSize_restrict_update_le f hf ρ
        _ = ∑ ρ ∈ ρ₀.extensions t,
            ((2 * t - 3) * readOnceFormulaSize (f ∘ (snocNone ρ).fill) + 3) :=
            Finset.sum_congr rfl fun ρ hρ => by rw [(PartialAssignment.mem_extensions.1 hρ).2]
        _ = (2 * t - 3) * S_t + 3 * N_t := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, smul_eq_mul,
              mul_comm N_t 3]
    have hcard_rec : (s - k) * N_k = 2 * t * N_t := by
      simpa [t] using PartialAssignment.mul_card_extensions_sub_one ρ₀ (by omega : 1 ≤ t)
    have hsub_rec : (s - k) * (S_k - N_k) ≤ (2 * t - 3) * (S_t - N_t) := by
      have ht2 : 2 ≤ t := by omega
      have h2t : (2 * t - 3) * N_t + 3 * N_t = (s - k) * N_k := by
        rw [hcard_rec, ← Nat.add_mul]
        congr 1; omega
      rcases le_or_gt S_t N_t with hLe | hGt
      · have h1 : (s - k) * S_k ≤ (s - k) * N_k := by
          calc (s - k) * S_k ≤ (2 * t - 3) * S_t + 3 * N_t := hstep_rec
            _ ≤ (2 * t - 3) * N_t + 3 * N_t := by gcongr
            _ = (s - k) * N_k := h2t
        have hSk : S_k ≤ N_k := Nat.le_of_mul_le_mul_left h1 (by omega)
        simp [Nat.sub_eq_zero_of_le hSk]
      · have hStSplit : S_t = (S_t - N_t) + N_t := by omega
        rw [hStSplit, Nat.mul_add, Nat.add_assoc, h2t] at hstep_rec
        rcases le_or_gt S_k N_k with hSkLe | hSkGt
        · simp [Nat.sub_eq_zero_of_le hSkLe]
        · have : (s - k) * S_k = (s - k) * (S_k - N_k) + (s - k) * N_k := by
            rw [← Nat.mul_add]; congr 1; omega
          omega
    have hpoly : t * (2 * t - 3) ^ 2 ≤ 4 * k ^ 3 := by
      obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      change (m + 2) * (2 * m + 1) ^ 2 ≤ 4 * (m + 1) ^ 3
      nlinarith
    have hsq : ((s - k) * (S_k - N_k)) ^ 2 ≤ ((2 * t - 3) * (S_t - N_t)) ^ 2 := by gcongr
    have hsk : 0 < s - k := by omega
    refine Nat.le_of_mul_le_mul_right ?_ (by positivity : 0 < 4 * t ^ 3 * (s - k) ^ 2)
    calc (S_k - N_k) ^ 2 * s ^ 3 * (4 * t ^ 3 * (s - k) ^ 2)
        = 4 * t ^ 3 * s ^ 3 * ((s - k) * (S_k - N_k)) ^ 2 := by ring
      _ ≤ 4 * t ^ 3 * s ^ 3 * ((2 * t - 3) * (S_t - N_t)) ^ 2 := by gcongr
      _ = 4 * t ^ 3 * (2 * t - 3) ^ 2 * ((S_t - N_t) ^ 2 * s ^ 3) := by ring
      _ ≤ 4 * t ^ 3 * (2 * t - 3) ^ 2 * ((L₀ - 1) ^ 2 * t ^ 3 * N_t ^ 2) := by gcongr
      _ = t * (2 * t - 3) ^ 2 * ((L₀ - 1) ^ 2 * t ^ 3 * (2 * t * N_t) ^ 2) := by ring
      _ ≤ 4 * k ^ 3 * ((L₀ - 1) ^ 2 * t ^ 3 * (2 * t * N_t) ^ 2) := by gcongr
      _ = 4 * k ^ 3 * ((L₀ - 1) ^ 2 * t ^ 3 * ((s - k) * N_k) ^ 2) := by rw [← hcard_rec]
      _ = (L₀ - 1) ^ 2 * k ^ 3 * N_k ^ 2 * (4 * t ^ 3 * (s - k) ^ 2) := by ring


section LimitedIndependence

variable {ι Y : Type*} [Fintype ι] [Fintype Y] [DecidableEq Y] [Nonempty Y]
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

/-- Limited independence on original inputs also suffices for the read-once block cost,
since the designated input is left free and is not sampled. -/
private theorem expect_readOnceFormulaSize_comp_hashFill_eq
    (hh : Probability.IsKWiseIndependentHash d h) (decode : Y → Option Bool)
    (F : Formula signature (n + 1)) (hF : F.origLeafSize ≤ d) :
    (𝔼 i, (readOnceFormulaSize (F.eval interpretation ∘ (snocNone
      (fun j => decode (h i j))).fill) : ℚ≥0)) =
    𝔼 y : Fin n → Y, (readOnceFormulaSize (F.eval interpretation ∘ (snocNone
      (fun j => decode (y j))).fill) : ℚ≥0) := by
  let S := (Finset.univ : Finset (Fin n)).filter fun j => 0 < F.leafSizeIn {j.castSucc}
  let emb := (Fin.castSuccEmb : Fin n ↪ Fin (n + 1))
  have hmap : Finset.univ.map emb = Finset.univ.erase (Fin.last n) := by
    ext j
    refine Fin.lastCases ?_ ?_ j
    · simp [emb, Fin.castSucc_ne_last]
    · intro k
      simp [emb, Fin.castSucc_ne_last]
  have hcard : #S ≤ d := by
    calc #S = ∑ _j ∈ S, (1 : ℕ) := by simp
      _ ≤ ∑ j ∈ S, F.leafSizeIn {j.castSucc} :=
        Finset.sum_le_sum fun j hj => (Finset.mem_filter.mp hj).2
      _ ≤ ∑ j : Fin n, F.leafSizeIn {j.castSucc} := Finset.sum_le_sum_of_subset (subset_univ _)
      _ = F.origLeafSize := by
        rw [origLeafSize, ← hmap, ← sum_leafSizeIn_singleton, Finset.sum_map]
        rfl
      _ ≤ d := hF
  let used := insert (Fin.last n) (S.map emb)
  have hzero : F.leafSizeIn usedᶜ = 0 := by
    rw [← sum_leafSizeIn_singleton]
    apply Finset.sum_eq_zero
    intro j hj
    have hj' := Finset.mem_compl.mp hj
    refine Fin.lastCases ?_ ?_ j hj'
    · simp [used]
    · intro k hk
      have hk' : k ∉ S := fun hmem => hk (Finset.mem_insert_of_mem
        (Finset.mem_map_of_mem emb hmem))
      simpa [S] using hk'
  have hdep : DependsOn (F.eval interpretation) used := by
    simpa using dependsOn_eval_of_leafSizeIn_eq_zero hzero interpretation
  let restrict (y : Fin n → Y) : BooleanFunction (n + 1) :=
    F.eval interpretation ∘ (snocNone (fun j => decode (y j))).fill
  change (𝔼 i, (readOnceFormulaSize (restrict (h i)) : ℚ≥0)) =
    𝔼 y, (readOnceFormulaSize (restrict y) : ℚ≥0)
  refine expect_hash_eq_of_dependsOn hh hcard
    (cost := fun y => (readOnceFormulaSize (restrict y) : ℚ≥0)) ?_
  intro x y hxy
  have heq : restrict x = restrict y := by
    funext z
    apply hdep
    intro j hj
    refine Fin.lastCases ?_ ?_ j hj
    · intro _
      simp
    · intro k hk
      have hk' : k ∈ S := by simpa [used, emb, Fin.castSucc_ne_last] using hk
      simp [PartialAssignment.fill, hxy k hk']
  exact congrArg (fun f => (readOnceFormulaSize f : ℚ≥0)) heq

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
    rw [expect_readOnceFormulaSize_comp_hashFill_eq hh decode F hF, ih ht]
  | binary _ t₁ t₂ ih₁ ih₂ =>
    simp only [BlockTree.restrictedCost, Nat.cast_add, Finset.expect_add_distrib]
    rw [ih₁ hT.1, ih₂ hT.2]

end LimitedIndependence

end Boolean

end Cslib.Circuits
