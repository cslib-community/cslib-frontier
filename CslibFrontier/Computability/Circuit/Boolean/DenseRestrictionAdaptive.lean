/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.AuxiliaryFormula
public import CslibFrontier.Computability.Circuit.Boolean.Formula
public import CslibFrontier.Computability.Communication.DenseRestriction
public import Mathlib.Data.Finset.Card
public import Mathlib.Basic.Real.Basic
import CslibFrontier.Computability.Circuit.Boolean.KarchmerWigderson
import CslibFrontier.Computability.Circuit.Formula.Composition
import CslibFrontier.Foundations.Combinatorics.HalvingCover
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-!
# Adaptive row summaries and strengthened restrictions for Question 7.3

This module develops five structural and quantitative results strengthening the dense-restriction
theory for `U_m ⋄ KW_g` (`composeKW`) toward Question 7.3 of
[ChukhinKulikovMihajlinSmal2026]:

1. **Exact monotone selector-to-protocol converse (`exists_protocol_of_auxPositive`).**
   Any De Morgan formula `φ(Z, p)` whose auxiliary variables `p_c` occur positively (`AuxSigned`)
   and which computes `p_{gᵐ(Z)}` on `X` converts back into a deterministic protocol solving
   `composeKW g` on `X × X` of depth at most `φ.depthWith binaryCost`.
2. **Lossless comparable codeword slices (`formulaDepth_le_ecomplexity_comparable_slice`).**
   If `X` contains two comparable label fibers `c₀ < c₁` (so every changing row can share one
   input string across rows), `formulaDepth g ≤ CC(R_g(X))` holds with zero depth loss.
3. **Constructive incomparable two-label slices
(`formulaDepth_le_ecomplexity_incomparable_slice`).**
   For arbitrary distinct label vectors `c₀ ≠ c₁`, grouping rows by orientation and applying the
   halving cover (`Finset.exists_cover_zero_or_one`) directly on `F|_{F₀ × F₀}` avoids the
   diagonal equality test and gives `formulaDepth g ≤ CC(R_g(X)) + ⌈log₂ n⌉`.
4. **Pointwise row-fiber bound (`card_rowFiber_le_of_hard`).**
   Under `(d, α)`-hardness on `S`, every single-row fiber of `X` has size at most
   `(1/2 + α) |S|` directly from Lemma 6.1.
5. **Adaptive row-summary density bound (`density_highCells_adaptive_le`).**
   For any adaptive row-query tree `T` making at most `b` queries to each row whose leaf row
   predicates have depth at most `t - 1`, the union of cells `(R, c)` in which `X` has
   conditional density at least `3/5` has measure at most `(1/2 + 16 m α 2^b)^m` under the
   uniform distribution on `S^m`. When `X` is a union of `(T, gᵐ)`-cells and
   `α ≤ 1 / (128 m² 2^b)`, density `≥ 2^{1-m}` forces `CC(R_g(X)) ≥ t`
   (`le_ecomplexity_of_adaptive_summary`).
-/

public section

namespace Cslib.Circuits.Boolean

open Cslib.Communication Cslib.BitString Formula

variable {m n : ℕ}

/-! ### 1. Exact monotone selector-to-protocol converse -/

/-- Auxiliary variables `v ≥ m * n` appear with sign `sign` along a path from the root
(`sign = true` means positive / even number of negations). Matrix variables `v < m * n` may
appear with either sign. -/
@[expose] def AuxSigned : Formula signature (m * n + 2 ^ m) → Bool → Prop
  | .input v, sign => sign = true ∨ (v : ℕ) < m * n
  | .gate op args, sign =>
    match op, args with
    | .const _, _ => True
    | .not, args => AuxSigned (args 0) (!sign)
    | .and, args => AuxSigned (args 0) sign ∧ AuxSigned (args 1) sign
    | .or, args => AuxSigned (args 0) sign ∧ AuxSigned (args 1) sign

private noncomputable def auxProto (g : BitString n → Bool) :
    Formula signature (m * n + 2 ^ m) → Bool →
      Protocol (Fin m → BitString n) (Fin m → BitString n) (Option (Fin m × Fin n))
  | .input v, _ =>
    if h : (v : ℕ) < m * n then
      .output (some (finProdFinEquiv.symm ⟨v, h⟩))
    else
      .output none
  | .gate op args, onAlice =>
    match op, args with
    | .const _, _ => .output none
    | .not, args => auxProto g (args 0) (!onAlice)
    | .and, args =>
      cond onAlice
        (.bob (fun B => (args 0).eval interpretation (auxInput B fun c =>
          decide (c = rowValues g B)))
          (auxProto g (args 0) true) (auxProto g (args 1) true))
        (.alice (fun A => (args 0).eval interpretation (auxInput A fun c =>
          decide (c ≠ rowValues g A)))
          (auxProto g (args 0) false) (auxProto g (args 1) false))
    | .or, args =>
      cond onAlice
        (.alice (fun A => (args 0).eval interpretation (auxInput A fun c =>
          decide (c ≠ rowValues g A)))
          (auxProto g (args 1) true) (auxProto g (args 0) true))
        (.bob (fun B => (args 0).eval interpretation (auxInput B fun c =>
          decide (c = rowValues g B)))
          (auxProto g (args 1) false) (auxProto g (args 0) false))

private theorem depth_auxProto_le (g : BitString n → Bool)
    (φ : Formula signature (m * n + 2 ^ m)) (onAlice : Bool) :
    (auxProto g φ onAlice).depth ≤ φ.depthWith binaryCost := by
  induction φ generalizing onAlice with
  | input v =>
    dsimp [auxProto]
    split <;> simp
  | gate op args ih =>
    have hle (j : Fin (signature.Arity op)) :
        (args j).depthWith binaryCost ≤ Finset.univ.sup fun k => (args k).depthWith binaryCost :=
      Finset.le_sup (f := fun k => (args k).depthWith binaryCost) (Finset.mem_univ j)
    cases op with
    | const c => simp [auxProto]
    | not => exact (ih 0 (!onAlice)).trans ((hle 0).trans (by simp))
    | and =>
      have h₀ := (ih 0 onAlice).trans (hle 0)
      have h₁ := (ih 1 onAlice).trans (hle 1)
      cases onAlice
      · simpa [auxProto] using Nat.add_le_add_right (max_le h₀ h₁) 1
      · simpa [auxProto] using Nat.add_le_add_right (max_le h₀ h₁) 1
    | or =>
      have h₀ := (ih 0 onAlice).trans (hle 0)
      have h₁ := (ih 1 onAlice).trans (hle 1)
      cases onAlice
      · simpa [auxProto] using Nat.add_le_add_right (max_le h₁ h₀) 1
      · simpa [auxProto] using Nat.add_le_add_right (max_le h₁ h₀) 1

private theorem solves_auxProto_aux (g : BitString n → Bool)
    (φ : Formula signature (m * n + 2 ^ m)) (onAlice : Bool)
    {A B : Fin m → BitString n}
    (hs : AuxSigned φ (!onAlice))
    (hA : φ.eval interpretation (auxInput A fun c => decide (c ≠ rowValues g A)) = onAlice)
    (hB : φ.eval interpretation (auxInput B fun c => decide (c = rowValues g B)) = !onAlice) :
    composeKW g A B ((auxProto g φ onAlice).run A B) := by
  induction φ generalizing onAlice with
  | input v =>
    simp only [eval_input] at hA hB
    dsimp [auxProto]
    by_cases hv : (v : ℕ) < m * n
    · simp only [hv, ↓reduceDIte, Protocol.run_output]
      have hmat : v = matrixVar (finProdFinEquiv.symm ⟨v, hv⟩).fst
          (finProdFinEquiv.symm ⟨v, hv⟩).snd := by
        apply Fin.ext
        dsimp [matrixVar]
        rw [Prod.mk.eta, Equiv.apply_symm_apply]
      rw [hmat, auxInput_matrixVar] at hA hB
      simp only [composeKW]
      change A _ _ ≠ B _ _
      rw [hA, hB]
      cases onAlice <;> decide
    · simp only [hv, ↓reduceDIte, Protocol.run_output, composeKW]
      have haux : v = auxVar (n := n) ((equivFin m).symm ⟨v - m * n, by omega⟩) := by
        apply Fin.ext
        dsimp [auxVar]
        rw [Equiv.apply_symm_apply]
        exact (Nat.add_sub_cancel' (Nat.le_of_not_lt hv)).symm
      have hsign : !onAlice = true := by
        rcases hs with h | h
        · exact h
        · exact absurd h hv
      have hfalse : onAlice = false := by cases onAlice <;> [rfl; exact Bool.noConfusion hsign]
      subst hfalse
      rw [haux] at hA hB
      rw [auxInput_auxVar] at hA
      rw [auxInput_auxVar] at hB
      rw [decide_eq_false_iff_not, not_not] at hA
      rw [Bool.not_false, decide_eq_true_eq] at hB
      intro i
      exact congrFun (hA.symm.trans hB) i
  | gate op args ih =>
    cases op with
    | const c =>
      simp only [eval_gate, interpretation] at hA hB
      cases onAlice <;> simp_all
    | not =>
      have hs0 : AuxSigned (args 0) (!(!onAlice)) := hs
      have hA0 : (args 0).eval interpretation (auxInput A fun c =>
        decide (c ≠ rowValues g A)) = !onAlice := by
        simp only [eval_gate, interpretation] at hA; cases onAlice <;> simp_all
      have hB0 : (args 0).eval interpretation (auxInput B fun c =>
        decide (c = rowValues g B)) = !(!onAlice) := by
        simp only [eval_gate, interpretation] at hB; cases onAlice <;> simp_all
      exact ih 0 (!onAlice) hs0 hA0 hB0
    | and =>
      rcases hs with ⟨hs0, hs1⟩
      simp only [eval_gate, interpretation] at hA hB
      cases onAlice
      · simp only [Bool.and_eq_false_iff, Bool.not_false, Bool.and_eq_true] at hA hB
        dsimp only [auxProto]
        rw [Bool.cond_false]
        dsimp only [Protocol.run]
        have heval : (args 0).eval interpretation (auxInput A fun c =>
          decide (c ≠ rowValues g A)) = false ∨
            (args 1).eval interpretation (auxInput A fun c =>
              decide (c ≠ rowValues g A)) = false := hA
        cases h : (args 0).eval interpretation (auxInput A fun c => decide (c ≠ rowValues g A))
        · simp only [Bool.cond_false]; exact ih 0 false hs0 h hB.1
        · simp only [Bool.cond_true]
          have h1 : (args 1).eval interpretation (auxInput A fun c =>
            decide (c ≠ rowValues g A)) = false :=
            heval.elim (fun hh => Bool.noConfusion (h.symm.trans hh)) id
          exact ih 1 false hs1 h1 hB.2
      · simp only [Bool.and_eq_true, Bool.not_true, Bool.and_eq_false_iff] at hA hB
        dsimp only [auxProto]
        rw [Bool.cond_true]
        dsimp only [Protocol.run]
        cases h : (args 0).eval interpretation (auxInput B fun c => decide (c = rowValues g B))
        · simp only [Bool.cond_false]; exact ih 0 true hs0 hA.1 h
        · simp only [Bool.cond_true]
          have h1 : (args 1).eval interpretation (auxInput B fun c =>
            decide (c = rowValues g B)) = false :=
            hB.elim (fun hh => Bool.noConfusion (h.symm.trans hh)) id
          exact ih 1 true hs1 hA.2 h1
    | or =>
      rcases hs with ⟨hs0, hs1⟩
      simp only [eval_gate, interpretation] at hA hB
      cases onAlice
      · simp only [Bool.or_eq_false_iff, Bool.not_false, Bool.or_eq_true] at hA hB
        dsimp only [auxProto]
        rw [Bool.cond_false]
        dsimp only [Protocol.run]
        cases h : (args 0).eval interpretation (auxInput B fun c => decide (c = rowValues g B))
        · simp only [Bool.cond_false]
          have h1 : (args 1).eval interpretation (auxInput B fun c =>
            decide (c = rowValues g B)) = true :=
            hB.elim (fun hh => Bool.noConfusion (h.symm.trans hh)) id
          exact ih 1 false hs1 hA.2 h1
        · simp only [Bool.cond_true]; exact ih 0 false hs0 hA.1 h
      · simp only [Bool.or_eq_true, Bool.not_true, Bool.or_eq_false_iff] at hA hB
        dsimp only [auxProto]
        rw [Bool.cond_true]
        dsimp only [Protocol.run]
        cases h : (args 0).eval interpretation (auxInput A fun c => decide (c ≠ rowValues g A))
        · simp only [Bool.cond_false]
          have h1 : (args 1).eval interpretation (auxInput A fun c =>
            decide (c ≠ rowValues g A)) = true :=
            hA.elim (fun hh => Bool.noConfusion (h.symm.trans hh)) id
          exact ih 1 true hs1 h1 hB.2
        · simp only [Bool.cond_true]; exact ih 0 true hs0 h hB.1

/-- **Converse to Lemma 6.1.** Any formula `φ(Z, p)` whose auxiliary variables occur positively
and which evaluates to `p_{gᵐ(Z)}` on every `Z ∈ X` gives a protocol solving `composeKW g` on
`X × X` with depth at most `φ.depthWith binaryCost` (zero overhead). -/
theorem exists_protocol_of_auxPositive {g : BitString n → Bool} {X : Set (Fin m → BitString n)}
    {φ : Formula signature (m * n + 2 ^ m)} (hpos : AuxSigned (m := m) (n := n) φ true)
    (hφ : ∀ Z ∈ X, ∀ q : BitString m → Bool,
      φ.eval interpretation (auxInput Z q) = q (rowValues g Z)) :
    ∃ p : Protocol (Fin m → BitString n) (Fin m → BitString n) (Option (Fin m × Fin n)),
      p.Solves (composeKW g) X X ∧ p.depth ≤ φ.depthWith binaryCost := by
  refine ⟨auxProto g φ false, fun A hA B hB => ?_, depth_auxProto_le g φ false⟩
  refine solves_auxProto_aux g φ false (by simpa using hpos) ?_ ?_
  · rw [hφ A hA]; simp
  · rw [hφ B hB]; simp

/-- Communication complexity upper bound from an auxiliary-positive formula selector. -/
theorem ecomplexity_composeKW_le_of_auxPositive {g : BitString n → Bool}
    {X : Set (Fin m → BitString n)} {φ : Formula signature (m * n + 2 ^ m)}
    (hpos : AuxSigned (m := m) (n := n) φ true)
    (hφ : ∀ Z ∈ X, ∀ q : BitString m → Bool,
      φ.eval interpretation (auxInput Z q) = q (rowValues g Z)) :
    Protocol.ecomplexity (composeKW g) X X ≤ φ.depthWith binaryCost := by
  obtain ⟨p, hp, hpd⟩ := exists_protocol_of_auxPositive hpos hφ
  exact (Protocol.ecomplexity_le_depth hp).trans (by exact_mod_cast hpd)

/-! ### 2. Comparable and incomparable two-label codeword slices -/

private def compSliceEmbed (c₀ c₁ : BitString m) (x₀ x₁ x : BitString n) : Fin m → BitString n :=
  fun i => if c₀ i = c₁ i then (if c₀ i then x₁ else x₀) else x

private theorem rowValues_compSliceEmbed {g : BitString n → Bool} {c₀ c₁ : BitString m}
    (hcomp : ∀ i, c₀ i = true → c₁ i = true) {x₀ x₁ : BitString n}
    (hx₀ : g x₀ = false) (hx₁ : g x₁ = true) (x : BitString n) :
    rowValues g (compSliceEmbed c₀ c₁ x₀ x₁ x) = if g x then c₁ else c₀ := by
  funext i
  dsimp only [rowValues, compSliceEmbed]
  have h := hcomp i
  cases hc0 : c₀ i <;> cases hc1 : c₁ i <;> cases hgx : g x <;> simp_all

private def mapToKW (fallback : Fin n) (emb : BitString n → Fin m → BitString n) :
    Protocol (Fin m → BitString n) (Fin m → BitString n) (Option (Fin m × Fin n)) →
      KWProtocol (Fin n)
  | .output (some ij) => .output ij.snd
  | .output none => .output fallback
  | .alice s p₀ p₁ =>
    .alice (fun x => s (emb x)) (mapToKW fallback emb p₀) (mapToKW fallback emb p₁)
  | .bob s p₀ p₁ =>
    .bob (fun y => s (emb y)) (mapToKW fallback emb p₀) (mapToKW fallback emb p₁)

private theorem depth_mapToKW_le (fallback : Fin n) (emb : BitString n → Fin m → BitString n)
    (p : Protocol (Fin m → BitString n) (Fin m → BitString n) (Option (Fin m × Fin n))) :
    (mapToKW fallback emb p).depth ≤ p.depth := by
  induction p with
  | output a => cases a <;> simp [mapToKW]
  | alice _ _ _ ih₀ ih₁ =>
    simpa [mapToKW] using Nat.add_le_add_right (max_le_max ih₀ ih₁) 1
  | bob _ _ _ ih₀ ih₁ =>
    simpa [mapToKW] using Nat.add_le_add_right (max_le_max ih₀ ih₁) 1

private theorem run_mapToKW (fallback : Fin n) (emb : BitString n → Fin m → BitString n)
    (p : Protocol (Fin m → BitString n) (Fin m → BitString n) (Option (Fin m × Fin n)))
    (x y : BitString n) :
    (mapToKW fallback emb p).run x y =
      match p.run (emb x) (emb y) with
      | some ij => ij.snd
      | none => fallback := by
  induction p with
  | output a => cases a <;> rfl
  | alice s p₀ p₁ ih₀ ih₁ =>
    simp only [mapToKW, Protocol.run]
    cases s (emb x) <;> [exact ih₀; exact ih₁]
  | bob s p₀ p₁ ih₀ ih₁ =>
    simp only [mapToKW, Protocol.run]
    cases s (emb y) <;> [exact ih₀; exact ih₁]

/-- **Lossless comparable codeword slice.** If `c₀ < c₁` (componentwise `c₀ ≤ c₁` with `c₀ ≠ c₁`)
and `X` contains both complete label fibers `gᵐ = c₀` and `gᵐ = c₁`, then `D(g) ≤ CC(R_g(X))`
with zero depth loss (because `composeKW g` allows repeated rows). -/
theorem formulaDepth_le_ecomplexity_comparable_slice {g : BitString n → Bool}
    {X : Set (Fin m → BitString n)} {c₀ c₁ : BitString m} (hne : c₀ ≠ c₁)
    (hcomp : ∀ i, c₀ i = true → c₁ i = true)
    (hsub : {Z | rowValues g Z = c₀ ∨ rowValues g Z = c₁} ⊆ X)
    (h0 : ∃ x₀, g x₀ = false) (h1 : ∃ x₁, g x₁ = true) :
    (formulaDepth g : ℕ∞) ≤ Protocol.ecomplexity (composeKW g) X X := by
  obtain ⟨x₀, hx₀⟩ := h0
  obtain ⟨x₁, hx₁⟩ := h1
  have hne_x : x₀ ≠ x₁ := fun h => Bool.false_ne_true (hx₀.symm.trans (h ▸ hx₁))
  have hn_pos : 0 < n := by
    by_contra hle
    have hn0 : n = 0 := by omega
    subst hn0
    exact hne_x (funext fun j => Fin.elim0 j)
  let fallback : Fin n := ⟨0, hn_pos⟩
  let emb := compSliceEmbed c₀ c₁ x₀ x₁
  refine Protocol.le_ecomplexity_iff.2 fun p hp => ?_
  have hsol : (mapToKW fallback emb p).Solves DiffersAt
      {x | g x = true} {y | g y = false} := by
    intro x hx y hy
    have hrx : rowValues g (emb x) = c₁ := by
      rw [rowValues_compSliceEmbed hcomp hx₀ hx₁ x, hx]; rfl
    have hry : rowValues g (emb y) = c₀ := by
      rw [rowValues_compSliceEmbed hcomp hx₀ hx₁ y, hy]; rfl
    have hcompXY := hp (emb x) (hsub (Or.inr hrx)) (emb y) (hsub (Or.inl hry))
    rw [run_mapToKW]
    cases hrun : p.run (emb x) (emb y) with
    | none =>
      rw [hrun] at hcompXY
      have hrv : rowValues g (emb x) = rowValues g (emb y) := funext fun i => hcompXY i
      rw [hrx, hry] at hrv
      exact absurd hrv.symm hne
    | some ij =>
      rw [hrun] at hcompXY
      rcases ij with ⟨i, j⟩
      change emb x i j ≠ emb y i j at hcompXY
      change x j ≠ y j
      dsimp only [emb, compSliceEmbed] at hcompXY
      by_cases hci : c₀ i = c₁ i
      · simp only [hci, ↓reduceIte] at hcompXY
        exact absurd rfl hcompXY
      · simp only [hci, ↓reduceIte] at hcompXY
        exact hcompXY
  obtain ⟨F, hF, hFd⟩ := exists_formula_of_solves hsol
  exact_mod_cast (formulaDepth_le hF).trans (hFd.trans (depth_mapToKW_le fallback emb p))

private def pairSliceEmbed (c₀ c₁ : BitString m) (x₀ x₁ u v : BitString n) :
    Fin m → BitString n :=
  fun i => if c₀ i = c₁ i then (if c₀ i then x₁ else x₀)
    else if c₀ i = false then u else v

private theorem rowValues_pairSliceEmbed_01 {g : BitString n → Bool} {c₀ c₁ : BitString m}
    {x₀ x₁ u v : BitString n} (hx₀ : g x₀ = false) (hx₁ : g x₁ = true)
    (hu : g u = false) (hv : g v = true) :
    rowValues g (pairSliceEmbed c₀ c₁ x₀ x₁ u v) = c₀ := by
  funext i
  dsimp only [rowValues, pairSliceEmbed]
  cases hc0 : c₀ i <;> cases hc1 : c₁ i <;> simp [hx₀, hx₁, hu, hv]

private theorem rowValues_pairSliceEmbed_10 {g : BitString n → Bool} {c₀ c₁ : BitString m}
    {x₀ x₁ u v : BitString n} (hx₀ : g x₀ = false) (hx₁ : g x₁ = true)
    (hu : g u = true) (hv : g v = false) :
    rowValues g (pairSliceEmbed c₀ c₁ x₀ x₁ u v) = c₁ := by
  funext i
  dsimp only [rowValues, pairSliceEmbed]
  cases hc0 : c₀ i <;> cases hc1 : c₁ i <;> simp [hx₀, hx₁, hu, hv]

private noncomputable def twoBlockFormula (φ : Formula signature (m * n + 2 ^ m))
    (c₀ c₁ : BitString m) (x₀ x₁ : BitString n) : Formula signature (2 * n) :=
  φ.bind (Fin.addCases
    (fun a =>
      if c₀ (finProdFinEquiv.symm a).fst = c₁ (finProdFinEquiv.symm a).fst then
        .const (if c₀ (finProdFinEquiv.symm a).fst then x₁ (finProdFinEquiv.symm a).snd
          else x₀ (finProdFinEquiv.symm a).snd)
      else if c₀ (finProdFinEquiv.symm a).fst = false then
        .input (finProdFinEquiv (0, (finProdFinEquiv.symm a).snd))
      else .input (finProdFinEquiv (1, (finProdFinEquiv.symm a).snd)))
    (fun c => .const (decide ((equivFin m).symm c = c₁))))

private theorem depthWith_twoBlockFormula_le (φ : Formula signature (m * n + 2 ^ m))
    (c₀ c₁ : BitString m) (x₀ x₁ : BitString n) :
    (twoBlockFormula φ c₀ c₁ x₀ x₁).depthWith binaryCost ≤ φ.depthWith binaryCost := by
  refine (depthWith_bind_le (c := 0) (fun v => ?_) φ).trans (by simp)
  cases v using Fin.addCases with
  | left a =>
    simp only [Fin.addCases_left]
    split_ifs <;> simp
  | right c => simp

private def placePair (u v : BitString n) : BitString (2 * n) :=
  blocksEquiv.symm fun k : Fin 2 => if k = 0 then u else v

private theorem placePair_apply (u v : BitString n) (k : Fin 2) (j : Fin n) :
    placePair u v (finProdFinEquiv (k, j)) = if k = 0 then u j else v j := by
  have h := congrFun (congrFun (block_blocksEquiv_symm fun k : Fin 2 => if k = 0 then u else v) k) j
  change block (placePair u v) k j = _ at h
  rw [block_apply] at h
  fin_cases k <;> exact h

private theorem eval_twoBlockFormula (φ : Formula signature (m * n + 2 ^ m))
    (c₀ c₁ : BitString m) (x₀ x₁ u v : BitString n) :
    (twoBlockFormula φ c₀ c₁ x₀ x₁).eval interpretation (placePair u v) =
      φ.eval interpretation (auxInput (pairSliceEmbed c₀ c₁ x₀ x₁ u v) fun c =>
        decide (c = c₁)) := by
  rw [twoBlockFormula, eval_bind]
  congr 1
  funext v
  refine Fin.addCases (fun a => ?_) (fun c => ?_) v
  · obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective a
    simp only [Fin.addCases_left, Equiv.symm_apply_apply]
    change _ = auxInput _ _ (matrixVar i j)
    rw [auxInput_matrixVar]
    dsimp [pairSliceEmbed]
    split_ifs <;> simp [placePair_apply]
  · simp [auxInput]

private noncomputable def specializePairLeft (F : Formula signature (2 * n)) (w : BitString n) :
    Formula signature n :=
  F.bind fun p => if (finProdFinEquiv.symm p).fst = 0 then .input (finProdFinEquiv.symm p).snd
    else .const (w (finProdFinEquiv.symm p).snd)

private noncomputable def specializePairRight (F : Formula signature (2 * n)) (u : BitString n) :
    Formula signature n :=
  F.bind fun p => if (finProdFinEquiv.symm p).fst = 1 then .input (finProdFinEquiv.symm p).snd
    else .const (u (finProdFinEquiv.symm p).snd)

private theorem eval_specializePairLeft (F : Formula signature (2 * n)) (u w : BitString n) :
    (specializePairLeft F w).eval interpretation u = F.eval interpretation (placePair u w) := by
  rw [specializePairLeft, eval_bind]
  congr 1
  funext p
  obtain ⟨⟨k, j⟩, rfl⟩ := finProdFinEquiv.surjective p
  simp only [Equiv.symm_apply_apply]
  fin_cases k <;> simp [placePair_apply]

private theorem eval_specializePairRight (F : Formula signature (2 * n)) (u w : BitString n) :
    (specializePairRight F u).eval interpretation w = F.eval interpretation (placePair u w) := by
  rw [specializePairRight, eval_bind]
  congr 1
  funext p
  obtain ⟨⟨k, j⟩, rfl⟩ := finProdFinEquiv.surjective p
  simp only [Equiv.symm_apply_apply]
  fin_cases k <;> simp [placePair_apply]

private theorem depthWith_specializePairLeft_le (F : Formula signature (2 * n)) (w : BitString n) :
    (specializePairLeft F w).depthWith binaryCost ≤ F.depthWith binaryCost :=
  (depthWith_bind_le (c := 0) (fun p => by split_ifs <;> simp) F).trans (by simp)

private theorem depthWith_specializePairRight_le (F : Formula signature (2 * n)) (u : BitString n) :
    (specializePairRight F u).depthWith binaryCost ≤ F.depthWith binaryCost :=
  (depthWith_bind_le (c := 0) (fun p => by split_ifs <;> simp) F).trans (by simp)

/-- **Constructive incomparable two-label slice bound.** For *any* pair of distinct label
vectors `c₀ ≠ c₁`, if `X` contains both complete label fibers `gᵐ = c₀` and `gᵐ = c₁`, then
`D(g) ≤ CC(R_g(X)) + ⌈log₂ n⌉`. Grouping rows by orientation turns the protocol into a formula
`F(u, v)` equal to `false` on `F₀ × F₁` and `true` on `F₁ × F₀`, and applying the halving cover
to `F` on `F₀ × F₀` avoids any equality gadget. -/
theorem formulaDepth_le_ecomplexity_incomparable_slice {g : BitString n → Bool}
    {X : Set (Fin m → BitString n)} {c₀ c₁ : BitString m} (hne : c₀ ≠ c₁)
    (hsub : {Z | rowValues g Z = c₀ ∨ rowValues g Z = c₁} ⊆ X)
    (h0 : ∃ x₀, g x₀ = false) (h1 : ∃ x₁, g x₁ = true) :
    (formulaDepth g : ℕ∞) ≤ Protocol.ecomplexity (composeKW g) X X + Nat.clog 2 n := by
  classical
  by_cases hex : ∃ p : Protocol (Fin m → BitString n) (Fin m → BitString n) (Option (Fin m × Fin
  n)),
      p.Solves (composeKW g) X X
  · obtain ⟨p, hp, hpd⟩ := Protocol.exists_solves_depth_eq_ecomplexity hex
    obtain ⟨x₀, hx₀⟩ := h0
    obtain ⟨x₁, hx₁⟩ := h1
    obtain ⟨φ, hφd, -, hφ⟩ := exists_auxFormula hp
    let F := twoBlockFormula φ c₀ c₁ x₀ x₁
    have hFd : F.depthWith binaryCost ≤ p.depth := (depthWith_twoBlockFormula_le ..).trans hφd
    have hF01 : ∀ u v, g u = false → g v = true →
        F.eval interpretation (placePair u v) = false := fun u v hu hv => by
      rw [eval_twoBlockFormula, hφ _ (hsub (Or.inl (rowValues_pairSliceEmbed_01 hx₀ hx₁ hu hv))),
        rowValues_pairSliceEmbed_01 hx₀ hx₁ hu hv]
      exact decide_eq_false hne
    have hF10 : ∀ u v, g u = true → g v = false →
        F.eval interpretation (placePair u v) = true := fun u v hu hv => by
      rw [eval_twoBlockFormula, hφ _ (hsub (Or.inr (rowValues_pairSliceEmbed_10 hx₀ hx₁ hu hv))),
        rowValues_pairSliceEmbed_10 hx₀ hx₁ hu hv]
      simp
    set F0 : Finset (BitString n) := Finset.univ.filter fun x => g x = false
    have hF0_card : F0.card + 1 ≤ 2 ^ n := by
      have hdisj : Disjoint F0 ({x₁} : Finset (BitString n)) := by
        simp only [Finset.disjoint_singleton_right, F0, Finset.mem_filter, Finset.mem_univ,
        true_and]
        rw [hx₁]; decide
      calc F0.card + 1 = (F0 ∪ {x₁}).card := (Finset.card_union_of_disjoint hdisj).symm
        _ ≤ (Finset.univ : Finset (BitString n)).card := Finset.card_le_univ _
        _ = 2 ^ n := by simp
    have hnat : formulaDepth g ≤ p.depth + Nat.clog 2 n := by
      rcases Finset.exists_cover_zero_or_one
          (fun u v => F.eval interpretation (placePair u v)) F0 F0 with
        ⟨cs, hcs, hlen, hcov⟩ | ⟨rs, hrs, hlen, hcov⟩
      · let G := Formula.andList (cs.map (specializePairLeft F))
        have hGc : G.Computes interpretation g := by
          intro x
          dsimp only [G]
          rw [eval_andList, List.all_map]
          cases hx : g x
          · obtain ⟨w, hw, hMw⟩ := hcov x (Finset.mem_filter.2 ⟨Finset.mem_univ _, hx⟩)
            rw [Bool.eq_false_iff, ne_eq, List.all_eq_true]
            intro h
            have := h w hw
            simp only [Function.comp_def, eval_specializePairLeft] at this
            exact Bool.false_ne_true (hMw.symm.trans this)
          · rw [List.all_eq_true]
            intro w hw
            simp only [Function.comp_def, eval_specializePairLeft]
            exact hF10 x w hx (Finset.mem_filter.1 (hcs w hw)).2
        have hcs_le : cs.length ≤ n := hlen.trans (Nat.clog_le_of_le_pow hF0_card)
        have hGd : G.depthWith binaryCost ≤ F.depthWith binaryCost + Nat.clog 2 n := by
          refine (depthWith_binaryCost_andList_le (d := F.depthWith binaryCost) fun H hH =>
            ?_).trans ?_
          · rcases List.mem_map.1 hH with ⟨w, -, rfl⟩
            exact depthWith_specializePairLeft_le F w
          · rw [List.length_map]
            exact Nat.add_le_add_left (Nat.clog_mono_right 2 hcs_le) _
        exact (formulaDepth_le hGc).trans (hGd.trans (Nat.add_le_add_right hFd _))
      · let G := (Formula.orList (rs.map (specializePairRight F))).not
        have hGc : G.Computes interpretation g := by
          intro y
          dsimp only [G]
          rw [eval_not, eval_orList, List.any_map]
          cases hy : g y
          · obtain ⟨u, hu, hMu⟩ := hcov y (Finset.mem_filter.2 ⟨Finset.mem_univ _, hy⟩)
            have htrue : (rs.any ((fun F =>
              F.eval interpretation y) ∘ specializePairRight F)) = true :=
              List.any_eq_true.2 ⟨u, hu, by simp [eval_specializePairRight, hMu]⟩
            rw [htrue]; rfl
          · have hfalse : (rs.any ((fun F =>
            F.eval interpretation y) ∘ specializePairRight F)) = false := by
              rw [Bool.eq_false_iff, ne_eq, List.any_eq_true]
              rintro ⟨u, hu, hMu⟩
              simp only [Function.comp_def, eval_specializePairRight] at hMu
              exact Bool.false_ne_true ((hF01 u y (Finset.mem_filter.1 (hrs u hu)).2
                hy).symm.trans hMu)
            rw [hfalse]; rfl
        have hrs_le : rs.length ≤ n := hlen.trans (Nat.clog_le_of_le_pow hF0_card)
        have hGd : G.depthWith binaryCost ≤ F.depthWith binaryCost + Nat.clog 2 n := by
          dsimp only [G]
          rw [depthWith_not, binaryCost_not, add_zero]
          refine (depthWith_binaryCost_orList_le (d := F.depthWith binaryCost) fun H hH =>
            ?_).trans ?_
          · rcases List.mem_map.1 hH with ⟨u, -, rfl⟩
            exact depthWith_specializePairRight_le F u
          · rw [List.length_map]
            exact Nat.add_le_add_left (Nat.clog_mono_right 2 hrs_le) _
        exact (formulaDepth_le hGc).trans (hGd.trans (Nat.add_le_add_right hFd _))
    rw [← hpd]
    exact_mod_cast hnat
  · have htop : Protocol.ecomplexity (composeKW g) X X = ⊤ := by
      by_contra hne_top
      exact hex (Protocol.ecomplexity_ne_top_iff.1 hne_top)
    rw [htop]
    simp

/-! ### 3. Pointwise row-fiber bound and single-row conditioning -/

/-- A nonempty core `S ⊆ {0, 1}ⁿ` is `(t, α)`-hard for `g` when every De Morgan formula of
`binaryCost` depth at most `t` agrees with `g` on at most `(1/2 + α) |S|` points of `S`. -/
@[expose] def HardSet (g : BitString n → Bool) (S : Finset (BitString n))
    (t : ℕ) (α : ℝ) : Prop :=
  S.Nonempty ∧ ∀ h : Formula signature n, h.depthWith binaryCost ≤ t →
    ((S.filter fun x => h.eval interpretation x = g x).card : ℝ) ≤ (1 / 2 + α) * S.card

/-- **Pointwise row-fiber bound.** Under `(d, α)`-hardness on `S`, if `R_g(X)` has a protocol of
depth at most `d`, then every single-row fiber `{x ∈ S | Z[i ← x] ∈ X}` has size at most
`(1/2 + α) |S|`. -/
theorem card_rowFiber_le_of_hard {g : BitString n → Bool} {S : Finset (BitString n)}
    {X : Set (Fin m → BitString n)} [DecidablePred (· ∈ X)] {d : ℕ} {α : ℝ} (hhard : HardSet g S d
    α)
    {p : Protocol (Fin m → BitString n) (Fin m → BitString n) (Option (Fin m × Fin n))}
    (hp : p.Solves (composeKW g) X X) (hpd : p.depth ≤ d)
    (Z : Fin m → BitString n) (i : Fin m) :
    ((S.filter fun x => Function.update Z i x ∈ X).card : ℝ) ≤ (1 / 2 + α) * S.card := by
  classical
  obtain ⟨φ, hφd, -, hφ⟩ := exists_auxFormula hp
  let q : BitString m → Bool := fun c => c i
  let h : Formula signature n := φ.bind fun v => Fin.addCases
    (fun a => if (finProdFinEquiv.symm a).fst = i then .input (finProdFinEquiv.symm a).snd
      else .const (Z (finProdFinEquiv.symm a).fst (finProdFinEquiv.symm a).snd))
    (fun c => .const (q ((equivFin m).symm c))) v
  have hhd : h.depthWith binaryCost ≤ d :=
    ((depthWith_bind_le (c := 0) (fun v => by
      refine Fin.addCases (fun a => ?_) (fun c => ?_) v
      · simp only [Fin.addCases_left]
        split_ifs <;> simp
      · simp) φ).trans (by simp)).trans (hφd.trans hpd)
  have heval (x : BitString n) :
      h.eval interpretation x = φ.eval interpretation (auxInput (Function.update Z i x) q) := by
    rw [eval_bind]
    congr 1
    funext v
    refine Fin.addCases (fun a => ?_) (fun c => ?_) v
    · obtain ⟨⟨k, j⟩, rfl⟩ := finProdFinEquiv.surjective a
      simp only [Fin.addCases_left, Equiv.symm_apply_apply]
      change _ = auxInput _ q (matrixVar k j)
      rw [auxInput_matrixVar]
      by_cases hk : k = i
      · subst hk; simp
      · simp [hk]
    · simp [auxInput]
  have hsub : (S.filter fun x => Function.update Z i x ∈ X) ⊆
      S.filter fun x => h.eval interpretation x = g x := by
    intro x hx
    rcases Finset.mem_filter.1 hx with ⟨hxS, hxX⟩
    refine Finset.mem_filter.2 ⟨hxS, ?_⟩
    rw [heval, hφ _ hxX]
    simp [q, rowValues]
  exact (Nat.cast_le.2 (Finset.card_le_card hsub)).trans (hhard.2 h hhd)

private theorem card_filter_g_bounds {g : BitString n → Bool} {S : Finset (BitString n)}
    {t : ℕ} {α : ℝ} (hhard : HardSet g S t α) {A : Formula signature n}
    (hAd : A.depthWith binaryCost ≤ t) (b : Bool) :
    ((S.filter fun x => A.eval interpretation x = true).card : ℝ) / 2 - α * S.card ≤
      ((S.filter fun x => A.eval interpretation x = true ∧ g x = b).card : ℝ) ∧
    ((S.filter fun x => A.eval interpretation x = true ∧ g x = b).card : ℝ) ≤
      ((S.filter fun x => A.eval interpretation x = true).card : ℝ) / 2 + α * S.card := by
  let SA := S.filter fun x => A.eval interpretation x = true
  let SC := S.filter fun x => !(A.eval interpretation x = true)
  have hsplit_S : SA.card + SC.card = S.card := by
    simpa [SA, SC] using Finset.card_filter_add_card_filter_not
      (s := S) (p := fun x => A.eval interpretation x = true)
  have h_upper (b' : Bool) :
      ((SA.filter fun x => g x = b').card : ℝ) ≤ (SA.card : ℝ) / 2 + α * S.card := by
    let F : Formula signature n := if b' then A else A.not
    have hFd : F.depthWith binaryCost ≤ t := by cases b' <;> simp [F, hAd]
    have hF_agree : (S.filter fun x => F.eval interpretation x = g x).card =
        (SA.filter fun x => g x = b').card + (SC.filter fun x => g x = !b').card := by
      rw [← Finset.card_filter_add_card_filter_not
        (s := S.filter fun x => F.eval interpretation x = g x)
        (p := fun x => A.eval interpretation x = true)]
      congr 1
      · congr 1; ext x; cases b' <;> cases hA : A.eval interpretation x <;> cases hg : g x <;>
          simp [SA, F, hA, hg]
      · congr 1; ext x; cases b' <;> cases hA : A.eval interpretation x <;> cases hg : g x <;>
          simp [SC, F, hA, hg]
    have hc_agree : (S.filter fun x =>
      (Formula.const b' : Formula signature n).eval interpretation x = g x).card =
        (SA.filter fun x => g x = b').card + (SC.filter fun x => g x = b').card := by
      rw [← Finset.card_filter_add_card_filter_not
        (s := S.filter fun x =>
          (Formula.const b' : Formula signature n).eval interpretation x = g x)
        (p := fun x => A.eval interpretation x = true)]
      congr 1
      · congr 1; ext x; cases hA : A.eval interpretation x <;> cases hg : g x <;> cases b' <;>
          simp [SA, hA, hg]
      · congr 1; ext x; cases hA : A.eval interpretation x <;> cases hg : g x <;> cases b' <;>
          simp [SC, hA, hg]
    have hC_split : (SC.filter fun x => g x = !b').card + (SC.filter fun x =>
      g x = b').card = SC.card := by
      have hsub : SC.filter (fun x => ¬(g x = !b')) = SC.filter (fun x => g x = b') := by
        ext x; cases g x <;> cases b' <;> simp
      rw [← hsub]
      exact Finset.card_filter_add_card_filter_not (s := SC) (p := fun x => g x = !b')
    have h1 : ((S.filter fun x => F.eval interpretation x = g x).card : ℝ) ≤ (1 / 2 + α) * S.card :=
      hhard.2 F hFd
    have h2 : ((S.filter fun x =>
      (Formula.const b' : Formula signature n).eval interpretation x = g x).card : ℝ) ≤
        (1 / 2 + α) * S.card :=
      hhard.2 (.const b') (by simp)
    rw [hF_agree, Nat.cast_add] at h1
    rw [hc_agree, Nat.cast_add] at h2
    have hSA_SC : (SA.card : ℝ) + SC.card = S.card := by exact_mod_cast hsplit_S
    have hC' : ((SC.filter fun x => g x = !b').card : ℝ) + ((SC.filter fun x =>
      g x = b').card : ℝ) =
        SC.card := by exact_mod_cast hC_split
    linarith
  have hA_split : (SA.filter fun x => g x = b).card + (SA.filter fun x =>
    g x = !b).card = SA.card := by
    have hsub : SA.filter (fun x => ¬(g x = b)) = SA.filter (fun x => g x = !b) := by
      ext x; cases g x <;> cases b <;> simp
    rw [← hsub]
    exact Finset.card_filter_add_card_filter_not (s := SA) (p := fun x => g x = b)
  have hA' : ((SA.filter fun x => g x = b).card : ℝ) + ((SA.filter fun x => g x = !b).card : ℝ) =
      SA.card := by exact_mod_cast hA_split
  have h_eq : (S.filter fun x => A.eval interpretation x = true ∧ g x = b) =
      SA.filter fun x => g x = b := by
    ext x; simp [SA, Finset.mem_filter, and_assoc]
  rw [h_eq]
  exact ⟨by linarith [h_upper (!b)], h_upper b⟩

private theorem abs_cond_sub_le {g : BitString n → Bool} {S : Finset (BitString n)}
    {t : ℕ} (ht : 1 ≤ t) {α : ℝ} (hhard : HardSet g S t α)
    {B H : Formula signature n} (hBd : B.depthWith binaryCost ≤ t - 1)
    (hHd : H.depthWith binaryCost ≤ t - 1)
    (hβ : 2 * α < ((S.filter fun x => B.eval interpretation x = true).card : ℝ) / S.card)
    (b : Bool) :
    let SB := S.filter fun x => B.eval interpretation x = true
    let SBg := SB.filter fun x => g x = b
    let SE := SB.filter fun x => H.eval interpretation x = true
    let SEg := SE.filter fun x => g x = b
    let β := (SB.card : ℝ) / S.card
    |((SEg.card : ℝ) / SBg.card) - ((SE.card : ℝ) / SB.card)| ≤ α / (β / 2 - α) := by
  intro SB SBg SE SEg β
  have hSpos : (0 : ℝ) < S.card := Nat.cast_pos.2 hhard.1.card_pos
  have hα_nonneg : 0 ≤ α := by
    have ht0 := hhard.2 (.const false) (by simp)
    have ht1 := hhard.2 (.const true) (by simp)
    have hsum : (S.filter fun x =>
      (Formula.const false : Formula signature n).eval interpretation x = g x).card +
        (S.filter fun x =>
          (Formula.const true : Formula signature n).eval interpretation x = g x).card = S.card :=
            by
      have := Finset.card_filter_add_card_filter_not (s := S) (p := fun x => g x = false)
      have h0 : (S.filter fun x =>
        (Formula.const false : Formula signature n).eval interpretation x = g x) =
          S.filter fun x => g x = false := by ext x; cases g x <;> simp
      have h1 : (S.filter fun x =>
        (Formula.const true : Formula signature n).eval interpretation x = g x) =
          S.filter fun x => ¬(g x = false) := by ext x; cases g x <;> simp
      rw [h0, h1]
      exact this
    have hsumR : ((S.filter fun x =>
      (Formula.const false : Formula signature n).eval interpretation x = g x).card : ℝ) +
        ((S.filter fun x =>
          (Formula.const true : Formula signature n).eval interpretation x = g x).card : ℝ) =
            S.card := by
      exact_mod_cast hsum
    nlinarith
  have hBpos : (0 : ℝ) < SB.card := by
    by_contra hle
    have h0 : (SB.card : ℝ) = 0 := le_antisymm (not_lt.1 hle) (Nat.cast_nonneg _)
    have hβ0 : β = 0 := by dsimp [β]; rw [h0, zero_div]
    change 2 * α < β at hβ
    linarith
  have hEd : (B.and H).depthWith binaryCost ≤ t := by
    simp only [depthWith_and, binaryCost_and]; omega
  have hBnotEd : (B.and H.not).depthWith binaryCost ≤ t := by
    simp only [depthWith_and, depthWith_not, binaryCost_and, binaryCost_not, add_zero]; omega
  have hB_b := card_filter_g_bounds hhard (hBd.trans (Nat.sub_le t 1)) b
  have hE_b := card_filter_g_bounds hhard hEd b
  have hBE_b := card_filter_g_bounds hhard hBnotEd b
  have hE_eq : S.filter (fun x => (B.and H).eval interpretation x = true) = SE := by
    ext x; simp [SE, SB, Finset.mem_filter, and_assoc]
  have hBE_eq : S.filter (fun x => (B.and H.not).eval interpretation x = true) =
      SB.filter (fun x => !(H.eval interpretation x = true)) := by
    ext x; simp [SB, Finset.mem_filter, and_assoc]
  have hEg_eq : S.filter (fun x => (B.and H).eval interpretation x = true ∧ g x = b) = SEg := by
    ext x; simp [SEg, SE, SB, Finset.mem_filter, and_assoc]
  have hBEg_eq : S.filter (fun x => (B.and H.not).eval interpretation x = true ∧ g x = b) =
      (SB.filter fun x => !(H.eval interpretation x = true)).filter (fun x => g x = b) := by
    ext x; simp [SB, Finset.mem_filter, and_assoc]
  have hBg_eq : S.filter (fun x => B.eval interpretation x = true ∧ g x = b) = SBg := by
    ext x; simp [SBg, SB, Finset.mem_filter, and_assoc]
  rw [hE_eq, hEg_eq] at hE_b
  rw [hBE_eq, hBEg_eq] at hBE_b
  rw [hBg_eq] at hB_b
  set SBE := SB.filter fun x => !(H.eval interpretation x = true)
  set SBEg := SBE.filter fun x => g x = b
  set p : ℝ := (SE.card : ℝ) / SB.card
  have hp0 : 0 ≤ p := div_nonneg (Nat.cast_nonneg _) hBpos.le
  have hSE_le : SE.card ≤ SB.card := Finset.card_le_card (Finset.filter_subset _ _)
  have hp1 : p ≤ 1 := (div_le_one hBpos).2 (Nat.cast_le.2 hSE_le)
  have hsplitE : (SE.card : ℝ) + SBE.card = SB.card := by
    exact_mod_cast Finset.card_filter_add_card_filter_not (s := SB)
      (p := fun x => H.eval interpretation x = true)
  have hsplitEg : (SEg.card : ℝ) + SBEg.card = SBg.card := by
    have := Finset.card_filter_add_card_filter_not (s := SBg)
      (p := fun x => H.eval interpretation x = true)
    have hL : SBg.filter (fun x => H.eval interpretation x = true) = SEg := by
      ext x; simp [SBg, SEg, SE, Finset.mem_filter]; tauto
    have hR : SBg.filter (fun x => ¬(H.eval interpretation x = true)) = SBEg := by
      ext x; simp [SBg, SBEg, SBE, Finset.mem_filter]; tauto
    rw [hL, hR] at this
    exact_mod_cast this
  have hpSE : p * SB.card = SE.card := div_mul_cancel₀ _ hBpos.ne'
  have hpSBE : (1 - p) * SB.card = SBE.card := by linarith
  have hid : (SEg.card : ℝ) - p * SBg.card = (1 - p) * SEg.card - p * SBEg.card := by
    rw [← hsplitEg]; ring
  have halg : (1 - p) * ((SE.card : ℝ) / 2) - p * ((SBE.card : ℝ) / 2) = 0 := by
    rw [← hpSE, ← hpSBE]; ring
  have h1p : (1 - p) * (α * S.card) + p * (α * S.card) = α * S.card := by ring
  have hnum_upper : (SEg.card : ℝ) - p * SBg.card ≤ α * S.card := by
    have hA : (1 - p) * (SEg.card : ℝ) ≤ (1 - p) * ((SE.card : ℝ) / 2 + α * S.card) :=
      mul_le_mul_of_nonneg_left hE_b.2 (by linarith)
    have hB : p * ((SBE.card : ℝ) / 2 - α * S.card) ≤ p * SBEg.card :=
      mul_le_mul_of_nonneg_left hBE_b.1 hp0
    have h1 : (1 - p) * ((SE.card : ℝ) / 2 + α * S.card) =
      (1 - p) * ((SE.card : ℝ) / 2) + (1 - p) * (α * S.card) := by ring
    have h2 : p * ((SBE.card : ℝ) / 2 - α * S.card) =
      p * ((SBE.card : ℝ) / 2) - p * (α * S.card) := by ring
    rw [h1] at hA
    rw [h2] at hB
    linarith
  have hnum_lower : -(α * S.card) ≤ (SEg.card : ℝ) - p * SBg.card := by
    have hA : (1 - p) * ((SE.card : ℝ) / 2 - α * S.card) ≤ (1 - p) * SEg.card :=
      mul_le_mul_of_nonneg_left hE_b.1 (by linarith)
    have hB : p * (SBEg.card : ℝ) ≤ p * ((SBE.card : ℝ) / 2 + α * S.card) :=
      mul_le_mul_of_nonneg_left hBE_b.2 hp0
    have h1 : (1 - p) * ((SE.card : ℝ) / 2 - α * S.card) =
      (1 - p) * ((SE.card : ℝ) / 2) - (1 - p) * (α * S.card) := by ring
    have h2 : p * ((SBE.card : ℝ) / 2 + α * S.card) =
      p * ((SBE.card : ℝ) / 2) + p * (α * S.card) := by ring
    rw [h1] at hA
    rw [h2] at hB
    linarith
  have hden_lb : (β / 2 - α) * S.card ≤ SBg.card := by
    have hβS : β * S.card = SB.card := div_mul_cancel₀ _ hSpos.ne'
    linarith [hB_b.1]
  have hden_pos : (0 : ℝ) < β / 2 - α := by linarith
  have hSBg_pos : (0 : ℝ) < SBg.card := by
    have : 0 < (β / 2 - α) * S.card := mul_pos hden_pos hSpos
    linarith
  have hrew1 : (SEg.card : ℝ) / SBg.card - p = ((SEg.card : ℝ) - p * SBg.card) / SBg.card := by
    field_simp
  have hrew2 : p - (SEg.card : ℝ) / SBg.card = (p * SBg.card - SEg.card) / SBg.card := by
    field_simp
  rw [abs_le]
  refine ⟨?_, ?_⟩
  · have h : p - (SEg.card : ℝ) / SBg.card ≤ α / (β / 2 - α) := by
      rw [hrew2, div_le_div_iff₀ hSBg_pos hden_pos]
      nlinarith
    linarith
  · rw [hrew1, div_le_div_iff₀ hSBg_pos hden_pos]
    nlinarith

/-! ### 4. Fixed-leaf high-density cell bound -/

private theorem prod_le_prod_of_nonneg {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hga : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
    have ih' := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
    have hs0 : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
    exact mul_le_mul hga ih' hs0 (hfa.trans hga)

/-- The box cell inside `S^m` matching row formulas `B` and output vector `c`. -/
@[expose] noncomputable def boxSet (S : Finset (BitString n)) (B : Fin m → Formula signature n)
    (g : BitString n → Bool) (c : BitString m) : Finset (Fin m → BitString n) :=
  Fintype.piFinset fun i => (S.filter fun x => (B i).eval interpretation x = true).filter fun x =>
    g x = c i

private theorem card_boxSet (S : Finset (BitString n)) (B : Fin m → Formula signature n)
    (g : BitString n → Bool) (c : BitString m) :
    (boxSet S B g c).card =
      ∏ i : Fin m, ((S.filter fun x => (B i).eval interpretation x = true).filter fun x =>
        g x = c i).card :=
  Fintype.card_piFinset _

private theorem hybrid_boxSet_uniqueness {g : BitString n → Bool} {S : Finset (BitString n)}
    {t : ℕ} (ht : 1 ≤ t) (hm : 1 ≤ m) {α : ℝ} (hα : 0 < α) (hhard : HardSet g S t α)
    {B : Fin m → Formula signature n} (hBd : ∀ i, (B i).depthWith binaryCost ≤ t - 1)
    {X : Set (Fin m → BitString n)} [DecidablePred (· ∈ X)]
    {p : Protocol (Fin m → BitString n) (Fin m → BitString n) (Option (Fin m × Fin n))}
    (hp : p.Solves (composeKW g) X X) (hpd : p.depth ≤ t - 1)
    {c₀ c₁ : BitString m}
    (hc₀_ne : (boxSet S B g c₀).Nonempty)
    (_hc₁_ne : (boxSet S B g c₁).Nonempty)
    (hc₀_heavy : (3 / 5 : ℝ) * (boxSet S B g c₀).card ≤ ((boxSet S B g c₀).filter fun Z =>
      Z ∈ X).card)
    (hc₁_heavy : (3 / 5 : ℝ) * (boxSet S B g c₁).card ≤ ((boxSet S B g c₁).filter fun Z =>
      Z ∈ X).card)
    (hsmall : ∀ i : Fin m,
      ((S.filter fun x => (B i).eval interpretation x = true).card : ℝ) / S.card < 32 * m * α →
        c₀ i = c₁ i) :
    c₀ = c₁ := by
  by_contra hne
  obtain ⟨φ, hφd, -, hφ⟩ := exists_auxFormula hp
  have hSpos : (0 : ℝ) < S.card := Nat.cast_pos.2 hhard.1.card_pos
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  let q : BitString m → Bool := fun c => decide (c = c₀)
  let ψ : (Fin m → BitString n) → Bool := fun Z => φ.eval interpretation (auxInput Z q)
  let hyb : ℕ → BitString m := fun r i => if (i : ℕ) < r then c₁ i else c₀ i
  have hhyb0 : hyb 0 = c₀ := funext fun i => by simp [hyb]
  have hhybm : hyb m = c₁ := funext fun i => by simp [hyb, i.isLt]
  let RowSet (i : Fin m) := S.filter fun x => (B i).eval interpretation x = true
  let RowPart (i : Fin m) (b : Bool) := (RowSet i).filter fun x => g x = b
  have hrow_ne (r : ℕ) (i : Fin m) : (RowPart i (hyb r i)).Nonempty := by
    by_cases hci : c₀ i = c₁ i
    · have hmem : hyb r i = c₀ i := by
        dsimp [hyb]; split_ifs <;> [exact hci.symm; rfl]
      rw [hmem]
      obtain ⟨Z, hZ⟩ := hc₀_ne
      exact ⟨Z i, Fintype.mem_piFinset.1 hZ i⟩
    · have hβ : 32 * m * α ≤ ((RowSet i).card : ℝ) / S.card := by
        by_contra hlt
        exact hci (hsmall i (lt_of_not_ge hlt))
      have hb := card_filter_g_bounds hhard ((hBd i).trans (Nat.sub_le t 1)) (hyb r i)
      have hpos : (0 : ℝ) < (RowPart i (hyb r i)).card := by
        have hβS : 32 * m * α * S.card ≤ (RowSet i).card := (le_div_iff₀ hSpos).1 hβ
        have h32 : α * S.card < (32 * m * α * S.card) / 2 := by nlinarith
        have heq : (S.filter fun x => (B i).eval interpretation x = true ∧ g x = hyb r i) =
            RowPart i (hyb r i) := by
          ext x; simp [RowPart, RowSet, Finset.mem_filter, and_assoc]
        rw [heq] at hb
        linarith [hb.1]
      exact Finset.card_pos.1 (Nat.cast_pos.1 hpos)
  have hbox_pos (r : ℕ) : (0 : ℝ) < (boxSet S B g (hyb r)).card := by
    rw [card_boxSet, Nat.cast_prod]
    exact Finset.prod_pos fun i _ => Nat.cast_pos.2 (hrow_ne r i).card_pos
  let prob (r : ℕ) : ℝ :=
    (((boxSet S B g (hyb r)).filter fun Z => ψ Z = true).card : ℝ) / (boxSet S B g (hyb r)).card
  have hprob0 : (3 / 5 : ℝ) ≤ prob 0 := by
    have hsub : (boxSet S B g c₀).filter (fun Z => Z ∈ X) ⊆
        (boxSet S B g (hyb 0)).filter (fun Z => ψ Z = true) := by
      intro Z hZ
      rcases Finset.mem_filter.1 hZ with ⟨hZb, hZX⟩
      refine Finset.mem_filter.2 ⟨hhyb0 ▸ hZb, ?_⟩
      have hrv : rowValues g Z = c₀ := funext fun i =>
        (Finset.mem_filter.1 (Fintype.mem_piFinset.1 hZb i)).2
      simp [ψ, hφ Z hZX, q, hrv]
    have hle : (((boxSet S B g c₀).filter fun Z => Z ∈ X).card : ℝ) ≤
        ((boxSet S B g (hyb 0)).filter fun Z =>
          ψ Z = true).card := Nat.cast_le.2 (Finset.card_le_card hsub)
    rw [hhyb0] at hle
    dsimp [prob]
    rw [hhyb0, le_div_iff₀ (hhyb0 ▸ hbox_pos 0)]
    linarith [hc₀_heavy, hle]
  have hprobm : prob m ≤ 2 / 5 := by
    have hdisj : Disjoint ((boxSet S B g (hyb m)).filter fun Z => ψ Z = true)
        ((boxSet S B g c₁).filter fun Z => Z ∈ X) := by
      rw [Finset.disjoint_left]
      intro Z hZ1 hZ2
      rcases Finset.mem_filter.1 hZ2 with ⟨hZb, hZX⟩
      have hψ := (Finset.mem_filter.1 hZ1).2
      have hrv : rowValues g Z = c₁ := funext fun i =>
        (Finset.mem_filter.1 (Fintype.mem_piFinset.1 hZb i)).2
      simp only [ψ, hφ Z hZX, q, hrv, decide_eq_true_eq] at hψ
      exact hne hψ.symm
    have hsum_le : ((boxSet S B g (hyb m)).filter fun Z => ψ Z = true).card +
        ((boxSet S B g c₁).filter fun Z => Z ∈ X).card ≤ (boxSet S B g c₁).card := by
      rw [← Finset.card_union_of_disjoint hdisj]
      refine Finset.card_le_card (Finset.union_subset ?_ (Finset.filter_subset _ _))
      rw [hhybm]
      exact Finset.filter_subset _ _
    have hsumR : (((boxSet S B g (hyb m)).filter fun Z => ψ Z = true).card : ℝ) +
        (((boxSet S B g c₁).filter fun Z => Z ∈ X).card : ℝ) ≤ (boxSet S B g c₁).card := by
      exact_mod_cast hsum_le
    rw [hhybm] at hsumR
    dsimp [prob]
    have hc1_pos : (0 : ℝ) < (boxSet S B g c₁).card := hhybm ▸ hbox_pos m
    rw [hhybm, div_le_iff₀ hc1_pos]
    linarith [hc₁_heavy, hsumR]
  have hstep (r : ℕ) (hr : r < m) : prob r - prob (r + 1) ≤ 2 / (16 * m - 1 : ℝ) := by
    let i : Fin m := ⟨r, hr⟩
    by_cases hci : c₀ i = c₁ i
    · have heq : hyb (r + 1) = hyb r := funext fun j => by
        dsimp [hyb]
        by_cases h1 : (j : ℕ) < r + 1 <;> by_cases h2 : (j : ℕ) < r
        · simp [h1, h2]
        · have : j = i := Fin.ext (by dsimp [i]; omega)
          subst this; simp [h1, h2, hci]
        · exfalso; omega
        · simp [h1, h2]
      dsimp [prob]
      rw [heq, sub_self]
      have hden0 : (0 : ℝ) < 16 * m - 1 := by linarith
      positivity
    · have hβ : 32 * m * α ≤ ((RowSet i).card : ℝ) / S.card := by
        by_contra hlt
        exact hci (hsmall i (lt_of_not_ge hlt))
      have hβ_gt : 2 * α < ((RowSet i).card : ℝ) / S.card := by nlinarith
      let BoxRest : Finset ({j : Fin m // j ≠ i} → BitString n) :=
        Fintype.piFinset fun j => RowPart j.val (hyb r j.val)
      let combine (x : BitString n) (y : {j : Fin m // j ≠ i} → BitString n) : Fin m →
        BitString n :=
        fun j => if h : j = i then x else y ⟨j, h⟩
      have hbox_eq (b : Bool) :
          (boxSet S B g (Function.update (hyb r) i b)).card =
            BoxRest.card * (RowPart i b).card := by
        have hinj : (RowPart i b ×ˢ BoxRest).card =
            (boxSet S B g (Function.update (hyb r) i b)).card := by
          refine Finset.card_bij (fun p _ => combine p.fst p.snd) ?_ ?_ ?_
          · intro p hp
            rcases Finset.mem_product.1 hp with ⟨hp1, hp2⟩
            refine Fintype.mem_piFinset.2 fun j => ?_
            by_cases hj : j = i
            · subst hj
              simpa [combine, Function.update_self, RowPart, RowSet] using hp1
            · simpa [combine, hj, Function.update_of_ne hj, RowPart, RowSet] using
                Fintype.mem_piFinset.1 hp2 ⟨j, hj⟩
          · intro p₁ _ p₂ _ hp
            have hp1 : p₁.fst = p₂.fst := by simpa [combine] using congrFun hp i
            have hp2 : p₁.snd = p₂.snd := funext fun j => by
              simpa [combine, j.property] using congrFun hp j.val
            exact Prod.ext hp1 hp2
          · intro Z hZ
            refine ⟨(Z i, fun j => Z j.val), Finset.mem_product.2 ⟨?_, ?_⟩, ?_⟩
            · simpa [RowPart, RowSet, Function.update_self] using Fintype.mem_piFinset.1 hZ i
            · refine Fintype.mem_piFinset.2 fun j => ?_
              simpa [RowPart, RowSet,
              Function.update_of_ne j.property] using Fintype.mem_piFinset.1 hZ j.val
            · funext j; dsimp [combine]; split_ifs with h <;> [subst h; rfl]; rfl
        rw [← hinj, Finset.card_product, mul_comm]
      have hfilt_eq (b : Bool) :
          ((boxSet S B g (Function.update (hyb r) i b)).filter fun Z => ψ Z = true).card =
            ∑ y ∈ BoxRest, ((RowPart i b).filter fun x => ψ (combine x y) = true).card := by
        have h1 : ((boxSet S B g (Function.update (hyb r) i b)).filter fun Z => ψ Z = true).card =
            ((RowPart i b ×ˢ BoxRest).filter fun p => ψ (combine p.fst p.snd) = true).card := by
          refine (Finset.card_bij (fun p _ => combine p.fst p.snd) ?_ ?_ ?_).symm
          · intro p hp
            rcases Finset.mem_filter.1 hp with ⟨hp, hψ⟩
            rcases Finset.mem_product.1 hp with ⟨hp1, hp2⟩
            refine Finset.mem_filter.2 ⟨Fintype.mem_piFinset.2 fun j => ?_, hψ⟩
            by_cases hj : j = i
            · subst hj; simpa [combine, Function.update_self, RowPart, RowSet] using hp1
            · simpa [combine, hj, Function.update_of_ne hj, RowPart, RowSet] using
                Fintype.mem_piFinset.1 hp2 ⟨j, hj⟩
          · intro p₁ _ p₂ _ hp
            have hp1 : p₁.fst = p₂.fst := by simpa [combine] using congrFun hp i
            have hp2 : p₁.snd = p₂.snd := funext fun j => by
              simpa [combine, j.property] using congrFun hp j.val
            exact Prod.ext hp1 hp2
          · intro Z hZ
            rcases Finset.mem_filter.1 hZ with ⟨hZ, hψ⟩
            have hcomb : combine (Z i) (fun j => Z j.val) = Z := funext fun j => by
              dsimp [combine]; split_ifs with h <;> [subst h; rfl]; rfl
            refine ⟨(Z i, fun j =>
              Z j.val), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨?_, ?_⟩, ?_⟩, hcomb⟩
            · simpa [RowPart, RowSet, Function.update_self] using Fintype.mem_piFinset.1 hZ i
            · exact Fintype.mem_piFinset.2 fun j => by
                simpa [RowPart, RowSet,
                Function.update_of_ne j.property] using Fintype.mem_piFinset.1 hZ j.val
            · rw [hcomb]; exact hψ
        rw [h1, Finset.card_filter, Finset.sum_product_right]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.card_filter]
      have hBoxRest_ne : BoxRest.Nonempty :=
        Fintype.piFinset_nonempty.2 fun j => hrow_ne r j.val
      have hBoxRest_pos : (0 : ℝ) < BoxRest.card := Nat.cast_pos.2 hBoxRest_ne.card_pos
      have hdiff_y (y : {j : Fin m // j ≠ i} → BitString n) :
          (((RowPart i (c₀ i)).filter fun x =>
            ψ (combine x y) = true).card : ℝ) / (RowPart i (c₀ i)).card -
          (((RowPart i (c₁ i)).filter fun x =>
            ψ (combine x y) = true).card : ℝ) / (RowPart i (c₁ i)).card ≤
            2 * α / (((RowSet i).card : ℝ) / S.card / 2 - α) := by
        let Zy : Fin m → BitString n := combine (fun _ => false) y
        let Hy : Formula signature n := φ.bind fun v => Fin.addCases
          (fun a => if (finProdFinEquiv.symm a).fst = i then .input (finProdFinEquiv.symm a).snd
            else .const (Zy (finProdFinEquiv.symm a).fst (finProdFinEquiv.symm a).snd))
          (fun c => .const (q ((equivFin m).symm c))) v
        have hHyd : Hy.depthWith binaryCost ≤ t - 1 :=
          ((depthWith_bind_le (c := 0) (fun v => by
            refine Fin.addCases (fun a => ?_) (fun c => ?_) v
            · simp only [Fin.addCases_left]; split_ifs <;> simp
            · simp) φ).trans (by simp)).trans (hφd.trans hpd)
        have hHy_eval (x : BitString n) : Hy.eval interpretation x = ψ (combine x y) := by
          rw [eval_bind]
          change φ.eval interpretation _ = φ.eval interpretation (auxInput (combine x y) q)
          congr 1
          funext v
          refine Fin.addCases (fun a => ?_) (fun c => ?_) v
          · obtain ⟨⟨k, j⟩, rfl⟩ := finProdFinEquiv.surjective a
            simp only [Fin.addCases_left, Equiv.symm_apply_apply]
            change _ = auxInput _ q (matrixVar k j)
            rw [auxInput_matrixVar]
            by_cases hk : k = i
            · subst hk; simp [combine]
            · simp [Zy, combine, hk]
          · simp [auxInput]
        have heq_f (b : Bool) :
            ((RowPart i b).filter fun x => ψ (combine x y) = true) =
              ((RowSet i).filter fun x => Hy.eval interpretation x = true).filter fun x =>
                g x = b := by
          ext x
          simp only [RowPart, RowSet, Finset.mem_filter, hHy_eval]
          tauto
        have hb0 := abs_cond_sub_le ht hhard (hBd i) hHyd hβ_gt (c₀ i)
        have hb1 := abs_cond_sub_le ht hhard (hBd i) hHyd hβ_gt (c₁ i)
        dsimp only at hb0 hb1
        rw [heq_f (c₀ i), heq_f (c₁ i)]
        have h0_le : (((((RowSet i).filter fun x => Hy.eval interpretation x = true).filter
            fun x => g x = c₀ i).card : ℝ) / ((RowSet i).filter fun x => g x = c₀ i).card) -
            (((RowSet i).filter fun x =>
              Hy.eval interpretation x = true).card : ℝ) / (RowSet i).card ≤
              α / (((RowSet i).card : ℝ) / S.card / 2 - α) := (abs_le.1 hb0).2
        have h1_le : (((RowSet i).filter fun x =>
          Hy.eval interpretation x = true).card : ℝ) / (RowSet i).card -
            (((((RowSet i).filter fun x => Hy.eval interpretation x = true).filter
              fun x => g x = c₁ i).card : ℝ) / ((RowSet i).filter fun x => g x = c₁ i).card) ≤
              α / (((RowSet i).card : ℝ) / S.card / 2 - α) := by
          have := (abs_le.1 hb1).1
          linarith
        have hdiv : 2 * α / (((RowSet i).card : ℝ) / S.card / 2 - α) =
            α / (((RowSet i).card : ℝ) / S.card / 2 - α) +
              α / (((RowSet i).card : ℝ) / S.card / 2 - α) := by
          ring
        rw [hdiv]
        linarith
      have hhyb_r : hyb r i = c₀ i := by simp [hyb, i]
      have hhyb_r1 : hyb (r + 1) i = c₁ i := by simp [hyb, i]
      have hupd0 : Function.update (hyb r) i (c₀ i) = hyb r := funext fun j => by
        by_cases hj : j = i
        · subst hj; simp [hhyb_r]
        · simp [Function.update_of_ne hj]
      have hupd1 : Function.update (hyb r) i (c₁ i) = hyb (r + 1) := funext fun j => by
        by_cases hj : j = i
        · subst hj; simp [hhyb_r1]
        · rw [Function.update_of_ne hj]
          dsimp [hyb]
          by_cases h1 : (j : ℕ) < r + 1 <;> by_cases h2 : (j : ℕ) < r
          · simp [h1, h2]
          · exfalso; exact hj (Fin.ext (by dsimp [i]; omega))
          · exfalso; omega
          · simp [h1, h2]
      have hrp0 : (0 : ℝ) < (RowPart i (c₀ i)).card := by
        have := hrow_ne r i
        rw [hhyb_r] at this
        exact Nat.cast_pos.2 this.card_pos
      have hrp1 : (0 : ℝ) < (RowPart i (c₁ i)).card := by
        have := hrow_ne (r + 1) i
        rw [hhyb_r1] at this
        exact Nat.cast_pos.2 this.card_pos
      have hpr0 : prob r = (∑ y ∈ BoxRest,
          (((RowPart i (c₀ i)).filter fun x =>
            ψ (combine x y) = true).card : ℝ) / (RowPart i (c₀ i)).card) /
          BoxRest.card := by
        dsimp [prob]
        rw [← hupd0, hfilt_eq (c₀ i), hbox_eq (c₀ i), Nat.cast_mul, Nat.cast_sum]
        simp only [div_eq_mul_inv, Finset.sum_mul]
        refine Finset.sum_congr rfl fun y _ => ?_
        field_simp
      have hpr1 : prob (r + 1) = (∑ y ∈ BoxRest,
          (((RowPart i (c₁ i)).filter fun x =>
            ψ (combine x y) = true).card : ℝ) / (RowPart i (c₁ i)).card) /
          BoxRest.card := by
        dsimp [prob]
        rw [← hupd1, hfilt_eq (c₁ i), hbox_eq (c₁ i), Nat.cast_mul, Nat.cast_sum]
        simp only [div_eq_mul_inv, Finset.sum_mul]
        refine Finset.sum_congr rfl fun y _ => ?_
        field_simp
      have hbound : 2 * α / (((RowSet i).card : ℝ) / S.card / 2 - α) ≤ 2 / (16 * m - 1 : ℝ) := by
        have hden1 : (0 : ℝ) < 16 * m - 1 := by linarith
        have hden2 : (0 : ℝ) < (RowSet i).card / S.card / 2 - α := by linarith
        have hden3 : (16 * m - 1 : ℝ) * α ≤ ((RowSet i).card : ℝ) / S.card / 2 - α := by linarith
        rw [div_le_div_iff₀ hden2 hden1]
        nlinarith
      rw [hpr0, hpr1, ← sub_div, ← Finset.sum_sub_distrib, div_le_iff₀ hBoxRest_pos]
      calc ∑ y ∈ BoxRest,
              ((((RowPart i (c₀ i)).filter fun x =>
                ψ (combine x y) = true).card : ℝ) / (RowPart i (c₀ i)).card -
               (((RowPart i (c₁ i)).filter fun x =>
                 ψ (combine x y) = true).card : ℝ) / (RowPart i (c₁ i)).card)
          ≤ ∑ _y ∈ BoxRest, (2 / (16 * m - 1 : ℝ)) :=
            Finset.sum_le_sum fun y _ => (hdiff_y y).trans hbound
        _ = (2 / (16 * m - 1 : ℝ)) * BoxRest.card := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have htele : prob 0 - prob m ≤ m * (2 / (16 * m - 1 : ℝ)) := by
    have hsum : ∑ r ∈ Finset.range m, (prob r - prob (r + 1)) = prob 0 - prob m := by
      have := Finset.sum_range_sub' prob m
      simpa using this
    calc prob 0 - prob m = ∑ r ∈ Finset.range m, (prob r - prob (r + 1)) := hsum.symm
      _ ≤ ∑ _r ∈ Finset.range m, (2 / (16 * m - 1 : ℝ)) :=
          Finset.sum_le_sum fun r hr => hstep r (Finset.mem_range.1 hr)
      _ = m * (2 / (16 * m - 1 : ℝ)) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hden : (0 : ℝ) < 16 * m - 1 := by linarith
  have hlt : m * (2 / (16 * m - 1 : ℝ)) ≤ 2 / 15 := by
    rw [mul_div_assoc', div_le_div_iff₀ hden (by norm_num)]
    linarith
  linarith

private theorem leaf_highCells_mass_le {g : BitString n → Bool} {S : Finset (BitString n)}
    {t : ℕ} (ht : 1 ≤ t) (hm : 1 ≤ m) {α : ℝ} (hα : 0 < α) (hhard : HardSet g S t α)
    (B : Fin m → Formula signature n) (hBd : ∀ i, (B i).depthWith binaryCost ≤ t - 1)
    {X : Set (Fin m → BitString n)} [DecidablePred (· ∈ X)]
    {p : Protocol (Fin m → BitString n) (Fin m → BitString n) (Option (Fin m × Fin n))}
    (hp : p.Solves (composeKW g) X X) (hpd : p.depth ≤ t - 1) :
    let heavy : Finset (BitString m) := Finset.univ.filter fun c =>
      (boxSet S B g c).Nonempty ∧
      (3 / 5 : ℝ) * (boxSet S B g c).card ≤ ((boxSet S B g c).filter fun Z => Z ∈ X).card
    ∑ c ∈ heavy, ((boxSet S B g c).card : ℝ) / (S.card : ℝ) ^ m ≤
      ∏ i : Fin m, (((S.filter fun x => (B i).eval interpretation x = true).card : ℝ) / S.card / 2 +
        16 * m * α) := by
  classical
  intro heavy
  have hSpos : (0 : ℝ) < S.card := Nat.cast_pos.2 hhard.1.card_pos
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  let RowSet (i : Fin m) := S.filter fun x => (B i).eval interpretation x = true
  let β (i : Fin m) : ℝ := (RowSet i).card / S.card
  let W (i : Fin m) (b : Bool) : ℝ := ((RowSet i).filter fun x => g x = b).card / S.card
  have hW_nonneg (i : Fin m) (b : Bool) : 0 ≤ W i b := by positivity
  have hW_sum (i : Fin m) : W i false + W i true = β i := by
    have hsub : (RowSet i).filter (fun x => ¬(g x = false)) = (RowSet i).filter (fun x =>
      g x = true) := by
      ext x; cases g x <;> simp
    have hnat : ((RowSet i).filter fun x => g x = false).card +
        ((RowSet i).filter fun x => g x = true).card = (RowSet i).card := by
      rw [← hsub]
      exact Finset.card_filter_add_card_filter_not (s := RowSet i) (p := fun x => g x = false)
    have hreal : (((RowSet i).filter fun x => g x = false).card : ℝ) +
        (((RowSet i).filter fun x => g x = true).card : ℝ) = (RowSet i).card := by
      exact_mod_cast hnat
    dsimp [W, β]
    rw [← add_div, hreal]
  let Ismall : Finset (Fin m) := Finset.univ.filter fun i => β i < 32 * m * α
  let Ilarge : Finset (Fin m) := Ismallᶜ
  have hbox_eq (c : BitString m) :
      ((boxSet S B g c).card : ℝ) / (S.card : ℝ) ^ m = ∏ i : Fin m, W i (c i) := by
    rw [card_boxSet, Nat.cast_prod,
      show (S.card : ℝ) ^ m = ∏ _i : Fin m, (S.card : ℝ) by simp,
      ← Finset.prod_div_distrib]
  have hlarge_le (i : Fin m) (b : Bool) : W i b ≤ β i / 2 + 16 * m * α := by
    have hb := (card_filter_g_bounds hhard ((hBd i).trans (Nat.sub_le t 1)) b).2
    have hSdiv := div_le_div_of_nonneg_right hb hSpos.le
    dsimp [W, β, RowSet]
    have hdiv : (((S.filter fun x =>
      (B i).eval interpretation x = true).card : ℝ) / 2 + α * S.card) / S.card =
        ((S.filter fun x => (B i).eval interpretation x = true).card : ℝ) / S.card / 2 + α := by
      field_simp
    have h2 : (((S.filter fun x => (B i).eval interpretation x = true).filter fun x =>
      g x = b).card : ℝ) =
        ((S.filter fun x => (B i).eval interpretation x = true ∧ g x = b).card : ℝ) := by
      congr 2; ext x; simp [Finset.mem_filter, and_assoc]
    rw [← h2] at hSdiv
    rw [hdiv] at hSdiv
    have hα_mul : α ≤ 16 * m * α := by nlinarith
    linarith [hSdiv]
  have hsmall_le (i : Fin m) (hi : i ∈ Ismall) : β i ≤ β i / 2 + 16 * m * α := by
    have hlt : β i < 32 * m * α := (Finset.mem_filter.1 hi).2
    linarith
  let restrictSmall (c : BitString m) : {i : Fin m // i ∈ Ismall} → Bool := fun i => c i.val
  have hinj : Set.InjOn restrictSmall (heavy : Set (BitString m)) := by
    intro c₀ hc₀ c₁ hc₁ hEq
    rcases Finset.mem_filter.1 hc₀ with ⟨-, hc₀_ne, hc₀_heavy⟩
    rcases Finset.mem_filter.1 hc₁ with ⟨-, hc₁_ne, hc₁_heavy⟩
    refine hybrid_boxSet_uniqueness ht hm hα hhard hBd hp hpd hc₀_ne hc₁_ne hc₀_heavy hc₁_heavy ?_
    intro i hi
    exact congrFun hEq ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩⟩
  have hterm_le (c : BitString m) :
      ∏ i : Fin m, W i (c i) ≤
        (∏ i ∈ Ilarge, (β i / 2 + 16 * m * α)) * (∏ i ∈ Ismall, W i (c i)) := by
    rw [← Finset.prod_compl_mul_prod Ismall (f := fun i => W i (c i))]
    refine mul_le_mul (prod_le_prod_of_nonneg Ilarge (fun i _ => hW_nonneg i (c i)) fun i _ =>
      hlarge_le i (c i))
      le_rfl (Finset.prod_nonneg fun i _ => hW_nonneg i (c i)) (by positivity)
  have hsum_small_le :
      ∑ c ∈ heavy, ∏ i ∈ Ismall, W i (c i) ≤ ∏ i ∈ Ismall, β i := by
    have himg : ∑ c ∈ heavy, ∏ i : {i : Fin m // i ∈ Ismall}, W i.val (restrictSmall c i) ≤
        ∑ f : {i : Fin m // i ∈ Ismall} → Bool, ∏ i : {i : Fin m // i ∈ Ismall}, W i.val (f i) := by
      rw [← Finset.sum_image (s := heavy)
        (f := fun f : {i : Fin m // i ∈ Ismall} → Bool => ∏ i, W i.val (f i))
        (g := restrictSmall) hinj]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => by positivity
    have heq_lhs : ∑ c ∈ heavy, ∏ i ∈ Ismall, W i (c i) =
        ∑ c ∈ heavy, ∏ i : {i : Fin m // i ∈ Ismall}, W i.val (restrictSmall c i) := by
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.prod_subtype Ismall (fun _ => Iff.rfl) (fun i => W i (c i))]
    have heq_rhs : ∑ f : {i : Fin m // i ∈ Ismall} →
      Bool, ∏ i : {i : Fin m // i ∈ Ismall}, W i.val (f i) =
        ∏ i ∈ Ismall, β i := by
      rw [← Fintype.prod_sum (fun (i : {i : Fin m // i ∈ Ismall}) (b : Bool) => W i.val b)]
      have hfn : (fun i : {i : Fin m // i ∈ Ismall} => ∑ b : Bool, W i.val b) = fun i =>
        β i.val := by
        funext i
        rw [Fintype.sum_bool, add_comm, hW_sum]
      rw [hfn]
      exact (Finset.prod_subtype Ismall (fun _ => Iff.rfl) β).symm
    linarith [heq_lhs, heq_rhs, himg]
  calc ∑ c ∈ heavy, ((boxSet S B g c).card : ℝ) / (S.card : ℝ) ^ m
      = ∑ c ∈ heavy, ∏ i : Fin m, W i (c i) := Finset.sum_congr rfl fun c _ => hbox_eq c
    _ ≤ ∑ c ∈ heavy, (∏ i ∈ Ilarge, (β i / 2 + 16 * m * α)) * (∏ i ∈ Ismall, W i (c i)) :=
        Finset.sum_le_sum fun c _ => hterm_le c
    _ = (∏ i ∈ Ilarge, (β i / 2 + 16 * m * α)) * ∑ c ∈ heavy, ∏ i ∈ Ismall, W i (c i) := by
        rw [← Finset.mul_sum]
    _ ≤ (∏ i ∈ Ilarge, (β i / 2 + 16 * m * α)) * ∏ i ∈ Ismall, β i :=
        mul_le_mul_of_nonneg_left hsum_small_le (by positivity)
    _ ≤ (∏ i ∈ Ilarge, (β i / 2 + 16 * m * α)) * ∏ i ∈ Ismall, (β i / 2 + 16 * m * α) :=
        mul_le_mul_of_nonneg_left
          (prod_le_prod_of_nonneg Ismall (fun i _ => show (0 : ℝ) ≤ β i by dsimp [β]; positivity)
            fun i hi => hsmall_le i hi)
          (by positivity)
    _ = ∏ i : Fin m, (β i / 2 + 16 * m * α) := by
        dsimp only [Ilarge]
        exact Finset.prod_compl_mul_prod Ismall (f := fun i => β i / 2 + 16 * m * α)

/-! ### 5. Adaptive row-query trees and main density bound -/

/-- An adaptive binary decision tree that queries one Boolean predicate on one row per step. -/
inductive RowQueryTree (m n : ℕ) where
  /-- A leaf of the decision tree. -/
  | leaf
  /-- Query `pred` on `row`, branching to `lo` (`false`) and `hi` (`true`). -/
  | branch (row : Fin m) (pred : Formula signature n) (lo hi : RowQueryTree m n)

namespace RowQueryTree

/-- `T.QueriesBounded cap` asserts that along every root-to-leaf path, row `i` is queried at
most `cap i` times. -/
@[expose] def QueriesBounded : RowQueryTree m n → (Fin m → ℕ) → Prop
  | .leaf, _ => True
  | .branch row _ lo hi, cap =>
    1 ≤ cap row ∧ lo.QueriesBounded (Function.update cap row (cap row - 1)) ∧
      hi.QueriesBounded (Function.update cap row (cap row - 1))

/-- Every predicate queried in `T` has `binaryCost` depth at most `d₀`. -/
@[expose] def PredDepthLe : RowQueryTree m n → ℕ → Prop
  | .leaf, _ => True
  | .branch _ pred lo hi, d₀ =>
    pred.depthWith binaryCost ≤ d₀ ∧ lo.PredDepthLe d₀ ∧ hi.PredDepthLe d₀

/-- The list of per-row predicate lists accumulated along each root-to-leaf path of `T`. -/
@[expose] def leafPreds :
    RowQueryTree m n → (Fin m → List (Formula signature n)) →
      List (Fin m → List (Formula signature n))
  | .leaf, acc => [acc]
  | .branch row pred lo hi, acc =>
    lo.leafPreds (Function.update acc row (pred.not :: acc row)) ++
      hi.leafPreds (Function.update acc row (pred :: acc row))

/-- The conjunction formula for row `i` at a leaf predicate assignment `R`. -/
@[expose] def rowFormula (R : Fin m → List (Formula signature n)) (i : Fin m) :
    Formula signature n :=
  Formula.andList (R i)

theorem rowFormula_depth_le_of_predDepthLe (T : RowQueryTree m n) {b d₀ : ℕ}
    (hb : T.QueriesBounded (fun _ => b)) (hd : T.PredDepthLe d₀) :
    ∀ R ∈ T.leafPreds (fun _ => []), ∀ i,
      (rowFormula R i).depthWith binaryCost ≤ d₀ + Nat.clog 2 b := by
  have aux : ∀ (T : RowQueryTree m n) (cap : Fin m → ℕ) (acc : Fin m → List (Formula signature n)),
      T.QueriesBounded cap → T.PredDepthLe d₀ →
      (∀ i, (acc i).length + cap i ≤ b) →
      (∀ i, ∀ F ∈ acc i, F.depthWith binaryCost ≤ d₀) →
      ∀ R ∈ T.leafPreds acc, ∀ i, (rowFormula R i).depthWith binaryCost ≤ d₀ + Nat.clog 2 b := by
    intro T
    induction T with
    | leaf =>
      intro cap acc _ _ hlen hacc R hR i
      simp only [leafPreds, List.mem_singleton] at hR
      subst hR
      refine (depthWith_binaryCost_andList_le (d := d₀) (hacc i)).trans ?_
      exact Nat.add_le_add_left (Nat.clog_mono_right 2 (by have := hlen i; omega)) _
    | branch row pred lo hi ih0 ih1 =>
      intro cap acc ⟨hcap, hlo, hhi⟩ ⟨hpd, hd0, hd1⟩ hlen hacc R hR i
      simp only [leafPreds, List.mem_append] at hR
      have hlen' (s : Bool) (j : Fin m) :
          ((Function.update acc row ((if s then pred else pred.not) :: acc row) j).length +
            (Function.update cap row (cap row - 1) j)) ≤ b := by
        by_cases hj : j = row
        · subst hj
          have := hlen j
          simp only [Function.update_self, List.length_cons]
          omega
        · simpa [Function.update_of_ne hj] using hlen j
      have hacc' (s : Bool) (j : Fin m) :
          ∀ F ∈ Function.update acc row ((if s then pred else pred.not) :: acc row) j,
            F.depthWith binaryCost ≤ d₀ := by
        intro F hF
        by_cases hj : j = row
        · subst hj
          simp only [Function.update_self, List.mem_cons] at hF
          rcases hF with rfl | hF
          · cases s <;> simpa using hpd
          · exact hacc j F hF
        · rw [Function.update_of_ne hj] at hF
          exact hacc j F hF
      rcases hR with hR | hR
      · exact ih0 _ _ hlo hd0 (hlen' false) (hacc' false) R hR i
      · exact ih1 _ _ hhi hd1 (hlen' true) (hacc' true) R hR i
  exact aux T (fun _ => b) (fun _ => []) hb hd (fun _ => by simp) (fun _ _ h => by cases h)

private theorem exists_leaf_of_mem_pi (T : RowQueryTree m n) :
    ∀ (acc : Fin m → List (Formula signature n)) (Z : Fin m → BitString n),
      (∀ i, (rowFormula acc i).eval interpretation (Z i) = true) →
      ∃ R ∈ T.leafPreds acc, ∀ i, (rowFormula R i).eval interpretation (Z i) = true := by
  induction T with
  | leaf =>
    intro acc Z hacc
    exact ⟨acc, by simp [leafPreds], hacc⟩
  | branch row pred lo hi ih0 ih1 =>
    intro acc Z hacc
    cases hp : pred.eval interpretation (Z row)
    · have hnext : ∀ i, (rowFormula (Function.update acc row (pred.not :: acc row)) i).eval
          interpretation (Z i) = true := by
        intro i
        by_cases hi : i = row
        · subst hi
          simpa [rowFormula, Function.update_self, eval_andList, List.all_cons, hp] using hacc i
        · rw [rowFormula, Function.update_of_ne hi]
          exact hacc i
      obtain ⟨R, hR, hRZ⟩ := ih0 _ Z hnext
      exact ⟨R, by simp [leafPreds, hR], hRZ⟩
    · have hnext : ∀ i, (rowFormula (Function.update acc row (pred :: acc row)) i).eval
          interpretation (Z i) = true := by
        intro i
        by_cases hi : i = row
        · subst hi
          simpa [rowFormula, Function.update_self, eval_andList, List.all_cons, hp] using hacc i
        · rw [rowFormula, Function.update_of_ne hi]
          exact hacc i
      obtain ⟨R, hR, hRZ⟩ := ih1 _ Z hnext
      exact ⟨R, by simp [leafPreds, hR], hRZ⟩

private theorem sum_leaves_prod_outside_le (T : RowQueryTree m n) (S : Finset (BitString n))
    (hS : S.Nonempty) (J : Finset (Fin m)) :
    ∀ (cap : Fin m → ℕ) (acc : Fin m → List (Formula signature n)),
      T.QueriesBounded cap →
      ((T.leafPreds acc).map fun R =>
        ∏ i ∈ Jᶜ, ((S.filter fun x =>
          (rowFormula R i).eval interpretation x = true).card : ℝ) / S.card).sum ≤
      (2 : ℝ) ^ (∑ i ∈ J, cap i) *
        ∏ i ∈ Jᶜ, ((S.filter fun x =>
          (rowFormula acc i).eval interpretation x = true).card : ℝ) / S.card := by
  let β (R : Fin m → List (Formula signature n)) (i : Fin m) : ℝ :=
    ((S.filter fun x => (rowFormula R i).eval interpretation x = true).card : ℝ) / S.card
  have hβ_nonneg (R) (i) : 0 ≤ β R i := by positivity
  induction T with
  | leaf =>
    intro cap acc _
    simp only [leafPreds, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (∑ i ∈ J, cap i) := one_le_pow₀ (by norm_num)
    exact le_mul_of_one_le_left (Finset.prod_nonneg fun i _ => hβ_nonneg acc i) h1
  | branch row pred lo hi ih0 ih1 =>
    intro cap acc ⟨hcap, hlo, hhi⟩
    simp only [leafPreds, List.map_append, List.sum_append]
    let acc₀ := Function.update acc row (pred.not :: acc row)
    let acc₁ := Function.update acc row (pred :: acc row)
    let cap' := Function.update cap row (cap row - 1)
    have hsum_le := add_le_add (ih0 cap' acc₀ hlo) (ih1 cap' acc₁ hhi)
    by_cases hrow : row ∈ J
    · have hsum_cap : ∑ i ∈ J, cap' i + 1 = ∑ i ∈ J, cap i := by
        rw [← Finset.add_sum_erase J cap' hrow, ← Finset.add_sum_erase J cap hrow]
        have hrest : ∑ i ∈ J.erase row, cap' i = ∑ i ∈ J.erase row, cap i :=
          Finset.sum_congr rfl fun i hi => Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _
        simp only [cap', Function.update_self, hrest]
        omega
      have hprod₀ : ∏ i ∈ Jᶜ, β acc₀ i = ∏ i ∈ Jᶜ, β acc i :=
        Finset.prod_congr rfl fun i hi => by
          have hne : i ≠ row := fun h => by subst h; exact (Finset.mem_compl.1 hi) hrow
          dsimp [β]
          congr 3; ext x; simp [rowFormula, acc₀, Function.update_of_ne hne]
      have hprod₁ : ∏ i ∈ Jᶜ, β acc₁ i = ∏ i ∈ Jᶜ, β acc i :=
        Finset.prod_congr rfl fun i hi => by
          have hne : i ≠ row := fun h => by subst h; exact (Finset.mem_compl.1 hi) hrow
          dsimp [β]
          congr 3; ext x; simp [rowFormula, acc₁, Function.update_of_ne hne]
      rw [hprod₀, hprod₁, ← two_mul, ← mul_assoc, ← pow_succ', hsum_cap] at hsum_le
      exact hsum_le
    · have hrow' : row ∈ Jᶜ := Finset.mem_compl.2 hrow
      have hsum_cap : ∑ i ∈ J, cap' i = ∑ i ∈ J, cap i :=
        Finset.sum_congr rfl fun i hi => Function.update_of_ne (fun h =>
          by subst h; exact hrow hi) _ _
      have hsplit_row : β acc₀ row + β acc₁ row = β acc row := by
        dsimp [β]
        rw [← add_div, ← Nat.cast_add]
        congr 1
        have hsplit := Finset.card_filter_add_card_filter_not
          (s := S.filter fun x => (rowFormula acc row).eval interpretation x = true)
          (p := fun x => pred.eval interpretation x = true)
        have hL : S.filter (fun x => (rowFormula acc₀ row).eval interpretation x = true) =
            (S.filter fun x => (rowFormula acc row).eval interpretation x = true).filter
              (fun x => ¬(pred.eval interpretation x = true)) := by
          ext x
          simp only [rowFormula, acc₀, Function.update_self, eval_andList, List.all_cons, eval_not,
            Bool.and_eq_true, Bool.not_eq_true', Finset.mem_filter]
          cases pred.eval interpretation x <;> simp
        have hR : S.filter (fun x => (rowFormula acc₁ row).eval interpretation x = true) =
            (S.filter fun x => (rowFormula acc row).eval interpretation x = true).filter
              (fun x => pred.eval interpretation x = true) := by
          ext x
          simp only [rowFormula, acc₁, Function.update_self, eval_andList, List.all_cons,
            Bool.and_eq_true, Finset.mem_filter]
          cases pred.eval interpretation x <;> simp
        rw [hL, hR, add_comm]
        exact_mod_cast hsplit
      have hprod₀ : ∏ i ∈ Jᶜ, β acc₀ i =
          β acc₀ row * ∏ i ∈ Jᶜ.erase row, β acc i := by
        rw [← Finset.mul_prod_erase Jᶜ (fun i => β acc₀ i) hrow']
        congr 1
        exact Finset.prod_congr rfl fun i hi => by
          dsimp [β]; congr 3; ext x; simp [rowFormula, acc₀, Function.update_of_ne
          (Finset.ne_of_mem_erase hi)]
      have hprod₁ : ∏ i ∈ Jᶜ, β acc₁ i =
          β acc₁ row * ∏ i ∈ Jᶜ.erase row, β acc i := by
        rw [← Finset.mul_prod_erase Jᶜ (fun i => β acc₁ i) hrow']
        congr 1
        exact Finset.prod_congr rfl fun i hi => by
          dsimp [β]; congr 3; ext x; simp [rowFormula, acc₁, Function.update_of_ne
          (Finset.ne_of_mem_erase hi)]
      have hprod : ∏ i ∈ Jᶜ, β acc i = β acc row * ∏ i ∈ Jᶜ.erase row, β acc i :=
        (Finset.mul_prod_erase Jᶜ (fun i => β acc i) hrow').symm
      rw [hsum_cap, hprod₀, hprod₁, ← mul_add, ← add_mul, hsplit_row, ← hprod] at hsum_le
      exact hsum_le

end RowQueryTree

/-- The union of all leaf cells `(R, c)` in which `X` has conditional density at least `3/5`. -/
@[expose] noncomputable def adaptiveHighCells (T : RowQueryTree m n) (g : BitString n → Bool)
    (S : Finset (BitString n)) (X : Set (Fin m → BitString n)) [DecidablePred (· ∈ X)] :
    Finset (Fin m → BitString n) :=
  (T.leafPreds (fun _ => [])).toFinset.biUnion fun R =>
    (Finset.univ.filter fun c : BitString m =>
      (boxSet S (RowQueryTree.rowFormula R) g c).Nonempty ∧
      (3 / 5 : ℝ) * (boxSet S (RowQueryTree.rowFormula R) g c).card ≤
        ((boxSet S (RowQueryTree.rowFormula R) g c).filter fun Z => Z ∈ X).card).biUnion
      fun c => boxSet S (RowQueryTree.rowFormula R) g c

private theorem sum_toFinset_le_list_sum {α : Type*} [DecidableEq α] (l : List α) (f : α → ℝ)
    (hf : ∀ a, 0 ≤ f a) : l.toFinset.sum f ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.toFinset_cons, List.map_cons, List.sum_cons]
    by_cases ha : a ∈ t
    · rw [Finset.insert_eq_of_mem (List.mem_toFinset.2 ha)]
      linarith [hf a]
    · rw [Finset.sum_insert (fun h => ha (List.mem_toFinset.1 h))]
      linarith

private theorem list_sum_map_div {α : Type*} (l : List α) (f : α → ℝ) (d : ℝ) :
    (l.map fun x => f x / d).sum = (l.map f).sum / d := by
  induction l with
  | nil => simp
  | cons a t ih => simp [ih, add_div]

private theorem list_map_sum_le {α : Type*} (l : List α) (f g : α → ℝ)
    (h : ∀ a ∈ l, f a ≤ g a) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (h a (by simp)) (ih fun x hx => h x (by simp [hx]))

private theorem list_sum_finset_sum {α β : Type*} (l : List α) (s : Finset β) (f : α → β → ℝ) :
    (l.map fun a => ∑ j ∈ s, f a j).sum = ∑ j ∈ s, (l.map fun a => f a j).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp [ih, Finset.sum_add_distrib]

/-- **Adaptive row-summary density bound.** Under `(t, α)`-hardness on `S` (`1 ≤ t`, `0 < α`)
and protocol depth `p.depth ≤ t - 1`, for any adaptive row-query tree `T` making at most `b`
queries per row whose leaf row formulas have `binaryCost` depth at most `t - 1`, the high-density
cells (`≥ 3/5`) cover at most `(1/2 + 16 m α 2^b)^m` of `S^m`. -/
theorem density_highCells_adaptive_le {g : BitString n → Bool} {S : Finset (BitString n)}
    {t b : ℕ} (ht : 1 ≤ t) (hm : 1 ≤ m) {α : ℝ} (hα : 0 < α) (hhard : HardSet g S t α)
    (T : RowQueryTree m n) (hb : T.QueriesBounded (fun _ => b))
    (hTd : ∀ R ∈ T.leafPreds (fun _ => []), ∀ i,
      (RowQueryTree.rowFormula R i).depthWith binaryCost ≤ t - 1)
    {X : Set (Fin m → BitString n)} [DecidablePred (· ∈ X)]
    {p : Protocol (Fin m → BitString n) (Fin m → BitString n) (Option (Fin m × Fin n))}
    (hp : p.Solves (composeKW g) X X) (hpd : p.depth ≤ t - 1) :
    ((adaptiveHighCells T g S X).card : ℝ) / (S.card : ℝ) ^ m ≤
      (1 / 2 + 16 * m * α * (2 : ℝ) ^ b) ^ m := by
  have hSpos : (0 : ℝ) < S.card := Nat.cast_pos.2 hhard.1.card_pos
  let β (R : Fin m → List (Formula signature n)) (i : Fin m) : ℝ :=
    ((S.filter fun x =>
      (RowQueryTree.rowFormula R i).eval interpretation x = true).card : ℝ) / S.card
  let heavy (R : Fin m → List (Formula signature n)) : Finset (BitString m) :=
    Finset.univ.filter fun c : BitString m =>
      (boxSet S (RowQueryTree.rowFormula R) g c).Nonempty ∧
      (3 / 5 : ℝ) * (boxSet S (RowQueryTree.rowFormula R) g c).card ≤
        ((boxSet S (RowQueryTree.rowFormula R) g c).filter fun Z => Z ∈ X).card
  have hcard_le : ((adaptiveHighCells T g S X).card : ℝ) / (S.card : ℝ) ^ m ≤
      ((T.leafPreds (fun _ => [])).map fun R =>
        ∑ c ∈ heavy R,
        ((boxSet S (RowQueryTree.rowFormula R) g c).card : ℝ) / (S.card : ℝ) ^ m).sum := by
    have h1 : (adaptiveHighCells T g S X).card ≤
        ∑ R ∈ (T.leafPreds (fun _ => [])).toFinset,
          ∑ c ∈ heavy R, (boxSet S (RowQueryTree.rowFormula R) g c).card := by
      unfold adaptiveHighCells
      exact Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le)
    have h1R : ((adaptiveHighCells T g S X).card : ℝ) ≤
        ∑ R ∈ (T.leafPreds (fun _ => [])).toFinset,
          ∑ c ∈ heavy R, ((boxSet S (RowQueryTree.rowFormula R) g c).card : ℝ) := by
      exact_mod_cast h1
    have h2 : (∑ R ∈ (T.leafPreds (fun _ => [])).toFinset,
          ∑ c ∈ heavy R, ((boxSet S (RowQueryTree.rowFormula R) g c).card : ℝ)) ≤
        ((T.leafPreds (fun _ => [])).map fun R =>
          ∑ c ∈ heavy R, ((boxSet S (RowQueryTree.rowFormula R) g c).card : ℝ)).sum :=
      sum_toFinset_le_list_sum (α := Fin m → List (Formula signature n)) (T.leafPreds (fun _ =>
        [])) _ fun _ => Finset.sum_nonneg fun _ _ => by positivity
    have hdiv :=
      div_le_div_of_nonneg_right (h1R.trans h2) (by positivity : (0 : ℝ) ≤ (S.card : ℝ) ^ m)
    refine hdiv.trans_eq ?_
    rw [← list_sum_map_div]
    congr 1
    refine List.map_congr_left fun R _ => ?_
    simp only [div_eq_mul_inv, Finset.sum_mul]
  have hleaf_le : ∀ R ∈ T.leafPreds (fun _ => []),
      ∑ c ∈ heavy R, ((boxSet S (RowQueryTree.rowFormula R) g c).card : ℝ) / (S.card : ℝ) ^ m ≤
        ∏ i : Fin m, (β R i / 2 + 16 * m * α) := fun R hR =>
    leaf_highCells_mass_le ht hm hα hhard (RowQueryTree.rowFormula R) (hTd R hR) hp hpd
  have hleaves_le :
      ((T.leafPreds (fun _ => [])).map fun R =>
        ∑ c ∈ heavy R,
        ((boxSet S (RowQueryTree.rowFormula R) g c).card : ℝ) / (S.card : ℝ) ^ m).sum ≤
      ((T.leafPreds (fun _ => [])).map fun R => ∏ i : Fin m, (β R i / 2 + 16 * m * α)).sum :=
    list_map_sum_le _ _ _ fun R hR => hleaf_le R hR
  have hexpand (R : Fin m → List (Formula signature n)) :
      ∏ i : Fin m, (β R i / 2 + 16 * m * α) =
        ∑ J ∈ (Finset.univ : Finset (Finset (Fin m))),
          ((16 * m * α : ℝ) ^ J.card * (1 / 2 : ℝ) ^ Jᶜ.card) * ∏ i ∈ Jᶜ, β R i := by
    simp_rw [add_comm (β R _ / 2)]
    rw [Finset.prod_add (fun _ => 16 * m * α) (fun i => β R i / 2)]
    refine Finset.sum_congr rfl fun J _ => ?_
    have hcompl : ∏ i ∈ Finset.univ \ J, (β R i / 2) = (1 / 2 : ℝ) ^ Jᶜ.card * ∏ i ∈ Jᶜ, β R i := by
      have hJc : Finset.univ \ J = Jᶜ := (Finset.compl_eq_univ_sdiff J).symm
      rw [hJc]
      simp_rw [div_eq_mul_inv]
      rw [Finset.prod_mul_distrib, Finset.prod_const, mul_comm]
      rw [← one_div, one_mul]
    rw [Finset.prod_const, hcompl]
    ring
  have htrees_le (J : Finset (Fin m)) :
      ((T.leafPreds (fun _ => [])).map fun R => ∏ i ∈ Jᶜ, β R i).sum ≤ (2 : ℝ) ^ (b * J.card) := by
    have h0 := RowQueryTree.sum_leaves_prod_outside_le T S hhard.1 J (fun _ => b) (fun _ => []) hb
    have hprod1 : ∏ i ∈ Jᶜ,
        ((S.filter fun x => (RowQueryTree.rowFormula (fun _ =>
          []) i).eval interpretation x = true).card : ℝ) / S.card = 1 := by
      refine Finset.prod_eq_one fun i _ => ?_
      have hf : (S.filter fun x => (RowQueryTree.rowFormula (fun _ =>
        []) i).eval interpretation x = true) = S :=
        Finset.filter_true_of_mem fun _ _ => by simp [RowQueryTree.rowFormula]
      rw [hf, div_self hSpos.ne']
    have hsum_cap : ∑ _i ∈ J, b = b * J.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    rw [hsum_cap, hprod1, mul_one] at h0
    exact h0
  calc ((adaptiveHighCells T g S X).card : ℝ) / (S.card : ℝ) ^ m
      ≤ ((T.leafPreds (fun _ => [])).map fun R => ∏ i : Fin m, (β R i / 2 + 16 * m * α)).sum :=
        hcard_le.trans hleaves_le
    _ = ((T.leafPreds (fun _ => [])).map fun R =>
          ∑ J ∈ (Finset.univ : Finset (Finset (Fin m))),
            ((16 * m * α : ℝ) ^ J.card * (1 / 2 : ℝ) ^ Jᶜ.card) * ∏ i ∈ Jᶜ, β R i).sum := by
        congr 1
        exact List.map_congr_left fun R _ => hexpand R
    _ = ∑ J ∈ (Finset.univ : Finset (Finset (Fin m))),
          ((T.leafPreds (fun _ => [])).map fun R =>
            ((16 * m * α : ℝ) ^ J.card * (1 / 2 : ℝ) ^ Jᶜ.card) * ∏ i ∈ Jᶜ, β R i).sum :=
        list_sum_finset_sum _ _ _
    _ = ∑ J ∈ (Finset.univ : Finset (Finset (Fin m))),
          ((16 * m * α : ℝ) ^ J.card * (1 / 2 : ℝ) ^ Jᶜ.card) *
            ((T.leafPreds (fun _ => [])).map fun R => ∏ i ∈ Jᶜ, β R i).sum := by
        refine Finset.sum_congr rfl fun J _ => ?_
        clear hcard_le hleaves_le
        induction (T.leafPreds (fun _ => [])) with
        | nil => simp
        | cons R ts ih => simp only [List.map_cons, List.sum_cons, ih, mul_add]
    _ ≤ ∑ J ∈ (Finset.univ : Finset (Finset (Fin m))),
          ((16 * m * α : ℝ) ^ J.card * (1 / 2 : ℝ) ^ Jᶜ.card) * (2 : ℝ) ^ (b * J.card) := by
        refine Finset.sum_le_sum fun J _ => mul_le_mul_of_nonneg_left (htrees_le J) (by positivity)
    _ = ∑ J ∈ (Finset.univ : Finset (Finset (Fin m))),
          (16 * m * α * (2 : ℝ) ^ b) ^ J.card * (1 / 2 : ℝ) ^ Jᶜ.card := by
        refine Finset.sum_congr rfl fun J _ => ?_
        rw [mul_pow, pow_mul]
        ring
    _ = (1 / 2 + 16 * m * α * (2 : ℝ) ^ b) ^ m := by
        have hpa := Finset.prod_add (fun _ : Fin m => (16 * m * α * (2 : ℝ) ^ b))
          (fun _ : Fin m => (1 / 2 : ℝ)) (Finset.univ : Finset (Fin m))
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hpa ⊢
        rw [add_comm]
        exact hpa.symm

private theorem one_add_pow_le {x : ℝ} (hx : 0 ≤ x) :
    ∀ k : ℕ, (k : ℝ) * x ≤ 1 / 2 → (1 + x) ^ k ≤ 1 + 2 * k * x
  | 0, _ => by simp
  | k + 1, hkx => by
    have hk : (k : ℝ) * x ≤ 1 / 2 := by
      have h1 : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
      have := mul_le_mul_of_nonneg_right h1 hx
      linarith
    have ih := one_add_pow_le hx k hk
    have h2 : (1 + x) ^ (k + 1) = (1 + x) ^ k * (1 + x) := pow_succ _ _
    rw [h2]
    have hcast : ((k + 1 : ℕ) : ℝ) = k + 1 := by exact_mod_cast rfl
    have hx2 : 2 * (k : ℝ) * x * x ≤ x := by nlinarith
    nlinarith

/-- **Lower bound for unions of adaptive row-summary cells.** If `X_fin ⊆ S^m` is a union of
`(T, gᵐ)`-cells for an adaptive tree making at most `b` queries per row whose leaf row formulas
have depth at most `t - 1`, `α ≤ 1 / (128 m² 2^b)`, and `|X_fin| / |S|^m ≥ 2 / 2^m`, then
`CC(R_g(X_fin)) ≥ t`. -/
theorem le_ecomplexity_of_adaptive_summary {g : BitString n → Bool} {S : Finset (BitString n)}
    {t b : ℕ} (ht : 1 ≤ t) (hm : 1 ≤ m) {α : ℝ} (hα : 0 < α) (hhard : HardSet g S t α)
    (T : RowQueryTree m n) (hb : T.QueriesBounded (fun _ => b))
    (hTd : ∀ R ∈ T.leafPreds (fun _ => []), ∀ i,
      (RowQueryTree.rowFormula R i).depthWith binaryCost ≤ t - 1)
    (hα_small : 16 * (m : ℝ) ^ 2 * α * (2 : ℝ) ^ b ≤ 1 / 8)
    (X_fin : Finset (Fin m → BitString n)) (hXS : ∀ Z ∈ X_fin, ∀ i, Z i ∈ S)
    (hunion : ∀ R ∈ T.leafPreds (fun _ => []), ∀ c : BitString m,
      ((boxSet S (RowQueryTree.rowFormula R) g c).filter fun Z => Z ∈ X_fin).Nonempty →
        boxSet S (RowQueryTree.rowFormula R) g c ⊆ X_fin)
    (hdens : 2 / (2 : ℝ) ^ m ≤ (X_fin.card : ℝ) / (S.card : ℝ) ^ m) :
    (t : ℕ∞) ≤ Protocol.ecomplexity (composeKW g) (X_fin : Set (Fin m → BitString n))
      (X_fin : Set (Fin m → BitString n)) := by
  refine Protocol.le_ecomplexity_iff.2 fun p hp => ?_
  by_contra hlt
  rw [not_le, Nat.cast_lt] at hlt
  have hpd : p.depth ≤ t - 1 := by omega
  have hsub : X_fin ⊆ adaptiveHighCells T g S (X_fin : Set (Fin m → BitString n)) := by
    intro Z hZ
    obtain ⟨R, hR, hRZ⟩ := RowQueryTree.exists_leaf_of_mem_pi T (fun _ => []) Z fun _ => by
      simp [RowQueryTree.rowFormula]
    let c := rowValues g Z
    have hZ_box : Z ∈ boxSet S (RowQueryTree.rowFormula R) g c :=
      Fintype.mem_piFinset.2 fun i => Finset.mem_filter.2
        ⟨Finset.mem_filter.2 ⟨hXS Z hZ i, hRZ i⟩, rfl⟩
    have hbox_sub : boxSet S (RowQueryTree.rowFormula R) g c ⊆ X_fin :=
      hunion R hR c ⟨Z, Finset.mem_filter.2 ⟨hZ_box, hZ⟩⟩
    have hheavy : (3 / 5 : ℝ) * (boxSet S (RowQueryTree.rowFormula R) g c).card ≤
        ((boxSet S (RowQueryTree.rowFormula R) g c).filter
          fun W => W ∈ (X_fin : Set (Fin m → BitString n))).card := by
      have heq : (boxSet S (RowQueryTree.rowFormula R) g c).filter
          (fun W => W ∈ (X_fin : Set (Fin m → BitString n))) =
          boxSet S (RowQueryTree.rowFormula R) g c :=
        Finset.filter_true_of_mem fun W hW => Finset.mem_coe.2 (hbox_sub hW)
      rw [heq]
      linarith [show (0 : ℝ) ≤ (boxSet S (RowQueryTree.rowFormula R) g c).card from
        Nat.cast_nonneg _]
    unfold adaptiveHighCells
    refine Finset.mem_biUnion.2 ⟨R, List.mem_toFinset.2 hR, Finset.mem_biUnion.2 ⟨c, ?_, hZ_box⟩⟩
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨Z, hZ_box⟩, hheavy⟩
  have hSpos : (0 : ℝ) < S.card := Nat.cast_pos.2 hhard.1.card_pos
  have hX_le := div_le_div_of_nonneg_right (Nat.cast_le (α := ℝ).2 (Finset.card_le_card hsub))
    (by positivity : (0 : ℝ) ≤ (S.card : ℝ) ^ m)
  have hbound := hX_le.trans (density_highCells_adaptive_le ht hm hα hhard T hb hTd (X :=
    (X_fin : Set (Fin m → BitString n))) hp hpd)
  let ε : ℝ := 16 * m * α * (2 : ℝ) ^ b
  have hε0 : 0 ≤ ε := by positivity
  have hmε : (m : ℝ) * (2 * ε) ≤ 1 / 2 := by
    have : (m : ℝ) * (2 * ε) = 2 * (16 * (m : ℝ) ^ 2 * α * (2 : ℝ) ^ b) := by
      dsimp [ε]; ring
    linarith
  have hpow := one_add_pow_le (by positivity : 0 ≤ 2 * ε) m hmε
  have hmε_4 : 2 * (m : ℝ) * (2 * ε) ≤ 1 / 2 := by
    have : 2 * (m : ℝ) * (2 * ε) = 4 * (16 * (m : ℝ) ^ 2 * α * (2 : ℝ) ^ b) := by
      dsimp [ε]; ring
    linarith
  have hstrict : (1 / 2 + ε) ^ m < 2 / (2 : ℝ) ^ m := by
    have hfac : 1 / 2 + ε = (1 / 2 : ℝ) * (1 + 2 * ε) := by ring
    rw [hfac, mul_pow, one_div_pow]
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    have hlt32 : (1 + 2 * ε) ^ m ≤ 3 / 2 := by linarith
    have hdiv_lt : (1 / (2 : ℝ) ^ m) * (1 + 2 * ε) ^ m ≤ (3 / 2 : ℝ) / (2 : ℝ) ^ m := by
      rw [mul_comm, ← div_eq_mul_one_div]
      exact div_le_div_of_nonneg_right hlt32 hpow_pos.le
    have : (3 / 2 : ℝ) / (2 : ℝ) ^ m < 2 / (2 : ℝ) ^ m :=
      div_lt_div_of_pos_right (by norm_num) hpow_pos
    linarith
  linarith [hdens, hbound, hstrict]

end Cslib.Circuits.Boolean
