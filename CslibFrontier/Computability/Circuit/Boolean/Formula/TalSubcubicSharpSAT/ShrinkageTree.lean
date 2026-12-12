/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.Formula.TalSubcubicSharpSAT.Canonicalizer
public import CslibFrontier.Computability.Circuit.Boolean.Formula.Restriction
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.RadixSort
public import CslibFrontier.Foundations.Data.BitString.PartialAssignment.RandomRestriction

import CslibFrontier.Foundations.Combinatorics.BinomialTail
import CslibFrontier.Foundations.Combinatorics.Hoeffding
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.UpdateSimp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Macro-tree decomposition, conditional expectations, and streaming defs for Tal `#FormulaSAT`

Computable macro-tree decomposition (`macroTreeDecompToks`, `reassembleMacroTree`), exact integer
conditional-expectation greedy variable selection (`chooseFreeSet`, `chooseFreeSetCap`) with
McDiarmid tail bounds (`chooseFreeSet_spec`), and core streaming algorithm definitions
(`streamSumNext`, `streamSumEmit`, `dedupSorted`, `bruteForceWeighted`, `shrinkRound`,
`talFinalStage`, `talSharpSAT`) supporting
`CslibFrontier.Computability.Circuit.Boolean.Formula.TalSubcubicSharpSAT`.

## Main definitions

* `MacroTree`, `macroTreeDecompToks`, `reassembleMacroTree`: read-once macro-tree decomposition
  into `≤ 2 * k`-leaf components and reassembly after restriction and canonicalization.
* `chooseFreeSet`, `chooseFreeSetCap`: deterministic conditional-expectation free-set selector.
* `streamSumNext`, `streamSumEmit`, `dedupSorted`, `bruteForceWeighted`, `shrinkRound`,
  `talFinalStage`, `talSharpSAT`: streaming `#FormulaSAT` stages and named state records.

## Main results

* `macroTreeDecompToks_eq`, `reassembleMacroTree_spec`: structural and semantic invariants of
  the token-level macro-tree decomposition and reassembly.
* `chooseFreeSet_spec`: McDiarmid tail and bad-component count guarantee for greedy variable
  selection.

## Scope and downstream scaffolding

The macro-tree decomposition, canonicalized reassembly, greedy conditional-expectation selector,
radix-sort key injectivity, run-length deduplication, and weighted brute-force bounds are proved in
this module. The trailing round/stage orchestration definitions (`satCountOnVars`, `splitHeavyNode`,
`heavyBranchStep`, `heavyBranchPass`, `fixBranchStep`, `fixBranchPass`, `decompAndChoose`,
`heavyStage`, `fixStage`, `roundBadNext`, `roundWork`, `shrinkRoundElse`, `roundElseWork`,
`shrinkRound`, `talFinalUniq`, `talFinalStage`, `talSharpSAT`) and their record encodings are
unproved scaffolding shared by the downstream `#FormulaSAT` evaluation and Turing-machine
compilation modules.
-/

public section

namespace Cslib.Circuits.Boolean.TalSubcubicSharpSAT

open Cslib.BitString Cslib.Circuits Cslib.Circuits.Formula Cslib.Circuits.Formula.Hastad
open Turing.MultiTapeTM Finset Function
open scoped BigOperators

/-- A read-once binary `and`/`or` macro-tree whose leaves are small `DMFormula n` components. -/
inductive MacroTree (n : ℕ) where
  | leaf (G : DMFormula n) : MacroTree n
  | and (L R : MacroTree n) : MacroTree n
  | or (L R : MacroTree n) : MacroTree n

/-- List of leaf subformulas of a `MacroTree` in left-to-right order. -/
@[expose]
def MacroTree.leaves {n : ℕ} : MacroTree n → List (DMFormula n)
  | .leaf G => [G]
  | .and L R => L.leaves ++ R.leaves
  | .or L R => L.leaves ++ R.leaves

/-- Semantic Boolean evaluation of a `MacroTree` on an assignment `x`. -/
@[expose]
def MacroTree.eval {n : ℕ} : MacroTree n → BitString n → Bool
  | .leaf G, x => G.eval x
  | .and L R, x => L.eval x && R.eval x
  | .or L R, x => L.eval x || R.eval x

private def MacroTree.flattenWith {n : ℕ} (f : DMFormula n → DMFormula n) :
    MacroTree n → DMFormula n
  | .leaf G => f G
  | .and L R => .and (L.flattenWith f) (R.flattenWith f)
  | .or L R => .or (L.flattenWith f) (R.flattenWith f)

private theorem MacroTree.leafSize_flattenWith {n : ℕ} (f : DMFormula n → DMFormula n)
    (M : MacroTree n) :
    (M.flattenWith f).leafSize = (M.leaves.map fun G => (f G).leafSize).sum := by
  induction M with
  | leaf G => simp [MacroTree.flattenWith, MacroTree.leaves]
  | and L R ihL ihR =>
    simp [MacroTree.flattenWith, MacroTree.leaves, ihL, ihR]
  | or L R ihL ihR =>
    simp [MacroTree.flattenWith, MacroTree.leaves, ihL, ihR]

/-- A one-hole context over `DMFormula n`. Since every internal gate is monotone (`and` or `or`),
every context is monotone in its hole. -/
private inductive DMContext (n : ℕ) : Type where
  | hole : DMContext n
  | andLeft (C : DMContext n) (G : DMFormula n) : DMContext n
  | andRight (F : DMFormula n) (C : DMContext n) : DMContext n
  | orLeft (C : DMContext n) (G : DMFormula n) : DMContext n
  | orRight (F : DMFormula n) (C : DMContext n) : DMContext n

private def DMContext.plug {n : ℕ} : DMContext n → DMFormula n → DMFormula n
  | .hole, H => H
  | .andLeft C G, H => .and (C.plug H) G
  | .andRight F C, H => .and F (C.plug H)
  | .orLeft C G, H => .or (C.plug H) G
  | .orRight F C, H => .or F (C.plug H)

private def DMContext.comp {n : ℕ} : DMContext n → DMContext n → DMContext n
  | .hole, C₂ => C₂
  | .andLeft C₁ G, C₂ => .andLeft (C₁.comp C₂) G
  | .andRight F C₁, C₂ => .andRight F (C₁.comp C₂)
  | .orLeft C₁ G, C₂ => .orLeft (C₁.comp C₂) G
  | .orRight F C₁, C₂ => .orRight F (C₁.comp C₂)

private def DMContext.leafSize {n : ℕ} : DMContext n → ℕ
  | .hole => 0
  | .andLeft C G => C.leafSize + G.leafSize
  | .andRight F C => F.leafSize + C.leafSize
  | .orLeft C G => C.leafSize + G.leafSize
  | .orRight F C => F.leafSize + C.leafSize

@[local simp] private theorem DMContext.plug_hole {n : ℕ} (H : DMFormula n) :
    (DMContext.hole : DMContext n).plug H = H := rfl

@[local simp] private theorem DMContext.leafSize_hole {n : ℕ} :
    (DMContext.hole : DMContext n).leafSize = 0 := rfl

@[local simp] private theorem DMContext.plug_comp {n : ℕ} (C₁ C₂ : DMContext n) (H : DMFormula n) :
    (C₁.comp C₂).plug H = C₁.plug (C₂.plug H) := by
  induction C₁ with
  | hole => rfl
  | andLeft C G ih | andRight G C ih | orLeft C G ih | orRight G C ih =>
    simp [DMContext.comp, DMContext.plug, ih]

@[local simp] private theorem DMContext.leafSize_comp {n : ℕ} (C₁ C₂ : DMContext n) :
    (C₁.comp C₂).leafSize = C₁.leafSize + C₂.leafSize := by
  induction C₁ with
  | hole => simp [DMContext.comp]
  | andLeft C G ih | andRight G C ih | orLeft C G ih | orRight G C ih =>
    simp only [DMContext.comp, DMContext.leafSize, ih]; omega

@[local simp] private theorem DMContext.leafSize_plug {n : ℕ} (C : DMContext n) (H : DMFormula n) :
    (C.plug H).leafSize = C.leafSize + H.leafSize := by
  induction C with
  | hole => simp [DMContext.plug]
  | andLeft C G ih | andRight G C ih | orLeft C G ih | orRight G C ih =>
    simp only [DMContext.plug, DMContext.leafSize, DMFormula.leafSize_and, DMFormula.leafSize_or,
      ih]
    omega

private theorem DMContext.eval_plug_congr {n : ℕ} (C : DMContext n) {H₁ H₂ : DMFormula n}
    {x : BitString n} (h : H₁.eval x = H₂.eval x) :
    (C.plug H₁).eval x = (C.plug H₂).eval x := by
  induction C with
  | hole => exact h
  | andLeft C G ih | andRight G C ih | orLeft C G ih | orRight G C ih =>
    simp [DMContext.plug, ih]

private theorem DMContext.eval_plug_mono {n : ℕ} (C : DMContext n) (x : BitString n) :
    (C.plug (.const false)).eval x = true → (C.plug (.const true)).eval x = true := by
  induction C with
  | hole => simp [DMContext.plug]
  | andLeft C G ih =>
    simp only [DMContext.plug, DMFormula.eval_and, Bool.and_eq_true]
    exact fun ⟨h1, h2⟩ => ⟨ih h1, h2⟩
  | andRight F C ih =>
    simp only [DMContext.plug, DMFormula.eval_and, Bool.and_eq_true]
    exact fun ⟨h1, h2⟩ => ⟨h1, ih h2⟩
  | orLeft C G ih =>
    simp only [DMContext.plug, DMFormula.eval_or, Bool.or_eq_true]
    exact fun h => h.imp ih id
  | orRight F C ih =>
    simp only [DMContext.plug, DMFormula.eval_or, Bool.or_eq_true]
    exact fun h => h.imp id ih

private theorem DMContext.eval_plug_eq_or_and {n : ℕ} (C : DMContext n) (H : DMFormula n)
    (x : BitString n) :
    (C.plug H).eval x =
      ((H.eval x && (C.plug (.const true)).eval x) || (C.plug (.const false)).eval x) := by
  cases hH : H.eval x
  · rw [C.eval_plug_congr (H₂ := .const false) hH]; simp
  · rw [C.eval_plug_congr (H₂ := .const true) hH]
    cases h0 : (C.plug (.const false)).eval x
    · simp
    · simp [C.eval_plug_mono x h0]

/-- Computable heavy-spine split on `DMFormula n` directly returning either a branch
`C'[u₁ ∘ u₂]` (`C'.leafSize ≤ k`, `u₁.leafSize > k`, `u₂.leafSize > k`) or a single cut
`C'[v]` (`k < C'.leafSize ≤ 2 * k`). -/
private inductive SpineSplit (n : ℕ) where
  | branch (C' : DMContext n) (isOr : Bool) (u₁ u₂ : DMFormula n) : SpineSplit n
  | cut (C' : DMContext n) (v : DMFormula n) : SpineSplit n

/-- Walk the heavy spine of `u` to find a balanced branch or cut below threshold `k`. -/
private def nnfHeavySpine {n : ℕ} (k : ℕ) : DMFormula n → DMContext n → SpineSplit n
  | .const c, C => .cut C (.const c)
  | .lit i p, C => .cut C (.lit i p)
  | .and u₁ u₂, C =>
    if k < u₁.leafSize ∧ k < u₂.leafSize then .branch C false u₁ u₂
    else if u₁.leafSize ≤ k then
      let C1 := C.comp (.andRight u₁ .hole)
      if C.leafSize + u₁.leafSize ≤ k then nnfHeavySpine k u₂ C1 else .cut C1 u₂
    else
      let C1 := C.comp (.andLeft .hole u₂)
      if C.leafSize + u₂.leafSize ≤ k then nnfHeavySpine k u₁ C1 else .cut C1 u₁
  | .or u₁ u₂, C =>
    if k < u₁.leafSize ∧ k < u₂.leafSize then .branch C true u₁ u₂
    else if u₁.leafSize ≤ k then
      let C1 := C.comp (.orRight u₁ .hole)
      if C.leafSize + u₁.leafSize ≤ k then nnfHeavySpine k u₂ C1 else .cut C1 u₂
    else
      let C1 := C.comp (.orLeft .hole u₂)
      if C.leafSize + u₂.leafSize ≤ k then nnfHeavySpine k u₁ C1 else .cut C1 u₁

private def nnfContextLeafCountVar {n : ℕ} (i : Fin n) : DMContext n → ℕ
  | .hole => 0
  | .andLeft C G => nnfContextLeafCountVar i C + nnfLeafCountVar i G
  | .andRight F C => nnfLeafCountVar i F + nnfContextLeafCountVar i C
  | .orLeft C G => nnfContextLeafCountVar i C + nnfLeafCountVar i G
  | .orRight F C => nnfLeafCountVar i F + nnfContextLeafCountVar i C

private theorem nnfLeafCountVar_plug {n : ℕ} (i : Fin n) (C : DMContext n) (H : DMFormula n) :
    nnfLeafCountVar i (C.plug H) = nnfContextLeafCountVar i C + nnfLeafCountVar i H := by
  induction C with
  | hole => simp [DMContext.plug, nnfContextLeafCountVar]
  | andLeft C G ih => simp [DMContext.plug, nnfLeafCountVar, nnfContextLeafCountVar, ih]; omega
  | andRight F C ih => simp [DMContext.plug, nnfLeafCountVar, nnfContextLeafCountVar, ih]; omega
  | orLeft C G ih => simp [DMContext.plug, nnfLeafCountVar, nnfContextLeafCountVar, ih]; omega
  | orRight F C ih => simp [DMContext.plug, nnfLeafCountVar, nnfContextLeafCountVar, ih]; omega

private theorem nnfHeavySpine_spec {n k : ℕ} (hk : 1 ≤ k) :
    ∀ (u : DMFormula n) (C : DMContext n),
      C.leafSize ≤ k → 2 * k < C.leafSize + u.leafSize →
      match nnfHeavySpine k u C with
      | .branch C' isOr u₁ u₂ =>
        C.plug u = C'.plug (if isOr then .or u₁ u₂ else .and u₁ u₂) ∧
        C'.leafSize ≤ k ∧ k < u₁.leafSize ∧ k < u₂.leafSize
      | .cut C' v =>
        C.plug u = C'.plug v ∧ k < C'.leafSize ∧ C'.leafSize ≤ 2 * k := by
  let P (u : DMFormula n) (C : DMContext n) : Prop :=
    match nnfHeavySpine k u C with
    | .branch C' isOr u₁ u₂ =>
      C.plug u = C'.plug (if isOr then .or u₁ u₂ else .and u₁ u₂) ∧
      C'.leafSize ≤ k ∧ k < u₁.leafSize ∧ k < u₂.leafSize
    | .cut C' v =>
      C.plug u = C'.plug v ∧ k < C'.leafSize ∧ C'.leafSize ≤ 2 * k
  change ∀ (u : DMFormula n) (C : DMContext n),
    C.leafSize ≤ k → 2 * k < C.leafSize + u.leafSize → P u C
  intro u
  have hstep : ∀ {u₁ u₂ : DMFormula n} (isOr : Bool),
      (∀ C, C.leafSize ≤ k → 2 * k < C.leafSize + u₁.leafSize → P u₁ C) →
      (∀ C, C.leafSize ≤ k → 2 * k < C.leafSize + u₂.leafSize → P u₂ C) →
      ∀ C, let u' := if isOr then .or u₁ u₂ else .and u₁ u₂
        C.leafSize ≤ k → 2 * k < C.leafSize + u'.leafSize → P u' C := by
    intro u₁ u₂ isOr ih₁ ih₂ C u' hC hbig
    have hleaf : u'.leafSize = u₁.leafSize + u₂.leafSize := by cases isOr <;> simp [u']
    rw [hleaf] at hbig
    have hlift : ∀ {v : DMFormula n} (Cv : DMContext n),
        Cv.plug v = C.plug u' → P v Cv →
        match nnfHeavySpine k v Cv with
        | .branch C' isOr' a b =>
          C.plug u' = C'.plug (if isOr' then .or a b else .and a b) ∧
          C'.leafSize ≤ k ∧ k < a.leafSize ∧ k < b.leafSize
        | .cut C' w => C.plug u' = C'.plug w ∧ k < C'.leafSize ∧ C'.leafSize ≤ 2 * k := by
      intro v Cv hCv hP
      dsimp only [P] at hP
      cases hsp : nnfHeavySpine k v Cv <;> rw [hsp] at hP <;> simpa only [hCv] using hP
    cases isOr <;> (
      simp only [P, u', Bool.false_eq_true, ↓reduceIte] at hlift ⊢
      unfold nnfHeavySpine
      split_ifs with hboth h1 hsum1 hsum2
      · exact ⟨rfl, hC, hboth.1, hboth.2⟩
      · exact hlift _ (by simp [DMContext.plug]) (ih₂ _ (by simp [DMContext.leafSize]; omega)
          (by simp [DMContext.leafSize]; omega))
      · exact ⟨by simp [DMContext.plug], by simp [DMContext.leafSize]; omega,
          by simp [DMContext.leafSize]; omega⟩
      · exact hlift _ (by simp [DMContext.plug]) (ih₁ _ (by simp [DMContext.leafSize]; omega)
          (by simp [DMContext.leafSize]; omega))
      · exact ⟨by simp [DMContext.plug], by simp [DMContext.leafSize]; omega,
          by simp [DMContext.leafSize]; omega⟩)
  induction u with
  | const _ => intro C hC hbig; simp at hbig; omega
  | lit _ _ => intro C hC hbig; simp at hbig; omega
  | and u₁ u₂ ih₁ ih₂ => exact hstep false ih₁ ih₂
  | or u₁ u₂ ih₁ ih₂ => exact hstep true ih₁ ih₂

/-- Fuel-bounded computable macro-tree decomposition of a `DMFormula n` into components of leaf
size `≤ 2 * k`. -/
private def nnfDecompAux {n : ℕ} (k : ℕ) : ℕ → DMFormula n → MacroTree n
  | 0, F => .leaf F
  | fuel + 1, F =>
    if F.leafSize ≤ 2 * k then .leaf F
    else
      match nnfHeavySpine k F .hole with
      | .branch C' isOr u₁ u₂ =>
        let B0 := nnfSimplify (C'.plug (.const false))
        let B1 := nnfSimplify (C'.plug (.const true))
        let T1 := nnfDecompAux k fuel u₁
        let T2 := nnfDecompAux k fuel u₂
        let Tmid := if isOr then .or T1 T2 else .and T1 T2
        .or (.and Tmid (.leaf B1)) (.leaf B0)
      | .cut C' v =>
        let B0 := nnfSimplify (C'.plug (.const false))
        let B1 := nnfSimplify (C'.plug (.const true))
        let Tv := nnfDecompAux k fuel v
        .or (.and Tv (.leaf B1)) (.leaf B0)

/-- Recursive macro-tree decomposition of an NNF formula at leaf threshold `2 * k`. -/
def nnfDecomp {n : ℕ} (k : ℕ) (F : DMFormula n) : MacroTree n :=
  nnfDecompAux k F.leafSize F

private theorem nnfDecompAux_spec {n k : ℕ} (hk : 1 ≤ k) :
    ∀ (fuel : ℕ) (F : DMFormula n), F.leafSize ≤ fuel →
      let M := nnfDecompAux k fuel F
      (∀ G ∈ M.leaves, G.leafSize ≤ 2 * k) ∧
      (∀ x : BitString n, M.eval x = F.eval x) ∧
      (F.leafSize ≤ k → M.leaves.length ≤ 1) ∧
      (k < F.leafSize → 2 * k * (M.leaves.length + 2) ≤ 6 * F.leafSize) ∧
      (∀ i : Fin n, (M.leaves.map (nnfLeafCountVar i)).sum ≤ 2 * nnfLeafCountVar i F) := by
  intro fuel
  induction fuel with
  | zero =>
    intro F hF
    refine ⟨fun G hG => ?_, fun _ => rfl, fun _ => by simp [nnfDecompAux, MacroTree.leaves],
      fun hlt => by omega, fun i => ?_⟩
    · simp only [nnfDecompAux, MacroTree.leaves, List.mem_singleton] at hG
      subst hG
      omega
    · simp only [nnfDecompAux, MacroTree.leaves, List.map_singleton, List.sum_singleton]
      omega
  | succ fuel ih =>
    intro F hF
    by_cases hsmall : F.leafSize ≤ 2 * k
    · refine ⟨fun G hG => ?_, fun _ => by simp [nnfDecompAux, hsmall, MacroTree.eval],
        fun _ => by simp [nnfDecompAux, hsmall, MacroTree.leaves], fun hlt => ?_, fun i => ?_⟩
      · simp only [nnfDecompAux, hsmall, ↓reduceIte, MacroTree.leaves, List.mem_singleton] at hG
        subst hG
        exact hsmall
      · simp only [nnfDecompAux, hsmall, ↓reduceIte, MacroTree.leaves, List.length_singleton]
        omega
      · simp only [nnfDecompAux, hsmall, ↓reduceIte, MacroTree.leaves, List.map_singleton,
          List.sum_singleton]
        omega
    · have hsp := nnfHeavySpine_spec hk F .hole (by simp)
        (by simp only [DMContext.leafSize_hole]; omega)
      dsimp only [nnfDecompAux]
      rw [ite_eq_right hsmall]
      cases hres : nnfHeavySpine k F .hole with
      | branch C' isOr u₁ u₂ =>
        rw [hres] at hsp
        obtain ⟨heq, hC', hu₁, hu₂⟩ := hsp
        have hFeq : F = C'.plug (if isOr then .or u₁ u₂ else .and u₁ u₂) := heq
        have hFleaf : F.leafSize = C'.leafSize + u₁.leafSize + u₂.leafSize := by
          rw [hFeq, DMContext.leafSize_plug]
          cases isOr <;> simp only [Bool.false_eq_true, ↓reduceIte, DMFormula.leafSize_and,
            DMFormula.leafSize_or] <;> omega
        obtain ⟨hsz₁, hev₁, _, hlen₁, hvar₁⟩ := ih u₁ (by omega)
        obtain ⟨hsz₂, hev₂, _, hlen₂, hvar₂⟩ := ih u₂ (by omega)
        have hL1 := hlen₁ hu₁
        have hL2 := hlen₂ hu₂
        have hB_sz : ∀ c : Bool, (nnfSimplify (C'.plug (.const c))).leafSize ≤ 2 * k := fun c =>
          (leafSize_nnfSimplify_le _).trans (by simp only [DMContext.leafSize_plug,
            DMFormula.leafSize_const, Nat.add_zero]; omega)
        have hBi : ∀ (c : Bool) (i : Fin n),
            nnfLeafCountVar i (nnfSimplify (C'.plug (.const c))) ≤
              nnfContextLeafCountVar i C' := fun c i =>
          (nnfLeafCountVar_simplify_le i _).trans
            (by simp only [nnfLeafCountVar_plug, nnfLeafCountVar, Nat.add_zero, le_refl])
        cases isOr <;>
        · simp only [Bool.false_eq_true, ↓reduceIte] at hFeq ⊢
          refine ⟨?_, ?_, fun hle => by omega, ?_, ?_⟩
          · intro G hG
            simp only [MacroTree.leaves, List.mem_append, List.mem_singleton] at hG
            rcases hG with ((h1 | h2) | rfl) | rfl
            exacts [hsz₁ G h1, hsz₂ G h2, hB_sz true, hB_sz false]
          · intro x
            rw [hFeq, C'.eval_plug_eq_or_and]
            simp [MacroTree.eval, eval_nnfSimplify, hev₁ x, hev₂ x]
          · intro _
            simp only [MacroTree.leaves, List.length_append, List.length_singleton]
            nlinarith
          · intro i
            have hFi : nnfLeafCountVar i F =
                nnfContextLeafCountVar i C' + nnfLeafCountVar i u₁ + nnfLeafCountVar i u₂ := by
              rw [hFeq, nnfLeafCountVar_plug]
              simp only [nnfLeafCountVar]
              omega
            have h1 := hvar₁ i
            have h2 := hvar₂ i
            have hb0 := hBi false i
            have hb1 := hBi true i
            simp only [MacroTree.leaves, List.map_append, List.sum_append, List.map_singleton,
              List.sum_singleton]
            omega
      | cut C' v =>
        rw [hres] at hsp
        obtain ⟨heq, hClo, hChi⟩ := hsp
        have hFeq : F = C'.plug v := heq
        have hFleaf : F.leafSize = C'.leafSize + v.leafSize := by
          rw [hFeq, DMContext.leafSize_plug]
        obtain ⟨hszv, hevv, hlenv_le, hlenv_gt, hvarv⟩ := ih v (by omega)
        have hB_sz : ∀ c : Bool, (nnfSimplify (C'.plug (.const c))).leafSize ≤ 2 * k := fun c =>
          (leafSize_nnfSimplify_le _).trans (by simp only [DMContext.leafSize_plug,
            DMFormula.leafSize_const, Nat.add_zero]; omega)
        refine ⟨?_, ?_, fun hle => by omega, ?_, ?_⟩
        · intro G hG
          simp only [MacroTree.leaves, List.mem_append, List.mem_singleton] at hG
          rcases hG with (hv1 | rfl) | rfl
          exacts [hszv G hv1, hB_sz true, hB_sz false]
        · intro x
          rw [hFeq, C'.eval_plug_eq_or_and]
          simp [MacroTree.eval, eval_nnfSimplify, hevv x]
        · intro _
          simp only [MacroTree.leaves, List.length_append, List.length_singleton]
          by_cases hvgt : k < v.leafSize
          · have := hlenv_gt hvgt
            nlinarith
          · have := hlenv_le (by omega)
            nlinarith
        · intro i
          have hFi : nnfLeafCountVar i F = nnfContextLeafCountVar i C' + nnfLeafCountVar i v := by
            rw [hFeq, nnfLeafCountVar_plug]
          have hBi : ∀ c : Bool, nnfLeafCountVar i (nnfSimplify (C'.plug (.const c))) ≤
              nnfContextLeafCountVar i C' := fun c =>
            (nnfLeafCountVar_simplify_le i _).trans
              (by simp only [nnfLeafCountVar_plug, nnfLeafCountVar, Nat.add_zero, le_refl])
          have hb0 := hBi false
          have hb1 := hBi true
          have hv' := hvarv i
          simp only [MacroTree.leaves, List.map_append, List.sum_append, List.map_singleton,
            List.sum_singleton]
          omega

theorem nnfDecomp_spec {n k : ℕ} (hk : 1 ≤ k) (F : DMFormula n) :
    let M := nnfDecomp k F
    (∀ G ∈ M.leaves, G.leafSize ≤ 2 * k) ∧
    (∀ x : BitString n, M.eval x = F.eval x) ∧
    k * M.leaves.length ≤ 3 * F.leafSize + k ∧
    (∀ i : Fin n, (M.leaves.map (nnfLeafCountVar i)).sum ≤ 2 * nnfLeafCountVar i F) := by
  obtain ⟨hsz, hev, hle, hgt, hvar⟩ := nnfDecompAux_spec hk F.leafSize F le_rfl
  refine ⟨hsz, hev, ?_, hvar⟩
  dsimp only [nnfDecomp]
  by_cases h : k < F.leafSize
  · have := hgt h; nlinarith
  · have := hle (by omega); nlinarith

/-- A prefix token of a `MacroTree`: `tag = 0` is a leaf component `comp`, `1` is `and`,
`2` is `or`. -/
structure MacroTok where
  /-- Macro-tree token tag (`0` leaf component, `1` AND gate, `2` OR gate). -/
  tag : ℕ
  /-- Leaf component NNF tokens (empty for internal gate tokens). -/
  comp : List NnfTok
  deriving DecidableEq

instance : Inhabited MacroTok := ⟨⟨0, []⟩⟩

/-- Binary-tape encoding of `MacroTok`: unary tag paired with leaf-component tokens. -/
enc_structure encMacroTok : MacroTok where
  tag : encUnary,
  comp : encNnfToks

/-- Polish-prefix `MacroTok` serialization of a `MacroTree`. -/
@[expose]
def macroTreeToTokens {n : ℕ} : MacroTree n → List MacroTok
  | .leaf G => [⟨0, nnfToTokens G⟩]
  | .and L R => ⟨1, []⟩ :: macroTreeToTokens L ++ macroTreeToTokens R
  | .or L R => ⟨2, []⟩ :: macroTreeToTokens L ++ macroTreeToTokens R

/-- Extract the leaf component `NnfTok` lists from a `MacroTok` stream. -/
@[expose]
def macroLeafComps (mt : List MacroTok) : List (List NnfTok) :=
  (mt.filter fun t => decide (t.tag = 0)).map (·.comp)

theorem macroLeafComps_toTokens {n : ℕ} (M : MacroTree n) :
    macroLeafComps (macroTreeToTokens M) = M.leaves.map nnfToTokens := by
  induction M with
  | leaf G => simp [macroLeafComps, macroTreeToTokens, MacroTree.leaves]
  | and L R ihL ihR =>
    simp only [macroLeafComps, macroTreeToTokens, MacroTree.leaves, List.cons_append,
      List.filter_cons, show (1 : ℕ) ≠ 0 by decide, decide_false, Bool.false_eq_true, ↓reduceIte,
      List.filter_append, List.map_append] at ihL ihR ⊢
    rw [ihL, ihR]
  | or L R ihL ihR =>
    simp only [macroLeafComps, macroTreeToTokens, MacroTree.leaves, List.cons_append,
      List.filter_cons, show (2 : ℕ) ≠ 0 by decide, decide_false, Bool.false_eq_true, ↓reduceIte,
      List.filter_append, List.map_append] at ihL ihR ⊢
    rw [ihL, ihR]

/-- Length of the first complete prefix NNF subformula in `toks`. -/
@[expose]
def prefixSpanStep (st : ℕ × ℕ) (tok : NnfTok) : ℕ × ℕ :=
  if st.1 = 0 then st
  else if tok.tag = 4 || tok.tag = 5 then (st.1 + 1, st.2 + 1)
  else (st.1 - 1, st.2 + 1)

/-- Length of the leading complete Polish-prefix NNF subformula in `toks`. -/
@[expose]
def prefixSpan (toks : List NnfTok) : ℕ :=
  (toks.foldl prefixSpanStep (1, 0)).2

private theorem foldl_prefixSpanStep_zero (rest : List NnfTok) (acc : ℕ) :
    rest.foldl prefixSpanStep (0, acc) = (0, acc) := by
  induction rest with
  | nil => rfl
  | cons _ _ ih => simp [prefixSpanStep, ih]

private theorem foldl_prefixSpanStep_nnf {n : ℕ} (F : DMFormula n) :
    ∀ (rest : List NnfTok) (need acc : ℕ), 1 ≤ need →
      (nnfToTokens F ++ rest).foldl prefixSpanStep (need, acc) =
        rest.foldl prefixSpanStep (need - 1, acc + (nnfToTokens F).length) := by
  induction F with
  | const c =>
    intro rest need acc hn
    cases c <;> simp [nnfToTokens, prefixSpanStep, show need ≠ 0 by omega]
  | lit i p =>
    intro rest need acc hn
    cases p <;> simp [nnfToTokens, prefixSpanStep, show need ≠ 0 by omega]
  | and A B ihA ihB =>
    intro rest need acc hn
    simp only [nnfToTokens, List.cons_append, List.append_assoc, List.foldl_cons,
      prefixSpanStep, show need ≠ 0 by omega, ↓reduceIte, decide_true, Bool.true_or]
    rw [ihA (nnfToTokens B ++ rest) (need + 1) (acc + 1) (by omega)]
    rw [show need + 1 - 1 = need by omega]
    rw [ihB rest need (acc + 1 + (nnfToTokens A).length) hn]
    congr 2; simp only [List.length_cons, List.length_append]; omega
  | or A B ihA ihB =>
    intro rest need acc hn
    simp only [nnfToTokens, List.cons_append, List.append_assoc, List.foldl_cons,
      prefixSpanStep, show need ≠ 0 by omega, ↓reduceIte, decide_true, Bool.or_true]
    rw [ihA (nnfToTokens B ++ rest) (need + 1) (acc + 1) (by omega)]
    rw [show need + 1 - 1 = need by omega]
    rw [ihB rest need (acc + 1 + (nnfToTokens A).length) hn]
    congr 2; simp only [List.length_cons, List.length_append]; omega

private theorem prefixSpan_nnf_append {n : ℕ} (F : DMFormula n) (rest : List NnfTok) :
    prefixSpan (nnfToTokens F ++ rest) = (nnfToTokens F).length := by
  unfold prefixSpan
  rw [foldl_prefixSpanStep_nnf F rest 1 0 le_rfl, Nat.sub_self, Nat.zero_add,
    foldl_prefixSpanStep_zero]

/-- Prefix/suffix token representation of a one-hole `DMContext n`:
`ctxToPair C = (L, R)` satisfies `nnfToTokens (C.plug H) = L ++ nnfToTokens H ++ R`. -/
private def ctxToPair {n : ℕ} : DMContext n → List NnfTok × List NnfTok
  | .hole => ([], [])
  | .andLeft C G => (⟨4, 0⟩ :: (ctxToPair C).1, (ctxToPair C).2 ++ nnfToTokens G)
  | .andRight F C => (⟨4, 0⟩ :: nnfToTokens F ++ (ctxToPair C).1, (ctxToPair C).2)
  | .orLeft C G => (⟨5, 0⟩ :: (ctxToPair C).1, (ctxToPair C).2 ++ nnfToTokens G)
  | .orRight F C => (⟨5, 0⟩ :: nnfToTokens F ++ (ctxToPair C).1, (ctxToPair C).2)

private theorem ctxToPair_plug {n : ℕ} (C : DMContext n) (H : DMFormula n) :
    nnfToTokens (C.plug H) = (ctxToPair C).1 ++ nnfToTokens H ++ (ctxToPair C).2 := by
  induction C with
  | hole => simp [DMContext.plug, ctxToPair]
  | andLeft C G ih =>
    simp [DMContext.plug, ctxToPair, nnfToTokens, ih, List.append_assoc]
  | andRight F C ih =>
    simp [DMContext.plug, ctxToPair, nnfToTokens, ih, List.append_assoc]
  | orLeft C G ih =>
    simp [DMContext.plug, ctxToPair, nnfToTokens, ih, List.append_assoc]
  | orRight F C ih =>
    simp [DMContext.plug, ctxToPair, nnfToTokens, ih, List.append_assoc]

private theorem ctxToPair_comp {n : ℕ} (C₁ C₂ : DMContext n) :
    ctxToPair (C₁.comp C₂) =
      ((ctxToPair C₁).1 ++ (ctxToPair C₂).1, (ctxToPair C₂).2 ++ (ctxToPair C₁).2) := by
  induction C₁ with
  | hole => simp [DMContext.comp, ctxToPair]
  | andLeft C G ih =>
    simp [DMContext.comp, ctxToPair, ih, List.append_assoc]
  | andRight F C ih =>
    simp [DMContext.comp, ctxToPair, ih, List.append_assoc]
  | orLeft C G ih =>
    simp [DMContext.comp, ctxToPair, ih, List.append_assoc]
  | orRight F C ih =>
    simp [DMContext.comp, ctxToPair, ih, List.append_assoc]

private theorem leafCount_ctxToPair {n : ℕ} (C : DMContext n) :
    leafCountToks (ctxToPair C).1 + leafCountToks (ctxToPair C).2 = C.leafSize := by
  have h := leafCountToks_nnfToTokens (C.plug (.const false))
  rw [ctxToPair_plug, DMContext.leafSize_plug, DMFormula.leafSize_const, Nat.add_zero] at h
  simp only [leafCountToks, List.countP_append, nnfToTokens, List.countP_singleton,
    show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, decide_false, Bool.or_self,
    Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at h
  exact h

/-- State for iterative token-level heavy-spine walk. -/
structure SpineState where
  /-- Termination flag for the iterative heavy-spine walk. -/
  done : Bool
  /-- Whether the walk stopped at a heavy two-sided branch rather than a cut. -/
  isBranch : Bool
  /-- Whether the stopped branch gate is OR (`true`) or AND (`false`). -/
  isOr : Bool
  /-- Accumulated left context tokens around the current focus subformula. -/
  ctxL : List NnfTok
  /-- Accumulated right context tokens around the current focus subformula. -/
  ctxR : List NnfTok
  /-- Current focus subformula tokens being walked. -/
  cur : List NnfTok
  /-- First extracted child subformula tokens when `done = true`. -/
  u1 : List NnfTok
  /-- Second extracted child subformula tokens for a branch when `done = true`. -/
  u2 : List NnfTok
  deriving DecidableEq

instance : Inhabited SpineState := ⟨⟨false, false, false, [], [], [], [], []⟩⟩

/-- Single iterative transition step of `heavySpineToks`. -/
@[expose]
def spineWalkStep (k : ℕ) (st : SpineState) : SpineState :=
  if st.done then st
  else
    match st.cur with
    | op :: rest =>
      if op.tag = 4 || op.tag = 5 then
        let sp := prefixSpan rest
        let a := rest.take sp
        let b := rest.drop sp
        let la := leafCountToks a
        let lb := leafCountToks b
        let lc := leafCountToks st.ctxL + leafCountToks st.ctxR
        if k < la && k < lb then
          { st with done := true, isBranch := true, isOr := decide (op.tag = 5), u1 := a, u2 := b }
        else if la ≤ k then
          let ctxL' := st.ctxL ++ (op :: a)
          if lc + la ≤ k then { st with ctxL := ctxL', cur := b }
          else { st with done := true, isBranch := false, ctxL := ctxL', u1 := b }
        else
          let ctxL' := st.ctxL ++ [op]
          let ctxR' := b ++ st.ctxR
          if lc + lb ≤ k then { st with ctxL := ctxL', ctxR := ctxR', cur := a }
          else { st with done := true, isBranch := false, ctxL := ctxL', ctxR := ctxR', u1 := a }
      else { st with done := true, isBranch := false, u1 := st.cur }
    | [] => { st with done := true, isBranch := false, u1 := [] }

/-- Computable token-level heavy-spine walk matching `nnfHeavySpine`. -/
@[expose]
def heavySpineToks (k : ℕ) (toks : List NnfTok) : SpineState :=
  (spineWalkStep k)^[toks.length]
    ⟨false, false, false, [], [], toks, [], []⟩

private theorem spineWalkStep_done (k : ℕ) (st : SpineState) (hd : st.done = true) (m : ℕ) :
    (spineWalkStep k)^[m] st = st := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply]
    simp [spineWalkStep, hd, ih]

private theorem heavySpineToks_match {n k : ℕ} :
    ∀ (u : DMFormula n) (C : DMContext n) (m : ℕ),
      (nnfToTokens u).length ≤ m →
      let st := (spineWalkStep k)^[m]
        ⟨false, false, false, (ctxToPair C).1, (ctxToPair C).2, nnfToTokens u, [], []⟩
      st.done = true ∧
      match nnfHeavySpine k u C with
      | .branch C' isOr u₁ u₂ =>
        st.isBranch = true ∧ st.isOr = isOr ∧
        st.ctxL = (ctxToPair C').1 ∧ st.ctxR = (ctxToPair C').2 ∧
        st.u1 = nnfToTokens u₁ ∧ st.u2 = nnfToTokens u₂
      | .cut C' v =>
        st.isBranch = false ∧
        st.ctxL = (ctxToPair C').1 ∧ st.ctxR = (ctxToPair C').2 ∧
        st.u1 = nnfToTokens v := by
  intro u
  induction u with
  | const c =>
    intro C m hm
    have hm1 : 1 ≤ m := by cases c <;> simp [nnfToTokens] at hm <;> omega
    obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm1
    rw [Function.iterate_succ_apply]
    cases c <;> simp [nnfToTokens, spineWalkStep, spineWalkStep_done, nnfHeavySpine]
  | lit i p =>
    intro C m hm
    have hm1 : 1 ≤ m := by cases p <;> simp [nnfToTokens] at hm <;> omega
    obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm1
    rw [Function.iterate_succ_apply]
    cases p <;> simp [nnfToTokens, spineWalkStep, spineWalkStep_done, nnfHeavySpine]
  | and u₁ u₂ ih₁ ih₂ | or u₁ u₂ ih₁ ih₂ =>
    intro C m hm
    have hm1 : 1 ≤ m := by simp [nnfToTokens] at hm; omega
    obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm1
    have hsp := prefixSpan_nnf_append u₁ (nnfToTokens u₂)
    have htake : (nnfToTokens u₁ ++ nnfToTokens u₂).take (nnfToTokens u₁).length =
        nnfToTokens u₁ := List.take_left
    have hdrop : (nnfToTokens u₁ ++ nnfToTokens u₂).drop (nnfToTokens u₁).length =
        nnfToTokens u₂ := List.drop_left
    have hlen1 : (nnfToTokens u₁).length ≤ m' := by
      simp only [nnfToTokens, List.cons_append, List.length_cons, List.length_append] at hm; omega
    have hlen2 : (nnfToTokens u₂).length ≤ m' := by
      simp only [nnfToTokens, List.cons_append, List.length_cons, List.length_append] at hm; omega
    rw [Function.iterate_succ_apply]
    dsimp only [spineWalkStep, nnfToTokens, List.cons_append]
    simp only [Bool.false_eq_true, ↓reduceIte, decide_true, Bool.true_or, Bool.or_true,
      hsp, htake, hdrop, leafCountToks_nnfToTokens, leafCount_ctxToPair,
      show (4 : ℕ) ≠ 5 by decide, decide_false]
    unfold nnfHeavySpine
    by_cases hboth : k < u₁.leafSize ∧ k < u₂.leafSize
    · simp only [hboth, decide_true, Bool.and_self, ↓reduceIte]
      rw [spineWalkStep_done k _ rfl]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · have hbf : (decide (k < u₁.leafSize) && decide (k < u₂.leafSize)) = false := by
        by_cases h1 : k < u₁.leafSize <;> by_cases h2 : k < u₂.leafSize <;> simp_all
      simp only [hboth, hbf, Bool.false_eq_true, ↓reduceIte]
      by_cases h1 : u₁.leafSize ≤ k
      · simp only [h1, ↓reduceIte]
        have hcomp : ctxToPair (C.comp (.andRight u₁ .hole)) =
            ((ctxToPair C).1 ++ ⟨4, 0⟩ :: nnfToTokens u₁, (ctxToPair C).2) ∧
          ctxToPair (C.comp (.orRight u₁ .hole)) =
            ((ctxToPair C).1 ++ ⟨5, 0⟩ :: nnfToTokens u₁, (ctxToPair C).2) := by
          simp [ctxToPair_comp, ctxToPair]
        by_cases hsum : C.leafSize + u₁.leafSize ≤ k
        · simp only [hsum, ↓reduceIte]
          first
          | simpa only [hcomp.1] using ih₂ (C.comp (.andRight u₁ .hole)) m' hlen2
          | simpa only [hcomp.2] using ih₂ (C.comp (.orRight u₁ .hole)) m' hlen2
        · simp only [hsum, ↓reduceIte]; rw [spineWalkStep_done k _ rfl]; simp [hcomp]
      · simp only [h1, ↓reduceIte]
        have hcomp : ctxToPair (C.comp (.andLeft .hole u₂)) =
            ((ctxToPair C).1 ++ [⟨4, 0⟩], nnfToTokens u₂ ++ (ctxToPair C).2) ∧
          ctxToPair (C.comp (.orLeft .hole u₂)) =
            ((ctxToPair C).1 ++ [⟨5, 0⟩], nnfToTokens u₂ ++ (ctxToPair C).2) := by
          simp [ctxToPair_comp, ctxToPair]
        by_cases hsum : C.leafSize + u₂.leafSize ≤ k
        · simp only [hsum, ↓reduceIte]
          first
          | simpa only [hcomp.1] using ih₁ (C.comp (.andLeft .hole u₂)) m' hlen1
          | simpa only [hcomp.2] using ih₁ (C.comp (.orLeft .hole u₂)) m' hlen1
        · simp only [hsum, ↓reduceIte]; rw [spineWalkStep_done k _ rfl]; simp [hcomp]

/-- Iterative worklist step for `macroTreeDecompToks`. -/
@[expose]
def macroDecompStep (k : ℕ) (st : List MacroTok × List MacroTok) :
    List MacroTok × List MacroTok :=
  match st.2 with
  | [] => st
  | item :: rest =>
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
        (st.1, ⟨2, []⟩ :: ⟨1, []⟩ :: ⟨0, sp.u1⟩ :: ⟨0, b1⟩ :: ⟨0, b0⟩ :: rest)

/-- Computable Polish-prefix macro-tree decomposition of an `NnfTok` formula. -/
@[expose]
def macroTreeDecompToks (k : ℕ) (toks : List NnfTok) : List MacroTok :=
  ((macroDecompStep k)^[20 * leafCountToks toks + 2] ([], [⟨0, toks⟩])).1

private theorem macroDecompStep_nil (k : ℕ) (out : List MacroTok) (m : ℕ) :
    (macroDecompStep k)^[m] (out, []) = (out, []) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply]; exact ih

private theorem simplifyNnfToks_ctx_const {n : ℕ} (C' : DMContext n) (c : Bool)
    {ctxL ctxR : List NnfTok} (hL : ctxL = (ctxToPair C').1) (hR : ctxR = (ctxToPair C').2) :
    simplifyNnfToks (ctxL ++ [⟨if c then 3 else 2, 0⟩] ++ ctxR) =
      nnfToTokens (nnfSimplify (C'.plug (.const c))) := by
  rw [hL, hR]
  have hc : [⟨if c then 3 else 2, 0⟩] = nnfToTokens (.const c : DMFormula n) := by
    cases c <;> rfl
  rw [hc, ← ctxToPair_plug, simplifyNnfToks_eq]

private theorem macroDecompStep_exact_nnf {n k : ℕ} (hk : 1 ≤ k) :
    ∀ (fuel : ℕ) (F : DMFormula n), F.leafSize ≤ fuel →
      ∀ (out rest : List MacroTok),
        ∃ s : ℕ, s ≤ max 1 (20 * F.leafSize - 10) ∧
          (macroDecompStep k)^[s] (out, ⟨0, nnfToTokens F⟩ :: rest) =
            (out ++ macroTreeToTokens (nnfDecompAux k fuel F), rest) := by
  intro fuel
  induction fuel with
  | zero =>
    intro F hF out rest
    refine ⟨1, le_max_left _ _, ?_⟩
    simp only [Function.iterate_one, macroDecompStep, nnfDecompAux, macroTreeToTokens,
      leafCountToks_nnfToTokens, show F.leafSize ≤ 2 * k by omega, ↓reduceIte, decide_true,
      Bool.or_true]
  | succ fuel ih =>
    intro F hF out rest
    by_cases hsmall : F.leafSize ≤ 2 * k
    · refine ⟨1, le_max_left _ _, ?_⟩
      simp only [Function.iterate_one, macroDecompStep, nnfDecompAux, hsmall, ↓reduceIte,
        macroTreeToTokens, leafCountToks_nnfToTokens, decide_true, Bool.or_true]
    · have hsp_spec := nnfHeavySpine_spec hk F .hole (by simp) (by simp; omega)
      have hwalk :
          let st := heavySpineToks k (nnfToTokens F)
          st.done = true ∧
          match nnfHeavySpine k F .hole with
          | .branch C' isOr u₁ u₂ =>
            st.isBranch = true ∧ st.isOr = isOr ∧
            st.ctxL = (ctxToPair C').1 ∧ st.ctxR = (ctxToPair C').2 ∧
            st.u1 = nnfToTokens u₁ ∧ st.u2 = nnfToTokens u₂
          | .cut C' v =>
            st.isBranch = false ∧
            st.ctxL = (ctxToPair C').1 ∧ st.ctxR = (ctxToPair C').2 ∧
            st.u1 = nnfToTokens v :=
        heavySpineToks_match (k := k) F .hole (nnfToTokens F).length le_rfl
      have h1step : macroDecompStep k (out, ⟨0, nnfToTokens F⟩ :: rest) =
          let sp := heavySpineToks k (nnfToTokens F)
          let b0 := simplifyNnfToks (sp.ctxL ++ [⟨2, 0⟩] ++ sp.ctxR)
          let b1 := simplifyNnfToks (sp.ctxL ++ [⟨3, 0⟩] ++ sp.ctxR)
          if sp.isBranch then
            let opTok : MacroTok := if sp.isOr then ⟨2, []⟩ else ⟨1, []⟩
            (out, ⟨2, []⟩ :: ⟨1, []⟩ :: opTok :: ⟨0, sp.u1⟩ :: ⟨0, sp.u2⟩ ::
              ⟨0, b1⟩ :: ⟨0, b0⟩ :: rest)
          else
            (out, ⟨2, []⟩ :: ⟨1, []⟩ :: ⟨0, sp.u1⟩ :: ⟨0, b1⟩ :: ⟨0, b0⟩ :: rest) := by
        simp [macroDecompStep, leafCountToks_nnfToTokens, hsmall]
      dsimp only [nnfDecompAux]
      rw [ite_eq_right hsmall]
      cases hres : nnfHeavySpine k F .hole with
      | branch C' isOr u₁ u₂ =>
        rw [hres] at hsp_spec hwalk
        obtain ⟨heq, hC', hu₁, hu₂⟩ := hsp_spec
        obtain ⟨_, hbr, hor, hL, hR, hu1_eq, hu2_eq⟩ := hwalk
        have hFleaf : F.leafSize = C'.leafSize + u₁.leafSize + u₂.leafSize := by
          change F = _ at heq
          rw [heq, DMContext.leafSize_plug]; cases isOr <;> simp <;> omega
        have hb0 := simplifyNnfToks_ctx_const C' false hL hR
        have hb1 := simplifyNnfToks_ctx_const C' true hL hR
        simp only [Bool.false_eq_true, ↓reduceIte] at hb0 hb1
        have hb0_sz : (nnfSimplify (C'.plug (.const false))).leafSize ≤ 2 * k :=
          (leafSize_nnfSimplify_le _).trans (by simp; omega)
        have hb1_sz : (nnfSimplify (C'.plug (.const true))).leafSize ≤ 2 * k :=
          (leafSize_nnfSimplify_le _).trans (by simp; omega)
        let opTok : MacroTok := if isOr then ⟨2, []⟩ else ⟨1, []⟩
        have hop_ne : opTok.tag ≠ 0 := by cases isOr <;> decide
        obtain ⟨s₁, hs₁, hit₁⟩ := ih u₁ (by omega)
          (out ++ [⟨2, []⟩, ⟨1, []⟩, opTok])
          (⟨0, nnfToTokens u₂⟩ :: ⟨0, nnfToTokens (nnfSimplify (C'.plug (.const true)))⟩ ::
            ⟨0, nnfToTokens (nnfSimplify (C'.plug (.const false)))⟩ :: rest)
        obtain ⟨s₂, hs₂, hit₂⟩ := ih u₂ (by omega)
          (out ++ [⟨2, []⟩, ⟨1, []⟩, opTok] ++ macroTreeToTokens (nnfDecompAux k fuel u₁))
          (⟨0, nnfToTokens (nnfSimplify (C'.plug (.const true)))⟩ ::
            ⟨0, nnfToTokens (nnfSimplify (C'.plug (.const false)))⟩ :: rest)
        refine ⟨1 + 3 + s₁ + s₂ + 2, by omega, ?_⟩
        rw [show 1 + 3 + s₁ + s₂ + 2 = 2 + (s₂ + (s₁ + (3 + 1))) by omega,
          Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_add_apply,
          Function.iterate_add_apply, Function.iterate_one, h1step]
        dsimp only
        rw [hbr, hor, hu1_eq, hu2_eq, hb0, hb1]
        simp only [↓reduceIte]
        have h3 : (macroDecompStep k)^[3]
            (out, ⟨2, []⟩ :: ⟨1, []⟩ :: opTok :: ⟨0, nnfToTokens u₁⟩ :: ⟨0, nnfToTokens u₂⟩ ::
              ⟨0, nnfToTokens (nnfSimplify (C'.plug (.const true)))⟩ ::
              ⟨0, nnfToTokens (nnfSimplify (C'.plug (.const false)))⟩ :: rest) =
            (out ++ [⟨2, []⟩, ⟨1, []⟩, opTok], ⟨0, nnfToTokens u₁⟩ :: ⟨0, nnfToTokens u₂⟩ ::
              ⟨0, nnfToTokens (nnfSimplify (C'.plug (.const true)))⟩ ::
              ⟨0, nnfToTokens (nnfSimplify (C'.plug (.const false)))⟩ :: rest) := by
          simp only [Function.iterate_succ_apply, Function.iterate_zero, id_eq,
            macroDecompStep, hop_ne, ne_eq, Nat.reduceEqDiff, not_false_eq_true, decide_true,
            Bool.true_or, ↓reduceIte, List.append_assoc, List.cons_append, List.nil_append]
        rw [h3, hit₁, hit₂]
        simp only [Function.iterate_succ_apply, Function.iterate_zero, id_eq,
          macroDecompStep, leafCountToks_nnfToTokens, hb1_sz, hb0_sz, decide_true, Bool.or_true,
          ↓reduceIte]
        cases isOr <;> simp [opTok, macroTreeToTokens, List.append_assoc]
      | cut C' v =>
        rw [hres] at hsp_spec hwalk
        obtain ⟨heq, hClo, hChi⟩ := hsp_spec
        obtain ⟨_, hbr, hL, hR, hv_eq⟩ := hwalk
        have hFleaf : F.leafSize = C'.leafSize + v.leafSize := by
          change F = _ at heq
          rw [heq, DMContext.leafSize_plug]
        have hb0 := simplifyNnfToks_ctx_const C' false hL hR
        have hb1 := simplifyNnfToks_ctx_const C' true hL hR
        simp only [Bool.false_eq_true, ↓reduceIte] at hb0 hb1
        have hb0_sz : (nnfSimplify (C'.plug (.const false))).leafSize ≤ 2 * k :=
          (leafSize_nnfSimplify_le _).trans (by simp; omega)
        have hb1_sz : (nnfSimplify (C'.plug (.const true))).leafSize ≤ 2 * k :=
          (leafSize_nnfSimplify_le _).trans (by simp; omega)
        obtain ⟨sv, hsv, hitv⟩ := ih v (by omega)
          (out ++ [⟨2, []⟩, ⟨1, []⟩])
          (⟨0, nnfToTokens (nnfSimplify (C'.plug (.const true)))⟩ ::
            ⟨0, nnfToTokens (nnfSimplify (C'.plug (.const false)))⟩ :: rest)
        refine ⟨1 + 2 + sv + 2, by omega, ?_⟩
        rw [show 1 + 2 + sv + 2 = 2 + (sv + (2 + 1)) by omega,
          Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_add_apply,
          Function.iterate_one, h1step]
        dsimp only
        rw [hbr, hv_eq, hb0, hb1]
        simp only [Bool.false_eq_true, ↓reduceIte]
        have h2 : (macroDecompStep k)^[2]
            (out, ⟨2, []⟩ :: ⟨1, []⟩ :: ⟨0, nnfToTokens v⟩ ::
              ⟨0, nnfToTokens (nnfSimplify (C'.plug (.const true)))⟩ ::
              ⟨0, nnfToTokens (nnfSimplify (C'.plug (.const false)))⟩ :: rest) =
            (out ++ [⟨2, []⟩, ⟨1, []⟩], ⟨0, nnfToTokens v⟩ ::
              ⟨0, nnfToTokens (nnfSimplify (C'.plug (.const true)))⟩ ::
              ⟨0, nnfToTokens (nnfSimplify (C'.plug (.const false)))⟩ :: rest) := by
          simp only [Function.iterate_succ_apply, Function.iterate_zero, id_eq,
            macroDecompStep, ne_eq, Nat.reduceEqDiff, not_false_eq_true, decide_true,
            Bool.true_or, ↓reduceIte, List.append_assoc, List.cons_append, List.nil_append]
        rw [h2, hitv]
        simp only [Function.iterate_succ_apply, Function.iterate_zero, id_eq,
          macroDecompStep, leafCountToks_nnfToTokens, hb1_sz, hb0_sz, decide_true, Bool.or_true,
          ↓reduceIte]
        simp [macroTreeToTokens, List.append_assoc]

theorem macroTreeDecompToks_eq {n k : ℕ} (hk : 1 ≤ k) (F : DMFormula n) :
    macroTreeDecompToks k (nnfToTokens F) = macroTreeToTokens (nnfDecomp k F) := by
  unfold macroTreeDecompToks nnfDecomp
  rw [leafCountToks_nnfToTokens]
  obtain ⟨s, hs, hit⟩ := macroDecompStep_exact_nnf hk F.leafSize F le_rfl [] []
  rw [show 20 * F.leafSize + 2 = (20 * F.leafSize + 2 - s) + s by omega,
    Function.iterate_add_apply, hit, List.nil_append, macroDecompStep_nil]

theorem leafSize_nnfRestrict_le {n : ℕ} (ρ : PartialAssignment (Fin n)) (G : DMFormula n) :
    (nnfRestrict ρ G).leafSize ≤ G.leafSize := by
  induction G with
  | const _ => simp [nnfRestrict]
  | lit i p => cases hρ : ρ i <;> simp [nnfRestrict, hρ]
  | and A B ihA ihB => simp only [nnfRestrict, DMFormula.leafSize_and]; omega
  | or A B ihA ihB => simp only [nnfRestrict, DMFormula.leafSize_or]; omega

theorem nnfLeafCountVar_nnfRestrict_eq_zero {n : ℕ} (ρ : PartialAssignment (Fin n))
    {i : Fin n} (hi : ρ i ≠ none) (G : DMFormula n) :
    nnfLeafCountVar i (nnfRestrict ρ G) = 0 := by
  induction G with
  | const _ => simp [nnfRestrict, nnfLeafCountVar]
  | lit j p =>
    by_cases hji : j = i
    · subst hji
      cases hρ : ρ j with
      | none => exact absurd hρ hi
      | some b => simp [nnfRestrict, hρ, nnfLeafCountVar]
    · cases hρ : ρ j <;> simp [nnfRestrict, hρ, nnfLeafCountVar, hji]
  | and A B ihA ihB => simp [nnfRestrict, nnfLeafCountVar, ihA, ihB]
  | or A B ihA ihB => simp [nnfRestrict, nnfLeafCountVar, ihA, ihB]

private theorem nnfLeafCountVar_pos_of_mem_varsOfNnfToks {n u : ℕ} (hult : u < n)
    (F : DMFormula n) (hu : u ∈ varsOfNnfToks (nnfToTokens F)) :
    0 < nnfLeafCountVar ⟨u, hult⟩ F := by
  rw [mem_varsOfNnfToks_iff] at hu
  obtain ⟨t, ht, htg, htu⟩ := hu
  induction F with
  | const c =>
    cases c <;> simp only [nnfToTokens, List.mem_singleton] at ht <;> subst ht <;> simp at htg
  | lit j p =>
    cases p <;> simp only [nnfToTokens, List.mem_singleton] at ht <;> subst ht <;>
      · have hji : j = ⟨u, hult⟩ := Fin.ext htu
        simp [nnfLeafCountVar, hji]
  | and A B ihA ihB | or A B ihA ihB =>
    simp only [nnfToTokens, List.cons_append, List.mem_cons, List.mem_append] at ht
    rcases ht with rfl | hA | hB
    · simp at htg
    · have := ihA hA; simp only [nnfLeafCountVar]; omega
    · have := ihB hB; simp only [nnfLeafCountVar]; omega

/-- Reassemble a macro-tree under restriction `rho` by canonicalizing each leaf component in
`table`, flattening back to Polish-prefix `NnfTok`, and simplifying constants. -/
@[expose]
def reassembleMacroTree (v : ℕ) (table : List MinNnfEntry)
    (rho : List (ℕ × Bool)) (mt : List MacroTok) : List NnfTok :=
  simplifyNnfToks (mt.flatMap fun tok =>
    if tok.tag = 0 then canonWithTable v table (restrictNnfToks rho tok.comp)
    else if tok.tag = 1 then [⟨4, 0⟩]
    else [⟨5, 0⟩])

theorem reassembleMacroTree_spec {n v cap : ℕ} (hv : 1 ≤ v)
    (hcap : (2 * v + 5) ^ (2 * v + 1) ≤ cap)
    (ρ : PartialAssignment (Fin n)) (rho : List (ℕ × Bool))
    (hrho : ∀ i : Fin n, (rho.find? fun p => decide (p.1 = i.val)).map Prod.snd = ρ i)
    (M : MacroTree n) (hMsz : ∀ G ∈ M.leaves, G.leafSize ≤ v) :
    ∃ H : DMFormula n,
      reassembleMacroTree v (buildMinNnfTable v cap) rho (macroTreeToTokens M) = nnfToTokens H ∧
      (∀ x : BitString n, H.eval x = M.eval (ρ.fill x)) ∧
      H.leafSize ≤ (M.leaves.map fun G => Boolean.formulaSize (G.eval ∘ ρ.fill)).sum ∧
      ((∃ c, H = .const c) ∨ H.NoConst) ∧
      ∀ i : Fin n, nnfLeafCountVar i H ≠ 0 → ρ i = none := by
  classical
  have hleaf : ∀ G : DMFormula n, G.leafSize ≤ v →
      ∃ HG : DMFormula n,
        canonWithTable v (buildMinNnfTable v cap) (restrictNnfToks rho (nnfToTokens G)) =
          nnfToTokens HG ∧
        HG.eval = G.eval ∘ ρ.fill ∧
        HG.leafSize = Boolean.formulaSize (G.eval ∘ ρ.fill) ∧
        ∀ i : Fin n, nnfLeafCountVar i HG ≠ 0 → ρ i = none := by
    intro G hGv
    let Gr := nnfSimplify (nnfRestrict ρ G)
    have hGr_ev : Gr.eval = G.eval ∘ ρ.fill := funext fun x =>
      (eval_nnfSimplify _ x).trans (eval_nnfRestrict ρ G x)
    have hGr_le : Gr.leafSize ≤ v :=
      (leafSize_nnfSimplify_le _).trans ((leafSize_nnfRestrict_le ρ G).trans hGv)
    obtain ⟨HG, hHG_tok, _, hHG_ev, hHG_sz, _, hHG_vars⟩ :=
      canonWithTable_spec hv hcap Gr hGr_le
    refine ⟨HG, ?_, hHG_ev.trans hGr_ev, hHG_sz.trans (congrArg Boolean.formulaSize hGr_ev),
      fun i hi => ?_⟩
    · rw [restrictNnfToks_eq ρ rho hrho G]; exact hHG_tok
    · have hmem := hHG_vars i hi
      by_contra hne
      have h0 : nnfLeafCountVar i Gr = 0 :=
        Nat.le_zero.1 ((nnfLeafCountVar_simplify_le i _).trans
          (by rw [nnfLeafCountVar_nnfRestrict_eq_zero ρ hne G]))
      have hpos := nnfLeafCountVar_pos_of_mem_varsOfNnfToks i.isLt Gr hmem
      simp only [Fin.eta] at hpos; omega
  let pick (G : DMFormula n) : DMFormula n :=
    if h : G.leafSize ≤ v then Classical.choose (hleaf G h) else G
  let raw : DMFormula n := M.flattenWith pick
  have hflat : ((macroTreeToTokens M).flatMap fun tok =>
      if tok.tag = 0 then canonWithTable v (buildMinNnfTable v cap) (restrictNnfToks rho tok.comp)
      else if tok.tag = 1 then [⟨4, 0⟩]
      else [⟨5, 0⟩]) = nnfToTokens raw := by
    dsimp only [raw]
    clear raw
    induction M with
    | leaf G =>
      have hGv : G.leafSize ≤ v := hMsz G (by simp [MacroTree.leaves])
      simp only [macroTreeToTokens, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        ↓reduceIte, MacroTree.flattenWith, pick, hGv, ↓reduceDIte]
      exact (Classical.choose_spec (hleaf G hGv)).1
    | and L R ihL ihR =>
      simp only [macroTreeToTokens, List.cons_append, List.flatMap_cons, List.flatMap_append,
        show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, MacroTree.flattenWith, nnfToTokens]
      rw [ihL fun G hG => hMsz G (by simp [MacroTree.leaves, hG]),
        ihR fun G hG => hMsz G (by simp [MacroTree.leaves, hG])]
      rfl
    | or L R ihL ihR =>
      simp only [macroTreeToTokens, List.cons_append, List.flatMap_cons, List.flatMap_append,
        show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte,
        MacroTree.flattenWith, nnfToTokens]
      rw [ihL fun G hG => hMsz G (by simp [MacroTree.leaves, hG]),
        ihR fun G hG => hMsz G (by simp [MacroTree.leaves, hG])]
      rfl
  refine ⟨nnfSimplify raw, ?_, ?_, ?_, nnfSimplify_const_or_noConst raw, ?_⟩
  · rw [reassembleMacroTree, hflat, simplifyNnfToks_eq]
  · intro x
    rw [eval_nnfSimplify]
    have haux : ∀ T : MacroTree n, (∀ G ∈ T.leaves, G.leafSize ≤ v) →
        (T.flattenWith pick).eval x = T.eval (ρ.fill x) := by
      intro T
      induction T with
      | leaf G =>
        intro hT
        have hGv := hT G (by simp [MacroTree.leaves])
        simp only [MacroTree.flattenWith, MacroTree.eval, pick, hGv, ↓reduceDIte]
        exact congrFun (Classical.choose_spec (hleaf G hGv)).2.1 x
      | and L R ihL ihR =>
        intro hT
        simp only [MacroTree.flattenWith, DMFormula.eval_and, MacroTree.eval]
        rw [ihL fun G hG => hT G (by simp [MacroTree.leaves, hG]),
          ihR fun G hG => hT G (by simp [MacroTree.leaves, hG])]
      | or L R ihL ihR =>
        intro hT
        simp only [MacroTree.flattenWith, DMFormula.eval_or, MacroTree.eval]
        rw [ihL fun G hG => hT G (by simp [MacroTree.leaves, hG]),
          ihR fun G hG => hT G (by simp [MacroTree.leaves, hG])]
    exact haux M hMsz
  · refine (leafSize_nnfSimplify_le raw).trans ?_
    rw [MacroTree.leafSize_flattenWith]
    have hmap : M.leaves.map (fun G => (pick G).leafSize) =
        M.leaves.map (fun G => Boolean.formulaSize (G.eval ∘ ρ.fill)) :=
      List.map_congr_left fun G hG => by
        have hGv := hMsz G hG
        simp only [pick, hGv, ↓reduceDIte]
        exact (Classical.choose_spec (hleaf G hGv)).2.2.1
    rw [hmap]
  · intro i hi
    have hraw_ne : nnfLeafCountVar i raw ≠ 0 := by
      have := nnfLeafCountVar_simplify_le i raw; omega
    have haux : ∀ T : MacroTree n, (∀ G ∈ T.leaves, G.leafSize ≤ v) →
        nnfLeafCountVar i (T.flattenWith pick) ≠ 0 → ρ i = none := by
      intro T
      induction T with
      | leaf G =>
        intro hT hne
        have hGv := hT G (by simp [MacroTree.leaves])
        simp only [MacroTree.flattenWith, pick, hGv, ↓reduceDIte] at hne
        exact (Classical.choose_spec (hleaf G hGv)).2.2.2 i hne
      | and L R ihL ihR =>
        intro hT hne
        simp only [MacroTree.flattenWith, nnfLeafCountVar] at hne
        by_cases hL : nnfLeafCountVar i (L.flattenWith pick) ≠ 0
        · exact ihL (fun G hG => hT G (by simp [MacroTree.leaves, hG])) hL
        · exact ihR (fun G hG => hT G (by simp [MacroTree.leaves, hG])) (by omega)
      | or L R ihL ihR =>
        intro hT hne
        simp only [MacroTree.flattenWith, nnfLeafCountVar] at hne
        by_cases hL : nnfLeafCountVar i (L.flattenWith pick) ≠ 0
        · exact ihL (fun G hG => hT G (by simp [MacroTree.leaves, hG])) hL
        · exact ihR (fun G hG => hT G (by simp [MacroTree.leaves, hG])) (by omega)
    exact haux M hMsz hraw_ne

/-- All length-`r` ternary lists over `{0, 1, 2}` (`0` = free, `1` = `false`, `2` = `true`). -/
@[expose]
def ternEnum : ℕ → List (List ℕ)
  | 0 => [[]]
  | r + 1 => (ternEnum r).flatMap fun s => [0 :: s, 1 :: s, 2 :: s]

theorem length_ternEnum (r : ℕ) : (ternEnum r).length = 3 ^ r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp [ternEnum, List.length_flatMap, ih, pow_succ]

theorem mem_ternEnum_iff {r : ℕ} {t : List ℕ} :
    t ∈ ternEnum r ↔ t.length = r ∧ ∀ c ∈ t, c = 0 ∨ c = 1 ∨ c = 2 := by
  induction r generalizing t with
  | zero =>
    simp only [ternEnum, List.mem_singleton]
    constructor
    · rintro rfl; simp
    · rintro ⟨hlen, _⟩; exact List.eq_nil_of_length_eq_zero hlen
  | succ r ih =>
    simp only [ternEnum, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨s, hs, rfl | rfl | rfl⟩
      · obtain ⟨hsl, hsc⟩ := ih.1 hs
        refine ⟨by simp [hsl], fun c hc => ?_⟩
        rcases List.mem_cons.1 hc with rfl | hcs
        · exact Or.inl rfl
        · exact hsc c hcs
      · obtain ⟨hsl, hsc⟩ := ih.1 hs
        refine ⟨by simp [hsl], fun c hc => ?_⟩
        rcases List.mem_cons.1 hc with rfl | hcs
        · exact Or.inr (Or.inl rfl)
        · exact hsc c hcs
      · obtain ⟨hsl, hsc⟩ := ih.1 hs
        refine ⟨by simp [hsl], fun c hc => ?_⟩
        rcases List.mem_cons.1 hc with rfl | hcs
        · exact Or.inr (Or.inr rfl)
        · exact hsc c hcs
    · rintro ⟨hlen, hc⟩
      cases t with
      | nil => simp at hlen
      | cons a s =>
        have ha := hc a (List.mem_cons_self ..)
        have hs : s ∈ ternEnum r := ih.2 ⟨by simpa using hlen,
          fun c hcs => hc c (List.mem_cons_of_mem _ hcs)⟩
        rcases ha with rfl | rfl | rfl
        · exact ⟨s, hs, Or.inl rfl⟩
        · exact ⟨s, hs, Or.inr (Or.inl rfl)⟩
        · exact ⟨s, hs, Or.inr (Or.inr rfl)⟩

private theorem nodup_ternEnum (r : ℕ) : (ternEnum r).Nodup := by
  induction r with
  | zero => simp [ternEnum]
  | succ r ih =>
    simp only [ternEnum, List.nodup_flatMap]
    refine ⟨fun s _ => by simp, ?_⟩
    exact ih.imp_of_mem fun {s₁ s₂} _ _ hne a ha₁ ha₂ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha₁ ha₂
      rcases ha₁ with rfl | rfl | rfl <;> rcases ha₂ with h | h | h <;>
        cases h <;> exact hne rfl

/-- Convert a local ternary code list on `us` into a variable-assignment list `List (ℕ × Bool)`. -/
@[expose]
def ternToPartial (us t : List ℕ) : List (ℕ × Bool) :=
  (us.zip t).flatMap fun p =>
    if p.2 = 1 then [(p.1, false)]
    else if p.2 = 2 then [(p.1, true)]
    else []

/-- Exact integer single-coordinate weight under `p_step = 2 ^ (-a)` (scaled by `2 ^ (a + 1)`),
conditioned on previous free/fixed decisions `dec : List (ℕ × Bool)`. -/
@[expose]
def coordWeight (a : ℕ) (dec : List (ℕ × Bool)) (u c : ℕ) : ℕ :=
  match dec.find? fun p => decide (p.1 = u) with
  | some (_, true) => if c = 0 then 2 ^ (a + 1) else 0
  | some (_, false) => if c = 0 then 0 else 2 ^ a
  | none => if c = 0 then 2 else 2 ^ a - 1

/-- Product of `coordWeight` over `(u, c) ∈ us.zip t`. -/
@[expose]
def ternWeight (a : ℕ) (us : List ℕ) (dec : List (ℕ × Bool)) (t : List ℕ) : ℕ :=
  ((us.zip t).map fun p => coordWeight a dec p.1 p.2).prod

/-- Exact integer martingale identity on `ternWeight`: for any undecided variable `u` and any
duplicate-free local variable list `us`,
`ternWeight (u=free) + (2 ^ a - 1) * ternWeight (u=fixed) = 2 ^ a * ternWeight`. -/
private theorem ternWeight_martingale {a : ℕ} {u : ℕ} {dec : List (ℕ × Bool)}
    (hu : ∀ p ∈ dec, p.1 ≠ u) :
    ∀ {us t : List ℕ}, us.Nodup → t.length = us.length → (∀ c ∈ t, c = 0 ∨ c = 1 ∨ c = 2) →
      ternWeight a us ((u, true) :: dec) t + (2 ^ a - 1) * ternWeight a us ((u, false) :: dec) t =
        2 ^ a * ternWeight a us dec t := by
  have hpow : 1 ≤ 2 ^ a := Nat.one_le_two_pow
  have hno_u : ∀ (b : Bool) (us t : List ℕ), u ∉ us →
      ternWeight a us ((u, b) :: dec) t = ternWeight a us dec t := by
    intro b us t hnot
    unfold ternWeight
    congr 1
    refine List.map_congr_left fun p hp => ?_
    have hp1 : p.1 ∈ us := List.of_mem_zip hp |>.1
    have hne : p.1 ≠ u := fun h => hnot (h ▸ hp1)
    simp only [coordWeight, List.find?_cons, show decide (u = p.1) = false from
      decide_eq_false (Ne.symm hne)]
  intro us
  induction us with
  | nil =>
    intro t _ ht _
    cases t with
    | nil => simp only [ternWeight, List.zip_nil_left, List.map_nil, List.prod_nil]; omega
    | cons _ _ => simp at ht
  | cons v us' ih =>
    intro t hnd ht hc
    cases t with
    | nil => simp at ht
    | cons c t' =>
      rw [List.nodup_cons] at hnd
      have ht' : t'.length = us'.length := by simpa using ht
      have hc0 := hc c (List.mem_cons_self ..)
      have hc' : ∀ x ∈ t', x = 0 ∨ x = 1 ∨ x = 2 := fun x hx => hc x (List.mem_cons_of_mem _ hx)
      by_cases hvu : v = u
      · subst hvu
        have htail_t := hno_u true us' t' hnd.1
        have htail_f := hno_u false us' t' hnd.1
        have hfind_none : dec.find? (fun p => decide (p.1 = v)) = none :=
          List.find?_eq_none.2 fun p hp => by simp [hu p hp]
        simp only [ternWeight] at htail_t htail_f
        simp only [ternWeight, List.zip_cons_cons, List.map_cons, List.prod_cons]
        rw [htail_t, htail_f]
        have hhead : coordWeight a ((v, true) :: dec) v c +
            (2 ^ a - 1) * coordWeight a ((v, false) :: dec) v c =
            2 ^ a * coordWeight a dec v c := by
          simp only [coordWeight, List.find?_cons, decide_true, hfind_none]
          rcases hc0 with rfl | rfl | rfl
          · simp [pow_succ]
          · simp [Nat.mul_comm]
          · simp [Nat.mul_comm]
        have hmul := congrArg (· * (List.map (fun p => coordWeight a dec p.1 p.2)
          (us'.zip t')).prod) hhead
        linarith
      · have hhead_eq : ∀ b : Bool,
            coordWeight a ((u, b) :: dec) v c = coordWeight a dec v c := fun b => by
          simp only [coordWeight, List.find?_cons, show decide (u = v) = false from
            decide_eq_false (Ne.symm hvu)]
        have hih := ih hnd.2 ht' hc'
        simp only [ternWeight, List.zip_cons_cons, List.map_cons, List.prod_cons,
          hhead_eq true, hhead_eq false] at hih ⊢
        have hmul := congrArg (coordWeight a dec v c * ·) hih
        linarith

/-- Scaled integer conditional expectation `2 ^ ((a + 1) * v) * 𝔼[L_min(G ↾ ρ) | dec]` for one
component `toks`. -/
@[expose]
def compExpScaled (v : ℕ) (table : List MinNnfEntry) (a : ℕ)
    (dec : List (ℕ × Bool)) (toks : List NnfTok) : ℕ :=
  let us := varsOfNnfToks toks
  2 ^ ((a + 1) * (v - us.length)) *
    ((ternEnum us.length).map fun t =>
      ternWeight a us dec t * canonLeafSize v table (restrictNnfToks (ternToPartial us t) toks)).sum

/-- Total scaled conditional expectation summed across all macro-tree components `comps`. -/
@[expose]
def totalExpScaled (v : ℕ) (table : List MinNnfEntry) (a : ℕ)
    (dec : List (ℕ × Bool)) (comps : List (List NnfTok)) : ℕ :=
  (comps.map (compExpScaled v table a dec)).sum

private theorem compExpScaled_martingale {v a : ℕ} (table : List MinNnfEntry)
    {u : ℕ} {dec : List (ℕ × Bool)} (hu : ∀ p ∈ dec, p.1 ≠ u) (toks : List NnfTok) :
    compExpScaled v table a ((u, true) :: dec) toks +
      (2 ^ a - 1) * compExpScaled v table a ((u, false) :: dec) toks =
      2 ^ a * compExpScaled v table a dec toks := by
  unfold compExpScaled
  dsimp only
  set us := varsOfNnfToks toks
  have hnd : us.Nodup := nodup_varsOfNnfToks toks
  have hsum : ∀ (l : List (List ℕ)), (∀ t ∈ l, t.length = us.length ∧
      ∀ c ∈ t, c = 0 ∨ c = 1 ∨ c = 2) →
      (l.map fun t => ternWeight a us ((u, true) :: dec) t *
          canonLeafSize v table (restrictNnfToks (ternToPartial us t) toks)).sum +
        (2 ^ a - 1) * (l.map fun t => ternWeight a us ((u, false) :: dec) t *
          canonLeafSize v table (restrictNnfToks (ternToPartial us t) toks)).sum =
        2 ^ a * (l.map fun t => ternWeight a us dec t *
          canonLeafSize v table (restrictNnfToks (ternToPartial us t) toks)).sum := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons t l ih =>
      intro hl
      have ht := hl t (List.mem_cons_self ..)
      have hterm := ternWeight_martingale (a := a) hu hnd ht.1 ht.2
      have hih := ih fun x hx => hl x (List.mem_cons_of_mem _ hx)
      simp only [List.map_cons, List.sum_cons]
      have hmul := congrArg (· * canonLeafSize v table
        (restrictNnfToks (ternToPartial us t) toks)) hterm
      linarith
  have hmain := hsum (ternEnum us.length) (fun t ht => mem_ternEnum_iff.1 ht)
  have hscale := congrArg (2 ^ ((a + 1) * (v - us.length)) * ·) hmain
  linarith

private theorem totalExpScaled_martingale {v a : ℕ} (table : List MinNnfEntry)
    {u : ℕ} {dec : List (ℕ × Bool)} (hu : ∀ p ∈ dec, p.1 ≠ u) (comps : List (List NnfTok)) :
    totalExpScaled v table a ((u, true) :: dec) comps +
      (2 ^ a - 1) * totalExpScaled v table a ((u, false) :: dec) comps =
      2 ^ a * totalExpScaled v table a dec comps := by
  induction comps with
  | nil => simp [totalExpScaled]
  | cons G cs ih =>
    simp only [totalExpScaled, List.map_cons, List.sum_cons] at ih ⊢
    have hG := compExpScaled_martingale (v := v) (a := a) table hu G
    linarith

/-- One scaled binomial DP row transition for `binomRow`. -/
@[expose]
def binomRowStep (a : ℕ) (row : List ℕ) : List ℕ :=
  (List.range (row.length + 1)).map fun i =>
    (if i = 0 then 0 else row.getD (i - 1) 0) + (2 ^ a - 1) * row.getD i 0

/-- Exact integer scaled binomial distribution row after `r` remaining variables. -/
@[expose]
def binomRow (a r : ℕ) : List ℕ :=
  (binomRowStep a)^[r] [1]

theorem length_binomRow (a r : ℕ) : (binomRow a r).length = r + 1 := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [binomRow, Function.iterate_succ_apply']
    change (binomRowStep a (binomRow a r)).length = r + 2
    simp [binomRowStep, ih]

theorem getD_binomRow (a r i : ℕ) :
    (binomRow a r).getD i 0 = r.choose i * (2 ^ a - 1) ^ (r - i) := by
  induction r generalizing i with
  | zero =>
    cases i with
    | zero => simp [binomRow]
    | succ i => simp [binomRow]
  | succ r ih =>
    rw [binomRow, Function.iterate_succ_apply']
    change (binomRowStep a (binomRow a r)).getD i 0 = _
    have hlen : (binomRow a r).length = r + 1 := length_binomRow a r
    by_cases hi : i < r + 2
    · rw [binomRowStep, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range (by omega), Option.map_some, Option.getD_some]
      cases i with
      | zero =>
        simp only [↓reduceIte, zero_add, ih 0, Nat.choose_zero_right, one_mul, Nat.sub_zero,
          pow_succ']
      | succ j =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, ih j, ih (j + 1)]
        by_cases hjr : j ≤ r
        · rw [Nat.choose_succ_succ]
          by_cases hjeq : j = r
          · subst hjeq
            rw [Nat.choose_eq_zero_of_lt (Nat.lt_succ_self j)]
            simp
          · have hlt : j + 1 ≤ r := by omega
            have hsub : r - j = (r - (j + 1)) + 1 := by omega
            rw [Nat.succ_sub_succ, hsub, pow_succ']
            ring
        · have h1 : r.choose j = 0 := Nat.choose_eq_zero_of_lt (by omega)
          have h2 : r.choose (j + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
          have h3 : (r + 1).choose (j + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
          rw [h1, h2, h3]; simp
    · rw [binomRowStep, List.getD_eq_getElem?_getD,
        List.getElem?_eq_none (by simp only [List.length_map, List.length_range]; omega),
        Option.getD_none, Nat.choose_eq_zero_of_lt (by omega), zero_mul]

/-- Exact integer-scaled binomial lower tail `2 ^ (a * n') * Pr[Bin(r, 2 ^ (-a)) + c < mLo]`. -/
@[expose]
def binomTailScaled (a n' c r mLo : ℕ) : ℕ :=
  2 ^ (a * (n' - r)) * ((binomRow a r).take (mLo - c)).sum

private theorem sum_take_binomRow_eq (a r k : ℕ) :
    ((binomRow a r).take k).sum =
      ∑ i ∈ Finset.range k, r.choose i * (2 ^ a - 1) ^ (r - i) := by
  have hlen : (binomRow a r).length = r + 1 := length_binomRow a r
  have haux : ∀ m : ℕ, ((binomRow a r).take m).sum =
      ∑ i ∈ Finset.range m, (binomRow a r).getD i 0 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ← ih]
      by_cases hm : m < (binomRow a r).length
      · rw [List.take_succ_eq_append_getElem hm, List.sum_append, List.sum_singleton,
          List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm, Option.getD_some]
      · rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega),
          List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none,
          Nat.add_zero]
  rw [haux k]
  exact Finset.sum_congr rfl fun i _ => getD_binomRow a r i

private theorem binomTailScaled_martingale {a n' c r mLo : ℕ} (hr : r + 1 ≤ n') :
    binomTailScaled a n' (c + 1) r mLo + (2 ^ a - 1) * binomTailScaled a n' c r mLo =
      2 ^ a * binomTailScaled a n' c (r + 1) mLo := by
  unfold binomTailScaled
  have hpow_eq : 2 ^ (a * (n' - r)) = 2 ^ a * 2 ^ (a * (n' - (r + 1))) := by
    rw [← pow_add, show a + a * (n' - (r + 1)) = a * (n' - r) by
      have : n' - r = (n' - (r + 1)) + 1 := by omega
      rw [this, Nat.mul_add, Nat.mul_one, Nat.add_comm]]
  rw [hpow_eq, sum_take_binomRow_eq, sum_take_binomRow_eq, sum_take_binomRow_eq]
  have hsum :
      (∑ i ∈ Finset.range (mLo - (c + 1)), r.choose i * (2 ^ a - 1) ^ (r - i)) +
        (2 ^ a - 1) * (∑ i ∈ Finset.range (mLo - c), r.choose i * (2 ^ a - 1) ^ (r - i)) =
      ∑ i ∈ Finset.range (mLo - c), (r + 1).choose i * (2 ^ a - 1) ^ (r + 1 - i) := by
    by_cases hmc : mLo ≤ c
    · have h1 : mLo - (c + 1) = 0 := by omega
      have h2 : mLo - c = 0 := by omega
      rw [h1, h2]; simp
    · set k := mLo - (c + 1)
      have hmc_eq : mLo - c = k + 1 := by omega
      rw [hmc_eq, Finset.sum_range_succ', Finset.sum_range_succ']
      simp only [Nat.choose_zero_right, one_mul, Nat.sub_zero, pow_succ', Nat.succ_sub_succ]
      rw [mul_add, Finset.mul_sum]
      have hmid :
          (∑ i ∈ Finset.range k, r.choose i * (2 ^ a - 1) ^ (r - i)) +
            ∑ i ∈ Finset.range k, (2 ^ a - 1) * (r.choose (i + 1) * (2 ^ a - 1) ^ (r - (i + 1))) =
          ∑ i ∈ Finset.range k, (r + 1).choose (i + 1) * (2 ^ a - 1) ^ (r - i) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Nat.choose_succ_succ]
        by_cases hir : i + 1 ≤ r
        · have hsub : r - i = (r - (i + 1)) + 1 := by omega
          rw [hsub, pow_succ']
          ring
        · have h0 : r.choose (i + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
          rw [h0]; simp
      linarith
  calc 2 ^ a * 2 ^ (a * (n' - (r + 1))) *
          (∑ i ∈ Finset.range (mLo - (c + 1)), r.choose i * (2 ^ a - 1) ^ (r - i)) +
        (2 ^ a - 1) * (2 ^ a * 2 ^ (a * (n' - (r + 1))) *
          (∑ i ∈ Finset.range (mLo - c), r.choose i * (2 ^ a - 1) ^ (r - i)))
      = 2 ^ a * 2 ^ (a * (n' - (r + 1))) *
          ((∑ i ∈ Finset.range (mLo - (c + 1)), r.choose i * (2 ^ a - 1) ^ (r - i)) +
            (2 ^ a - 1) * (∑ i ∈ Finset.range (mLo - c), r.choose i * (2 ^ a - 1) ^ (r - i))) := by
        ring
    _ = 2 ^ a * (2 ^ (a * (n' - (r + 1))) *
          ∑ i ∈ Finset.range (mLo - c), (r + 1).choose i * (2 ^ a - 1) ^ (r + 1 - i)) := by
        rw [hsum]; ring

/-- Combined exact integer potential:
`P(dec, c, rem) = W_X(dec) * D_E + 2 * B_X * D_X * W_E(c, rem)` where `D_X = 2 ^ ((a + 1) * v)`
and `D_E = 2 ^ (a * n')`. -/
@[expose]
def condPot (v : ℕ) (table : List MinNnfEntry) (a n' B_X mLo : ℕ)
    (comps : List (List NnfTok)) (dec : List (ℕ × Bool)) (c rem : ℕ) : ℕ :=
  totalExpScaled v table a dec comps * 2 ^ (a * n') +
    2 * B_X * 2 ^ ((a + 1) * v) * binomTailScaled a n' c rem mLo

private theorem condPot_martingale {v a n' B_X mLo c rem : ℕ} (hrem : rem + 1 ≤ n')
    (table : List MinNnfEntry) (comps : List (List NnfTok)) {u : ℕ} {dec : List (ℕ × Bool)}
    (hu : ∀ p ∈ dec, p.1 ≠ u) :
    condPot v table a n' B_X mLo comps ((u, true) :: dec) (c + 1) rem +
      (2 ^ a - 1) * condPot v table a n' B_X mLo comps ((u, false) :: dec) c rem =
      2 ^ a * condPot v table a n' B_X mLo comps dec c (rem + 1) := by
  unfold condPot
  have hX := totalExpScaled_martingale (v := v) (a := a) table hu comps
  have hE := binomTailScaled_martingale (a := a) (n' := n') (c := c) (r := rem) (mLo := mLo) hrem
  have h1 := congrArg (· * 2 ^ (a * n')) hX
  have h2 := congrArg (2 * B_X * 2 ^ ((a + 1) * v) * ·) hE
  linarith

/-- One greedy step of deterministic free-set selection on variable `u`. -/
@[expose]
def chooseFreeStep (v : ℕ) (table : List MinNnfEntry) (a n' B_X mLo : ℕ)
    (comps : List (List NnfTok)) (st : List (ℕ × Bool) × ℕ × ℕ) (u : ℕ) :
    List (ℕ × Bool) × ℕ × ℕ :=
  let (dec, c, rem) := st
  let rem' := rem - 1
  let pIn := condPot v table a n' B_X mLo comps ((u, true) :: dec) (c + 1) rem'
  let pOut := condPot v table a n' B_X mLo comps ((u, false) :: dec) c rem'
  if pIn ≤ pOut then ((u, true) :: dec, c + 1, rem') else ((u, false) :: dec, c, rem')

/-- Deterministic free-set selector returning `(J, fixVars)` with `J.length = mLo` (when
`vLight` has `n' ≥ mLo` variables and initial potential `< B_X * D_X * D_E`). -/
@[expose]
def chooseFreeSet (v : ℕ) (table : List MinNnfEntry) (a B_X mLo : ℕ)
    (vLight : List ℕ) (comps : List (List NnfTok)) : List ℕ × List ℕ :=
  let n' := vLight.length
  let res := vLight.foldl (chooseFreeStep v table a n' B_X mLo comps) ([], 0, n')
  let rawJ := vLight.filter fun u =>
    match res.1.find? fun p => decide (p.1 = u) with
    | some (_, true) => true
    | _ => false
  let J := rawJ.take mLo
  let fixVars := vLight.filter fun u => !(J.contains u)
  (J, fixVars)

private theorem chooseFreeStep_pot_le {v a n' B_X mLo : ℕ}
    (table : List MinNnfEntry) (comps : List (List NnfTok)) :
    ∀ (vs : List ℕ) (dec : List (ℕ × Bool)) (c rem : ℕ),
      vs.Nodup → vs.length = rem → rem ≤ n' →
      (∀ u ∈ vs, ∀ p ∈ dec, p.1 ≠ u) →
      let res := vs.foldl (chooseFreeStep v table a n' B_X mLo comps) (dec, c, rem)
      res.2.2 = 0 ∧
      res.2.1 = c + (vs.filter fun u =>
        match res.1.find? fun p => decide (p.1 = u) with
        | some (_, true) => true | _ => false).length ∧
      (∀ p ∈ res.1, p ∈ dec ∨ p.1 ∈ vs) ∧
      (∀ u ∈ vs, ∃ b : Bool, res.1.find? (fun p => decide (p.1 = u)) = some (u, b)) ∧
      condPot v table a n' B_X mLo comps res.1 res.2.1 0 ≤
        condPot v table a n' B_X mLo comps dec c rem := by
  intro vs
  induction vs with
  | nil =>
    intro dec c rem _ hlen _ _
    have hr0 : rem = 0 := hlen.symm
    subst hr0
    exact ⟨rfl, by simp, fun p hp => Or.inl hp, fun _ hu => by simp at hu, le_rfl⟩
  | cons u vs' ih =>
    intro dec c rem hnd hlen hrem hdisj
    rw [List.nodup_cons] at hnd
    have hrem_eq : rem = vs'.length + 1 := by simpa using hlen.symm
    have hrem_le : vs'.length + 1 ≤ n' := by omega
    have hu_disj : ∀ p ∈ dec, p.1 ≠ u := hdisj u (List.mem_cons_self ..)
    have hmart := condPot_martingale (v := v) (a := a) (B_X := B_X) (mLo := mLo) (c := c)
      (rem := vs'.length) hrem_le table comps hu_disj
    have hstep_le :
        let pIn := condPot v table a n' B_X mLo comps ((u, true) :: dec) (c + 1) vs'.length
        let pOut := condPot v table a n' B_X mLo comps ((u, false) :: dec) c vs'.length
        (if pIn ≤ pOut then pIn else pOut) ≤
          condPot v table a n' B_X mLo comps dec c (vs'.length + 1) := by
      dsimp only
      set pIn := condPot v table a n' B_X mLo comps ((u, true) :: dec) (c + 1) vs'.length
      set pOut := condPot v table a n' B_X mLo comps ((u, false) :: dec) c vs'.length
      have h2a : 1 ≤ 2 ^ a := Nat.one_le_two_pow
      have hsplit : ∀ x : ℕ, 2 ^ a * x = x + (2 ^ a - 1) * x := fun x => by
        have h1a : 2 ^ a = 1 + (2 ^ a - 1) := by omega
        calc 2 ^ a * x = (1 + (2 ^ a - 1)) * x := by rw [← h1a]
          _ = x + (2 ^ a - 1) * x := by rw [Nat.add_mul, Nat.one_mul]
      split_ifs with hle
      · have hle' : (2 ^ a - 1) * pIn ≤ (2 ^ a - 1) * pOut := Nat.mul_le_mul_left _ hle
        have hmul : 2 ^ a * pIn ≤
            2 ^ a * condPot v table a n' B_X mLo comps dec c (vs'.length + 1) := by
          have hs := hsplit pIn
          omega
        exact Nat.le_of_mul_le_mul_left hmul (Nat.two_pow_pos a)
      · have hmul : 2 ^ a * pOut ≤
            2 ^ a * condPot v table a n' B_X mLo comps dec c (vs'.length + 1) := by
          have hs := hsplit pOut
          omega
        exact Nat.le_of_mul_le_mul_left hmul (Nat.two_pow_pos a)
    have hdisj' : ∀ (b : Bool), ∀ w ∈ vs', ∀ p ∈ (u, b) :: dec, p.1 ≠ w := by
      intro b w hw p hp
      rcases List.mem_cons.1 hp with rfl | hp'
      · intro h
        dsimp only at h
        exact hnd.1 (h ▸ hw)
      · exact hdisj w (List.mem_cons_of_mem _ hw) p hp'
    have hfind_u : ∀ (b : Bool) (resDec : List (ℕ × Bool)),
        (∃ pref, resDec = pref ++ (u, b) :: dec ∧ ∀ p ∈ pref, p.1 ∈ vs') →
        resDec.find? (fun p => decide (p.1 = u)) = some (u, b) := by
      rintro b resDec ⟨pref, rfl, hpref⟩
      have hnone : pref.find? (fun p => decide (p.1 = u)) = none := by
        rw [List.find?_eq_none]
        intro p hp
        have hne : p.1 ≠ u := fun h => hnd.1 (h ▸ hpref p hp)
        simp [hne]
      rw [List.find?_append, hnone]
      simp
    have hprefix : ∀ (l : List ℕ) (d0 : List (ℕ × Bool)) (c0 r0 : ℕ),
        ∃ pref, (l.foldl (chooseFreeStep v table a n' B_X mLo comps) (d0, c0, r0)).1 =
          pref ++ d0 ∧ ∀ p ∈ pref, p.1 ∈ l := by
      intro l
      induction l with
      | nil =>
        intro d0 _ _
        exact ⟨[], rfl, fun _ h => by simp at h⟩
      | cons x xs ihx =>
        intro d0 c0 r0
        dsimp only [List.foldl_cons, chooseFreeStep]
        split_ifs
        · obtain ⟨pref, hEq, hmem⟩ := ihx ((x, true) :: d0) (c0 + 1) (r0 - 1)
          refine ⟨pref ++ [(x, true)], by rw [hEq, List.append_assoc]; rfl, fun p hp => ?_⟩
          rcases List.mem_append.1 hp with h1 | h2
          · exact List.mem_cons_of_mem _ (hmem p h1)
          · rw [List.mem_singleton] at h2
            exact h2 ▸ List.mem_cons_self ..
        · obtain ⟨pref, hEq, hmem⟩ := ihx ((x, false) :: d0) c0 (r0 - 1)
          refine ⟨pref ++ [(x, false)], by rw [hEq, List.append_assoc]; rfl, fun p hp => ?_⟩
          rcases List.mem_append.1 hp with h1 | h2
          · exact List.mem_cons_of_mem _ (hmem p h1)
          · rw [List.mem_singleton] at h2
            exact h2 ▸ List.mem_cons_self ..
    simp only [List.foldl_cons, chooseFreeStep, hrem_eq, Nat.add_sub_cancel]
    split_ifs with hle
    · obtain ⟨h0, hc1, hmem1, hfind1, hpot1⟩ :=
        ih ((u, true) :: dec) (c + 1) vs'.length hnd.2 rfl (by omega) (hdisj' true)
      have hfu := hfind_u true _ (hprefix vs' ((u, true) :: dec) (c + 1) vs'.length)
      refine ⟨h0, ?_, ?_, ?_, hpot1.trans (by simpa [hle] using hstep_le)⟩
      · simp only [List.filter_cons, hfu, ↓reduceIte, List.length_cons]
        omega
      · intro p hp
        rcases hmem1 p hp with h1 | h2
        · rcases List.mem_cons.1 h1 with rfl | hdec
          · exact Or.inr (List.mem_cons_self ..)
          · exact Or.inl hdec
        · exact Or.inr (List.mem_cons_of_mem _ h2)
      · intro w hw
        rcases List.mem_cons.1 hw with rfl | hw'
        · exact ⟨true, hfu⟩
        · exact hfind1 w hw'
    · obtain ⟨h0, hc1, hmem1, hfind1, hpot1⟩ :=
        ih ((u, false) :: dec) c vs'.length hnd.2 rfl (by omega) (hdisj' false)
      have hfu := hfind_u false _ (hprefix vs' ((u, false) :: dec) c vs'.length)
      refine ⟨h0, ?_, ?_, ?_, hpot1.trans (by simpa [hle] using hstep_le)⟩
      · simp only [List.filter_cons, hfu, Bool.false_eq_true, ↓reduceIte]
        exact hc1
      · intro p hp
        rcases hmem1 p hp with h1 | h2
        · rcases List.mem_cons.1 h1 with rfl | hdec
          · exact Or.inr (List.mem_cons_self ..)
          · exact Or.inl hdec
        · exact Or.inr (List.mem_cons_of_mem _ h2)
      · intro w hw
        rcases List.mem_cons.1 hw with rfl | hw'
        · exact ⟨false, hfu⟩
        · exact hfind1 w hw'

/-- Partial assignment induced by setting `fixVars[j]` to `z j` (`j : Fin fixVars.length`) and
leaving all other coordinates of `Fin n` free. -/
@[expose]
def partialOfFixList (n : ℕ) (fixVars : List ℕ) (z : BitString fixVars.length) :
    PartialAssignment (Fin n) :=
  fun i =>
    if h : i.val ∈ fixVars then
      some (z ⟨fixVars.idxOf i.val, List.idxOf_lt_length_of_mem h⟩)
    else none

/-- Association list `(fixVars[j], z j)` corresponding to `partialOfFixList`. -/
@[expose]
def assocOfFixList (fixVars : List ℕ) (z : List Bool) : List (ℕ × Bool) :=
  fixVars.zip z

theorem find?_assocOfFixList {n : ℕ} {fixVars : List ℕ} (hnd : fixVars.Nodup)
    (z : BitString fixVars.length) (i : Fin n) :
    ((assocOfFixList fixVars (List.ofFn z)).find? fun p => decide (p.1 = i.val)).map Prod.snd =
      partialOfFixList n fixVars z i := by
  unfold assocOfFixList partialOfFixList
  by_cases hi : i.val ∈ fixVars
  · simp only [hi, ↓reduceDIte]
    have hidx : fixVars.idxOf i.val < fixVars.length := List.idxOf_lt_length_of_mem hi
    have hlen : (fixVars.zip (List.ofFn z)).length = fixVars.length := by simp
    have hmem : (i.val, z ⟨fixVars.idxOf i.val, hidx⟩) ∈ fixVars.zip (List.ofFn z) := by
      have hget : (fixVars.zip (List.ofFn z))[fixVars.idxOf i.val]'(by omega) =
          (i.val, z ⟨fixVars.idxOf i.val, hidx⟩) := by
        simp [List.getElem_zip, List.getElem_idxOf]
      rw [← hget]
      exact List.getElem_mem _
    cases hf : (fixVars.zip (List.ofFn z)).find? (fun p => decide (p.1 = i.val)) with
    | none =>
      have := List.find?_eq_none.1 hf _ hmem
      simp at this
    | some p =>
      have hpmem := List.mem_of_find?_eq_some hf
      have hp1 : p.1 = i.val := of_decide_eq_true (List.find?_eq_some_iff_append.1 hf).1
      obtain ⟨k, hk, hpk⟩ := List.mem_iff_getElem.1 hpmem
      have hk' : k < fixVars.length := by omega
      simp only [List.getElem_zip, List.getElem_ofFn] at hpk
      have hfk : fixVars[k]'hk' = i.val := by
        have := congrArg Prod.fst hpk; dsimp only at this; rw [this, hp1]
      have hk_eq : k = fixVars.idxOf i.val := by
        rw [← hfk, hnd.idxOf_getElem]
      have hp2 : p.2 = z ⟨fixVars.idxOf i.val, hidx⟩ := by
        have := congrArg Prod.snd hpk; dsimp only at this
        rw [← this]; congr 1; exact Fin.ext hk_eq
      simp [hp2]
  · simp only [hi, ↓reduceDIte]
    rw [List.find?_eq_none.2]
    · rfl
    · intro p hp
      have hp1 : p.1 ∈ fixVars := (List.of_mem_zip hp).1
      simp only [decide_eq_true_eq]
      exact fun h => hi (h ▸ hp1)

/-- **McDiarmid bounded-differences tail bound** for `f(z) = ∑ G ∈ M.leaves, formulaSize (G ↾ z)`
on the uniform cube `BitString fixVars.length`: directly specializes
`Cslib.BitString.card_filter_expect_add_le_le` using component size `≤ v` and total variable
multiplicity `≤ 2 * d_max` in `M`. -/
private theorem card_filter_bad_fix_le {n v dMax L : ℕ} (M : MacroTree n)
    (hMsz : ∀ G ∈ M.leaves, G.leafSize ≤ v)
    (fixVars : List ℕ) (hfix_lt : ∀ u ∈ fixVars, u < n)
    (hdeg : ∀ j : Fin fixVars.length,
      (M.leaves.map (nnfLeafCountVar ⟨fixVars[j.val], hfix_lt _ (List.getElem_mem j.isLt)⟩)).sum ≤
        2 * dMax)
    (hsum_deg : ∑ j : Fin fixVars.length,
      (M.leaves.map (nnfLeafCountVar ⟨fixVars[j.val], hfix_lt _ (List.getElem_mem j.isLt)⟩)).sum ≤
        2 * L)
    {t : ℝ} (ht : 0 ≤ t) :
    let score : BitString fixVars.length → ℝ := fun z =>
      ((M.leaves.map fun G =>
        Boolean.formulaSize (G.eval ∘ (partialOfFixList n fixVars z).fill)).sum : ℝ)
    (#{z : BitString fixVars.length | (𝔼 y, score y) + t ≤ score z} : ℝ) ≤
      2 ^ fixVars.length *
        Real.exp (-(2 * t ^ 2 / ((v : ℝ) ^ 2 * (4 * (dMax : ℝ) * (L : ℝ))))) := by
  intro score
  let c : Fin fixVars.length → ℝ := fun j =>
    (v : ℝ) * ((M.leaves.map
      (nnfLeafCountVar ⟨fixVars[j.val], hfix_lt _ (List.getElem_mem j.isLt)⟩)).sum : ℝ)
  have hbd :
      Probability.HasBoundedDifferences (α := fun _ : Fin fixVars.length => Bool) score c := by
    intro z j b
    let u : Fin n := ⟨fixVars[j.val], hfix_lt _ (List.getElem_mem j.isLt)⟩
    have hfill_eq : ∀ (G : DMFormula n), nnfLeafCountVar u G = 0 →
        G.eval ∘ (partialOfFixList n fixVars (update z j b)).fill =
          G.eval ∘ (partialOfFixList n fixVars z).fill := by
      intro G hG0
      funext x
      have hdep : DependsOn G.eval ({u}ᶜ : Finset (Fin n)) :=
        dependsOn_nnf_of_leafCount_zero fun i hi => by
          have : i = u := by simpa using hi
          exact this ▸ hG0
      refine hdep fun i hi => ?_
      have hiu : i ≠ u := by simpa using hi
      have hρeq : partialOfFixList n fixVars (update z j b) i = partialOfFixList n fixVars z i := by
        unfold partialOfFixList
        by_cases hm : i.val ∈ fixVars
        · simp only [hm, ↓reduceDIte]
          have hne :
              (⟨fixVars.idxOf i.val, List.idxOf_lt_length_of_mem hm⟩ :
                Fin fixVars.length) ≠ j := by
            intro heq
            have hval : fixVars.idxOf i.val = j.val := congrArg Fin.val heq
            apply hiu
            ext
            dsimp only [u]
            calc i.val = fixVars[fixVars.idxOf i.val]'(List.idxOf_lt_length_of_mem hm) :=
                  (List.getElem_idxOf _).symm
              _ = fixVars[j.val] := by simp only [hval]
          rw [update_of_ne hne]
        · simp [hm]
      simp [PartialAssignment.fill, hρeq]
    have hdiff_list : ∀ (Gs : List (DMFormula n)), (∀ G ∈ Gs, G.leafSize ≤ v) →
        |((Gs.map fun G =>
            Boolean.formulaSize
              (G.eval ∘ (partialOfFixList n fixVars (update z j b)).fill)).sum : ℝ) -
          ((Gs.map fun G =>
            Boolean.formulaSize (G.eval ∘ (partialOfFixList n fixVars z).fill)).sum : ℝ)| ≤
        (v : ℝ) * ((Gs.map (nnfLeafCountVar u)).sum : ℝ) := by
      intro Gs
      induction Gs with
      | nil => intro _; simp
      | cons G Gs ih =>
        intro hGsz
        have hGv := hGsz G (List.mem_cons_self ..)
        have hih := ih fun G' hG' => hGsz G' (List.mem_cons_of_mem _ hG')
        simp only [List.map_cons, List.sum_cons, Nat.cast_add]
        have hstep :
            |(Boolean.formulaSize
                (G.eval ∘ (partialOfFixList n fixVars (update z j b)).fill) : ℝ) -
              (Boolean.formulaSize (G.eval ∘ (partialOfFixList n fixVars z).fill) : ℝ)| ≤
            (v : ℝ) * (nnfLeafCountVar u G : ℝ) := by
          by_cases h0 : nnfLeafCountVar u G = 0
          · rw [hfill_eq G h0, sub_self, abs_zero, h0, Nat.cast_zero, mul_zero]
          · have h1 : 1 ≤ nnfLeafCountVar u G := Nat.pos_of_ne_zero h0
            have hle1 : (Boolean.formulaSize
                (G.eval ∘ (partialOfFixList n fixVars (update z j b)).fill) : ℝ) ≤ v := by
              exact_mod_cast
                ((formulaSize_comp_fill_le_simplifyRestrict (fun _ => rfl) _).trans
                  (leafSize_simplifyRestrict_le _ G)).trans hGv
            have hle2 : (Boolean.formulaSize
                (G.eval ∘ (partialOfFixList n fixVars z).fill) : ℝ) ≤ v := by
              exact_mod_cast
                ((formulaSize_comp_fill_le_simplifyRestrict (fun _ => rfl) _).trans
                  (leafSize_simplifyRestrict_le _ G)).trans hGv
            have hnn1 : (0 : ℝ) ≤
                (Boolean.formulaSize
                  (G.eval ∘ (partialOfFixList n fixVars (update z j b)).fill) : ℝ) :=
              Nat.cast_nonneg _
            have hnn2 : (0 : ℝ) ≤
                (Boolean.formulaSize (G.eval ∘ (partialOfFixList n fixVars z).fill) : ℝ) :=
              Nat.cast_nonneg _
            have hge1 : (1 : ℝ) ≤ nnfLeafCountVar u G := by exact_mod_cast h1
            have hv0 : (0 : ℝ) ≤ v := Nat.cast_nonneg _
            rw [abs_le]
            constructor <;> nlinarith
        let a₁ : ℝ :=
          Boolean.formulaSize (G.eval ∘ (partialOfFixList n fixVars (update z j b)).fill)
        let a₂ : ℝ := ((Gs.map fun G =>
          Boolean.formulaSize (G.eval ∘ (partialOfFixList n fixVars (update z j b)).fill)).sum : ℝ)
        let b₁ : ℝ := Boolean.formulaSize (G.eval ∘ (partialOfFixList n fixVars z).fill)
        let b₂ : ℝ := ((Gs.map fun G =>
          Boolean.formulaSize (G.eval ∘ (partialOfFixList n fixVars z).fill)).sum : ℝ)
        have htri : |(a₁ + a₂) - (b₁ + b₂)| ≤ |a₁ - b₁| + |a₂ - b₂| := by
          rw [show (a₁ + a₂) - (b₁ + b₂) = (a₁ - b₁) + (a₂ - b₂) by ring]
          exact abs_add_le _ _
        change |(a₁ + a₂) - (b₁ + b₂)| ≤ _
        linarith
    simpa only [score, c, u] using hdiff_list M.leaves hMsz
  have hsum_c : ∑ j : Fin fixVars.length, c j ^ 2 ≤
      (v : ℝ) ^ 2 * (4 * (dMax : ℝ) * (L : ℝ)) := by
    have hpt : ∀ j : Fin fixVars.length,
        c j ^ 2 ≤ (v : ℝ) ^ 2 * (2 * (dMax : ℝ)) *
          ((M.leaves.map
            (nnfLeafCountVar ⟨fixVars[j.val], hfix_lt _ (List.getElem_mem j.isLt)⟩)).sum : ℝ) := by
      intro j
      let sj : ℝ := ((M.leaves.map
        (nnfLeafCountVar ⟨fixVars[j.val], hfix_lt _ (List.getElem_mem j.isLt)⟩)).sum : ℝ)
      change ((v : ℝ) * sj) ^ 2 ≤ (v : ℝ) ^ 2 * (2 * (dMax : ℝ)) * sj
      have hd : sj ≤ 2 * (dMax : ℝ) := by
        dsimp only [sj]
        exact_mod_cast hdeg j
      have hnn : (0 : ℝ) ≤ sj := Nat.cast_nonneg _
      rw [mul_pow, sq sj]
      calc (v : ℝ) ^ 2 * (sj * sj)
          ≤ (v : ℝ) ^ 2 * (2 * (dMax : ℝ) * sj) := by gcongr
        _ = (v : ℝ) ^ 2 * (2 * (dMax : ℝ)) * sj := by ring
    calc ∑ j : Fin fixVars.length, c j ^ 2
        ≤ ∑ j : Fin fixVars.length, (v : ℝ) ^ 2 * (2 * (dMax : ℝ)) *
            ((M.leaves.map
              (nnfLeafCountVar ⟨fixVars[j.val], hfix_lt _ (List.getElem_mem j.isLt)⟩)).sum : ℝ) :=
          Finset.sum_le_sum fun j _ => hpt j
      _ = (v : ℝ) ^ 2 * (2 * (dMax : ℝ)) * ∑ j : Fin fixVars.length,
            ((M.leaves.map
              (nnfLeafCountVar ⟨fixVars[j.val], hfix_lt _ (List.getElem_mem j.isLt)⟩)).sum : ℝ) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (v : ℝ) ^ 2 * (2 * (dMax : ℝ)) * (2 * (L : ℝ)) := by
          gcongr
          exact_mod_cast hsum_deg
      _ = (v : ℝ) ^ 2 * (4 * (dMax : ℝ) * (L : ℝ)) := by ring
  by_cases h0 : ∑ j : Fin fixVars.length, c j ^ 2 = 0
  · by_cases ht0 : t = 0
    · rw [ht0]
      simp only [sq, mul_zero, zero_div, neg_zero, Real.exp_zero, mul_one]
      have hcard : (#{z : BitString fixVars.length | (𝔼 y, score y) + 0 ≤ score z} : ℝ) ≤
          (Fintype.card (BitString fixVars.length) : ℝ) := by
        exact_mod_cast Finset.card_le_univ _
      simpa [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using hcard
    · have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
      have hc0 : ∀ j : Fin fixVars.length, c j = 0 := fun j => by
        have hsq := Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (c i)) |>.1 h0 j
          (Finset.mem_univ j)
        exact sq_eq_zero_iff.1 hsq
      have hconst : ∀ z₁ z₂ : BitString fixVars.length, score z₁ = score z₂ := by
        intro z₁ z₂
        have haux : ∀ (k : ℕ), k ≤ fixVars.length →
            ∀ (w₁ w₂ : BitString fixVars.length),
              (∀ j : Fin fixVars.length, k ≤ j.val → w₁ j = w₂ j) → score w₁ = score w₂ := by
          intro k
          induction k with
          | zero =>
            intro _ w₁ w₂ hw
            congr 1
            funext j
            exact hw j (Nat.zero_le _)
          | succ k ih =>
            intro hk w₁ w₂ hw
            have hstep : score (update w₁ ⟨k, hk⟩ (w₂ ⟨k, hk⟩)) = score w₁ := by
              have h := hbd w₁ ⟨k, hk⟩ (w₂ ⟨k, hk⟩)
              rw [hc0 ⟨k, hk⟩] at h
              exact sub_eq_zero.1 (abs_nonpos_iff.1 h)
            rw [← hstep]
            refine ih (by omega) _ w₂ fun j hj => ?_
            rcases Nat.eq_or_lt_of_le hj with rfl | hgt
            · rw [Fin.eta]
              update_simp
            · update_simp
              exact hw j (by omega)
        exact haux fixVars.length le_rfl z₁ z₂ fun j hj => absurd j.isLt (by omega)
      have hempty : Finset.univ.filter (fun z : BitString fixVars.length =>
          (𝔼 y, score y) + t ≤ score z) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro z _
        have hexp : 𝔼 y : BitString fixVars.length, score y = score z := by
          rw [Finset.expect_congr rfl fun y _ => hconst y z,
            Finset.expect_const Finset.univ_nonempty]
        linarith
      rw [hempty, Finset.card_empty, Nat.cast_zero]
      positivity
  · have hpos : 0 < ∑ j : Fin fixVars.length, c j ^ 2 :=
      lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Ne.symm h0)
    have hmc := Cslib.BitString.card_filter_expect_add_le_le hbd hpos ht
    rw [Fintype.card_fin] at hmc
    refine hmc.trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.2 (neg_le_neg (div_le_div_of_nonneg_left (by positivity) hpos hsum_c)))
      (by positivity))

private def partialOfTern (n : ℕ) (us t : List ℕ) : PartialAssignment (Fin n) :=
  fun i =>
    if i.val ∈ us then
      match t.getD (us.idxOf i.val) 0 with
      | 1 => some false
      | 2 => some true
      | _ => none
    else none

private theorem find?_ternToPartial {n : ℕ} {us t : List ℕ} (hnd : us.Nodup)
    (ht : t.length = us.length) (i : Fin n) :
    ((ternToPartial us t).find? fun p => decide (p.1 = i.val)).map Prod.snd =
      partialOfTern n us t i := by
  induction us generalizing t with
  | nil =>
    cases t with
    | nil => simp [ternToPartial, partialOfTern]
    | cons _ _ => simp at ht
  | cons u us' ih =>
    cases t with
    | nil => simp at ht
    | cons c t' =>
      rw [List.nodup_cons] at hnd
      have ht' : t'.length = us'.length := by simpa using ht
      by_cases hiu : u = i.val
      · subst hiu
        simp only [ternToPartial, List.zip_cons_cons, List.flatMap_cons, partialOfTern,
          List.mem_cons, true_or, ↓reduceIte, List.idxOf_cons_self, List.getD_cons_zero]
        by_cases hc1 : c = 1
        · subst hc1; simp
        · by_cases hc2 : c = 2
          · subst hc2; simp
          · have hnone : (ternToPartial us' t').find? (fun p => decide (p.1 = i.val)) = none := by
              rw [List.find?_eq_none]
              intro p hp
              rw [ternToPartial, List.mem_flatMap] at hp
              obtain ⟨q, hq, hqp⟩ := hp
              have hq1 : q.1 ∈ us' := (List.of_mem_zip hq).1
              split_ifs at hqp <;> simp only [List.mem_singleton, List.not_mem_nil] at hqp
              · subst hqp; simp [show q.1 ≠ i.val from fun h => hnd.1 (h ▸ hq1)]
              · subst hqp; simp [show q.1 ≠ i.val from fun h => hnd.1 (h ▸ hq1)]
            unfold ternToPartial at hnone
            rw [ite_eq_right hc1, ite_eq_right hc2, List.nil_append, hnone, Option.map_none]
            cases c with
            | zero => rfl
            | succ c' =>
              cases c' with
              | zero => exact absurd rfl hc1
              | succ c'' =>
                cases c'' with
                | zero => exact absurd rfl hc2
                | succ _ => rfl
      · have hih := ih hnd.2 ht'
        have hpart : partialOfTern n (u :: us') (c :: t') i = partialOfTern n us' t' i := by
          unfold partialOfTern
          simp only [List.mem_cons, Ne.symm hiu, false_or, List.idxOf_cons_ne _ hiu,
            List.getD_cons_succ]
        rw [hpart, ← hih]
        simp only [ternToPartial, List.zip_cons_cons, List.flatMap_cons]
        split_ifs
        · simp [show decide (u = i.val) = false from decide_eq_false hiu]
        · simp [show decide (u = i.val) = false from decide_eq_false hiu]
        · simp

/-- Real-valued coordinate weight ratio: for `a : ℕ`,
`(coordWeight a [] u c : ℝ) / 2 ^ (a + 1) = rpCoordWeight (1 / 2 ^ a) (optOfCode c)`. -/
private def optOfTernCode : ℕ → Option Bool
  | 1 => some false
  | 2 => some true
  | _ => none

private theorem coordWeight_nil_div {a : ℕ} (u c : ℕ)
    (hc : c = 0 ∨ c = 1 ∨ c = 2) :
    (coordWeight a [] u c : ℝ) / (2 ^ (a + 1) : ℝ) =
      rpCoordWeight (1 / (2 ^ a : ℝ)) (optOfTernCode c) := by
  have h2a_pos : (0 : ℝ) < (2 ^ a : ℝ) := by positivity
  have h2a_ge1 : 1 ≤ 2 ^ a := Nat.one_le_two_pow
  rcases hc with rfl | rfl | rfl
  · simp only [coordWeight, List.find?_nil, ↓reduceIte, optOfTernCode, rpCoordWeight, pow_succ]
    push_cast; field_simp
  · simp only [coordWeight, List.find?_nil, one_ne_zero, ↓reduceIte, optOfTernCode, rpCoordWeight,
      Nat.cast_sub h2a_ge1, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, pow_succ]
    field_simp
  · simp only [coordWeight, List.find?_nil, OfNat.ofNat_ne_zero, ↓reduceIte, optOfTernCode,
      rpCoordWeight, Nat.cast_sub h2a_ge1, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, pow_succ]
    field_simp

/-- Shared ternary-sum expansion of `compExpScaled`: evaluates every code in `ternEnum us.length`
via `canonWithTable_spec` and lifts the `List.sum` into `Finset.sum`. -/
private theorem compExpScaled_eq_sum_tern {n v cap a : ℕ} (hv : 1 ≤ v)
    (hcap : (2 * v + 5) ^ (2 * v + 1) ≤ cap) (dec : List (ℕ × Bool))
    (G : DMFormula n) (hGv : G.leafSize ≤ v) :
    let us := varsOfNnfToks (nnfToTokens G)
    (compExpScaled v (buildMinNnfTable v cap) a dec (nnfToTokens G) : ℝ) =
      (2 ^ ((a + 1) * v) : ℝ) *
        ∑ t ∈ (ternEnum us.length).toFinset,
          ((ternWeight a us dec t : ℝ) / (2 ^ ((a + 1) * us.length) : ℝ)) *
            (Boolean.formulaSize (G.eval ∘ (partialOfTern n us t).fill) : ℝ) := by
  intro us
  have hus_nd : us.Nodup := nodup_varsOfNnfToks (nnfToTokens G)
  have hus_le : us.length ≤ v :=
    ((length_varsOfNnfToks_le (nnfToTokens G)).trans_eq (leafCountToks_nnfToTokens G)).trans hGv
  have hcanon_eq : ∀ t ∈ ternEnum us.length,
      canonLeafSize v (buildMinNnfTable v cap)
        (restrictNnfToks (ternToPartial us t) (nnfToTokens G)) =
        Boolean.formulaSize (G.eval ∘ (partialOfTern n us t).fill) := by
    intro t ht
    obtain ⟨htlen, _⟩ := mem_ternEnum_iff.1 ht
    rw [restrictNnfToks_eq (partialOfTern n us t) (ternToPartial us t)
      (find?_ternToPartial hus_nd htlen) G]
    let Gr := nnfSimplify (nnfRestrict (partialOfTern n us t) G)
    have hGr_ev : Gr.eval = G.eval ∘ (partialOfTern n us t).fill := funext fun x =>
      (eval_nnfSimplify _ x).trans (eval_nnfRestrict _ G x)
    have hGr_le : Gr.leafSize ≤ v :=
      (leafSize_nnfSimplify_le _).trans ((leafSize_nnfRestrict_le _ G).trans hGv)
    obtain ⟨_, _, hsz, _, _, _, _⟩ := canonWithTable_spec hv hcap Gr hGr_le
    rw [hsz, hGr_ev]
  have hlist_sum :
      (((ternEnum us.length).map fun t =>
          ternWeight a us dec t *
            canonLeafSize v (buildMinNnfTable v cap)
              (restrictNnfToks (ternToPartial us t) (nnfToTokens G))).sum : ℝ) =
        ∑ t ∈ (ternEnum us.length).toFinset,
          (ternWeight a us dec t : ℝ) *
            (Boolean.formulaSize (G.eval ∘ (partialOfTern n us t).fill) : ℝ) := by
    rw [← List.sum_toFinset _ (nodup_ternEnum us.length), Nat.cast_sum]
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [Nat.cast_mul, hcanon_eq t (List.mem_toFinset.1 ht)]
  unfold compExpScaled
  dsimp only
  change ((2 ^ ((a + 1) * (v - us.length)) *
      ((ternEnum us.length).map fun t =>
        ternWeight a us dec t *
          canonLeafSize v (buildMinNnfTable v cap)
            (restrictNnfToks (ternToPartial us t) (nnfToTokens G))).sum : ℕ) : ℝ) = _
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, hlist_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  have hpow_split : (2 ^ ((a + 1) * v) : ℝ) =
      (2 ^ ((a + 1) * (v - us.length)) : ℝ) * (2 ^ ((a + 1) * us.length) : ℝ) := by
    rw [← pow_add, ← Nat.mul_add, Nat.sub_add_cancel hus_le]
  rw [hpow_split]
  have hne : (2 ^ ((a + 1) * us.length) : ℝ) ≠ 0 := by positivity
  field_simp

/-- **Start-of-scan identity for `compExpScaled`**: at `dec = []`,
`(compExpScaled v table a [] (nnfToTokens G) : ℝ)` equals
`2 ^ ((a + 1) * v) * 𝔼_{R_{2^{-a}}}[L(G ↾ ρ)]`. -/
private theorem compExpScaled_nil_eq_rpWeight {n v cap a : ℕ} (hv : 1 ≤ v)
    (hcap : (2 * v + 5) ^ (2 * v + 1) ≤ cap) (G : DMFormula n) (hGv : G.leafSize ≤ v) :
    (compExpScaled v (buildMinNnfTable v cap) a [] (nnfToTokens G) : ℝ) =
      (2 ^ ((a + 1) * v) : ℝ) *
        ∑ ρ : PartialAssignment (Fin n),
          rpWeight (1 / (2 ^ a : ℝ)) ρ * (Boolean.formulaSize (G.eval ∘ ρ.fill) : ℝ) := by
  classical
  set us := varsOfNnfToks (nnfToTokens G) with hus_def
  have hus_nd : us.Nodup := nodup_varsOfNnfToks (nnfToTokens G)
  set S : Finset (Fin n) := Finset.univ.filter fun i : Fin n => i.val ∈ us
  have hS_dep : DependsOn G.eval S := dependsOn_nnf_of_leafCount_zero fun i hi =>
    nnfLeafCountVar_eq_zero_of_not_mem_vars (by simpa [S, ← hus_def] using hi)
  let p : ℝ := 1 / (2 ^ a : ℝ)
  let codeOfOpt : Option Bool → ℕ
    | none => 0
    | some false => 1
    | some true => 2
  let proj (ρ : PartialAssignment (Fin n)) : List ℕ :=
    us.map fun u => if h : u < n then codeOfOpt (ρ ⟨u, h⟩) else 0
  have hproj_mem : ∀ ρ : PartialAssignment (Fin n), proj ρ ∈ ternEnum us.length := fun ρ => by
    rw [mem_ternEnum_iff]
    refine ⟨by simp [proj], fun c hc => ?_⟩
    obtain ⟨u, _, rfl⟩ := List.mem_map.1 hc
    split_ifs with h
    · cases ρ ⟨u, h⟩ with
      | none => exact Or.inl rfl
      | some b => cases b <;> simp [codeOfOpt]
    · exact Or.inl rfl
  have hproj_eval : ∀ ρ : PartialAssignment (Fin n),
      G.eval ∘ ρ.fill = G.eval ∘ (partialOfTern n us (proj ρ)).fill := by
    intro ρ
    funext x
    refine hS_dep fun i hi => ?_
    have himem : i.val ∈ us := by simpa [S] using hi
    have hidx : us.idxOf i.val < us.length := List.idxOf_lt_length_of_mem himem
    have hget : (proj ρ).getD (us.idxOf i.val) 0 = codeOfOpt (ρ i) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hidx,
        Option.map_some, Option.getD_some, List.getElem_idxOf]
      simp [i.isLt]
    have hρeq : partialOfTern n us (proj ρ) i = ρ i := by
      unfold partialOfTern
      simp only [himem, ↓reduceIte, hget]
      cases ρ i with
      | none => rfl
      | some b => cases b <;> rfl
    simp [PartialAssignment.fill, hρeq]
  have hfiber : ∀ t ∈ ternEnum us.length,
      ∑ ρ ∈ Finset.univ.filter (fun ρ : PartialAssignment (Fin n) => proj ρ = t),
        rpWeight p ρ = (ternWeight a us [] t : ℝ) / (2 ^ ((a + 1) * us.length) : ℝ) := by
    intro t ht
    obtain ⟨htlen, htc⟩ := mem_ternEnum_iff.1 ht
    let allowed : Fin n → Finset (Option Bool) := fun i =>
      if i ∈ S then {partialOfTern n us t i} else Finset.univ
    have hfilt : Finset.univ.filter (fun ρ : PartialAssignment (Fin n) => proj ρ = t) =
        Fintype.piFinset allowed := by
      ext ρ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, allowed]
      constructor
      · intro hρ i
        split_ifs with hi
        · have himem : i.val ∈ us := by simpa [S] using hi
          have hidx : us.idxOf i.val < us.length := List.idxOf_lt_length_of_mem himem
          have hget : (proj ρ).getD (us.idxOf i.val) 0 = t.getD (us.idxOf i.val) 0 := by rw [hρ]
          have hget' : (proj ρ).getD (us.idxOf i.val) 0 = codeOfOpt (ρ i) := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hidx,
              Option.map_some, Option.getD_some, List.getElem_idxOf]
            simp [i.isLt]
          simp only [Finset.mem_singleton, partialOfTern, himem, ↓reduceIte, ← hget, hget']
          cases ρ i with
          | none => rfl
          | some b => cases b <;> rfl
        · exact Finset.mem_univ _
      · intro hρ
        refine List.ext_getElem (by simp [proj, htlen]) fun j hj₁ hj₂ => ?_
        have hjus : j < us.length := by simpa [proj] using hj₁
        have hult : us[j] < n := mem_varsOfNnfToks_of_nnfToTokens (List.getElem_mem hjus)
        let i : Fin n := ⟨us[j], hult⟩
        have hiS : i ∈ S := by simp [S, i, List.getElem_mem hjus]
        have hmem := hρ i
        simp only [hiS, ↓reduceIte, Finset.mem_singleton] at hmem
        have hget : t.getD (us.idxOf i.val) 0 = t[j] := by
          rw [show us.idxOf i.val = j from hus_nd.idxOf_getElem j hjus,
            List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj₂, Option.getD_some]
        have hρi : ρ i = optOfTernCode t[j] := by
          rw [hmem]
          simp only [partialOfTern, show i.val ∈ us from List.getElem_mem hjus, ↓reduceIte, hget]
          cases t[j] with
          | zero => rfl
          | succ c' => cases c' with | zero => rfl | succ c'' => cases c'' <;> rfl
        simp only [proj, List.getElem_map, hult, ↓reduceDIte]
        change codeOfOpt (ρ i) = t[j]
        rw [hρi]
        rcases htc t[j] (List.getElem_mem hj₂) with h | h | h <;> simp [h, optOfTernCode, codeOfOpt]
    rw [hfilt]
    unfold rpWeight
    rw [(Finset.prod_univ_sum allowed (fun _ o => rpCoordWeight p o)).symm]
    have hcoord_all : ∑ o : Option Bool, rpCoordWeight p o = 1 := by
      have : (Finset.univ : Finset (Option Bool)) = {none, some false, some true} := by decide
      rw [this]
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, reduceCtorEq,
        Option.some.injEq, Bool.false_eq_true, or_self, not_false_eq_true, Finset.sum_singleton,
        rpCoordWeight]
      ring
    have hprod_S :
        ∏ i : Fin n, ∑ o ∈ allowed i, rpCoordWeight p o =
          ∏ i ∈ S, rpCoordWeight p (partialOfTern n us t i) := by
      calc ∏ i : Fin n, ∑ o ∈ allowed i, rpCoordWeight p o
          = ∏ i : Fin n, if i ∈ S then rpCoordWeight p (partialOfTern n us t i) else 1 := by
              refine Finset.prod_congr rfl fun i _ => ?_
              dsimp only [allowed]
              split_ifs
              · simp
              · exact hcoord_all
        _ = ∏ i ∈ S, rpCoordWeight p (partialOfTern n us t i) := by
              rw [Finset.prod_ite_mem, Finset.univ_inter]
    rw [hprod_S]
    have hbij : ∏ i ∈ S, rpCoordWeight p (partialOfTern n us t i) =
        ∏ j : Fin us.length, (coordWeight a [] us[j.val] (t[j.val]'(by omega)) : ℝ) /
          (2 ^ (a + 1) : ℝ) := by
      refine Finset.prod_bij (fun (i : Fin n) (hi : i ∈ S) =>
          (⟨us.idxOf i.val, List.idxOf_lt_length_of_mem (by simpa [S] using hi)⟩ : Fin us.length))
        (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
      · intro i₁ hi₁ i₂ hi₂ heq
        have h1 : i₁.val ∈ us := by simpa [S] using hi₁
        have h2 : i₂.val ∈ us := by simpa [S] using hi₂
        have hval : us.idxOf i₁.val = us.idxOf i₂.val := congrArg Fin.val heq
        ext
        calc i₁.val = us[us.idxOf i₁.val]'(List.idxOf_lt_length_of_mem h1) :=
              (List.getElem_idxOf _).symm
          _ = us[us.idxOf i₂.val]'(List.idxOf_lt_length_of_mem h2) := by simp only [hval]
          _ = i₂.val := List.getElem_idxOf _
      · intro j _
        have hult : us[j.val] < n := mem_varsOfNnfToks_of_nnfToTokens (List.getElem_mem j.isLt)
        refine ⟨⟨us[j.val], hult⟩, by simp [S, List.getElem_mem j.isLt],
          Fin.ext (hus_nd.idxOf_getElem j.val j.isLt)⟩
      · intro i hi
        have himem : i.val ∈ us := by simpa [S] using hi
        have hidx : us.idxOf i.val < us.length := List.idxOf_lt_length_of_mem himem
        have hget : t.getD (us.idxOf i.val) 0 = t[us.idxOf i.val]'(by omega) := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
        have hopt : partialOfTern n us t i = optOfTernCode (t[us.idxOf i.val]'(by omega)) := by
          simp only [partialOfTern, himem, ↓reduceIte, hget]
          cases t[us.idxOf i.val]'(by omega) with
          | zero => rfl
          | succ c' => cases c' with | zero => rfl | succ c'' => cases c'' <;> rfl
        rw [hopt, ← coordWeight_nil_div _ _ (htc _ (List.getElem_mem (by omega)))]
    rw [hbij, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← pow_mul]
    congr 1
    norm_cast
    unfold ternWeight
    have hzip : (us.zip t).map (fun p => coordWeight a [] p.1 p.2) =
        List.ofFn fun j : Fin us.length => coordWeight a [] us[j.val] (t[j.val]'(by omega)) := by
      refine List.ext_getElem (by simp [htlen]) fun j hj₁ hj₂ => ?_
      simp [List.getElem_zip]
    rw [hzip, List.prod_ofFn]
  rw [compExpScaled_eq_sum_tern hv hcap [] G hGv]
  congr 1
  rw [← Finset.sum_fiberwise_of_maps_to (g := proj) (t := (ternEnum us.length).toFinset)
    (fun ρ _ => List.mem_toFinset.2 (hproj_mem ρ))]
  refine (Finset.sum_congr rfl fun t ht => ?_).symm
  rw [← hfiber t (List.mem_toFinset.1 ht), Finset.sum_mul]
  exact Finset.sum_congr rfl fun ρ hρ => by rw [hproj_eval ρ, (Finset.mem_filter.1 hρ).2]

/-- Fiber-size identity for `compExpScaled_final_eq_expect`, separated for fast elaboration. -/
private theorem fiber_proj_tern_eq_weight {a : ℕ} (dec : List (ℕ × Bool))
    (us rawFix : List ℕ) (hus_nd : us.Nodup) (hrawFix_nd : rawFix.Nodup)
    (hfix_sub : ∀ u ∈ us, u ∈ rawFix ↔ dec.find? (fun p => decide (p.1 = u)) = some (u, false))
    (hfree_sub : ∀ u ∈ us, u ∉ rawFix ↔ dec.find? (fun p => decide (p.1 = u)) = some (u, true))
    (t : List ℕ) (ht : t ∈ ternEnum us.length) :
    let proj : BitString rawFix.length → List ℕ := fun z =>
      us.map fun u =>
        if h : u ∈ rawFix then
          if z ⟨rawFix.idxOf u, List.idxOf_lt_length_of_mem h⟩ then 2 else 1
        else 0
    (#(Finset.univ.filter fun z : BitString rawFix.length => proj z = t) : ℝ) /
      (2 ^ rawFix.length : ℝ) =
    (ternWeight a us dec t : ℝ) / (2 ^ ((a + 1) * us.length) : ℝ) := by
  classical
  intro proj
  obtain ⟨htlen, htc⟩ := mem_ternEnum_iff.1 ht
  let ok : Prop := ∀ j (hj : j < us.length),
    (us[j] ∈ rawFix → t[j]'(by omega) = 1 ∨ t[j]'(by omega) = 2) ∧
    (us[j] ∉ rawFix → t[j]'(by omega) = 0)
  by_cases hok : ok
  · let constr : Finset (Fin rawFix.length) := Finset.univ.filter fun r => rawFix[r.val] ∈ us
    let target (r : Fin rawFix.length) : Bool := decide (t.getD (us.idxOf rawFix[r.val]) 0 = 2)
    have hfilt : Finset.univ.filter (fun z : BitString rawFix.length => proj z = t) =
        Fintype.piFinset fun r : Fin rawFix.length =>
          if r ∈ constr then {target r} else Finset.univ := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
      constructor
      · intro hz r
        split_ifs with hr
        · have hru : rawFix[r.val] ∈ us := by simpa [constr] using hr
          have hidx : us.idxOf rawFix[r.val] < us.length := List.idxOf_lt_length_of_mem hru
          have hget : (proj z).getD (us.idxOf rawFix[r.val]) 0 =
              t.getD (us.idxOf rawFix[r.val]) 0 := by rw [hz]
          have hget' : (proj z).getD (us.idxOf rawFix[r.val]) 0 = if z r then 2 else 1 := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hidx,
              Option.map_some, Option.getD_some, List.getElem_idxOf]
            have hrmem : rawFix[r.val] ∈ rawFix := List.getElem_mem r.isLt
            simp only [hrmem, ↓reduceDIte]
            have hr_eq : (⟨rawFix.idxOf rawFix[r.val], List.idxOf_lt_length_of_mem hrmem⟩ :
                Fin rawFix.length) = r := Fin.ext (hrawFix_nd.idxOf_getElem r.val r.isLt)
            rw [hr_eq]
          simp only [Finset.mem_singleton, target, ← hget, hget']
          cases z r <;> simp
        · exact Finset.mem_univ _
      · intro hz
        refine List.ext_getElem (by simp [proj, htlen]) fun j hj₁ hj₂ => ?_
        have hjus : j < us.length := by simpa [proj] using hj₁
        simp only [proj, List.getElem_map]
        by_cases hrf : us[j] ∈ rawFix
        · simp only [hrf, ↓reduceDIte]
          let r : Fin rawFix.length := ⟨rawFix.idxOf us[j], List.idxOf_lt_length_of_mem hrf⟩
          have hr_in : r ∈ constr := by simp [constr, r, List.getElem_idxOf, List.getElem_mem hjus]
          have hzr := hz r
          simp only [hr_in, ↓reduceIte, Finset.mem_singleton] at hzr
          have htget : t.getD (us.idxOf rawFix[r.val]) 0 = t[j] := by
            simp only [r, List.getElem_idxOf, hus_nd.idxOf_getElem j hjus,
              List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj₂, Option.getD_some]
          have hzr' : z r = decide (t[j] = 2) := by simpa only [target, htget] using hzr
          change (if z r then 2 else 1) = t[j]
          rw [hzr']
          rcases (hok j hjus).1 hrf with h | h <;> simp [h]
        · simp only [hrf, ↓reduceDIte]
          exact ((hok j hjus).2 hrf).symm
    rw [hfilt, Fintype.card_piFinset]
    have hcard_prod : (∏ r : Fin rawFix.length,
        #(if r ∈ constr then ({target r} : Finset Bool) else Finset.univ)) =
        2 ^ (rawFix.length - #constr) := by
      have hpt : ∀ r : Fin rawFix.length,
          #(if r ∈ constr then ({target r} : Finset Bool) else Finset.univ) =
            if r ∈ constrᶜ then 2 else 1 := fun r => by
        by_cases hr : r ∈ constr <;> simp [hr]
      simp_rw [hpt]
      rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const, Finset.card_compl,
        Fintype.card_fin]
    rw [hcard_prod]
    let usFixSet : Finset (Fin us.length) := Finset.univ.filter fun j => us[j.val] ∈ rawFix
    have hconstr_eq : #constr = #usFixSet := by
      refine Finset.card_bij
        (fun (r : Fin rawFix.length) (hr : r ∈ constr) =>
          (⟨us.idxOf rawFix[r.val], List.idxOf_lt_length_of_mem (by simpa [constr] using hr)⟩ :
            Fin us.length))
        (fun r hr => by
          have hru : rawFix[r.val] ∈ us := by simpa [constr] using hr
          simp only [usFixSet, Finset.mem_filter, Finset.mem_univ, true_and, List.getElem_idxOf]
          exact List.getElem_mem r.isLt)
        (fun r₁ hr₁ r₂ hr₂ heq => by
          have h1 : rawFix[r₁.val] ∈ us := by simpa [constr] using hr₁
          have h2 : rawFix[r₂.val] ∈ us := by simpa [constr] using hr₂
          have hval : us.idxOf rawFix[r₁.val] = us.idxOf rawFix[r₂.val] := congrArg Fin.val heq
          have hrf_eq : rawFix[r₁.val] = rawFix[r₂.val] := by
            calc rawFix[r₁.val] = us[us.idxOf rawFix[r₁.val]]'(List.idxOf_lt_length_of_mem h1) :=
                  (List.getElem_idxOf _).symm
              _ = us[us.idxOf rawFix[r₂.val]]'(List.idxOf_lt_length_of_mem h2) := by
                  simp only [hval]
              _ = rawFix[r₂.val] := List.getElem_idxOf _
          exact List.nodup_iff_injective_getElem.1 hrawFix_nd hrf_eq)
        (fun j hj => by
          have hjrf : us[j.val] ∈ rawFix := by simpa [usFixSet] using hj
          refine ⟨⟨rawFix.idxOf us[j.val], List.idxOf_lt_length_of_mem hjrf⟩, ?_, ?_⟩
          · simp [constr, List.getElem_idxOf, List.getElem_mem j.isLt]
          · ext
            simp [List.getElem_idxOf, hus_nd.idxOf_getElem j.val j.isLt])
    have hconstr_le_us : #constr ≤ us.length := by
      rw [hconstr_eq]
      exact (Finset.card_le_univ usFixSet).trans_eq (Fintype.card_fin _)
    have hw_eq : ternWeight a us dec t = 2 ^ ((a + 1) * us.length - #constr) := by
      unfold ternWeight
      have hzip : (us.zip t).map (fun p => coordWeight a dec p.1 p.2) =
          List.ofFn fun j : Fin us.length => coordWeight a dec us[j.val] (t[j.val]'(by omega)) := by
        refine List.ext_getElem (by simp [htlen]) fun j hj₁ hj₂ => ?_
        simp [List.getElem_zip]
      rw [hzip, List.prod_ofFn]
      have hpt : ∀ j : Fin us.length,
          coordWeight a dec us[j.val] (t[j.val]'(by omega)) =
            2 ^ (if j ∈ usFixSet then a else a + 1) := fun j => by
        by_cases hj : j ∈ usFixSet
        · have hrf : us[j.val] ∈ rawFix := by simpa [usFixSet] using hj
          have hne0 : t[j.val]'(by omega) ≠ 0 := by
            rcases (hok j.val j.isLt).1 hrf with h1 | h2 <;> omega
          simp [coordWeight, (hfix_sub _ (List.getElem_mem j.isLt)).1 hrf, hne0, hj]
        · have hrf : us[j.val] ∉ rawFix := by simpa [usFixSet] using hj
          have h0 : t[j.val]'(by omega) = 0 := (hok j.val j.isLt).2 hrf
          simp [coordWeight, (hfree_sub _ (List.getElem_mem j.isLt)).1 hrf, h0, hj]
      simp_rw [hpt, Finset.prod_pow_eq_pow_sum]
      congr 1
      have hsum_exp : ∑ j : Fin us.length, (if j ∈ usFixSet then a else a + 1) =
          (a + 1) * us.length - #usFixSet := by
        rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul]
        have h1 : #(Finset.univ.filter fun j : Fin us.length => j ∈ usFixSet) = #usFixSet := by
          congr 1
          ext j
          simp
        have h2 : #(Finset.univ.filter fun j : Fin us.length => j ∉ usFixSet) =
            us.length - #usFixSet := by
          have : Finset.univ.filter (fun j : Fin us.length => j ∉ usFixSet) = usFixSetᶜ := by
            ext j
            simp
          rw [this, Finset.card_compl, Fintype.card_fin]
        rw [h1, h2]
        have hu_le : #usFixSet ≤ us.length := hconstr_eq ▸ hconstr_le_us
        have hmul_sub : (us.length - #usFixSet) * (a + 1) + #usFixSet * (a + 1) =
            us.length * (a + 1) := by
          rw [← Nat.add_mul, Nat.sub_add_cancel hu_le]
        have hmul_a : #usFixSet * (a + 1) = #usFixSet * a + #usFixSet := by ring
        rw [Nat.mul_comm (a + 1) us.length]
        omega
      rw [hsum_exp, ← hconstr_eq]
    rw [hw_eq]
    have hsub1 : #constr ≤ rawFix.length :=
      (Finset.card_le_univ constr).trans_eq (Fintype.card_fin _)
    have hsub2 : #constr ≤ (a + 1) * us.length := by nlinarith
    have hne1 : (2 ^ rawFix.length : ℝ) ≠ 0 := by positivity
    have hne2 : (2 ^ ((a + 1) * us.length) : ℝ) ≠ 0 := by positivity
    rw [div_eq_div_iff hne1 hne2]
    norm_cast
    rw [← pow_add, ← pow_add]
    congr 1
    omega
  · have hempty : Finset.univ.filter (fun z : BitString rawFix.length => proj z = t) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro z _ hz
      apply hok
      intro j hj
      have hget := congrArg (fun l : List ℕ => l[j]?) hz
      simp only [proj, List.getElem?_map, List.getElem?_eq_getElem hj,
        List.getElem?_eq_getElem (show j < t.length by omega), Option.map_some,
        Option.some.injEq] at hget
      constructor
      · intro hrf
        simp only [hrf, ↓reduceDIte] at hget
        split_ifs at hget <;> simp [← hget]
      · intro hrf
        simp only [hrf, ↓reduceDIte] at hget
        exact hget.symm
    have hw0 : ternWeight a us dec t = 0 := by
      have hex : ∃ j, ∃ hj : j < us.length,
          (us[j] ∈ rawFix ∧ t[j]'(by omega) ≠ 1 ∧ t[j]'(by omega) ≠ 2) ∨
          (us[j] ∉ rawFix ∧ t[j]'(by omega) ≠ 0) := by
        by_contra hno
        apply hok
        intro j hj
        push Not at hno
        have h := hno j hj
        constructor
        · intro hrf
          by_cases h1 : t[j]'(by omega) = 1
          · exact Or.inl h1
          · exact Or.inr (h.1 hrf h1)
        · intro hrf
          exact h.2 hrf
      obtain ⟨j, hj, hbad⟩ := hex
      unfold ternWeight
      refine List.prod_eq_zero (List.mem_map.2 ⟨(us[j], t[j]'(by omega)), ?_, ?_⟩)
      · have hget : (us.zip t)[j]'(by simp [htlen, hj]) = (us[j], t[j]'(by omega)) := by
          simp [List.getElem_zip]
        rw [← hget]
        exact List.getElem_mem _
      · rcases hbad with ⟨hrf, hne1, hne2⟩ | ⟨hrf, hne0⟩
        · have h0 : t[j]'(by omega) = 0 := by
            rcases htc _ (List.getElem_mem (show j < t.length by omega)) with h | h | h
            · exact h
            · exact absurd h hne1
            · exact absurd h hne2
          simp [coordWeight, (hfix_sub _ (List.getElem_mem hj)).1 hrf, h0]
        · simp [coordWeight, (hfree_sub _ (List.getElem_mem hj)).1 hrf, hne0]
    simp [hempty, hw0]

/-- **End-of-scan identity for `compExpScaled`**: when every variable in `us` is decided in `dec`
(`rawJ = free`, `rawFix = fixed`),
`(compExpScaled v table a dec (nnfToTokens G) : ℝ) = 2 ^ ((a + 1) * v) * 𝔼_{z}[L(G ↾ z)]`. -/
private theorem compExpScaled_final_eq_expect {n v cap a : ℕ} (hv : 1 ≤ v)
    (hcap : (2 * v + 5) ^ (2 * v + 1) ≤ cap)
    (dec : List (ℕ × Bool)) (vLight : List ℕ) (hv_nd : vLight.Nodup)
    (hdec : ∀ u ∈ vLight, ∃ b : Bool, dec.find? (fun p => decide (p.1 = u)) = some (u, b))
    (G : DMFormula n) (hGv : G.leafSize ≤ v)
    (hG_vars : ∀ u ∈ varsOfNnfToks (nnfToTokens G), u ∈ vLight) :
    let rawFix := vLight.filter fun u =>
      match dec.find? fun p => decide (p.1 = u) with | some (_, false) => true | _ => false
    (compExpScaled v (buildMinNnfTable v cap) a dec (nnfToTokens G) : ℝ) =
      (2 ^ ((a + 1) * v) : ℝ) *
        𝔼 z : BitString rawFix.length,
          (Boolean.formulaSize (G.eval ∘ (partialOfFixList n rawFix z).fill) : ℝ) := by
  classical
  intro rawFix
  set us := varsOfNnfToks (nnfToTokens G) with hus_def
  have hus_nd : us.Nodup := nodup_varsOfNnfToks (nnfToTokens G)
  have hus_le : us.length ≤ v := by
    have h1 := length_varsOfNnfToks_le (nnfToTokens G)
    rw [leafCountToks_nnfToTokens] at h1
    exact h1.trans hGv
  have hrawFix_nd : rawFix.Nodup := hv_nd.filter _
  set S : Finset (Fin n) := Finset.univ.filter fun i : Fin n => i.val ∈ us
  have hS_dep : DependsOn G.eval S := dependsOn_nnf_of_leafCount_zero fun i hi => by
    apply nnfLeafCountVar_eq_zero_of_not_mem_vars
    simpa [S, ← hus_def] using hi
  let proj (z : BitString rawFix.length) : List ℕ :=
    us.map fun u =>
      if h : u ∈ rawFix then
        if z ⟨rawFix.idxOf u, List.idxOf_lt_length_of_mem h⟩ then 2 else 1
      else 0
  have hproj_mem : ∀ z, proj z ∈ ternEnum us.length := fun z => by
    rw [mem_ternEnum_iff]
    refine ⟨by simp [proj], fun c hc => ?_⟩
    rw [List.mem_map] at hc
    obtain ⟨u, _, rfl⟩ := hc
    split_ifs <;> simp
  have hproj_eval : ∀ z : BitString rawFix.length,
      G.eval ∘ (partialOfFixList n rawFix z).fill =
        G.eval ∘ (partialOfTern n us (proj z)).fill := by
    intro z
    funext x
    refine hS_dep fun i hi => ?_
    have himem : i.val ∈ us := by simpa [S] using hi
    have hidx : us.idxOf i.val < us.length := List.idxOf_lt_length_of_mem himem
    have hget : (proj z).getD (us.idxOf i.val) 0 =
        if h : i.val ∈ rawFix then
          if z ⟨rawFix.idxOf i.val, List.idxOf_lt_length_of_mem h⟩ then 2 else 1
        else 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hidx,
        Option.map_some, Option.getD_some, List.getElem_idxOf]
    have hρeq : partialOfTern n us (proj z) i = partialOfFixList n rawFix z i := by
      unfold partialOfTern partialOfFixList
      simp only [himem, ↓reduceIte, hget]
      split_ifs with hr hb
      · simp [hb]
      · simp [hb]
      · rfl
    simp [PartialAssignment.fill, hρeq]
  have hfix_sub : ∀ u ∈ us,
      u ∈ rawFix ↔ dec.find? (fun p => decide (p.1 = u)) = some (u, false) := by
    intro u hu
    obtain ⟨b, hb⟩ := hdec u (hG_vars u hu)
    simp only [rawFix, List.mem_filter, hG_vars u hu, true_and, hb]
    cases b <;> simp
  have hfree_sub : ∀ u ∈ us,
      u ∉ rawFix ↔ dec.find? (fun p => decide (p.1 = u)) = some (u, true) := by
    intro u hu
    obtain ⟨b, hb⟩ := hdec u (hG_vars u hu)
    simp only [rawFix, List.mem_filter, hG_vars u hu, true_and, hb]
    cases b <;> simp
  have hexp_eq :
      𝔼 z : BitString rawFix.length,
          (Boolean.formulaSize (G.eval ∘ (partialOfFixList n rawFix z).fill) : ℝ) =
        ∑ t ∈ (ternEnum us.length).toFinset,
          ((ternWeight a us dec t : ℝ) / (2 ^ ((a + 1) * us.length) : ℝ)) *
            (Boolean.formulaSize (G.eval ∘ (partialOfTern n us t).fill) : ℝ) := by
    rw [Finset.expect_eq_sum_div_card]
    simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      Nat.cast_pow, Nat.cast_ofNat]
    rw [← Finset.sum_fiberwise_of_maps_to (g := proj) (t := (ternEnum us.length).toFinset)
      (fun z _ => List.mem_toFinset.2 (hproj_mem z)), Finset.sum_div]
    refine Finset.sum_congr rfl fun t ht => ?_
    have hcong :
        ∑ z ∈ Finset.univ.filter (fun z : BitString rawFix.length => proj z = t),
            (Boolean.formulaSize (G.eval ∘ (partialOfFixList n rawFix z).fill) : ℝ) =
          (#(Finset.univ.filter fun z : BitString rawFix.length => proj z = t) : ℝ) *
            (Boolean.formulaSize (G.eval ∘ (partialOfTern n us t).fill) : ℝ) := by
      calc ∑ z ∈ Finset.univ.filter (fun z : BitString rawFix.length => proj z = t),
              (Boolean.formulaSize (G.eval ∘ (partialOfFixList n rawFix z).fill) : ℝ)
          = ∑ _z ∈ Finset.univ.filter (fun z : BitString rawFix.length => proj z = t),
              (Boolean.formulaSize (G.eval ∘ (partialOfTern n us t).fill) : ℝ) :=
            Finset.sum_congr rfl fun z hz => by rw [hproj_eval z, (Finset.mem_filter.1 hz).2]
        _ = (#(Finset.univ.filter fun z : BitString rawFix.length => proj z = t) : ℝ) *
              (Boolean.formulaSize (G.eval ∘ (partialOfTern n us t).fill) : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    rw [hcong, mul_div_right_comm,
      fiber_proj_tern_eq_weight dec us rawFix hus_nd hrawFix_nd hfix_sub hfree_sub t
        (List.mem_toFinset.1 ht)]
  rw [compExpScaled_eq_sum_tern hv hcap dec G hGv, hexp_eq]

private theorem binomTailScaled_init_le_exp {a n' mLo : ℕ} (hn' : 1 ≤ n')
    (hmLo : mLo ≤ n' / (2 * 2 ^ a)) :
    (binomTailScaled a n' 0 n' mLo : ℝ) ≤
      (2 ^ (a * n') : ℝ) * Real.exp (-((n' : ℝ) / (2 * ((2 ^ a : ℕ) : ℝ) ^ 2))) := by
  classical
  unfold binomTailScaled
  simp only [Nat.sub_self, Nat.mul_zero, pow_zero, one_mul, Nat.sub_zero, sum_take_binomRow_eq]
  set p : ℝ := 1 / ((2 ^ a : ℕ) : ℝ)
  have h2a_pos : (0 : ℝ) < ((2 ^ a : ℕ) : ℝ) := by positivity
  have h2a_ge1 : 1 ≤ 2 ^ a := Nat.one_le_two_pow
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := by
    dsimp only [p]
    rw [div_le_one h2a_pos]
    exact_mod_cast h2a_ge1
  have h1mp : 1 - p = (((2 ^ a - 1 : ℕ) : ℝ)) / ((2 ^ a : ℕ) : ℝ) := by
    dsimp only [p]
    rw [Nat.cast_sub h2a_ge1, Nat.cast_one]
    field_simp
  have hmLo_le_n' : mLo ≤ n' := hmLo.trans (Nat.div_le_self _ _)
  have ht_nonneg : (0 : ℝ) ≤ (n' : ℝ) * p / 2 := by positivity
  have hhoef := Cslib.sum_filter_le_mul_sub_choose_mul_pow_le n' (by omega) hp0 hp1 ht_nonneg
  have hsub :
      ∑ i ∈ Finset.range mLo,
          (n'.choose i : ℝ) * p ^ i * (1 - p) ^ (n' - i) ≤
        ∑ i ∈ (Finset.range (n' + 1)).filter
            (fun i => (n' : ℝ) * p / 2 ≤ (n' : ℝ) * p - ((i : ℕ) : ℝ)),
          (n'.choose i : ℝ) * p ^ i * (1 - p) ^ (n' - i) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => ?_) fun i _ _ => ?_
    · have him : i < mLo := Finset.mem_range.1 hi
      refine Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), ?_⟩
      have hm_r : (mLo : ℝ) ≤ (n' : ℝ) / (2 * ((2 ^ a : ℕ) : ℝ)) := by
        have h1 : mLo * (2 * 2 ^ a) ≤ n' := (Nat.mul_le_mul_right _ hmLo).trans
          (Nat.div_mul_le_self n' (2 * 2 ^ a))
        rw [le_div_iff₀ (by positivity)]
        exact_mod_cast h1
      have hnp : (n' : ℝ) * p / 2 = (n' : ℝ) / (2 * ((2 ^ a : ℕ) : ℝ)) := by
        dsimp only [p]
        field_simp
      cast_linarith [him.le, hm_r, hnp]
    · have : 0 ≤ 1 - p := by linarith
      positivity
  have hscale :
      ((∑ i ∈ Finset.range mLo, n'.choose i * (2 ^ a - 1) ^ (n' - i) : ℕ) : ℝ) =
        (2 ^ (a * n') : ℝ) * ∑ i ∈ Finset.range mLo,
          (n'.choose i : ℝ) * p ^ i * (1 - p) ^ (n' - i) := by
    rw [Finset.mul_sum, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi_le : i ≤ n' := (Finset.mem_range.1 hi).le.trans hmLo_le_n'
    rw [h1mp]
    dsimp only [p]
    rw [one_div, inv_pow, div_pow]
    have hpow_eq : (2 ^ (a * n') : ℝ) =
        (((2 ^ a : ℕ) : ℝ)) ^ i * (((2 ^ a : ℕ) : ℝ)) ^ (n' - i) := by
      rw [← pow_add, Nat.add_sub_of_le hi_le, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul]
    rw [hpow_eq]
    push_cast
    have hne1 : (((2 ^ a : ℕ) : ℝ)) ^ i ≠ 0 := by positivity
    have hne2 : (((2 ^ a : ℕ) : ℝ)) ^ (n' - i) ≠ 0 := by positivity
    field_simp
  rw [hscale]
  have hexp_eq : -2 * ((n' : ℝ) * p / 2) ^ 2 / (n' : ℝ) =
      -((n' : ℝ) / (2 * ((2 ^ a : ℕ) : ℝ) ^ 2)) := by
    have hn_ne : (n' : ℝ) ≠ 0 := by positivity
    dsimp only [p]
    field_simp
  rw [hexp_eq] at hhoef
  exact mul_le_mul_of_nonneg_left (hsub.trans hhoef) (by positivity)

/-- Trimming `rawJ` down to `J = rawJ.take mLo` only expands the fixed-variable list from
`rawFix` to `fixVars`, which can only **decrease** the expected `formulaSize` over the fixed
assignment! -/
private theorem expect_formulaSize_mono_fixList {n : ℕ} (G : DMFormula n)
    {rawFix fixVars : List ℕ} (hraw_nd : rawFix.Nodup) (hfix_nd : fixVars.Nodup)
    (hsub : ∀ u ∈ rawFix, u ∈ fixVars) :
    𝔼 z : BitString fixVars.length,
        (Boolean.formulaSize (G.eval ∘ (partialOfFixList n fixVars z).fill) : ℝ) ≤
      𝔼 w : BitString rawFix.length,
        (Boolean.formulaSize (G.eval ∘ (partialOfFixList n rawFix w).fill) : ℝ) := by
  classical
  -- Project `z : BitString fixVars.length` to `proj z : BitString rawFix.length`.
  let proj (z : BitString fixVars.length) : BitString rawFix.length :=
    fun r => z ⟨fixVars.idxOf rawFix[r.val],
      List.idxOf_lt_length_of_mem (hsub _ (List.getElem_mem r.isLt))⟩
  -- For every `z`, `partialOfFixList n fixVars z` extends `partialOfFixList n rawFix (proj z)`!
  have hpt : ∀ z : BitString fixVars.length,
      (Boolean.formulaSize (G.eval ∘ (partialOfFixList n fixVars z).fill) : ℝ) ≤
        (Boolean.formulaSize (G.eval ∘ (partialOfFixList n rawFix (proj z)).fill) : ℝ) := by
    intro z
    exact_mod_cast (by
      have hext : (partialOfFixList n fixVars z).Extends (partialOfFixList n rawFix (proj z)) := by
        intro i b hi
        unfold partialOfFixList at hi ⊢
        by_cases hraw : i.val ∈ rawFix
        · simp only [hraw, ↓reduceDIte, Option.some.injEq] at hi
          have hfix : i.val ∈ fixVars := hsub i.val hraw
          simp only [hfix, ↓reduceDIte, Option.some.injEq]
          have hproj_eq : proj z ⟨rawFix.idxOf i.val, List.idxOf_lt_length_of_mem hraw⟩ =
              z ⟨fixVars.idxOf i.val, List.idxOf_lt_length_of_mem hfix⟩ := by
            simp only [proj, List.getElem_idxOf]
          rw [← hi, hproj_eq]
        · simp [hraw] at hi
      have hcomp : G.eval ∘ (partialOfFixList n fixVars z).fill =
          (G.eval ∘ (partialOfFixList n rawFix (proj z)).fill) ∘
            (partialOfFixList n fixVars z).fill := by
        funext x
        simp only [Function.comp_apply]
        congr 1
        exact (PartialAssignment.agrees_iff_fill_eq.1 fun i b hi =>
          PartialAssignment.fill_of_eq_some (hext i b hi) x).symm
      rw [hcomp]
      exact formulaSize_comp_fill_le _ _ :
        Boolean.formulaSize (G.eval ∘ (partialOfFixList n fixVars z).fill) ≤
          Boolean.formulaSize (G.eval ∘ (partialOfFixList n rawFix (proj z)).fill))
  -- Every fiber `{z | proj z = w}` has exact cardinality `2 ^ (fixVars.length - rawFix.length)`!
  let imgSet : Finset (Fin fixVars.length) := Finset.univ.filter fun j => fixVars[j.val] ∈ rawFix
  have himg_card : #imgSet = rawFix.length := by
    rw [← Fintype.card_fin rawFix.length, ← Finset.card_univ]
    refine Finset.card_bij
      (fun (j : Fin fixVars.length) (hj : j ∈ imgSet) =>
        (⟨rawFix.idxOf fixVars[j.val],
          List.idxOf_lt_length_of_mem (by simpa [imgSet] using hj)⟩ : Fin rawFix.length))
      (fun _ _ => Finset.mem_univ _)
      (fun j₁ hj₁ j₂ hj₂ heq => by
        have h1 : fixVars[j₁.val] ∈ rawFix := by simpa [imgSet] using hj₁
        have h2 : fixVars[j₂.val] ∈ rawFix := by simpa [imgSet] using hj₂
        have hval : rawFix.idxOf fixVars[j₁.val] = rawFix.idxOf fixVars[j₂.val] :=
          congrArg Fin.val heq
        have hfx : fixVars[j₁.val] = fixVars[j₂.val] := by
          calc fixVars[j₁.val]
              = rawFix[rawFix.idxOf fixVars[j₁.val]]'(List.idxOf_lt_length_of_mem h1) :=
                (List.getElem_idxOf _).symm
            _ = rawFix[rawFix.idxOf fixVars[j₂.val]]'(List.idxOf_lt_length_of_mem h2) := by
                simp only [hval]
            _ = fixVars[j₂.val] := List.getElem_idxOf _
        exact List.nodup_iff_injective_getElem.1 hfix_nd hfx)
      (fun r _ => by
        have hr : rawFix[r.val] ∈ fixVars := hsub _ (List.getElem_mem r.isLt)
        refine ⟨⟨fixVars.idxOf rawFix[r.val], List.idxOf_lt_length_of_mem hr⟩, ?_, ?_⟩
        · simp [imgSet, List.getElem_idxOf, List.getElem_mem r.isLt]
        · ext; simp [List.getElem_idxOf, hraw_nd.idxOf_getElem r.val r.isLt])
  have hfiber_card : ∀ w : BitString rawFix.length,
      #(Finset.univ.filter fun z : BitString fixVars.length => proj z = w) =
        2 ^ (fixVars.length - rawFix.length) := by
    intro w
    have hfilt : Finset.univ.filter (fun z : BitString fixVars.length => proj z = w) =
        Fintype.piFinset fun j : Fin fixVars.length =>
          if h : j ∈ imgSet then
            {w ⟨rawFix.idxOf fixVars[j.val],
              List.idxOf_lt_length_of_mem (by simpa [imgSet] using h)⟩}
          else Finset.univ := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
      constructor
      · intro hz j
        split_ifs with hj
        · have hjr : fixVars[j.val] ∈ rawFix := by simpa [imgSet] using hj
          let r : Fin rawFix.length :=
            ⟨rawFix.idxOf fixVars[j.val], List.idxOf_lt_length_of_mem hjr⟩
          have hr_eq := congrFun hz r
          simp only [proj, r, List.getElem_idxOf, Finset.mem_singleton] at hr_eq ⊢
          have hj_eq : (⟨fixVars.idxOf fixVars[j.val],
              List.idxOf_lt_length_of_mem (List.getElem_mem j.isLt)⟩ :
              Fin fixVars.length) = j := Fin.ext (hfix_nd.idxOf_getElem j.val j.isLt)
          rw [← hr_eq]
          congr 1; exact hj_eq.symm
        · exact Finset.mem_univ _
      · intro hz
        funext r
        have hrf : rawFix[r.val] ∈ fixVars := hsub _ (List.getElem_mem r.isLt)
        let j : Fin fixVars.length :=
          ⟨fixVars.idxOf rawFix[r.val], List.idxOf_lt_length_of_mem hrf⟩
        have hj : j ∈ imgSet := by simp [imgSet, j, List.getElem_idxOf, List.getElem_mem r.isLt]
        have hzj := hz j
        simp only [hj, ↓reduceDIte, Finset.mem_singleton] at hzj
        dsimp only [proj]
        change z j = w r
        rw [hzj]
        congr 1; ext; simp [j, List.getElem_idxOf, hraw_nd.idxOf_getElem r.val r.isLt]
    rw [hfilt, Fintype.card_piFinset]
    have hptc : ∀ j : Fin fixVars.length,
        #(if h : j ∈ imgSet then
            ({w ⟨rawFix.idxOf fixVars[j.val],
              List.idxOf_lt_length_of_mem (by simpa [imgSet] using h)⟩} : Finset Bool)
          else Finset.univ) = if j ∈ imgSetᶜ then 2 else 1 := fun j => by
      by_cases hj : j ∈ imgSet <;> simp [hj]
    simp_rw [hptc]
    rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const, Finset.card_compl,
      Fintype.card_fin, himg_card]
  -- Average `hpt` over all `z` using fiberwise summation!
  have hle_exp :
      𝔼 z : BitString fixVars.length,
          (Boolean.formulaSize (G.eval ∘ (partialOfFixList n fixVars z).fill) : ℝ) ≤
        𝔼 z : BitString fixVars.length,
          (Boolean.formulaSize (G.eval ∘ (partialOfFixList n rawFix (proj z)).fill) : ℝ) :=
    Finset.expect_le_expect fun z _ => hpt z
  refine hle_exp.trans_eq ?_
  rw [Finset.expect_eq_sum_div_card, Finset.expect_eq_sum_div_card]
  simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    Nat.cast_pow, Nat.cast_ofNat]
  rw [← Finset.sum_fiberwise_of_maps_to (g := proj) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)]
  have hsum_eq :
      ∑ w : BitString rawFix.length,
          ∑ z ∈ Finset.univ.filter (fun z : BitString fixVars.length => proj z = w),
            (Boolean.formulaSize (G.eval ∘ (partialOfFixList n rawFix (proj z)).fill) : ℝ) =
        (2 ^ (fixVars.length - rawFix.length) : ℝ) *
          ∑ w : BitString rawFix.length,
            (Boolean.formulaSize (G.eval ∘ (partialOfFixList n rawFix w).fill) : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    calc ∑ z ∈ Finset.univ.filter (fun z : BitString fixVars.length => proj z = w),
            (Boolean.formulaSize (G.eval ∘ (partialOfFixList n rawFix (proj z)).fill) : ℝ)
        = ∑ _z ∈ Finset.univ.filter (fun z : BitString fixVars.length => proj z = w),
            (Boolean.formulaSize (G.eval ∘ (partialOfFixList n rawFix w).fill) : ℝ) :=
          Finset.sum_congr rfl fun z hz => by rw [(Finset.mem_filter.1 hz).2]
      _ = (#(Finset.univ.filter fun z : BitString fixVars.length => proj z = w) : ℝ) *
            (Boolean.formulaSize (G.eval ∘ (partialOfFixList n rawFix w).fill) : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = (2 ^ (fixVars.length - rawFix.length) : ℝ) *
            (Boolean.formulaSize (G.eval ∘ (partialOfFixList n rawFix w).fill) : ℝ) := by
          rw [hfiber_card w]; norm_cast
  rw [hsum_eq]
  have hle_len : rawFix.length ≤ fixVars.length :=
    himg_card ▸ (Finset.card_le_univ imgSet).trans_eq (Fintype.card_fin _)
  have hpow_split : (2 ^ fixVars.length : ℝ) =
      (2 ^ (fixVars.length - rawFix.length) : ℝ) * (2 ^ rawFix.length : ℝ) := by
    rw [← pow_add, Nat.sub_add_cancel hle_len]
  rw [hpow_split, mul_div_mul_left _ _ (by positivity)]

private theorem list_map_sum_eq_toFinset_count {α : Type*} [DecidableEq α]
    (f : α → ℝ) (l : List α) :
    (l.map f).sum = ∑ a ∈ l.toFinset, (l.count a : ℝ) * f a := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, ih, List.toFinset_cons]
    by_cases ha_mem : a ∈ l.toFinset
    · rw [Finset.insert_eq_of_mem ha_mem]
      have hstep : ∀ g ∈ l.toFinset,
          ((a :: l).count g : ℝ) * f g =
            (l.count g : ℝ) * f g + if g = a then f a else 0 := fun g _ => by
        rw [List.count_cons]
        by_cases hga : g = a
        · subst hga; simp [add_mul]
        · simp [beq_false_of_ne (Ne.symm hga), hga]
      rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, Finset.sum_ite_eq' _ a,
        ite_eq_left ha_mem, add_comm]
    · rw [Finset.sum_insert ha_mem]
      have h0 : l.count a = 0 := List.count_eq_zero.2 (by simpa using ha_mem)
      have hrest : ∀ g ∈ l.toFinset, ((a :: l).count g : ℝ) * f g = (l.count g : ℝ) * f g := by
        intro g hg
        have hne : g ≠ a := fun h => ha_mem (h ▸ hg)
        rw [List.count_cons, beq_false_of_ne (Ne.symm hne)]; simp
      rw [Finset.sum_congr rfl hrest, List.count_cons_self, h0]; simp

private theorem chooseFreeSet_bad_card_le {n k dMax L_cur B_X L_next : ℕ}
    (M : MacroTree n) (H : DMFormula n)
    (hMsz : ∀ G ∈ M.leaves, G.leafSize ≤ 2 * k)
    (hMvar : ∀ i : Fin n, (M.leaves.map (nnfLeafCountVar i)).sum ≤ 2 * nnfLeafCountVar i H)
    (hHL : H.leafSize ≤ L_cur)
    (vLight fixVars : List ℕ) (hv_lt : ∀ u ∈ vLight, u < n)
    (hfix_nd : fixVars.Nodup) (hfix_sub : ∀ u ∈ fixVars, u ∈ vLight)
    (hH_deg : ∀ j : Fin vLight.length,
      nnfLeafCountVar ⟨vLight[j.val], hv_lt _ (List.getElem_mem j.isLt)⟩ H ≤ dMax)
    (hexp_lt :
      𝔼 z : BitString fixVars.length,
          ((M.leaves.map fun G =>
            Boolean.formulaSize (G.eval ∘ (partialOfFixList n fixVars z).fill)).sum : ℝ) <
        (B_X : ℝ))
    (hLnext : B_X ≤ L_next) :
    (#{z : BitString fixVars.length |
        L_next < (M.leaves.map fun G =>
          Boolean.formulaSize (G.eval ∘ (partialOfFixList n fixVars z).fill)).sum} : ℝ) ≤
      2 ^ fixVars.length *
        Real.exp (-(2 * ((L_next : ℝ) - (B_X : ℝ)) ^ 2 /
          ((2 * k : ℝ) ^ 2 * (4 * (dMax : ℝ) * (L_cur : ℝ))))) := by
  classical
  have hfix_lt : ∀ u ∈ fixVars, u < n := fun u hu => hv_lt u (hfix_sub u hu)
  have hdeg_fix : ∀ j : Fin fixVars.length,
      (M.leaves.map (nnfLeafCountVar ⟨fixVars[j.val], hfix_lt _ (List.getElem_mem j.isLt)⟩)).sum ≤
        2 * dMax := by
    intro j
    have hmem_vL : fixVars[j.val] ∈ vLight := hfix_sub _ (List.getElem_mem j.isLt)
    let idx : Fin vLight.length :=
      ⟨vLight.idxOf fixVars[j.val], List.idxOf_lt_length_of_mem hmem_vL⟩
    have hdeg_H :
        nnfLeafCountVar ⟨fixVars[j.val], hfix_lt _ (List.getElem_mem j.isLt)⟩ H ≤ dMax := by
      have h := hH_deg idx
      have heq : (⟨vLight[idx.val], hv_lt _ (List.getElem_mem idx.isLt)⟩ : Fin n) =
          ⟨fixVars[j.val], hfix_lt _ (List.getElem_mem j.isLt)⟩ := by
        ext; exact List.getElem_idxOf _
      rwa [heq] at h
    exact (hMvar _).trans (Nat.mul_le_mul_left 2 hdeg_H)
  have hsum_deg_fix : ∑ j : Fin fixVars.length,
      (M.leaves.map (nnfLeafCountVar ⟨fixVars[j.val], hfix_lt _ (List.getElem_mem j.isLt)⟩)).sum ≤
        2 * L_cur := by
    calc ∑ j : Fin fixVars.length,
            (M.leaves.map
              (nnfLeafCountVar ⟨fixVars[j.val], hfix_lt _ (List.getElem_mem j.isLt)⟩)).sum
        ≤ ∑ j : Fin fixVars.length,
            2 * nnfLeafCountVar ⟨fixVars[j.val], hfix_lt _ (List.getElem_mem j.isLt)⟩ H :=
          Finset.sum_le_sum fun j _ => hMvar _
      _ = 2 * ∑ j : Fin fixVars.length,
            nnfLeafCountVar ⟨fixVars[j.val], hfix_lt _ (List.getElem_mem j.isLt)⟩ H :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ 2 * ∑ i : Fin n, nnfLeafCountVar i H := by
          refine Nat.mul_le_mul_left 2 ?_
          let emb : Fin fixVars.length ↪ Fin n :=
            ⟨fun j => ⟨fixVars[j.val], hfix_lt _ (List.getElem_mem j.isLt)⟩, fun j₁ j₂ heq =>
              List.nodup_iff_injective_getElem.1 hfix_nd (congrArg Fin.val heq)⟩
          have hmap : ∑ j : Fin fixVars.length, nnfLeafCountVar (emb j) H =
              ∑ i ∈ Finset.univ.map emb, nnfLeafCountVar i H :=
            (Finset.sum_map Finset.univ emb fun i => nnfLeafCountVar i H).symm
          exact hmap ▸ Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
      _ = 2 * H.leafSize := by rw [sum_nnfLeafCountVar]
      _ ≤ 2 * L_cur := Nat.mul_le_mul_left 2 hHL
  have ht_nn : (0 : ℝ) ≤ (L_next : ℝ) - (B_X : ℝ) := by
    cast_linarith [hLnext]
  have hmc := card_filter_bad_fix_le (v := 2 * k) M hMsz fixVars hfix_lt hdeg_fix
    hsum_deg_fix ht_nn
  have hsub_bad :
      (Finset.univ.filter fun z : BitString fixVars.length =>
          L_next < (M.leaves.map fun G =>
            Boolean.formulaSize (G.eval ∘ (partialOfFixList n fixVars z).fill)).sum) ⊆
      (Finset.univ.filter fun z : BitString fixVars.length =>
          (𝔼 y : BitString fixVars.length,
            ((M.leaves.map fun G =>
              Boolean.formulaSize (G.eval ∘ (partialOfFixList n fixVars y).fill)).sum : ℝ)) +
            ((L_next : ℝ) - (B_X : ℝ)) ≤
            ((M.leaves.map fun G =>
              Boolean.formulaSize (G.eval ∘ (partialOfFixList n fixVars z).fill)).sum : ℝ)) := by
    intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    have hzr : (L_next : ℝ) < ((M.leaves.map fun G =>
        Boolean.formulaSize (G.eval ∘ (partialOfFixList n fixVars z).fill)).sum : ℝ) := by
      exact_mod_cast hz
    linarith
  have hcast_2k : ((2 * k : ℕ) : ℝ) = 2 * (k : ℝ) := by push_cast; rfl
  rw [hcast_2k] at hmc
  exact (Nat.cast_le.2 (Finset.card_le_card hsub_bad)).trans hmc

/-- **Master deterministic free-set + McDiarmid round theorem (`chooseFreeSet_spec`)**:
combining `chooseFreeStep_pot_le`, `compExpScaled_nil_eq_rpWeight`, `compExpScaled_final_eq_expect`,
`binomTailScaled_init_le_exp`, `expect_formulaSize_mono_fixList`, and `card_filter_bad_fix_le`. -/
theorem chooseFreeSet_spec {n k cap a dMax L_cur B_X mLo : ℕ}
    (hk : 1 ≤ k) (hcap : (2 * (2 * k) + 5) ^ (2 * (2 * k) + 1) ≤ cap)
    (vLight : List ℕ) (hv_nd : vLight.Nodup) (hv_lt : ∀ u ∈ vLight, u < n)
    (hn'_pos : 1 ≤ vLight.length) (hmLo : mLo ≤ vLight.length / (2 * 2 ^ a))
    (H : DMFormula n) (hHL : H.leafSize ≤ L_cur)
    (hH_vars : ∀ i : Fin n, nnfLeafCountVar i H ≠ 0 → i.val ∈ vLight)
    (hH_deg : ∀ j : Fin vLight.length,
      nnfLeafCountVar ⟨vLight[j.val], hv_lt _ (List.getElem_mem j.isLt)⟩ H ≤ dMax)
    (hexp_lt :
      3 * (∑ G ∈ (nnfDecomp k H).leaves.toFinset,
          ((nnfDecomp k H).leaves.count G : ℝ) *
            ∑ ρ : PartialAssignment (Fin n),
              rpWeight (1 / (2 ^ a : ℝ)) ρ * (Boolean.formulaSize (G.eval ∘ ρ.fill) : ℝ)) <
        (B_X : ℝ))
    (hbinom_le : Real.exp (-((vLight.length : ℝ) / (2 * ((2 ^ a : ℕ) : ℝ) ^ 2))) ≤ 1 / 4) :
    let M := nnfDecomp k H
    let table := buildMinNnfTable (2 * k) cap
    let res := chooseFreeSet (2 * k) table a B_X mLo vLight (macroLeafComps (macroTreeToTokens M))
    let J := res.1
    let fixVars := res.2
    J.length = mLo ∧
    fixVars.length = vLight.length - mLo ∧
    J.Nodup ∧ fixVars.Nodup ∧
    (∀ u, u ∈ J → u ∉ fixVars) ∧
    (∀ u, u ∈ J ∨ u ∈ fixVars ↔ u ∈ vLight) ∧
    (∀ L_next : ℕ, B_X ≤ L_next →
      (#{z : BitString fixVars.length |
        L_next < (M.leaves.map fun G =>
          Boolean.formulaSize (G.eval ∘ (partialOfFixList n fixVars z).fill)).sum} : ℝ) ≤
      2 ^ fixVars.length *
        Real.exp (-(2 * ((L_next : ℝ) - (B_X : ℝ)) ^ 2 /
          ((2 * k : ℝ) ^ 2 * (4 * (dMax : ℝ) * (L_cur : ℝ)))))) := by
  classical
  intro M table res J fixVars
  have hv1 : 1 ≤ 2 * k := by omega
  have hBX : 1 ≤ B_X := by
    have hp1 : (1 : ℝ) / (2 ^ a : ℝ) ≤ 1 :=
      div_le_one_of_le₀ (by exact_mod_cast (Nat.one_le_two_pow (n := a))) (by positivity)
    have hsum_nn : 0 ≤ ∑ G ∈ (nnfDecomp k H).leaves.toFinset,
        ((nnfDecomp k H).leaves.count G : ℝ) *
          ∑ ρ : PartialAssignment (Fin n),
            rpWeight (1 / (2 ^ a : ℝ)) ρ * (Boolean.formulaSize (G.eval ∘ ρ.fill) : ℝ) :=
      Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) <|
        Finset.sum_nonneg fun ρ _ =>
          mul_nonneg (rpWeight_nonneg (by positivity) hp1 ρ) (Nat.cast_nonneg _)
    have hBX_pos : (0 : ℝ) < (B_X : ℝ) := by linarith
    exact Nat.pos_of_ne_zero (by exact_mod_cast hBX_pos.ne')
  obtain ⟨hMsz, _, _, hMvar⟩ := nnfDecomp_spec hk H
  have hM_vars : ∀ G ∈ M.leaves, ∀ u ∈ varsOfNnfToks (nnfToTokens G), u ∈ vLight := by
    intro G hG u hu
    have hult : u < n := mem_varsOfNnfToks_of_nnfToTokens hu
    have hsum_pos : 0 < (M.leaves.map (nnfLeafCountVar ⟨u, hult⟩)).sum :=
      (nnfLeafCountVar_pos_of_mem_varsOfNnfToks hult G hu).trans_le
        (List.le_sum_of_mem (List.mem_map.2 ⟨G, hG, rfl⟩))
    have := hMvar ⟨u, hult⟩
    exact hH_vars ⟨u, hult⟩ (by dsimp only [M] at hsum_pos; omega)
  set comps := macroLeafComps (macroTreeToTokens M) with hcomps_def
  have hcomps_eq : comps = M.leaves.map nnfToTokens := macroLeafComps_toTokens M
  have hinit_exp :
      (totalExpScaled (2 * k) table a [] comps : ℝ) =
        (2 ^ ((a + 1) * (2 * k)) : ℝ) *
          ∑ G ∈ M.leaves.toFinset,
            (M.leaves.count G : ℝ) *
              ∑ ρ : PartialAssignment (Fin n),
                rpWeight (1 / (2 ^ a : ℝ)) ρ * (Boolean.formulaSize (G.eval ∘ ρ.fill) : ℝ) := by
    unfold totalExpScaled
    rw [hcomps_eq, List.map_map, ← list_map_sum_eq_toFinset_count _ M.leaves,
      Nat.cast_list_sum, List.map_map, ← List.sum_map_mul_left]
    congr 1
    exact List.map_congr_left fun G hG => compExpScaled_nil_eq_rpWeight hv1 hcap G (hMsz G hG)
  have hpot_init_lt :
      condPot (2 * k) table a vLight.length B_X mLo comps [] 0 vLight.length <
        B_X * 2 ^ ((a + 1) * (2 * k)) * 2 ^ (a * vLight.length) := by
    have hlt_r : (condPot (2 * k) table a vLight.length B_X mLo comps [] 0 vLight.length : ℝ) <
        ((B_X * 2 ^ ((a + 1) * (2 * k)) * 2 ^ (a * vLight.length) : ℕ) : ℝ) := by
      unfold condPot
      push_cast
      rw [hinit_exp]
      have hbin := (binomTailScaled_init_le_exp hn'_pos hmLo).trans
        (mul_le_mul_of_nonneg_left hbinom_le (by positivity))
      have hDX : (0 : ℝ) < (2 ^ ((a + 1) * (2 * k)) : ℝ) := by positivity
      have hDE : (0 : ℝ) < (2 ^ (a * vLight.length) : ℝ) := by positivity
      have hBX_pos : (0 : ℝ) < (B_X : ℝ) := by positivity
      have hmul := mul_le_mul_of_nonneg_left hbin
        (show (0 : ℝ) ≤ 2 * (B_X : ℝ) * (2 ^ ((a + 1) * (2 * k)) : ℝ) by positivity)
      have hpos_all := mul_pos (mul_pos hBX_pos hDX) hDE
      nlinarith [mul_pos hDX hDE]
    exact_mod_cast hlt_r
  set foldRes := vLight.foldl (chooseFreeStep (2 * k) table a vLight.length B_X mLo comps)
    ([], 0, vLight.length)
  obtain ⟨_, hcnt_eq, _, hdec_all, hpot_le⟩ :=
    chooseFreeStep_pot_le (v := 2 * k) (n' := vLight.length) (B_X := B_X) (mLo := mLo)
      table comps vLight [] 0 vLight.length hv_nd rfl le_rfl (fun _ _ _ h => by simp at h)
  have hpot_final_lt :
      condPot (2 * k) table a vLight.length B_X mLo comps foldRes.1 foldRes.2.1 0 <
        B_X * 2 ^ ((a + 1) * (2 * k)) * 2 ^ (a * vLight.length) :=
    lt_of_le_of_lt hpot_le hpot_init_lt
  set rawJ := vLight.filter fun u =>
    match foldRes.1.find? fun p => decide (p.1 = u) with | some (_, true) => true | _ => false
  set rawFix := vLight.filter fun u =>
    match foldRes.1.find? fun p => decide (p.1 = u) with | some (_, false) => true | _ => false
  have hrawJ_len : mLo ≤ rawJ.length := by
    have hcnt : foldRes.2.1 = rawJ.length := by simpa [rawJ] using hcnt_eq
    by_contra hlt
    have htail : binomTailScaled a vLight.length foldRes.2.1 0 mLo = 2 ^ (a * vLight.length) := by
      unfold binomTailScaled binomRow
      simp only [Nat.sub_zero, Function.iterate_zero, id_eq]
      cases hsub : mLo - foldRes.2.1 with
      | zero => omega
      | succ d => simp
    unfold condPot at hpot_final_lt
    rw [htail] at hpot_final_lt
    have hpos : 1 ≤ B_X * 2 ^ ((a + 1) * (2 * k)) * 2 ^ (a * vLight.length) :=
      Nat.mul_pos (Nat.mul_pos hBX (Nat.two_pow_pos _)) (Nat.two_pow_pos _)
    nlinarith
  have hJ_def : J = rawJ.take mLo := rfl
  have hfix_def : fixVars = vLight.filter fun u => !J.contains u := rfl
  have hJ_len : J.length = mLo := by
    rw [hJ_def, List.length_take, Nat.min_eq_left hrawJ_len]
  have hJ_nd : J.Nodup := (List.take_sublist mLo rawJ).nodup (hv_nd.filter _)
  have hfix_nd : fixVars.Nodup := hv_nd.filter _
  have hJ_sub_vLight : ∀ u ∈ J, u ∈ vLight := fun u hu =>
    (List.mem_filter.1 (List.mem_of_mem_take (hJ_def ▸ hu))).1
  have hJ_disj_fix : ∀ u, u ∈ J → u ∉ fixVars := fun u hu hfix => by
    rw [hfix_def] at hfix
    exact absurd hu (by simpa using (List.mem_filter.1 hfix).2)
  have hJ_or_fix : ∀ u, u ∈ J ∨ u ∈ fixVars ↔ u ∈ vLight := fun u => by
    constructor
    · rintro (hJ | hF)
      · exact hJ_sub_vLight u hJ
      · exact (List.mem_filter.1 (hfix_def ▸ hF)).1
    · intro hv
      by_cases hJ : u ∈ J
      · exact Or.inl hJ
      · rw [hfix_def]
        exact Or.inr (List.mem_filter.2 ⟨hv, by simp [List.contains_eq_mem, hJ]⟩)
  have hfix_len : fixVars.length = vLight.length - mLo := by
    have hcount := List.length_eq_length_filter_add (fun u => J.contains u) (l := vLight)
    have hfilt_J : (vLight.filter fun u => J.contains u).length = J.length := by
      have hperm : (vLight.filter fun u => J.contains u).toFinset = J.toFinset := by
        ext u
        simp only [List.mem_toFinset, List.mem_filter, List.contains_eq_mem, decide_eq_true_eq]
        exact ⟨fun h => h.2, fun h => ⟨hJ_sub_vLight u h, h⟩⟩
      rw [← List.toFinset_card_of_nodup (hv_nd.filter _),
        ← List.toFinset_card_of_nodup hJ_nd, hperm]
    rw [hfilt_J, hJ_len, ← hfix_def] at hcount
    omega
  have hrawFix_sub : ∀ u ∈ rawFix, u ∈ fixVars := by
    intro u hu
    obtain ⟨hv, hdecF⟩ := List.mem_filter.1 hu
    refine ((hJ_or_fix u).2 hv).resolve_left fun hJ => ?_
    rw [hJ_def] at hJ
    have hdecT := (List.mem_filter.1 (List.mem_of_mem_take hJ)).2
    cases hfind : foldRes.1.find? (fun p => decide (p.1 = u)) with
    | none => simp [hfind] at hdecF
    | some p =>
      rcases p with ⟨_, b⟩
      cases b <;> simp [hfind] at hdecT hdecF
  have hexpect_nat_sum : ∀ {α : Type} [Fintype α] (g : DMFormula n → α → ℕ),
      (𝔼 x : α, ((M.leaves.map fun G => g G x).sum : ℝ)) =
        (M.leaves.map fun G => 𝔼 x : α, (g G x : ℝ)).sum := by
    intro α _ g
    induction M.leaves with
    | nil => simp [Finset.expect_const_zero]
    | cons G Gs ih =>
      simp only [List.map_cons, List.sum_cons, Nat.cast_add, Finset.expect_add_distrib, ih]
  have hexp_final_lt :
      𝔼 z : BitString fixVars.length,
          ((M.leaves.map fun G =>
            Boolean.formulaSize (G.eval ∘ (partialOfFixList n fixVars z).fill)).sum : ℝ) <
        (B_X : ℝ) := by
    have hW_lt : totalExpScaled (2 * k) table a foldRes.1 comps <
        B_X * 2 ^ ((a + 1) * (2 * k)) := by
      unfold condPot at hpot_final_lt
      exact Nat.lt_of_mul_lt_mul_right (a := 2 ^ (a * vLight.length)) (by omega)
    have hraw_eq :
        (totalExpScaled (2 * k) table a foldRes.1 comps : ℝ) =
          (2 ^ ((a + 1) * (2 * k)) : ℝ) *
            𝔼 w : BitString rawFix.length,
              ((M.leaves.map fun G =>
                Boolean.formulaSize (G.eval ∘ (partialOfFixList n rawFix w).fill)).sum : ℝ) := by
      unfold totalExpScaled
      rw [hcomps_eq, List.map_map, Nat.cast_list_sum, List.map_map, hexpect_nat_sum,
        ← List.sum_map_mul_left]
      congr 1
      exact List.map_congr_left fun G hG =>
        compExpScaled_final_eq_expect hv1 hcap foldRes.1 vLight hv_nd hdec_all G
          (hMsz G hG) (hM_vars G hG)
    have hmono :
        𝔼 z : BitString fixVars.length,
            ((M.leaves.map fun G =>
              Boolean.formulaSize (G.eval ∘ (partialOfFixList n fixVars z).fill)).sum : ℝ) ≤
          𝔼 w : BitString rawFix.length,
            ((M.leaves.map fun G =>
              Boolean.formulaSize (G.eval ∘ (partialOfFixList n rawFix w).fill)).sum : ℝ) := by
      rw [hexpect_nat_sum, hexpect_nat_sum]
      exact List.sum_le_sum fun G _ =>
        expect_formulaSize_mono_fixList G (hv_nd.filter _) hfix_nd hrawFix_sub
    have hW_lt_r : (totalExpScaled (2 * k) table a foldRes.1 comps : ℝ) <
        (B_X : ℝ) * (2 ^ ((a + 1) * (2 * k)) : ℝ) := by exact_mod_cast hW_lt
    rw [hraw_eq] at hW_lt_r
    have hDX : (0 : ℝ) < (2 ^ ((a + 1) * (2 * k)) : ℝ) := by positivity
    exact lt_of_le_of_lt hmono (by nlinarith)
  exact ⟨hJ_len, hfix_len, hJ_nd, hfix_nd, hJ_disj_fix, hJ_or_fix, fun L_next hLnext =>
    chooseFreeSet_bad_card_le M H hMsz hMvar hHL vLight fixVars hv_lt hfix_nd
      (fun u hu => (List.mem_filter.1 hu).1) hH_deg hexp_final_lt hLnext⟩

/-- Binary-tape encoding of `SpineState`. -/
enc_structure encSpineState : SpineState where
  done : encBool,
  isBranch : encBool,
  isOr : encBool,
  ctxL : encNnfToks,
  ctxR : encNnfToks,
  cur : encNnfToks,
  u1 : encNnfToks,
  u2 : encNnfToks

theorem spineWalkStep_bounds (k : ℕ) (toks : List NnfTok) (i : ℕ) :
    let st := (spineWalkStep k)^[i] ⟨false, false, false, [], [], toks, [], []⟩
    (st.done = false → st.ctxL.length + st.ctxR.length + st.cur.length ≤ toks.length) ∧
    st.ctxL.length + st.ctxR.length ≤ toks.length ∧ st.cur.length ≤ toks.length ∧
    st.u1.length ≤ toks.length ∧ st.u2.length ≤ toks.length ∧
    (∀ t ∈ st.ctxL, t ∈ toks) ∧ (∀ t ∈ st.ctxR, t ∈ toks) ∧
    (∀ t ∈ st.cur, t ∈ toks) ∧ (∀ t ∈ st.u1, t ∈ toks) ∧ (∀ t ∈ st.u2, t ∈ toks) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    set st := (spineWalkStep k)^[i] ⟨false, false, false, [], [], toks, [], []⟩
    obtain ⟨hlen, hLR, hcurLen, hu1, hu2, hL, hR, hC, hU1, hU2⟩ := ih
    dsimp only [spineWalkStep]
    by_cases hdone : st.done = true
    · simp only [hdone, ↓reduceIte]
      exact ⟨(fun h => by cases h), hLR, hcurLen, hu1, hu2, hL, hR, hC, hU1, hU2⟩
    · have hdoneF : st.done = false := Bool.eq_false_iff.2 hdone
      have htot := hlen hdoneF
      simp only [hdoneF, Bool.false_eq_true, ↓reduceIte]
      cases hcur : st.cur with
      | nil =>
        simp only [hcur] at htot hcurLen hC ⊢
        exact ⟨(fun h => by cases h), hLR, hcurLen, by simp, hu2, hL, hR, hC,
          fun _ h => by simp at h, hU2⟩
      | cons op rest =>
        simp only [hcur] at htot hcurLen hC ⊢
        have hop : op ∈ toks := hC op (List.mem_cons_self ..)
        have hrest : ∀ t ∈ rest, t ∈ toks := fun t ht => hC t (List.mem_cons_of_mem _ ht)
        have hrl : rest.length + 1 = (op :: rest).length := by simp
        by_cases htag : (op.tag = 4 || op.tag = 5) = true
        · simp only [htag, ↓reduceIte]
          set sp := prefixSpan rest
          by_cases hboth : (k < leafCountToks (rest.take sp) &&
              k < leafCountToks (rest.drop sp)) = true
          · simp only [hboth, ↓reduceIte]
            exact ⟨(fun h => by cases h), hLR, hcurLen, by simp; omega, by simp; omega, hL, hR, hC,
              fun t ht => hrest t (List.mem_of_mem_take ht),
              fun t ht => hrest t (List.mem_of_mem_drop ht)⟩
          · simp only [hboth, Bool.false_eq_true, ↓reduceIte]
            by_cases hla : leafCountToks (rest.take sp) ≤ k
            · simp only [hla, ↓reduceIte]
              by_cases hlc : leafCountToks st.ctxL + leafCountToks st.ctxR +
                  leafCountToks (rest.take sp) ≤ k
              · simp only [hlc, ↓reduceIte]
                refine ⟨(fun _ => by simp; omega), by simp; omega, by simp; omega, hu1, hu2,
                  fun t ht => by
                    rcases List.mem_append.1 ht with ht | ht
                    · exact hL t ht
                    · rcases List.mem_cons.1 ht with rfl | ht
                      · exact hop
                      · exact hrest t (List.mem_of_mem_take ht),
                  hR, fun t ht => hrest t (List.mem_of_mem_drop ht), hU1, hU2⟩
              · simp only [hlc, ↓reduceIte]
                refine ⟨(fun h => by cases h), by simp; omega, hcurLen, by simp; omega, hu2,
                  fun t ht => by
                    rcases List.mem_append.1 ht with ht | ht
                    · exact hL t ht
                    · rcases List.mem_cons.1 ht with rfl | ht
                      · exact hop
                      · exact hrest t (List.mem_of_mem_take ht),
                  hR, hC, fun t ht => hrest t (List.mem_of_mem_drop ht), hU2⟩
            · simp only [hla, ↓reduceIte]
              by_cases hlc : leafCountToks st.ctxL + leafCountToks st.ctxR +
                  leafCountToks (rest.drop sp) ≤ k
              · simp only [hlc, ↓reduceIte]
                refine ⟨(fun _ => by simp; omega), by simp; omega, by simp; omega, hu1, hu2,
                  fun t ht => by
                    rcases List.mem_append.1 ht with ht | ht
                    · exact hL t ht
                    · simp only [List.mem_singleton] at ht; subst ht; exact hop,
                  fun t ht => by
                    rcases List.mem_append.1 ht with ht | ht
                    · exact hrest t (List.mem_of_mem_drop ht)
                    · exact hR t ht,
                  fun t ht => hrest t (List.mem_of_mem_take ht), hU1, hU2⟩
              · simp only [hlc, ↓reduceIte]
                refine ⟨(fun h => by cases h), by simp; omega, hcurLen, by simp; omega, hu2,
                  fun t ht => by
                    rcases List.mem_append.1 ht with ht | ht
                    · exact hL t ht
                    · simp only [List.mem_singleton] at ht; subst ht; exact hop,
                  fun t ht => by
                    rcases List.mem_append.1 ht with ht | ht
                    · exact hrest t (List.mem_of_mem_drop ht)
                    · exact hR t ht,
                  hC, fun t ht => hrest t (List.mem_of_mem_take ht), hU2⟩
        · simp only [htag, Bool.false_eq_true, ↓reduceIte]
          exact ⟨(fun h => by cases h), hLR, hcurLen, hcurLen, hu2, hL, hR, hC, hC, hU2⟩

/-- Reassemble one `MacroTok` under `rho` using canonicalizer `table`. -/
@[expose]
def reassembleMacroTok (v : ℕ) (table : List MinNnfEntry)
    (rho : List (ℕ × Bool)) (tok : MacroTok) : List NnfTok :=
  if tok.tag = 0 then canonWithTable v table (restrictNnfToks rho tok.comp)
  else if tok.tag = 1 then [⟨4, 0⟩]
  else [⟨5, 0⟩]

/-- Length-capped variant of `compExpScaled` that truncates `ternEnum` at `v` so malformed
components with `|vars| > v` still run in polynomial time; agrees identically with `compExpScaled`
whenever `(varsOfNnfToks toks).length ≤ v`. -/
@[expose]
def compExpScaledCap (v : ℕ) (table : List MinNnfEntry) (a : ℕ)
    (dec : List (ℕ × Bool)) (toks : List NnfTok) : ℕ :=
  let us := varsOfNnfToks toks
  2 ^ ((a + 1) * (v - us.length)) *
    ((ternEnum (min us.length v)).map fun t =>
      ternWeight a us dec t * canonLeafSize v table (restrictNnfToks (ternToPartial us t) toks)).sum

/-- Sum of `compExpScaledCap` across all macro-tree leaf components. -/
@[expose]
def totalExpScaledCap (v : ℕ) (table : List MinNnfEntry) (a : ℕ)
    (dec : List (ℕ × Bool)) (comps : List (List NnfTok)) : ℕ :=
  (comps.map (compExpScaledCap v table a dec)).sum

/-- Capped integer conditional potential combining expected size and tail bound. -/
@[expose]
def condPotCap (v : ℕ) (table : List MinNnfEntry) (a n' B_X mLo : ℕ)
    (comps : List (List NnfTok)) (dec : List (ℕ × Bool)) (c rem : ℕ) : ℕ :=
  totalExpScaledCap v table a dec comps * 2 ^ (a * n') +
    2 * B_X * 2 ^ ((a + 1) * v) * binomTailScaled a n' c rem mLo

/-- One greedy conditional-expectation decision step using `condPotCap`. -/
@[expose]
def chooseFreeStepCap (v : ℕ) (table : List MinNnfEntry) (a n' B_X mLo : ℕ)
    (comps : List (List NnfTok)) (st : List (ℕ × Bool) × ℕ × ℕ) (u : ℕ) :
    List (ℕ × Bool) × ℕ × ℕ :=
  let (dec, c, rem) := st
  let rem' := rem - 1
  let pIn := condPotCap v table a n' B_X mLo comps ((u, true) :: dec) (c + 1) rem'
  let pOut := condPotCap v table a n' B_X mLo comps ((u, false) :: dec) c rem'
  if pIn ≤ pOut then ((u, true) :: dec, c + 1, rem') else ((u, false) :: dec, c, rem')

/-- Capped deterministic `(J, fixVars)` chooser agreeing with `chooseFreeSet`. -/
@[expose]
def chooseFreeSetCap (v : ℕ) (table : List MinNnfEntry) (a B_X mLo : ℕ)
    (vLight : List ℕ) (comps : List (List NnfTok)) : List ℕ × List ℕ :=
  let n' := vLight.length
  let res := vLight.foldl (chooseFreeStepCap v table a n' B_X mLo comps) ([], 0, n')
  let rawJ := vLight.filter fun u =>
    match res.1.find? fun p => decide (p.1 = u) with
    | some (_, true) => true
    | _ => false
  let J := rawJ.take mLo
  let fixVars := vLight.filter fun u => !(J.contains u)
  (J, fixVars)

theorem chooseFreeSetCap_eq {v a B_X mLo : ℕ} {table : List MinNnfEntry}
    {vLight : List ℕ} {comps : List (List NnfTok)}
    (hcomps : ∀ c ∈ comps, (varsOfNnfToks c).length ≤ v) :
    chooseFreeSetCap v table a B_X mLo vLight comps =
      chooseFreeSet v table a B_X mLo vLight comps := by
  have htot : ∀ dec,
      totalExpScaledCap v table a dec comps = totalExpScaled v table a dec comps := by
    intro dec
    unfold totalExpScaledCap totalExpScaled
    congr 1
    refine List.map_congr_left fun c hc => ?_
    simp only [compExpScaledCap, compExpScaled, Nat.min_eq_left (hcomps c hc)]
  have hstep : chooseFreeStepCap v table a vLight.length B_X mLo comps =
      chooseFreeStep v table a vLight.length B_X mLo comps := by
    funext ⟨dec, c, rem⟩ u
    simp only [chooseFreeStepCap, chooseFreeStep, condPotCap, condPot, htot]
    rfl
  unfold chooseFreeSetCap chooseFreeSet
  simp only [hstep]

/-- Streaming accumulator transition for `List.sum`. -/
@[expose]
def streamSumNext (p : ℕ × Option ℕ) : ℕ :=
  match p.2 with | some x => p.1 + x | none => p.1

/-- Streaming emission rule flushing the final sum on `none`. -/
@[expose]
def streamSumEmit (p : ℕ × Option ℕ) : List ℕ :=
  match p.2 with | some _ => [] | none => [p.1]

theorem streamState_streamSumNext_some (L : List ℕ) (acc j : ℕ) :
    streamState acc streamSumNext (L.map some) j = acc + (L.take j).sum := by
  unfold streamState
  rw [← List.map_take]
  generalize L.take j = xs
  induction xs generalizing acc with
  | nil => simp
  | cons a xs ih =>
    simp only [List.map_cons, List.foldl_cons, List.sum_cons]
    rw [show streamSumNext (acc, some a) = acc + a from rfl, ih, Nat.add_assoc]

private theorem streamEmit_streamSum_some (L : List ℕ) (acc : ℕ) :
    streamEmit streamSumNext (fun p => encList encNat (streamSumEmit p)) acc (L.map some) = [] := by
  induction L generalizing acc with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.map_cons, streamEmit]
    rw [show streamSumEmit (acc, some a) = [] from rfl, encList_nil, List.nil_append]
    exact ih _

private theorem streamEmit_append {α σ : Type*} (next : σ × α → σ) (emit : σ × α → List Bool)
    (s : σ) (L₁ L₂ : List α) :
    streamEmit next emit s (L₁ ++ L₂) =
      streamEmit next emit s L₁ ++
        streamEmit next emit (L₁.foldl (fun st a => next (st, a)) s) L₂ := by
  induction L₁ generalizing s with
  | nil => simp [streamEmit]
  | cons a xs ih => simp [streamEmit, ih, List.append_assoc]

theorem streamEmit_streamSum_eq (L : List ℕ) :
    encList encNat [L.sum] =
      streamEmit streamSumNext (fun p => encList encNat (streamSumEmit p)) 0
        (L.map some ++ [none]) := by
  rw [streamEmit_append, streamEmit_streamSum_some, List.nil_append]
  have hfold : (L.map some).foldl (fun st a => streamSumNext (st, a)) 0 = L.sum := by
    have h := streamState_streamSumNext_some L 0 L.length
    unfold streamState at h
    rw [List.take_of_length_le (by simp), List.take_length, Nat.zero_add] at h
    exact h
  rw [hfold]
  simp [streamEmit, streamSumEmit, encList_nil]

/-- Self-delimiting bit-vector key `encNnfToks toks ++ [true]` for LSB radix sort. -/
@[expose]
def toksKey (toks : List NnfTok) : List Bool :=
  encNnfToks toks ++ [true]

theorem evalBits_toksKey_inj {b : ℕ} {t₁ t₂ : List NnfTok}
    (h1 : (encNnfToks t₁).length < b) (h2 : (encNnfToks t₂).length < b)
    (heq : evalBits b (toksKey t₁) = evalBits b (toksKey t₂)) : t₁ = t₂ := by
  have hbit : ∀ i < b, (toksKey t₁).getD i false = (toksKey t₂).getD i false := fun i hi => by
    have h := congrArg (fun n => n.testBit i) heq
    simpa [testBit_evalBits, hi] using h
  have hlen : (encNnfToks t₁).length = (encNnfToks t₂).length := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hb := hbit (encNnfToks t₂).length h2
      have hR : (toksKey t₂).getD (encNnfToks t₂).length false = true := by
        simp [toksKey, List.getD_eq_getElem?_getD]
      have hL : (toksKey t₁).getD (encNnfToks t₂).length false = false := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by
          simp only [toksKey, List.length_append, List.length_singleton]; omega)]; rfl
      rw [hL, hR] at hb; cases hb
    · have hb := hbit (encNnfToks t₁).length h1
      have hL : (toksKey t₁).getD (encNnfToks t₁).length false = true := by
        simp [toksKey, List.getD_eq_getElem?_getD]
      have hR : (toksKey t₂).getD (encNnfToks t₁).length false = false := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by
          simp only [toksKey, List.length_append, List.length_singleton]; omega)]; rfl
      rw [hL, hR] at hb; cases hb
  apply encNnfToks.injective
  refine List.ext_getElem hlen fun i hi1 hi2 => ?_
  have hb := hbit i (hi1.trans h1)
  have hL : (toksKey t₁).getD i false = (encNnfToks t₁)[i] := by
    rw [toksKey, List.getD_eq_getElem?_getD, List.getElem?_append_left hi1,
      List.getElem?_eq_getElem hi1, Option.getD_some]
  have hR : (toksKey t₂).getD i false = (encNnfToks t₂)[i] := by
    rw [toksKey, List.getD_eq_getElem?_getD, List.getElem?_append_left hi2,
      List.getElem?_eq_getElem hi2, Option.getD_some]
  rwa [hL, hR] at hb

/-- Keyed formula pair `(toksKey toks, toks)` used for radix sorting. -/
abbrev KeyTok := List Bool × List NnfTok

/-- Run-length deduplication state storing the active key/token and multiplicity. -/
abbrev DedupSt := Option (KeyTok × ℕ)

/-- Streaming state transition for sorted run-length deduplication. -/
@[expose]
def dedupNext (p : DedupSt × Option KeyTok) : DedupSt :=
  match p.2 with
  | none => none
  | some kt =>
    match p.1 with
    | none => some (kt, 1)
    | some (kt0, c) => if kt.1 = kt0.1 then some (kt0, c + 1) else some (kt, 1)

/-- Streaming emission function for sorted run-length deduplication. -/
@[expose]
def dedupEmit (p : DedupSt × Option KeyTok) : List (List NnfTok × ℕ) :=
  match p.2 with
  | none => match p.1 with | none => [] | some (kt0, c) => [(kt0.2, c)]
  | some kt =>
    match p.1 with
    | none => []
    | some (kt0, c) => if kt.1 = kt0.1 then [] else [(kt0.2, c)]

/-- Execute the run-length deduplication transducer over an option-terminated stream. -/
@[expose]
def dedupRun (st : DedupSt) : List (Option KeyTok) → List (List NnfTok × ℕ)
  | [] => []
  | a :: xs => dedupEmit (st, a) ++ dedupRun (dedupNext (st, a)) xs

/-- Deduplicate adjacent equal keys in a radix-sorted `KeyTok` list with counts. -/
@[expose]
def dedupSorted (L : List KeyTok) : List (List NnfTok × ℕ) :=
  dedupRun none (L.map some ++ [none])

theorem encList_dedupRun (st : DedupSt) (xs : List (Option KeyTok)) :
    encList (encProd encNnfToks encNat) (dedupRun st xs) =
      streamEmit dedupNext (fun p => encList (encProd encNnfToks encNat) (dedupEmit p)) st xs := by
  induction xs generalizing st with
  | nil => rfl
  | cons a xs ih => simp only [dedupRun, encList_append, streamEmit, ih]

private theorem dedupRun_weighted_sum (f : List NnfTok → ℕ)
    (st : DedupSt) (L : List KeyTok)
    (hkey : ∀ a ∈ L, ∀ b ∈ L, a.1 = b.1 → a.2 = b.2)
    (hst : ∀ kt0 c, st = some (kt0, c) → ∀ a ∈ L, a.1 = kt0.1 → a.2 = kt0.2) :
    ((dedupRun st (L.map some ++ [none])).map fun p => p.2 * f p.1).sum =
      (match st with | none => 0 | some (kt0, c) => c * f kt0.2) +
        (L.map fun p => f p.2).sum := by
  induction L generalizing st with
  | nil =>
    cases st with
    | none => simp [dedupRun, dedupEmit]
    | some q => rcases q with ⟨kt0, c⟩; simp [dedupRun, dedupEmit]
  | cons a xs ih =>
    have hkey' : ∀ x ∈ xs, ∀ y ∈ xs, x.1 = y.1 → x.2 = y.2 := fun x hx y hy =>
      hkey x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)
    simp only [List.map_cons, List.cons_append, dedupRun, List.map_append, List.sum_append]
    cases st with
    | none =>
      simp only [dedupEmit, dedupNext, List.map_nil, List.sum_nil, Nat.zero_add]
      rw [ih (some (a, 1)) hkey' (fun _ _ h => by
        cases h; intro b hb heq; exact hkey b (List.mem_cons_of_mem _ hb) a
          (List.mem_cons_self ..) heq)]
      simp only [Nat.one_mul, List.sum_cons]
    | some q =>
      rcases q with ⟨kt0, c⟩
      simp only [dedupEmit, dedupNext]
      by_cases hk : a.1 = kt0.1
      · simp only [hk, ↓reduceIte, List.map_nil, List.sum_nil, Nat.zero_add]
        have ha2 : a.2 = kt0.2 := hst kt0 c rfl a (List.mem_cons_self ..) hk
        rw [ih (some (kt0, c + 1)) hkey' (fun _ _ h => by
          cases h; intro b hb heq; exact hst kt0 c rfl b (List.mem_cons_of_mem _ hb) heq)]
        simp only [ha2, List.sum_cons]
        ring
      · simp only [hk, ↓reduceIte, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          Nat.add_zero]
        rw [ih (some (a, 1)) hkey' (fun _ _ h => by
          cases h; intro b hb heq; exact hkey b (List.mem_cons_of_mem _ hb) a
            (List.mem_cons_self ..) heq)]
        simp only [Nat.one_mul]

theorem dedupSorted_weighted_sum (f : List NnfTok → ℕ) (L : List KeyTok)
    (hkey : ∀ a ∈ L, ∀ b ∈ L, a.1 = b.1 → a.2 = b.2) :
    ((dedupSorted L).map fun p => p.2 * f p.1).sum = (L.map fun p => f p.2).sum := by
  have h := dedupRun_weighted_sum f none L hkey (fun _ _ h => by cases h)
  simpa [dedupSorted] using h

private theorem dedupRun_mem_and_cnt (st : DedupSt) (L : List KeyTok) :
    ∀ p ∈ dedupRun st (L.map some ++ [none]),
      (p.1 ∈ L.map Prod.snd ∨ ∃ kt0 c, st = some (kt0, c) ∧ p.1 = kt0.2) ∧
      p.2 ≤ (match st with | none => 0 | some (_, c) => c) + L.length := by
  induction L generalizing st with
  | nil =>
    cases st with
    | none => simp [dedupRun, dedupEmit]
    | some q =>
      rcases q with ⟨kt0, c⟩
      intro p hp
      simp only [List.map_nil, List.nil_append, dedupRun, dedupEmit, List.append_nil,
        List.mem_singleton] at hp
      subst hp
      exact ⟨Or.inr ⟨kt0, c, rfl, rfl⟩, by simp⟩
  | cons a xs ih =>
    intro p hp
    simp only [List.map_cons, List.cons_append, dedupRun, List.mem_append] at hp
    cases st with
    | none =>
      simp only [dedupEmit, List.not_mem_nil, false_or, dedupNext] at hp
      obtain ⟨hm, hc⟩ := ih (some (a, 1)) p hp
      refine ⟨?_, by simp only [List.length_cons] at hc ⊢; omega⟩
      rcases hm with h1 | ⟨kt0, c, hEq, h2⟩
      · exact Or.inl (List.mem_cons_of_mem _ h1)
      · cases hEq; exact Or.inl (h2 ▸ List.mem_cons_self ..)
    | some q =>
      rcases q with ⟨kt0, c⟩
      by_cases hk : a.1 = kt0.1
      · simp only [dedupEmit, dedupNext, hk, ↓reduceIte, List.not_mem_nil, false_or] at hp
        obtain ⟨hm, hc⟩ := ih (some (kt0, c + 1)) p hp
        refine ⟨?_, by simp only [List.length_cons] at hc ⊢; omega⟩
        rcases hm with h1 | ⟨kt1, c1, hEq, h2⟩
        · exact Or.inl (List.mem_cons_of_mem _ h1)
        · cases hEq; exact Or.inr ⟨kt0, c, rfl, h2⟩
      · simp only [dedupEmit, dedupNext, hk, ↓reduceIte, List.mem_singleton] at hp
        rcases hp with rfl | hp'
        · exact ⟨Or.inr ⟨kt0, c, rfl, rfl⟩, by simp⟩
        · obtain ⟨hm, hc⟩ := ih (some (a, 1)) p hp'
          refine ⟨?_, by simp only [List.length_cons] at hc ⊢; omega⟩
          rcases hm with h1 | ⟨kt1, c1, hEq, h2⟩
          · exact Or.inl (List.mem_cons_of_mem _ h1)
          · cases hEq; exact Or.inl (h2 ▸ List.mem_cons_self ..)

theorem dedupSorted_mem_and_cnt (L : List KeyTok) :
    ∀ p ∈ dedupSorted L, p.1 ∈ L.map Prod.snd ∧ p.2 ≤ L.length := by
  intro p hp
  obtain ⟨hm, hc⟩ := dedupRun_mem_and_cnt none L p hp
  exact ⟨hm.resolve_right (by rintro ⟨_, _, h, _⟩; cases h), by simpa using hc⟩

/-- Exact `#SAT` of an `NnfTok` formula over the given active variable list `vars`. -/
@[expose]
def satCountOnVars : List ℕ → List NnfTok → ℕ
  | [], toks => if evalNnfToks [] toks then 1 else 0
  | v :: vs, toks =>
      satCountOnVars vs (restrictNnfToks [(v, false)] toks) +
      satCountOnVars vs (restrictNnfToks [(v, true)] toks)

/-- Weighted active formula node used in brute-force `#SAT` doubling passes. -/
structure WeightedNode where
  /-- Remaining active variable indices to branch on. -/
  vars : List ℕ
  /-- Prefix-token NNF formula representation. -/
  toks : List NnfTok
  /-- Multiplicity weight carried by this formula node. -/
  weight : ℕ
  deriving DecidableEq

/-- Binary-tape encoding of `WeightedNode`. -/
enc_structure encWeightedNode : WeightedNode where
  vars : (encList encNat),
  toks : encNnfToks,
  weight : encNat

/-- Branch one `WeightedNode` on its head active variable. -/
@[expose]
def branchWeightedStep (p : WeightedNode) : List WeightedNode :=
  match p.vars with
  | [] => [p]
  | v :: vs =>
      [⟨vs, restrictNnfToks [(v, false)] p.toks, p.weight⟩,
       ⟨vs, restrictNnfToks [(v, true)] p.toks, p.weight⟩]

/-- Apply `branchWeightedStep` across a list of weighted nodes. -/
@[expose]
def branchWeightedPass (L : List WeightedNode) : List WeightedNode :=
  L.flatMap branchWeightedStep

/-- Weighted brute-force `#SAT` over `steps` variable-branching passes. -/
@[expose]
def bruteForceWeighted (steps : ℕ) (L : List WeightedNode) : ℕ :=
  ((branchWeightedPass^[steps] L).map fun q =>
    if evalNnfToks [] q.toks then q.weight else 0).sum

theorem branchWeightedStep_bounds (p : WeightedNode) :
    (branchWeightedStep p).length ≤ 2 ∧
    ∀ q ∈ branchWeightedStep p,
      q.vars.length ≤ p.vars.length ∧ (∀ u ∈ q.vars, u ∈ p.vars) ∧
      q.toks.length ≤ max 1 p.toks.length ∧
      (∀ t ∈ q.toks, (encNnfTok t).length ≤
        listMax (fun x => (encNnfTok x).length) p.toks + 11) ∧
      q.weight = p.weight := by
  cases hvs : p.vars with
  | nil =>
    refine ⟨by simp [branchWeightedStep, hvs], fun q hq => ?_⟩
    simp only [branchWeightedStep, hvs, List.mem_singleton] at hq
    rw [hq, hvs]
    exact ⟨le_rfl, fun _ h => h, by omega,
      fun t ht => (le_listMax (f := fun x => (encNnfTok x).length) ht).trans (by omega), rfl⟩
  | cons v vs =>
    refine ⟨by simp [branchWeightedStep, hvs], fun q hq => ?_⟩
    have hsubst_b : ∀ b : Bool,
        let r := restrictNnfToks [(v, b)] p.toks
        r.length ≤ max 1 p.toks.length ∧
        ∀ t ∈ r, (encNnfTok t).length ≤ listMax (fun x => (encNnfTok x).length) p.toks + 11 := by
      intro b
      unfold restrictNnfToks
      refine ⟨(length_simplifyNnfToks_le _).trans (by simp), ?_⟩
      refine mem_simplifyNnfToks_enc_le_of_eleven _ (by omega) fun t ht => ?_
      obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.1 ht
      have h0 := le_listMax (f := fun x => (encNnfTok x).length) ht₀
      unfold substTok
      by_cases htag : (t₀.tag = 0 || t₀.tag = 1) = true
      · simp only [htag, ↓reduceIte]
        cases ([(v, b)].find? fun q => decide (q.1 = t₀.varIdx)) with
        | none =>
          simp only
          omega
        | some q =>
          by_cases hb : (q.2 == decide (t₀.tag = 1)) = true <;>
            simp only [hb, ↓reduceIte, Bool.false_eq_true, length_encNnfTok, Nat.size_zero] <;>
            omega
      · simp only [htag, Bool.false_eq_true, ↓reduceIte]
        omega
    simp only [branchWeightedStep, hvs, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · obtain ⟨h1, h2⟩ := hsubst_b false
      exact ⟨by simp, fun u hu => List.mem_cons_of_mem _ hu, h1, h2, rfl⟩
    · obtain ⟨h1, h2⟩ := hsubst_b true
      exact ⟨by simp, fun u hu => List.mem_cons_of_mem _ hu, h1, h2, rfl⟩

/-- Active formula node maintained across shrinkage rounds. -/
structure FormulaNode where
  /-- Active variable indices. -/
  vars : List ℕ
  /-- Prefix-token NNF formula representation. -/
  toks : List NnfTok
  deriving DecidableEq

/-- Binary-tape encoding of `FormulaNode`. -/
enc_structure encFormulaNode : FormulaNode where
  vars : (encList encNat),
  toks : encNnfToks

/-- Heavy-variable branching node partitioning active variables into heavy and light lists. -/
structure HeavyNode where
  /-- Remaining heavy variables to branch on. -/
  heavyVars : List ℕ
  /-- Remaining light variables passed to macro-tree decomposition. -/
  lightVars : List ℕ
  /-- Prefix-token NNF formula representation. -/
  toks : List NnfTok
  deriving DecidableEq

/-- Binary-tape encoding of `HeavyNode`. -/
enc_structure encHeavyNode : HeavyNode where
  heavyVars : (encList encNat),
  lightVars : (encList encNat),
  toks : encNnfToks

/-- Post-decomposition branching node tracking a macro-tree, chosen free variables, remaining
fixed variables, and accumulated partial assignment. -/
structure FixNode where
  /-- Tokenized macro-tree decomposition. -/
  macroToks : List MacroTok
  /-- Variables chosen to remain free for the next round. -/
  freeVars : List ℕ
  /-- Remaining variables to branch on. -/
  fixVars : List ℕ
  /-- Accumulated partial assignment on branched variables. -/
  rho : List (ℕ × Bool)
  deriving DecidableEq

/-- Binary-tape encoding of `FixNode`. -/
enc_structure encFixNode : FixNode where
  macroToks : (encList encMacroTok),
  freeVars : (encList encNat),
  fixVars : (encList encNat),
  rho : (encList (encProd encNat encBool))

/-- Round-invariant environment carrying the input variable count and canonicalizer table. -/
structure RoundEnv where
  /-- Original formula variable count `n`. -/
  n : ℕ
  /-- Precomputed small-subformula minimum-leaf table. -/
  table : List MinNnfEntry
  deriving DecidableEq

/-- Binary-tape encoding of `RoundEnv`. -/
enc_structure encRoundEnv : RoundEnv where
  n : encUnary,
  table : (encList encMinNnfEntry)

/-- Full round state maintained across iterations of `shrinkRound`. -/
structure RoundState where
  /-- Round-invariant environment `(n, table)`. -/
  env : RoundEnv
  /-- Current active variable count. -/
  nCur : ℕ
  /-- Current leaf-size budget. -/
  lCur : ℕ
  /-- Surviving good formula nodes. -/
  good : List FormulaNode
  /-- Accumulated bad-branch satisfying assignment count. -/
  bad : ℕ
  deriving DecidableEq

/-- Binary-tape encoding of `RoundState`. -/
enc_structure encRoundState : RoundState where
  env : encRoundEnv,
  nCur : encUnary,
  lCur : encUnary,
  good : (encList encFormulaNode),
  bad : encNat

/-- Literal-occurrence count of variable `v` in `toks`. -/
@[expose]
def varDegToks (v : ℕ) (toks : List NnfTok) : ℕ :=
  toks.countP fun t => (decide (t.tag = 0) || decide (t.tag = 1)) && decide (t.varIdx = v)

/-- Split active variables of `node` into `hCnt` heavy variables (including all with degree
`> dMax`) and the remaining light variables. -/
@[expose]
def splitHeavyNode (hCnt dMax : ℕ) (node : FormulaNode) : HeavyNode :=
  let heavyCand := node.vars.filter fun v => decide (dMax < varDegToks v node.toks)
  let heavyVars := ((heavyCand ++ node.vars).eraseDupsBy fun a b => decide (a = b)).take hCnt
  let vLight := node.vars.filter fun v => !(heavyVars.contains v)
  ⟨heavyVars, vLight, node.toks⟩

/-- One branching step over `heavyVars` in a `HeavyNode`. -/
@[expose]
def heavyBranchStep (p : HeavyNode) : List HeavyNode :=
  match p.heavyVars with
  | [] => [p]
  | v :: vs =>
      [⟨vs, p.lightVars, restrictNnfToks [(v, false)] p.toks⟩,
       ⟨vs, p.lightVars, restrictNnfToks [(v, true)] p.toks⟩]

/-- Apply `heavyBranchStep` across a list of `HeavyNode`s. -/
@[expose]
def heavyBranchPass (L : List HeavyNode) : List HeavyNode :=
  L.flatMap heavyBranchStep

/-- One branching step over `fixVars` in a `FixNode`. -/
@[expose]
def fixBranchStep (p : FixNode) : List FixNode :=
  match p.fixVars with
  | [] => [p]
  | v :: vs =>
      [⟨p.macroToks, p.freeVars, vs, (v, false) :: p.rho⟩,
       ⟨p.macroToks, p.freeVars, vs, (v, true) :: p.rho⟩]

/-- Apply `fixBranchStep` across a list of `FixNode`s. -/
@[expose]
def fixBranchPass (L : List FixNode) : List FixNode :=
  L.flatMap fixBranchStep

/-- Decompose one light-variable node into a macro-tree and select `(J, fixVars)`
deterministically. -/
@[expose]
def decompAndChoose (n : ℕ) (table : List MinNnfEntry) (bX mLo : ℕ)
    (node : FormulaNode) : FixNode :=
  let mt := macroTreeDecompToks (talK n) node.toks
  let jf := chooseFreeSetCap (2 * talK n) table (talA n) bX mLo node.vars (macroLeafComps mt)
  ⟨mt, jf.1, jf.2, []⟩

/-- Crude upper bound on `bruteForceWeighted` with unit weights: at most `L.length * 2 ^ m`. -/
theorem bruteForceWeighted_le_unit (m : ℕ) (L : List FormulaNode) :
    bruteForceWeighted m (L.map fun p => ⟨p.vars, p.toks, 1⟩) ≤ L.length * 2 ^ m := by
  have hinv : ∀ k (W : List WeightedNode), (∀ q ∈ W, q.weight = 1) →
      (branchWeightedPass^[k] W).length ≤ W.length * 2 ^ k ∧
      ∀ q ∈ branchWeightedPass^[k] W, q.weight = 1 := by
    intro k
    induction k with
    | zero => intro W hW; simpa using hW
    | succ k ih =>
      intro W hW
      rw [Function.iterate_succ_apply']
      obtain ⟨hl, hw⟩ := ih W hW
      have hstep : ∀ q ∈ branchWeightedPass^[k] W,
          (branchWeightedStep q).length ≤ 2 ∧ ∀ r ∈ branchWeightedStep q, r.weight = 1 := by
        intro q hq
        have hq1 := hw q hq
        cases hvs : q.vars with
        | nil => simp [branchWeightedStep, hvs, hq1]
        | cons v vs =>
          simp only [branchWeightedStep, hvs, List.length_cons, List.length_nil, Nat.reduceAdd,
            le_refl, List.mem_cons, List.not_mem_nil, or_false, true_and]
          rintro r (rfl | rfl) <;> exact hq1
      refine ⟨?_, fun r hr => ?_⟩
      · change ((branchWeightedPass^[k] W).flatMap branchWeightedStep).length ≤ _
        rw [List.length_flatMap]
        have hle := List.sum_le_length_nsmul
          ((branchWeightedPass^[k] W).map fun q => (branchWeightedStep q).length) 2
          fun x hx => by
            obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
            exact (hstep q hq).1
        simp only [List.length_map, smul_eq_mul] at hle
        rw [pow_succ]
        nlinarith
      · obtain ⟨q, hq, hqr⟩ := List.mem_flatMap.1 hr
        exact (hstep q hq).2 r hqr
  obtain ⟨hl, hw⟩ := hinv m (L.map fun p => ⟨p.vars, p.toks, 1⟩) (fun q hq => by
    obtain ⟨p, _, rfl⟩ := List.mem_map.1 hq
    rfl)
  rw [List.length_map] at hl
  unfold bruteForceWeighted
  have hle := List.sum_le_length_nsmul
    ((branchWeightedPass^[m] (L.map fun p => ⟨p.vars, p.toks, 1⟩)).map fun q =>
      if evalNnfToks [] q.toks then q.weight else 0) 1 fun x hx => by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
    split_ifs
    · exact (hw q hq).le
    · exact Nat.zero_le _
  simp only [List.length_map, smul_eq_mul, mul_one] at hle
  exact hle.trans hl

/-- Input bundle for `heavyStage`. -/
structure HeavyStageIn where
  /-- Number of heavy variables to branch on. -/
  hCnt : ℕ
  /-- Degree threshold for heavy variables. -/
  dMax : ℕ
  /-- Active formula nodes entering Stage A. -/
  nodes : List FormulaNode
  deriving DecidableEq

/-- Binary-tape encoding of `HeavyStageIn`. -/
enc_structure encHeavyStageIn : HeavyStageIn where
  hCnt : encUnary,
  dMax : encUnary,
  nodes : (encList encFormulaNode)

/-- Stage A of `shrinkRound`: split heavy variables, branch `hCnt` times, drop empty heavy list. -/
@[expose]
def heavyStage (p : HeavyStageIn) : List FormulaNode :=
  (heavyBranchPass^[p.hCnt] (p.nodes.map (splitHeavyNode p.hCnt p.dMax))).map fun h =>
    ⟨h.lightVars, h.toks⟩

/-- Parameter bundle for Stages B–D (`fixStage`) of `shrinkRound`. -/
structure FixParam where
  /-- Round-invariant environment `(n, table)`. -/
  env : RoundEnv
  /-- Expected leaf-size budget `B_X`. -/
  bX : ℕ
  /-- Minimum surviving free-variable count `mLo`. -/
  mLo : ℕ
  /-- Number of fixed variables `fCnt` to branch on. -/
  fCnt : ℕ
  deriving DecidableEq

/-- Binary-tape encoding of `FixParam`. -/
enc_structure encFixParam : FixParam where
  env : encRoundEnv,
  bX : encNat,
  mLo : encUnary,
  fCnt : encUnary

/-- Input bundle for `fixStage`. -/
structure FixStageIn where
  /-- Stage B–D parameters. -/
  param : FixParam
  /-- Light-variable formula nodes entering Stage B. -/
  nodes : List FormulaNode
  deriving DecidableEq

/-- Binary-tape encoding of `FixStageIn`. -/
enc_structure encFixStageIn : FixStageIn where
  param : encFixParam,
  nodes : (encList encFormulaNode)

/-- Stages B–D of `shrinkRound`: decompose, branch over `fixVars`, and reassemble. -/
@[expose]
def fixStage (p : FixStageIn) : List FormulaNode :=
  let fix0 := p.nodes.map (decompAndChoose p.param.env.n p.param.env.table p.param.bX p.param.mLo)
  let fixDone := fixBranchPass^[p.param.fCnt] fix0
  fixDone.map fun fn =>
    ⟨fn.freeVars,
      reassembleMacroTree (2 * talK p.param.env.n) p.param.env.table fn.rho fn.macroToks⟩

/-- Round header passed to parameter and stopping computations. -/
structure RoundHdr where
  /-- Round-invariant environment `(n, table)`. -/
  env : RoundEnv
  /-- Current active variable count. -/
  nCur : ℕ
  /-- Current leaf-size budget. -/
  lCur : ℕ
  deriving DecidableEq

/-- Binary-tape encoding of `RoundHdr`. -/
enc_structure encRoundHdr : RoundHdr where
  env : encRoundEnv,
  nCur : encUnary,
  lCur : encUnary

/-- Extract the `RoundHdr` from a `RoundState`. -/
@[expose]
def roundHdr (st : RoundState) : RoundHdr := ⟨st.env, st.nCur, st.lCur⟩

/-- Boolean stopping predicate for `shrinkRound`. -/
@[expose]
def roundStopFlag (q : ℕ) (h : RoundHdr) : Bool :=
  decide (h.nCur < 8 * 2 ^ talA h.env.n * talStop q h.env.n) || decide (h.nCur < 20)

/-- Bad nodes produced in one active step of `shrinkRound`. -/
@[expose]
def roundBadNext (q C_nat : ℕ) (st : RoundState) : List FormulaNode :=
  if roundStopFlag q (roundHdr st) then []
  else
    let a := talA st.env.n
    let hCnt := st.nCur / 10
    let n' := st.nCur - hCnt
    let mLo := n' / (2 * 2 ^ a)
    let fCnt := n' - mLo
    let dMax := 10 * st.lCur / st.nCur
    let eShrink := 2 * a - (a / (2 * q) + 1)
    let bX := (3 * C_nat * st.lCur) / 2 ^ eShrink + 16
    let lNext := 2 * bX
    let lightNodes := heavyStage ⟨hCnt, dMax, st.good⟩
    let reassembled := fixStage ⟨⟨st.env, bX, mLo, fCnt⟩, lightNodes⟩
    reassembled.filter fun p => decide (lNext < leafCountToks p.toks)

/-- Work-budget parameter measuring branching volume in one `shrinkRound` call. -/
@[expose]
def roundWork (q C_nat : ℕ) (st : RoundState) : ℕ :=
  if roundStopFlag q (roundHdr st) then 0
  else
    let mLo := (st.nCur - st.nCur / 10) / (2 * 2 ^ talA st.env.n)
    st.good.length * 2 ^ (st.nCur - mLo) + (roundBadNext q C_nat st).length * 2 ^ mLo

/-- Active (non-halting) branch body of `shrinkRound`. -/
@[expose]
def shrinkRoundElse (q C_nat : ℕ) (st : RoundState) : RoundState :=
  let a := talA st.env.n
  let hCnt := st.nCur / 10
  let n' := st.nCur - hCnt
  let mLo := n' / (2 * 2 ^ a)
  let fCnt := n' - mLo
  let dMax := 10 * st.lCur / st.nCur
  let eShrink := 2 * a - (a / (2 * q) + 1)
  let bX := (3 * C_nat * st.lCur) / 2 ^ eShrink + 16
  let lNext := 2 * bX
  let lightNodes := heavyStage ⟨hCnt, dMax, st.good⟩
  let reassembled := fixStage ⟨⟨st.env, bX, mLo, fCnt⟩, lightNodes⟩
  let goodNext := reassembled.filter fun p => decide (leafCountToks p.toks ≤ lNext)
  let badNext := reassembled.filter fun p => decide (lNext < leafCountToks p.toks)
  let badSat := bruteForceWeighted mLo (badNext.map fun p => ⟨p.vars, p.toks, 1⟩)
  ⟨st.env, mLo, lNext, goodNext, st.bad + badSat⟩

/-- One shrinkage round of Tal's algorithm on `RoundState`. -/
@[expose]
def shrinkRound (q C_nat : ℕ) (st : RoundState) : RoundState :=
  if roundStopFlag q (roundHdr st) then st else shrinkRoundElse q C_nat st

/-- Work-budget parameter for the active branch `shrinkRoundElse`. -/
@[expose]
def roundElseWork (q C_nat : ℕ) (st : RoundState) : ℕ :=
  let a := talA st.env.n
  let hCnt := st.nCur / 10
  let n' := st.nCur - hCnt
  let mLo := n' / (2 * 2 ^ a)
  let fCnt := n' - mLo
  let dMax := 10 * st.lCur / st.nCur
  let eShrink := 2 * a - (a / (2 * q) + 1)
  let bX := (3 * C_nat * st.lCur) / 2 ^ eShrink + 16
  let lNext := 2 * bX
  let lightNodes := heavyStage ⟨hCnt, dMax, st.good⟩
  let reassembled := fixStage ⟨⟨st.env, bX, mLo, fCnt⟩, lightNodes⟩
  let badNext := reassembled.filter fun p => decide (lNext < leafCountToks p.toks)
  st.good.length * 2 ^ (st.nCur - mLo) + badNext.length * 2 ^ mLo

/-- Maximum of `f 0, …, f K`, used to supply uniform step budgets for `ComputableInO.iterate`. -/
@[expose]
def rangeMax (f : ℕ → ℕ) (K : ℕ) : ℕ :=
  (List.range (K + 1)).foldl (fun acc k => max acc (f k)) 0

theorem le_rangeMax (f : ℕ → ℕ) {K k : ℕ} (hk : k ≤ K) : f k ≤ rangeMax f K := by
  have haux : ∀ (l : List ℕ) (acc : ℕ),
      acc ≤ l.foldl (fun a j => max a (f j)) acc ∧
      ∀ j ∈ l, f j ≤ l.foldl (fun a i => max a (f i)) acc := by
    intro l
    induction l with
    | nil => intro acc; exact ⟨le_rfl, fun _ h => by simp at h⟩
    | cons a xs ih =>
      intro acc
      obtain ⟨h1, h2⟩ := ih (max acc (f a))
      refine ⟨(le_max_left _ _).trans h1, fun j hj => ?_⟩
      rcases List.mem_cons.1 hj with rfl | hj'
      · exact (le_max_right _ _).trans h1
      · exact h2 j hj'
  exact (haux (List.range (K + 1)) 0).2 k (List.mem_range.2 (by omega))

theorem rangeMax_le {f : ℕ → ℕ} {K B : ℕ} (h : ∀ k ≤ K, f k ≤ B) :
    rangeMax f K ≤ B := by
  have haux : ∀ (l : List ℕ) (acc : ℕ), acc ≤ B → (∀ j ∈ l, f j ≤ B) →
      l.foldl (fun a j => max a (f j)) acc ≤ B := by
    intro l
    induction l with
    | nil => intro acc ha _; exact ha
    | cons a xs ih =>
      intro acc ha hl
      exact ih (max acc (f a)) (max_le ha (hl a (List.mem_cons_self ..)))
        fun j hj => hl j (List.mem_cons_of_mem _ hj)
  exact haux (List.range (K + 1)) 0 (Nat.zero_le _) fun j hj => h j (by
    have := List.mem_range.1 hj
    omega)

theorem length_dedupSorted_le (L : List KeyTok) : (dedupSorted L).length ≤ L.length := by
  have hrun : ∀ (l : List KeyTok) (st : DedupSt),
      (dedupRun st (l.map some ++ [none])).length ≤ (if st.isSome then 1 else 0) + l.length := by
    intro l
    induction l with
    | nil =>
      intro st
      cases st with
      | none => simp [dedupRun, dedupEmit]
      | some q =>
        rcases q with ⟨kt0, c⟩
        simp [dedupRun, dedupEmit]
    | cons a xs ih =>
      intro st
      simp only [List.map_cons, List.cons_append, dedupRun, List.length_append, List.length_cons]
      cases st with
      | none =>
        have h1 := ih (some (a, 1))
        simp only [dedupEmit, dedupNext, List.length_nil, Nat.zero_add, Option.isSome_none,
          Bool.false_eq_true, ↓reduceIte, Option.isSome_some] at h1 ⊢
        omega
      | some q =>
        rcases q with ⟨kt0, c⟩
        by_cases hk : a.1 = kt0.1
        · have h1 := ih (some (kt0, c + 1))
          simp only [dedupEmit, dedupNext, hk, ↓reduceIte, List.length_nil, Nat.zero_add,
            Option.isSome_some] at h1 ⊢
          omega
        · have h1 := ih (some (a, 1))
          simp only [dedupEmit, dedupNext, hk, ↓reduceIte, List.length_singleton,
            Option.isSome_some] at h1 ⊢
          omega
  simpa [dedupSorted] using hrun L none

theorem bruteForceWeighted_le_sum (m : ℕ) (L : List WeightedNode) :
    bruteForceWeighted m L ≤ (L.map (·.weight)).sum * 2 ^ m := by
  have hinv : ∀ k (W : List WeightedNode),
      ((branchWeightedPass^[k] W).map (·.weight)).sum ≤ (W.map (·.weight)).sum * 2 ^ k := by
    intro k
    induction k with
    | zero => intro W; simp
    | succ k ih =>
      intro W
      rw [Function.iterate_succ_apply']
      have hstep : ∀ l : List WeightedNode,
          ((branchWeightedPass l).map (·.weight)).sum ≤ 2 * (l.map (·.weight)).sum := by
        intro l
        induction l with
        | nil => simp [branchWeightedPass]
        | cons a xs ihx =>
          simp only [branchWeightedPass, List.flatMap_cons, List.map_append, List.sum_append,
            List.map_cons, List.sum_cons] at ihx ⊢
          cases hvs : a.vars <;> simp only [branchWeightedStep, hvs, List.map_cons, List.map_nil,
            List.sum_cons, List.sum_nil, Nat.add_zero] <;> omega
      have h1 := hstep (branchWeightedPass^[k] W)
      have h2 := ih W
      have hpow : (W.map (·.weight)).sum * 2 ^ (k + 1) = 2 * ((W.map (·.weight)).sum * 2 ^ k) := by
        rw [pow_succ]
        ring
      omega
  have hle : bruteForceWeighted m L ≤ ((branchWeightedPass^[m] L).map (·.weight)).sum := by
    unfold bruteForceWeighted
    have haux : ∀ l : List WeightedNode,
        (l.map fun q => if evalNnfToks [] q.toks then q.weight else 0).sum ≤
          (l.map (·.weight)).sum := by
      intro l
      induction l with
      | nil => rfl
      | cons a xs ih =>
        simp only [List.map_cons, List.sum_cons]
        split_ifs <;> omega
    exact haux _
  exact hle.trans (hinv m L)

/-- Deduplicated `(renamedToks, multiplicity)` list produced by the final stage on `(m, bKey, stT)`.
-/
@[expose]
def talFinalUniq (m bKey : ℕ) (stT : RoundState) : List (List NnfTok × ℕ) :=
  let leaves := branchWeightedPass^[stT.nCur - m] (stT.good.map fun p => ⟨p.vars, p.toks, 1⟩)
  let keyed := leaves.map fun q =>
    let rt := renameNnfToks q.vars q.toks
    (toksKey rt, rt)
  let sorted := radixSortLSB bKey keyed
  dedupSorted sorted

/-- Final stage of `talSharpSAT`: branch surviving nodes down to `m` variables, rename to `Fin m`,
sort by `radixSortLSB bKey`, deduplicate multiplicities, count unique formulas on `{0, 1} ^ m`,
and add accumulated bad-branch models. -/
@[expose]
def talFinalStage (m bKey : ℕ) (stT : RoundState) : ℕ :=
  let uniq := talFinalUniq m bKey stT
  let finalSat := bruteForceWeighted m (uniq.map fun p => ⟨List.range m, p.1, p.2⟩)
  stT.bad + finalSat

/-- Input bundle for `talFinalStage`. -/
structure FinalIn where
  /-- Surviving variable target `m`. -/
  m : ℕ
  /-- Radix-sort bit-key width `bKey`. -/
  bKey : ℕ
  /-- Round state after shrinkage rounds. -/
  state : RoundState
  deriving DecidableEq

/-- Binary-tape encoding of `FinalIn`. -/
enc_structure encFinalIn : FinalIn where
  m : encUnary,
  bKey : encUnary,
  state : encRoundState

/-- Tal (2015) deterministic subexponential-savings exact `#FormulaSAT` algorithm on
`(Σ n, Formula signature n)`. Returns `0` when the subcubic leaf-size bound checked by
`talGuardBool q x` (`x.2.leafSize ^ q ≤ x.1 ^ (3 * q - 16)`) fails; runs direct brute-force for
`n < N₀`; otherwise executes `Nat.log 2 (n + 4)` iterations of `shrinkRound` followed by
`talFinalStage`. -/
@[expose]
def talSharpSAT (q C_nat N₀ : ℕ) (x : Σ n, Formula signature n) : ℕ :=
  if !(talGuardBool q x) then 0
  else
    let n := x.1
    let initToks := simplifyNnfToks (formulaToksToNnf (deMorganTokens x.2))
    if n < N₀ then
      bruteForceWeighted n [⟨List.range n, initToks, 1⟩]
    else
      let table := buildMinNnfTable (2 * talK n) (n + 64)
      let l0 := leafCountToks initToks
      let st0 : RoundState := ⟨⟨n, table⟩, n, l0, [⟨List.range n, initToks⟩], 0⟩
      let stT := (shrinkRound q C_nat)^[Nat.log 2 (n + 4)] st0
      let m := talM q n
      let bKey := (2 * (l0 + 64) + 1) * (2 * (n.size + 11) + 1) + 2
      talFinalStage m bKey stT

end Cslib.Circuits.Boolean.TalSubcubicSharpSAT
