/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Boolean.Sipser.DepthHierarchy
import CslibFrontier.Computability.Circuit.Boolean.Sipser.Switching

/-!
# Tests for Sipser block-projection switching and fixed-depth alternating trees

Concrete positive and negative witnesses covering:
* `altTree` and `altTreeCircuit` evaluations at depths 2 (both polarities) and 3, plus width
  schedule boundary checks (`s = 0, 1, 2`);
* `IsBlockValid`, `IsAliveBlock`, `IsAllNeutral`, `blockWeight`, and `liftBlock` boundaries;
* concrete `pow_mul_sum_blockWeight_dnf_le` and `exists_blockValid_stage` non-vacuity witnesses.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Computability.Circuit.Boolean.Sipser

open Cslib Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean Cslib.Circuits.Boolean.Sipser
  Cslib.DecisionTree Cslib.Logic.PL Finset

/-! ### Alternating tree evaluations and width schedule -/

example :
    treeLeaves [2, 2] = 4 ∧
      altTree true [2, 2] ![true, true, false, false] = true ∧
      altTree true [2, 2] ![true, false, true, false] = false ∧
      altTree false [2, 2] ![true, false, false, true] = true ∧
      altTree false [2, 2] ![true, true, false, false] = false ∧
      altTree true [2, 2, 2]
        ![true, true, false, false, false, false, true, true] = true ∧
      altTree true [2, 2, 2]
        ![true, true, false, false, true, false, false, true] = false ∧
      (altTreeCircuit true [2, 2]).eval Unbounded.interpretation
        (![true, true, false, false] : BitString (treeLeaves [2, 2])) 0 = true ∧
      sipserWidths 2 0 = [2, 2] ∧
      sipserExp 2 = 20 ∧ sipserConst 1 = 160 :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    (eval_altTreeCircuit true [2, 2] _).trans (by decide), rfl, rfl, rfl⟩

/-! ### Concrete block states (`IsBlockValid`, `blockWeight`, `liftBlock`) -/

private def σValid : PartialAssignment (Fin 2 × Fin 2)
  | (0, 0) => none
  | (0, 1) => some true
  | (1, 0) => some true
  | (1, 1) => some false

private def σInvalid : PartialAssignment (Fin 2 × Fin 2)
  | (0, 0) => none
  | (0, 1) => none
  | (1, _) => some true

private def σNeutral : PartialAssignment (Fin 2 × Fin 2) := fun _ => some true

private def emb22 : Fin 2 × Fin 2 ↪ Fin 5 where
  toFun p := ⟨2 * p.1.val + p.2.val, by omega⟩
  inj' p₁ p₂ h := by
    have hval : 2 * p₁.1.val + p₁.2.val = 2 * p₂.1.val + p₂.2.val := congrArg Fin.val h
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

private def ρ5 : PartialAssignment (Fin 5) :=
  fun i => if i.val = 4 then some false else none

example :
    IsBlockValid true σValid ∧ ¬ IsBlockValid true σInvalid ∧ IsBlockValid true σNeutral ∧
    IsAliveBlock σValid 0 ∧ ¬ IsAliveBlock σValid 1 ∧
    ¬ IsAllNeutral true σValid 0 ∧ IsAllNeutral true σNeutral 0 ∧
    blockWeight 3 σValid = 3 ∧ blockWeight 3 σNeutral = 9 ∧
    liftBlock ρ5 emb22 σValid (emb22 (0, 0)) = none ∧
    liftBlock ρ5 emb22 σValid ⟨4, by omega⟩ = some false ∧
    (liftBlock ρ5 emb22 σValid).Extends ρ5 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by rw [liftBlock_apply_emb]; rfl, ?_, ?_⟩
  · rw [liftBlock_apply_notMem]
    · rfl
    · intro ⟨i, j⟩ h; have hval : 2 * i.val + j.val = 4 := congrArg Fin.val h; omega
  · exact extends_liftBlock (fun ⟨i, j⟩ => by
      rw [PartialAssignment.mem_free]
      change (if 2 * i.val + j.val = 4 then some false else none) = none
      have hne : 2 * i.val + j.val ≠ 4 := by omega
      simp only [hne, ↓reduceIte]) σValid

/-! ### Concrete switching bound and `exists_blockValid_stage` non-vacuity witness -/

private def sampleDNF : DNF (Fin 2 × Fin 2) :=
  [[((0, 0), true)], [((1, 0), false)]]

example : 4 ^ 1 * ∑ σ ∈ (blockValidFinset true 2 2).filter
    (fun σ => 1 ≤ complexity fun x => DNF.eval (σ.fill x) sampleDNF),
      blockWeight 4 σ ≤
    (4 * 1) ^ 1 * (2 + 2 * 4 + 4) ^ 2 :=
  pow_mul_sum_blockWeight_dnf_le true
    (by decide : ∀ t ∈ sampleDNF, t.length ≤ 1)
    (by decide : ∀ t ∈ sampleDNF, (t.map Prod.fst).Nodup)

private def oneAndGate : Program Unbounded.signature (96 * 384) 1 :=
  Program.empty.gate
    { op := .and 2
      wires := ![Wire.input ⟨0, by omega⟩, Wire.input ⟨1, by omega⟩] }

private def emptyρ : PartialAssignment (Fin (96 * 384)) := fun _ => none

example :
    ∃ σ : PartialAssignment (Fin 96 × Fin 384),
      IsBlockValid true σ ∧
      (∀ i : Fin 96, ¬ IsAllNeutral true σ i) ∧
      (∀ _ : Fin 1, ∃ i ∈ (univ : Finset (Fin 96)), IsAliveBlock σ i) ∧
      (∀ idx, oneAndGate.depthsWith Unbounded.andOrCost idx ≤ 1 →
        Shallow 2 (liftBlock emptyρ finProdFinEquiv.toEmbedding σ) fun x =>
          oneAndGate.eval Unbounded.interpretation x idx) := by
  have hfree : emptyρ.free = univ.image finProdFinEquiv.toEmbedding := by
    ext i
    simp only [PartialAssignment.mem_free, emptyρ, mem_image, mem_univ, true_and, true_iff]
    exact ⟨finProdFinEquiv.symm i, finProdFinEquiv.apply_symm_apply i⟩
  have hG : ∀ _ : Fin 1, #(univ : Finset (Fin 96)) = 2 * 16 * 3 := fun _ => by
    simp only [card_univ, Fintype.card_fin]
  have hgood : ∀ idx : Fin 1, oneAndGate.depthsWith Unbounded.andOrCost idx ≤ 0 →
      Shallow 2 emptyρ fun x => oneAndGate.eval Unbounded.interpretation x idx := by
    intro idx hle
    have hidx : idx = 0 := Subsingleton.elim idx 0
    subst hidx
    exfalso
    have hgt : 1 ≤ oneAndGate.depthsWith Unbounded.andOrCost 0 := by
      have h := oneAndGate.wireDepthsWith_lines_add_le Unbounded.andOrCost 0 ⟨0, by decide⟩
      have hop : Unbounded.andOrCost (oneAndGate.lines 0).op = 1 := rfl
      omega
    omega
  have hsize : #{idx : Fin 1 | (oneAndGate.lines idx).op ≠ .not ∧
      oneAndGate.depthsWith Unbounded.andOrCost idx = 1} ≤ 2 ^ 2 :=
    (card_filter_le _ _).trans (by simp only [card_univ, Fintype.card_fin]; omega)
  exact exists_blockValid_stage (k := 1) (s := 2) (j := 0) (Q := 16) (b := 3)
    hfree true (by omega) (by omega) hG hgood (by omega) hsize (by omega) (by omega)

end CslibFrontierTests.Computability.Circuit.Boolean.Sipser
