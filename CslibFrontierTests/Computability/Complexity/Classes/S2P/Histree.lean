/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Classes.S2P.Histree
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString

/-!
# Tests for `S2P.Histree`

Concrete witnesses exercising `HistreeDesc` fixed-width encoding/decoding, `postOrderLt`,
`canonicalHistreeDesc` (both in-range and failed cases), `selectDesc_honest`, and the
polynomial-time certificate `computableInPolyTime_selectDesc`.
-/

namespace CslibFrontierTests.S2PHistree

open Cslib.Complexity Turing.MultiTapeTM

/-- Fixed-width encoding and round-trip decoding on concrete `.inRange` and `.failed`
descriptions. -/
example :
    let dOk := HistreeDesc.inRange [true, false]
    let dFail := HistreeDesc.failed [true] [[false, true]] [true, true] [false, false]
    dOk.wellFormed 2 2 = true ∧
    (encodeDesc 2 2 dOk).length = descBitLen 2 2 ∧
    decodeDesc 2 2 (encodeDesc 2 2 dOk ++ [true, false]) = dOk ∧
    dFail.wellFormed 2 2 = true ∧
    (encodeDesc 2 2 dFail).length = descBitLen 2 2 ∧
    decodeDesc 2 2 (encodeDesc 2 2 dFail ++ [false]) = dFail := by
  refine ⟨by decide, length_encodeDesc (by decide), decodeDesc_encodeDesc_append (by decide) _,
    by decide, length_encodeDesc (by decide), decodeDesc_encodeDesc_append (by decide) _⟩

/-- Concrete `postOrderLt` witnesses: descendants precede ancestors and left precedes right. -/
example :
    postOrderLt [false] [] = true ∧
    postOrderLt [false] [true] = true ∧
    postOrderLt [true, false] [true] = true ∧
    postOrderLt [true] [true] = false := by
  exact ⟨by decide, by decide, by decide, postOrderLt_irrefl [true]⟩

/-- Concrete in-range and failed witnesses for `canonicalHistreeDesc` on the doubling map
`C x := x ++ x`. -/
example :
    let C : List Bool → List Bool := fun x => x ++ x
    let dZero := canonicalHistreeDesc C 1 0 (fun _ => [true])
    let dFail := canonicalHistreeDesc C 1 1 id
    dZero.isFailed = false ∧
    ggmEval C 1 dZero.rootSeed [] = [true] ∧
    dFail.isFailed = true ∧
    (∀ x : List Bool, x.length = 1 → C x ≠ dFail.vL ++ dFail.vR) := by
  intro C dZero dFail
  have hC : ∀ x : List Bool, x.length = 1 → (C x).length = 2 * 1 := by
    intro x hx; simp [C, hx]
  have hwf0 : dZero.wellFormed 1 0 = true :=
    canonicalHistreeDesc_wellFormed (C := C) (N := 1) (d := 0) (f := fun _ => [true])
      (fun _ _ => rfl)
  have hok0 : dZero.isFailed = false := by
    cases h : dZero.isFailed
    · rfl
    · exfalso
      simp [HistreeDesc.wellFormed, h] at hwf0
  have heval0 : ggmEval C 1 dZero.rootSeed [] = [true] :=
    canonicalHistreeDesc_inRange_eval hC (fun _ _ => rfl) hok0 [] rfl
  have hfail1 : dFail.isFailed = true := by
    cases h : dFail.isFailed
    · exfalso
      have hev := canonicalHistreeDesc_inRange_eval hC (f := id) (fun _ hj => hj) h
      have h0 := hev [false] rfl
      have h1 := hev [true] rfl
      have hwf1 : dFail.wellFormed 1 1 = true :=
        canonicalHistreeDesc_wellFormed (C := C) (N := 1) (d := 1) (f := id) (fun _ hj => hj)
      simp only [HistreeDesc.wellFormed, h, Bool.not_false, ↓reduceIte, Bool.and_eq_true,
        decide_eq_true_eq] at hwf1
      obtain ⟨b, hb⟩ := List.length_eq_one_iff.1 hwf1.1.1.1.1
      have hL : ggmEval C 1 dFail.rootSeed [false] = [b] := by
        rw [hb]; simp [ggmEval, ggmStep, clampOut, C]
      have hR : ggmEval C 1 dFail.rootSeed [true] = [b] := by
        rw [hb]; simp [ggmEval, ggmStep, clampOut, C]
      rw [hL] at h0
      rw [hR] at h1
      exact Bool.noConfusion (List.cons.inj (h0.symm.trans h1)).1
    · rfl
  exact ⟨hok0, heval0, hfail1,
    canonicalHistreeDesc_failed_not_in_range (fun _ hj => hj) hfail1⟩

/-- Concrete symmetric selection witness via `selectDesc_honest` and its polynomial-time
certificate `computableInPolyTime_selectDesc`. -/
example :
    let C : List Bool → List Bool := fun x => x ++ x
    let resolveLeaf : List Bool → List Bool → List Bool → HistreeDesc → Bool :=
      fun j a₁ _ _ => a₁ == j
    let dStar := canonicalHistreeDesc C 1 1 id
    let dBad := HistreeDesc.inRange [false]
    selectDesc C 1 1 resolveLeaf dStar dBad = dStar ∧
    selectDesc C 1 1 resolveLeaf dBad dStar = dStar ∧
    ComputableInPolyTime
      (fun p : HistreeDesc × HistreeDesc => selectDesc C 1 1 resolveLeaf p.1 p.2)
      (encProd encHistreeDesc encHistreeDesc) encHistreeDesc := by
  intro C resolveLeaf dStar dBad
  have hC : ∀ x : List Bool, x.length = 1 → (C x).length = 2 * 1 := by
    intro x hx; simp [C, hx]
  have hhon := selectDesc_honest hC (f := id) (fun _ hj => hj) (resolveLeaf := resolveLeaf)
    (fun _ _ _ _ _ _ _ _ _ _ => by
      dsimp only [resolveLeaf, id_eq]
      exact Bool.eq_iff_iff.2 (by simp)) dBad
  refine ⟨hhon.1, hhon.2, ?_⟩
  exact computableInPolyTime_selectDesc (encP := encBool) (par := fun _ => false)
    (N := fun _ => 1) (d := fun _ => 1) (D₁ := Prod.fst) (D₂ := Prod.snd)
    (C := fun _ x => C x) (resolveLeaf := fun _ => resolveLeaf)
    (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
    (by dsimp only [C]; fun_prop) (by dsimp only [resolveLeaf]; fun_prop)

end CslibFrontierTests.S2PHistree
