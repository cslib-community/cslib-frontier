/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Classes.L2P.HistreeOrder
import CslibFrontier.Computability.Complexity.Classes.S2P.Histree
import CslibFrontier.Computability.Complexity.Classes.S2P.RangeAvoidance
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString

/-!
# Histree, Histree Order, and S2P Range Avoidance Concrete Witnesses

Consolidated concrete history-tree encoding, leaf-rank order, and circuit-avoidance witnesses.
-/

set_option linter.privateModule false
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

namespace CslibFrontierTests.S2PRangeAvoidance

open Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity Turing.MultiTapeTM

/-- Concrete positive and negative witnesses for `validLeaf1`, `validLeaf2`, `leafBit1`, `leafBit2`,
and `inRangeViaG1_sound` at `N = 1`. -/
example (r₁ y : List Bool) (hIn : inRangeViaG1 (fun x => x ++ x) 1 r₁ y = true) :
    let C : List Bool → List Bool := fun x => x ++ x
    let d := HistreeDesc.inRange [false]
    validLeaf1 1 [false, true, true, false] = true ∧
    validLeaf1 1 [false, true, true, true] = false ∧
    validLeaf1 1 [false, true, false] = false ∧
    validLeaf2 1 [false, true, false, false] = true ∧
    validLeaf2 1 [true, false, false, false] = false ∧
    validLeaf2 1 [false, true, false, true] = false ∧
    leafBit1 C 1 [false, false, false, false] d = true ∧
    leafBit1 C 1 [false, true, false, false] d = false ∧
    leafBit2 C 1 [false] [false, false, false, true] d = true ∧
    (∃ x : List Bool, x.length = 1 ∧ C x = y) := by
  intro C d
  have hC : ∀ x : List Bool, x.length = 1 → (C x).length = 2 * 1 := by
    intro x hx; simp [C, hx]
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, ?_, inRangeViaG1_sound hC r₁ y hIn⟩
  unfold leafBit2
  by_cases h : inRangeViaG1 C 1 [false] [false, true] = true
  · obtain ⟨x, hx, hCx⟩ := inRangeViaG1_sound hC [false] [false, true] h
    rcases x with _ | ⟨b, _ | _⟩
    · simp at hx
    · cases b <;> simp [C] at hCx
    · simp at hx
  · simp [validLeaf2, Bool.eq_false_iff.2 h]

/-- Concrete two-tree range-avoidance witness on the doubling map `C x := x ++ x` (`N = 1`):
`avoidSelectBits_spec` yields a canonical witness `w*` of length `avoidWitnessLen 1` and a 2-bit
non-image `y*` (`y* ≠ [false, false]` and `y* ≠ [true, true]`) selected symmetrically against an
arbitrary challenger `w'`, and `avoidSelectBits` runs in polynomial time on `C`. -/
example :
    let C : List Bool → List Bool := fun x => x ++ x
    (∃ wstar ystar : List Bool,
      wstar.length = avoidWitnessLen 1 ∧
      ystar.length = 2 ∧
      ystar ≠ [false, false] ∧ ystar ≠ [true, true] ∧
      ∀ w' : List Bool,
        avoidSelectBits C 1 wstar w' = ystar ∧ avoidSelectBits C 1 w' wstar = ystar) ∧
    ComputableInPolyTime (fun p : List Bool × List Bool => avoidSelectBits C 1 p.1 p.2)
      (encProd encBits encBits) encBits := by
  intro C
  have hC : ∀ x : List Bool, x.length = 1 → (C x).length = 2 * 1 := by
    intro x hx; simp [C, hx]
  obtain ⟨wstar, ystar, hw, hy, hnon, hsel⟩ := avoidSelectBits_spec (C := C) (N := 1) le_rfl hC
  refine ⟨⟨wstar, ystar, hw, hy, (hnon [false] rfl).symm, (hnon [true] rfl).symm, hsel⟩, ?_⟩
  exact computableInPolyTime_avoidSelectBits (encP := encBool) (par := fun _ => false)
    (N := fun _ => 1) (wY := Prod.fst) (wN := Prod.snd) (C := fun _ x => C x)
    (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by dsimp only [C]; fun_prop)

/-- Concrete De Morgan circuit `x ↦ (x, ¬x)` exercising `rangeAvoidance_sv_FS2P` and
`avoidCircuitSelector`. -/
example :
    let idNotCircuit : Circuit signature 1 2 :=
      ⟨Program.empty.gate ⟨Op.not, ![Wire.input 0]⟩, ![Wire.input 0, Wire.gate 0]⟩
    ComputableInPolyTime avoidCircuitSelector (encProd encCode (encProd encBits encBits)) encBits ∧
    ∃ (p : Polynomial ℕ) (wstar ystar : List Bool),
      wstar.length = p.eval (encCode idNotCircuit.code).length ∧
      ystar.length = 2 ∧
      (∀ x : Fin 1 → Bool, List.ofFn (idNotCircuit.eval interpretation x) ≠ ystar) ∧
      ∀ w' : List Bool, w'.length = p.eval (encCode idNotCircuit.code).length →
        avoidCircuitSelector (idNotCircuit.code, (wstar, w')) = ystar ∧
        avoidCircuitSelector (idNotCircuit.code, (w', wstar)) = ystar := by
  intro idNotCircuit
  obtain ⟨hcomp, p, hspec⟩ := rangeAvoidance_sv_FS2P
  obtain ⟨wstar, ystar, hw, hy, hnon, hsel⟩ := hspec (N := 1) le_rfl idNotCircuit
  exact ⟨hcomp, p, wstar, ystar, hw, hy, hnon, hsel⟩

end CslibFrontierTests.S2PRangeAvoidance

namespace CslibFrontierTests.L2PHistreeOrder

open Cslib Cslib.Complexity Turing.MultiTapeTM

/-- Concrete `leafRankLt` witnesses at `N = 2` (`tb = true`, honest word `[true, false]` is minimal)
and `IsStrictLinearOrder` on `BitString 2`. -/
example :
    leafRankLt 2 true [true, false] [false, false] = true ∧
    leafRankLt 2 true [false, false] [true, false] = false ∧
    leafRankLt 2 true [false, false] [false, true] = true ∧
    leafRankLt 2 true [true, false] [true, false] = false ∧
    IsStrictLinearOrder
      (fun x y : BitString 2 => leafRankLt 2 true (List.ofFn x) (List.ofFn y)) :=
  ⟨by decide, by decide, by decide, by decide, isStrictLinearOrder_leafRankLt 2 true⟩

/-- Concrete two-tree linear-order range-avoidance witness on the doubling map `C x := x ++ x`
(`N = 1`): `twoTreeOrderLt C 1` is a strict linear order with a unique minimum `w*` whose extracted
output `y* := twoTreeExtract C 1 (List.ofFn w*)` is a 2-bit non-image (`y* ≠ [false, false]`,
`y* ≠ [true, true]`), and both `twoTreeOrderLt` and `twoTreeExtract` are polynomial-time. -/
example :
    let C : List Bool → List Bool := fun x => x ++ x
    (∃! wstar : BitString (avoidWitnessLen 1),
      ∀ w' : BitString (avoidWitnessLen 1),
        twoTreeOrderLt C 1 (List.ofFn w') (List.ofFn wstar) = false) ∧
    (∃ wstar : BitString (avoidWitnessLen 1),
      (twoTreeExtract C 1 (List.ofFn wstar)).length = 2 ∧
      twoTreeExtract C 1 (List.ofFn wstar) ≠ [false, false] ∧
      twoTreeExtract C 1 (List.ofFn wstar) ≠ [true, true]) ∧
    ComputableInPolyTime (fun p : List Bool × List Bool => twoTreeOrderLt C 1 p.1 p.2)
      (encProd encBits encBits) encBool ∧
    ComputableInPolyTime (fun w : List Bool => twoTreeExtract C 1 w) encBits encBits := by
  intro C
  have hC : ∀ x : List Bool, x.length = 1 → (C x).length = 2 * 1 := fun x hx => by simp [C, hx]
  have hord := isStrictLinearOrder_twoTreeOrderLt C 1
  obtain ⟨wstar, hmin, huniq⟩ := exists_unique_min_of_isStrictLinearOrder hord
  obtain ⟨hlen, hnon⟩ := twoTreeExtract_min_spec (C := C) (N := 1) le_rfl hC hmin
  refine ⟨⟨wstar, hmin, huniq⟩,
    ⟨wstar, hlen, (hnon [false] rfl).symm, (hnon [true] rfl).symm⟩, ?_, ?_⟩
  · exact computableInPolyTime_twoTreeOrderLt (encP := encBool) (par := fun _ => false)
      (N := fun _ => 1) (w₁ := Prod.fst) (w₂ := Prod.snd) (C := fun _ x => C x)
      (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by dsimp only [C]; fun_prop)
  · exact computableInPolyTime_twoTreeExtract (encP := encBool) (par := fun _ => false)
      (N := fun _ => 1) (w := id) (C := fun _ x => C x)
      (by fun_prop) (by fun_prop) (by fun_prop) (by dsimp only [C]; fun_prop)

end CslibFrontierTests.L2PHistreeOrder
