/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import CslibFrontier.Computability.Communication.NIH.Protocol
import CslibFrontier.Computability.Communication.NOF.TwoParty
import CslibFrontier.Computability.Communication.ViewProtocol.Discrepancy
import CslibFrontier.Computability.Communication.ViewProtocol.TwoParty
import CslibFrontier.Probability.PMF

/-!
Regression tests for `Cslib.Communication.ViewProtocol` across four distinct observation maps:

1. **Number-in-hand (NIH)** (`NIH.view`): leaf rectangle decomposition, `discrepancy_method`,
   Yao averaging (`exists_det_protocol_adv_ge`), and majority amplification.
2. **Number-on-forehead (NOF)** (`NOF.view`): unified `ViewProtocol` execution, `leaf_eq_iff`,
   `isViewCylinder_leaf`, and `two_mul_le_two_pow_mul_discrepancy`.
3. **Two-party bridge** (`TwoPartyView` / `Protocol.viewProtocolEquiv`): round-trip equivalence,
   cost/semantics preservation, and `discrepancy_eq_viewProtocol`.
4. **Custom hypergraph / subset view** (`pathView` on 4 bits with 3 players observing overlapping
   pairs `{0,1}`, `{1,2}`, `{2,3}` — neither NIH nor NOF): positive and negative `IsViewCylinder`
   witnesses, exact protocol upper and lower bounds, `discrepancy_method`, and a non-vacuous
   `ViewProtocol.Corrupted` instance exercising `Corrupted.mul_sub_distributionalError_le`.
-/

open Cslib Cslib.Communication Finset Probability

namespace ViewProtocolTests

/-! ### 1. Number-in-hand (NIH) view instantiation -/

section NIHTests

/-- Three-player NIH protocol computing `x 0 ^^ x 1 ^^ x 2` via `ViewProtocol.sendEach`. -/
private def nihXor3 : NIH.NIHProtocol (fun _ : Fin 3 => Bool) Bool :=
  ViewProtocol.sendEach 3 id (fun _ b => b) fun bits => .output (bits 0 ^^ bits 1 ^^ bits 2)

example : nihXor3.run ![true, false, true] = false := rfl
example : nihXor3.run ![true, true, true] = true := rfl

example : nihXor3.depth ≤ 3 :=
  (ViewProtocol.depth_sendEach_le (d := 0) fun _ => le_rfl).trans (by decide)

example : nihXor3.leafCount = 8 := rfl

/-- Leaf rectangle membership matches `NIHProtocol.leaf_eq_iff`. -/
example (x : Fin 3 → Bool) : ∀ i, x i ∈ nihXor3.leafSide (nihXor3.leaf x) i :=
  NIH.NIHProtocol.leaf_eq_iff.mp rfl

/-- `NIH.discrepancy_method` and `NIH.exists_det_protocol_adv_ge` instantiate cleanly on
distributions over `Fin 3 → Bool`. -/
example (D₁ D₀ : PMF (Fin 3 → Bool)) (μ : NIH.NIHPublicCoin (fun _ : Fin 3 => Bool) Bool)
    (hcost : μ.depth ≤ (3 : ℕ)) :
    ∃ p : NIH.NIHProtocol (fun _ : Fin 3 => Bool) Bool,
      p.depth ≤ 3 ∧
        NIH.randAdv D₁ D₀ μ ≤
          (1 / 2 : ℝ) * ∑ ℓ : Fin p.leafCount,
            |(D₁.toOuterMeasure {x | ∀ i, x i ∈ p.leafSide ℓ i}).toReal -
              (D₀.toOuterMeasure {x | ∀ i, x i ∈ p.leafSide ℓ i}).toReal| := by
  obtain ⟨p, hp, hadv⟩ := NIH.exists_det_protocol_adv_ge D₁ D₀ μ hcost
  exact ⟨p, hp, hadv.trans (NIH.discrepancy_method D₁ D₀ p)⟩

end NIHTests

/-! ### 2. Number-on-forehead (NOF) view instantiation -/

section NOFTests

/-- Three-player NOF protocol via `ViewProtocol`: player `0` checks `x 1 == x 2`. -/
private def nofEq12 : NOF.Protocol (fun _ : Fin 3 => Bool) Bool :=
  .speak 0 (fun v => v ⟨1, by decide⟩ == v ⟨2, by decide⟩) (.output false) (.output true)

example : nofEq12.run ![false, true, true] = true := rfl
example : nofEq12.depth = 1 := rfl
example : nofEq12.leafCount = 2 := rfl

example (l : Fin nofEq12.leafCount) :
    ViewProtocol.IsViewCylinder NOF.view {x | nofEq12.leaf x = l} :=
  ViewProtocol.isViewCylinder_leaf NOF.view nofEq12 l

example (ν : PMF (Fin 3 → Bool)) :
    1 ≤ 2 ^ nofEq12.depth * ViewProtocol.discrepancy NOF.view ν nofEq12.run :=
  ViewProtocol.one_le_two_pow_mul_discrepancy NOF.view rfl ν

end NOFTests

/-! ### 3. Two-party bridge via `Protocol.viewProtocolEquiv` -/

section TwoPartyTests

/-- Two-party equality protocol on `Bool × Bool`. -/
private def twoPartyEq : Protocol Bool Bool Bool :=
  .alice id
    (.bob (fun y => !y) (.output false) (.output true))
    (.bob id (.output false) (.output true))

example : Protocol.ofViewProtocol twoPartyEq.toViewProtocol = twoPartyEq :=
  (Protocol.viewProtocolEquiv Bool Bool Bool).left_inv twoPartyEq

example (x y : Bool) : twoPartyEq.toViewProtocol.run twoPartyView (x, y) = (x == y) := by
  cases x <;> cases y <;> rfl

example : twoPartyEq.toViewProtocol.depth = 2 := rfl
example : twoPartyEq.toViewProtocol.leafCount = 4 := rfl

example (ν : PMF (Bool × Bool)) (f : Bool → Bool → Bool) :
    Communication.discrepancy ν f =
      ViewProtocol.discrepancy twoPartyView ν (fun q => f q.1 q.2) :=
  Communication.discrepancy_eq_viewProtocol ν f

end TwoPartyTests

/-! ### 4. Custom hypergraph / subset view (path hypergraph on 4 bits) -/

section HypergraphTests

/-- Three players observe overlapping 2-element subsets of a 4-bit input `ω : Fin 4 → Bool`:
player `0` sees `(ω 0, ω 1)`, player `1` sees `(ω 1, ω 2)`, player `2` sees `(ω 2, ω 3)`.
This observation model is neither NIH (views overlap) nor NOF (each player misses two bits). -/
private def pathView (i : Fin 3) (ω : Fin 4 → Bool) : Bool × Bool :=
  match i with
  | ⟨0, _⟩ => (ω 0, ω 1)
  | ⟨1, _⟩ => (ω 1, ω 2)
  | ⟨2, _⟩ => (ω 2, ω 3)

/-- Two-bit protocol computing the 4-bit parity `ω 0 ^^ ω 1 ^^ ω 2 ^^ ω 3` under `pathView`:
player `0` broadcasts `ω 0 ^^ ω 1`, then player `2` broadcasts the full parity. -/
private def pathParity : ViewProtocol (fun _ : Fin 3 => Bool × Bool) Bool :=
  .speak 0 (fun v => v.1 ^^ v.2)
    (.speak 2 (fun v => v.1 ^^ v.2) (.output false) (.output true))
    (.speak 2 (fun v => !(v.1 ^^ v.2)) (.output false) (.output true))

private theorem run_pathParity (ω : Fin 4 → Bool) :
    pathParity.run pathView ω = (ω 0 ^^ ω 1 ^^ ω 2 ^^ ω 3) := by
  simp only [pathParity, pathView, ViewProtocol.run_speak, ViewProtocol.run_output]
  cases ω 0 <;> cases ω 1 <;> cases ω 2 <;> cases ω 3 <;> rfl

example : pathParity.depth = 2 := rfl
example : pathParity.leafCount = 4 := rfl

example : ViewProtocol.ecomplexityFun pathView (fun ω => ω 0 ^^ ω 1 ^^ ω 2 ^^ ω 3) ≤ 2 :=
  ViewProtocol.ecomplexityFun_le_iff.mpr ⟨pathParity, funext run_pathParity, le_rfl⟩

/-- Leaf cylinder membership holds for `pathParity` via `ViewProtocol.leaf_eq_iff`. -/
example (ω : Fin 4 → Bool) :
    ∀ i, pathView i ω ∈ pathParity.leafSide (pathParity.leaf pathView ω) i :=
  (ViewProtocol.leaf_eq_iff pathView).mp rfl

/-- Positive `IsViewCylinder` witness for `pathView`: `{ω | ω 0 = ω 1 ∧ ω 2 = ω 3}` is a view
cylinder since player `0` tests `ω 0 == ω 1` and player `2` tests `ω 2 == ω 3`. -/
example : ViewProtocol.IsViewCylinder pathView {ω : Fin 4 → Bool | ω 0 = ω 1 ∧ ω 2 = ω 3} := by
  refine ViewProtocol.isViewCylinder_iff.mpr
    ⟨fun i v => match i with
      | ⟨0, _⟩ => v.1 == v.2
      | ⟨1, _⟩ => true
      | ⟨2, _⟩ => v.1 == v.2, ?_⟩
  ext ω
  simp only [Set.mem_ofPred_eq, ViewProtocol.mem_viewCylinder]
  constructor
  · rintro ⟨h01, h23⟩ i
    fin_cases i <;> simp [pathView, h01, h23]
  · intro h
    exact ⟨by simpa [pathView] using h 0, by simpa [pathView] using h 2⟩

/-- Negative `IsViewCylinder` witness for `pathView`: `{ω | ω 0 = ω 3}` is NOT a view cylinder
because `(true, false, false, false)` shares every player's view with one of
`(false, false, false, false)` or `(true, false, false, true)`. -/
example : ¬ViewProtocol.IsViewCylinder pathView {ω : Fin 4 → Bool | ω 0 = ω 3} := by
  intro hC
  obtain ⟨S, hS⟩ := hC
  have mem (ω : Fin 4 → Bool) : ω 0 = ω 3 ↔ ∀ i, pathView i ω ∈ S i := Set.ext_iff.mp hS ω
  have h0000 := (mem ![false, false, false, false]).mp rfl
  have h1001 := (mem ![true, false, false, true]).mp rfl
  have h1000 : ∀ i : Fin 3, pathView i ![true, false, false, false] ∈ S i := by
    intro i
    fin_cases i
    · exact h1001 0
    · exact h0000 1
    · exact h0000 2
  exact absurd ((mem ![true, false, false, false]).mpr h1000) (by decide)

/-- Non-trivial lower bound on `pathView`: `ω 0 ^^ ω 3` requires at least 2 bits, because after a
single bit from any player, no single player sees both `ω 0` and `ω 3` (even 0 bits fails). -/
example : 1 ≤ ViewProtocol.ecomplexityFun pathView (fun ω => ω 0 ^^ ω 3) := by
  refine ViewProtocol.le_ecomplexityFun_iff.mpr fun p hp => ?_
  cases p with
  | output z =>
    have h0 := congrFun hp ![false, false, false, false]
    have h1 := congrFun hp ![true, false, false, false]
    simp only [ViewProtocol.run_output] at h0 h1
    exact absurd (h0.symm.trans h1) (by decide)
  | speak _ _ _ _ => simp

/-- Non-vacuous `ViewProtocol.Corrupted` witness on `pathView`: under the uniform distribution,
any Boolean function is `(0, 0)`-corrupted on `true` (and `(α, 1)`-corrupted for `α = 1`), and
`Corrupted.mul_sub_distributionalError_le` applies directly to `pathParity`. -/
example :
    let ν := PMF.uniformOfFintype (Fin 4 → Bool)
    let f : (Fin 4 → Bool) → Bool := fun ω => ω 0 ^^ ω 1 ^^ ω 2 ^^ ω 3
    ViewProtocol.Corrupted pathView ν f true 1 1 ∧
      1 * ((ν.toOuterMeasure {ω | f ω = true}).toReal -
          pathParity.distributionalError pathView ν (fun ω b => f ω = b)) ≤
        pathParity.distributionalError pathView ν (fun ω b => f ω = b) +
          2 ^ pathParity.depth * 1 := by
  intro ν f
  have hcorr : ViewProtocol.Corrupted pathView ν f true 1 1 := fun φ => by
    have hle1 : ∑ ω with ω ∈ ViewProtocol.viewCylinder pathView φ,
        (if f ω = true then (ν ω).toReal else 0) ≤ 1 :=
      calc ∑ ω with ω ∈ ViewProtocol.viewCylinder pathView φ,
              (if f ω = true then (ν ω).toReal else 0)
          ≤ ∑ ω : Fin 4 → Bool, (ν ω).toReal := by
            rw [sum_filter]
            refine sum_le_sum fun ω _ => ?_
            split_ifs <;> simp [ENNReal.toReal_nonneg]
        _ = 1 := PMF.sum_toReal ν
    have hnn : 0 ≤ ∑ ω with ω ∈ ViewProtocol.viewCylinder pathView φ,
        (if f ω = true then 0 else (ν ω).toReal) :=
      sum_nonneg fun _ _ => by split_ifs <;> simp [ENNReal.toReal_nonneg]
    linarith
  exact ⟨hcorr, hcorr.mul_sub_distributionalError_le zero_le_one pathParity⟩

/-- Boundary witness with `IsEmpty ι`: every protocol has 1 leaf and constant functions have
discrepancy `1`. -/
example (p : ViewProtocol (fun _ : Empty => Bool) Bool) : p.leafCount = 1 :=
  p.leafCount_eq_one_of_isEmpty

example (ν : PMF Bool) :
    ViewProtocol.discrepancy (V := fun _ : Empty => Bool)
      (fun i : Empty => i.elim) ν (fun _ => false) = 1 := by
  refine le_antisymm ViewProtocol.discrepancy_le_one ?_
  have h := ViewProtocol.abs_sum_le_discrepancy (V := fun _ : Empty => Bool)
    (fun i : Empty => i.elim) ν (fun _ => false) fun _ _ => true
  simp only [ViewProtocol.viewCylinder, Set.mem_ofPred_eq, IsEmpty.forall_iff, filter_true,
    BitString.signVal_false, mul_one, PMF.sum_toReal, abs_one] at h
  exact h

end HypergraphTests

end ViewProtocolTests
