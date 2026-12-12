/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Communication.Discrepancy
public import CslibFrontier.Computability.Communication.NOF.Discrepancy
public import Mathlib.Data.Fin.Tuple.Basic
import CslibFrontier.Probability.PMF.Map

/-!
# Two-player number-on-forehead protocols

With two players, the player with `x 0` on their forehead sees exactly `x 1` and the other player
sees exactly `x 0`, so the two-player NOF view system is isomorphic to `twoPartyView` (with Alice =
`false` corresponding to player `1`, who sees `x 0`, and Bob = `true` corresponding to player `0`,
who sees `x 1`). Through `ViewProtocol.reindex` and `ViewProtocol.discrepancy_equiv`:

* A two-party protocol runs as a two-player NOF protocol of the same depth
  (`NOF.Protocol.ofTwoParty`), so two-party upper bounds are NOF upper bounds
  (`NOF.Protocol.ecomplexityFun_le_twoParty`).
* Two-player NOF discrepancy equals two-party discrepancy (`NOF.discrepancy_fin_two`).

## Main definitions

* `Cslib.Communication.NOF.Protocol.ofTwoParty`: a two-party protocol as a two-player NOF protocol.

## Main results

* `Cslib.Communication.NOF.Protocol.ecomplexityFun_le_twoParty`: two-party protocols are NOF
  protocols.
* `Cslib.Communication.NOF.discrepancy_fin_two`: with two players the NOF discrepancy is the
  two-party discrepancy.

## References

* [S. Jukna, *Boolean Function Complexity: Advances and Frontiers*][Jukna2012]
-/

public section

namespace Cslib.Communication.NOF

open Finset BitString Probability

universe v w

variable {X : Fin 2 → Type v} {Z : Type w}

theorem view_zero_apply_one (x : ∀ i, X i) : view 0 x ⟨1, Fin.zero_ne_one.symm⟩ = x 1 :=
  rfl

theorem view_one_apply_zero (x : ∀ i, X i) : view 1 x ⟨0, Fin.zero_ne_one⟩ = x 0 :=
  rfl

/-- With two players, player `0` sees `x 1` and nothing else. -/
theorem view_zero_eq_iff {x y : ∀ i, X i} : view 0 x = view 0 y ↔ x 1 = y 1 := by
  refine ⟨fun h => congrFun h ⟨1, Fin.zero_ne_one.symm⟩, fun h => funext fun ⟨j, hj⟩ => ?_⟩
  obtain rfl : j = 1 := by omega
  exact h

/-- With two players, player `1` sees `x 0` and nothing else. -/
theorem view_one_eq_iff {x y : ∀ i, X i} : view 1 x = view 1 y ↔ x 0 = y 0 := by
  refine ⟨fun h => congrFun h ⟨0, Fin.zero_ne_one⟩, fun h => funext fun ⟨j, hj⟩ => ?_⟩
  obtain rfl : j = 0 := by omega
  exact h

/-- Player-index bijection mapping Alice (`false`) to NOF player `1` and Bob (`true`) to player
`0`. -/
private def swapFinTwo : Bool ≃ Fin 2 where
  toFun
    | false => 1
    | true => 0
  invFun i := i == 0
  left_inv b := by cases b <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- View equivalence identifying two-party views `(X 0, X 1)` with two-player NOF forehead views. -/
private def twoPartyViewEquiv (X : Fin 2 → Type v) :
    ∀ b : Bool, TwoPartyView (X 0) (X 1) b ≃ View X (swapFinTwo b)
  | false =>
    { toFun := fun x ⟨j, hj⟩ =>
        (show j = 0 by fin_cases j <;> first | rfl | exact absurd rfl hj) ▸ x.down
      invFun := fun v => ULift.up (v ⟨0, Fin.zero_ne_one⟩)
      left_inv := fun ⟨_⟩ => rfl
      right_inv := fun v => funext fun ⟨j, hj⟩ => by
        obtain rfl : j = 0 := by fin_cases j <;> first | rfl | exact absurd rfl hj
        rfl }
  | true =>
    { toFun := fun y ⟨j, hj⟩ =>
        (show j = 1 by fin_cases j <;> first | rfl | exact absurd rfl hj) ▸ y.down
      invFun := fun v => ULift.up (v ⟨1, Fin.zero_ne_one.symm⟩)
      left_inv := fun ⟨_⟩ => rfl
      right_inv := fun v => funext fun ⟨j, hj⟩ => by
        obtain rfl : j = 1 := by fin_cases j <;> first | rfl | exact absurd rfl hj
        rfl }

private theorem view_swapFinTwo (b : Bool) (q : X 0 × X 1) :
    view (swapFinTwo b) ((piFinTwoEquiv X).symm q) = twoPartyViewEquiv X b (twoPartyView b q) := by
  cases b <;> funext ⟨j, hj⟩
  · obtain rfl : j = 0 := by fin_cases j <;> first | rfl | exact absurd rfl hj
    rfl
  · obtain rfl : j = 1 := by fin_cases j <;> first | rfl | exact absurd rfl hj
    rfl

namespace Protocol

/-- A two-party protocol as a two-player number-on-forehead protocol: Alice, who holds `x 0`, is
player `1`, who sees `x 0`, and Bob, who holds `x 1`, is player `0`. -/
def ofTwoParty (p : Communication.Protocol (X 0) (X 1) Z) : Protocol X Z :=
  p.toViewProtocol.reindex swapFinTwo fun b v => (twoPartyViewEquiv X b).symm v

@[simp] theorem run_ofTwoParty (p : Communication.Protocol (X 0) (X 1) Z) (x : ∀ i, X i) :
    (ofTwoParty p).run x = p.run (x 0) (x 1) := by
  have hcomm (b : Bool) (y : ∀ i, X i) :
      (twoPartyViewEquiv X b).symm (view (swapFinTwo b) y) =
        twoPartyView b (piFinTwoEquiv X y) := by
    apply (twoPartyViewEquiv X b).injective
    rw [Equiv.apply_symm_apply, ← view_swapFinTwo, Equiv.symm_apply_apply]
  exact (ViewProtocol.run_reindex twoPartyView view swapFinTwo
    (fun b v => (twoPartyViewEquiv X b).symm v) (piFinTwoEquiv X) hcomm p.toViewProtocol x).trans
    (p.run_toViewProtocol (piFinTwoEquiv X x))

@[simp] theorem depth_ofTwoParty (p : Communication.Protocol (X 0) (X 1) Z) :
    (ofTwoParty p).depth = p.depth :=
  (ViewProtocol.depth_reindex ..).trans p.depth_toViewProtocol

/-- **Two-party protocols are two-player NOF protocols**: computing `f` with two players costs at
most the two-party communication complexity of `f` read as a function of `x 0` and `x 1`. -/
theorem ecomplexityFun_le_twoParty (f : (∀ i, X i) → Z) :
    ecomplexityFun f ≤
      Communication.Protocol.ecomplexityFun fun (a : X 0) (b : X 1) =>
        f ((piFinTwoEquiv X).symm (a, b)) := by
  refine Communication.Protocol.le_ecomplexityFun_iff.mpr fun p hp => ?_
  refine (ViewProtocol.ecomplexityFun_le_depth (p := ofTwoParty p) (funext fun x => ?_)).trans_eq
    (by rw [depth_ofTwoParty])
  exact (run_ofTwoParty p x).trans <| by
    rw [hp]
    exact congrArg f ((piFinTwoEquiv X).symm_apply_apply x)

end Protocol

/-! ### Discrepancy -/

variable [∀ i, Fintype (X i)]

/-- **With two players the NOF discrepancy is the two-party discrepancy**: the cylinder
intersections of two players are the rectangles. -/
theorem discrepancy_fin_two (ν : PMF (∀ i, X i)) (f : (∀ i, X i) → Bool) :
    discrepancy ν f =
      Communication.discrepancy (ν.map (piFinTwoEquiv X))
        fun a b => f ((piFinTwoEquiv X).symm (a, b)) := by
  rw [Communication.discrepancy_eq_viewProtocol]
  symm
  have h := ViewProtocol.discrepancy_equiv twoPartyView view swapFinTwo (piFinTwoEquiv X).symm
    (twoPartyViewEquiv X) view_swapFinTwo (ν.map (piFinTwoEquiv X))
    (fun q => f ((piFinTwoEquiv X).symm q))
  have hmap : (ν.map (piFinTwoEquiv X)).map (piFinTwoEquiv X).symm = ν := by
    rw [PMF.map_comp,
      show (piFinTwoEquiv X).symm ∘ piFinTwoEquiv X = id from
        funext (piFinTwoEquiv X).symm_apply_apply,
      PMF.map_id]
  have hf : (fun ω₂ => f ((piFinTwoEquiv X).symm ((piFinTwoEquiv X).symm.symm ω₂))) = f :=
    funext fun x => congrArg f ((piFinTwoEquiv X).symm_apply_apply x)
  rw [hmap, hf] at h
  exact h

end Cslib.Communication.NOF
