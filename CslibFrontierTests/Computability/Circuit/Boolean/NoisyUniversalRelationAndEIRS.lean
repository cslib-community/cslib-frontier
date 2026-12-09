/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Boolean.NoisyUniversalRelationAndEIRS
import Mathlib.Data.Fin.VecNotation

/-!
# Tests for `NoisyUniversalRelationAndEIRS`

Binder-free concrete non-vacuity witnesses (including non-power-of-two `n = 3` for
`frpuUniversalProtocol` and strictly one-sided KRW-consistent inputs for
`exists_seeded_kwUniversalCompose_protocol`) and zero-`Real`/zero-`Complex` guards for
`CslibFrontier/Computability/Circuit/Boolean/NoisyUniversalRelationAndEIRS.lean`.
-/

assert_not_exists Real
assert_not_exists Complex

namespace CslibFrontierTests.Computability.Circuit.Boolean.NoisyUniversalRelationAndEIRS

open Cslib Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean Cslib.Communication Finset

/-! ### 1. Exact tightness and zero-failure witnesses for `UniversalRel (Fin n)` -/

example :
    universalRelFailures (Protocol.output (0 : Fin 2) :
      Protocol (BitString 2) (BitString 2) (Fin 2)) = 4 ∧
    hammingOneFailures (Protocol.output (0 : Fin 2) :
      Protocol (BitString 2) (BitString 2) (Fin 2)) = 4 := by
  decide

example :
    let p : Protocol (BitString 2) (BitString 2) (Fin 2) := .output 0
    4 ^ 2 ≤ 2 * p.leafCount * (universalRelFailures p + 2 ^ 2) ∧
    4 ^ 2 = 2 * p.leafCount * (universalRelFailures p + 2 ^ 2) ∧
    2 * 2 ^ 2 ≤ 2 ^ 2 * p.leafCount + hammingOneFailures p ∧
    2 * 2 ^ 2 = 2 ^ 2 * p.leafCount + hammingOneFailures p :=
  ⟨universalRel_leafCount_lower_bound (.output 0), by decide,
    universalRel_hammingOne_lower_bound (.output 0), by decide⟩

example :
    let p : Protocol (BitString 2) (BitString 2) (Fin 2) :=
      .alice (fun x => x 0)
        (.bob (fun y => y 0) (.output 1) (.output 0))
        (.bob (fun y => y 0) (.output 0) (.output 1))
    universalRelFailures p = 0 ∧ hammingOneFailures p = 0 ∧ p.depth = 2 ∧ p.leafCount = 4 := by
  decide

/-! ### 2. Concrete witnesses for `frpuUniversalProtocol` (`n = 1`, `n = 2`, and `n = 3`) -/

example :
    let s₀ : FRPUSeed 1 0 := fun i => Fin.elim0 i
    let x : BitString 1 := ![false]
    let y : BitString 1 := ![true]
    (frpuUniversalProtocol 1 0 (Nat.le_refl 1) s₀).depth = 0 ∧
      x ((frpuUniversalProtocol 1 0 (Nat.le_refl 1) s₀).run x y) ≠
        y ((frpuUniversalProtocol 1 0 (Nat.le_refl 1) s₀).run x y) := by
  intro s₀ x y
  have hd := depth_frpuUniversalProtocol_le (n := 1) (k := 0) (Nat.le_refl 1) s₀
  have hclog : 20 * Nat.clog 2 1 + 20 * 0 = 0 := by decide
  have hne : x ≠ y := fun h => Bool.noConfusion (congrFun h 0)
  have herr := frpuUniversalProtocol_error_le (n := 1) (k := 0) (Nat.le_refl 1) hne
  have hcard : Fintype.card (FRPUSeed 1 0) = 1 := by simp [FRPUSeed]
  refine ⟨Nat.eq_zero_of_le_zero (hd.trans_eq hclog), fun heq => ?_⟩
  have hpos : 1 ≤ (univ.filter fun s : FRPUSeed 1 0 =>
      let i := (frpuUniversalProtocol 1 0 (Nat.le_refl 1) s).run x y
      x i = y i).card :=
    card_pos.mpr ⟨s₀, mem_filter.mpr ⟨mem_univ s₀, heq⟩⟩
  rw [hcard] at herr
  omega

example :
    let s₀ : FRPUSeed 2 0 := fun _ => (fun _ _ => false, fun _ _ => false)
    let x : BitString 2 := ![false, false]
    let y : BitString 2 := ![true, false]
    (frpuUniversalProtocol 2 0 (Nat.le_succ 1) s₀).depth ≤ 20 ∧
      2 ^ (0 + 1) * (univ.filter fun s : FRPUSeed 2 0 =>
        let i := (frpuUniversalProtocol 2 0 (Nat.le_succ 1) s).run x y
        x i = y i).card ≤ Fintype.card (FRPUSeed 2 0) := by
  intro s₀ x y
  refine ⟨(depth_frpuUniversalProtocol_le (n := 2) (k := 0) (Nat.le_succ 1) s₀).trans_eq
      (by decide),
    frpuUniversalProtocol_error_le (n := 2) (k := 0) (Nat.le_succ 1)
      fun h => Bool.noConfusion (congrFun h 0)⟩

/-- Non-power-of-two witness (`n = 3`, `Nat.clog 2 3 = 2`, padded length `4`, `k = 1`): exercises
both `depth_frpuUniversalProtocol_le` (`≤ 60`) and `frpuUniversalProtocol_error_le` (error `≤ 1/4`)
on inputs differing only at the last unpadded coordinate `2 : Fin 3`. -/
example :
    let s₀ : FRPUSeed 3 1 := fun _ => (fun _ _ => false, fun _ _ => false)
    let x : BitString 3 := ![false, false, false]
    let y : BitString 3 := ![false, false, true]
    Nat.clog 2 3 = 2 ∧
      (frpuUniversalProtocol 3 1 (by decide) s₀).depth ≤ 60 ∧
      2 ^ (1 + 1) * (univ.filter fun s : FRPUSeed 3 1 =>
        let i := (frpuUniversalProtocol 3 1 (by decide) s).run x y
        x i = y i).card ≤ Fintype.card (FRPUSeed 3 1) := by
  intro s₀ x y
  refine ⟨by decide,
    (depth_frpuUniversalProtocol_le (n := 3) (k := 1) (by decide) s₀).trans_eq (by decide),
    frpuUniversalProtocol_error_le (n := 3) (k := 1) (by decide)
      fun h => Bool.noConfusion (congrFun h 2)⟩

/-! ### 3. Concrete witnesses for `eirsBlockSplice`, `eirsFailures`, and block-splice bound -/

example :
    eirsBlockSplice ![true] (fun _ : Fin 1 => ![false, false]) (fun _ : Fin 1 => (1 : Fin 2)) 0 =
      ![false, true] ∧
    eirsFailures (fun u : BitString 1 => u 0)
      (Protocol.output ((0 : Fin 1), (0 : Fin 2)) :
        Protocol (KWURInput 1 2) (KWURInput 1 2) (Fin 1 × Fin 2)) = 4 := by
  decide

example :
    let f : BooleanFunction 1 := fun u => u 0
    let p : Protocol (KWURInput 1 2) (KWURInput 1 2) (Fin 1 × Fin 2) :=
      .output ((0 : Fin 1), (0 : Fin 2))
    formulaSize f * (2 * 2 ^ 2) ^ 1 ≤
      2 ^ 2 * (2 * 2 ^ 2) ^ (1 - 1) * p.leafCount + formulaSize f * eirsFailures f p :=
  formulaSize_mul_le_leafCount_add_eirsFailures (k := 1) (m := 2)
    (fun u => u 0) (.output ((0 : Fin 1), (0 : Fin 2)))

/-! ### 4. Concrete witnesses for the three split seeded `KW_f ⋄ UR_m` theorems -/

example :
    let f : BooleanFunction 1 := fun u => u 0
    2 * formulaSize f ≤ 2 * 4 ∧ 2 ^ 2 ≤ 4 * 4 := by
  have hf : Function.Surjective (fun u : BitString 1 => u 0) := fun b => ⟨![b], rfl⟩
  let p : Protocol (KWURInput 1 2) (KWURInput 1 2) (Fin 1 × Fin 2) :=
    .alice (fun ax => ax.2 0 0)
      (.bob (fun by_ => by_.2 0 0) (.output (0, 1)) (.output (0, 0)))
      (.bob (fun by_ => by_.2 0 0) (.output (0, 0)) (.output (0, 1)))
  have herr : ∀ r : ℕ, ∀ u v : BitString 1, u 0 = true → v 0 = false →
      ∀ x y : Fin 1 → BitString 2, (∀ j, u j = v j ↔ x j = y j) →
        2 ^ r * (univ.filter fun _ : Unit =>
          let out := p.run (u, x) (v, y)
          ¬ (u out.1 ≠ v out.1 ∧ x out.1 out.2 ≠ y out.1 out.2)).card ≤ Fintype.card Unit := by
    intro r u v hu hv x y hcons
    have hne0 : x 0 ≠ y 0 :=
      fun heq => Bool.noConfusion (hu.symm.trans (((hcons 0).mpr heq).trans hv))
    have huv0 : u 0 ≠ v 0 := by rw [hu, hv]; decide
    have hok :
        let out := p.run (u, x) (v, y)
        u out.1 ≠ v out.1 ∧ x out.1 out.2 ≠ y out.1 out.2 := by
      cases hx0 : x 0 0 <;> cases hy0 : y 0 0
      · refine by simpa [p, hx0, hy0] using And.intro huv0 fun h1 => hne0 (funext fun
          | ⟨0, _⟩ => hx0.trans hy0.symm | ⟨1, _⟩ => h1)
      · simp [p, huv0, hx0, hy0]
      · simp [p, huv0, hx0, hy0]
      · refine by simpa [p, hx0, hy0] using And.intro huv0 fun h1 => hne0 (funext fun
          | ⟨0, _⟩ => hx0.trans hy0.symm | ⟨1, _⟩ => h1)
    simp [hok]
  exact ⟨seeded_kwUniversalCompose_leaf_lower_bound (k := 1) (m := 2) (r := 1) (L := 4)
      (fun u => u 0) (fun _ : Unit => p) (fun _ => by decide) (herr 1) (by decide),
    seeded_kwUniversalCompose_error_lower_bound (k := 1) (m := 2) (r := 2) (L := 4)
      hf (fun _ : Unit => p) (fun _ => by decide) (herr 2) (by decide)⟩

/-- Strictly one-sided KRW consistency witness (`k = 2, m = 3, r = 0`): `u 1 = v 1 = false` yet
`x 1 ≠ y 1`, exercising `exists_seeded_kwUniversalCompose_protocol` beyond two-sided promises. -/
example :
    let f : BooleanFunction 2 := fun u => u 0
    let u : BitString 2 := ![true, false]
    let v : BitString 2 := ![false, false]
    let x : Fin 2 → BitString 3 := ![![false, false, false], ![false, true, false]]
    let y : Fin 2 → BitString 3 := ![![false, false, true], ![true, false, false]]
    u 1 = v 1 ∧ x 1 ≠ y 1 ∧
      ∃ ps : FRPUSeed 3 0 → Protocol (KWURInput 2 3) (KWURInput 2 3) (Fin 2 × Fin 3),
        (∀ s, (ps s).depth ≤ formulaDepth f + 20 * Nat.clog 2 3 + 20 * 0) ∧
        2 ^ (0 + 1) * (univ.filter fun s : FRPUSeed 3 0 =>
          let out := (ps s).run (u, x) (v, y)
          ¬ (u out.1 ≠ v out.1 ∧ x out.1 out.2 ≠ y out.1 out.2)).card ≤
          Fintype.card (FRPUSeed 3 0) := by
  intro f u v x y
  obtain ⟨ps, hdepth, herr⟩ :=
    exists_seeded_kwUniversalCompose_protocol (k := 2) (m := 3) (r := 0) (by decide) f
  refine ⟨rfl, fun h => Bool.noConfusion (congrFun h 0), ps, hdepth,
    herr u v rfl rfl x y fun j hj => ?_⟩
  match j with
  | ⟨0, _⟩ => exact fun h => Bool.noConfusion (congrFun h 2)
  | ⟨1, _⟩ => exact absurd rfl hj

end CslibFrontierTests.Computability.Circuit.Boolean.NoisyUniversalRelationAndEIRS
