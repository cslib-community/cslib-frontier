/-
Copyright (c) 2026 Contributors to cslib-frontier, CslibFrontier Contributors. All rights reserved.
Copyright (c) 2026 Nissan Hajaj, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Contributors to cslib-frontier, Nissan Hajaj, Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Communication.RandomizedEquality
import CslibFrontier.Computability.Communication.SignRankMarginSeparation
import CslibFrontier.Computability.Communication.UniversalCompositionEIRSGMWW
import CslibFrontier.Computability.Communication.UniversalRelation
import CslibFrontier.Computability.Communication.XorPeriodAndMuxSensitivityKRW
import Mathlib.Data.Fin.VecNotation

/-!
# Communication Complexity Concrete Witnesses

Consolidated concrete protocol, relation, sign-rank, and KRW composition tests.
-/

set_option linter.privateModule false
namespace CslibFrontierTests.Computability.Communication.RandomizedEquality

open Cslib Cslib.Communication

/-- Concrete deterministic 1-hash equality check on `BitString 2`: depth `≤ 2`, always accepts
equal inputs, and rejects unequal inputs distinguished by bit `0`. -/
example :
    let h : Fin 1 → BitString 2 → Bool := fun _ x => x 0
    (eqHashProtocol h).depth ≤ 2 ∧
    (∀ x : BitString 2, (eqHashProtocol h).run x x = true) ∧
    (eqHashProtocol h).run (fun _ => false) (fun _ => true) = false := by
  intro h
  refine ⟨depth_eqHashProtocol_le h, fun x => by simp [run_eqHashProtocol], ?_⟩
  simp [run_eqHashProtocol, h]

end CslibFrontierTests.Computability.Communication.RandomizedEquality

namespace CslibFrontierTests.Computability.Communication.SignRankMarginSeparation

open Cslib.Communication

example : orEq 2 3 ![0, 1] ![1, 2] = false := by decide

example : orEq 2 3 ![0, 1] ![2, 1] = true := by decide

example : hammingThreshold 4 2 ![true, false, true, false] ![true, true, false, false] = true := by
  decide

example : hammingThreshold 4 1 ![true, false, true, false] ![true, true, false, false] = false := by
  decide

end CslibFrontierTests.Computability.Communication.SignRankMarginSeparation

namespace CslibFrontierTests.Computability.Communication.UniversalRelation

open Cslib Cslib.Communication

/-! ### Positive and negative relation witnesses -/

example :
    let x : BitString 2 := ![true, false]
    let y : BitString 2 := ![false, false]
    UniversalRel (Fin 2) x y 0 ∧ ¬ UniversalRel (Fin 2) x y 1 ∧
      MonotoneUniversalRel (Fin 2) x y 0 ∧ ¬ MonotoneUniversalRel (Fin 2) x y 1 := by
  intro x y
  have hne : x ≠ y := fun h => Bool.noConfusion (congrFun h 0)
  refine ⟨universalRel_iff.mpr fun _ => differsAt_iff.mpr (by decide),
    fun h => absurd (differsAt_iff.mp (universalRel_iff.mp h hne)) (by decide),
    monotoneUniversalRel_iff.mpr fun _ => ⟨rfl, rfl⟩,
    fun h => Bool.false_ne_true (monotoneUniversalRel_iff.mp h ⟨0, rfl, rfl⟩).1⟩

/-- Equal inputs vacuously satisfy `UniversalRel` and `MonotoneUniversalRel`; pointwise ordered
distinct inputs vacuously satisfy `MonotoneUniversalRel`. -/
example :
    let x : BitString 2 := ![false, false]
    let y : BitString 2 := ![true, false]
    UniversalRel (Fin 2) x x 0 ∧ MonotoneUniversalRel (Fin 2) x y 1 := by
  intro x y
  refine ⟨universalRel_iff.mpr fun h => absurd rfl h,
    monotoneUniversalRel_iff.mpr fun ⟨j, hj⟩ => ?_⟩
  match j with
  | ⟨0, _⟩ => exact absurd hj.1 Bool.false_ne_true
  | ⟨1, _⟩ => exact absurd hj.1 Bool.false_ne_true

/-! ### Exact boundaries (`n = 0, 1, 2`) and `n = 4` sandwich -/



/-- For `n = 2`, the lower bound `2` and upper bound `(2 - 1) + Nat.clog 2 2 = 2` match exactly. -/
example : Protocol.ecomplexity (UniversalRel (Fin 2)) Set.univ Set.univ = 2 := by
  refine le_antisymm ?_ (le_ecomplexity_universalRel (by decide))
  have hle : 2 - 1 + Nat.clog 2 2 ≤ 2 := by decide
  exact (ecomplexity_universalRel_le (n := 2) (by decide)).trans (by exact_mod_cast hle)

example :
    ((4 : ℕ) : ℕ∞) ≤ Protocol.ecomplexity (UniversalRel (Fin 4)) Set.univ Set.univ ∧
      Protocol.ecomplexity (UniversalRel (Fin 4)) Set.univ Set.univ ≤ ((5 : ℕ) : ℕ∞) := by
  refine ⟨le_ecomplexity_universalRel (by decide), ?_⟩
  have hle : 4 - 1 + Nat.clog 2 4 ≤ 5 := by decide
  exact (ecomplexity_universalRel_le (n := 4) (by decide)).trans (by exact_mod_cast hle)

example :
    ((3 : ℕ) : ℕ∞) ≤ Protocol.ecomplexity (MonotoneUniversalRel (Fin 4)) Set.univ Set.univ := by
  have h := clog_choose_le_ecomplexity_monotoneUniversalRel 4
  have hchoose : 3 ≤ Nat.clog 2 (Nat.choose 4 2) := by decide
  exact (by exact_mod_cast hchoose : ((3 : ℕ) : ℕ∞) ≤ _).trans h

example :
    (universalRelUpperProtocol 3 (by decide)).depth ≤ 4 ∧
      (universalRelUpperProtocol 3 (by decide)).Solves (UniversalRel (Fin 3)) Set.univ Set.univ :=
  ⟨(depth_universalRelUpperProtocol_le (n := 3) (by decide)).trans (by decide),
    solves_universalRelUpperProtocol (by decide)⟩

/-! ### Formula-depth bridges (including `n = 0` without `NeZero`) -/


example :
    Cslib.Circuits.Monotone.eformulaDepth (fun x : BitString 2 => x 0 && x 1) ≤
      Protocol.ecomplexity (MonotoneUniversalRel (Fin 2)) Set.univ Set.univ :=
  eformulaDepth_le_ecomplexity_monotoneUniversalRel fun x y h => by
    have h0 := h 0
    have h1 := h 1
    cases hx0 : x 0 <;> cases hy0 : y 0 <;> cases hx1 : x 1 <;> cases hy1 : y 1 <;> simp_all

end CslibFrontierTests.Computability.Communication.UniversalRelation

namespace CslibFrontierTests.Computability.Communication.UniversalCompositionEIRSGMWW

open Finset Cslib Cslib.BitString Cslib.Circuits.Boolean Cslib.Communication

/-- Concrete round-trip evaluation of `krwIterInputPairEquiv` and `krwIterOutputPairEquiv` on
`(m, n) = (2, 2)`, together with `ecomplexity_krwIterUniversalRel_pair_eq`. -/
example :
    krwIterOutputPairEquiv 2 2 (.cons (0 : Fin 2) (.cons (1 : Fin 2) .nil)) = (0, 1) ∧
    (krwIterInputPairEquiv 2 2)
      ((krwIterInputPairEquiv 2 2).symm (fun _ => false, fun _ _ => true)) =
      (fun _ => false, fun _ _ => true) ∧
    Protocol.ecomplexity (KRWIterUniversalRel [2, 2]) Set.univ Set.univ =
      Protocol.ecomplexity (KRWUniversalCompose 2 2) Set.univ Set.univ :=
  ⟨by simp, by simp, ecomplexity_krwIterUniversalRel_pair_eq 2 2⟩

/-- Concrete instantiation of the Walsh–Fourier–Hoffman non-equality tensor bound
`card_mul_card_le_of_forall_exists_eq` at `(t, n) = (2, 2)` and the per-leaf cross-fiber bound
`card_inter_fiber_le_of_krwUniversalCompose` on a valid singleton leaf. -/
example :
    let A : Finset (Fin 2 → BitString 2) := {fun _ _ => false}
    let B : Finset (Fin 2 → BitString 2) := {fun _ _ => false}
    A.card * B.card * (2 ^ 2 - 1) ^ 2 ≤ (2 ^ (2 * 2)) ^ 2 := by
  intro A B
  refine card_mul_card_le_of_forall_exists_eq (t := 2) (n := 2) A B ?_
  intro X hX Y hY
  simp only [A, B, Finset.mem_singleton] at hX hY
  exact ⟨0, by rw [hX, hY]⟩

/-- Concrete non-vacuous instantiation of `card_inter_fiber_le_of_krwUniversalCompose` on a valid
leaf of `KRWUniversalCompose 2 2` where Alice's and Bob's outer strings differ at coordinate `0`. -/
example :
    let u : BitString 2 := fun _ => false
    let v : BitString 2 := fun i => decide (i = 0)
    let W₀ : Fin 2 → BitString 2 := fun _ _ => false
    let A : Set (BitString 2 × (Fin 2 → BitString 2)) := {(u, W₀)}
    let B : Set (BitString 2 × (Fin 2 → BitString 2)) := {(v, W₀)}
    (Finset.univ.filter fun W : Fin 2 → BitString 2 => (u, W) ∈ A ∧ (v, W) ∈ B).card *
      (2 ^ 2 - 1) ≤ 2 * 2 ^ (2 * 2) := by
  intro u v W₀ A B
  have hrect : ∀ a ∈ A, ∀ b ∈ B, KRWUniversalCompose 2 2 a b (0, 0) := by
    rintro a rfl b rfl
    rw [krwUniversalCompose_iff]
    rintro ⟨_, hcons⟩
    exact absurd rfl (hcons 0 (by decide))
  exact card_inter_fiber_le_of_krwUniversalCompose hrect (by decide : u ≠ v)

/-- Concrete derangement and Hamming-1 tiling and communication-depth lower bounds for
`KRWUniversalCompose 4 3`: `8 ≤ relTilingNumber`, `16 ≤ relTilingNumber`, `3 ≤ CC`, and `4 ≤ CC`. -/
example :
    (8 : ℕ∞) ≤ relTilingNumber (KRWUniversalCompose 4 3) Set.univ Set.univ ∧
    (16 : ℕ∞) ≤ relTilingNumber (KRWUniversalCompose 4 3) Set.univ Set.univ ∧
    (3 : ℕ∞) ≤ Protocol.ecomplexity (KRWUniversalCompose 4 3) Set.univ Set.univ ∧
    (4 : ℕ∞) ≤ Protocol.ecomplexity (KRWUniversalCompose 4 3) Set.univ Set.univ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using two_pow_pred_le_relTilingNumber_krwUniversalCompose (m := 4) (n := 3)
  · simpa using mul_two_pow_pred_le_relTilingNumber_krwUniversalCompose (m := 4) (n := 3)
  · simpa using pred_le_ecomplexity_krwUniversalCompose_left (m := 4) (n := 3)
  · have h := clog_add_sub_one_le_ecomplexity_krwUniversalCompose (m := 4) (n := 3)
    have h4 : Nat.clog 2 4 + 3 - 1 = 4 := by decide
    simpa only [h4, Nat.cast_ofNat] using h

/-- Concrete GMWW17 / Koroth–Meir instantiation on `f (x : BitString 2) = x 0 ^^ x 1` and `n = 2`
(where `2 * m = 4 = 2 ^ n`), checking `minLeafCount`, `ecomplexity`, and Spira depth bounds. -/
example :
    let f : BooleanFunction 2 := fun x => x 0 ^^ x 1
    ((4 * formulaSize f : ℕ) : ℕ∞) ≤
      (8 : ℕ) * Protocol.minLeafCount (KWUniversalCompose f 2) Set.univ Set.univ ∧
    ((Nat.clog 2 (formulaSize f) + 2 : ℕ) : ℕ∞) ≤
      Protocol.ecomplexity (KWUniversalCompose f 2) Set.univ Set.univ + (4 : ℕ∞) ∧
    (formulaDepth f : ℝ) / 4 + 2 ≤
      ((Protocol.ecomplexity (KWUniversalCompose f 2) Set.univ Set.univ).toNat : ℝ) + 4 := by
  intro f
  have hsurj : Function.Surjective f := by
    intro b
    cases b
    · exact ⟨fun _ => false, by decide⟩
    · exact ⟨fun i => decide (i = 0), by decide⟩
  refine ⟨?_, ?_, ?_⟩
  · simpa using two_pow_mul_formulaSize_le_mul_minLeafCount_kwUniversalCompose (m := 2) (n := 2) f
  · have h := clog_formulaSize_add_le_ecomplexity_kwUniversalCompose (m := 2) (n := 2) hsurj
    have h4 : Nat.clog 2 (4 * 2) + 1 = 4 := by decide
    simpa only [h4, Nat.cast_ofNat] using h
  · have h := formulaDepth_div_four_add_le_ecomplexity_kwUniversalCompose (m := 2) (n := 2)
      (by decide) hsurj
    have h4 : Nat.clog 2 (4 * 2) + 1 = 4 := by decide
    simpa only [h4, Nat.cast_ofNat] using h

/-- Concrete diagonal specialization (`n = m`) of the unconditional EIRS01 / Håstad–Wigderson
asymptotic lower bounds on `KRWUniversalCompose` and `KRWIterUniversalRel [m, m]`. -/
example :
    ∃ M₀ : ℕ, 1 ≤ M₀ ∧
      ((M₀ + M₀ : ℕ) : ℕ∞) ≤
        Protocol.ecomplexity (KRWIterUniversalRel [M₀, M₀]) Set.univ Set.univ +
          ((Nat.clog 2 (12 * M₀ ^ 2) + 1 : ℕ) : ℕ∞) := by
  obtain ⟨M₀, hM₀⟩ := exists_add_le_ecomplexity_krwIterUniversalRel_pair
  refine ⟨max M₀ 1, le_max_right _ _,
    hM₀ (max M₀ 1) (le_max_left _ _) (max M₀ 1)⟩

end CslibFrontierTests.Computability.Communication.UniversalCompositionEIRSGMWW

namespace CslibFrontierTests.Computability.Communication.XorPeriodAndMuxSensitivityKRW

open Finset Cslib Cslib.BitString Cslib.Circuits.Boolean Cslib.Communication

/-- Concrete instantiation of `two_pow_two_pow_pred_le_card_xorComposeFn` on `d = 2, m = 2` and
`parity 4` (`2 ^ (2 ^ 2 - 1) = 8`). -/
example :
    8 ≤ #(univ.image fun g : BitString 2 → BitString 2 =>
      xorComposeFn (d := 2) (m := 2) (parity 4) g) := by
  have hf : ∃ x y : BitString 4, parity 4 x ≠ parity 4 y :=
    ⟨fun _ => false, fun i => decide (i = 0), by decide⟩
  simpa using two_pow_two_pow_pred_le_card_xorComposeFn (d := 2) (m := 2) (f := parity 4) hf

/-- Concrete sharpness witness at `m = 1` (`= 2`) and `m = 2` (`= 8`) for
`card_xorComposeFn_two_block_xor_firstBit`. -/
example :
    #(univ.image fun g : BitString 1 → BitString 1 =>
      xorComposeFn (d := 2) (m := 1)
        (fun w => BitString.block w (0 : Fin 2) ⟨0, by decide⟩ ^^
          BitString.block w (1 : Fin 2) ⟨0, by decide⟩) g) = 2 ∧
    #(univ.image fun g : BitString 2 → BitString 2 =>
      xorComposeFn (d := 2) (m := 2)
        (fun w => BitString.block w (0 : Fin 2) ⟨0, by decide⟩ ^^
          BitString.block w (1 : Fin 2) ⟨0, by decide⟩) g) = 8 :=
  ⟨card_xorComposeFn_two_block_xor_firstBit (m := 1) (by decide),
   card_xorComposeFn_two_block_xor_firstBit (m := 2) (by decide)⟩

/-- Concrete instantiation of `card_sensitive_mul_formulaSize_le_minLeafCount_kwMuxCompose` on
`f = parity 3`, `w = 0`, and `g = parity 3` (sensitivity `3`, `formulaSize (parity 3) = 10`,
giving `30 ≤ minLeafCount`), plus a non-surjective constant `g` boundary check. -/
example :
    (30 : ℕ∞) ≤ Protocol.minLeafCount (KWMuxCompose (parity 3) 3) Set.univ Set.univ ∧
    ((#{i : Fin 3 | parity 3 (Function.update (fun _ => false) i (!false)) ≠
        parity 3 (fun _ => false)} * formulaSize (fun _ : BitString 3 => false) : ℕ) : ℕ∞) ≤
      Protocol.minLeafCount (KWMuxCompose (parity 3) 3) Set.univ Set.univ := by
  have hsens : #{i : Fin 3 | parity 3 (Function.update (fun _ => false) i true) ≠
      parity 3 (fun _ => false)} = 3 := by
    decide
  have hbd := card_sensitive_mul_formulaSize_le_minLeafCount_kwMuxCompose
    (parity 3) (fun _ => false) (parity 3)
  simp only [Bool.not_false, hsens, formulaSize_parity_three] at hbd
  exact ⟨by simpa using hbd,
    card_sensitive_mul_formulaSize_le_minLeafCount_kwMuxCompose
      (parity 3) (fun _ => false) (fun _ : BitString 3 => false)⟩

/-- Concrete strict leaf-size submultiplicativity witness combining `formulaSize_parity_three`
and `formulaSize_parity_nine_le`:
`formulaSize (parity 9) ≤ 88 < 100 = formulaSize (parity 3) ^ 2`. -/
example :
    formulaSize (parity 3) = 10 ∧
      formulaSize (parity 9) ≤ 88 ∧
      formulaSize (parity 9) < formulaSize (parity 3) ^ 2 := by
  have h3 := formulaSize_parity_three
  have h9 := formulaSize_parity_nine_le
  exact ⟨h3, h9, by rw [h3]; omega⟩

/-- Concrete instantiations of `two_pow_pred_le_minLeafCount_urXorFuncCompose` (`n = 4` and the
degenerate edge `n = 0`, where `Fin 0 ⊕ Fin 0` is empty so `minLeafCount = ⊤`) and
`ecomplexity_urXorFuncCompose_id_le` (`n = 4`). -/
example :
    (8 : ℕ∞) ≤ Protocol.minLeafCount (urXorFuncCompose 4 id) Set.univ Set.univ ∧
    (1 : ℕ∞) ≤ Protocol.minLeafCount (urXorFuncCompose 0 id) Set.univ Set.univ ∧
    Protocol.ecomplexity (urXorFuncCompose 4 id) Set.univ Set.univ ≤ (7 : ℕ∞) := by
  refine ⟨?_, ?_, ?_⟩
  · simpa using two_pow_pred_le_minLeafCount_urXorFuncCompose (n := 4) id
  · simpa using two_pow_pred_le_minLeafCount_urXorFuncCompose (n := 0) id
  · have h := ecomplexity_urXorFuncCompose_id_le (n := 4) (by decide)
    have h7 : 4 + Nat.clog 2 4 + 1 = 7 := by decide
    simpa only [h7, Nat.cast_ofNat] using h

end CslibFrontierTests.Computability.Communication.XorPeriodAndMuxSensitivityKRW
