/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.FRI.SmallPrimeFields
public import CslibFrontier.Crypto.Protocols.Plonk.Concrete
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Cyclic 3-Wire Multiplication-Gate PLONK Example over `GoldilocksExt2`

Standalone minimal-import instantiation of `CslibFrontier.Crypto.Protocols.Plonk.Concrete` on a
1024-gate cyclic-wiring multiplication circuit (`a_i * b_i - c_i = 0`, `b_i = a_{i + 1}`) over the
quadratic Goldilocks extension `GoldilocksExt2`:

1. **Circuit & Wiring (`cyclicCopyPerm`, `cyclicMulPlonkCircuit`)**: generic `n`-gate
   multiplication-gate `PlonkCircuit` with cyclic copy-constraint involution on `Fin 3 × Fin n`.
2. **Coset Tag Injectivity (`goldilocksCosetK`, `goldilocksCosetTag_injective`)**: disjoint coset
   multipliers `[1, 7, 49]` in `GoldilocksExt2` certified injective on `Fin 3 × Fin 1024` via
   `Nat.powMod` and `decide +kernel`.
3. **Concrete `Game.SuccWithin` Soundness (`goldilocks_plonkPIOP_succWithin`)**: ideal-PIOP
   soundness bound `7170 / goldilocksP ^ 2` in `ℝ≥0` via `succWithin_plonkPIOPSoundnessGame`,
   accompanied by inline boundary witnesses exercising an explicitly admitted `WithinDegree`
   prover with bound `< 1`, independent gate-vs-copy failure, and honest completeness.

## Scope

This module is a concrete library instantiation of the ideal univariate PLONK PIOP in
`CslibFrontier.Crypto.Protocols.Plonk.Concrete` (without polynomial-commitment compilation,
Fiat–Shamir compilation, or zero-knowledge blinding).

## Main definitions

* `Cslib.Crypto.Protocols.Plonk.cyclicCopyPerm`,
  `Cslib.Crypto.Protocols.Plonk.cyclicMulPlonkCircuit`: cyclic 3-wire multiplication-gate
  `PlonkCircuit`.
* `Cslib.Crypto.Protocols.Plonk.goldilocksCosetK`: coset tag multipliers `[1, 7, 49]` in
  `GoldilocksExt2`.

## Main results

* `Cslib.Crypto.Protocols.Plonk.goldilocksCosetTag_injective`: kernel-certified coset-tag
  injectivity on `Fin 3 × Fin 1024`.
* `Cslib.Crypto.Protocols.Plonk.goldilocks_plonkPIOP_succWithin`: concrete `Game.SuccWithin`
  ideal-PIOP soundness bound `7170 / goldilocksP ^ 2` over `GoldilocksExt2`.

## References

* [A. Gabizon, Z. J. Williamson, O. Ciobotaru, *PLONK: Permutations over Lagrange-bases for
  Oecumenical Noninteractive arguments of Knowledge*][GabizonWilliamsonCiobotaru2019]
  (locator not verified).
* Polygon Zero, *Plonky2: Fast Recursive Arguments with PLONK and FRI*, 2022 (locator not
  verified).
-/

public section

namespace Cslib.Crypto.Protocols.Plonk

open Polynomial Cslib.Crypto Cslib.Crypto.Protocols.FRI Cslib.Crypto.Protocols.PolynomialIOP
open Cslib.Probability
open scoped NNReal

/-- Cyclic copy-constraint involution on `Fin 3 × Fin n` enforcing `b_i = a_{i + 1}` (mod `n`). -/
@[expose] def cyclicCopyPerm (n : ℕ) [NeZero n] : Equiv.Perm (Fin 3 × Fin n) where
  toFun
    | (0, i) => (1, i - 1)
    | (1, i) => (0, i + 1)
    | (2, i) => (2, i)
  invFun
    | (0, i) => (1, i - 1)
    | (1, i) => (0, i + 1)
    | (2, i) => (2, i)
  left_inv p := by
    rcases p with ⟨r, i⟩
    fin_cases r
    · simp only [Fin.isValue, Fin.zero_eta, sub_add_cancel]
    · simp only [Fin.isValue, Fin.mk_one, add_sub_cancel_right]
    · rfl
  right_inv p := by
    rcases p with ⟨r, i⟩
    fin_cases r
    · simp only [Fin.isValue, Fin.zero_eta, sub_add_cancel]
    · simp only [Fin.isValue, Fin.mk_one, add_sub_cancel_right]
    · rfl

/-- `n`-gate multiplication-gate PLONK circuit (`a_i * b_i - c_i = 0`) with cyclic wiring
`b_i = a_{i + 1}` over any commutative ring `F`. -/
@[expose] def cyclicMulPlonkCircuit (F : Type*) [CommRing F] (n : ℕ) [NeZero n] :
    PlonkCircuit F n where
  qL := fun _ => 0
  qR := fun _ => 0
  qO := fun _ => -1
  qM := fun _ => 1
  qC := fun _ => 0
  σ := cyclicCopyPerm n

/-- Coset tag multipliers `[1, 7, 49]` in `GoldilocksExt2` for the 3 PLONK wire columns. -/
@[expose] def goldilocksCosetK (r : Fin 3) : GoldilocksExt2 :=
  algebraMap (ZMod goldilocksP) GoldilocksExt2
    (match r with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 7 | ⟨2, _⟩ => 49)

private theorem zmod_pow_ne_of_powMod {a b e p : ℕ}
    (hne : Nat.powMod a e p ≠ Nat.powMod b e p) :
    (a : ZMod p) ^ e ≠ (b : ZMod p) ^ e := fun h => by
  rw [← Nat.cast_pow, ← Nat.cast_pow, ZMod.natCast_eq_natCast_iff',
    ← Nat.powMod_def, ← Nat.powMod_def] at h
  exact hne h

private theorem goldilocks_pow1024_distinct :
    ((1 : ZMod goldilocksP) ^ 1024 ≠ (7 : ZMod goldilocksP) ^ 1024) ∧
    ((1 : ZMod goldilocksP) ^ 1024 ≠ (49 : ZMod goldilocksP) ^ 1024) ∧
    ((7 : ZMod goldilocksP) ^ 1024 ≠ (49 : ZMod goldilocksP) ^ 1024) := by
  have h17 : ((1 : ℕ) : ZMod goldilocksP) ^ 1024 ≠ ((7 : ℕ) : ZMod goldilocksP) ^ 1024 :=
    zmod_pow_ne_of_powMod (by decide +kernel)
  have h149 : ((1 : ℕ) : ZMod goldilocksP) ^ 1024 ≠ ((49 : ℕ) : ZMod goldilocksP) ^ 1024 :=
    zmod_pow_ne_of_powMod (by decide +kernel)
  have h749 : ((7 : ℕ) : ZMod goldilocksP) ^ 1024 ≠ ((49 : ℕ) : ZMod goldilocksP) ^ 1024 :=
    zmod_pow_ne_of_powMod (by decide +kernel)
  simpa only [Nat.cast_one, Nat.cast_ofNat] using ⟨h17, h149, h749⟩

/-- Kernel-certified coset-tag injectivity of `tag goldilocksCosetK (goldilocksExt2TwoAdicRoot 10)`
on `Fin 3 × Fin 1024`. -/
theorem goldilocksCosetTag_injective :
    Function.Injective (tag (n := 1024) goldilocksCosetK (goldilocksExt2TwoAdicRoot 10)) := by
  have hω : IsPrimitiveRoot (goldilocksExt2TwoAdicRoot 10) 1024 :=
    goldilocksExt2_twoAdicRoot_isPrimitiveRoot (by decide)
  have hωpow : (goldilocksExt2TwoAdicRoot 10) ^ 1024 = 1 := hω.pow_eq_one
  intro ⟨r₁, i₁⟩ ⟨r₂, i₂⟩ heq
  simp only [tag] at heq
  have hpow : (goldilocksCosetK r₁) ^ 1024 = (goldilocksCosetK r₂) ^ 1024 := by
    have h1 := congrArg (· ^ 1024) heq
    rw [mul_pow, mul_pow, ← pow_mul, mul_comm i₁.val, pow_mul, hωpow, one_pow, mul_one,
      ← pow_mul, mul_comm i₂.val, pow_mul, hωpow, one_pow, mul_one] at h1
    exact h1
  have hr : r₁ = r₂ := by
    obtain ⟨h17, h149, h749⟩ := goldilocks_pow1024_distinct
    dsimp only [goldilocksCosetK] at hpow
    rw [← map_pow, ← map_pow] at hpow
    have hbase := QuadraticAlgebra.algebraMap_injective hpow
    fin_cases r₁ <;> fin_cases r₂
    · rfl
    · exact absurd hbase h17
    · exact absurd hbase h149
    · exact absurd hbase.symm h17
    · rfl
    · exact absurd hbase h749
    · exact absurd hbase.symm h149
    · exact absurd hbase.symm h749
    · rfl
  subst hr
  have hk_ne : goldilocksCosetK r₁ ≠ 0 := by
    dsimp only [goldilocksCosetK]
    intro h0
    have hbase := QuadraticAlgebra.algebraMap_injective (h0.trans (map_zero _).symm)
    fin_cases r₁ <;> exact absurd hbase (by decide)
  have hωeq : goldilocksExt2TwoAdicRoot 10 ^ i₁.val = goldilocksExt2TwoAdicRoot 10 ^ i₂.val :=
    mul_left_cancel₀ hk_ne heq
  exact Prod.ext rfl (Fin.ext (hω.pow_inj i₁.isLt i₂.isLt hωeq))

/-- **Concrete `Game.SuccWithin` PLONK univariate PIOP soundness** for
`cyclicMulPlonkCircuit GoldilocksExt2 1024`: any degree-bounded adaptive prover cheats in
`plonkPIOPSoundnessGame` with probability at most `7170 / goldilocksP ^ 2` (in `ℝ≥0`). -/
theorem goldilocks_plonkPIOP_succWithin {Resource : Type*}
    {Within : ℕ → Resource → PlonkPIOPProver (fun _ => GoldilocksExt2) (fun _ => 1024) → Prop}
    (hdeg : ∀ m r P, Within m r P → ∀ st ∈ (P.prove m).support, st.WithinDegree) :
    Game.SuccWithin
      (plonkPIOPSoundnessGame (fun _ => cyclicMulPlonkCircuit GoldilocksExt2 1024)
        (fun _ => goldilocksCosetK) (fun _ => goldilocksExt2TwoAdicRoot 10))
      Within
      (fun _ _ => (7170 : ℝ≥0) / ((goldilocksP ^ 2 : ℕ) : ℝ≥0)) := by
  have h := succWithin_plonkPIOPSoundnessGame
    (F := fun _ => GoldilocksExt2) (N := fun _ => 1024)
    (fun _ => cyclicMulPlonkCircuit GoldilocksExt2 1024)
    (fun _ => goldilocksCosetK) (fun _ => goldilocksExt2TwoAdicRoot 10) (Within := Within)
    (fun m r P hw => ⟨goldilocksExt2_twoAdicRoot_isPrimitiveRoot (by decide),
      goldilocksCosetTag_injective, hdeg m r P hw⟩)
  simpa only [goldilocksExt2_card, show ((7 * 1024 + 2 : ℕ) : ℝ≥0) = 7170 by norm_num] using h

-- Admission-boundary witness: concrete degree-bounded `Within` predicate, an explicitly admitted
-- `PlonkPIOPProver`, its `Game.SuccWithin` bound, and strict `< 1` non-vacuity.
private example :
    let st0 : PlonkPIOPStrategy GoldilocksExt2 1024 := ⟨0, 0, 0, fun _ _ => 0, fun _ _ _ => 0⟩
    let P0 : PlonkPIOPProver (fun _ => GoldilocksExt2) (fun _ => 1024) := ⟨fun _ => PMF.pure st0⟩
    let WithinDeg : ℕ → Unit →
        PlonkPIOPProver (fun _ => GoldilocksExt2) (fun _ => 1024) → Prop :=
      fun m _ P => ∀ st ∈ (P.prove m).support, st.WithinDegree
    WithinDeg 0 () P0 ∧
      Game.succProbability
        (plonkPIOPSoundnessGame (fun _ => cyclicMulPlonkCircuit GoldilocksExt2 1024)
          (fun _ => goldilocksCosetK) (fun _ => goldilocksExt2TwoAdicRoot 10) P0 0) ≤
        (7170 : ℝ≥0) / ((goldilocksP ^ 2 : ℕ) : ℝ≥0) ∧
      (7170 : ℝ≥0) / ((goldilocksP ^ 2 : ℕ) : ℝ≥0) < 1 := by
  intro st0 P0 WithinDeg
  have hadm : WithinDeg 0 () P0 := by
    intro st hst
    rw [show P0.prove 0 = PMF.pure st0 from rfl, PMF.support_pure, Set.mem_singleton_iff] at hst
    subst hst
    refine ⟨?_, ?_, ?_, fun _ _ => ?_, fun _ _ _ => ?_⟩ <;>
      simp only [st0, Polynomial.natDegree_zero, Nat.zero_le]
  have hlt : 7170 < goldilocksP ^ 2 :=
    lt_trans (by decide : 7170 < 100 ^ 2) (Nat.pow_lt_pow_left (by decide) (by decide))
  refine ⟨hadm, goldilocks_plonkPIOP_succWithin (Within := WithinDeg) (fun _ _ _ h => h) 0 () P0
    hadm, (div_lt_one (Nat.cast_pos.mpr (by omega))).mpr (by exact_mod_cast hlt)⟩

-- Independent gate-vs-copy satisfaction boundary witnesses on `cyclicMulPlonkCircuit`:
-- (1) valid witness; (2) passes copy constraints but fails gate constraint;
-- (3) passes gate constraints at every row but violates cyclic copy constraint `b_1023 = a_0`.
private example :
    let C := cyclicMulPlonkCircuit GoldilocksExt2 1024
    let wSat : PlonkWitness GoldilocksExt2 1024 := ⟨fun _ => 1, fun _ => 1, fun _ => 1⟩
    let wBadGate : PlonkWitness GoldilocksExt2 1024 := ⟨fun _ => 1, fun _ => 1, fun _ => 0⟩
    let wBadCopy : PlonkWitness GoldilocksExt2 1024 :=
      ⟨fun i => if i = 0 then 1 else 0, fun _ => 0, fun _ => 0⟩
    PlonkSat C wSat ∧
      (¬ PlonkGateSat C wBadGate ∧ PlonkCopySat C wBadGate) ∧
      (PlonkGateSat C wBadCopy ∧ ¬ PlonkCopySat C wBadCopy) := by
  refine ⟨⟨fun _ => by dsimp only [cyclicMulPlonkCircuit]; ring,
      fun ⟨r, _⟩ => by fin_cases r <;> rfl⟩,
    ⟨fun h => ?_, fun ⟨r, _⟩ => by fin_cases r <;> rfl⟩,
    ⟨fun _ => by dsimp only [cyclicMulPlonkCircuit]; ring, fun h => ?_⟩⟩
  · have hg := h 0
    simp only [cyclicMulPlonkCircuit, zero_mul, one_mul, mul_zero, add_zero, zero_add] at hg
    exact one_ne_zero hg
  · have hc := h (0, 0)
    simp only [cyclicMulPlonkCircuit, cyclicCopyPerm, Equiv.coe_fn_mk, wireVal, ↓reduceIte] at hc
    exact zero_ne_one hc

-- Honest completeness witness for `cyclicMulPlonkCircuit GoldilocksExt2 1024`.
private example (w : PlonkWitness GoldilocksExt2 1024)
    (hgate : PlonkGateSat (cyclicMulPlonkCircuit GoldilocksExt2 1024) w)
    (hcopy : PlonkCopySat (cyclicMulPlonkCircuit GoldilocksExt2 1024) w)
    (β γ α : GoldilocksExt2)
    (hden : ∀ p : Fin 3 × Fin 1024,
      wireVal w p + β * tag goldilocksCosetK (goldilocksExt2TwoAdicRoot 10)
        ((cyclicMulPlonkCircuit GoldilocksExt2 1024).σ p) + γ ≠ 0) :
    let C := cyclicMulPlonkCircuit GoldilocksExt2 1024
    let ω := goldilocksExt2TwoAdicRoot 10
    let a := subgroupInterp 1024 ω w.a
    let b := subgroupInterp 1024 ω w.b
    let c := subgroupInterp 1024 ω w.c
    let Z := plonkGrandProd goldilocksCosetK ω C.σ w β γ
    (Polynomial.X ^ 1024 - 1) ∣ plonkAggPoly C goldilocksCosetK ω a b c Z β γ α ∧
      plonkQuotPoly C goldilocksCosetK ω a b c Z β γ α * (Polynomial.X ^ 1024 - 1) =
        plonkAggPoly C goldilocksCosetK ω a b c Z β γ α ∧
      (plonkQuotPoly C goldilocksCosetK ω a b c Z β γ α).natDegree ≤ 3 * 1024 - 1 :=
  plonkPIOP_complete (cyclicMulPlonkCircuit GoldilocksExt2 1024) goldilocksCosetK
    (goldilocksExt2_twoAdicRoot_isPrimitiveRoot (by decide)) w hgate hcopy β γ α hden

end Cslib.Crypto.Protocols.Plonk
