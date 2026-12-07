/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Primitives.PRG.Nisan.Bits
public import CslibFrontier.Foundations.Data.BitString.Parity

import CslibFrontier.Crypto.Primitives.PRG.Deterministic
import CslibFrontier.Crypto.Primitives.PRG.Game
import CslibFrontier.Crypto.Primitives.PRG.ReadOnceBias

/-!
# Concrete security bounds and tightness attacks for Nisan's generator

This module lifts the read-once branching-program fooling theorems of
`CslibFrontier/Crypto/Primitives/PRG/Nisan/Bits.lean` into
`Cslib.Crypto.Game.IndistinguishableWithin` and pairs them with a width-`2` parity sharpness
attack showing the necessity of the block-length regime ([Nisan1992], [HatamiHoza2024]):

* **Concrete `Game.IndistinguishableWithin` fooling bounds**:
  * `bitGenerator_indistinguishableWithin`: `Nisan.bitGenerator (n m) (k m)` against width-`w`
    read-once branching programs on bit strings of length `2 ^ (k m) * (n m)`.
  * `bitGenerator_exp_indistinguishableWithin`: exponential `2 ^ (-d)` concrete error bound for
    `bitGenerator (2 * (k d + a d + d)) (k d)` against all widths `w ≤ 2 ^ a d`.
* **Width-`2` (`1`-bit memory) read-once parity attack for `n = 1`**: for block length `n = 1`
  and every hash depth `k ≥ 2`, `firstFourParityAdv` is computed by a 2-state read-once branching
  program (`IsReadOnceTest 2`, via `isReadOnceTest_parityOn`) and distinguishes `bitGenerator 1 k`
  from uniform with exact advantage `1 / 4` (`advantage_bitGenerator_one_firstFourParity`).
  Together with `Cslib.Crypto.Game.IndistinguishableWithin.not_of_lt`, this refutes width-`2`
  security below `1 / 4`; likewise, upstream `Cslib.Crypto.PRG.Generator.rangeAdversary` and
  `Cslib.Crypto.PRG.Generator.one_sub_card_div_le_advantage_rangeAdversary` yield the expanding
  support-avoidance refutation whenever `n + k * (3 * n - 1) < 2 ^ k * n`.

## Scope

* Unlike abstract TM transition-only predicates (`#5285`, `#11120`), `IsReadOnceTest w` directly
  restricts the distinguisher to non-uniform read-once branching programs of width `w`.

## Main definitions

* `Cslib.Crypto.PRG.Nisan.firstFourParityAdv`: 2-state (`1`-bit memory) read-once parity
  distinguisher over the first `4` bits.

## Main results

* `Cslib.Crypto.PRG.Nisan.bitGenerator_indistinguishableWithin`,
  `Cslib.Crypto.PRG.Nisan.bitGenerator_exp_indistinguishableWithin`: concrete
  `Game.IndistinguishableWithin` width-bounded fooling theorems.
* `Cslib.Crypto.PRG.Nisan.isReadOnceTest_firstFourParityAdv`,
  `Cslib.Crypto.PRG.Nisan.advantage_bitGenerator_one_firstFourParity`: exact `1 / 4`
  width-`2` parity break on `bitGenerator 1 k` for all `k ≥ 2`.

## References

* [N. Nisan, *Pseudorandom generators for space-bounded computation*][Nisan1992].
* [P. Hatami, W. Hoza, *Paradigms for Unconditional Pseudorandom Generators*][HatamiHoza2024],
  Theorem 3.8.
-/

public section

namespace Cslib.Crypto.PRG.Nisan

open Cslib.BitString Cslib.BranchingPrograms Cslib.Crypto Cslib.Probability Finset
open scoped NNReal

/-! ### Concrete `Game.IndistinguishableWithin` width-bounded fooling -/

/-- Concrete width-bounded `Game.IndistinguishableWithin` bound for `Nisan.bitGenerator (n m)
(k m)` against families of width-`w` read-once branching programs. -/
theorem bitGenerator_indistinguishableWithin (n k : ℕ → ℕ) :
    Game.IndistinguishableWithin
      (fun (A : ∀ m, PRG.Adversary (BitString (2 ^ k m * n m))) m =>
        (bitGenerator (n m) (k m)).realExperiment (A m))
      (fun (A : ∀ m, PRG.Adversary (BitString (2 ^ k m * n m))) m =>
        Generator.idealExperiment (A m))
      (fun m (w : ℕ) A => IsReadOnceTest w (A m))
      (fun m w => (2 ^ k m - 1) * w / (2 * NNReal.sqrt (2 ^ n m))) := by
  intro m w A hA
  rw [← NNReal.coe_le_coe, ← Generator.advantage_eq_game]
  exact secure_bitGenerator (n m) (k m) w (A m) hA

/-- Exponentially small `(2 ^ d)⁻¹` concrete error bound for `Nisan.bitGenerator` with block size
`2 * (k d + a d + d)` against read-once branching programs of width `w ≤ 2 ^ a d`. -/
theorem bitGenerator_exp_indistinguishableWithin (k a : ℕ → ℕ) :
    Game.IndistinguishableWithin
      (fun (A : ∀ d, PRG.Adversary (BitString (2 ^ k d * (2 * (k d + a d + d))))) d =>
        (bitGenerator (2 * (k d + a d + d)) (k d)).realExperiment (A d))
      (fun (A : ∀ d, PRG.Adversary (BitString (2 ^ k d * (2 * (k d + a d + d))))) d =>
        Generator.idealExperiment (A d))
      (fun d (w : ℕ) A => w ≤ 2 ^ a d ∧ IsReadOnceTest w (A d))
      (fun d _ => (2 ^ d)⁻¹) := by
  intro d w A ⟨hw, hA⟩
  rw [← NNReal.coe_le_coe, ← Generator.advantage_eq_game]
  exact secure_bitGenerator_of_le (k d) (a d) d w hw (A d) hA

/-! ### Width-`2` (`1`-bit memory) read-once parity attack on `bitGenerator 1 k` (`k ≥ 2`) -/

/-- The width-`2` read-once adversary testing the parity of the first four input bits. -/
@[expose] noncomputable def firstFourParityAdv (L : ℕ) : PRG.Adversary (BitString L) :=
  fun y => PMF.pure (parityOn (Finset.univ.filter fun i : Fin L => (i : ℕ) < 4) y)

/-- Evaluation formula for `firstFourParityAdv`. -/
@[simp] theorem firstFourParityAdv_apply (L : ℕ) (y : BitString L) :
    firstFourParityAdv L y =
      PMF.pure (parityOn (Finset.univ.filter fun i : Fin L => (i : ℕ) < 4) y) :=
  rfl

/-- `firstFourParityAdv L` is computed by a width-`2` read-once branching program. -/
theorem isReadOnceTest_firstFourParityAdv (L : ℕ) : IsReadOnceTest 2 (firstFourParityAdv L) :=
  isReadOnceTest_parityOn le_rfl _

private theorem blocks_lt_four {ι X : Type*} (h : ι → X → X) (r : ℕ) (x : X)
    (hs : Fin (r + 2) → ι) {j : ℕ} (hj : j < 4) :
    blocks h (r + 2) x hs ⟨j, lt_of_lt_of_le hj (by
      have := Nat.pow_le_pow_right (show 1 ≤ 2 by omega) (show 2 ≤ r + 2 by omega)
      simpa using this)⟩ =
      blocks h 2 x (fun t => hs (Fin.natAdd r t)) ⟨j, hj⟩ := by
  induction r with
  | zero =>
    congr 1
    funext t
    exact congrArg hs (Fin.ext (by simp))
  | succ r ih =>
    have hjr : j < 2 ^ (r + 2) := lt_of_lt_of_le hj (by
      have := Nat.pow_le_pow_right (show 1 ≤ 2 by omega) (show 2 ≤ r + 2 by omega)
      simpa using this)
    have hcast : (⟨j, lt_of_lt_of_le hj (by
        have := Nat.pow_le_pow_right (show 1 ≤ 2 by omega) (show 2 ≤ r + 1 + 2 by omega)
        simpa using this)⟩ : Fin (2 ^ (r + 1 + 2))).cast (by rw [pow_succ, mul_two]) =
        Fin.castAdd (2 ^ (r + 2)) ⟨j, hjr⟩ := Fin.ext rfl
    change (Fin.append (blocks h (r + 2) x (Fin.tail hs))
      (blocks h (r + 2) (h (hs 0) x) (Fin.tail hs)) _) = _
    rw [hcast, Fin.append_left, ih (Fin.tail hs)]
    congr 1
    funext t
    exact congrArg hs (Fin.ext (by simp; omega))

private theorem bitGenerator_one_lt_four (r : ℕ) (z : BitSeed 1 (r + 2)) {j : ℕ} (hj : j < 4) :
    bitGenerator 1 (r + 2) z ⟨j, lt_of_lt_of_le hj (by
      have := Nat.pow_le_pow_right (show 1 ≤ 2 by omega) (show 2 ≤ r + 2 by omega)
      simpa using this)⟩ =
      bitGenerator 1 2 (z.1, fun t => z.2 (Fin.natAdd r t)) ⟨j, hj⟩ := by
  have hjpow : j < 2 ^ (r + 2) := lt_of_lt_of_le hj (by
    have := Nat.pow_le_pow_right (show 1 ≤ 2 by omega) (show 2 ≤ r + 2 by omega)
    simpa using this)
  simp only [bitGenerator_apply, blocksEquiv_symm_apply]
  have h1 : finProdFinEquiv.symm (⟨j, by simpa using hjpow⟩ : Fin (2 ^ (r + 2) * 1)) =
      (⟨j, hjpow⟩, 0) :=
    finProdFinEquiv.symm_apply_eq.2 (by simp [finProdFinEquiv])
  have h2 : finProdFinEquiv.symm (⟨j, by simpa using hj⟩ : Fin (2 ^ 2 * 1)) = (⟨j, hj⟩, 0) :=
    finProdFinEquiv.symm_apply_eq.2 (by simp [finProdFinEquiv])
  rw [h1, h2]
  exact congrFun (blocks_lt_four toeplitzHash r z.1 z.2 hj) 0

private theorem card_bitSeed_two_parity :
    #{z : BitSeed 1 2 | parityOn (Finset.univ.filter fun i : Fin 4 => (i : ℕ) < 4)
      (bitGenerator 1 2 z) = true} = 8 := by
  decide

private noncomputable def bitSeedSplitEquiv (r : ℕ) :
    BitSeed 1 (r + 2) ≃ (Fin r → (Fin 1 → Bool) × BitString 1) × BitSeed 1 2 where
  toFun z := (((Fin.appendEquiv r 2).symm z.2).1, (z.1, ((Fin.appendEquiv r 2).symm z.2).2))
  invFun p := (p.2.1, Fin.appendEquiv r 2 (p.1, p.2.2))
  left_inv z := Prod.ext rfl ((Fin.appendEquiv r 2).apply_symm_apply z.2)
  right_inv p := by
    rcases p with ⟨tail, x, b2⟩
    dsimp only
    have h : (Fin.appendEquiv r 2).symm (Fin.appendEquiv r 2 (tail, b2)) = (tail, b2) :=
      (Fin.appendEquiv r 2).symm_apply_apply (tail, b2)
    rw [h]

/-- **Exact `1 / 4` width-`2` read-once parity break on `bitGenerator 1 k` (`k ≥ 2`)**: for every
hash depth `k ≥ 2`, the 2-state read-once adversary `firstFourParityAdv` achieves exact
distinguishing advantage `1 / 4`. -/
theorem advantage_bitGenerator_one_firstFourParity {k : ℕ} (hk : 2 ≤ k) :
    (bitGenerator 1 k).advantage (firstFourParityAdv (2 ^ k * 1)) = 1 / 4 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hL : 4 ≤ 2 ^ (r + 2) * 1 := by
    have := Nat.pow_le_pow_right (show 1 ≤ 2 by omega) (show 2 ≤ r + 2 by omega)
    simpa using this
  let S : Finset (Fin (2 ^ (r + 2) * 1)) := Finset.univ.filter fun i => (i : ℕ) < 4
  let S4 : Finset (Fin (2 ^ 2 * 1)) := Finset.univ.filter fun i => (i : ℕ) < 4
  unfold firstFourParityAdv
  rw [Generator.advantage, Generator.toReal_realExperiment_pure,
    Generator.toReal_idealExperiment_pure]
  have hideal : (Finset.dens {y : BitString (2 ^ (r + 2) * 1) | parityOn S y = true} : ℝ) =
      1 / 2 := by
    rw [Cslib.dens_filter_parityOn_eq ⟨⟨0, by omega⟩, by simp [S]⟩ true]
    norm_num
  have hreal_pred : ∀ z : BitSeed 1 (r + 2),
      parityOn S (bitGenerator 1 (r + 2) z) =
        parityOn S4 (bitGenerator 1 2 (bitSeedSplitEquiv r z).2) := fun z => by
    have hbij : Finset.image (Fin.castLE hL) S4 = S := by
      ext i
      simp only [S, S4, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨j, hj, rfl⟩
        exact hj
      · intro hi
        exact ⟨⟨i, hi⟩, hi, rfl⟩
    rw [← hbij, parityOn_eq_sum, Finset.sum_image (fun _ _ _ _ h => Fin.castLE_injective _ h),
      parityOn_eq_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj4 : (j : ℕ) < 4 := by have hj := j.isLt; omega
    have hsnd : (bitSeedSplitEquiv r z).2 = (z.1, fun t => z.2 (Fin.natAdd r t)) := by
      simp [bitSeedSplitEquiv, Fin.appendEquiv]
    rw [hsnd]
    exact bitGenerator_one_lt_four r z hj4
  have hreal_card : #{z : BitSeed 1 (r + 2) | parityOn S (bitGenerator 1 (r + 2) z) = true} =
      2 ^ (2 * r) * 8 := by
    have hfilt : #{z : BitSeed 1 (r + 2) | parityOn S (bitGenerator 1 (r + 2) z) = true} =
        #{p : (Fin r → (Fin 1 → Bool) × BitString 1) × BitSeed 1 2 |
          parityOn S4 (bitGenerator 1 2 p.2) = true} :=
      Finset.card_equiv (bitSeedSplitEquiv r) fun z => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hreal_pred]
    have hprod :
        (Finset.univ.filter fun p : (Fin r → (Fin 1 → Bool) × BitString 1) × BitSeed 1 2 =>
          parityOn S4 (bitGenerator 1 2 p.2) = true) =
          (Finset.univ : Finset (Fin r → (Fin 1 → Bool) × BitString 1)) ×ˢ
            Finset.univ.filter fun z : BitSeed 1 2 => parityOn S4 (bitGenerator 1 2 z) = true := by
      ext p; simp
    have h2 : #{z : BitSeed 1 2 | parityOn S4 (bitGenerator 1 2 z) = true} = 8 :=
      card_bitSeed_two_parity
    rw [hfilt, hprod, Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_prod,
      Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Fintype.card_bool, h2]
    rw [show (2 ^ 1 * 2 ^ 1 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
  have hseed_card : Fintype.card (BitSeed 1 (r + 2)) = 2 ^ (2 * r) * 32 := by
    rw [card_bitSeed]; ring
  have hreal : (Finset.dens {z : BitSeed 1 (r + 2) |
      parityOn S (bitGenerator 1 (r + 2) z) = true} : ℝ) = 1 / 4 := by
    rw [Finset.dens_eq_card_div_card]
    simp only [NNRat.cast_div, NNRat.cast_natCast, hreal_card, hseed_card]
    push_cast
    have hp : (2 : ℝ) ^ (2 * r) ≠ 0 := by positivity
    field_simp
    norm_num
  rw [hreal, hideal]
  norm_num

end Cslib.Crypto.PRG.Nisan
