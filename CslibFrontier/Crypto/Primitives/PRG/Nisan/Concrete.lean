/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Primitives.PRG.Game
public import CslibFrontier.Crypto.Primitives.PRG.Nisan
public import CslibFrontier.Crypto.Primitives.PRG.Nisan.Bits

import CslibFrontier.Crypto.Primitives.PRG.Deterministic

/-!
# Concrete security bounds and tightness attacks for Nisan's generator

This module lifts the read-once branching-program fooling theorems of
`CslibFrontier/Crypto/Primitives/PRG/Nisan.lean` and
`CslibFrontier/Crypto/Primitives/PRG/Nisan/Bits.lean` into
`Cslib.Crypto.Game.IndistinguishableWithin` and proves two concrete sharpness attacks showing the
necessity of both the block-length regime and the space/width bound ([Nisan1992], [HatamiHoza2024]):

* **Concrete `Game.IndistinguishableWithin` fooling bounds**:
  * `nisanGenerator_indistinguishableWithin`: abstract `Nisan.generator h k` against width-`w`
    read-once branching programs (`IsReadOnceTest w`) with error `(2 ^ k - 1) * w / (2 √|X|)`.
  * `bitGenerator_indistinguishableWithin`: `Nisan.bitGenerator (n m) (k m)` against width-`w`
    read-once branching programs on bit strings of length `2 ^ (k m) * (n m)`.
  * `bitGenerator_exp_indistinguishableWithin`: exponential `2 ^ (-d)` concrete error bound for
    `bitGenerator (2 * (k d + a d + d)) (k d)` against all widths `w ≤ 2 ^ a d`.
* **Width-`2` (`1`-bit memory) read-once parity attack for `n = 1`**: for block length `n = 1`
  and every hash depth `k ≥ 2`, `firstFourParityAdv` is computed by a 2-state read-once branching
  program (`IsReadOnceTest 2`) and breaks `bitGenerator 1 k` with exact advantage `1 / 4`
  (`advantage_bitGenerator_one_firstFourParity`,
  `not_bitGenerator_one_indistinguishableWithin_two`).
* **Expanding-regime support-avoidance break**: whenever `n + k * (3 * n - 1) < 2 ^ k * n` (e.g.,
  `n = 1` and `k ≥ 3`), `bitGeneratorSupportTest` achieves advantage at least
  `1 - 2 ^ (n + k * (3 * n - 1)) / 2 ^ (2 ^ k * n)`
  (`one_sub_div_le_advantage_bitGenerator_support`) and refutes
  `Game.IndistinguishableWithin` for any class `Within` admitting it
  (`not_bitGenerator_indistinguishableWithin_unbounded`), proving space restriction is essential.

## Scope

* Unlike abstract TM transition-only predicates (`#5285`, `#11120`), `IsReadOnceTest w` directly
  restricts the distinguisher to non-uniform read-once branching programs of width `w`.

## Main definitions

* `Cslib.Crypto.PRG.Nisan.firstFourParityProgram`,
  `Cslib.Crypto.PRG.Nisan.firstFourParityAdv`: 2-state (`1`-bit memory) read-once parity
  distinguisher over the first `4` bits.
* `Cslib.Crypto.PRG.Nisan.bitGeneratorSupportTest`: unrestricted range-membership distinguisher for
  `bitGenerator n k`.

## Main results

* `Cslib.Crypto.PRG.Nisan.nisanGenerator_indistinguishableWithin`,
  `Cslib.Crypto.PRG.Nisan.bitGenerator_indistinguishableWithin`,
  `Cslib.Crypto.PRG.Nisan.bitGenerator_exp_indistinguishableWithin`: concrete
  `Game.IndistinguishableWithin` width-bounded fooling theorems.
* `Cslib.Crypto.PRG.Nisan.advantage_bitGenerator_one_firstFourParity`,
  `Cslib.Crypto.PRG.Nisan.not_bitGenerator_one_indistinguishableWithin_two`: exact `1 / 4`
  width-`2` parity break on `bitGenerator 1 k` for all `k ≥ 2`.
* `Cslib.Crypto.PRG.Nisan.one_sub_div_le_advantage_bitGenerator_support`,
  `Cslib.Crypto.PRG.Nisan.not_bitGenerator_indistinguishableWithin_unbounded`: support-avoidance
  lower bound and refutation when `bitGenerator n k` stretches seeds.

## References

* [N. Nisan, *Pseudorandom generators for space-bounded computation*][Nisan1992].
* [P. Hatami, W. Hoza, *Paradigms for Unconditional Pseudorandom Generators*][HatamiHoza2024],
  Theorem 3.8.
-/

public section

namespace Cslib.Crypto.PRG.Nisan

open Cslib.BitString Cslib.BranchingPrograms Cslib.Crypto Cslib.Probability Finset
open scoped Matrix NNReal

/-! ### Concrete `Game.IndistinguishableWithin` width-bounded fooling -/

/-- Concrete width-bounded `Game.IndistinguishableWithin` bound for `Nisan.generator h k`:
width-`w` read-once branching programs (`IsReadOnceTest w`) achieve distinguishing advantage at most
`(2 ^ k - 1) * w / (2 * √|X|)`. -/
theorem nisanGenerator_indistinguishableWithin {ι X : Type*} [Fintype ι] [Nonempty ι]
    [Fintype X] [Nonempty X] [DecidableEq X] {h : ι → X → X}
    (hh : IsPairwiseIndependentHash h) (k : ℕ) :
    Game.IndistinguishableWithin
      (fun (A : PRG.Adversary (Fin (2 ^ k) → X)) (_ : ℕ) => (generator h k).realExperiment A)
      (fun (A : PRG.Adversary (Fin (2 ^ k) → X)) (_ : ℕ) => Generator.idealExperiment A)
      (fun _ (w : ℕ) A => IsReadOnceTest w A)
      (fun _ w => (2 ^ k - 1) * w / (2 * NNReal.sqrt (Fintype.card X))) := by
  intro _ w A hA
  rw [← NNReal.coe_le_coe, ← Generator.advantage_eq_game]
  exact secure_generator hh k w A hA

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

/-- A 2-state (`1`-bit memory) read-once branching program on `BitString L` that tracks the parity
of the first `4` input bits and accepts iff that parity is `false`. -/
def firstFourParityProgram (L : ℕ) : ReadOnceProgram L (Fin 2) Bool where
  start := 0
  step i s b := if (i : ℕ) < 4 then (if b then ⟨1 - s.val, by omega⟩ else s) else s
  accept s := decide (s.val = 0)

/-- The adversary running `firstFourParityProgram L`. -/
noncomputable def firstFourParityAdv (L : ℕ) : PRG.Adversary (BitString L) :=
  fun y => PMF.pure ((firstFourParityProgram L).eval y)

/-- `firstFourParityAdv L` is computed by a width-`2` read-once branching program. -/
theorem isReadOnceTest_firstFourParityAdv (L : ℕ) : IsReadOnceTest 2 (firstFourParityAdv L) :=
  ⟨firstFourParityProgram L, rfl⟩

private theorem eval_firstFourParityProgram {L : ℕ} (hL : 4 ≤ L) (y : BitString L) :
    (firstFourParityProgram L).eval y =
      !(xor (xor (y ⟨0, by omega⟩) (y ⟨1, by omega⟩))
        (xor (y ⟨2, by omega⟩) (y ⟨3, by omega⟩))) := by
  have htail : ∀ k s, 4 ≤ k → (firstFourParityProgram L).runFrom y k s = s := by
    intro k
    induction h : L - k generalizing k with
    | zero => intro s _; exact (firstFourParityProgram L).runFrom_of_le y (by omega) s
    | succ d ih =>
      intro s hk
      rw [(firstFourParityProgram L).runFrom_step y (by omega) s]
      have hs : (firstFourParityProgram L).step ⟨k, by omega⟩ s (y ⟨k, by omega⟩) = s := by
        simp only [firstFourParityProgram, show ¬ k < 4 by omega, ↓reduceIte]
      rw [hs]
      exact ih (k + 1) (by omega) s (by omega)
  rw [ReadOnceProgram.eval, ← (firstFourParityProgram L).runFrom_zero y]
  rw [(firstFourParityProgram L).runFrom_step y (by omega),
    (firstFourParityProgram L).runFrom_step y (by omega),
    (firstFourParityProgram L).runFrom_step y (by omega),
    (firstFourParityProgram L).runFrom_step y (by omega),
    htail 4 _ le_rfl]
  simp only [firstFourParityProgram, Fin.val_zero, show (0 : ℕ) < 4 by omega,
    show (1 : ℕ) < 4 by omega, show (2 : ℕ) < 4 by omega, show (3 : ℕ) < 4 by omega, ↓reduceIte]
  cases y ⟨0, by omega⟩ <;> cases y ⟨1, by omega⟩ <;>
    cases y ⟨2, by omega⟩ <;> cases y ⟨3, by omega⟩ <;> rfl

private theorem card_ideal_firstFourParity {L : ℕ} (hL : 4 ≤ L) :
    (#{y : BitString L | (firstFourParityProgram L).eval y = true} : ℝ) / 2 ^ L = 1 / 2 := by
  classical
  let e : BitString L ≃ BitString L :=
    { toFun := fun y => Function.update y ⟨0, by omega⟩ (!y ⟨0, by omega⟩)
      invFun := fun y => Function.update y ⟨0, by omega⟩ (!y ⟨0, by omega⟩)
      left_inv := fun y => by ext i; by_cases hi : i = ⟨0, by omega⟩ <;> simp [hi]
      right_inv := fun y => by ext i; by_cases hi : i = ⟨0, by omega⟩ <;> simp [hi] }
  have hflip : ∀ y : BitString L,
      (firstFourParityProgram L).eval (e y) = !((firstFourParityProgram L).eval y) := fun y => by
    simp only [eval_firstFourParityProgram hL, e, Equiv.coe_fn_mk, Function.update_apply,
      Fin.ext_iff]
    cases y ⟨0, by omega⟩ <;> cases y ⟨1, by omega⟩ <;>
      cases y ⟨2, by omega⟩ <;> cases y ⟨3, by omega⟩ <;> rfl
  have hcard : #{y : BitString L | (firstFourParityProgram L).eval y = true} =
      #{y : BitString L | (firstFourParityProgram L).eval y = false} := by
    refine Finset.card_bij (fun y _ => e y) ?_ (fun _ _ _ _ h => e.injective h) ?_
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      simp [hflip, hy]
    · intro y hy
      refine ⟨e y, ?_, e.apply_symm_apply y⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      have he : e (e y) = y := e.left_inv y
      have hfe := congrArg Bool.not (hflip (e y))
      rw [he, hy] at hfe
      cases hval : (firstFourParityProgram L).eval (e y) <;> simp_all
  have hsum : #{y : BitString L | (firstFourParityProgram L).eval y = true} +
      #{y : BitString L | (firstFourParityProgram L).eval y = false} = 2 ^ L := by
    have hs := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (BitString L)))
      (p := fun y => (firstFourParityProgram L).eval y = true)
    simpa [BitString, Fintype.card_fun, Bool.not_eq_true] using hs
  have h2t : 2 * (#{y : BitString L | (firstFourParityProgram L).eval y = true} : ℝ) = 2 ^ L := by
    exact_mod_cast (show 2 * #{y : BitString L | (firstFourParityProgram L).eval y = true} = 2 ^ L
      by omega)
  have hpos : (2 : ℝ) ^ L ≠ 0 := by positivity
  field_simp
  linarith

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

private abbrev Seed5 := Bool × Bool × Bool × Bool × Bool

private def evalSeed5 (c : Seed5) : Bool :=
  let (x, a1, v1, a2, v2) := c
  let h1 : Bool → Bool := fun u => xor (a1 && u) v1
  let h2 : Bool → Bool := fun u => xor (a2 && u) v2
  let b0 := x
  let b1 := h2 x
  let b2 := h1 x
  let b3 := h2 (h1 x)
  !(xor (xor b0 b1) (xor b2 b3))

private theorem card_evalSeed5_true :
    #{c : Seed5 | evalSeed5 c = true} = 24 := by
  decide

private theorem toeplitzHash_one (p : (Fin 1 → Bool) × (Fin 1 → Bool)) (x : Fin 1 → Bool) :
    toeplitzHash p x 0 = xor (p.1 0 && x 0) (p.2 0) := by
  change (Matrix.toeplitz p.1 *ᵥ x + p.2) 0 = _
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Finset.univ_unique,
    Finset.sum_singleton, Matrix.toeplitz_apply, Fin.val_zero, tsub_zero, Bool.add_eq_xor,
    Bool.mul_eq_and, Fin.eq_zero]

private theorem blocks_two_eval_one (x : Fin 1 → Bool)
    (hs : Fin 2 → (Fin 1 → Bool) × (Fin 1 → Bool)) :
    (!(xor
      (xor ((blocks toeplitzHash 2 x hs ⟨0, by decide⟩) 0)
        ((blocks toeplitzHash 2 x hs ⟨1, by decide⟩) 0))
      (xor ((blocks toeplitzHash 2 x hs ⟨2, by decide⟩) 0)
        ((blocks toeplitzHash 2 x hs ⟨3, by decide⟩) 0)))) =
      evalSeed5 (x 0, (hs 0).1 0, (hs 0).2 0, (hs 1).1 0, (hs 1).2 0) := by
  have hb0 : blocks toeplitzHash 2 x hs ⟨0, by decide⟩ = x := by
    rw [blocks_apply_eq_foldl]; rfl
  have hb1 : blocks toeplitzHash 2 x hs ⟨1, by decide⟩ = toeplitzHash (hs 1) x := by
    rw [blocks_apply_eq_foldl]; rfl
  have hb2 : blocks toeplitzHash 2 x hs ⟨2, by decide⟩ = toeplitzHash (hs 0) x := by
    rw [blocks_apply_eq_foldl]; rfl
  have hb3 : blocks toeplitzHash 2 x hs ⟨3, by decide⟩ =
      toeplitzHash (hs 1) (toeplitzHash (hs 0) x) := by
    rw [blocks_apply_eq_foldl]; rfl
  have hfn : toeplitzHash (hs 0) x = fun _ => toeplitzHash (hs 0) x 0 := by
    ext i; rw [Fin.eq_zero i]
  rw [hb0, hb1, hb2, hb3, hfn, toeplitzHash_one, toeplitzHash_one, toeplitzHash_one]
  unfold evalSeed5
  rfl

private def seedSplitEquiv (r : ℕ) :
    BitSeed 1 (r + 2) ≃ (Fin r → (Fin 1 → Bool) × (Fin 1 → Bool)) × Seed5 where
  toFun z :=
    (fun i => z.2 (Fin.castAdd 2 i),
      (z.1 0, (z.2 (Fin.natAdd r 0)).1 0, (z.2 (Fin.natAdd r 0)).2 0,
        (z.2 (Fin.natAdd r 1)).1 0, (z.2 (Fin.natAdd r 1)).2 0))
  invFun p :=
    (fun _ => p.2.1,
      Fin.append p.1 (fun t => match t with
        | ⟨0, _⟩ => (fun _ => p.2.2.1, fun _ => p.2.2.2.1)
        | ⟨1, _⟩ => (fun _ => p.2.2.2.2.1, fun _ => p.2.2.2.2.2)))
  left_inv z := by
    refine Prod.ext (funext fun i => by rw [Fin.eq_zero i]) (funext fun j => ?_)
    refine Fin.addCases (fun i => by simp [Fin.append_left]) (fun t => ?_) j
    dsimp only
    rw [Fin.append_right]
    fin_cases t <;> refine Prod.ext (funext fun u => ?_) (funext fun u => ?_) <;>
      rw [Fin.eq_zero u] <;> simp [Fin.natAdd]
  right_inv p := by
    rcases p with ⟨tail, x, a1, v1, a2, v2⟩
    let g : Fin 2 → (Fin 1 → Bool) × (Fin 1 → Bool) := fun
      | ⟨0, _⟩ => (fun _ => a1, fun _ => v1)
      | ⟨1, _⟩ => (fun _ => a2, fun _ => v2)
    have h0 : Fin.append tail g (Fin.natAdd r 0) = (fun _ => a1, fun _ => v1) := by
      rw [Fin.append_right]
    have h1 : Fin.append tail g (Fin.natAdd r 1) = (fun _ => a2, fun _ => v2) := by
      rw [Fin.append_right]
    refine Prod.ext (funext fun i => by simp [Fin.append_left]) ?_
    refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)))
    · exact congrArg (fun q : (Fin 1 → Bool) × (Fin 1 → Bool) => q.1 0) h0
    · exact congrArg (fun q : (Fin 1 → Bool) × (Fin 1 → Bool) => q.2 0) h0
    · exact congrArg (fun q : (Fin 1 → Bool) × (Fin 1 → Bool) => q.1 0) h1
    · exact congrArg (fun q : (Fin 1 → Bool) × (Fin 1 → Bool) => q.2 0) h1

private theorem bitGenerator_one_lt_four (r : ℕ) (z : BitSeed 1 (r + 2)) {j : ℕ} (hj : j < 4) :
    bitGenerator 1 (r + 2) z ⟨j, lt_of_lt_of_le hj (by
      have := Nat.pow_le_pow_right (show 1 ≤ 2 by omega) (show 2 ≤ r + 2 by omega)
      simpa using this)⟩ =
      blocks toeplitzHash 2 z.1 (fun t => z.2 (Fin.natAdd r t)) ⟨j, hj⟩ 0 := by
  have hjpow : j < 2 ^ (r + 2) := lt_of_lt_of_le hj (by
    have := Nat.pow_le_pow_right (show 1 ≤ 2 by omega) (show 2 ≤ r + 2 by omega)
    simpa using this)
  simp only [bitGenerator_apply, blocksEquiv_symm_apply]
  have hsymm : finProdFinEquiv.symm (⟨j, by simpa using hjpow⟩ : Fin (2 ^ (r + 2) * 1)) =
      (⟨j, hjpow⟩, 0) := by
    apply finProdFinEquiv.injective
    simp [finProdFinEquiv]
  rw [hsymm]
  exact congrFun (blocks_lt_four toeplitzHash r z.1 z.2 hj) 0

/-- **Exact `1 / 4` width-`2` read-once parity break on `bitGenerator 1 k` (`k ≥ 2`)**: for every
hash depth `k ≥ 2`, the 2-state read-once branching program `firstFourParityAdv` achieves exact
distinguishing advantage `1 / 4`. -/
theorem advantage_bitGenerator_one_firstFourParity {k : ℕ} (hk : 2 ≤ k) :
    (bitGenerator 1 k).advantage (firstFourParityAdv (2 ^ k * 1)) = 1 / 4 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hL : 4 ≤ 2 ^ (r + 2) * 1 := by
    have := Nat.pow_le_pow_right (show 1 ≤ 2 by omega) (show 2 ≤ r + 2 by omega)
    simpa using this
  unfold firstFourParityAdv
  rw [Generator.advantage, Generator.toReal_realExperiment_pure,
    Generator.toReal_idealExperiment_pure]
  have hideal : (Finset.dens {y : BitString (2 ^ (r + 2) * 1) |
      (firstFourParityProgram (2 ^ (r + 2) * 1)).eval y = true} : ℝ) = 1 / 2 := by
    rw [Finset.dens_eq_card_div_card]
    simpa [BitString, Fintype.card_fun] using card_ideal_firstFourParity hL
  have hreal_pred : ∀ z : BitSeed 1 (r + 2),
      (firstFourParityProgram (2 ^ (r + 2) * 1)).eval (bitGenerator 1 (r + 2) z) =
        evalSeed5 (seedSplitEquiv r z).2 := fun z => by
    rw [eval_firstFourParityProgram hL,
      bitGenerator_one_lt_four r z (by decide), bitGenerator_one_lt_four r z (by decide),
      bitGenerator_one_lt_four r z (by decide), bitGenerator_one_lt_four r z (by decide)]
    exact blocks_two_eval_one z.1 (fun t => z.2 (Fin.natAdd r t))
  have hreal_card : #{z : BitSeed 1 (r + 2) |
      (firstFourParityProgram (2 ^ (r + 2) * 1)).eval (bitGenerator 1 (r + 2) z) = true} =
      2 ^ (2 * r) * 24 := by
    have hfilt : #{z : BitSeed 1 (r + 2) |
        (firstFourParityProgram (2 ^ (r + 2) * 1)).eval (bitGenerator 1 (r + 2) z) = true} =
        #{p : (Fin r → (Fin 1 → Bool) × (Fin 1 → Bool)) × Seed5 | evalSeed5 p.2 = true} := by
      refine Finset.card_bij (fun z _ => seedSplitEquiv r z) ?_
        (fun _ _ _ _ h => (seedSplitEquiv r).injective h) ?_
      · intro z hz
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hreal_pred] at hz ⊢
        exact hz
      · intro p hp
        refine ⟨(seedSplitEquiv r).symm p, ?_, (seedSplitEquiv r).apply_symm_apply p⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hreal_pred,
          Equiv.apply_symm_apply] at hp ⊢
        exact hp
    have hfilt2 :
        ({p : (Fin r → (Fin 1 → Bool) × (Fin 1 → Bool)) × Seed5 | evalSeed5 p.2 = true} :
          Finset _) = Finset.univ ×ˢ ({c : Seed5 | evalSeed5 c = true} : Finset Seed5) := by
      ext p
      simp
    rw [hfilt, hfilt2, Finset.card_product, Finset.card_univ]
    simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin,
      card_evalSeed5_true]
    rw [show (2 ^ 1 * 2 ^ 1 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
  have hseed_card : Fintype.card (BitSeed 1 (r + 2)) = 2 ^ (2 * r) * 32 := by
    rw [card_bitSeed]
    ring
  have hreal : (Finset.dens {z : BitSeed 1 (r + 2) |
      (firstFourParityProgram (2 ^ (r + 2) * 1)).eval (bitGenerator 1 (r + 2) z) = true} : ℝ) =
      3 / 4 := by
    rw [Finset.dens_eq_card_div_card]
    simp only [NNRat.cast_div, NNRat.cast_natCast, hreal_card, hseed_card]
    push_cast
    have hp : (2 : ℝ) ^ (2 * r) ≠ 0 := by positivity
    field_simp
    ring
  rw [hreal, hideal]
  norm_num

/-- **Width-`2` read-once refutation for `bitGenerator 1 k` (`k ≥ 2`)**: when the block length is
`1`, Nisan's generator does not achieve `Game.IndistinguishableWithin` below `1 / 4` even against
`1`-bit-memory (`IsReadOnceTest 2`) distinguishers. -/
theorem not_bitGenerator_one_indistinguishableWithin_two (k : ℕ → ℕ) {d : ℕ} (hk : 2 ≤ k d)
    {ε : ℕ → ℕ → ℝ≥0} (hε : (ε d 2 : ℝ) < 1 / 4) :
    ¬ Game.IndistinguishableWithin
      (fun (A : ∀ m, PRG.Adversary (BitString (2 ^ k m * 1))) m =>
        (bitGenerator 1 (k m)).realExperiment (A m))
      (fun (A : ∀ m, PRG.Adversary (BitString (2 ^ k m * 1))) m =>
        Generator.idealExperiment (A m))
      (fun m (w : ℕ) A => IsReadOnceTest w (A m)) ε := by
  intro hsec
  let A : ∀ m, PRG.Adversary (BitString (2 ^ k m * 1)) := fun m => firstFourParityAdv (2 ^ k m * 1)
  have hle := hsec d 2 A (isReadOnceTest_firstFourParityAdv (2 ^ k d * 1))
  rw [← NNReal.coe_le_coe, ← Generator.advantage_eq_game] at hle
  rw [advantage_bitGenerator_one_firstFourParity hk] at hle
  exact absurd hle (not_le_of_gt hε)

/-! ### Expanding-regime support-avoidance attack -/

/-- Unrestricted range-membership distinguisher for `bitGenerator n k`. -/
noncomputable def bitGeneratorSupportTest (n k : ℕ) : PRG.Adversary (BitString (2 ^ k * n)) :=
  fun y => PMF.pure (decide (∃ z : BitSeed n k, bitGenerator n k z = y))

/-- **Pigeonhole support-avoidance lower bound**: for any `(n, k)`, `bitGeneratorSupportTest n k`
achieves distinguishing advantage at least `1 - 2 ^ (n + k * (3 * n - 1)) / 2 ^ (2 ^ k * n)`. -/
theorem one_sub_div_le_advantage_bitGenerator_support (n k : ℕ) :
    1 - (2 : ℝ) ^ (n + k * (3 * n - 1)) / 2 ^ (2 ^ k * n) ≤
      (bitGenerator n k).advantage (bitGeneratorSupportTest n k) := by
  classical
  unfold bitGeneratorSupportTest
  rw [Generator.advantage, Generator.toReal_realExperiment_pure,
    Generator.toReal_idealExperiment_pure]
  have hreal : (Finset.dens {z : BitSeed n k |
      decide (∃ z' : BitSeed n k, bitGenerator n k z' = bitGenerator n k z) = true} : ℝ) = 1 := by
    have hall : ({z : BitSeed n k |
        decide (∃ z' : BitSeed n k, bitGenerator n k z' = bitGenerator n k z) = true} :
        Finset (BitSeed n k)) = Finset.univ := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_univ, decide_eq_true_eq, true_and, iff_true]
      exact ⟨z, rfl⟩
    rw [hall, Finset.dens_univ]
    norm_num
  have himage : ({y : BitString (2 ^ k * n) |
      decide (∃ z : BitSeed n k, bitGenerator n k z = y) = true} :
      Finset (BitString (2 ^ k * n))) =
      Finset.univ.image (fun z : BitSeed n k => bitGenerator n k z) := by
    ext y
    simp
  have hcard : #{y : BitString (2 ^ k * n) |
      decide (∃ z : BitSeed n k, bitGenerator n k z = y) = true} ≤
      2 ^ (n + k * (3 * n - 1)) := by
    rw [himage]
    exact Finset.card_image_le.trans_eq (by rw [Finset.card_univ, card_bitSeed])
  have hideal : (Finset.dens {y : BitString (2 ^ k * n) |
      decide (∃ z : BitSeed n k, bitGenerator n k z = y) = true} : ℝ) ≤
      (2 : ℝ) ^ (n + k * (3 * n - 1)) / 2 ^ (2 ^ k * n) := by
    rw [Finset.dens_eq_card_div_card]
    simp only [NNRat.cast_div, NNRat.cast_natCast, BitString, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_bool]
    push_cast
    exact div_le_div_of_nonneg_right (mod_cast hcard) (pow_nonneg (by norm_num) _)
  rw [hreal]
  exact (sub_le_sub_left hideal 1).trans (le_abs_self _)

/-- **Support-avoidance refutation for stretching `bitGenerator n k`**: for any adversary class
`Within` admitting `bitGeneratorSupportTest` at `(m, r)`, `bitGenerator` is not
`Game.IndistinguishableWithin`-secure below
`1 - 2 ^ (n m + k m * (3 * n m - 1)) / 2 ^ (2 ^ k m * n m)` (e.g., at most `1 / 2` whenever
`n m + k m * (3 * n m - 1) < 2 ^ k m * n m`). -/
theorem not_bitGenerator_indistinguishableWithin_unbounded {Resource : Type*} (n k : ℕ → ℕ)
    (Within : ℕ → Resource → (∀ j, PRG.Adversary (BitString (2 ^ k j * n j))) → Prop)
    {m : ℕ} {r : Resource} {ε : ℕ → Resource → ℝ≥0}
    (hw : Within m r (fun j => bitGeneratorSupportTest (n j) (k j)))
    (hε : (ε m r : ℝ) < 1 - (2 : ℝ) ^ (n m + k m * (3 * n m - 1)) / 2 ^ (2 ^ k m * n m)) :
    ¬ Game.IndistinguishableWithin
      (fun (A : ∀ j, PRG.Adversary (BitString (2 ^ k j * n j))) j =>
        (bitGenerator (n j) (k j)).realExperiment (A j))
      (fun (A : ∀ j, PRG.Adversary (BitString (2 ^ k j * n j))) j =>
        Generator.idealExperiment (A j))
      Within ε := by
  intro hsec
  let A : ∀ j, PRG.Adversary (BitString (2 ^ k j * n j)) :=
    fun j => bitGeneratorSupportTest (n j) (k j)
  have hle := hsec m r A hw
  rw [← NNReal.coe_le_coe, ← Generator.advantage_eq_game] at hle
  exact absurd ((one_sub_div_le_advantage_bitGenerator_support (n m) (k m)).trans hle)
    (not_le_of_gt hε)

end Cslib.Crypto.PRG.Nisan
