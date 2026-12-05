/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Primitives.PRG.Circuit
public import CslibFrontier.Crypto.Primitives.PRG.Game
public import CslibFrontier.Crypto.Primitives.PRG.NisanWigderson
public import CslibFrontier.Crypto.Primitives.PRG.NisanWigderson.Circuit
public import CslibFrontier.Crypto.Primitives.PRG.NisanWigderson.Derandomization
public import CslibFrontier.Crypto.Primitives.PRG.NisanWigderson.TableGenerator

import CslibFrontier.Crypto.Primitives.PRG.Deterministic
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.Product

/-!
# Concrete circuit-fooling bounds and attacks for the Nisan–Wigderson generator

This module lifts the Nisan–Wigderson circuit-fooling theorems of
`CslibFrontier/Crypto/Primitives/PRG/NisanWigderson/` into
`Cslib.Crypto.Game.IndistinguishableWithin` and pairs them with concrete non-vacuity attacks
showing why each hypothesis is necessary ([NisanWigderson1994], [AroraBarak09]):

* **Concrete `Game.IndistinguishableWithin` circuit fooling**:
  * `nwGenerator_indistinguishableWithin`: strict circuit-approximation hardness of `f k` up to
    size `SMax k + 1 + m k * (2 ^ a k * (2 * a k + 3) + 1) + 1` fools all De Morgan circuits
    (`IsCircuitTest S`) of size `S ≤ SMax k` with advantage at most `ε k` (handling both a test
    and its 1-gate negation cleanly via `toReal_realExperiment_sub_toReal_idealExperiment_lt`).
  * `nwGenerator_averageCaseHard_indistinguishableWithin`: `IsAverageCaseHard (f k) (s k)` with
    slack `m k < ε k * s k` implies `Game.IndistinguishableWithin` at `S ≤ SMax k`
    (`abs_card_div_sub_card_div_lt`).
  * `tableGenerator_indistinguishableWithin_one_sixth`: lifts `exists_tableGenerator_fools` into
    `Game.IndistinguishableWithin` with error `1 / 6` against `IsCircuitTest (SMax k)`.
* **`0`-gate projection bias break**: `nwWireTest` (cost `0` gates) distinguishes `generator D f`
  from uniform with exact advantage `|dens {x | f x = true} - 1 / 2|` for every design `D` and bit
  `i : Fin m` (`advantage_nwGenerator_nwWireTest`), showing that average-case hardness against
  constant approximators (`0`-gate circuits) is strictly required.
* **`5`-gate block-equality break**: when a design has coincident blocks (`D.block i = D.block j`
  for `i ≠ j`, violating the small-overlap regime `a < n`), the `5`-gate equality circuit
  `nwBlockEqTest` breaks `generator D f` with exact advantage `1 / 2` for every `f`, even balanced
  or exponentially hard ones (`advantage_nwGenerator_nwBlockEqTest_of_block_eq`,
  `not_nwGenerator_indistinguishableWithin_of_block_eq`).
* **Stretching support-avoidance break**: whenever `ℓ < m`, support avoidance
  (`nwSupportTest`) achieves advantage at least `1 - 2 ^ ℓ / 2 ^ m` (`≥ 1 / 2`,
  `one_sub_div_le_advantage_nwSupport`) and refutes `Game.IndistinguishableWithin` for any class
  `Within` admitting it, proving the circuit-size restriction cannot be dropped.

## Scope

* Unlike abstract TM transition-only predicates (`#5285`, `#11120`), `IsCircuitTest S` directly
  restricts distinguishers to non-uniform De Morgan circuits of size at most `S`.

## Main definitions

* `Cslib.Crypto.PRG.NisanWigderson.nwWireTest`: `0`-gate single-bit projection distinguisher.
* `Cslib.Crypto.PRG.NisanWigderson.nwBlockEqTest`: `5`-gate two-coordinate equality circuit.
* `Cslib.Crypto.PRG.NisanWigderson.nwSupportTest`: unrestricted image-membership distinguisher.

## Main results

* `Cslib.Crypto.PRG.NisanWigderson.nwGenerator_indistinguishableWithin`,
  `Cslib.Crypto.PRG.NisanWigderson.nwGenerator_averageCaseHard_indistinguishableWithin`,
  `Cslib.Crypto.PRG.NisanWigderson.tableGenerator_indistinguishableWithin_one_sixth`: concrete
  `Game.IndistinguishableWithin` circuit-fooling bounds.
* `Cslib.Crypto.PRG.NisanWigderson.advantage_nwGenerator_nwWireTest`,
  `Cslib.Crypto.PRG.NisanWigderson.not_nwGenerator_indistinguishableWithin_of_bias`: exact `0`-gate
  bias distinguisher and refutation.
* `Cslib.Crypto.PRG.NisanWigderson.advantage_nwGenerator_nwBlockEqTest_of_block_eq`,
  `Cslib.Crypto.PRG.NisanWigderson.not_nwGenerator_indistinguishableWithin_of_block_eq`:
  exact `5`-gate `1 / 2`-advantage attack when two design blocks coincide.
* `Cslib.Crypto.PRG.NisanWigderson.one_sub_div_le_advantage_nwSupport`,
  `Cslib.Crypto.PRG.NisanWigderson.not_nwGenerator_indistinguishableWithin_unbounded`: stretching
  support-avoidance refutation when `ℓ < m`.

## References

* [N. Nisan, A. Wigderson, *Hardness vs randomness*][NisanWigderson1994].
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09], Chapter 20.
-/

public section

namespace Cslib.Crypto.PRG.NisanWigderson

open Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean Cslib.Crypto Cslib.Probability Finset
open scoped NNReal

/-! ### Concrete `Game.IndistinguishableWithin` circuit fooling -/

/-- **Concrete Nisan–Wigderson circuit fooling**: if `0 < m k` and every De Morgan circuit of
size at most `SMax k + 1 + m k * (2 ^ a k * (2 * a k + 3) + 1) + 1` agrees with `f k` on strictly
fewer than `1 / 2 + ε k / m k` of the inputs, then `generator (D k) (f k)` is
`Game.IndistinguishableWithin` from uniform with error `ε k` against all De Morgan circuits of size
`S ≤ SMax k`. -/
theorem nwGenerator_indistinguishableWithin {ℓ n a m : ℕ → ℕ}
    (D : ∀ k, Design (ℓ k) (n k) (a k) (m k)) (f : ∀ k, BooleanFunction (n k))
    (hm : ∀ k, 0 < m k) (SMax : ℕ → ℕ) (ε : ℕ → ℝ≥0)
    (hf : ∀ k (g : BooleanFunction (n k)),
      complexity interpretation (single g) ≤
          SMax k + 1 + m k * (2 ^ a k * (2 * a k + 3) + 1) + 1 →
        (#{x | g x = f k x} : ℝ) / 2 ^ n k < 1 / 2 + (ε k : ℝ) / m k) :
    Game.IndistinguishableWithin
      (fun (A : ∀ k, PRG.Adversary (BitString (m k))) k =>
        (generator (D k) (f k)).realExperiment (A k))
      (fun (A : ∀ k, PRG.Adversary (BitString (m k))) k =>
        Generator.idealExperiment (A k))
      (fun k (S : ℕ) A => S ≤ SMax k ∧ IsCircuitTest S (A k))
      (fun k _ => ε k) := by
  rintro k S A ⟨hS, test, hcomp, hAeq⟩
  rw [← NNReal.coe_le_coe, ← Generator.advantage_eq_game, hAeq, Generator.advantage]
  have h1 :
      ((generator (D k) (f k)).realExperiment (fun y => PMF.pure (test y)) true).toReal -
        (Generator.idealExperiment (fun y => PMF.pure (test y)) true).toReal < (ε k : ℝ) :=
    toReal_realExperiment_sub_toReal_idealExperiment_lt (D k) (f k) (hm k)
      (fun g hg => hf k g (hg.trans (by omega))) test (hcomp.trans hS)
  have h2 :
      ((generator (D k) (f k)).realExperiment (fun y => PMF.pure (!test y)) true).toReal -
        (Generator.idealExperiment (fun y => PMF.pure (!test y)) true).toReal < (ε k : ℝ) :=
    toReal_realExperiment_sub_toReal_idealExperiment_lt (D k) (f k) (hm k)
      (fun g hg => hf k g (hg.trans (by omega)))
      (fun y => !test y) ((complexity_not_le test).trans (Nat.add_le_add_right (hcomp.trans hS) 1))
  have hnot :
      (Generator.idealExperiment (fun y => PMF.pure (test y)) true).toReal -
        ((generator (D k) (f k)).realExperiment (fun y => PMF.pure (test y)) true).toReal =
      ((generator (D k) (f k)).realExperiment (fun y => PMF.pure (!test y)) true).toReal -
        (Generator.idealExperiment (fun y => PMF.pure (!test y)) true).toReal := by
    have hsplit : ∀ (p : PMF (BitString (m k))),
        ((p.bind fun y => PMF.pure (test y)) true).toReal +
          ((p.bind fun y => PMF.pure (!test y)) true).toReal = 1 := by
      intro p
      have hterm : ∀ (b : Bool) (x : BitString (m k)),
          (p x * (PMF.pure b) true) ≠ ⊤ := fun b x => by
        refine ENNReal.mul_ne_top (PMF.apply_ne_top p x) ?_
        simp only [PMF.pure_apply]
        split_ifs <;> simp
      have hp1 : ((p.bind fun y => PMF.pure (test y)) true).toReal =
          ∑ y : BitString (m k), (p y).toReal * (if test y = true then (1 : ℝ) else 0) := by
        rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum fun x _ => hterm (test x) x]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [ENNReal.toReal_mul, PMF.pure_apply]
        cases test y <;> simp
      have hp2 : ((p.bind fun y => PMF.pure (!test y)) true).toReal =
          ∑ y : BitString (m k), (p y).toReal * (if test y = true then (0 : ℝ) else 1) := by
        rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum fun x _ => hterm (!test x) x]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [ENNReal.toReal_mul, PMF.pure_apply]
        cases test y <;> simp
      rw [hp1, hp2, ← Finset.sum_add_distrib]
      have h1sum : ∑ y : BitString (m k), (p y).toReal = 1 := by
        have := congrArg ENNReal.toReal p.tsum_coe
        rw [tsum_fintype, ENNReal.toReal_sum (fun x _ => PMF.apply_ne_top p x),
          ENNReal.toReal_one] at this
        exact this
      calc ∑ y : BitString (m k), ((p y).toReal * (if test y = true then 1 else 0) +
              (p y).toReal * (if test y = true then 0 else 1))
          = ∑ y : BitString (m k), (p y).toReal := by
            refine Finset.sum_congr rfl fun y _ => by cases test y <;> simp
        _ = 1 := h1sum
    have hr := hsplit ((generator (D k) (f k)).outputDist)
    have hi := hsplit (PMF.uniformOfFintype (BitString (m k)))
    simp only [Generator.realExperiment, Generator.idealExperiment] at hr hi ⊢
    linarith
  exact (abs_sub_lt_iff.2 ⟨h1, by linarith⟩).le

/-- **Concrete Nisan–Wigderson fooling from average-case hardness**: if `f k` is `IsAverageCaseHard`
at size `s k` with `SMax k + 1 + m k * (2 ^ a k * (2 * a k + 3) + 1) + 1 ≤ s k` and slack
`m k < ε k * s k`, then `generator (D k) (f k)` is `Game.IndistinguishableWithin` from uniform
against circuits of size `S ≤ SMax k`. -/
theorem nwGenerator_averageCaseHard_indistinguishableWithin {ℓ n a m s : ℕ → ℕ}
    (D : ∀ k, Design (ℓ k) (n k) (a k) (m k)) (f : ∀ k, BooleanFunction (n k))
    (SMax : ℕ → ℕ) (ε : ℕ → ℝ≥0)
    (hf : ∀ k, IsAverageCaseHard (f k) (s k))
    (hs : ∀ k, SMax k + 1 + m k * (2 ^ a k * (2 * a k + 3) + 1) + 1 ≤ s k)
    (hslack : ∀ k, (m k : ℝ) < (ε k : ℝ) * s k) :
    Game.IndistinguishableWithin
      (fun (A : ∀ k, PRG.Adversary (BitString (m k))) k =>
        (generator (D k) (f k)).realExperiment (A k))
      (fun (A : ∀ k, PRG.Adversary (BitString (m k))) k =>
        Generator.idealExperiment (A k))
      (fun k (S : ℕ) A => S ≤ SMax k ∧ IsCircuitTest S (A k))
      (fun k _ => ε k) := by
  rintro k S A ⟨hS, test, hcomp, hAeq⟩
  rw [← NNReal.coe_le_coe, ← Generator.advantage_eq_game, hAeq, Generator.advantage_pure_eq]
  exact (abs_card_div_sub_card_div_lt (D k) (hf k)
    ((Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right hS 1) _) 1).trans (hs k))
    (hslack k) test hcomp).le

/-- **`tableGenerator` in `Game.IndistinguishableWithin`**: for parameter families `(n, SMax, m)`
and truth-table functions `f` satisfying the circuit lower bound `c * (n k + SMax k + m k + 1) ^ c
< complexity (f k)` (for `c` from `exists_tableGenerator_fools`), `tableGenerator` fools all
`IsCircuitTest S` tests with `S ≤ SMax k` within concrete error `1 / 6`. -/
theorem tableGenerator_indistinguishableWithin_one_sixth :
    ∃ c : ℕ, ∀ (n SMax m : ℕ → ℕ) (f : ∀ k, BooleanFunction (n k)),
      (∀ k, c * (n k + SMax k + m k + 1) ^ c < complexity interpretation (single (f k))) →
      Game.IndistinguishableWithin
        (fun (A : ∀ k, PRG.Adversary (BitString (m k))) k =>
          (Generator.mk (tableGenerator (n k) (SMax k) (m k) (f k))).realExperiment (A k))
        (fun (A : ∀ k, PRG.Adversary (BitString (m k))) k =>
          Generator.idealExperiment (A k))
        (fun k (S : ℕ) A => S ≤ SMax k ∧ IsCircuitTest S (A k))
        (fun _ _ => (1 / 6 : ℝ≥0)) := by
  obtain ⟨c, hc⟩ := exists_tableGenerator_fools
  refine ⟨c, fun n SMax m f hhard => ?_⟩
  rintro k S A ⟨hS, test, hcomp, hAeq⟩
  rw [← NNReal.coe_le_coe, ← Generator.advantage_eq_game, hAeq, Generator.advantage_pure_eq]
  have hcoe : ∀ (g : BitString (tableSeedLength (n k) (SMax k) (m k)) → BitString (m k))
      (z : BitString (tableSeedLength (n k) (SMax k) (m k))),
      (Generator.mk g) z = g z := fun _ _ => rfl
  simp_rw [hcoe]
  have hlt := hc (n k) (SMax k) (m k) (f k) (hhard k) test (hcomp.trans hS)
  have h16 : (1 / 6 : ℝ) ≤ ↑((1 / 6 : ℝ≥0)) := by norm_num
  exact hlt.le.trans h16

/-! ### `0`-gate projection bias break for `generator D f` -/

/-- The `0`-gate projection test returning output coordinate `i`. -/
noncomputable def nwWireTest (m : ℕ) (i : Fin m) : PRG.Adversary (BitString m) :=
  fun y => PMF.pure (y i)

/-- `nwWireTest m i` is computed by a `0`-gate De Morgan circuit. -/
theorem isCircuitTest_nwWireTest (m : ℕ) (i : Fin m) : IsCircuitTest 0 (nwWireTest m i) := by
  refine ⟨fun y => y i, ?_, rfl⟩
  exact (Synthesis.of_mem (s := inputs m) ⟨i, rfl⟩).complexity_le

private theorem involutive_extend_restrict {ℓ n a m : ℕ} (D : Design ℓ n a m) (i : Fin m) :
    Function.Involutive fun p : (Fin ℓ → Bool) × (Fin n → Bool) =>
      (D.extend i p.2 p.1, D.restrict i p.1) := by
  rintro ⟨w, x⟩
  simp

private theorem toReal_realExperiment_nwWireTest {ℓ n a m : ℕ} (D : Design ℓ n a m)
    (f : BooleanFunction n) (i : Fin m) :
    ((generator D f).realExperiment (nwWireTest m i) true).toReal =
      (Finset.dens {x : Fin n → Bool | f x = true} : ℝ) := by
  classical
  have hlaw : ((generator D f).realExperiment (nwWireTest m i)) =
      (PMF.uniformOfFintype (Fin n → Bool)).bind fun x => PMF.pure (f x) := by
    simp only [Generator.realExperiment, Generator.outputDist, nwWireTest, PMF.bind_map,
      Function.comp_def, generator_apply]
    have hperm := (Cslib.Probability.PMF.uniformOfFintype_bind_bind_fst_equiv
      (Function.Involutive.toPerm _ (involutive_extend_restrict D i))
      (fun z => PMF.pure (f (D.restrict i z)))).symm
    have hfst : ∀ (w : Fin ℓ → Bool) (x : Fin n → Bool),
        ((Function.Involutive.toPerm _ (involutive_extend_restrict D i)) (w, x)).1 =
          D.extend i x w := fun _ _ => rfl
    rw [hperm]
    simp only [hfst, Design.restrict_extend]
    exact PMF.bind_const _ _
  let G0 : Generator (Fin n → Bool) Bool := ⟨f⟩
  have hG0 : G0.realExperiment (fun b => PMF.pure b) =
      (PMF.uniformOfFintype (Fin n → Bool)).bind fun x => PMF.pure (f x) := by
    rw [Generator.realExperiment, Generator.outputDist, PMF.bind_map]
    rfl
  rw [hlaw, ← hG0, Generator.toReal_realExperiment_pure]
  rfl

private theorem toReal_idealExperiment_nwWireTest (m : ℕ) (i : Fin m) :
    (Generator.idealExperiment (nwWireTest m i) true).toReal = (1 / 2 : ℝ) := by
  classical
  have hlaw : Generator.idealExperiment (nwWireTest m i) = PMF.uniformOfFintype Bool := by
    unfold nwWireTest
    rw [Generator.idealExperiment, ← PMF.pi_uniformOfFintype]
    change ((PMF.pi fun _ : Fin m => PMF.uniformOfFintype Bool).map fun y => y i) =
      PMF.uniformOfFintype Bool
    exact PMF.pi_map_eval (fun _ : Fin m => PMF.uniformOfFintype Bool) i
  rw [hlaw, PMF.uniformOfFintype_apply, Fintype.card_bool, ENNReal.toReal_inv]
  norm_num

/-- **Exact `0`-gate projection advantage against Nisan–Wigderson**: for every design `D`, Boolean
function `f`, and coordinate `i : Fin m`, the `0`-gate test `nwWireTest m i` achieves distinguishing
advantage `|dens {x | f x = true} - 1 / 2|`. -/
theorem advantage_nwGenerator_nwWireTest {ℓ n a m : ℕ} (D : Design ℓ n a m)
    (f : BooleanFunction n) (i : Fin m) :
    (generator D f).advantage (nwWireTest m i) =
      |(Finset.dens {x : Fin n → Bool | f x = true} : ℝ) - 1 / 2| := by
  rw [Generator.advantage, toReal_realExperiment_nwWireTest D f i,
    toReal_idealExperiment_nwWireTest m i]

/-- **Sharp `0`-gate bias break**: if `|(dens {x | f x = true} : ℝ) - 1 / 2|` exceeds `ε`, then
`generator D f` is not `Game.IndistinguishableWithin`-secure even against `IsCircuitTest 0`
(`0`-gate circuits). -/
theorem not_nwGenerator_indistinguishableWithin_of_bias {ℓ n a m : ℕ → ℕ}
    (D : ∀ k, Design (ℓ k) (n k) (a k) (m k)) (f : ∀ k, BooleanFunction (n k))
    {k : ℕ} (i : Fin (m k)) {ε : ℕ → ℕ → ℝ≥0}
    (hε : (ε k 0 : ℝ) < |(Finset.dens {x : Fin (n k) → Bool | f k x = true} : ℝ) - 1 / 2|) :
    ¬ Game.IndistinguishableWithin
      (fun (A : ∀ j, PRG.Adversary (BitString (m j))) j =>
        (generator (D j) (f j)).realExperiment (A j))
      (fun (A : ∀ j, PRG.Adversary (BitString (m j))) j =>
        Generator.idealExperiment (A j))
      (fun j (S : ℕ) A => IsCircuitTest S (A j)) ε := by
  intro hsec
  let A : ∀ j, PRG.Adversary (BitString (m j)) := fun j =>
    if h : 0 < m j then nwWireTest (m j) ⟨0, h⟩ else fun _ => PMF.pure false
  have hi : 0 < m k := i.pos
  have hAi : IsCircuitTest 0 (A k) := by
    simp only [A, hi, ↓reduceDIte]
    exact isCircuitTest_nwWireTest (m k) ⟨0, hi⟩
  have hle := hsec k 0 A hAi
  rw [← NNReal.coe_le_coe, ← Generator.advantage_eq_game] at hle
  have hadv : (generator (D k) (f k)).advantage (A k) =
      |(Finset.dens {x : Fin (n k) → Bool | f k x = true} : ℝ) - 1 / 2| := by
    simp only [A, hi, ↓reduceDIte]
    exact advantage_nwGenerator_nwWireTest (D k) (f k) ⟨0, hi⟩
  exact absurd (hadv.symm.trans_le hle) (not_le_of_gt hε)

/-! ### `5`-gate block-equality break when two design blocks coincide -/

/-- `5`-gate equality circuit test checking whether output bits `i` and `j` agree. -/
noncomputable def nwBlockEqTest (m : ℕ) (i j : Fin m) : PRG.Adversary (BitString m) :=
  fun y => PMF.pure (!(xor (y i) (y j)))

/-- `nwBlockEqTest m i j` is computed by a De Morgan circuit of size at most `5`. -/
theorem isCircuitTest_nwBlockEqTest (m : ℕ) (i j : Fin m) :
    IsCircuitTest 5 (nwBlockEqTest m i j) := by
  refine ⟨fun y => !(xor (y i) (y j)), ?_, rfl⟩
  have hi : complexity interpretation (single fun y : BitString m => y i) ≤ 0 :=
    (Synthesis.of_mem (s := inputs m) ⟨i, rfl⟩).complexity_le
  have hj : complexity interpretation (single fun y : BitString m => y j) ≤ 0 :=
    (Synthesis.of_mem (s := inputs m) ⟨j, rfl⟩).complexity_le
  have hxor : complexity interpretation (single fun y : BitString m => xor (y i) (y j)) ≤ 4 := by
    refine (complexity_xor_le (fun y : BitString m => y i) (fun y : BitString m => y j)).trans ?_
    omega
  exact (complexity_not_le _).trans (Nat.add_le_add_right hxor 1)

private theorem block_eq_restrict_eq {ℓ n a m : ℕ} (D : Design ℓ n a m) {i j : Fin m}
    (hblock : D.block i = D.block j) (z : Fin ℓ → Bool) :
    D.restrict i z = D.restrict j z := by
  funext k
  simp only [Design.restrict_apply]
  congr 1
  have hord : ∀ {s₁ s₂ : Finset (Fin ℓ)} (hs : s₁ = s₂) {h₁ : #s₁ = n} {h₂ : #s₂ = n},
      s₁.orderEmbOfFin h₁ k = s₂.orderEmbOfFin h₂ k := by
    intro s₁ s₂ hs h₁ h₂
    subst hs
    rfl
  exact hord hblock

/-- **`5`-gate block-equality attack**: if two distinct blocks `i ≠ j` of design `D` coincide,
then `nwBlockEqTest m i j` distinguishes `generator D f` from uniform with exact advantage `1 / 2`
for EVERY Boolean function `f` (even balanced or maximally circuit-hard `f`). -/
theorem advantage_nwGenerator_nwBlockEqTest_of_block_eq {ℓ n a m : ℕ} (D : Design ℓ n a m)
    (f : BooleanFunction n) {i j : Fin m} (hij : i ≠ j) (hblock : D.block i = D.block j) :
    (generator D f).advantage (nwBlockEqTest m i j) = 1 / 2 := by
  classical
  unfold nwBlockEqTest
  rw [Generator.advantage, Generator.toReal_realExperiment_pure,
    Generator.toReal_idealExperiment_pure]
  have hreal : (Finset.dens {z : BitString ℓ |
      (!(xor (generator D f z i) (generator D f z j))) = true} : ℝ) = 1 := by
    have hall : ({z : BitString ℓ |
        (!(xor (generator D f z i) (generator D f z j))) = true} : Finset (BitString ℓ)) =
        Finset.univ := by
      ext z
      rw [Finset.mem_filter]
      refine ⟨fun ⟨hz, _⟩ => hz, fun hz => ⟨hz, ?_⟩⟩
      rw [generator_apply, generator_apply, block_eq_restrict_eq D hblock z, Bool.xor_self]
      rfl
    rw [hall, Finset.dens_univ]
    norm_num
  let e : BitString m ≃ BitString m :=
    { toFun := fun y => Function.update y i (!y i)
      invFun := fun y => Function.update y i (!y i)
      left_inv := fun y => by ext u; by_cases hu : u = i <;> simp [hu]
      right_inv := fun y => by ext u; by_cases hu : u = i <;> simp [hu] }
  have hflip : ∀ y : BitString m, (!(xor (e y i) (e y j))) = !(!(xor (y i) (y j))) := fun y => by
    simp only [e, Equiv.coe_fn_mk, Function.update_self, Function.update_of_ne hij.symm]
    cases y i <;> cases y j <;> rfl
  have hcard : #{y : BitString m | (!(xor (y i) (y j))) = true} =
      #{y : BitString m | (!(xor (y i) (y j))) = false} := by
    refine Finset.card_bij (fun y _ => e y) ?_ (fun _ _ _ _ h => e.injective h) ?_
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      rw [hflip, hy]
      rfl
    · intro y hy
      refine ⟨e y, ?_, e.apply_symm_apply y⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      have he : e (e y) = y := e.left_inv y
      have hfe := congrArg Bool.not (hflip (e y))
      rw [he, hy] at hfe
      cases hval : (!(xor (e y i) (e y j))) <;> simp_all
  have hsum : #{y : BitString m | (!(xor (y i) (y j))) = true} +
      #{y : BitString m | (!(xor (y i) (y j))) = false} = 2 ^ m := by
    have hs := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (BitString m)))
      (p := fun y => (!(xor (y i) (y j))) = true)
    simpa [BitString, Fintype.card_fun, Bool.not_eq_true] using hs
  have hideal : (Finset.dens {y : BitString m | (!(xor (y i) (y j))) = true} : ℝ) = 1 / 2 := by
    rw [Finset.dens_eq_card_div_card]
    simp only [NNRat.cast_div, NNRat.cast_natCast, BitString, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_bool]
    push_cast
    have h2 : (#{y : BitString m | (!(xor (y i) (y j))) = true} : ℝ) * 2 = (2 : ℝ) ^ m := by
      exact_mod_cast (show #{y : BitString m | (!(xor (y i) (y j))) = true} * 2 = 2 ^ m by omega)
    rw [div_eq_div_iff (by positivity) (by norm_num), one_mul, h2]
  rw [hreal, hideal]
  norm_num

/-- **Block-coincidence `5`-gate refutation**: if design `D k` has two coincident blocks
`D k |>.block i = D k |>.block j` (`i ≠ j`), then `generator (D k) (f k)` fails
`Game.IndistinguishableWithin` against `IsCircuitTest 5` at any `ε < 1 / 2`. -/
theorem not_nwGenerator_indistinguishableWithin_of_block_eq {ℓ n a m : ℕ → ℕ}
    (D : ∀ k, Design (ℓ k) (n k) (a k) (m k)) (f : ∀ k, BooleanFunction (n k))
    {k : ℕ} {i j : Fin (m k)} (hij : i ≠ j) (hblock : (D k).block i = (D k).block j)
    {ε : ℕ → ℕ → ℝ≥0} (hε : (ε k 5 : ℝ) < 1 / 2) :
    ¬ Game.IndistinguishableWithin
      (fun (A : ∀ r, PRG.Adversary (BitString (m r))) r =>
        (generator (D r) (f r)).realExperiment (A r))
      (fun (A : ∀ r, PRG.Adversary (BitString (m r))) r =>
        Generator.idealExperiment (A r))
      (fun r (S : ℕ) A => IsCircuitTest S (A r)) ε := by
  intro hsec
  classical
  let A : ∀ r, PRG.Adversary (BitString (m r)) := fun r =>
    if h : r = k then h ▸ nwBlockEqTest (m k) i j else fun _ => PMF.pure false
  have hAi : IsCircuitTest 5 (A k) := by
    simp only [A, ↓reduceDIte]
    exact isCircuitTest_nwBlockEqTest (m k) i j
  have hle := hsec k 5 A hAi
  rw [← NNReal.coe_le_coe, ← Generator.advantage_eq_game] at hle
  have hadv : (generator (D k) (f k)).advantage (A k) = 1 / 2 := by
    simp only [A, ↓reduceDIte]
    exact advantage_nwGenerator_nwBlockEqTest_of_block_eq (D k) (f k) hij hblock
  exact absurd (hadv.symm.trans_le hle) (not_le_of_gt hε)

/-! ### Unbounded stretching support-avoidance break (`ℓ < m`) -/

/-- Unrestricted range-membership distinguisher for `generator D f`. -/
noncomputable def nwSupportTest {ℓ n a m : ℕ} (D : Design ℓ n a m)
    (f : BooleanFunction n) : PRG.Adversary (BitString m) :=
  fun y => PMF.pure (decide (∃ z : BitString ℓ, generator D f z = y))

/-- **Pigeonhole support-avoidance lower bound**: for any `(D, f)`, `nwSupportTest D f` achieves
distinguishing advantage at least `1 - 2 ^ ℓ / 2 ^ m`. -/
theorem one_sub_div_le_advantage_nwSupport {ℓ n a m : ℕ} (D : Design ℓ n a m)
    (f : BooleanFunction n) :
    1 - (2 : ℝ) ^ ℓ / 2 ^ m ≤ (generator D f).advantage (nwSupportTest D f) := by
  classical
  unfold nwSupportTest
  rw [Generator.advantage, Generator.toReal_realExperiment_pure,
    Generator.toReal_idealExperiment_pure]
  have hreal : (Finset.dens {z : BitString ℓ |
      decide (∃ z' : BitString ℓ, generator D f z' = generator D f z) = true} : ℝ) = 1 := by
    have hall : ({z : BitString ℓ |
        decide (∃ z' : BitString ℓ, generator D f z' = generator D f z) = true} :
        Finset (BitString ℓ)) = Finset.univ := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_univ, decide_eq_true_eq, true_and, iff_true]
      exact ⟨z, rfl⟩
    rw [hall, Finset.dens_univ]
    norm_num
  have himage : ({y : BitString m | decide (∃ z : BitString ℓ, generator D f z = y) = true} :
      Finset (BitString m)) = Finset.univ.image (fun z : BitString ℓ => generator D f z) := by
    ext y
    simp
  have hcard : #{y : BitString m |
      decide (∃ z : BitString ℓ, generator D f z = y) = true} ≤ 2 ^ ℓ := by
    rw [himage]
    exact Finset.card_image_le.trans (by simp [BitString])
  have hideal : (Finset.dens {y : BitString m |
      decide (∃ z : BitString ℓ, generator D f z = y) = true} : ℝ) ≤
      (2 : ℝ) ^ ℓ / 2 ^ m := by
    rw [Finset.dens_eq_card_div_card]
    simp only [NNRat.cast_div, NNRat.cast_natCast, BitString, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_bool]
    push_cast
    exact div_le_div_of_nonneg_right (mod_cast hcard) (pow_nonneg (by norm_num) _)
  rw [hreal]
  exact (sub_le_sub_left hideal 1).trans (le_abs_self _)

/-- **Support-avoidance refutation for stretching designs**: for any adversary class `Within`
admitting `nwSupportTest` at `(k, r)`, `generator (D k) (f k)` is not
`Game.IndistinguishableWithin`-secure below `1 - 2 ^ ℓ k / 2 ^ m k` (e.g., `1 / 2` when
`ℓ k < m k`). -/
theorem not_nwGenerator_indistinguishableWithin_unbounded {Resource : Type*} {ℓ n a m : ℕ → ℕ}
    (D : ∀ k, Design (ℓ k) (n k) (a k) (m k)) (f : ∀ k, BooleanFunction (n k))
    (Within : ℕ → Resource → (∀ j, PRG.Adversary (BitString (m j))) → Prop)
    {k : ℕ} {r : Resource} {ε : ℕ → Resource → ℝ≥0}
    (hw : Within k r (fun j => nwSupportTest (D j) (f j)))
    (hε : (ε k r : ℝ) < 1 - (2 : ℝ) ^ ℓ k / 2 ^ m k) :
    ¬ Game.IndistinguishableWithin
      (fun (A : ∀ j, PRG.Adversary (BitString (m j))) j =>
        (generator (D j) (f j)).realExperiment (A j))
      (fun (A : ∀ j, PRG.Adversary (BitString (m j))) j =>
        Generator.idealExperiment (A j))
      Within ε := by
  intro hsec
  let A : ∀ j, PRG.Adversary (BitString (m j)) := fun j => nwSupportTest (D j) (f j)
  have hle := hsec k r A hw
  rw [← NNReal.coe_le_coe, ← Generator.advantage_eq_game] at hle
  exact absurd ((one_sub_div_le_advantage_nwSupport (D k) (f k)).trans hle) (not_le_of_gt hε)

end Cslib.Crypto.PRG.NisanWigderson
