/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.AllOrNothing
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Probability.PMF.Bind

/-!
# Concrete Game-Based Security for Linear All-or-Nothing Transforms

Game-based concrete distinguishing experiments for the randomized `(k, r)`-AONT threshold model
(`aontObsGame`) and the semantic coordinate-`1`-AONT model (`oneAontRealGame`, `oneAontIdealGame`)
from `CslibFrontier/Crypto/Primitives/AllOrNothing.lean`, expressed directly in terms of
`Game.IndistinguishableWithin`.

## Main definitions

* `ObsAdversary`: partial-observation adversary bundle choosing a challenge message pair and
  distinguishing from observed coordinates `O n → F n`.
* `aontObsGame`: partial-observation threshold game for randomized linear `(k, r)`-AONTs.
* `fullInvObsAdversary`: full-output adversary recovering the challenged message via `invert`.
* `oneAontRealGame`, `oneAontIdealGame`: real and ideal coordinate-`1`-AONT games.
* `recoverCoordDist`: deterministic coordinate-recovery distinguisher built from `recoverCoord`.

## Main results

* `indistinguishableWithin_aontObsGame_of_observedDist_eq`,
  `indistinguishableWithin_aontObsGame_revVandermonde`:
  concrete `0`-error `Game.IndistinguishableWithin` secrecy for bounded-subset observations,
  including `≤ r n`-block observations of `revVandermonde`.
* `not_indistinguishableWithin_aontObsGame_of_fullInv`:
  full-output `invert` attack yielding advantage `1` whenever `IsUnit (M n).det`, `0 < k n`, and
  `Nontrivial (F n)`.
* `indistinguishableWithin_oneAontCoordGame_of_inv_ne_zero`,
  `indistinguishableWithin_oneAontCoordGame_of_isLinearOneAONT`,
  `indistinguishableWithin_oneAontCoordGame_offDiagOnes`:
  concrete `0`-error `Game.IndistinguishableWithin` coordinate secrecy whenever `IsUnit (M n).det`
  and `(M n)⁻¹ (i n) (j₀ n) ≠ 0`, covering `IsLinearOneAONT` and `offDiagOnes`.
* `not_indistinguishableWithin_oneAontCoordGame_of_inv_zero`,
  `not_indistinguishableWithin_oneAontCoordGame_offDiagOnes_of_eq_two`:
  deterministic `recoverCoord` converse attack achieving advantage `1 - |F n|⁻¹` whenever
  `(M n)⁻¹ i j₀ = 0`, in particular for `offDiagOnes (F n) (s n)` when `(s n : F n) = 2`.
-/

public section

namespace Cslib.Crypto.Primitives.AllOrNothing

open Cslib.Probability
open scoped ENNReal NNReal Matrix

section PartialObservation

/-- Distinguishing adversary against a linear `(k, r)`-AONT observing output blocks `O n`:
samples a challenge pair `(m₀, m₁)` and returns a Boolean guess from `(m₀, m₁)` and `O n → F n`. -/
structure ObsAdversary (F : ℕ → Type) (k r : ℕ → ℕ)
    (O : ∀ n, Finset (Fin (k n + r n))) where
  /-- Distribution over challenge message pairs `(m₀, m₁)`. -/
  choosePair : ∀ n, PMF ((Fin (k n) → F n) × (Fin (k n) → F n))
  /-- Distinguisher run on `(m₀, m₁)` and the observed output blocks `O n → F n`. -/
  distinguish : ∀ n, (Fin (k n) → F n) × (Fin (k n) → F n) → (O n → F n) → PMF Bool

/-- Concrete partial-observation experiment for challenge bit `b : Bool` against a linear
`(k, r)`-AONT matrix family `M`: sample `(m₀, m₁) ← adv.choosePair n`, sample uniform auxiliary
randomness `rVec`, expose the blocks `O n` of `transform (M n) (cond b m₁ m₀) rVec`, and output
`adv.distinguish n (m₀, m₁) obs`. -/
@[expose] noncomputable def aontObsGame {F : ℕ → Type} [∀ n, Semiring (F n)] [∀ n, Fintype (F n)]
    {k r : ℕ → ℕ} (M : ∀ n, Matrix (Fin (k n + r n)) (Fin (k n + r n)) (F n))
    (O : ∀ n, Finset (Fin (k n + r n))) (b : Bool) (adv : ObsAdversary F k r O) (n : ℕ) :
    Game :=
  (adv.choosePair n).bind fun pair =>
    (PMF.uniformOfFintype (Fin (r n) → F n)).bind fun rVec =>
      adv.distinguish n pair (fun i : O n => transform (M n) (cond b pair.2 pair.1) rVec i.val)

private theorem aontObsGame_eq_bind_observedDist {F : ℕ → Type} [∀ n, Semiring (F n)]
    [∀ n, Fintype (F n)] {k r : ℕ → ℕ}
    (M : ∀ n, Matrix (Fin (k n + r n)) (Fin (k n + r n)) (F n))
    (O : ∀ n, Finset (Fin (k n + r n))) (b : Bool) (adv : ObsAdversary F k r O) (n : ℕ) :
    aontObsGame M O b adv n =
      (adv.choosePair n).bind fun pair =>
        (observedDist (M n) (O n) (cond b pair.2 pair.1)).bind (adv.distinguish n pair) := by
  unfold aontObsGame observedDist
  congr 1
  funext pair
  simp only [PMF.bind_map]
  rfl

/-- Concrete `0`-error `Game.IndistinguishableWithin` secrecy whenever every challenge message
induces the uniform observed distribution `PMF.uniformOfFintype (O n → F n)`. -/
theorem indistinguishableWithin_aontObsGame_of_observedDist_eq {Resource : Type*}
    {F : ℕ → Type} [∀ n, Semiring (F n)] [∀ n, Fintype (F n)] {k r : ℕ → ℕ}
    {M : ∀ n, Matrix (Fin (k n + r n)) (Fin (k n + r n)) (F n)}
    {O : ∀ n, Finset (Fin (k n + r n))}
    (hobs : ∀ n m, observedDist (M n) (O n) m = PMF.uniformOfFintype (O n → F n))
    (Within : ℕ → Resource → ObsAdversary F k r O → Prop) :
    Game.IndistinguishableWithin (aontObsGame M O false) (aontObsGame M O true) Within
      (fun _ _ => 0) := by
  intro n _ adv _
  have heq : aontObsGame M O false adv n = aontObsGame M O true adv n := by
    rw [aontObsGame_eq_bind_observedDist, aontObsGame_eq_bind_observedDist]
    congr 1
    funext pair
    simp only [Bool.cond_false, Bool.cond_true, hobs n pair.1, hobs n pair.2]
  rw [heq, Game.advantage_self]

/-- Concrete `0`-error `Game.IndistinguishableWithin` threshold secrecy for the column-reversed
Vandermonde `(k, r)`-AONT whenever evaluation points are injective and `(O n).card ≤ r n`. -/
theorem indistinguishableWithin_aontObsGame_revVandermonde {Resource : Type*}
    {F : ℕ → Type} [∀ n, Field (F n)] [∀ n, Fintype (F n)] {k r : ℕ → ℕ}
    (α : ∀ n, Fin (k n + r n) → F n) (hα : ∀ n, Function.Injective (α n))
    (O : ∀ n, Finset (Fin (k n + r n))) (hcard : ∀ n, (O n).card ≤ r n)
    (Within : ℕ → Resource → ObsAdversary F k r O → Prop) :
    Game.IndistinguishableWithin
      (aontObsGame (fun n => revVandermonde (α n)) O false)
      (aontObsGame (fun n => revVandermonde (α n)) O true) Within (fun _ _ => 0) :=
  indistinguishableWithin_aontObsGame_of_observedDist_eq
    (fun n m => revVandermonde_observedDist_eq_uniform (hα n) (hcard n) m) Within

/-- Full-observation distinguishing adversary targeting parameter `n` via `invert (M n)`. -/
@[expose] noncomputable def fullInvObsAdversary {F : ℕ → Type} [∀ n, CommRing (F n)]
    [∀ n, DecidableEq (F n)] {k r : ℕ → ℕ}
    (M : ∀ n, Matrix (Fin (k n + r n)) (Fin (k n + r n)) (F n))
    (O : ∀ n, Finset (Fin (k n + r n))) {n : ℕ} (hO : ∀ i, i ∈ O n) (hk : 0 < k n) :
    ObsAdversary F k r O where
  choosePair m :=
    if hm : m = n then hm ▸ PMF.pure ((0 : Fin (k n) → F n), fun _ => (1 : F n))
    else PMF.pure (0, 0)
  distinguish m :=
    if hm : m = n then hm ▸ fun _ obs =>
      PMF.pure (decide ((invert (M n) fun i => obs ⟨i, hO i⟩).msg ⟨0, hk⟩ = 1))
    else fun _ _ => PMF.pure false

/-- Over-threshold full-output refutation: when `IsUnit (M n).det`, `0 < k n`, `Nontrivial (F n)`,
and every output coordinate lies in `O n`, `fullInvObsAdversary` achieves advantage `1`, refuting
`Game.IndistinguishableWithin` for any error `< 1`. -/
theorem not_indistinguishableWithin_aontObsGame_of_fullInv {Resource : Type*}
    {F : ℕ → Type} [∀ n, CommRing (F n)] [∀ n, Fintype (F n)] [∀ n, DecidableEq (F n)]
    {k r : ℕ → ℕ} (M : ∀ n, Matrix (Fin (k n + r n)) (Fin (k n + r n)) (F n))
    (O : ∀ n, Finset (Fin (k n + r n)))
    (Within : ℕ → Resource → ObsAdversary F k r O → Prop) (ε : ℕ → Resource → ℝ≥0)
    {n : ℕ} {r₀ : Resource} [Nontrivial (F n)] (hdet : IsUnit (M n).det)
    (hk : 0 < k n) (hO : ∀ i, i ∈ O n)
    (hWithin : Within n r₀ (fullInvObsAdversary M O hO hk)) (hε : ε n r₀ < 1) :
    ¬ Game.IndistinguishableWithin (aontObsGame M O false) (aontObsGame M O true) Within ε := by
  let adv := fullInvObsAdversary M O hO hk
  have hfalse : aontObsGame M O false adv n = PMF.pure false := by
    rw [aontObsGame]
    simp only [adv, fullInvObsAdversary, dite_true, Bool.cond_false, PMF.pure_bind]
    refine (congrArg (PMF.bind _) (funext fun rVec => ?_)).trans (PMF.bind_const _ _)
    simp only [invert_transform hdet, Pi.zero_apply, zero_ne_one, decide_false]
  have htrue : aontObsGame M O true adv n = PMF.pure true := by
    rw [aontObsGame]
    simp only [adv, fullInvObsAdversary, dite_true, Bool.cond_true, PMF.pure_bind]
    refine (congrArg (PMF.bind _) (funext fun rVec => ?_)).trans (PMF.bind_const _ _)
    simp only [invert_transform hdet, decide_true]
  refine Game.IndistinguishableWithin.not_of_lt n r₀ adv hWithin ?_
  rw [hfalse, htrue, Game.advantage_comm, Game.advantage_pure_false, Game.succProbability]
  simpa only [PMF.pure_apply, ite_true, ENNReal.toNNReal_one] using hε

end PartialObservation

section LinearOneAONT

/-- Concrete real-world coordinate-`1`-AONT distinguishing experiment for matrix family `M`,
target input coordinate `i n`, and omitted output coordinate `j₀ n`. -/
@[expose] noncomputable def oneAontRealGame {F : ℕ → Type} [∀ n, Semiring (F n)]
    [∀ n, Fintype (F n)] {s : ℕ → ℕ} (M : ∀ n, Matrix (Fin (s n)) (Fin (s n)) (F n))
    (i j₀ : ∀ n, Fin (s n))
    (dist : ∀ n, ({j : Fin (s n) // j ≠ j₀ n} → F n) × F n → PMF Bool) (n : ℕ) : Game :=
  (PMF.uniformOfFintype (Fin (s n) → F n)).bind fun x =>
    dist n (puncture (j₀ n) (M n *ᵥ x), x (i n))

/-- Ideal-world coordinate-`1`-AONT experiment sampling an independent uniform punctured output
vector `v` and an independent uniform field coordinate `u : F n`. -/
@[expose] noncomputable def oneAontIdealGame (F : ℕ → Type) [∀ n, Fintype (F n)]
    [∀ n, Nonempty (F n)] (s : ℕ → ℕ) (j₀ : ∀ n, Fin (s n))
    (dist : ∀ n, ({j : Fin (s n) // j ≠ j₀ n} → F n) × F n → PMF Bool) (n : ℕ) : Game :=
  (PMF.uniformOfFintype (({j : Fin (s n) // j ≠ j₀ n} → F n) × F n)).bind (dist n)

/-- Concrete `0`-error `Game.IndistinguishableWithin` coordinate secrecy whenever `IsUnit (M n).det`
and `(M n)⁻¹ (i n) (j₀ n) ≠ 0`. -/
theorem indistinguishableWithin_oneAontCoordGame_of_inv_ne_zero {Resource : Type*}
    {F : ℕ → Type} [∀ n, Field (F n)] [∀ n, Fintype (F n)] {s : ℕ → ℕ}
    (M : ∀ n, Matrix (Fin (s n)) (Fin (s n)) (F n)) (i j₀ : ∀ n, Fin (s n))
    (hdet : ∀ n, IsUnit (M n).det) (hinv : ∀ n, (M n)⁻¹ (i n) (j₀ n) ≠ 0)
    (Within : ℕ → Resource →
      (∀ n, ({j : Fin (s n) // j ≠ j₀ n} → F n) × F n → PMF Bool) → Prop) :
    Game.IndistinguishableWithin (oneAontRealGame M i j₀) (oneAontIdealGame F s j₀) Within
      (fun _ _ => 0) := by
  intro n _ dist _
  have heq : oneAontRealGame M i j₀ dist n = oneAontIdealGame F s j₀ dist n := by
    have hmap : oneAontRealGame M i j₀ dist n =
        ((PMF.uniformOfFintype (Fin (s n) → F n)).map
          (fun x => (puncture (j₀ n) (M n *ᵥ x), x (i n)))).bind (dist n) := by
      simp only [oneAontRealGame, PMF.bind_map]
      rfl
    rw [hmap, map_puncture_coord_eq_uniform (hdet n) (hinv n), oneAontIdealGame]
  rw [heq, Game.advantage_self]

/-- Concrete `0`-error `Game.IndistinguishableWithin` coordinate secrecy for every
`IsLinearOneAONT` matrix family. -/
theorem indistinguishableWithin_oneAontCoordGame_of_isLinearOneAONT {Resource : Type*}
    {F : ℕ → Type} [∀ n, Field (F n)] [∀ n, Fintype (F n)] {s : ℕ → ℕ}
    (M : ∀ n, Matrix (Fin (s n)) (Fin (s n)) (F n))
    (hont : ∀ n, IsLinearOneAONT (M n)) (i j₀ : ∀ n, Fin (s n))
    (Within : ℕ → Resource →
      (∀ n, ({j : Fin (s n) // j ≠ j₀ n} → F n) × F n → PMF Bool) → Prop) :
    Game.IndistinguishableWithin (oneAontRealGame M i j₀) (oneAontIdealGame F s j₀) Within
      (fun _ _ => 0) :=
  indistinguishableWithin_oneAontCoordGame_of_inv_ne_zero M i j₀
    (fun n => ((isLinearOneAONT_iff (M n)).mp (hont n)).1)
    (fun n => ((isLinearOneAONT_iff (M n)).mp (hont n)).2 (i n) (j₀ n)) Within

/-- Concrete `0`-error `Game.IndistinguishableWithin` coordinate secrecy for `offDiagOnes` whenever
`(s n : F n) - 1 ≠ 0` and `(s n : F n) - 2 ≠ 0` (`0 < s n` comes from `i : ∀ n, Fin (s n)`). -/
theorem indistinguishableWithin_oneAontCoordGame_offDiagOnes {Resource : Type*}
    (F : ℕ → Type) [∀ n, Field (F n)] [∀ n, Fintype (F n)] (s : ℕ → ℕ)
    (hs1 : ∀ n, (s n : F n) - 1 ≠ 0) (hs2 : ∀ n, (s n : F n) - 2 ≠ 0)
    (i j₀ : ∀ n, Fin (s n))
    (Within : ℕ → Resource →
      (∀ n, ({j : Fin (s n) // j ≠ j₀ n} → F n) × F n → PMF Bool) → Prop) :
    Game.IndistinguishableWithin
      (oneAontRealGame (fun n => offDiagOnes (F n) (s n)) i j₀)
      (oneAontIdealGame F s j₀) Within (fun _ _ => 0) :=
  indistinguishableWithin_oneAontCoordGame_of_isLinearOneAONT
    (fun n => offDiagOnes (F n) (s n))
    (fun n => (isLinearOneAONT_offDiagOnes_iff (i n).pos).mpr ⟨hs1 n, hs2 n⟩) i j₀ Within

/-- Deterministic `recoverCoord`-based distinguisher comparing `recoverCoord M⁻¹ i j₀ v` against
the challenge field element `u`. -/
@[expose] noncomputable def recoverCoordDist {F : Type} [Field F] [DecidableEq F] {s : ℕ}
    (M : Matrix (Fin s) (Fin s) F) (i j₀ : Fin s)
    (vu : ({j : Fin s // j ≠ j₀} → F) × F) : PMF Bool :=
  PMF.pure (decide (recoverCoord M⁻¹ i j₀ vu.1 = vu.2))

private theorem oneAontIdealGame_recoverCoordDist {F : ℕ → Type} [∀ n, Field (F n)]
    [∀ n, Fintype (F n)] [∀ n, DecidableEq (F n)] {s : ℕ → ℕ}
    (M : ∀ n, Matrix (Fin (s n)) (Fin (s n)) (F n)) (i j₀ : ∀ n, Fin (s n)) (n : ℕ) :
    (oneAontIdealGame F s j₀ (fun m => recoverCoordDist (M m) (i m) (j₀ m)) n) true =
      (Fintype.card (F n) : ℝ≥0∞)⁻¹ := by
  rw [oneAontIdealGame, ← PMF.uniformOfFintype_prod, PMF.bind_bind]
  refine Cslib.Probability.PMF.bind_apply_of_forall _ fun v => ?_
  rw [PMF.bind_map, PMF.bind_apply, tsum_fintype,
    Finset.sum_eq_single (recoverCoord (M n)⁻¹ (i n) (j₀ n) v)]
  · simp only [Function.comp_apply, recoverCoordDist, PMF.pure_apply, PMF.uniformOfFintype_apply,
      decide_true, ite_true, mul_one]
  · intro u _ hne
    simp only [Function.comp_apply, recoverCoordDist, PMF.pure_apply, decide_eq_false hne.symm,
      reduceCtorEq, ↓reduceIte, mul_zero]
  · intro hm
    exact absurd (Finset.mem_univ _) hm

/-- Coordinate-recovery attack when `(M n)⁻¹ (i n) (j₀ n) = 0`: `recoverCoordDist` distinguishes
`oneAontRealGame` from `oneAontIdealGame` with advantage `1 - |F n|⁻¹`, refuting
`Game.IndistinguishableWithin` for any error `< 1 - |F n|⁻¹`. -/
theorem not_indistinguishableWithin_oneAontCoordGame_of_inv_zero {Resource : Type*}
    {F : ℕ → Type} [∀ n, Field (F n)] [∀ n, Fintype (F n)] [∀ n, DecidableEq (F n)]
    {s : ℕ → ℕ} (M : ∀ n, Matrix (Fin (s n)) (Fin (s n)) (F n)) (i j₀ : ∀ n, Fin (s n))
    (Within : ℕ → Resource →
      (∀ n, ({j : Fin (s n) // j ≠ j₀ n} → F n) × F n → PMF Bool) → Prop)
    (ε : ℕ → Resource → ℝ≥0) {n : ℕ} {r₀ : Resource}
    (hdet : IsUnit (M n).det) (hzero : (M n)⁻¹ (i n) (j₀ n) = 0)
    (hWithin : Within n r₀ fun m => recoverCoordDist (M m) (i m) (j₀ m))
    (hε : ε n r₀ < 1 - (Fintype.card (F n) : ℝ≥0)⁻¹) :
    ¬ Game.IndistinguishableWithin (oneAontRealGame M i j₀) (oneAontIdealGame F s j₀) Within
      ε := by
  let dist : ∀ m, ({j : Fin (s m) // j ≠ j₀ m} → F m) × F m → PMF Bool :=
    fun m => recoverCoordDist (M m) (i m) (j₀ m)
  have hreal : oneAontRealGame M i j₀ dist n = PMF.pure true := by
    rw [oneAontRealGame]
    refine (congrArg (PMF.bind _) (funext fun x => ?_)).trans (PMF.bind_const _ _)
    simp only [dist, recoverCoordDist,
      recoverCoord_puncture_eq (Matrix.nonsing_inv_mul (M n) hdet) hzero x, decide_true]
  have hideal : Game.succProbability (oneAontIdealGame F s j₀ dist n) =
      (Fintype.card (F n) : ℝ≥0)⁻¹ := by
    rw [Game.succProbability, oneAontIdealGame_recoverCoordDist M i j₀ n,
      ← ENNReal.coe_natCast, ← ENNReal.coe_inv (Nat.cast_ne_zero.mpr Fintype.card_ne_zero),
      ENNReal.toNNReal_coe]
  refine Game.IndistinguishableWithin.not_of_lt n r₀ dist hWithin ?_
  rw [hreal, Game.advantage_pure_true_left, Game.failProbability_eq, hideal]
  exact hε

/-- Concrete `recoverCoordDist` coordinate-recovery attack against `offDiagOnes` whenever
`(s n : F n) = 2` (which automatically yields `(s n : F n) - 1 ≠ 0`), giving advantage `1 - |F n|⁻¹`
on `i n = j₀ n`. -/
theorem not_indistinguishableWithin_oneAontCoordGame_offDiagOnes_of_eq_two {Resource : Type*}
    (F : ℕ → Type) [∀ n, Field (F n)] [∀ n, Fintype (F n)] [∀ n, DecidableEq (F n)]
    (s : ℕ → ℕ) (i : ∀ n, Fin (s n))
    (Within : ℕ → Resource →
      (∀ n, ({j : Fin (s n) // j ≠ i n} → F n) × F n → PMF Bool) → Prop)
    (ε : ℕ → Resource → ℝ≥0) {n : ℕ} {r₀ : Resource} (hs2 : (s n : F n) = 2)
    (hWithin : Within n r₀ fun m => recoverCoordDist (offDiagOnes (F m) (s m)) (i m) (i m))
    (hε : ε n r₀ < 1 - (Fintype.card (F n) : ℝ≥0)⁻¹) :
    ¬ Game.IndistinguishableWithin
        (oneAontRealGame (fun n => offDiagOnes (F n) (s n)) i i)
        (oneAontIdealGame F s i) Within ε := by
  have hs1 : (s n : F n) - 1 ≠ 0 := by
    rw [hs2]
    norm_num
  have hdet : IsUnit (offDiagOnes (F n) (s n)).det := isUnit_det_offDiagOnes hs1
  have hzero : (offDiagOnes (F n) (s n))⁻¹ (i n) (i n) = 0 := by
    rw [offDiagOnes_inv_eq hs1]
    simp only [offDiagOnesInv, Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
      mul_one, Matrix.one_apply_eq, hs2]
    norm_num
  exact not_indistinguishableWithin_oneAontCoordGame_of_inv_zero
    (fun n => offDiagOnes (F n) (s n)) i i Within ε hdet hzero hWithin hε

end LinearOneAONT

end Cslib.Crypto.Primitives.AllOrNothing
