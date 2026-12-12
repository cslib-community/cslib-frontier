/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Polymatrix.Basic
public import CslibFrontier.GameTheory.Strategic.PotentialApproximation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-!
# Sharp potential error for modular threshold games

Three players have respectively `2`, `2 * m`, and `r` actions. The first player's two pairwise
costs compare its binary action with the true parity of each opponent's action; the second player
compares its action with a reading `q : Fin r → Fin (2 * m)` of the third player's action on the
left clock's scale. Every arbitrary-action rectangle has unit circulation bound regardless of `q`,
and an explicit potential attains uniform unilateral error `(4 * m - 1) / (6 * m)` for every `q`.

For positive `m`, whenever `q` admits a section with constant parity shift (either parity-preserving
or parity-reversing), pulling any approximate potential back to the equal-period game `game m`
(`r = 2 * m`, `q = id`) shows that no potential can improve `(4 * m - 1) / (6 * m)`. In particular,
the `2`-by-`4`-by-`4` equal-period game and every `k`-fold refined modular clock with action counts
`(2, 2 * m, 2 * m * k)` (`0 < k`) compared by integer division `c ↦ c / k` have optimal uniform
error `(4 * m - 1) / (6 * m)` (`7 / 12` at `m = 2`).

The theorem concerns this explicit family. Its literature novelty is unestablished; in particular,
it does not assert a universal upper bound for all games with the same action counts.

## Main definitions

* `ClockStrategy`: strategy types with `2`, `2 * m`, and `r` actions for the three players.
* `Strategy`: two binary/long-action types indexed by three players (`r = 2 * m`).
* `clockGame`: the unequal-period polymatrix game using true parities and reading `q`.
* `game`: the polymatrix game built from threshold comparisons and parity pullbacks.
* `clockPotential`: an explicit sum of three pair potentials using true parities and `q`.
* `potential`: an explicit sum of three pair potentials.

## Main results

* `clockGame_hasFourCycleBound`: unit circulation bound for `clockGame q` under any reading `q`.
* `hasFourCycleBound`: unit circulation bound for every arbitrary-action rectangle.
* `clockPotential_isApproxPotential`: uniform error `(4 * m - 1) / (6 * m)` for any reading `q`.
* `isApproxPotential`: the explicit potential attains error `(4 * m - 1) / (6 * m)`.
* `error_ge_of_isApproxPotential`: a matching lower bound for every potential.
* `exists_clockPotential_iff`: exact characterization whenever `q` has a constant-parity-shift
  section.
* `exists_isApproxPotential_iff`: exact characterization of all feasible uniform errors.
* `exists_refinedClockPotential_iff`: exact characterization for `k`-fold refined modular clocks
  compared by integer division (`0 < m`, `0 < k`).

## References

The approximation notion is the unilateral-difference metric of
[CandoganOzdaglarParrilo2013, Definition 3.1, p. 11:8].
-/

public section

namespace Cslib.GameTheory.PolymatrixGame.ModularThreshold

open Function Finset

/-- Strategy types for the unequal-period modular clock game: player `none` has `2` actions,
`some false` has `2 * m` actions, and `some true` has `r` actions. -/
abbrev ClockStrategy (m r : ℕ) : Option Bool → Type
  | none => Fin 2
  | some false => Fin (2 * m)
  | some true => Fin r

/-- The original, synchronized strategy family (`r = 2 * m`). -/
abbrev Strategy (m : ℕ) := ClockStrategy m (2 * m)

/-- The binary player observes the true clock parities. Only the comparison of the
two long clocks uses the reading `q` of the right clock on the left clock's scale. -/
@[expose] def clockGame {m r : ℕ} (q : Fin r → Fin (2 * m)) :
    PolymatrixGame (Option Bool) (ClockStrategy m r) where
  edgeCost
    | none, some false, a, b => if a.val ≤ b.val % 2 then 1 else 0
    | none, some true, a, c => if a.val ≤ c.val % 2 then 1 else 0
    | some false, some true, b, c => if b.val ≤ (q c).val then 1 else 0
    | _, _, _, _ => 0

/-- The modular threshold polymatrix game with equal periods and the identity reading. -/
@[expose] def game (m : ℕ) : PolymatrixGame (Option Bool) (Strategy m) :=
  clockGame (m := m) (r := 2 * m) id

private def profile {m : ℕ} (a : Fin 2) (b c : Fin (2 * m)) : ∀ i, Strategy m i
  | none => a
  | some false => b
  | some true => c

private theorem update_profile_none {m : ℕ} (a a' : Fin 2) (b c : Fin (2 * m)) :
    update (profile a b c) none a' = profile a' b c := by
  funext i
  rcases i with _ | (_ | _) <;> simp [profile]

private theorem update_profile_left {m : ℕ} (a : Fin 2) (b b' c : Fin (2 * m)) :
    update (profile a b c) (some false) b' = profile a b' c := by
  funext i
  rcases i with _ | (_ | _) <;> simp [profile]

private theorem update_profile_right {m : ℕ} (a : Fin 2) (b c c' : Fin (2 * m)) :
    update (profile a b c) (some true) c' = profile a b c' := by
  funext i
  rcases i with _ | (_ | _) <;> simp [profile]

private theorem clockCost_none {m r : ℕ} (q : Fin r → Fin (2 * m))
    (s : ∀ i, ClockStrategy m r i) :
    (clockGame q).toCostGame.cost none s =
      (if (s none).val ≤ (s (some false)).val % 2 then 1 else 0) +
      (if (s none).val ≤ (s (some true)).val % 2 then 1 else 0) := by
  simp [toCostGame, clockGame, add_comm]

private theorem clockCost_left {m r : ℕ} (q : Fin r → Fin (2 * m))
    (s : ∀ i, ClockStrategy m r i) :
    (clockGame q).toCostGame.cost (some false) s =
      (if (s (some false)).val ≤ (q (s (some true))).val then 1 else 0) := by
  simp [toCostGame, clockGame, add_comm]

private theorem clockCost_right {m r : ℕ} (q : Fin r → Fin (2 * m))
    (s : ∀ i, ClockStrategy m r i) :
    (clockGame q).toCostGame.cost (some true) s = 0 := by
  simp [toCostGame, clockGame, add_comm]

private theorem cost_none {m : ℕ} (s : ∀ i, Strategy m i) :
    (game m).toCostGame.cost none s =
      (if (s none).val ≤ (s (some false)).val % 2 then 1 else 0) +
      (if (s none).val ≤ (s (some true)).val % 2 then 1 else 0) :=
  clockCost_none (m := m) (r := 2 * m) id s

private theorem cost_left {m : ℕ} (s : ∀ i, Strategy m i) :
    (game m).toCostGame.cost (some false) s =
      (if (s (some false)).val ≤ (s (some true)).val then 1 else 0) :=
  clockCost_left (m := m) (r := 2 * m) id s

private theorem cost_right {m : ℕ} (s : ∀ i, Strategy m i) :
    (game m).toCostGame.cost (some true) s = 0 :=
  clockCost_right (m := m) (r := 2 * m) id s

private def threshold {n : ℕ} (x y : Fin n) : ℝ :=
  if x ≤ y then 1 else 0

private noncomputable def thresholdPotential {n : ℕ} (α : ℝ) (x y : Fin n) : ℝ :=
  α * threshold x y - ((1 - α) * (x.val : ℝ) + α * (y.val : ℝ)) / n

private theorem abs_threshold_rectangle_le {n : ℕ} (x x' y y' : Fin n) :
    |threshold x' y - threshold x y + threshold x y' - threshold x' y'| ≤ 1 := by
  unfold threshold
  split_ifs <;> norm_num <;> omega

private theorem threshold_residual_bounds {n : ℕ} (x y : Fin n) :
    (1 : ℝ) / n ≤ threshold x y + ((x.val : ℝ) - (y.val : ℝ) : ℝ) / n ∧
      threshold x y + ((x.val : ℝ) - (y.val : ℝ) : ℝ) / n ≤ 1 := by
  have hn : (0 : ℝ) < n := by
    exact_mod_cast (lt_of_le_of_lt (Nat.zero_le x.val) x.isLt)
  have hx0 : (0 : ℝ) ≤ (x.val : ℝ) := Nat.cast_nonneg _
  have hy0 : (0 : ℝ) ≤ (y.val : ℝ) := Nat.cast_nonneg _
  have hxn : (x.val : ℝ) + 1 ≤ n := by
    exact_mod_cast (Nat.succ_le_of_lt x.isLt)
  have hyn : (y.val : ℝ) + 1 ≤ n := by
    exact_mod_cast (Nat.succ_le_of_lt y.isLt)
  have hnum : 1 ≤ (n : ℝ) * threshold x y + (x.val : ℝ) - (y.val : ℝ) ∧
      (n : ℝ) * threshold x y + (x.val : ℝ) - (y.val : ℝ) ≤ n := by
    by_cases hxy : x ≤ y
    · have hxy' : (x.val : ℝ) ≤ (y.val : ℝ) := by
        exact_mod_cast (show x.val ≤ y.val from hxy)
      simp only [threshold, ite_eq_left hxy, mul_one]
      constructor <;> linarith
    · have hyx : y.val + 1 ≤ x.val := Nat.succ_le_of_lt (show y.val < x.val from lt_of_not_ge hxy)
      have hyx' : (y.val : ℝ) + 1 ≤ (x.val : ℝ) := by exact_mod_cast hyx
      simp only [threshold, ite_eq_right hxy, mul_zero, zero_add]
      constructor <;> linarith
  have heq : threshold x y + ((x.val : ℝ) - (y.val : ℝ) : ℝ) / n =
      ((n : ℝ) * threshold x y + (x.val : ℝ) - (y.val : ℝ)) / n := by
    field_simp [ne_of_gt hn]
    ring
  rw [heq]
  exact ⟨div_le_div_of_nonneg_right hnum.1 hn.le,
    (div_le_iff₀ hn).2 (by simpa using hnum.2)⟩

private theorem abs_threshold_residual_sub_le {n : ℕ} (x y x' y' : Fin n) :
    |(threshold x y + ((x.val : ℝ) - (y.val : ℝ) : ℝ) / n) -
      (threshold x' y' + ((x'.val : ℝ) - (y'.val : ℝ) : ℝ) / n)| ≤ 1 - (1 : ℝ) / n := by
  obtain ⟨hlo, hhi⟩ := threshold_residual_bounds x y
  obtain ⟨hlo', hhi'⟩ := threshold_residual_bounds x' y'
  exact abs_sub_le_of_le_of_le hlo hhi hlo' hhi'

private theorem thresholdPotential_first_error {n : ℕ} {α : ℝ} (hα : α ≤ 1)
    (x x' y : Fin n) :
    |thresholdPotential α x' y - thresholdPotential α x y -
      (threshold x' y - threshold x y)| ≤ (1 - α) * (1 - (1 : ℝ) / n) := by
  have heq : thresholdPotential α x' y - thresholdPotential α x y -
      (threshold x' y - threshold x y) =
      -(1 - α) * ((threshold x' y + ((x'.val : ℝ) - (y.val : ℝ) : ℝ) / n) -
        (threshold x y + ((x.val : ℝ) - (y.val : ℝ) : ℝ) / n)) := by
    unfold thresholdPotential
    ring
  rw [heq, abs_mul, abs_neg, abs_of_nonneg (sub_nonneg.2 hα)]
  exact mul_le_mul_of_nonneg_left (abs_threshold_residual_sub_le x' y x y)
    (sub_nonneg.2 hα)

private theorem thresholdPotential_second_error {n : ℕ} {α : ℝ} (hα : 0 ≤ α)
    (x y y' : Fin n) :
    |thresholdPotential α x y' - thresholdPotential α x y| ≤
      α * (1 - (1 : ℝ) / n) := by
  have heq : thresholdPotential α x y' - thresholdPotential α x y =
      α * ((threshold x y' + ((x.val : ℝ) - (y'.val : ℝ) : ℝ) / n) -
        (threshold x y + ((x.val : ℝ) - (y.val : ℝ) : ℝ) / n)) := by
    unfold thresholdPotential
    ring
  rw [heq, abs_mul, abs_of_nonneg hα]
  exact mul_le_mul_of_nonneg_left (abs_threshold_residual_sub_le x y' x y) hα

private def parity {r : ℕ} (a : Fin r) : Fin 2 :=
  ⟨a.val % 2, Nat.mod_lt _ (by decide)⟩

/-- Pair potentials use separate readings of the right clock on its two incident edges. -/
noncomputable def clockPotential {m r : ℕ} (q : Fin r → Fin (2 * m))
    (s : ∀ i, ClockStrategy m r i) : ℝ :=
  let α := 1 - (4 * (m : ℝ) - 1) / (6 * m)
  thresholdPotential α (s none) (parity (s (some false))) +
    thresholdPotential α (s none) (parity (s (some true))) +
    thresholdPotential (1 / 2) (s (some false)) (q (s (some true)))

/-- The sum of three threshold-pair potentials attaining the optimal uniform error. -/
noncomputable def potential (m : ℕ) (s : ∀ i, Strategy m i) : ℝ :=
  clockPotential (m := m) (r := 2 * m) id s

/-- Every arbitrary-action rectangle of `clockGame q` has circulation at most one in absolute
value, regardless of the right-clock reading `q`. -/
theorem clockGame_hasFourCycleBound {m r : ℕ} (q : Fin r → Fin (2 * m)) :
    (clockGame q).toCostGame.HasFourCycleBound (fun _ _ => 1) := by
  intro s i j hij a b
  rcases i with _ | (_ | _) <;> rcases j with _ | (_ | _) <;> try contradiction
  · simp only [clockCost_none, clockCost_left]
    convert abs_threshold_rectangle_le (s none) a (parity (s (some false))) (parity b)
      using 1
    simp only [update_self, ne_eq, reduceCtorEq, not_false_eq_true, update_of_ne,
      Option.some.injEq, Bool.true_eq_false, threshold, parity, Fin.le_def]
    congr 1
    ring
  · simp only [clockCost_none, clockCost_right]
    convert abs_threshold_rectangle_le (s none) a (parity (s (some true))) (parity b)
      using 1
    simp only [update_self, ne_eq, reduceCtorEq, not_false_eq_true, update_of_ne,
      sub_self, add_zero, Option.some.injEq, Bool.false_eq_true, sub_zero,
      threshold, parity, Fin.le_def]
    congr 1
    ring
  · simp only [clockCost_none, clockCost_left]
    convert abs_threshold_rectangle_le (s none) b (parity a) (parity (s (some false)))
      using 1
    simp only [update_self, ne_eq, Option.some.injEq, Bool.true_eq_false,
      not_false_eq_true, update_of_ne, reduceCtorEq, add_sub_cancel_left,
      threshold, parity, Fin.le_def]
    congr 1
    ring
  · simp only [clockCost_left, clockCost_right]
    convert abs_threshold_rectangle_le (s (some false)) a (q (s (some true))) (q b)
      using 1
    simp only [update_self, ne_eq, Option.some.injEq, Bool.true_eq_false,
      not_false_eq_true, update_of_ne, sub_self, add_zero, Bool.false_eq_true,
      sub_zero, threshold, Fin.le_def]
    congr 1
    ring
  · simp only [clockCost_none, clockCost_right]
    convert abs_threshold_rectangle_le (s none) b (parity a) (parity (s (some true)))
      using 1
    simp only [sub_self, update_self, ne_eq, reduceCtorEq, not_false_eq_true,
      update_of_ne, Option.some.injEq, Bool.false_eq_true, zero_add, sub_zero,
      threshold, parity, Fin.le_def]
    congr 1
    ring
  · simp only [clockCost_left, clockCost_right]
    convert abs_threshold_rectangle_le (s (some false)) b (q a) (q (s (some true)))
      using 1
    simp only [sub_self, update_self, ne_eq, Option.some.injEq, Bool.true_eq_false,
      not_false_eq_true, update_of_ne, Bool.false_eq_true, zero_add, sub_zero,
      threshold, Fin.le_def]
    congr 1
    ring

/-- Every arbitrary-action rectangle of the modular threshold game has circulation at most
one in absolute value. -/
theorem hasFourCycleBound (m : ℕ) :
    (game m).toCostGame.HasFourCycleBound (fun _ _ => 1) :=
  clockGame_hasFourCycleBound (m := m) (r := 2 * m) id

/-- Any right-clock reading admits the same upper bound, even when the reading
does not determine the underlying parity or does not respect the order. -/
theorem clockPotential_isApproxPotential {m r : ℕ} (q : Fin r → Fin (2 * m)) :
    (clockGame q).toCostGame.IsApproxPotential (fun _ => (4 * (m : ℝ) - 1) / (6 * m))
      (clockPotential q) := by
  intro s i a
  have hm : 0 < m := by
    have h := (s (some false)).isLt
    omega
  let C := (4 * (m : ℝ) - 1) / (6 * m)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by positivity
  have hC0 : 0 ≤ C := div_nonneg (by linarith) (by positivity)
  have hC1 : C ≤ 1 := (div_le_iff₀ (by positivity)).2 (by linarith)
  rcases i with _ | (_ | _)
  · simp only [clockCost_none]
    have h₁ := thresholdPotential_first_error (α := 1 - C) (by linarith)
      (s none) a (parity (s (some false)))
    have h₂ := thresholdPotential_first_error (α := 1 - C) (by linarith)
      (s none) a (parity (s (some true)))
    have h := (abs_add_le _ _).trans (add_le_add h₁ h₂)
    convert h using 1 <;>
      simp [clockPotential, threshold, parity, C, -Fin.val_fin_le, Fin.le_def] <;>
      congr 1 <;> ring
  · simp only [clockCost_left]
    change |clockPotential q (update s (some false) a) - clockPotential q s -
      (threshold a (q (s (some true))) - threshold (s (some false)) (q (s (some true))))| ≤ C
    have h₁ := thresholdPotential_second_error (α := 1 - C) (by linarith)
      (s none) (parity (s (some false))) (parity a)
    have h₂ := thresholdPotential_first_error (α := 1 / 2) (by norm_num)
      (s (some false)) a (q (s (some true)))
    have h := (abs_add_le _ _).trans (add_le_add h₁ h₂)
    convert h using 1 <;> dsimp [clockPotential, C, update] <;>
      norm_num only [Nat.cast_ofNat, Nat.cast_mul] <;>
      (congr 1; field_simp [ne_of_gt hm0]; ring)
  · simp only [clockCost_right]
    have h₁ := thresholdPotential_second_error (α := 1 - C) (by linarith)
      (s none) (parity (s (some true))) (parity a)
    have h₂ := thresholdPotential_second_error (α := (1 / 2 : ℝ)) (by norm_num)
      (s (some false)) (q (s (some true))) (q a)
    have h := (abs_add_le _ _).trans (add_le_add h₁ h₂)
    convert h using 1 <;> dsimp [clockPotential, C, update] <;>
      norm_num only [Nat.cast_ofNat, Nat.cast_mul] <;>
      (congr 1; field_simp [ne_of_gt hm0]; ring)

/-- The displayed potential attains uniform unilateral error `(4 * m - 1) / (6 * m)`,
including deviations between nonconsecutive actions. At `m = 0`, no strategy profile exists,
so the bound is vacuous. -/
theorem isApproxPotential {m : ℕ} :
    (game m).toCostGame.IsApproxPotential (fun _ => (4 * (m : ℝ) - 1) / (6 * m))
      (potential m) :=
  clockPotential_isApproxPotential (m := m) (r := 2 * m) id

/-- One six-step block of the synchronized action cycle. The left comparison contributes
one extra unit of circulation exactly when the next even action exceeds the previous odd one. -/
private theorem six_step_bound {m : ℕ} {ε : ℝ}
    {Φ : (∀ i, Strategy m i) → ℝ}
    (hΦ : (game m).toCostGame.IsApproxPotential (fun _ => ε) Φ)
    (p e o : Fin (2 * m)) (hp : p.val % 2 = 1) (he : e.val % 2 = 0)
    (heo : e.val < o.val) :
    Φ (profile 1 o o) - Φ (profile 1 p p) + 4 -
      (if e.val ≤ p.val then 1 else 0) ≤ 6 * ε := by
  have h₀ : Φ (profile 0 p p) - Φ (profile 1 p p) ≤ ε := by
    have h := (abs_le.mp (hΦ (profile 1 p p) none 0)).2
    simp only [update_profile_none, cost_none] at h
    simpa [profile, hp] using h
  have h₁ : Φ (profile 0 e p) - Φ (profile 0 p p) -
      ((if e.val ≤ p.val then 1 else 0) - 1) ≤ ε := by
    have h := (abs_le.mp (hΦ (profile 0 p p) (some false) e)).2
    simp only [update_profile_left, cost_left] at h
    simpa [profile] using h
  have h₂ : Φ (profile 0 e e) - Φ (profile 0 e p) ≤ ε := by
    have h := (abs_le.mp (hΦ (profile 0 e p) (some true) e)).2
    simpa only [update_profile_right, cost_right, sub_self, sub_zero] using h
  have h₃ : Φ (profile 1 e e) - Φ (profile 0 e e) + 2 ≤ ε := by
    have h := (abs_le.mp (hΦ (profile 0 e e) none 1)).2
    simp only [update_profile_none, cost_none] at h
    norm_num [profile, he] at h
    linarith only [h]
  have h₄ : Φ (profile 1 o e) - Φ (profile 1 e e) + 1 ≤ ε := by
    have h := (abs_le.mp (hΦ (profile 1 e e) (some false) o)).2
    simp only [update_profile_left, cost_left] at h
    simpa [profile, not_le_of_gt heo, -Fin.val_fin_le] using h
  have h₅ : Φ (profile 1 o o) - Φ (profile 1 o e) ≤ ε := by
    have h := (abs_le.mp (hΦ (profile 1 o e) (some true) o)).2
    simpa only [update_profile_right, cost_right, sub_self, sub_zero] using h
  linarith only [h₀, h₁, h₂, h₃, h₄, h₅]

/-- Every approximate potential for the modular threshold game has uniform error at least
the stated value. The proof follows a closed walk of `6 * m` unilateral moves whose cost
circulation is `-(4 * m - 1)`. -/
theorem error_ge_of_isApproxPotential {m : ℕ} (hm : 0 < m) {ε : ℝ}
    {Φ : (∀ i, Strategy m i) → ℝ}
    (hΦ : (game m).toCostGame.IsApproxPotential (fun _ => ε) Φ) :
    (4 * (m : ℝ) - 1) / (6 * m) ≤ ε := by
  let odd (r : ℕ) (hr : r < m) : Fin (2 * m) := ⟨2 * r + 1, by omega⟩
  let even (r : ℕ) (hr : r < m) : Fin (2 * m) := ⟨2 * r, by omega⟩
  let diagonal (r : ℕ) (hr : r < m) := profile 1 (odd r hr) (odd r hr)
  have hstep (r : ℕ) (hr : r + 1 < m) :
      Φ (diagonal (r + 1) hr) - Φ (diagonal r (by omega)) + 4 ≤ 6 * ε := by
    have h := six_step_bound hΦ (odd r (by omega)) (even (r + 1) hr)
      (odd (r + 1) hr) (by dsimp [odd]; omega) (by dsimp [even]; omega)
      (by dsimp [even, odd]; omega)
    have he : ¬2 * (r + 1) ≤ 2 * r + 1 := by omega
    simpa [diagonal, odd, even, he] using h
  have hchain : ∀ r (hr : r < m),
      Φ (diagonal r hr) - Φ (diagonal 0 hm) + 4 * (r : ℝ) ≤ 6 * r * ε := by
    intro r
    induction r with
    | zero =>
        intro hr
        simp
    | succ r ih =>
        intro hr
        have hi := ih (by omega)
        have hs := hstep r hr
        rw [Nat.cast_succ]
        nlinarith only [hi, hs]
  have hlast : m - 1 < m := by omega
  have hwrap : Φ (diagonal 0 hm) - Φ (diagonal (m - 1) hlast) + 3 ≤ 6 * ε := by
    have h := six_step_bound hΦ (odd (m - 1) hlast) (even 0 hm) (odd 0 hm)
      (by dsimp [odd]; omega) (by simp [even]) (by simp [even, odd])
    norm_num [diagonal, odd, even] at h ⊢
    linarith only [h]
  have htotal := hchain (m - 1) hlast
  have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
  rw [hcast] at htotal
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  apply (div_le_iff₀ (show (0 : ℝ) < 6 * m by positivity)).2
  nlinarith only [hwrap, htotal]

/-- If every left-clock bin `i` has a right-clock representative `c` with constant parity shift
`d` (`q c = i` and `c.val % 2 = (i.val + d) % 2`), then the upper bound `(4 * m - 1) / (6 * m)`
is sharp. Both parity-preserving (`d = 0`) and parity-reversing (`d = 1`) sections force equality,
and unselected right-clock actions need not respect parity. -/
theorem exists_clockPotential_iff {m r : ℕ} (hm : 0 < m)
    (q : Fin r → Fin (2 * m))
    (hsec : ∃ d : ℕ, ∀ i : Fin (2 * m), ∃ c : Fin r, q c = i ∧ c.val % 2 = (i.val + d) % 2)
    (ε : ℝ) :
    (∃ Φ, (clockGame q).toCostGame.IsApproxPotential (fun _ => ε) Φ) ↔
      (4 * (m : ℝ) - 1) / (6 * m) ≤ ε := by
  refine ⟨fun ⟨Φ, hΦ⟩ => ?_, fun hε =>
    ⟨clockPotential q, fun s i a => (clockPotential_isApproxPotential q s i a).trans hε⟩⟩
  rcases hsec with ⟨d, hsec⟩
  choose e he hp using hsec
  rcases Nat.mod_two_eq_zero_or_one d with hd | hd
  · let f : ∀ i, Strategy m i → ClockStrategy m r i
      | none => id
      | some false => id
      | some true => e
    refine error_ge_of_isApproxPotential hm (Φ := fun s => Φ (fun j => f j (s j))) ?_
    intro s i a
    have hc (t : ∀ i, Strategy m i) :
        (clockGame q).toCostGame.cost i (fun j => f j (t j)) = (game m).toCostGame.cost i t := by
      rcases i with _ | (_ | _)
      · have := hp (t (some true))
        simp only [clockCost_none, cost_none, f, id_eq,
          show (e (t (some true))).val % 2 = (t (some true)).val % 2 by omega]
      · simp only [clockCost_left, cost_left, f, id_eq, he]
      · rw [clockCost_right, cost_right]
    simpa only [show update (fun j => f j (s j)) i (f i a) = fun j => f j (update s i a j) from
      funext fun j => (apply_update f s i a j).symm, hc] using hΦ (fun j => f j (s j)) i (f i a)
  · let rev (x : Fin (2 * m)) : Fin (2 * m) := ⟨2 * m - 1 - x.val, by omega⟩
    let decRev (x : Fin (2 * m)) : Fin (2 * m) :=
      if h : x.val + 1 < 2 * m then ⟨2 * m - 2 - x.val, by omega⟩ else ⟨2 * m - 1, by omega⟩
    let f : ∀ i, Strategy m i → ClockStrategy m r i
      | none => id
      | some false => rev
      | some true => fun c => e (decRev c)
    refine error_ge_of_isApproxPotential hm
      (Φ := fun s => -Φ (fun j => f j (s j)) - 2 * ((s none).val : ℝ)) ?_
    intro s i a
    have h := hΦ (fun j => f j (s j)) i (f i a)
    rw [show update (fun j => f j (s j)) i (f i a) = fun j => f j (update s i a j) from
      funext fun j => (apply_update f s i a j).symm, ← abs_neg] at h
    refine (congrArg abs ?_).le.trans h
    rcases i with _ | (_ | _)
    · have hflip (u : Fin 2) (x : ℕ) : (if u.val ≤ (x + 1) % 2 then (1 : ℝ) else 0) =
          2 - (u.val : ℝ) - (if u.val ≤ x % 2 then 1 else 0) := by
        rcases (show u.val = 0 ∨ u.val = 1 by omega) with hu | hu <;>
          simp only [hu] <;> split_ifs <;> norm_num <;> omega
      have hb : (2 * m - 1 - (s (some false)).val) % 2 = ((s (some false)).val + 1) % 2 := by omega
      have hc : (e (decRev (s (some true)))).val % 2 = ((s (some true)).val + 1) % 2 := by
        have := hp (decRev (s (some true)))
        dsimp only [decRev] at this ⊢
        split_ifs at this ⊢ <;> dsimp only at this ⊢ <;> omega
      simp only [clockCost_none, cost_none, f, rev, id_eq, update_self, update_of_ne,
        ne_eq, reduceCtorEq, not_false_eq_true, hb, hc, hflip]
      ring
    · have hrev (b c : Fin (2 * m)) : (if (rev b).val ≤ (decRev c).val then (1 : ℝ) else 0) =
          (if c.val + 1 < 2 * m then 1 else 2) - (if b.val ≤ c.val then 1 else 0) := by
        dsimp only [rev, decRev]
        by_cases hlt : c.val + 1 < 2 * m <;>
          simp only [hlt, ↓reduceDIte, ↓reduceIte] <;> split_ifs <;> norm_num <;> omega
      simp only [clockCost_left, cost_left, f, update_self, update_of_ne, ne_eq, reduceCtorEq,
        not_false_eq_true, Option.some.injEq, Bool.true_eq_false, he, hrev]
      ring
    · simp only [clockCost_right, cost_right, update_of_ne (by decide : none ≠ some true)]
      ring

/-- A uniform potential-error budget is feasible exactly when it is at least the sharp value. -/
theorem exists_isApproxPotential_iff {m : ℕ} (hm : 0 < m) (ε : ℝ) :
    (∃ Φ, (game m).toCostGame.IsApproxPotential (fun _ => ε) Φ) ↔
      (4 * (m : ℝ) - 1) / (6 * m) ≤ ε :=
  exists_clockPotential_iff hm id ⟨0, fun i => ⟨i, rfl, rfl⟩⟩ ε

/-- A right clock subdividing each of the `2 * m` left-clock bins into `k > 0` ticks, compared
by integer division, has the same sharp uniform potential error `(4 * m - 1) / (6 * m)`. -/
theorem exists_refinedClockPotential_iff {m k : ℕ} (hm : 0 < m) (hk : 0 < k) (ε : ℝ) :
    (∃ Φ, (clockGame (m := m) (r := 2 * m * k)
        (fun c => ⟨c.val / k, (Nat.div_lt_iff_lt_mul hk).2 c.isLt⟩)).toCostGame.IsApproxPotential
      (fun _ => ε) Φ) ↔
      (4 * (m : ℝ) - 1) / (6 * m) ≤ ε := by
  let δ (i : Fin (2 * m)) := if k * i.val % 2 = i.val % 2 then 0 else 1
  have hd (i) : δ i < k := by
    dsimp only [δ]
    split_ifs with h
    · exact hk
    · have hk1 : k ≠ 1 := by
        intro h1
        subst h1
        exact h (by simp)
      omega
  refine exists_clockPotential_iff hm _ ⟨0, fun i => ?_⟩ ε
  refine ⟨⟨k * i.val + δ i, ?_⟩, Fin.ext ?_, ?_⟩
  · have h := Nat.mul_le_mul_right k (show i.val + 1 ≤ 2 * m from i.isLt)
    have hmul : k * i.val = i.val * k := Nat.mul_comm k i.val
    have := hd i
    rw [Nat.add_mul, one_mul] at h
    omega
  · change (k * i.val + δ i) / k = i.val
    rw [Nat.mul_add_div hk, Nat.div_eq_of_lt (hd i), Nat.add_zero]
  · change (k * i.val + δ i) % 2 = (i.val + 0) % 2
    dsimp only [δ]
    split_ifs <;> omega

-- Concrete non-vacuity and separation witness: `(2, 4, 8)` refined modular clock (`m = 2, k = 2`),
-- where every comparison bin contains both parities, attains `7 / 12` and refutes `1 / 2`.
private example :
    let q : Fin (2 * 2 * 2) → Fin (2 * 2) := fun c => ⟨c.val / 2, by omega⟩
    (clockGame q).toCostGame.HasFourCycleBound (fun _ _ => 1) ∧
      (clockGame q).toCostGame.IsApproxPotential (fun _ => (7 / 12 : ℝ)) (clockPotential q) ∧
      ¬ ∃ Φ, (clockGame q).toCostGame.IsApproxPotential (fun _ => (1 / 2 : ℝ)) Φ := by
  intro q
  refine ⟨clockGame_hasFourCycleBound q, ?_, ?_⟩
  · convert clockPotential_isApproxPotential q using 1
    norm_num
  · rw [exists_refinedClockPotential_iff (m := 2) (k := 2) (by decide) (by decide)]
    norm_num

-- Concrete odd-period parity-reversing witness: `(2, 4, 7)` with `q c = c / 2` has no
-- parity-preserving section (bin `3` contains only `6`), yet `d = 1` forces optimal error `7 / 12`.
private example :
    let q : Fin 7 → Fin (2 * 2) := fun c => ⟨c.val / 2, by omega⟩
    ¬ ∃ Φ, (clockGame q).toCostGame.IsApproxPotential (fun _ => (1 / 2 : ℝ)) Φ := by
  intro q
  rw [exists_clockPotential_iff (m := 2) (by decide) q ⟨1, fun i =>
    ⟨⟨2 * i.val + 1 - i.val % 2, by omega⟩, Fin.ext (show (2 * i.val + 1 - i.val % 2) / 2 = i.val
      by omega), show (2 * i.val + 1 - i.val % 2) % 2 = (i.val + 1) % 2 by omega⟩⟩]
  norm_num

-- Boundary witness for `0 < k` in `exists_refinedClockPotential_iff`: at `k = 0`, no strategy
-- profile exists, so even `-1` is vacuously feasible.
private example :
    let q : Fin (2 * 1 * 0) → Fin (2 * 1) := Fin.elim0
    ∃ Φ, (clockGame q).toCostGame.IsApproxPotential (fun _ => (-1 : ℝ)) Φ := by
  intro q
  refine ⟨fun _ => 0, fun s => Fin.elim0 (s (some true))⟩

end Cslib.GameTheory.PolymatrixGame.ModularThreshold
