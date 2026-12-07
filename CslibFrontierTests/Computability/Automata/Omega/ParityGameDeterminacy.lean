/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Automata.Omega.ParityGameDeterminacy
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Concrete witnesses for `ParityGameDeterminacy`

Exercises the headline definitions and theorems of
`CslibFrontier.Computability.Automata.Omega.ParityGameDeterminacy` under strict `0 ℝ / 0 ℂ`:

1. Concrete 4-vertex parity game (`sampleGame`) with priorities `![2, 1, 3, 0]` where Even wins
   `{0, 1}` and Odd wins `{2, 3}`, verified by executable `zielonkaEven`, `mem_zielonkaEven_iff`,
   `positional_determinacy`, `verifyEvenCert`, `verifyOddCert`,
   `mem_winEven_iff_smallProgressMeasure`, `posWinsEvenFrom_iff_strategyMeasure`, and
   `witness_certificate_dichotomy`.
2. Empty-arena (`Fin 0`) boundary checks.
-/

assert_not_exists Real
assert_not_exists Complex

public section

namespace CslibFrontierTests.Computability.Automata.Omega.ParityGameDeterminacy

open Finset Cslib.Automata.Omega

/-! ### 1. Concrete 4-vertex parity game (`winEven = {0, 1}`, `winOdd = {2, 3}`) -/

/-- Decidable adjacency matrix for `sampleGame`. -/
@[expose] def sampleAdjBool (u v : Fin 4) : Bool :=
  match u.val, v.val with
  | 0, 1 => true
  | 0, 2 => true
  | 1, 0 => true
  | 2, 3 => true
  | 3, 2 => true
  | 3, 0 => true
  | _, _ => false

/-- Four-vertex parity game with priorities `![2, 1, 3, 0]`:
* `0` (Even, prio `2`) can move to `1` or `2`;
* `1` (Odd, prio `1`) is forced back to `0` (so Even wins `{0, 1}` via the `0 ↔ 1` max-2 cycle);
* `2` (Even, prio `3`) is forced to `3`;
* `3` (Odd, prio `0`) can move to `2` or `0` (so Odd wins `{2, 3}` via the `2 ↔ 3` max-3 cycle). -/
@[expose] def sampleGame : ParityGame (Fin 4) where
  adj u v := sampleAdjBool u v = true
  sinkFree u := by
    fin_cases u
    · exact ⟨1, rfl⟩
    · exact ⟨0, rfl⟩
    · exact ⟨3, rfl⟩
    · exact ⟨2, rfl⟩
  owner := ![true, false, true, false]
  prio := ![2, 1, 3, 0]

instance instDecidableRelSampleGameAdj : DecidableRel sampleGame.adj := fun u v =>
  inferInstanceAs (Decidable (sampleAdjBool u v = true))

/-- Concrete positional winning strategy for Even on `sampleGame` (`0 → 1`, `2 → 3`). -/
@[expose] def sampleEvenStrat : PosStrategy (Fin 4) := ![1, 0, 3, 2]

/-- Concrete Jurdziński small progress measure (`h = 2`) certifying `0, 1 ∈ sampleGame.winEven`:
`μ(0) = some ![0, 0]`, `μ(1) = some ![1, 0]`, `μ(2) = none`, `μ(3) = none`. -/
@[expose] def sampleEvenCert : SmallMeasure (Fin 4) 2
  | ⟨0, _⟩ => some ![⟨0, by decide⟩, ⟨0, by decide⟩]
  | ⟨1, _⟩ => some ![⟨1, by decide⟩, ⟨0, by decide⟩]
  | ⟨2, _⟩ => none
  | ⟨3, _⟩ => none

/-- Concrete dual Jurdziński small progress measure (`h + 1 = 3`, priorities shifted to
`![3, 2, 4, 1]`) certifying `2, 3 ∈ sampleGame.winOdd`:
`μ(2) = some ![0, 0, 0]`, `μ(3) = some ![1, 0, 0]`, `μ(0) = none`, `μ(1) = none`. -/
@[expose] def sampleOddCert : SmallMeasure (Fin 4) 3
  | ⟨0, _⟩ => none
  | ⟨1, _⟩ => none
  | ⟨2, _⟩ => some ![⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩]
  | ⟨3, _⟩ => some ![⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩]

/-- Concrete Jurdziński certificate witnesses: `sampleEvenCert` passes `verifyEvenCert` on `0, 1`
and satisfies `IsStrategyMeasure` for `sampleEvenStrat`, while `sampleOddCert` passes
`verifyOddCert` on `2, 3`, plus the concrete bit-length bound. -/
theorem witness_sampleGame_jurd_certs :
    sampleGame.verifyEvenCert 2 0 sampleEvenCert = true ∧
    sampleGame.verifyEvenCert 2 1 sampleEvenCert = true ∧
    sampleGame.verifyOddCert 2 2 sampleOddCert = true ∧
    sampleGame.verifyOddCert 2 3 sampleOddCert = true ∧
    sampleGame.PosWinsEvenFrom sampleEvenStrat 0 ∧
    sampleGame.PosWinsEvenFrom sampleEvenStrat 1 ∧
    Nat.clog 2 (Fintype.card (SmallMeasure (Fin 4) 2)) ≤
      Fintype.card (Fin 4) * (2 * Nat.clog 2 (Fintype.card (Fin 4) + 1) + 1) := by
  have hPrio : ∀ u : Fin 4, sampleGame.prio u < 2 * 2 := fun u => by fin_cases u <;> decide
  have hE0 : sampleGame.verifyEvenCert 2 0 sampleEvenCert = true := by decide
  have hE1 : sampleGame.verifyEvenCert 2 1 sampleEvenCert = true := by decide
  have hO2 : sampleGame.verifyOddCert 2 2 sampleOddCert = true := by decide
  have hO3 : sampleGame.verifyOddCert 2 3 sampleOddCert = true := by decide
  have hleg : sampleGame.IsLegalPos true sampleEvenStrat := fun u ho => by
    fin_cases u <;> simp only [sampleGame, sampleEvenStrat] at ho ⊢ <;> decide
  have hstrat : sampleGame.IsStrategyMeasure 2 sampleEvenStrat sampleEvenCert := fun u => by
    fin_cases u
    · change ProgStep 2 (sampleEvenCert.valAt 0) (sampleEvenCert.valAt 1)
      rw [← progStepBool_eq_true_iff]
      decide
    · intro v hadj
      fin_cases v <;> simp only [sampleGame, sampleAdjBool] at hadj <;> try contradiction
      change ProgStep 1 (sampleEvenCert.valAt 1) (sampleEvenCert.valAt 0)
      rw [← progStepBool_eq_true_iff]
      decide
    · change ProgStep 3 (sampleEvenCert.valAt 2) (sampleEvenCert.valAt 3)
      rw [← progStepBool_eq_true_iff]
      decide
    · intro v hadj
      fin_cases v <;> simp only [sampleGame, sampleAdjBool] at hadj <;> try contradiction
      · change ProgStep 0 (sampleEvenCert.valAt 3) (sampleEvenCert.valAt 0)
        rw [← progStepBool_eq_true_iff]
        decide
      · change ProgStep 0 (sampleEvenCert.valAt 3) (sampleEvenCert.valAt 2)
        rw [← progStepBool_eq_true_iff]
        decide
  have hw0 : sampleGame.PosWinsEvenFrom sampleEvenStrat 0 :=
    (sampleGame.posWinsEvenFrom_iff_strategyMeasure hPrio sampleEvenStrat 0).mpr
      ⟨hleg, sampleEvenCert, hstrat, rfl⟩
  have hw1 : sampleGame.PosWinsEvenFrom sampleEvenStrat 1 :=
    (sampleGame.posWinsEvenFrom_iff_strategyMeasure hPrio sampleEvenStrat 1).mpr
      ⟨hleg, sampleEvenCert, hstrat, rfl⟩
  obtain ⟨_, _, _, hbits⟩ := sampleGame.witness_certificate_dichotomy hPrio 0
  exact ⟨hE0, hE1, hO2, hO3, hw0, hw1, hbits⟩

/-- Zielonka solver computes the exact winning partition `({0, 1}, {2, 3})` on `sampleGame`,
and agrees with `winEven`, `winOdd`, and the Jurdziński certificates. -/
theorem witness_sampleGame_zielonka :
    sampleGame.zielonkaEven = ({0, 1} : Finset (Fin 4)) ∧
    (sampleGame.zielonkaOn univ).2 = ({2, 3} : Finset (Fin 4)) ∧
    (0 : Fin 4) ∈ sampleGame.winEven ∧
    (1 : Fin 4) ∈ sampleGame.winEven ∧
    (2 : Fin 4) ∈ sampleGame.winOdd ∧
    (3 : Fin 4) ∈ sampleGame.winOdd := by
  have hPrio : ∀ u : Fin 4, sampleGame.prio u < 2 * 2 := fun u => by fin_cases u <;> decide
  obtain ⟨hE0, hE1, hO2, hO3, _, _, _⟩ := witness_sampleGame_jurd_certs
  obtain ⟨hd0E, _, _, _⟩ := sampleGame.witness_certificate_dichotomy hPrio 0
  obtain ⟨hd1E, _, _, _⟩ := sampleGame.witness_certificate_dichotomy hPrio 1
  obtain ⟨_, hd2O, _, _⟩ := sampleGame.witness_certificate_dichotomy hPrio 2
  obtain ⟨_, hd3O, _, _⟩ := sampleGame.witness_certificate_dichotomy hPrio 3
  have h0E : (0 : Fin 4) ∈ sampleGame.winEven := hd0E.mpr ⟨sampleEvenCert, hE0⟩
  have h1E : (1 : Fin 4) ∈ sampleGame.winEven := hd1E.mpr ⟨sampleEvenCert, hE1⟩
  have h2O : (2 : Fin 4) ∈ sampleGame.winOdd := hd2O.mpr ⟨sampleOddCert, hO2⟩
  have h3O : (3 : Fin 4) ∈ sampleGame.winOdd := hd3O.mpr ⟨sampleOddCert, hO3⟩
  obtain ⟨hdisj, _, _, _⟩ := sampleGame.positional_determinacy
  have h2nE : (2 : Fin 4) ∉ sampleGame.winEven := fun h => Set.disjoint_left.mp hdisj h h2O
  have h3nE : (3 : Fin 4) ∉ sampleGame.winEven := fun h => Set.disjoint_left.mp hdisj h h3O
  have h0nO : (0 : Fin 4) ∉ sampleGame.winOdd := fun h => Set.disjoint_left.mp hdisj h0E h
  have h1nO : (1 : Fin 4) ∉ sampleGame.winOdd := fun h => Set.disjoint_left.mp hdisj h1E h
  have hzE : sampleGame.zielonkaEven = ({0, 1} : Finset (Fin 4)) := by
    ext v
    rw [(sampleGame.mem_zielonkaEven_iff v).1]
    fin_cases v
    · exact iff_of_true h0E (by decide)
    · exact iff_of_true h1E (by decide)
    · exact iff_of_false h2nE (by decide)
    · exact iff_of_false h3nE (by decide)
  have hzO : (sampleGame.zielonkaOn univ).2 = ({2, 3} : Finset (Fin 4)) := by
    ext v
    rw [(sampleGame.mem_zielonkaEven_iff v).2]
    fin_cases v
    · exact iff_of_false h0nO (by decide)
    · exact iff_of_false h1nO (by decide)
    · exact iff_of_true h2O (by decide)
    · exact iff_of_true h3O (by decide)
  exact ⟨hzE, hzO, h0E, h1E, h2O, h3O⟩

/-- Concrete play-duality and `limSupPrio` check on the alternating `0 ↔ 1` Even-winning play
and the `2 ↔ 3` Odd-winning play in `sampleGame`. -/
theorem witness_sampleGame_plays :
    let πE : ℕ → Fin 4 := fun k => if k % 2 = 0 then 0 else 1
    let πO : ℕ → Fin 4 := fun k => if k % 2 = 0 then 2 else 3
    sampleGame.EvenWinsPlay πE ∧
    ¬ sampleGame.OddWinsPlay πE ∧
    sampleGame.OddWinsPlay πO ∧
    sampleGame.dual.EvenWinsPlay πO := by
  intro πE πO
  have hE : sampleGame.EvenWinsPlay πE := by
    refine ⟨2, ⟨1, rfl⟩, fun N => ⟨2 * N, by omega, by simp [πE, sampleGame]⟩,
      0, fun k _ => ?_⟩
    by_cases hk : k % 2 = 0 <;> simp [πE, hk, sampleGame]
  have hO : sampleGame.OddWinsPlay πO := by
    refine ⟨3, ⟨1, rfl⟩, fun N => ⟨2 * N, by omega, by simp [πO, sampleGame]⟩,
      0, fun k _ => ?_⟩
    by_cases hk : k % 2 = 0 <;> simp [πO, hk, sampleGame]
  obtain ⟨_, _, hnotO⟩ := sampleGame.evenWinsPlay_iff_limSup_and_not_odd πE
  exact ⟨hE, hnotO.mp hE, hO, (sampleGame.dual_evenWinsPlay_iff πO).mpr hO⟩

/-! ### 2. Boundary check on the empty arena (`Fin 0`, `h = 0`) -/

/-- Empty parity game on `Fin 0`. -/
@[expose] def emptyGame : ParityGame (Fin 0) where
  adj u := Fin.elim0 u
  sinkFree u := Fin.elim0 u
  owner u := Fin.elim0 u
  prio u := Fin.elim0 u

instance instDecidableRelEmptyGameAdj : DecidableRel emptyGame.adj := fun u => Fin.elim0 u

/-- Empty-arena (`|V| = 0`, `h = 0`) boundary check for `zielonkaEven` and
`positional_determinacy`. -/
theorem witness_emptyGame :
    emptyGame.zielonkaEven = ∅ ∧
    Disjoint emptyGame.winEven emptyGame.winOdd ∧
    emptyGame.winEven ∪ emptyGame.winOdd = Set.univ := by
  obtain ⟨hdisj, hunion, _, _⟩ := emptyGame.positional_determinacy
  exact ⟨eq_empty_of_isEmpty _, hdisj, hunion⟩

end CslibFrontierTests.Computability.Automata.Omega.ParityGameDeterminacy
