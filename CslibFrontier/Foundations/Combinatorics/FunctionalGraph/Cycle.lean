/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.FunctionalGraph
public import CslibFrontier.Foundations.Combinatorics.FunctionalGraph.Checkpoints
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Order.Bounds.Basic

/-!
# Canonical cycles in finite functional graphs

Every orbit of a map on a finite type ends in a cycle (`cycleSet`), the same for all states of
the orbit (`cycleSet_iterate`). Past the transient, two times give the same state exactly when
they agree modulo the cycle length (`iterate_eq_iterate_iff_modEq`). Given a linear order on the
states, the least state of the cycle
is a canonical representative (`canonicalCycle`): a periodic state is reachable from `x` exactly
when the two have the same representative (`exists_iterate_eq_iff_canonicalCycle_eq`). The first
visit to the representative (`canonicalTime`) occurs before the number of states, and before the
cycle length for a periodic state; the phase of a state on its cycle is the negative of that
time modulo the cycle length (`phase`).

These labels depend only on the map and the order, not on any representation of the states.

## Main definitions

* `Cslib.FunctionalGraph.cycleSet`: the eventual cycle.
* `Cslib.FunctionalGraph.canonicalCycle`: its least state.
* `Cslib.FunctionalGraph.canonicalTime`: the first visit to that state.
* `Cslib.FunctionalGraph.phase`: the position on the cycle.
* `Cslib.FunctionalGraph.activeVertices`: deep transient states and states of long cycles.
* `Cslib.FunctionalGraph.cycleSpectrum`: the finite set of cycle lengths of `f`.

## Main results

* `Cslib.FunctionalGraph.iterate_eq_iterate_iff_modEq`: equality past the transient.
* `Cslib.FunctionalGraph.mem_cycleSet_iff`: the cycle is the periodic orbit reached.
* `Cslib.FunctionalGraph.exists_iterate_eq_iff_canonicalCycle_eq`: reachability of periodic
  states.
* `Cslib.FunctionalGraph.transientDepth_le_canonicalTime`,
  `Cslib.FunctionalGraph.canonicalTime_lt_card`,
  `Cslib.FunctionalGraph.canonicalTime_lt_cycleLength`: bounds on the first visit.
* `Cslib.FunctionalGraph.exists_active_checkpoints`: checkpoints charged to the active set.
* `Cslib.FunctionalGraph.iterate_add_cycleLength_mul`,
  `Cslib.FunctionalGraph.iterate_eq_card_add_mod`: exponent reduction past `Fintype.card α`.
* `Cslib.FunctionalGraph.cycle_test_iff`, `Cslib.FunctionalGraph.spectrum_test`,
  `Cslib.FunctionalGraph.cycleSpectrum_test`, `Cslib.FunctionalGraph.injective_cycle_test_iff`,
  `Cslib.FunctionalGraph.injective_spectrum_test`,
  `Cslib.FunctionalGraph.perm_symm_eq_iterate`: cycle-spectrum tests and permutation inversion.
* `Cslib.FunctionalGraph.canonicalTime_apply`,
  `Cslib.FunctionalGraph.iterate_eq_canonical_iff`: canonical hitting-time and phase identities.

## References

* Adapted from lean/Proofs/{CycleLabels,ActiveCheckpoints,Spectrum,PhaseIdentities}.lean in
  [S. Schlesinger,
  *Square-root circuit bounds for iterated functions*][Schlesinger2026IteratedFunctions].
-/

@[expose] public section

namespace Cslib.FunctionalGraph

open Function

universe u
section Canonical

variable {α : Type u} [Finite α] (f : α → α)

omit [Finite α] in
/-- Periodic points reached at different times along one orbit have the same minimal period. -/
theorem minimalPeriod_eq_of_periodic_iterates (x : α) {a b : ℕ}
    (ha : f^[a] x ∈ periodicPts f) (hb : f^[b] x ∈ periodicPts f) :
    minimalPeriod f (f^[a] x) = minimalPeriod f (f^[b] x) := by
  rcases le_total a b with h | h <;> obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  · rw [Nat.add_comm, iterate_add_apply, minimalPeriod_apply_iterate ha]
  · rw [Nat.add_comm, iterate_add_apply, minimalPeriod_apply_iterate hb]

/-- Advancing along the orbit does not change the cycle length. -/
@[simp] theorem cycleLength_iterate (x : α) (t : ℕ) :
    cycleLength f (f^[t] x) = cycleLength f x := by
  rw [cycleLength, ← iterate_add_apply]
  exact minimalPeriod_eq_of_periodic_iterates f x
    (iterate_add_apply f _ t x ▸ iterate_transientDepth_mem_periodicPts f _)
    (iterate_transientDepth_mem_periodicPts f x)

/-- Every periodic state on the orbit of `x` has the cycle length of `x` as minimal period. -/
theorem minimalPeriod_at_periodic_iterate (x : α) {t : ℕ}
    (ht : f^[t] x ∈ periodicPts f) :
    minimalPeriod f (f^[t] x) = cycleLength f x :=
  minimalPeriod_eq_of_periodic_iterates f x ht (iterate_transientDepth_mem_periodicPts f x)

/-- Past the transient, two times give the same state exactly when they agree modulo the cycle
length. -/
theorem iterate_eq_iterate_iff_modEq (x : α) {a b : ℕ}
    (ha : transientDepth f x ≤ a) (hb : transientDepth f x ≤ b) :
    f^[a] x = f^[b] x ↔ a ≡ b [MOD cycleLength f x] := by
  set μ := transientDepth f x
  set ell := cycleLength f x
  have hreduce {c : ℕ} (hc : μ ≤ c) : f^[c] x = f^[(c - μ) % ell] (f^[μ] x) := by
    rw [(isPeriodicPt_cycleLength f x).iterate_mod_apply, ← iterate_add_apply,
      Nat.sub_add_cancel hc]
  rw [hreduce ha, hreduce hb, iterate_eq_iterate_iff_of_lt_minimalPeriod (f := f) (x := f^[μ] x)
    (m := (a - μ) % ell) (n := (b - μ) % ell)
    (Nat.mod_lt _ (cycleLength_pos f x)) (Nat.mod_lt _ (cycleLength_pos f x))]
  exact ⟨fun h => by simpa only [Nat.sub_add_cancel ha, Nat.sub_add_cancel hb] using
    (show (a - μ) ≡ (b - μ) [MOD ell] from h).add_right μ, fun h => h.sub ha hb .rfl⟩

open scoped Classical in
/-- The eventual cycle of `x`, as a finite set. -/
noncomputable def cycleSet (x : α) : Finset α :=
  (periodicOrbit f (f^[transientDepth f x] x)).toFinset

/-- The eventual cycle of `x` is the periodic orbit of the state at its transient depth. -/
@[simp] theorem mem_cycleSet_iff (x y : α) :
    y ∈ cycleSet f x ↔ y ∈ periodicOrbit f (f^[transientDepth f x] x) := by
  classical
  exact Multiset.mem_toFinset

/-- The eventual cycle is nonempty. -/
theorem cycleSet_nonempty (x : α) : (cycleSet f x).Nonempty :=
  ⟨_, (mem_cycleSet_iff f x _).mpr
    (self_mem_periodicOrbit (iterate_transientDepth_mem_periodicPts f x))⟩

/-- Advancing along the orbit does not change the eventual cycle. -/
@[simp] theorem cycleSet_iterate (x : α) (t : ℕ) : cycleSet f (f^[t] x) = cycleSet f x := by
  have ha : f^[transientDepth f (f^[t] x) + t] x ∈ periodicPts f :=
    iterate_add_apply f _ t x ▸ iterate_transientDepth_mem_periodicPts f _
  have hb := iterate_transientDepth_mem_periodicPts f x
  unfold cycleSet
  rw [← iterate_add_apply]
  rcases le_total (transientDepth f (f^[t] x) + t) (transientDepth f x) with h | h <;>
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h
  · rw [hd, Nat.add_comm _ d, iterate_add_apply f d, periodicOrbit_apply_iterate_eq ha]
  · rw [hd, Nat.add_comm _ d, iterate_add_apply f d, periodicOrbit_apply_iterate_eq hb]

/-- Every state on the eventual cycle of `x` is periodic and reachable from `x`. -/
theorem cycleSet_spec {x y : α} (hy : y ∈ cycleSet f x) :
    y ∈ periodicPts f ∧ ∃ t, f^[t] x = y := by
  obtain ⟨n, rfl⟩ := (mem_periodicOrbit_iff (iterate_transientDepth_mem_periodicPts f x)).mp
    ((mem_cycleSet_iff f x y).mp hy)
  obtain ⟨p, hp, hper⟩ := mem_periodicPts.mp (iterate_transientDepth_mem_periodicPts f x)
  exact ⟨mk_mem_periodicPts hp (hper.apply_iterate n), n + _, iterate_add_apply _ _ _ _⟩

variable [LinearOrder α]

/-- The least element of the eventual cycle in the chosen state order. -/
noncomputable def canonicalCycle (x : α) : α := (cycleSet f x).min' (cycleSet_nonempty f x)

/-- The canonical representative lies on the eventual cycle. -/
theorem canonicalCycle_mem (x : α) : canonicalCycle f x ∈ cycleSet f x :=
  Finset.min'_mem _ _

/-- The canonical representative is at most every state of the eventual cycle. -/
theorem canonicalCycle_le (x : α) {y : α} (hy : y ∈ cycleSet f x) : canonicalCycle f x ≤ y :=
  Finset.min'_le _ _ hy

/-- Advancing along the orbit does not change the canonical representative. -/
@[simp] theorem canonicalCycle_iterate (x : α) (t : ℕ) :
    canonicalCycle f (f^[t] x) = canonicalCycle f x := by
  simp only [canonicalCycle, cycleSet_iterate]

/-- The canonical representative is periodic. -/
theorem canonicalCycle_periodic (x : α) : canonicalCycle f x ∈ periodicPts f :=
  (cycleSet_spec f (canonicalCycle_mem f x)).1

/-- The canonical representative is reachable from `x`. -/
theorem canonicalCycle_reachable (x : α) : ∃ t, f^[t] x = canonicalCycle f x :=
  (cycleSet_spec f (canonicalCycle_mem f x)).2

/-- A canonical representative completely identifies the eventual cycle. -/
theorem exists_iterate_eq_iff_canonicalCycle_eq (x y : α) (hy : y ∈ periodicPts f) :
    (∃ t, f^[t] x = y) ↔ canonicalCycle f x = canonicalCycle f y := by
  refine ⟨fun ⟨t, h⟩ => h ▸ (canonicalCycle_iterate f x t).symm, fun he => ?_⟩
  obtain ⟨a, ha⟩ := canonicalCycle_reachable f x
  obtain ⟨b, hb⟩ := canonicalCycle_reachable f y
  have hp := isPeriodicPt_minimalPeriod f y
  refine ⟨minimalPeriod f y - b % minimalPeriod f y + a, ?_⟩
  rw [iterate_add_apply, ha, he, ← hb, ← hp.iterate_mod_apply b, ← iterate_add_apply,
    Nat.sub_add_cancel (Nat.mod_lt b (minimalPeriod_pos_of_mem_periodicPts hy)).le]
  exact hp

/-- The first visit to the canonical cycle representative, always below the state count. -/
noncomputable def canonicalTime (x : α) : ℕ := Nat.find (canonicalCycle_reachable f x)

/-- At the canonical time, the orbit of `x` is at its canonical representative. -/
theorem canonicalTime_spec (x : α) : f^[canonicalTime f x] x = canonicalCycle f x :=
  Nat.find_spec (canonicalCycle_reachable f x)

/-- Before the canonical time, the orbit of `x` avoids its canonical representative. -/
theorem canonicalTime_min (x : α) {j : ℕ} (hj : j < canonicalTime f x) :
    f^[j] x ≠ canonicalCycle f x := Nat.find_min (canonicalCycle_reachable f x) hj

/-- The canonical time is at least the transient depth. -/
theorem transientDepth_le_canonicalTime (x : α) : transientDepth f x ≤ canonicalTime f x := by
  rw [← iterate_mem_periodicPts_iff, canonicalTime_spec]
  exact canonicalCycle_periodic f x

/-- For a periodic state, the canonical time is less than the cycle length. -/
theorem canonicalTime_lt_cycleLength (x : α) (hx : x ∈ periodicPts f) :
    canonicalTime f x < cycleLength f x := by
  have hp : IsPeriodicPt f (cycleLength f x) x := by
    simpa only [transientDepth_eq_zero_of_mem_periodicPts f hx, iterate_zero_apply]
      using isPeriodicPt_cycleLength f x
  have ht := (hp.iterate_mod_apply (canonicalTime f x)).trans (canonicalTime_spec f x)
  exact (Nat.find_min' (canonicalCycle_reachable f x) ht).trans_lt
    (Nat.mod_lt _ (cycleLength_pos f x))

/-- The canonical time is less than the number of states. -/
theorem canonicalTime_lt_card [Fintype α] (x : α) : canonicalTime f x < Fintype.card α := by
  obtain ⟨t, ht, hp, _⟩ := exists_first_visit f (fun y => y = canonicalCycle f x) x
    (canonicalCycle_reachable f x)
  exact (Nat.find_min' (canonicalCycle_reachable f x) hp).trans_lt ht

/-- The phase of `x` on its cycle: the negative of the canonical hitting time modulo the cycle
length. -/
noncomputable def phase (x : α) : ℕ :=
  (cycleLength f x - canonicalTime f x % cycleLength f x) % cycleLength f x

/-- The phase is less than the cycle length. -/
theorem phase_lt (x : α) : phase f x < cycleLength f x := Nat.mod_lt _ (cycleLength_pos f x)

end Canonical

/-! ### Checkpoints charged to long trajectories -/

section Active

variable {α : Type u} [Fintype α] (f : α → α)

open scoped Classical in
/-- The states of transient depth at least `L` and the periodic states on cycles of length at
least `L`. -/
noncomputable def activeVertices (L : ℕ) : Finset α :=
  Finset.univ.filter fun x => L ≤ transientDepth f x ∨
    x ∈ periodicPts f ∧ L ≤ cycleLength f x

/-- A state is active exactly when its transient depth is at least `L` or it is periodic with
cycle length at least `L`. -/
@[simp] theorem mem_activeVertices (L : ℕ) (x : α) :
    x ∈ activeVertices f L ↔
      L ≤ transientDepth f x ∨ x ∈ periodicPts f ∧ L ≤ cycleLength f x := by
  classical
  simp only [activeVertices, Finset.mem_filter, Finset.mem_univ, true_and]

/-- **Active checkpoints.** For `L > 0` there are at most `|active| / L` checkpoints, all
active, such that every orbit repeats a state among its first `4 L` or reaches a checkpoint in
fewer than `4 L` steps. -/
theorem exists_active_checkpoints (L : ℕ) (hL : 0 < L) :
    ∃ H : Finset α, H ⊆ activeVertices f L ∧ H.card * L ≤ (activeVertices f L).card ∧
      ∀ x, Repeats f x (4 * L) ∨ ∃ d < 4 * L, f^[d] x ∈ H := by
  obtain ⟨H, hH, hc, hcover⟩ := exists_checkpoints_on f (activeVertices f L) hL
  refine ⟨H, hH, hc, fun x => ?_⟩
  by_cases hd : 2 * L ≤ transientDepth f x
  · have hprefix (i : Fin L) : f^[i.val] x ∈ activeVertices f L := by
      refine (mem_activeVertices f L _).mpr (Or.inl ?_)
      rw [transientDepth_iterate]
      omega
    rcases hcover x hprefix with ⟨i, j, hij, hj, he⟩ | ⟨d, hd, hm⟩
    · exact Or.inl ⟨i, j, hij, by omega, he⟩
    · exact Or.inr ⟨d, by omega, hm⟩
  · by_cases hl : cycleLength f x < L
    · refine Or.inl ⟨transientDepth f x, transientDepth f x + cycleLength f x,
        by have := cycleLength_pos f x; omega, by omega, ?_⟩
      have hp : f^[cycleLength f x] (f^[transientDepth f x] x) = _ := isPeriodicPt_cycleLength f x
      simpa only [← iterate_add_apply, Nat.add_comm] using hp.symm
    · set y := f^[transientDepth f x] x
      have hprefix (i : Fin L) : f^[i.val] y ∈ activeVertices f L := by
        refine (mem_activeVertices f L _).mpr (Or.inr ⟨?_, ?_⟩)
        · rw [← iterate_add_apply, iterate_mem_periodicPts_iff]
          omega
        · rw [cycleLength_iterate, cycleLength_iterate]
          omega
      rcases hcover y hprefix with ⟨i, j, hij, hj, he⟩ | ⟨d, ht, hm⟩
      · refine Or.inl ⟨i + transientDepth f x, j + transientDepth f x, by omega, by omega, ?_⟩
        simpa only [iterate_add_apply] using he
      · refine Or.inr ⟨d + transientDepth f x, by omega, ?_⟩
        simpa only [iterate_add_apply] using hm

end Active

/-! ### Cycle-spectrum reduction -/

section SpectrumFinite

variable {α : Type u} [Finite α] (f : α → α)

/-- Past the transient depth, adding whole multiples of the cycle length does not change the
state. -/
theorem iterate_add_cycleLength_mul (x : α) {a : ℕ} (ha : transientDepth f x ≤ a) (q : ℕ) :
    f^[a + cycleLength f x * q] x = f^[a] x := by
  have hp := (isPeriodicPt_cycleLength f x).mul_const q
  calc f^[a + cycleLength f x * q] x
      = f^[a - transientDepth f x]
          (f^[cycleLength f x * q] (f^[transientDepth f x] x)) := by
        rw [← iterate_add_apply, ← iterate_add_apply]
        congr 1
        omega
    _ = f^[a - transientDepth f x] (f^[transientDepth f x] x) := by rw [hp.eq]
    _ = f^[a] x := by
        rw [← iterate_add_apply]
        congr 1
        omega

end SpectrumFinite

section SpectrumFintype

variable {α : Type u} [Fintype α] (f : α → α)

/-- **Spectrum reduction.** Every exponent `T` at least `Fintype.card α` can be replaced by
`Fintype.card α + (T - Fintype.card α) % cycleLength f x`. -/
theorem iterate_eq_card_add_mod (x : α) {T : ℕ} (hT : Fintype.card α ≤ T) :
    f^[T] x = f^[Fintype.card α + (T - Fintype.card α) % cycleLength f x] x := by
  have hd := (transientDepth_lt_card f x).le
  have h := iterate_add_cycleLength_mul f x
    (a := Fintype.card α + (T - Fintype.card α) % cycleLength f x) (by omega)
    ((T - Fintype.card α) / cycleLength f x)
  rw [← h]
  congr 1
  have := Nat.mod_add_div (T - Fintype.card α) (cycleLength f x)
  omega

/-- **The cycle-length divisibility test.** `f^[Fintype.card α + ℓ] x = f^[Fintype.card α] x`
holds iff `cycleLength f x ∣ ℓ`. -/
theorem cycle_test_iff (x : α) (ℓ : ℕ) :
    f^[Fintype.card α + ℓ] x = f^[Fintype.card α] x ↔ cycleLength f x ∣ ℓ := by
  rw [show Fintype.card α + ℓ = ℓ + Fintype.card α by omega, iterate_add_apply,
    ← minimalPeriod_iterate f x (transientDepth_lt_card f x).le,
    ← isPeriodicPt_iff_minimalPeriod_dvd]
  rfl

/-- The finite set of distinct cycle lengths of `f`. -/
noncomputable def cycleSpectrum : Finset ℕ :=
  Finset.univ.image (cycleLength f)

/-- Every cycle length belongs to the cycle spectrum. -/
theorem cycleLength_mem_cycleSpectrum (x : α) : cycleLength f x ∈ cycleSpectrum f :=
  Finset.mem_image_of_mem _ (Finset.mem_univ x)

/-- Every element of the cycle spectrum is positive. -/
theorem pos_of_mem_cycleSpectrum {ℓ : ℕ} (hℓ : ℓ ∈ cycleSpectrum f) : 0 < ℓ := by
  obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp hℓ
  exact cycleLength_pos f y

/-- **The spectrum test.** Among any set `S` of positive candidates containing `cycleLength f x`,
the cycle length is the least element passing the return test at `Fintype.card α`. -/
theorem spectrum_test (S : Finset ℕ) (x : α) (hS : cycleLength f x ∈ S)
    (hpos : ∀ ℓ ∈ S, 0 < ℓ) :
    IsLeast {ℓ | ℓ ∈ S ∧ f^[Fintype.card α + ℓ] x = f^[Fintype.card α] x}
      (cycleLength f x) :=
  ⟨⟨hS, (cycle_test_iff f x _).mpr dvd_rfl⟩,
    fun ℓ ⟨hℓ, he⟩ => Nat.le_of_dvd (hpos ℓ hℓ) ((cycle_test_iff f x ℓ).mp he)⟩

/-- `cycleLength f x` is the least element of `cycleSpectrum f` passing the return test at
`Fintype.card α`. -/
theorem cycleSpectrum_test (x : α) :
    IsLeast {ℓ | ℓ ∈ cycleSpectrum f ∧ f^[Fintype.card α + ℓ] x = f^[Fintype.card α] x}
      (cycleLength f x) :=
  spectrum_test f _ x (cycleLength_mem_cycleSpectrum f x)
    (fun _ h => pos_of_mem_cycleSpectrum f h)

end SpectrumFintype

/-! ### Permutations and injective maps -/

section Perm

variable {α : Type u} [Finite α] (f : α → α)

/-- For an injective map, every state has transient depth zero. -/
theorem transientDepth_eq_zero_of_injective (hf : Injective f) (x : α) :
    transientDepth f x = 0 :=
  transientDepth_eq_zero_of_mem_periodicPts f (hf.mem_periodicPts x)

/-- For an injective map, the cycle length of `x` is the minimal period of `x`. -/
theorem cycleLength_eq_minimalPeriod_of_injective (hf : Injective f) (x : α) :
    cycleLength f x = minimalPeriod f x :=
  cycleLength_eq_minimalPeriod_of_mem_periodicPts f (hf.mem_periodicPts x)

/-- For an injective map, `f^[ℓ] x = x` holds iff `cycleLength f x ∣ ℓ`. -/
theorem injective_cycle_test_iff (hf : Injective f) (x : α) (ℓ : ℕ) :
    f^[ℓ] x = x ↔ cycleLength f x ∣ ℓ := by
  rw [cycleLength_eq_minimalPeriod_of_injective f hf, ← isPeriodicPt_iff_minimalPeriod_dvd]
  rfl

/-- The spectrum test for injective maps, without the shift by `Fintype.card α`. -/
theorem injective_spectrum_test (hf : Injective f) (S : Finset ℕ) (x : α)
    (hS : cycleLength f x ∈ S) (hpos : ∀ ℓ ∈ S, 0 < ℓ) :
    IsLeast {ℓ | ℓ ∈ S ∧ f^[ℓ] x = x} (cycleLength f x) :=
  ⟨⟨hS, (injective_cycle_test_iff f hf x _).mpr dvd_rfl⟩,
    fun ℓ ⟨hℓ, he⟩ =>
      Nat.le_of_dvd (hpos ℓ hℓ) ((injective_cycle_test_iff f hf x ℓ).mp he)⟩

/-- A permutation is inverted by the power one below the cycle length of its argument. -/
theorem perm_symm_eq_iterate (σ : Equiv.Perm α) (x : α) :
    σ.symm x = (⇑σ)^[cycleLength σ x - 1] x := by
  have hpos := cycleLength_pos σ x
  have h : (⇑σ)^[cycleLength σ x] x = x :=
    (injective_cycle_test_iff σ σ.injective x _).mpr dvd_rfl
  apply σ.injective
  rw [Equiv.apply_symm_apply, ← iterate_succ_apply' (⇑σ),
    Nat.succ_eq_add_one, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hpos.ne'), h]

end Perm

/-! ### Canonical hitting-time and phase identities -/

section PhaseIdentities

variable {α : Type u} [Finite α] [LinearOrder α] (f : α → α)

/-- **(P1)** One step from a transient state lowers `canonicalTime` by one. -/
theorem canonicalTime_apply (x : α) (hx : x ∉ periodicPts f) :
    canonicalTime f (f x) + 1 = canonicalTime f x := by
  have hc : canonicalCycle f (f x) = canonicalCycle f x := by
    simpa using canonicalCycle_iterate f x 1
  have hpos : 0 < canonicalTime f x := Nat.pos_of_ne_zero fun h => hx <| by
    have hs := canonicalTime_spec f x
    rw [h, iterate_zero_apply] at hs
    exact hs ▸ canonicalCycle_periodic f x
  have hle1 : canonicalTime f x ≤ canonicalTime f (f x) + 1 :=
    Nat.find_min' (canonicalCycle_reachable f x)
      (by rw [iterate_succ_apply, canonicalTime_spec, hc])
  have hle2 : canonicalTime f (f x) ≤ canonicalTime f x - 1 :=
    Nat.find_min' (canonicalCycle_reachable f (f x)) (by
      rw [hc, ← iterate_succ_apply, Nat.succ_eq_add_one, Nat.sub_add_cancel hpos]
      exact canonicalTime_spec f x)
  omega

/-- **(P2)** Past the transient depth, `f^[T] x` is the state `a` steps after the least cyclic
state `canonicalCycle f x` iff `a + canonicalTime f x ≡ T [MOD cycleLength f x]`. -/
theorem iterate_eq_canonical_iff (x : α) {T : ℕ} (hT : transientDepth f x ≤ T) (a : ℕ) :
    f^[T] x = f^[a] (canonicalCycle f x) ↔
      a + canonicalTime f x ≡ T [MOD cycleLength f x] := by
  rw [← canonicalTime_spec f x, ← iterate_add_apply,
    iterate_eq_iterate_iff_modEq f x hT
      ((transientDepth_le_canonicalTime f x).trans (Nat.le_add_left _ _)),
    Nat.ModEq.comm]

end PhaseIdentities

end Cslib.FunctionalGraph
