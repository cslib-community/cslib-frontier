/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.LogSpace
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Reversible
import CslibFrontier.Computability.Complexity.Classes.Space.LangeMcKenzieTapp.Reversibility
import CslibFrontier.Computability.Complexity.Classes.Space.LangeMcKenzieTapp.Simulation
import Mathlib.Tactic.Ring

/-!
# Lange–McKenzie–Tapp (2000): `RevSPACE(s) = DSPACE(s)`, `RevL = L`, `RevPSPACE = PSPACE`

Formalizes the space-optimal reversible simulation of [LangeMcKenzieTapp2000] directly on the
library's canonical `Turing.MultiTapeTM` and `Cslib.Complexity.DSPACE` / `L` / `PSPACE` models:

* `Cslib.Complexity.RevSPACE_eq_DSPACE`: `RevSPACE enc s = DSPACE enc s` for every `s : ℕ → ℕ`
  (no space-constructibility or `log₂ ≤ s` hypothesis is needed because the machine uses
  reversible iterative deepening on the fence radius `S = 0, 1, 2, …`).
* `Cslib.Complexity.RevL_eq_L`: `RevL enc = L enc`.
* `Cslib.Complexity.RevPSPACE_eq_PSPACE`: `RevPSPACE enc = PSPACE enc`.

## Main definitions

* `Cslib.Complexity.RevSPACE`: reversible deterministic space classes.
* `Cslib.Complexity.RevL`: reversible logarithmic space (`RevSPACE Nat.log2`).
* `Cslib.Complexity.RevPSPACE`: reversible polynomial space (`⋃ k, RevSPACE (· ^ k)`).

## Main results

* `Cslib.Complexity.RevSPACE_eq_DSPACE`
* `Cslib.Complexity.RevL_eq_L`
* `Cslib.Complexity.RevPSPACE_eq_PSPACE`

## Implementation notes

The internal reversible simulation is factored into seven cohesive submodules under
`CslibFrontier.Computability.Complexity.Classes.Space.LangeMcKenzieTapp`:

1. `NormalForm`: `padOneTape`, the boundary-aware normal form `paddedBoundaryTM`, the weak
   boundary invariant `BdWeakQ` (forward and backward safety), `LmtStep`, and `inSteps`/`stepIdx`.
2. `Machine`: the `2 * (k + 1)`-work-tape fence layout (`fenceTape`), `ScanId`, `LmtState`, and
   the zero-error-state reversible transition function `lmtTr` / `lmtTM`.
3. `Reversibility`: unconditional global reversibility (`lmtTM_isReversible`) via local move-vector
   determinism, exact pre-image inversion, and the non-clamping invariant `LmtInv`.
4. `Fence`: lockstep configurations `lmtCfg`, space-bounded reachability `ReachesWithin`,
   generic Fredkin scan loops, reversible fence extension, and boot.
5. `CheckInit`: reversible `checkBlank` / `checkBlank⁻¹` and `checkInit` / `checkInit⁻¹`.
6. `EulerTour`: the finite fenced configuration forest `FencedCfg` and full reversible Euler-tour
   rounds (`lmt_euler_round`).
7. `Simulation`: trajectory lifting/truncation (`lmtBase_sim_M`, `fc_trunc_or_match`) and
   iterative deepening (`lmtTM_spec`).

This umbrella module imports `Reversibility` and `Simulation` privately so downstream callers see
only the complexity-class definitions and headline equalities.

## References

* [K.-J. Lange, P. McKenzie, A. Tapp, *Reversible Space Equals Deterministic Space*, JCSS
  60(2):354–367, 2000][LangeMcKenzieTapp2000]
-/

public section

namespace Cslib.Complexity

open _root_.Turing _root_.Turing.MultiTapeTM Cslib.Complexity.LangeMcKenzieTapp

/-- **Reversible deterministic space (`RevSPACE`)** [LangeMcKenzieTapp2000]: languages decided by a
halting `IsReversible` `MultiTapeTM` within visited work-tape space `O(s n)`, for some time bound
depending only on the input length `n`. -/
@[expose] def RevSPACE {α : Type*} (enc : α ↪ List Bool) (s : ℕ → ℕ) : Set (Set α) :=
  {A | ∃ c₁ c₂ : ℕ, ∃ t : ℕ → ℕ,
    RevDecidableInTimeAndSpace A enc (fun a => t (enc a).length)
      fun a => c₁ * s (enc a).length + c₂}

/-- **Reversible deterministic logarithmic space (`RevL`)**: `RevSPACE enc Nat.log2`
[LangeMcKenzieTapp2000]. -/
@[expose] def RevL {α : Type*} (enc : α ↪ List Bool) : Set (Set α) :=
  RevSPACE enc Nat.log2

/-- **Reversible deterministic polynomial space (`RevPSPACE`)**: the union of
`RevSPACE enc (· ^ k)` over `k : ℕ` [LangeMcKenzieTapp2000]. -/
@[expose] def RevPSPACE {α : Type*} (enc : α ↪ List Bool) : Set (Set α) :=
  {A | ∃ k, A ∈ RevSPACE enc (· ^ k)}

private theorem RevSPACE_subset_DSPACE {α : Type*} {enc : α ↪ List Bool} {s : ℕ → ℕ} :
    RevSPACE enc s ⊆ DSPACE enc s :=
  fun _ ⟨c₁, c₂, t, h⟩ => ⟨c₁, c₂, t, h.decidableInTimeAndSpace⟩

private theorem DSPACE_subset_RevSPACE {α : Type*} {enc : α ↪ List Bool} {s : ℕ → ℕ} :
    DSPACE enc s ⊆ RevSPACE enc s := by
  classical
  rintro A ⟨c₁, c₂, t, k, State, hfin, tm, htm⟩
  have hfinS : Fintype State := Fintype.ofFinite State
  let tm' := padOneTape tm
  let emptyAns : Bool :=
    if h : ∃ a : α, enc a = [] then indicator A (Classical.choose h) else false
  let L := lmtTM tm' emptyAns
  have hL_rev : L.IsReversible := lmtTM_isReversible tm' emptyAns
  have hL_each : ∀ a : α, ∃ T : ℕ, L.ComputesInTimeAndSpace (enc a) [indicator A a] T
      (2 * (k + 1) * (2 * (c₁ * s (enc a).length + c₂ + 1) + 5)) := by
    intro a
    have ha := padOneTape_spec tm (htm a)
    have hempty : enc a = [] → emptyAns = indicator A a := by
      intro hnil
      have hex : ∃ a' : α, enc a' = [] := ⟨a, hnil⟩
      simp only [emptyAns, hex, ↓reduceDIte]
      have heq : Classical.choose hex = a :=
        enc.injective ((Classical.choose_spec hex).trans hnil.symm)
      rw [heq]
    exact lmtTM_spec tm' emptyAns ha hempty
  let timeOfLen (n : ℕ) : ℕ :=
    Finset.univ.sup fun v : Fin n → Bool =>
      if h : ∃ a : α, enc a = List.ofFn v then
        Classical.choose (hL_each (Classical.choose h))
      else 0
  refine ⟨4 * (k + 1) * c₁, 4 * (k + 1) * c₂ + 14 * (k + 1), timeOfLen,
    (k + 1) + (k + 1), LmtState (k + 1) State tm', inferInstance, L, hL_rev, fun a => ?_⟩
  simp only [encBool_apply]
  set n := (enc a).length with hn_def
  let v : Fin n → Bool := fun i => (enc a)[i.val]
  have hv : List.ofFn v = enc a := by
    apply List.ext_getElem (by simp [n])
    intro i hi₁ hi₂
    simp [v]
  have hex : ∃ a' : α, enc a' = List.ofFn v := ⟨a, hv.symm⟩
  have ha_eq : Classical.choose hex = a := enc.injective ((Classical.choose_spec hex).trans hv)
  have hspec := Classical.choose_spec (hL_each (Classical.choose hex))
  rw [ha_eq] at hspec
  obtain ⟨hcomp, htime, hsp⟩ := hspec
  have hT_le : Classical.choose (hL_each (Classical.choose hex)) ≤ timeOfLen n := by
    have hsup := Finset.le_sup (f := fun v : Fin n → Bool =>
      if h : ∃ a : α, enc a = List.ofFn v then Classical.choose (hL_each (Classical.choose h))
      else 0) (Finset.mem_univ v)
    simpa only [hex, ↓reduceDIte] using hsup
  rw [ha_eq] at hT_le
  have hsp_le : 2 * (k + 1) * (2 * (c₁ * s n + c₂ + 1) + 5) ≤
      4 * (k + 1) * c₁ * s n + (4 * (k + 1) * c₂ + 14 * (k + 1)) := by
    have heq : 2 * (k + 1) * (2 * (c₁ * s n + c₂ + 1) + 5) =
        4 * (k + 1) * c₁ * s n + (4 * (k + 1) * c₂ + 14 * (k + 1)) := by ring
    exact heq.le
  exact ⟨hcomp, htime.mono hT_le, hsp.mono hsp_le⟩

/-- **Lange–McKenzie–Tapp (2000)**: reversible deterministic space equals deterministic space,
`RevSPACE enc s = DSPACE enc s`, for every space bound `s : ℕ → ℕ` [LangeMcKenzieTapp2000]. -/
theorem RevSPACE_eq_DSPACE {α : Type*} (enc : α ↪ List Bool) (s : ℕ → ℕ) :
    RevSPACE enc s = DSPACE enc s :=
  Set.Subset.antisymm RevSPACE_subset_DSPACE DSPACE_subset_RevSPACE

/-- **Lange–McKenzie–Tapp (2000) logarithmic space**: `RevL enc = L enc` [LangeMcKenzieTapp2000]. -/
theorem RevL_eq_L {α : Type} (enc : α ↪ List Bool) : RevL enc = L enc := by
  ext A
  rw [mem_L_iff_mem_DSPACE, RevL, RevSPACE_eq_DSPACE]

/-- **Lange–McKenzie–Tapp (2000) polynomial space**: `RevPSPACE enc = PSPACE enc`
[LangeMcKenzieTapp2000]. -/
theorem RevPSPACE_eq_PSPACE {α : Type} (enc : α ↪ List Bool) : RevPSPACE enc = PSPACE enc := by
  ext A
  rw [mem_PSPACE_iff_exists_mem_DSPACE, RevPSPACE]
  simp only [Set.mem_ofPred_eq, RevSPACE_eq_DSPACE]

end Cslib.Complexity
