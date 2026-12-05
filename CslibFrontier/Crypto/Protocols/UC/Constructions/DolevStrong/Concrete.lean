/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.UC.Constructions.DolevStrong.Realize
public import CslibFrontier.Crypto.Protocols.UC.DynamicMultiSessionConcrete

/-!
# Concrete `Game.IndistinguishableWithin` security for UC Dolev–Strong broadcast

This module expresses exact `0`-error concrete `Cslib.Crypto.Game.IndistinguishableWithin` UC
realization of `fbc n sender M` by the uncapped `fsyncSig`-hybrid Dolev–Strong protocol
`dsProtocol n sender t M`
(`CslibFrontier/Crypto/Protocols/UC/Constructions/DolevStrong/Realize.lean`), with simulator call
with simulator call budget `2` (dummy adversary) and `3 * qA κ + 2` (general `qA`-bounded
adversary) for both arbitrary thresholds `t` (`C.card ≤ t ∨ C = Finset.univ`) and dishonest
majority (`t = n - 1`, all `C : Finset (Fin n)`).

## Scope

All theorems live in `cslib-frontier`'s call-bounded, statistical, static-corruption, pull-based
UC port model, inheriting all scope notes from
`CslibFrontier/Crypto/Protocols/UC/Constructions/DolevStrong/Protocol.lean` and
`CslibFrontier/Crypto/Protocols/UC/Constructions/DolevStrong/Realize.lean` (`#8377`, `#6043`).
No existing files are modified.

## Main definitions

* `Cslib.Crypto.Protocols.UC.DolevStrong.DSThresholdWithin`: adversary/test predicate enforcing
  the corruption threshold condition `C.card ≤ t ∨ C = Finset.univ`.

## Main results

* `Cslib.Crypto.Protocols.UC.DolevStrong.ds_isBounded_dsSim_concrete`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.ds_isBounded_compSim_concrete`: concrete per-activation
  simulator call budgets (`2` for `dsSim`, `3 * qA κ + 2` for `compSim (dsSim ...) A`).
* `Cslib.Crypto.Protocols.UC.DolevStrong.ds_indistinguishableWithin_dummy_of_card_le`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.ds_indistinguishableWithin_of_card_le`: exact `0`-error
  concrete `Game.IndistinguishableWithin` bounds under arbitrary `t` (`C.card ≤ t ∨ C =
  Finset.univ`).
* `Cslib.Crypto.Protocols.UC.DolevStrong.ds_indistinguishableWithin_dummy`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.ds_indistinguishableWithin`: exact `0`-error dishonest
  majority (`t = n - 1`) concrete `Game.IndistinguishableWithin` realization across all
  `C : Finset (Fin n)`.
* `Cslib.Crypto.Protocols.UC.DolevStrong.ds_composeDyn_indistinguishableWithin_dummy`: exact
  `0`-error dynamic multi-session (`composeDyn`) concrete `Game.IndistinguishableWithin`
  composition over `[DecidableEq SID]`.

## References

* [D. Dolev, H. R. Strong, *Authenticated Algorithms for Byzantine Agreement*][DolevStrong1983]:
  §4, Theorem 3 (pp. 662–663).
* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC emulation and dummy-adversary
  completeness.
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.UC.DolevStrong

open Cslib.Crypto.Protocols.UC
open scoped NNReal

variable {n : ℕ} {M : Type} [DecidableEq M]

/-! ### Corruption-threshold predicate and concrete simulator budgets -/

/-- Test predicate enforcing Dolev–Strong's threshold condition `C.card ≤ t ∨ C = Finset.univ`. -/
def DSThresholdWithin (t : ℕ) {AdvQ AdvR : Type} :
    ℕ → Unit → StaticTest n (BroadcastInput M) (BroadcastOutput M) AdvQ AdvR → Prop :=
  fun _ _ test => test.1.card ≤ t ∨ test.1 = Finset.univ

/-- Concrete per-activation call bound `2` for `dsSim n sender t M`. -/
theorem ds_isBounded_dsSim_concrete (sender : Fin n) (t : ℕ) :
    ∀ κ C, ((dsSim n sender t M) κ C).IsBounded 2 := fun κ C => by
  simpa using dsSim_polyBounded n sender t M κ C

/-- Concrete per-activation call bound `3 * qA κ + 2` for `compSim (dsSim n sender t M) A`
when `A` has concrete call bound `qA`. -/
theorem ds_isBounded_compSim_concrete (sender : Fin n) (t : ℕ) {AdvQ AdvR : Type}
    (A : ExecAdversary n (BroadcastInput M) (BroadcastOutput M)
      (DSFullNetQ n M) (DSFullNetR n M) AdvQ AdvR)
    {qA : ℕ → ℕ} (hA : ∀ κ C, (A κ C).IsBounded (qA κ)) :
    ∀ κ C, ((compSim (dsSim n sender t M) A) κ C).IsBounded (3 * qA κ + 2) := fun κ C => by
  have hcomp := (hA κ C).comp (ds_isBounded_dsSim_concrete sender t κ C)
  exact hcomp.mono (by omega)

/-! ### Exact `0`-error concrete `Game.IndistinguishableWithin` bounds -/

/-- **Arbitrary-threshold dummy concrete realization (`0` error, call budget `2`):** for any
`t : ℕ`, `dsProtocol n sender t M` concretely dummy-realizes `fbc n sender M` against all tests
with `C.card ≤ t ∨ C = Finset.univ` (even query-unbounded environments). -/
theorem ds_indistinguishableWithin_dummy_of_card_le (sender : Fin n) (t : ℕ) :
    Game.IndistinguishableWithin
      (staticWorld (dsProtocol n sender t M) (dummyAdversary n _ _))
      (staticWorld (fbc n sender M).toProtocol (dsSim n sender t M))
      (DSThresholdWithin (M := M) t)
      (fun _ _ => 0) := by
  intro κ _ ⟨C, Z, z⟩ hC
  simp only [staticWorld,
    eval_exec_dolevStrong_eq_ideal sender t C hC Z κ z, Game.advantage_self, le_rfl]

/-- **Arbitrary-threshold general-adversary concrete realization (`0` error, budget `3 * qA + 2`):**
for any `t : ℕ` and any adversary `A`, `compSim (dsSim n sender t M) A` simulates `dsProtocol`
with exact `0` error whenever `C.card ≤ t ∨ C = Finset.univ`. -/
theorem ds_indistinguishableWithin_of_card_le (sender : Fin n) (t : ℕ) {AdvQ AdvR : Type}
    (A : ExecAdversary n (BroadcastInput M) (BroadcastOutput M)
      (DSFullNetQ n M) (DSFullNetR n M) AdvQ AdvR) :
    Game.IndistinguishableWithin
      (staticWorld (dsProtocol n sender t M) A)
      (staticWorld (fbc n sender M).toProtocol (compSim (dsSim n sender t M) A))
      (DSThresholdWithin (M := M) t)
      (fun _ _ => 0) := by
  intro κ _ ⟨C, Z, z⟩ hC
  change advantage (dsProtocol n sender t M) (fbc n sender M).toProtocol A
      (compSim (dsSim n sender t M) A) C Z κ z ≤ 0
  rw [advantage_compSim]
  exact (ds_indistinguishableWithin_dummy_of_card_le sender t κ ()
    (C, absorbAdversary C A Z, z) hC)

/-- **Dishonest-majority (`t = n - 1`) dummy concrete realization (`0` error, budget `2`):**
holds unconditionally across all static corruption sets `C : Finset (Fin n)` and arbitrary
environments. -/
theorem ds_indistinguishableWithin_dummy (sender : Fin n) :
    Game.IndistinguishableWithin
      (staticWorld (dsProtocol n sender (n - 1) M) (dummyAdversary n _ _))
      (staticWorld (fbc n sender M).toProtocol (dsSim n sender (n - 1) M))
      (fun (_ : ℕ) (_ : Unit) _ => True)
      (fun _ _ => 0) := by
  intro κ _ ⟨C, Z, z⟩ _
  refine ds_indistinguishableWithin_dummy_of_card_le sender (n - 1) κ () (C, Z, z) ?_
  dsimp only [DSThresholdWithin]
  by_cases hu : C = Finset.univ
  · exact Or.inr hu
  · left
    have hlt : C.card < (Finset.univ : Finset (Fin n)).card :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ C, hu⟩)
    rw [Finset.card_univ, Fintype.card_fin] at hlt
    exact Nat.le_sub_one_of_lt hlt

/-- **Dishonest-majority (`t = n - 1`) general-adversary concrete realization (`0` error):**
holds unconditionally across all static corruption sets `C : Finset (Fin n)` and arbitrary
environments. -/
theorem ds_indistinguishableWithin (sender : Fin n) {AdvQ AdvR : Type}
    (A : ExecAdversary n (BroadcastInput M) (BroadcastOutput M)
      (DSFullNetQ n M) (DSFullNetR n M) AdvQ AdvR) :
    Game.IndistinguishableWithin
      (staticWorld (dsProtocol n sender (n - 1) M) A)
      (staticWorld (fbc n sender M).toProtocol (compSim (dsSim n sender (n - 1) M) A))
      (fun (_ : ℕ) (_ : Unit) _ => True)
      (fun _ _ => 0) := by
  intro κ _ ⟨C, Z, z⟩ _
  change advantage (dsProtocol n sender (n - 1) M) (fbc n sender M).toProtocol A
      (compSim (dsSim n sender (n - 1) M) A) C Z κ z ≤ 0
  rw [advantage_compSim]
  exact ds_indistinguishableWithin_dummy sender κ () (C, absorbAdversary C A Z, z) trivial

/-! ### Dynamic multi-session concrete composition -/

/-- **Dynamic multi-session (`composeDyn`) concrete realization (`0` error):** composing any
`qρ`-bounded dynamic hybrid protocol `ρ` over `[DecidableEq SID]` with `dsProtocol n sender (n - 1)
M` concretely realizes `composeDyn ρ (fbc n sender M).toProtocol` with exact `0` error and
simulator `dynHybridSim (dsSim n sender (n - 1) M)` (per-activation call budget `5`). -/
theorem ds_composeDyn_indistinguishableWithin_dummy {SID In Out NetQ NetR : Type}
    [DecidableEq SID] (sender : Fin n)
    (ρ : DynHybridProtocol SID n In Out NetQ NetR (BroadcastInput M) (BroadcastOutput M))
    {qρ qπ qZ : ℕ → ℕ}
    (hρ : ∀ κ C, (ρ κ C).IsBounded (qρ κ))
    (hπ : ∀ κ C, (dsProtocol n sender (n - 1) M κ C).IsBounded (qπ κ)) :
    Game.IndistinguishableWithin
      (staticWorld (composeDyn ρ (dsProtocol n sender (n - 1) M)) (dummyAdversary n _ _))
      (staticWorld (composeDyn ρ (fbc n sender M).toProtocol)
        (dynHybridSim (dsSim n sender (n - 1) M)))
      (StaticEnvWithin qZ)
      (fun _ _ => 0) := by
  have hF : ∀ κ C, ((fbc n sender M).toProtocol κ C).IsBounded 0 := fun κ C => by
    simpa using fbc_polyBounded n sender M κ C
  have hcomp := indistinguishableWithin_composeDyn_dummy (ρ := ρ) hρ hπ hF
    (ds_isBounded_dsSim_concrete sender (n - 1))
    (qZ := qZ) (ε := fun _ => 0)
    (fun κ _ test _ => ds_indistinguishableWithin_dummy sender κ () test trivial)
  exact hcomp.mono fun κ _ => by simp

end Cslib.Crypto.Protocols.UC.DolevStrong

end
